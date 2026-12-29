"""Build the relevant pure polygon modules and this entire project from source."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import tempfile
from urllib.error import HTTPError
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
REV = "f076f618f7148f40d696fb35103c67d0d7645d7b"
REPO = 1513636235
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}


def capture(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, encoding="utf-8").strip()


def check_source(d, rev):
    if capture("git", "rev-parse", "HEAD", cwd=d) != rev:
        raise RuntimeError(f"Wrong revision in {d.name}")
    if capture("git", "status", "--porcelain", "--untracked-files=no", cwd=d):
        raise RuntimeError(f"Modified tracked files in {d.name}")


def get_polygon(dest):
    if not dest.exists():
        dest.parent.mkdir(exist_ok=True, parents=True)
        try:
            with urlopen(f"https://api.github.com/repositories/{REPO}", timeout=45) as reply:
                info = json.load(reply)
        except HTTPError as err:
            if err.code not in (403, 429):
                raise
            info = json.loads(capture("gh", "api", f"repositories/{REPO}"))
        url = info["clone_url"]
        if info["id"] != REPO or not url.startswith("https://github.com/"):
            raise RuntimeError("Unexpected repository metadata")
        subprocess.run(["git", "clone", "--no-checkout", url, dest], check=True)
        subprocess.run(["git", "checkout", "--detach", REV], cwd=dest, check=True)
    check_source(dest, REV)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--polygon", type=Path, default=ROOT / "deps/polygonCharges")
    parser.add_argument("--packages", type=Path, help="Existing compiled Lake package tree")
    parser.add_argument("--prepare", action="store_true", help="Only fetch the pinned dependency")
    args = parser.parse_args()
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "2"
    d = args.polygon.resolve()
    get_polygon(d)
    if args.prepare:
        return
    version = capture(args.lean, "--version")
    if "version 4.19.0," not in version:
        raise RuntimeError(version)
    print(version, flush=True)
    if args.packages is None:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=d, check=True)
        packages = d / ".lake/packages"
    else:
        packages = args.packages.resolve()
    lock = json.loads((d / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = {p["name"]: p["rev"] for p in lock["packages"]}
    if pins["mathlib"] != MATHLIB:
        raise RuntimeError("Unexpected mathlib")
    paths = []
    for name, rev in pins.items():
        dep = packages / name
        check_source(dep, rev)
        lib = dep / ".lake/build/lib/lean"
        if name == "mathlib" and not lib.is_dir():
            raise RuntimeError(f"Missing compiled library for {name}")
        paths.append(lib)
    (ROOT / "tmp").mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="clean-", dir=ROOT / "tmp"))
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [out] + paths))
    built = set()

    def build(mod):
        if mod in built:
            return
        base = d if mod.split(".")[0] == "Polygon" else ROOT
        src = Path(*mod.split(".")).with_suffix(".lean")
        code = (base / src).read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
            raise RuntimeError(f"Forbidden token in {src}")
        for child in re.findall(r"^import\s+([\w.]+)", code, re.M):
            if child.split(".")[0] in ("Polygon", "RingCount"):
                build(child)
        obj = out / src.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print("Checking", mod, flush=True)
        result = subprocess.run([args.lean, "-j2", "-DautoImplicit=false",
                                 "-DwarningAsError=true", "-o", obj, src],
                                cwd=base, encoding="utf-8", stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, flush=True)
        result.check_returncode()
        built.add(mod)
        if mod == "Audit":
            checks = re.findall(r"^#print axioms (\S+)", code, re.M)
            required = {"RingCount.bifurcation", "RingCount.threshold_formula", "RingCount.large_mass_corollary", "RingCount.exact_count"}
            if not required.issubset(checks):
                raise RuntimeError("No main theorem audit")
            for name in checks:
                pattern = "'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]"
                actual = re.search(pattern, result.stdout)
                if not actual or set(re.split(r",\s*", actual[1])) != EXPECTED:
                    raise RuntimeError(f"Axiom audit failed for {name}")
            print(f"Passed {len(checks)} axiom checks in a clean build of {len(built)} modules.")

    build("Audit")


if __name__ == "__main__":
    main()
