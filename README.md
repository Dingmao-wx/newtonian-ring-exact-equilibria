# A unique mass threshold for equilibria of a Newtonian ring

[Paper with count diagram (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main Lean theorems](RingCount/Bifurcation.lean) · [Verification report](audit/report.txt)

Let $v_j$ be the vertices of a regular unit $k$-gon, $k\ge3$. Exclude the origin and all vertices. Consider

$$
F_m(x)=\frac{|x|^2}{2}+\frac1{|x|}+m\sum_{j=0}^{k-1}\frac1{|x-v_j|}.
$$

For every $k\ge3$ there is a **unique positive threshold** $m_\ast(k)$ for the number of distinct critical points.

| Peripheral mass | Interior points on each midpoint ray | Total |
| --- | ---: | ---: |
| $0<m<m_\ast$ | 0 | $3k$ |
| $m=m_\ast$ | 1 | $4k$ |
| $m>m_\ast$ | 2 | $5k$ |

Every vertex ray has one interior point and one exterior point. Every midpoint ray has one exterior point. All other directions and the nonsingular part of the unit circle contribute none. Figure 1 gives the exact count, including the isolated value at equality.

## The threshold

Put $a=\cos(\pi/k)$ and $c_j=\cos((1-2j)\pi/k)$. On $0\le r\le a$ define

$$
H(r)=\frac{r^2}{1-r^3}\sum_{j=0}^{k-1}
\frac{c_j-r}{(1+r^2-2rc_j)^{3/2}}.
$$

The maximum of $H$ is positive and occurs at a unique interior radius. Its reciprocal is $m_\ast(k)$. The proof uses the two nearest vertices to bound a weighted rational kernel. A comparison of Abel integrals then rules out three roots at any positive level of $H$.

The coefficient of $|x|^2/2$ and the central mass stay fixed. Section 2 compares this normalization with rotating models and with [Arustamyan et al., Theorem 3.2](https://arxiv.org/abs/2106.11416). The result concerns this family alone.

## Formal verification

In Lean, `n` counts the polygon vertices. [Plane.lean](RingCount/Plane.lean) specifies the zero Fréchet derivative of the given potential, with Euclidean squared distances and explicit source exclusions.

| Step | Lean source |
| --- | --- |
| Gradient and angular reduction | [Plane](RingCount/Plane.lean), [Reduction](RingCount/Reduction.lean) |
| All exterior radii | [Outer](RingCount/Outer.lean) |
| Vertex rays at all masses | [VertexLaw](RingCount/VertexLaw.lean) |
| Weighted estimate and integral comparison | [MassKernel](RingCount/MassKernel.lean), [Transfer](RingCount/Transfer.lean) |
| Exclusion of three roots | [Tilt](RingCount/Tilt.lean) |
| Unique maximum and level sets | [Profile](RingCount/Profile.lean) |
| Threshold formula, unique threshold and large-mass corollary | [Bifurcation](RingCount/Bifurcation.lean) |

The original large-mass theorem `RingCount.exact_count` remains in [Count.lean](RingCount/Count.lean). The audit checks that proof and the new derivation `RingCount.large_mass_corollary`. The original manuscript and proof are preserved at commit `41e9d4715ee1f98122e39547dd69f6b93870797f`.

## Reproducing the check

Use Python 3.10 or newer, Git, and the Lean 4.19.0 toolchain with Lake. From the repository root run

```sh
python verify.py
```

The script retrieves the public dependency *Critical points of the Riesz potential of a regular polygon* (anonymous manuscript and Lean library, GitHub repository [1513636235](https://api.github.com/repositories/1513636235)) at `f076f618f7148f40d696fb35103c67d0d7645d7b`. It uses the GitHub CLI for the metadata lookup if the public API returns a rate limit. An existing clean checkout at this revision can be supplied with `--polygon PATH`. No code from that library is redistributed here.

The pinned library provides the pure polygon estimates used in Sections 2 and 4 of the paper. Its manifest locks mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the other packages. The script obtains the compiled mathlib cache, then rebuilds all imported polygon modules and all local modules into a fresh directory under `tmp/`. It checks the recorded package revisions and rejects warnings and unexpected axiom lists. See [Audit.lean](Audit.lean) for the definitions, theorem statement and 22 axiom checks.

For an existing compiled Lake dependency tree at the pinned revisions, use `python verify.py --packages PATH` where PATH is the directory containing mathlib and its sibling packages. The archived run used this option and `--lean PATH` to select the executable. Only the compiled mathlib package tree and the Lean toolchain were reused.

A Lake configuration is included for editing. Run `python verify.py --prepare` first to obtain the pinned path dependency, followed by `lake exe cache get` at the project root. To build the manuscript, run `pdflatex -halt-on-error main.tex` twice in `paper/`.

OpenAI Codex assisted with the proof, formalization, literature search and manuscript. The Lean verification concerns the mathematical result. It does not establish priority.
