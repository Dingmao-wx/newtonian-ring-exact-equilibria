# Exact equilibrium counts for a Newtonian ring

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](RingCount/Count.lean) · [Verification report](audit/report.txt)

Let $v_0,\ldots,v_{k-1}$ be the vertices of a regular unit $k$-gon, $k\ge3$. Exclude the origin and all the vertices. Consider the planar potential

$$
F_m(x) = \frac{|x|^2}{2} + \frac{1}{|x|} + m\sum_{j=0}^{k-1}\frac{1}{|x-v_j|}.
$$

For every $k\ge3$ there is an $M_k>0$ such that **every $m>M_k$ gives exactly $5k$ distinct critical points**. The quadratic coefficient and the center mass stay fixed as $m$ varies.

| Direction | Inside the unit circle | Outside |
| --- | ---: | ---: |
| $2\pi j/k$ | 1 | 1 |
| $(2j+1)\pi/k$ | 2 | 1 |

No other directions contribute and no critical point lies on the unit circle. For any positive mass, the exterior radial equation has exactly one solution per direction. The angular condition is needed to obtain a critical point.

[Arustamyan et al., Theorem 3.2](https://arxiv.org/abs/2106.11416) use this family to give a lower bound with $n=k+1$ sources. The exact count here concerns this family alone. The maximum over arbitrary planar configurations remains a separate question.

## Formal statement

The variable `n` in `RingCount.exact_count` counts the polygon vertices. The definition of [critical](RingCount/Plane.lean) uses the zero Fréchet derivative of the given potential on pairs of real coordinates, with explicit source exclusions. Squared distances use the Euclidean formula.

| Step | Lean file |
| --- | --- |
| Near the center and near a simple zero | [Local](RingCount/Local.lean) |
| Compact interval estimates | [Interior](RingCount/Interior.lean) |
| Interior counts for the two rays | [Rays](RingCount/Rays.lean) |
| Exterior uniqueness and existence | [Outer](RingCount/Outer.lean) |
| Differentiation, inversion and angular reduction | [Plane](RingCount/Plane.lean), [Reduction](RingCount/Reduction.lean) |
| Polar parametrization and cardinalities | [Count](RingCount/Count.lean) |

## Reproducing the check

Use Python 3.10 or newer, Git, and the Lean 4.19.0 toolchain with Lake. From the repository root run

```sh
python verify.py
```

The script retrieves the public dependency *Critical points of the Riesz potential of a regular polygon* (anonymous manuscript and Lean library, GitHub repository [1513636235](https://api.github.com/repositories/1513636235)) at `f076f618f7148f40d696fb35103c67d0d7645d7b`. It uses the GitHub CLI for the metadata lookup if the public API returns a rate limit. An existing clean checkout at this revision can be supplied with `--polygon PATH`. No code from that library is redistributed here.

The pinned library provides the pure polygon estimates used in Section 3 of the paper. Its manifest locks mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and the other packages. The script obtains the compiled mathlib cache, then rebuilds all imported polygon modules and all local modules into a fresh directory under `tmp/`. It checks the recorded package revisions and rejects warnings and unexpected axiom lists. See [Audit.lean](Audit.lean) for the definitions, theorem statement and 11 axiom checks.

For an existing compiled Lake dependency tree at the pinned revisions, use `python verify.py --packages PATH` where PATH is the directory containing mathlib and its sibling packages. The archived run used this option and `--lean PATH` to select the executable. Only the compiled mathlib package tree and the Lean toolchain were reused.

A Lake configuration is included for editing. Run `python verify.py --prepare` first to obtain the pinned path dependency, followed by `lake exe cache get` at the project root. To build the manuscript, run `pdflatex -halt-on-error main.tex` twice in `paper/`.

OpenAI Codex assisted with the proof, formalization, literature search and manuscript. The Lean verification concerns the mathematical result. It does not establish priority.
