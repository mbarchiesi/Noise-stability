# Gaussian noise stability under double-arc rearrangement: Lean formalization

Lean 4 / Mathlib formalization of the paper

> M. Barchiesi, *Gaussian noise stability under double-arc rearrangement*,
> preprint (2026), <https://cvgmt.sns.it/paper/8401/>.

The repository contains the paper (version of 29 December 2026, PDF and TeX
source), a report on what the Lean development verifies, and the Lean package:

| Paper | Report on the formalization | Lean package | Statements to read |
|---|---|---|---|
| [PDF](Noise_stability.pdf), [TeX](Noise_stability.tex) | [PDF](Lean_formalisation_report.pdf), [TeX](Lean_formalisation_report.tex) | [`lean/`](lean), library `NoiseStability` | [`Statements.lean`](lean/NoiseStability/Statements.lean) |

## What is formalized

[`Statements.lean`](lean/NoiseStability/Statements.lean) defines the objects of
the paper and states its four main theorems as eight propositions in the
namespace `NoiseStability`. Apart from
[`Imports.lean`](lean/NoiseStability/Imports.lean), a list of Mathlib modules,
it imports nothing. The proposition `MainGoal` combines the eight statements,
and [`Main.lean`](lean/NoiseStability/Main.lean) proves

```lean
theorem NoiseStability.main_goal : NoiseStability.MainGoal
```

from the library `NoiseStability`. Six of the eight statements take one result
from the literature, Theorem A of the paper, as an explicit premise. The two
sharpness statements of Theorem 1.4(ii) take no premise.

In the table `0 < |ρ| < 1`, `F_ρ` is the Gaussian noise stability and `𝓑_ρ`
its bilinear form, `⋆` is the double-arc rearrangement,
`Δ_ρ(E) = F_ρ(E⋆) − F_ρ(E)` is the deficit, and `𝒜(E)` is the Gaussian measure
of the symmetric difference between `E` and the nearest rotation of `E⋆`.

| Paper | Name in `Statements.lean` | Assumed results in its hypotheses |
|---|---|---|
| Theorem 1.1, inequality (1.3): `𝓑_ρ(f, g) ≤ 𝓑_ρ(f⋆, g⋆)` for nonnegative half-turn symmetric `f, g ∈ L²(γₙ)`, in every dimension `n ≥ 2` | `Theorem_1_1_bilinear` | Theorem A |
| Theorem 1.1, inequalities (1.4) and (1.5): `𝓑_ρ(𝟙_E, 𝟙_H) ≤ 𝓑_ρ(𝟙_E⋆, 𝟙_H⋆)` and `F_ρ(E) ≤ F_ρ(E⋆)` for half-turn symmetric sets | `Theorem_1_1_sets` | Theorem A |
| Theorem 1.2, equivalence (1.6): `F_ρ(E) = F_ρ(E⋆)` if and only if `E` is a rotation of `E⋆` modulo null sets | `Theorem_1_2` | Theorem A |
| Theorem 1.3: in the plane, for every measure `M ∈ (0, 1)`, an unconditional set attains the maximum of `F_ρ` among the centrally symmetric sets of measure `M`, and every centrally symmetric maximizer is a rotation of its rearrangement | `Theorem_1_3` | Theorem A |
| Theorem 1.4(i), estimate (1.9): `Δ_ρ(E) ≥ C_ρ 𝒜(E)^p` with `p = max{4, 2/(1 − ρ²)}` for every centrally symmetric set in the plane | `Theorem_1_4_lower` | Theorem A |
| Theorem 1.4(ii): the power in (1.9) cannot be lowered, at any prescribed measure `M ∈ (0, 1)` | `Theorem_1_4_sharp` | none |
| Theorem 1.4(ii): no power below four is possible for unconditional sets, at any prescribed measure `M ∈ (0, 1)` | `Theorem_1_4_unconditional` | none |
| Theorem 1.4, last assertion: the deficit controls the fourth power of the asymmetry of all centrally symmetric sets if and only if `\|ρ\| ≤ 1/√2` | `QuarticThreshold` | Theorem A |

The proposition `MainGoal` keeps the two sharpness statements outside the
implication:

```lean
(CircleRiesz → Theorem_1_1_bilinear ∧ Theorem_1_1_sets ∧ Theorem_1_2 ∧
  Theorem_1_3 ∧ Theorem_1_4_lower ∧ QuarticThreshold) ∧
  Theorem_1_4_sharp ∧ Theorem_1_4_unconditional
```

The [README of the Lean package](lean/README.md) lists the other results of the
paper that the library proves, the conventions of the formalization, the
choices made in the proofs and what is outside the formalization. The
[proof map](lean/blueprint.md) links each result of the paper to its Lean
declarations. The report covers the same ground in mathematical language.

Of Section 7 of the paper, on the Gaussian perimeter, the library proves two
steps of the proof of Corollary 7.1: the comparison of the noise sensitivities
and the identities used in the localization. The conclusions of Corollary 7.1
and Proposition 7.2 are not formalized.

### External input

Theorem A, `CircleRiesz`, is the Riesz rearrangement inequality on the circle
of Baernstein–Taylor and Friedberg–Luttinger, inequality (3.1) of the paper:
for nonnegative `A, B ∈ L¹(𝕋)` and a nondecreasing `h : [−1, 1] → [0, ∞)`,

```text
∫∫ A(q) B(p) h(cos(q − p)) dq dp  ≤  ∫∫ A♯(q) B♯(p) h(cos(q − p)) dq dp,
```

where `♯` is the symmetric decreasing rearrangement on the circle. Lean states
it with Lebesgue measure on one period, for a measurable `h : ℝ → ℝ` that is
nonnegative and nondecreasing on `[−1, 1]`. It appears as an explicit
hypothesis in the type of `MainGoal`, never as an axiom, and the package
contains no proof of it. The section
[The external premise](lean/README.md#the-external-premise) of the package
README says where the inequality is found in the literature.

## Checking the formalization

Install [elan](https://github.com/leanprover/elan), clone this repository and
run

```sh
cd lean
lake exe cache get        # precompiled Mathlib
lake build
lake env lean Checks.lean
```

[`Checks.lean`](lean/Checks.lean) checks the types of the eight statements and
of `main_goal`, tests formulas of the paper on the Lean definitions, prints the
main definitions and prints the axioms behind `main_goal` and 45 other results.
Every axiom line should list only `propext`, `Classical.choice` and
`Quot.sound`. To print the axioms of the main theorem alone, run

```sh
lake env lean --stdin <<'LEAN'
import NoiseStability.Main
#print axioms NoiseStability.main_goal
LEAN
```

Mathlib takes several GB of disk space. The section
[Reproduce the checks](lean/README.md#reproduce-the-checks) of the package
README adds the two commands that replay the proofs in Lean's kernel.
[`verification.md`](lean/verification.md) records the checks that were run on
these sources and their limits, and [`SHA256SUMS`](lean/SHA256SUMS) holds the
digests of the 45 Lean files and of the three files that pin the toolchain and
the dependencies.

To trust a result one needs to read `Statements.lean` and the statement of
`main_goal` in `Main.lean`. The Lean kernel checks the proof. Since
`CircleRiesz` is a hypothesis and not an axiom, the axiom list does not show
it: it is visible in the type of `MainGoal`. The workflow in
`.github/workflows/ci.yml` compares the sources with the digests, scans them
for `sorry` and other escape hatches, builds the package, runs `Checks.lean`
and checks the axioms of `main_goal`.

The report was written for an archive of the sources named
`NoiseStability.zip`. The folder `lean/` has the content of that archive, and
the build instructions of the report apply to it.

## Toolchain

Lean `v4.37.0-rc1` and Mathlib `v4.37.0-rc1` (commit `31ce06e`), pinned in
`lean/lean-toolchain` and `lean/lake-manifest.json`. Mathlib is the only direct
dependency. The package has 45 Lean files and about 9,400 lines.

## Repository layout

```text
Noise_stability.pdf                 the paper
Noise_stability.tex
Lean_formalisation_report.pdf       report on the formalization
Lean_formalisation_report.tex
lean/                               Lake package
├── NoiseStability.lean             root of the library
├── NoiseStability/                 the library
│   ├── Statements.lean             definitions and the eight statements
│   └── Main.lean                   proof of main_goal
├── Checks.lean                     checks of the statements and of the axioms
├── blueprint.md                    proof map from the paper to the Lean declarations
├── verification.md                 record of the checks and of their limits
├── SHA256SUMS                      digests of the Lean and configuration files
└── README.md                       guide to the statements and proofs
.github/                            continuous integration
```

## Use of AI

The Lean code was written by AI agents.

- GPT-6.2 Sol wrote the proofs of the angular and Gaussian lemmas, of
  Theorems 1.1 and 1.2, of the quartic estimate and of the example near the
  origin. For these proofs Claude Fable 5.2 (Anthropic) formulated the
  statements, divided the proofs into lemmas and checked the files against
  their statements.
- A Codex coordinator with GPT-6.3 Astra agents adapted the definitions and the
  statements to the present version of the paper, proved Theorem 1.3, the local
  estimates, the bound at large correlation, the estimates for the adjacent
  annuli and the bounds on the logarithmic exponents, and assembled
  `main_goal`.

The last section of the report gives the details, including the reviews by
other models. The comparisons between the formal statements and the paper
recorded in [`verification.md`](lean/verification.md) were made by AI systems.
The role of AI in the mathematics is described in the paper itself. The
correctness of the proofs is checked by the Lean kernel.

## License

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE)
and [`NOTICE`](NOTICE).

## Citation

```bibtex
@misc{Barchiesi2026NoiseStability,
  author = {Barchiesi, Marco},
  title  = {Gaussian noise stability under double-arc rearrangement},
  year   = {2026},
  note   = {Preprint},
  url    = {https://cvgmt.sns.it/paper/8401/}
}
```

The same reference is in [`CITATION.cff`](CITATION.cff).
