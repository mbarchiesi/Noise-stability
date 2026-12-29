# Verification record for 29 December 2026

This package formalises the four main theorems of the 29 December 2026
version of `Noise_stability.tex` and the additional results listed in
[README.md](README.md). The manuscript's SHA-256 digest is
`2c5365d08a567e226ad8322c2c43de3032c761824f57d72a872c13364e35cdf9`.
The [proof map](blueprint.md) and the companion report distinguish the
main theorem, supporting results, supplementary results and omissions.

## What to check in the statement

[Statements.lean](NoiseStability/Statements.lean) contains the definitions
and the eight principal statements. The source matched the target file
kept separately during the proof work. [Main.lean](NoiseStability/Main.lean)
assembles them in `NoiseStability.main_goal`. The two sharpness assertions
are outside the implication with the hypothesis `CircleRiesz`. The other
six conclusions use that hypothesis. The circular Riesz inequality, Theorem A,
is an explicit premise with no proof in this package. A list of axioms
does not reveal it. Inspect the types and the definition of `MainGoal`.

The necessity of the quartic threshold and the logarithmic obstruction
also have separate proofs without this premise. The library uses Theorem A
to prove the lower bounds. Proposition 5.1 supplies the lower endpoint
in the bound on the supremum of admissible logarithmic exponents.

## Standalone sources and builds

* The permanent working project is `~/lean/NoiseStability`.
  All builds and checks ran outside Google Drive. The project includes
  reused arguments as local sources. The root reaches all 44 library
  modules. The 22 distinct direct imports outside this tree are Mathlib
  modules. The earlier project and the manuscripts are unnecessary for
  compilation.
* Lean and Mathlib are pinned to `v4.37.0-rc1`. The Mathlib revision is
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All nine package checkouts
  were checked against the manifest. Each has its own local repository
  under this project's `.lake/packages`.
* The standalone build began with an empty project build directory and
  without an inherited `LEAN_PATH`. Lake compiled all 44 modules. After
  the absolute estimate in (6.5) was strengthened, Lake rebuilt the
  affected modules. A final build and the expanded `lake env lean Checks.lean`
  both exited with status 0. [SHA256SUMS](SHA256SUMS) covers the 45 Lean
  files and the three files specifying the toolchain and dependencies.
  All 48 digests matched before and after the final checks.
* The Lake setup files for all 44 modules listed 43 distinct project
  imports and 3,250 external modules. All 16,297 distinct artifact paths
  resolved inside this project's build tree or its own dependency tree.
  The search path contained only the project, its dependencies and the
  selected toolchain.
* A separate local verification copy used the same library sources.
  Comparing binary outputs gave different bytes for 26 of 44 compiled
  modules. The two environments gave identical Lean expression
  representations for all 857 declaration types and 120 definition
  bodies. The structural hashes of the 734 proof terms agreed as well.
  These hashes are a diagnostic. The kernel checks establish validity. The printed definitions and axiom lists from
  `Checks.lean` matched byte for byte. The archive contains only sources,
  configuration and documentation.

## Proof checks

* [Checks.lean](Checks.lean) checks the eight types, the combined theorem,
  the exponent at the threshold and a negative correlation, the two
  fixed-mass sharpness statements and the uniform quartic threshold.
  It also tests (1.7), the infimum and both constants in (5.3), the exact
  asymmetry in (6.1), both assertions in (6.5), the expanded definition
  of admissible logarithmic powers and the Gaussian projection identity
  used in §7.1. In (6.5) the constant is chosen before the mass.
* The 46 explicit axiom queries and a separate pass over all 233 public
  named theorems reported `propext`, `Classical.choice` and `Quot.sound`
  only. A separate Lean inspection with `collectAxioms` covered all 857
  project declarations, including 734 theorem declarations. It found
  no additional axiom. Private and generated declarations were included.
* Of the 44 library modules, 42 contribute declarations. The root and
  `NoiseStability.Imports` contain only imports. Traversing references
  in types and proof terms from `main_goal` reached 597 project declarations
  in 32 modules. The other results are checked through the root import.
* `lake env leanchecker -v NoiseStability` replayed all 44 modules of the
  permanent standalone build and exited with status 0. The second run,
  `lake env leanchecker -v --fresh NoiseStability`, started in an empty
  kernel environment in the verification copy and successfully replayed
  the library together with its imports (status 0).
  Both checks use Lean's kernel. No independent kernel or isolated
  Lean Comparator run was used.
* The Lean Astra source scan passed all 45 Lean files with zero blocking
  hits. Its single review item was the local probability measure instance
  in `Angular/Bathtub.lean`. Lake reported style and module-system warnings.
  The dedicated checks produced no warnings or errors.

## Correspondence with the manuscript

The main statements were read back mathematically without the manuscript,
then compared with the revised paper. A separate review compared the
statements, proofs and scope with the manuscript. These are AI reviews.
The report gives the contributor names and distinguishes the earlier proof
work from this revision.

The final Lean Astra dependency check passed 37 comparisons with no
accepted exceptions, missing theorems, open differences or placeholders.
It checks dependencies in Lean against the proof map. It cannot certify
the equivalence of prose and formal definitions.

The separate strict TeX dependency comparison exited with status 1. It
compared 11 statements with no dependency differences. Fourteen mapped
equation labels were unrecognized as theorem statements. The two results
without full entries were Corollary 7.1 and Proposition 7.2. The parser
also warned about the paragraph between Proposition 7.2 and its proof.
All 27 source labels in the map were located individually in the manuscript
and matched to their numbers in its auxiliary file.

The proof of Lemma 6.1 uses the exact asymmetry and an upper bound on the
deficit. The leading coefficient and the limit in (6.2) are outside this
formalisation. Neither example includes a finite-perimeter proof. For §7.1
the library proves the noise sensitivity comparison, the superlevel
identities and the invariance of the Gaussian integrals of base weights.
The arguments with Gaussian variation, coarea and small-time limits,
the conclusions of Corollary 7.1, the reversal in Proposition 7.2 and the
spherical examples remain outside its scope.
