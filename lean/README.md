# Gaussian noise stability under double-arc rearrangement

Lean 4 formalisation of **Theorems 1.1–1.4** for the
[manuscript](../Noise_stability.pdf) dated 29 December 2026. Other results include the local estimates with the exact
infimum in (5.3), the logarithmic gain of Proposition 5.1 and the bounds on
the supremum of admissible logarithmic powers at the end of §6.2.

Start with [the statements](NoiseStability/Statements.lean) and
[the combined proof](NoiseStability/Main.lean). The [proof map](blueprint.md)
links the manuscript to Lean declarations. The [verification record](verification.md)
describes the checks and their limits. The [report](../Lean_formalisation_report.pdf)
presents the formalisation in mathematical language.

## Reproduce the checks

Start in this directory, which contains the project's `lakefile.toml`,
with Lean's `elan` installed.

The project pins Lean and Mathlib to v4.37.0-rc1. On a new machine allow
room for the Mathlib cache. The first command is for a new installation.

```sh
lake exe cache get
export LEAN_NUM_THREADS=1
lake build
lake env lean Checks.lean
lake env leanchecker -v NoiseStability
lake env leanchecker -v --fresh NoiseStability
```

The optional thread limit keeps memory use down. The last two commands
replay proofs in Lean's kernel. The second replay includes imported declarations.
Check the source files with `shasum -a 256 -c SHA256SUMS`.

## Local sources

The package includes the Lean sources of the arguments reused from the
earlier paper. Every `import NoiseStability.…` resolves inside the current
project. The only other direct imports are Mathlib modules. The old project
and manuscript files can be absent during the build.

The angular and Gaussian theory, Theorems 1.1 and 1.2 and the quartic
argument include proofs developed for the November manuscript. The former
Theorem 1.3 on the quartic estimate supplied the basis of
[PlanarLower](NoiseStability/PlanarLower.lean) and [Origin](NoiseStability/Origin.lean).
The present Theorem 1.3 is about maximizers. Its proof is in
[Maximizers](NoiseStability/Maximizers.lean).

The two examples in §6 are the ones used by the current main theorem.
[RadialBands](NoiseStability/RadialBands.lean) contains the general Gaussian
coordinate and angular calculations. The supplementary perpendicular-axis
construction is in a separate module outside the imports of `NoiseStability.Main`.

## The external premise

As in the previous formalization, Theorem A, equation (3.1), is the explicit
proposition `NoiseStability.CircleRiesz`. No proof of this circular rearrangement
inequality is included. The proof of `main_goal` has the following structure.

```lean
(CircleRiesz → Theorem_1_1_bilinear ∧ Theorem_1_1_sets ∧ Theorem_1_2 ∧
  Theorem_1_3 ∧ Theorem_1_4_lower ∧ QuarticThreshold) ∧
  Theorem_1_4_sharp ∧ Theorem_1_4_unconditional
```

The two exclusions of smaller powers, necessity of the quartic threshold,
the upper bound on logarithmic powers and attainment for exactly even
planar sets are independent of this premise.

The applicable periodic inequality appears in
[Cabré, Csató and Mas, Theorem 4.1, p. 21](https://arxiv.org/pdf/2404.06462#page=21).
Take the periodic kernel g(t) = h(cos t). It is even and nonincreasing on
(0, π). The monotonicity of the real-valued h on [−1, 1] also gives boundedness
there. Lean uses Lebesgue measure on (−π, π] on both sides, so the common
factor from normalizing both integrals cancels. Only the inequality is used.
The project proves the required rigidity statements using angular moments.

## Inventory of results

All names below belong to `NoiseStability`. Import `NoiseStability` for the
entire library or `NoiseStability.Main` for the four principal theorems.

| Manuscript | Conclusion | Lean declaration |
|---|---|---|
| 1.1 | Bilinear comparison of functions in every dimension n ≥ 2 | `theorem_1_1_bilinear` |
| 1.1 | Comparison of two sets and the diagonal case | `theorem_1_1_sets` |
| 1.2 | Equality iff one rotation works almost everywhere | `theorem_1_2` |
| 1.3 | A common planar maximizer at every prescribed mass and rigidity for every central maximizer | `theorem_1_3` |
| 1.4(i) | Lower bound with a constant uniform in the mass and exponent max{4, 2/(1−ρ²)} | `theorem_1_4_lower` |
| 1.4(ii) | Every smaller exponent fails at each prescribed mass | `theorem_1_4_sharp` |
| 1.4(ii), second clause | At every prescribed mass, no power below four works on unconditional sets | `theorem_1_4_unconditional` |
| 1.4, conclusion | A single quartic bound for all centrally symmetric planar sets holds iff 0 < ∣ρ∣ ≤ 1/√2, in the stated correlation range | `quartic_threshold` |
| (1.7) | Invariance under changing the sign of ρ for sets invariant under full central inversion a.e. | `noiseStab_neg_of_central` |
| §2 and ρ = 0 | Equidistribution, extended norms and independence under the function hypotheses of 1.1 | `starFn_identDistrib`, `eLpNorm_starFn`, `bilin_zero_starFn` |
| Lemmas 3.1 and 4.1–4.3 | Angular comparison, moment stability, angular and integrated deficit | `Ikap_le_Ikap_starAng`, `bathtub_quant`, `angular_deficit`, `global_deficit_self` |
| (5.3) | Local asymmetry as an infimum of angular integrals, positivity of the weight, both local bounds | `localAsymmetry_eq_iInf`, `lambdaU_pos`, `localized_quartic`, `localized_quadratic` |
| (5.8), Proposition 5.1 | Explicit quartic constant and additional log²(e/𝒜) factor at large correlation | `quartic_lower_bound`, `beyond_log_lower_bound` |
| Lemma 6.1, in part | Exact asymmetry, upper bound of order ε⁸ for the deficit | `exists_family_origin` |
| Lemma 6.2, estimates (6.5) | Exact asymmetry 2h/log(1/h) and the absolute deficit estimate with a constant uniform in the mass | `exists_family_log_annuli` |
| End of §6.2 | Logarithmic powers are bounded above by 2ν even at fixed mass. The global supremum belongs to [2,2ν] | `log_power_necessary`, `log_power_sup_bounds` |
| Proof of Corollary 7.1, in part | Noise sensitivity, rearranged superlevels of weighted indicators, equality of projected Gaussian measures and integrals of base weights | `noiseSensitivity_identities`, `noiseSensitivity_starSet_le`, `starSet_superlevel_base_mul_charFn`, `map_baseProjection_restrict_starSet`, `setIntegral_base_starSet` |

## Changes from the 25 December draft

* Part 1.4(ii) now includes the unconditional obstruction below four.
  Part (iii) has disappeared. The type `Theorem_1_4_unconditional` uses
  `p < 4`. The proof uses the origin example alone. `QuarticThreshold`
  concerns a uniform bound for all centrally symmetric sets.
  `quartic_threshold_at_mass` gives the corresponding fixed-mass result.
* [LocalStability](NoiseStability/LocalStability.lean) takes the infimum
  over U × U for measurable U of positive measure. A compact envelope
  with positive radii ensures strict positivity. This can improve the
  previous constant based on the envelope itself.
* [ArcSeparation](NoiseStability/ArcSeparation.lean) proves the angular
  triangle inequality used in Lemma 6.2. [AnnuliAngular](NoiseStability/AnnuliAngular.lean)
  retains the area factor t² in the angular gain. [Annuli](NoiseStability/Annuli.lean)
  proves (6.5) with t = 1/log(1/h). [LogPowers](NoiseStability/LogPowers.lean)
  combines that family with Proposition 5.1.
* The two-set equality cases, the stronger unconditional example and the
  fractional energy comparison are supplemental library results. Import
  `NoiseStability` to access `bilinear_equality`, `bilinear_trivial_slices`,
  `unconditional_sharp`, `quartic_failure` and `fractionalEnergy_rigidity`.
  They are outside the statement of `main_goal`.

## Conventions and proof choices

* **Representatives.** The space is ℂ × (Fin k → ℝ) with the standard product
  Gaussian, so n = k + 2. Measurability is Borel. Nonnegativity and the two
  coordinate reflections in `Unconditional` hold pointwise on the chosen
  representatives. Half-turn symmetry and equality up to rotation hold
  Gaussian-almost everywhere. The two perpendicular axes in 1.3 are encoded
  by a rotation of an unconditional representative. The angular measure is
  normalized except in the definitions using angular length and in Theorem A.
  The set construction excludes radius zero. For an infinite layer measure
  Lean's `toReal` returns zero. The equidistribution proof covers this
  convention under the hypotheses of 1.1.
* **Attainment.** [Maximizers](NoiseStability/Maximizers.lean) first constructs
  a maximizer among exactly even planar sets. Smooth a maximizing sequence
  at correlation √|ρ| and extract a pointwise convergent subsequence by
  weak-star compactness, testing against Mehler densities. The square identity
  identifies the supremum with the squared L² norm of the limit g. Maximize
  the linear score obtained by smoothing g, splitting a level set radially
  to obtain precisely the requested mass. Duality and 2ab ≤ a² + b² give
  attainment. Applying 1.1 and 1.2 gives 1.3.
* **Large correlation.** [PlanarLower](NoiseStability/PlanarLower.lean) cuts
  off the uniform radial variable q below 𝒜/2. For s = ρ²/(1−ρ²)−1 positive,
  it compares 𝒜ˢ log(e/𝒜) min(q,1−q) to a constant times the radial weight
  on the remaining interval. This yields Proposition 5.1 with a different
  admissible constant. Vanishing asymmetry is treated separately.
* **Sharpness.** For the power alone, fix the proposed exponent and
  choose the tilt small enough to absorb a loss strictly less than the
  exponent gap. The stronger logarithmic result uses the shrinking tilt
  in the manuscript. Both constructions work at each prescribed mass.

## Limits of this formalisation

Theorem A remains a premise. The proof of Theorem 1.3 is planar and
does not formalise the higher-dimensional remarks on coordinate axes.
For Lemma 6.1, the leading term of the deficit and the limiting quartic
ratio are outside scope. Neither example includes a proof of finite
Gaussian perimeter. The variation and coarea arguments for Corollary
7.1, the counterexample in Proposition 7.2 and the final discussion of
spherical caps are outside scope. See [verification.md](verification.md)
for the source fingerprint and the distinction between proof checking
and correspondence to the paper.
