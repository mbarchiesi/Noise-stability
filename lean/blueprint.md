# Proof map for Noise_stability.tex

Manuscript of 29 December 2026. The [scope list](README.md) records the
targets separately. The table traces actual dependencies, including the
alternative arguments for the maximizer and sharpness. Suffixes refer to
the new draft. Supplemental results do not contribute to the main theorem.
Rows for §7.1 cover only the indicated steps.

The dimension is `k + 2` with `k = 0` in the plane. Unless stated otherwise,
the sets and functions are measurable and half-turn symmetric almost everywhere,
functions are nonnegative in L², the correlation has absolute value strictly
between zero and one and prescribed masses are strictly between zero and one.
The fixed-mass counterexamples are independent of Theorem A.

| ID | Kind | Statement | Source | Depends on | Lean |
|---|---|---|---|---|---|
| R | assumed | Circular Riesz inequality | Theorem A, eq:BT | — | NoiseStability.CircleRiesz |
| M | lemma | Preservation of Gaussian mass | eq:measure-preservation | — | NoiseStability.stdGauss_starSet |
| D | lemma | Equality in distribution and preservation of extended norms under the hypotheses of 1.1 | eq:norms | — | NoiseStability.starFn_identDistrib, NoiseStability.eLpNorm_starFn |
| Z | lemma | Equality at zero correlation | independence after Theorem 1.1 | D | NoiseStability.bilin_zero_starFn |
| SG | lemma | Stability is even in the correlation for central sets in all dimensions | eq:sign | — | NoiseStability.noiseStab_neg_of_central |
| C | lemma | Angular rearrangement after angle doubling | lem:angular | R | NoiseStability.Ikap_le_Ikap_starAng |
| T1 | theorem | 1.1 for functions, pairs of sets and noise stability | thm:main, eq:bilinear, eq:sets-bilinear, eq:noise | C | NoiseStability.bilin_le_bilin_starFn, NoiseStability.bilin_charFn_le, NoiseStability.theorem_1_1_bilinear, NoiseStability.theorem_1_1_sets, NoiseStability.deficit_nonneg |
| B | lemma | Angular bathtub bound and equality | lem:bathtub | — | NoiseStability.bathtub_quant, NoiseStability.re_zeta_le_tau, NoiseStability.norm_zeta_le_tau, NoiseStability.symmDiff_dblArc_null_of_re_zeta_eq |
| A | lemma | Angular gap and nonnegativity of the moment defect | lem:angular-deficit | R, B | NoiseStability.angular_deficit, NoiseStability.tau_mul_tau_sub_re_nonneg |
| G | lemma | Integrated deficit (1.11), with the two-set extension | lem:global-deficit, eq:global-deficit | A | NoiseStability.global_deficit, NoiseStability.global_deficit_self |
| T2 | theorem | 1.2 with a single angle modulo Gaussian null sets | thm:rigidity | G, B | NoiseStability.theorem_1_2 |
| E | theorem | Common rotation for two nontrivial families | Supplement to Theorem 1.2 | G, B | NoiseStability.bilinear_equality |
| V | theorem | Equality when one family is trivial almost everywhere | Supplement to Theorem 1.2 | — | NoiseStability.bilinear_trivial_slices |
| L | theorem | Both local estimates with the infimum over U × U | eq:local-stability | T1, G, B | NoiseStability.lambdaK_pos, NoiseStability.localized_quadratic, NoiseStability.localized_quartic, NoiseStability.lambdaU_pos, NoiseStability.localAsymmetry_eq_iInf |
| I | lemma | Interpolation on the uniform radial variable | eq:interpolation | — | NoiseStability.integral_le_interpolation |
| Q | lemma | Explicit quartic bound through the transition | eq:quartic-constant | T1, G, B, I | NoiseStability.quartic_lower_bound, NoiseStability.quartic_regime |
| H | theorem | 5.1 with the squared logarithm and the power-only consequence | prop:beyond, eq:beyond | T1, G, B, I | NoiseStability.beyond_log_lower_bound, NoiseStability.beyond_lower_bound |
| F | step | Exact signed integral for the planar deficit | Section 6, eq:disintegrated-bilinear | — | NoiseStability.deficit_eq_integral |
| O | lemma | Exact asymmetry of the origin example, upper bound and exclusion of powers below four | lem:quartic, eq:epsilon-asymmetry | B | NoiseStability.exists_family_sharp, NoiseStability.origin_sharp, NoiseStability.exists_family_origin |
| P | lemma | Perpendicular axes and quartic failure for unconditional sets | Supplement to Section 6 | F | NoiseStability.exists_family_fails, NoiseStability.quartic_failure |
| UP | lemma | Stronger necessary power for unconditional sets | Supplement to Section 6 | O, P | NoiseStability.unconditional_sharp |
| N | lemma | Fixed tilt for the power, logarithmically shrinking tilt for (6.5) | lem:annuli, eq:annuli | F | NoiseStability.annuli_angular, NoiseStability.annuli_sharp_all, NoiseStability.annuli_separation, NoiseStability.annuli_gap, NoiseStability.exists_family_log_annuli |
| LOG | theorem | Upper exponent obstruction at fixed mass and interval for the global supremum | End of Section 6.2 | N, H | NoiseStability.log_power_necessary_of_family, NoiseStability.log_power_necessary, NoiseStability.log_power_sup_bounds |
| K | lemma | Smoothing compactness and square identity for even sets | Section 4.4, planar argument | — | NoiseStability.compact_noise, NoiseStability.noise_dual, NoiseStability.noise_square |
| S | lemma | Split an even level set and maximize a linear score | Section 4.4, planar argument | — | NoiseStability.symmetric_slice, NoiseStability.maximize_linear |
| X | lemma | Attainment for exactly even planar representatives | Section 4.4, alternative proof | K, S | NoiseStability.even_maximum |
| T3 | theorem | 1.3 common maximizer and characterization of every central maximizer | thm:planar-maximizers | M, X, T1, T2 | NoiseStability.theorem_1_3 |
| LB | theorem | 1.4(i) a single constant at all masses | eq:planar-quartic | Q, H | NoiseStability.theorem_1_4_lower |
| U | theorem | 1.4(ii) no power below four for unconditional sets at any prescribed mass | Theorem 1.4(ii), second clause | O | NoiseStability.theorem_1_4_unconditional |
| SH | theorem | 1.4(ii) optimal power at every prescribed mass | Theorem 1.4(ii), first clause | U, N | NoiseStability.theorem_1_4_sharp |
| QT | theorem | Uniform and fixed-mass quartic threshold for central sets | Theorem 1.4, last sentence | Q, SH | NoiseStability.quartic_necessary, NoiseStability.quartic_threshold_at_mass, NoiseStability.quartic_threshold |
| T4 | theorem | 1.4 all conclusions together | thm:planar-threshold | LB, SH, U, QT | NoiseStability.theorem_1_4 |
| MAIN | theorem | Principal results with explicit premise placement | Theorems 1.1–1.4 | T1, T2, T3, LB, SH, U, QT | NoiseStability.main_goal |
| NS | lemma | Identities and comparison for noise sensitivity | Section 7.1, proof of the perimeter inequality | M, T1 | NoiseStability.noiseSensitivity_identities, NoiseStability.noiseSensitivity_starSet_le |
| BW | lemma | Restrictions, superlevels and integrals of base weights | Section 7.1, localization step | M | NoiseStability.starSet_inter_baseProjection, NoiseStability.starSet_superlevel_base_mul_charFn, NoiseStability.antipodalSymm_superlevel_base_mul_charFn, NoiseStability.map_baseProjection_restrict_starSet, NoiseStability.setLIntegral_base_starSet, NoiseStability.setIntegral_base_starSet |
| TE | lemma | Comparison of gaps and time energies | Supplementary semigroup estimate | D, T1 | NoiseStability.timeGap_starFn_le, NoiseStability.timeEnergy_starFn_le |
| FE | theorem | Semigroup integral including infinite energies and preservation of finiteness | Supplementary fractional energy estimate | TE | NoiseStability.fractionalEnergy_starFn_le, NoiseStability.fractionalEnergy_starFn_lt_top |
| FR | theorem | Equality for indicators of finite semigroup energy | Supplementary equality case | TE, M, T2 | NoiseStability.fractionalEnergy_rigidity |

## Reading the map

* C and A use different kernels. Only the inequality in R is assumed.
* T2 uses G on the diagonal. E and V are optional two-set extensions.
* K and S supply the alternative existence proof X in the plane.
* L takes the infimum over U itself. The compact superset gives positivity.
* F derives a signed integral from disintegration. O compares nonnegative
  integrals before subtraction. N uses F and the geometry of double arcs.
* The necessity in QT follows from SH at exponent four. U uses O alone.
  Neither one uses P or UP. The LOG upper bound uses N alone. H supplies
  the lower endpoint under R.
* MAIN keeps both parts of sharpness outside the implication with premise R.
  NS and BW support §7.1. Neither a BV theorem nor the conclusions of
  Proposition 7.2 are claimed. TE, FE and FR are supplementary results.
