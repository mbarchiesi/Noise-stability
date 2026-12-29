import NoiseStability

/-! Run with `lake env lean Checks.lean` after building the library. -/

open NoiseStability MeasureTheory Set
open scoped ENNReal

example : CircleRiesz → Theorem_1_1_bilinear := theorem_1_1_bilinear
example : CircleRiesz → Theorem_1_1_sets := theorem_1_1_sets
example : CircleRiesz → Theorem_1_2 := theorem_1_2
example : CircleRiesz → Theorem_1_3 := theorem_1_3
example : CircleRiesz → Theorem_1_4_lower := theorem_1_4_lower
example : Theorem_1_4_sharp := theorem_1_4_sharp
example : Theorem_1_4_unconditional := theorem_1_4_unconditional
example : CircleRiesz → QuarticThreshold := quartic_threshold
example : MainGoal := main_goal

-- The two formulas coincide at the transition. Check both signs and the tail.
example : planarPower (1 / Real.sqrt 2) = 4 :=
  planarPower_eq_four (by rw [abs_of_pos (by positivity : 0 < 1 / Real.sqrt 2)])
example : planarPower (1 / 2) = 4 := by norm_num [planarPower, max_def]
example : planarPower (-4 / 5) = 50 / 9 := by norm_num [planarPower, max_def]

-- One constant works for arbitrary masses.
example (h : CircleRiesz) {ρ : ℝ} (h₀ : 0 < |ρ|) (h₁ : |ρ| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      c * asymmetry E ^ max 4 (2 / (1 - ρ ^ 2)) ≤ deficit ρ E :=
  theorem_1_4_lower h ρ h₀ h₁

-- At correlation -4/5, a fifth power fails even at mass 1/2.
example : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E →
    AntipodalSymm (charFn E) → stdGauss 0 E = ENNReal.ofReal (1 / 2) →
    c * asymmetry E ^ (5 : ℝ) ≤ deficit (-4 / 5) E :=
  theorem_1_4_sharp _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [planarPower, max_def])

-- Both fixed-mass exclusions follow from the conjunction without Theorem A.
-- These explicit types also check that the exponents are real, not natural.
example {ρ m p : ℝ} (h₀ : 0 < |ρ|) (h₁ : |ρ| < 1) (hm : 0 < m) (hm' : m < 1)
    (hp : p < 4) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → Unconditional E →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E :=
  main_goal.2.2 ρ m p h₀ h₁ hm hm' hp

example {ρ m p : ℝ} (h₀ : 0 < |ρ|) (h₁ : |ρ| < 1) (hm : 0 < m) (hm' : m < 1)
    (hp : p < max 4 (2 / (1 - ρ ^ 2))) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E :=
  main_goal.2.1 ρ m p h₀ h₁ hm hm' hp

-- The final sentence quantifies over all centrally symmetric sets with one constant.
example (h : CircleRiesz) {ρ : ℝ} (h₀ : 0 < |ρ|) (h₁ : |ρ| < 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      c * asymmetry E ^ 4 ≤ deficit ρ E) ↔ |ρ| ≤ 1 / Real.sqrt 2 :=
  (main_goal.1 h).2.2.2.2.2 ρ h₀ h₁

-- No circular inequality is needed to rule out the fourth power at a single mass.
example : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E →
    AntipodalSymm (charFn E) → stdGauss 0 E = ENNReal.ofReal (1 / 2) →
    c * asymmetry E ^ 4 ≤ deficit (-4 / 5) E := by
  intro hl
  have ht := quartic_necessary (ρ := -4 / 5) (m := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl
  have hp := planarPower_eq_four ht
  norm_num [planarPower, max_def] at hp

-- In (5.3) the infimum is taken over U itself, not just a compact envelope.
example (hR : CircleRiesz) {k : ℕ} {ρ : ℝ} (h₀ : 0 < |ρ|) (h₁ : |ρ| < 1)
    {E : Set (Space k)} (hE : MeasurableSet E) (hes : AntipodalSymm (charFn E))
    {K U : Set (ℝ × (Fin k → ℝ))} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u.1)
    (hU : MeasurableSet U) (hsub : U ⊆ K) (hu : 0 < baseMeas k U) :
    let l := sInf ((fun p => Lam ρ p.1 p.2) '' (U ×ˢ U))
    0 < l ∧ 2 * l / (Real.pi ^ 2 * (baseMeas k).real U ^ 2) *
      localAsymmetry E U ^ 4 ≤ deficit ρ E ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      (∀ᵐ u ∂(baseMeas k).restrict U, mass (sliceSet E u) ∈ Icc δ (1 - δ)) →
      2 * l * tau δ ^ 2 * localAsymmetry E U ^ 2 ≤ deficit ρ E :=
  ⟨lambdaU_pos h₀ h₁ hK hpos hsub hu, localized_quartic hR h₀ h₁ hE hes hK hpos hU hsub hu,
    fun _ => localized_quadratic hR h₀ h₁ hE hes hK hpos hU hsub hu⟩

-- Attainment for exactly even representatives needs no rearrangement premise.
example {ρ : ℝ} (hρ : |ρ| < 1) :
    ∃ U : Set (Space 0), MeasurableSet U ∧ (∀ x, -x ∈ U ↔ x ∈ U) ∧ (stdGauss 0).real U = 1 / 2 ∧
      ∀ H : Set (Space 0), MeasurableSet H → (∀ x, -x ∈ H ↔ x ∈ H) →
        (stdGauss 0).real H = 1 / 2 → noiseStab ρ H ≤ noiseStab ρ U :=
  even_maximum hρ (by norm_num) (by norm_num)

-- Equation (1.7) uses negation of the whole space, including the transverse variables.
example {k : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) {E : Set (Space k)} (hE : MeasurableSet E)
    (hs : ∀ᵐ p ∂stdGauss k, charFn E (-p) = charFn E p) :
    noiseStab (-ρ) E = noiseStab ρ E :=
  noiseStab_neg_of_central hρ hE hs

-- Lemma 6.1, the identity in (6.1) and the upper bound needed for the sharp power.
example {ρ M : ℝ} (h₀ : 0 < |ρ|) (h₁ : |ρ| < 1) (hm : 0 < M) (hm' : M < 1) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ E : Set (Space 0), MeasurableSet E ∧ Unconditional E ∧
        stdGauss 0 E = ENNReal.ofReal M ∧ asymmetry E = (1 - Real.exp (-(ε ^ 2) / 2)) / 2 ∧
        deficit ρ E ≤ C * ε ^ 8 :=
  exists_family_origin h₀ h₁ hm hm'

-- In (6.5), C is chosen before the mass and the estimate bounds both signs of the deficit.
example {ρ : ℝ} (hρ : |ρ| < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → M < 1 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
        ∃ E : Set (Space 0), MeasurableSet E ∧ AntipodalSymm (charFn E) ∧
          stdGauss 0 E = ENNReal.ofReal M ∧ asymmetry E = 2 * h / Real.log (1 / h) ∧
          |deficit ρ E| ≤ C * h ^ (2 / (1 - ρ ^ 2)) / Real.log (1 / h) ^ 2 :=
  exists_family_log_annuli hρ

-- End of §6.2. Test the set of logarithmic powers with its quantifiers expanded.
example (hA : CircleRiesz) {ρ : ℝ} (ht : 1 / Real.sqrt 2 < |ρ|) (hρ : |ρ| < 1) :
    sSup {b : ℝ | ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E →
      AntipodalSymm (charFn E) → 0 < asymmetry E →
      c * asymmetry E ^ (2 / (1 - ρ ^ 2)) * Real.log (Real.exp 1 / asymmetry E) ^ b ≤
        deficit ρ E} ∈ Icc 2 (2 * (ρ ^ 2 / (1 - ρ ^ 2))) :=
  log_power_sup_bounds hA ht hρ

-- Localization in §7.1 preserves the projected Gaussian volume measures.
example {k : ℕ} {E : Set (Space k)} (hE : MeasurableSet E) :
    ((stdGauss k).restrict (starSet E)).map (fun p => (‖p.1‖, p.2)) =
      ((stdGauss k).restrict E).map (fun p => (‖p.1‖, p.2)) :=
  map_baseProjection_restrict_starSet hE

#print CircleRiesz
#print AntipodalSymm
#print Unconditional
#print starSet
#print starFn
#print asymmetry
#print planarPower
#print Theorem_1_1_bilinear
#print Theorem_1_1_sets
#print Theorem_1_2
#print Theorem_1_3
#print Theorem_1_4_lower
#print Theorem_1_4_sharp
#print Theorem_1_4_unconditional
#print QuarticThreshold
#print MainGoal

#print axioms theorem_1_1_bilinear
#print axioms theorem_1_1_sets
#print axioms theorem_1_2
#print axioms theorem_1_3
#print axioms theorem_1_4_lower
#print axioms theorem_1_4_sharp
#print axioms theorem_1_4_unconditional
#print axioms quartic_threshold
#print axioms theorem_1_4
#print axioms main_goal
#print axioms even_maximum
#print axioms starFn_identDistrib
#print axioms eLpNorm_starFn
#print axioms bilin_zero_starFn
#print axioms bilinear_equality
#print axioms bilinear_trivial_slices
#print axioms lambdaK_pos
#print axioms localized_quadratic
#print axioms localized_quartic
#print axioms quartic_lower_bound
#print axioms beyond_log_lower_bound
#print axioms origin_sharp
#print axioms quartic_failure
#print axioms annuli_sharp_all
#print axioms noiseSensitivity_starSet_le
#print axioms timeEnergy_starFn_le
#print axioms fractionalEnergy_starFn_le
#print axioms fractionalEnergy_starFn_lt_top
#print axioms fractionalEnergy_rigidity
#print axioms noiseSensitivity_identities
#print axioms quartic_necessary
#print axioms quartic_threshold_at_mass
#print axioms noiseStab_neg_of_central
#print axioms lambdaU_pos
#print axioms localAsymmetry_eq_iInf
#print axioms exists_family_origin
#print axioms annuli_separation
#print axioms annuli_gap
#print axioms exists_family_log_annuli
#print admissibleLogPowers
#print axioms log_power_necessary
#print axioms log_power_sup_bounds
#print axioms starSet_superlevel_base_mul_charFn
#print axioms antipodalSymm_superlevel_base_mul_charFn
#print axioms map_baseProjection_restrict_starSet
#print axioms setLIntegral_base_starSet
#print axioms setIntegral_base_starSet
