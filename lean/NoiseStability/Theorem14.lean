import NoiseStability.PlanarLower
import NoiseStability.Origin
import NoiseStability.Annuli

/-!
# The global planar estimate and the two different necessary powers

Use the same exponent in the uniform estimate and its fixed-mass sharpness
statement. The examples, and hence both necessary conditions, are independent
of the circular rearrangement inequality.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

/-- The transition point belongs to the quartic regime. -/
theorem planarPower_eq_four {ρ : ℝ} (h : |ρ| ≤ 1 / Real.sqrt 2) : planarPower ρ = 4 := by
  have hs := (sq_le_sq₀ (abs_nonneg ρ) (by positivity)).mpr h
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have hd : 0 < 1 - ρ ^ 2 := by linarith
  exact max_eq_left ((div_le_iff₀ hd).mpr (by linarith))

theorem planarPower_eq_tail {ρ : ℝ} (h : 1 / Real.sqrt 2 < |ρ|) (hρ : |ρ| < 1) :
    planarPower ρ = 2 / (1 - ρ ^ 2) := by
  have hs := (sq_lt_sq₀ (by positivity) (abs_nonneg ρ)).mpr h
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  exact max_eq_right ((le_div_iff₀ hd).mpr (by linarith))

/-- Theorem 1.4(i), including both signs of the correlation. -/
theorem theorem_1_4_lower (hR : CircleRiesz) : Theorem_1_4_lower := by
  intro ρ hρ0 hρ
  rcases le_or_gt |ρ| (1 / Real.sqrt 2) with h | h
  · obtain ⟨c, hc, hlow⟩ := quartic_regime hR ρ hρ0 h
    refine ⟨c, hc, fun E hE hs => ?_⟩
    rw [planarPower_eq_four h, Real.rpow_ofNat]
    exact hlow E hE hs
  · rw [planarPower_eq_tail h hρ]
    exact beyond_lower_bound hR h hρ

/-- On the unit interval a bound at any nonpositive power implies a linear bound,
including the case of vanishing asymmetry. -/
private theorem raise_power {p : ℝ} (E : Set (Space 0)) :
    asymmetry E ^ max p 1 ≤ asymmetry E ^ p := by
  have ha : 0 ≤ asymmetry E := ENNReal.toReal_nonneg
  rcases ha.eq_or_lt with h | h
  · have hpos : 0 < max p 1 := lt_max_of_lt_right zero_lt_one
    rw [← h, Real.zero_rpow hpos.ne']
    exact Real.rpow_nonneg le_rfl _
  exact Real.rpow_le_rpow_of_exponent_ge h (planar_asymmetry_le_one E) (le_max_left _ _)

/-- Theorem 1.4(ii), second assertion. The example near the origin suffices. -/
theorem theorem_1_4_unconditional : Theorem_1_4_unconditional := by
  rintro ρ m p hρ0 hρ hm hm1 hp ⟨c, hc, hl⟩
  apply origin_sharp ρ m (max p 1) hρ0 hρ hm hm1 (lt_max_of_lt_right zero_lt_one)
    (max_lt hp (by norm_num))
  exact ⟨c, hc, fun E hE hs he =>
    (mul_le_mul_of_nonneg_left (raise_power E) hc.le).trans (hl E hE hs he)⟩

/-- Theorem 1.4(ii). Close to the origin the counterexamples are unconditional.
For the tail exponent they are only centrally symmetric. -/
theorem theorem_1_4_sharp : Theorem_1_4_sharp := by
  rintro ρ m p hρ0 hρ hm hm1 hp ⟨c, hc, hl⟩
  rcases lt_max_iff.mp hp with h4 | ht
  · apply theorem_1_4_unconditional ρ m p hρ0 hρ hm hm1 h4
    exact ⟨c, hc, fun E hE hU => hl E hE (antipodalSymm_of_unconditional hU)⟩
  · have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
    have h1 : 1 < 2 / (1 - ρ ^ 2) := (lt_div_iff₀ hd).mpr (by nlinarith [sq_nonneg ρ])
    apply annuli_sharp_all hρ hm hm1 (lt_max_of_lt_right zero_lt_one) (max_lt ht h1)
    exact ⟨c, hc, fun E hE hs he =>
      (mul_le_mul_of_nonneg_left (raise_power E) hc.le).trans (hl E hE hs he)⟩

/-- Necessity at any one mass follows from the sharp power in Theorem 1.4(ii).
It requires no rearrangement hypothesis. -/
theorem quartic_necessary {ρ m : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1)
    (hm : 0 < m) (hm1 : m < 1)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ 4 ≤ deficit ρ E) :
    |ρ| ≤ 1 / Real.sqrt 2 := by
  refine le_of_not_gt fun hlarge => ?_
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hs := (sq_lt_sq₀ (by positivity) (abs_nonneg ρ)).mpr hlarge
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs] at hs
  have hp : (4 : ℝ) < planarPower ρ := by
    rw [planarPower_eq_tail hlarge hρ]
    exact (lt_div_iff₀ hd).mpr (by linarith)
  obtain ⟨c, hc, hl⟩ := h
  apply theorem_1_4_sharp ρ m 4 hρ0 hρ hm hm1 hp
  refine ⟨c, hc, fun E hE he hmE => ?_⟩
  rw [Real.rpow_ofNat]
  exact hl E hE he hmE

/-- Fixed-mass version of the central quartic threshold. -/
theorem quartic_threshold_at_mass (hR : CircleRiesz) {ρ m : ℝ} (hρ0 : 0 < |ρ|)
    (hρ : |ρ| < 1) (hm : 0 < m) (hm1 : m < 1) :
    (∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ 4 ≤ deficit ρ E) ↔
      |ρ| ≤ 1 / Real.sqrt 2 := by
  refine ⟨quartic_necessary hρ0 hρ hm hm1, fun h => ?_⟩
  obtain ⟨c, hc, hl⟩ := quartic_regime hR ρ hρ0 h
  exact ⟨c, hc, fun E hE hs _ => hl E hE hs⟩

/-- Theorem 1.4, last sentence. Sufficiency uses the uniform bound. For necessity,
restrict any proposed uniform bound to mass one half. -/
theorem quartic_threshold (hR : CircleRiesz) : QuarticThreshold := by
  intro ρ hρ0 hρ
  refine ⟨?_, quartic_regime hR ρ hρ0⟩
  rintro ⟨c, hc, hl⟩
  exact quartic_necessary (m := 1 / 2) hρ0 hρ (by norm_num) (by norm_num)
    ⟨c, hc, fun E hE he _ => hl E hE he⟩

theorem theorem_1_4 (hR : CircleRiesz) :
    Theorem_1_4_lower ∧ Theorem_1_4_sharp ∧ Theorem_1_4_unconditional ∧ QuarticThreshold :=
  ⟨theorem_1_4_lower hR, theorem_1_4_sharp, theorem_1_4_unconditional, quartic_threshold hR⟩

end NoiseStability
