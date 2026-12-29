import NoiseStability.Angular.Defs

/-!
# Moments of double arcs
-/

open MeasureTheory Set Real

namespace NoiseStability

/-- The angular measure is a probability measure. -/
theorem angMeas_univ : angMeas univ = 1 := by
  rw [angMeas, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

theorem measurableSet_dblArc (θ m : ℝ) : MeasurableSet (dblArc θ m) := by
  have h : Continuous (fun x : ℝ => Real.arccos |Real.cos (x - θ)|) := by fun_prop
  exact (isOpen_lt h continuous_const).measurableSet

private theorem dblArc_inter_period (θ m : ℝ) (hm : m ≤ 1) :
    Ioc (θ - π / 2) (θ - π / 2 + π) ∩ dblArc θ m =
      Ioo (θ - π * m / 2) (θ + π * m / 2) := by
  have hr : π * m / 2 ≤ π / 2 := by
    linarith [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]
  have hmem (x : ℝ) (hx : x ∈ Ioc (θ - π / 2) (θ - π / 2 + π)) :
      x ∈ dblArc θ m ↔ x ∈ Ioo (θ - π * m / 2) (θ + π * m / 2) := by
    have hcenter : x - θ ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have habs : |x - θ| ≤ π / 2 := abs_le.mpr hcenter
    change Real.arccos |Real.cos (x - θ)| < π * m / 2 ↔ _
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hcenter), ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos]), abs_lt]
    change _ ↔ θ - π * m / 2 < x ∧ x < θ + π * m / 2
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
  ext x
  constructor
  · rintro ⟨hx, hArc⟩
    exact (hmem x hx).mp hArc
  · intro hx
    have hx' : x ∈ Ioc (θ - π / 2) (θ - π / 2 + π) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨hx', (hmem x hx').mpr hx⟩

private theorem integral_dblArc_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f π) :
    (∫ x in dblArc θ m, f x ∂angMeas) =
      π⁻¹ • (∫ x in θ - π * m / 2..θ + π * m / 2, f x) := by
  let g := (dblArc θ m).indicator f
  have hArc := measurableSet_dblArc θ m
  have hg : Function.Periodic g π := by
    intro x
    have hmem : x + π ∈ dblArc θ m ↔ x ∈ dblArc θ m := by
      change Real.arccos |Real.cos (x + π - θ)| < π * m / 2 ↔
        Real.arccos |Real.cos (x - θ)| < π * m / 2
      rw [show x + π - θ = x - θ + π by ring, Real.cos_add_pi, abs_neg]
    by_cases hx : x ∈ dblArc θ m
    · simpa only [g, indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)] using hp x
    · simp [g, hmem, hx]
  have hgInt (a b : ℝ) : IntervalIntegrable g volume a b := by
    apply intervalIntegrable_iff.mpr
    exact (integrable_indicator_iff hArc).mpr
      (hf.intervalIntegrable (μ := volume) a b).def'.integrable.integrableOn
  have hdouble : (∫ x in 0..2 * π, g x) = (∫ x in 0..π, g x) + ∫ x in 0..π, g x := by
    simpa only [two_mul, zero_add] using hg.intervalIntegral_add_eq_add 0 π hgInt
  have hsingle : (∫ x in 0..π, g x) = ∫ x in θ - π * m / 2..θ + π * m / 2, f x := by
    have hperiod := hg.intervalIntegral_add_eq 0 (θ - π / 2)
    rw [zero_add] at hperiod
    rw [hperiod, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
      θ - π / 2 ≤ θ - π / 2 + π)]
    change (∫ x in Ioc (θ - π / 2) (θ - π / 2 + π), (dblArc θ m).indicator f x) = _
    rw [setIntegral_indicator hArc, dblArc_inter_period θ m h1,
      intervalIntegral.integral_of_le (by linarith [mul_nonneg Real.pi_pos.le h0] :
        θ - π * m / 2 ≤ θ + π * m / 2), integral_Ioc_eq_integral_Ioo]
  have hscale : (2 * π)⁻¹ * 2 = π⁻¹ := by field_simp [Real.pi_ne_zero]
  rw [← integral_indicator hArc, angMeas, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
  change (2 * π)⁻¹ • (∫ x in Ioc 0 (2 * π), g x) = _
  rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * π), hdouble, hsingle,
    ← two_smul ℝ, smul_smul, hscale]

/-- `σ(D_{θ,m}) = m` for `0 ≤ m ≤ 1`. -/
theorem mass_dblArc (θ : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : mass (dblArc θ m) = m := by
  calc
    mass (dblArc θ m) = ∫ _ in dblArc θ m, (1 : ℝ) ∂angMeas := by
      simp [mass, Measure.real, MeasureTheory.integral_const]
    _ = m := by
      rw [integral_dblArc_periodic θ h0 h1 continuous_const (fun _ => rfl)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hlength : θ + π * m / 2 - (θ - π * m / 2) = π * m := by ring
      rw [hlength, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

private noncomputable def angularExp (x : ℝ) : ℂ := Complex.exp (2 * x * Complex.I)

private theorem continuous_angularExp : Continuous angularExp := by
  unfold angularExp
  fun_prop

private theorem angularExp_add (θ x : ℝ) : angularExp (θ + x) = angularExp θ * angularExp x := by
  simp only [angularExp, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private theorem integral_angularExp_centered (θ r : ℝ) :
    (∫ x in θ - r..θ + r, angularExp x) = angularExp θ * (Real.sin (2 * r) : ℂ) := by
  have htranslate := intervalIntegral.integral_comp_add_left (a := -r) (b := r) angularExp θ
  rw [← sub_eq_add_neg] at htranslate
  rw [← htranslate]
  simp_rw [angularExp_add, intervalIntegral.integral_const_mul]
  have hscaled : (∫ x in -r..r, angularExp x) =
      (2 : ℝ)⁻¹ • (2 * (Real.sin (2 * r) : ℂ)) := by
    have h := intervalIntegral.integral_comp_mul_left (a := -r) (b := r)
      (fun t : ℝ => Complex.exp (t * Complex.I)) (c := 2) (by norm_num)
    rw [mul_neg, integral_exp_mul_I_eq_sin] at h
    simpa only [angularExp, Complex.ofReal_mul, Complex.ofReal_ofNat] using h
  rw [hscaled, Complex.real_smul]
  push_cast
  ring

/-- Formula (4.1): `ζ(D_{θ,m}) = e^{2iθ} τ(m)` for `0 ≤ m ≤ 1`. -/
theorem zeta_dblArc (θ : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    zeta (dblArc θ m) = Complex.exp (2 * θ * Complex.I) * (tau m : ℂ) := by
  have hperiod : Function.Periodic angularExp π := by
    intro x
    rw [angularExp_add]
    simp only [angularExp, Complex.exp_two_pi_mul_I, mul_one]
  change (∫ x in dblArc θ m, angularExp x ∂angMeas) = angularExp θ * (tau m : ℂ)
  rw [integral_dblArc_periodic θ h0 h1 continuous_angularExp hperiod, integral_angularExp_centered,
    show 2 * (π * m / 2) = π * m by ring, Complex.real_smul, tau, Complex.ofReal_div,
    Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- `∬ 𝟙_A(α) 𝟙_B(β) cos(2α - 2β) dσ dσ = Re(ζ(A) conj(ζ(B)))`. -/
theorem integral_cos_two_sub {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ α in A, ∫ β in B, Real.cos (2 * α - 2 * β) ∂angMeas ∂angMeas
      = (zeta A * (starRingEnd ℂ) (zeta B)).re := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  have hExp (S : Set ℝ) : Integrable angularExp (angMeas.restrict S) := by
    refine Integrable.of_bound continuous_angularExp.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x => le_of_eq (by
      simpa only [angularExp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        Complex.norm_exp_ofReal_mul_I (2 * x))
  have hConj : Integrable (fun x => (starRingEnd ℂ) (angularExp x)) (angMeas.restrict B) :=
    Complex.conjLIE.integrable_comp_iff.mpr (hExp B)
  have hRe (x : ℝ) : (angularExp x).re = Real.cos (2 * x) := by
    simpa only [angularExp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.exp_ofReal_mul_I_re (2 * x)
  have hIm (x : ℝ) : (angularExp x).im = Real.sin (2 * x) := by
    simpa only [angularExp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.exp_ofReal_mul_I_im (2 * x)
  have hcos (α β : ℝ) : Real.cos (2 * α - 2 * β) =
      (angularExp α * (starRingEnd ℂ) (angularExp β)).re := by
    simp only [Real.cos_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im, hRe, hIm,
      mul_neg, sub_neg_eq_add]
  have hinner (α : ℝ) : (∫ β in B, Real.cos (2 * α - 2 * β) ∂angMeas) =
      (angularExp α * (starRingEnd ℂ) (zeta B)).re := by
    calc
      _ = ∫ β in B, (angularExp α * (starRingEnd ℂ) (angularExp β)).re ∂angMeas :=
        setIntegral_congr_fun hB (fun β _ => hcos α β)
      _ = _ := by
        simpa only [RCLike.re_to_complex, integral_const_mul, integral_conj, zeta, angularExp] using
          integral_re (hConj.const_mul (angularExp α))
  calc
    _ = ∫ α in A, (angularExp α * (starRingEnd ℂ) (zeta B)).re ∂angMeas :=
      setIntegral_congr_fun hA (fun α _ => hinner α)
    _ = _ := by
      simpa only [RCLike.re_to_complex, integral_mul_const, zeta, angularExp] using
        integral_re ((hExp A).mul_const ((starRingEnd ℂ) (zeta B)))

/-- First half of (5.1): two sets of equal mass `m` differ by at most `2 min{m, 1-m}`. -/
theorem mass_symmDiff_dblArc_le {A : Set ℝ} (hA : MeasurableSet A) (θ : ℝ) :
    mass (symmDiff A (dblArc θ (mass A))) ≤ 2 * min (mass A) (1 - mass A) := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  let D := dblArc θ (mass A)
  have hD : MeasurableSet D := measurableSet_dblArc θ (mass A)
  have hmass : mass D = mass A := mass_dblArc θ
    (measureReal_nonneg (μ := angMeas)) (measureReal_le_one (μ := angMeas))
  have hbound (s t : Set ℝ) : mass (symmDiff s t) ≤ mass s + mass t :=
    (measureReal_mono (μ := angMeas) Set.symmDiff_subset_union).trans (measureReal_union_le s t)
  have hcompl (s : Set ℝ) (hs : MeasurableSet s) : mass sᶜ = 1 - mass s :=
    probReal_compl_eq_one_sub hs
  change mass (symmDiff A D) ≤ _
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_min
  · simpa only [hmass, two_mul] using hbound A D
  · simpa only [compl_symmDiff_compl, hcompl A hA, hcompl D hD, hmass, two_mul] using
      hbound Aᶜ Dᶜ

/-- Second half of (5.1): `2 min{m, 1-m} ≤ sin(π m) = π τ(m)` on `[0, 1]`. -/
theorem two_min_le_pi_tau {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    2 * min m (1 - m) ≤ π * tau m := by
  have hlower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 2 * x ≤ Real.sin (π * x) := by
    have hxpi : π * x ≤ π / 2 := by
      calc
        π * x ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le
        _ = π / 2 := by ring
    calc
      2 * x = 2 / π * (π * x) := by rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
      _ ≤ _ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hx0) hxpi
  rw [tau, ← mul_div_assoc, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  by_cases hm : m ≤ 1 / 2
  · rw [min_eq_left (show m ≤ 1 - m by linarith)]
    exact hlower m h0 hm
  · rw [min_eq_right (show 1 - m ≤ m by linarith)]
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using
      hlower (1 - m) (by linarith) (by linarith)

end NoiseStability
