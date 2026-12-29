import NoiseStability.Gauss.Polar
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import NoiseStability.Angular.Star
import NoiseStability.Angular.Moments

/-!
# The double-arc rearrangement on `ℝ^n` through its slices

On the circle of radius `r > 0` at height `y`, `axisAngle (r e^{iα}) = arccos |cos α|` and
`‖r e^{iα}‖ = r`, so the slice of `f⋆` is `starAng` of the slice of `f`, and the slice of `E⋆`
is the centred double arc with the mass of the slice of `E`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

theorem starFn_nonneg (f : Space k → ℝ) (p : Space k) : 0 ≤ starFn f p := by
  exact ENNReal.toReal_nonneg

private theorem norm_polar_fst {u : ℝ × (Fin k → ℝ)} (hu : 0 ≤ u.1) (α : ℝ) :
    ‖(polar u α).1‖ = u.1 := by
  simp only [polar, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hu]

private theorem axisAngle_polar {u : ℝ × (Fin k → ℝ)} (hu : 0 < u.1) (α : ℝ) :
    axisAngle (polar u α).1 = Real.arccos |Real.cos α| := by
  rw [axisAngle, norm_polar_fst hu.le]
  simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re, abs_mul, abs_of_pos hu,
    mul_div_cancel_left₀ _ hu.ne']

/-- The slice of `f⋆` is the angular rearrangement of the slice of `f`. -/
theorem starFn_polar (f : Space k → ℝ) {u : ℝ × (Fin k → ℝ)} (hu : 0 < u.1) (α : ℝ) :
    starFn f (polar u α) = starAng (sliceFn f u) α := by
  rw [starFn, starAng, axisAngle_polar hu, norm_polar_fst hu.le]
  rfl

private theorem volume_inter_period_le (A : Set ℝ) :
    volume (Ioc 0 (2 * π) ∩ A) ≤ ENNReal.ofReal (2 * π) := by
  simpa only [Real.volume_Ioc, sub_zero] using
    (measure_mono (μ := volume) (inter_subset_left : Ioc 0 (2 * π) ∩ A ⊆ Ioc 0 (2 * π)))

private theorem ofReal_div_four (r : ℝ) :
    ENNReal.ofReal (r / 4) = ENNReal.ofReal r / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat]

private theorem mem_starSet_iff (E : Set (Space k)) (p : Space k) :
    p ∈ starSet E ↔ ENNReal.ofReal (axisAngle p.1) < sliceLength E ‖p.1‖ p.2 / 4 := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro hp
  have hlen : sliceLength E ‖p.1‖ p.2 ≤ ENNReal.ofReal (2 * π) :=
    volume_inter_period_le (sliceSet E (‖p.1‖, p.2))
  have haxis : axisAngle p.1 = π / 2 := by simp [hp, axisAngle, Real.arccos_zero]
  rw [haxis] at h
  apply h.not_ge
  calc
    _ ≤ ENNReal.ofReal (2 * π) / 4 := ENNReal.div_le_div_right hlen _
    _ = _ := by rw [← ofReal_div_four]; congr 1; ring

private theorem lt_charFn_iff {E : Set (Space k)} {p : Space k} {a : ℝ} (ha : 0 < a) :
    a < charFn E p ↔ a < 1 ∧ p ∈ E := by
  by_cases hp : p ∈ E <;> simp [charFn, hp, ha.not_gt]

/-- Indicator identity from Section 2, everywhere. -/
theorem starFn_charFn (E : Set (Space k)) : starFn (charFn E) = charFn (starSet E) := by
  classical
  funext p
  have hdist (a : ℝ) (ha : 0 < a) :
      angDist (charFn E) a ‖p.1‖ p.2 = if a < 1 then sliceLength E ‖p.1‖ p.2 else 0 := by
    split_ifs with ha'
    · unfold angDist sliceLength
      congr 1
      ext α
      simp only [mem_ofPred_eq, lt_charFn_iff ha, ha', true_and]
    · simp only [angDist, lt_charFn_iff ha, ha', false_and, and_false, ofPred_false, measure_empty]
  have hlevels : {a : ℝ | 0 < a ∧
      ENNReal.ofReal (axisAngle p.1) < angDist (charFn E) a ‖p.1‖ p.2 / 4} =
        {a : ℝ | a ∈ Ioo 0 1 ∧ p ∈ starSet E} := by
    ext a
    change (0 < a ∧ _) ↔ (0 < a ∧ a < 1) ∧ p ∈ starSet E
    rw [and_assoc]
    refine and_congr_right (fun ha => ?_)
    rw [hdist a ha]
    by_cases ha' : a < 1
    · simp only [ha', ite_eq_left, true_and, mem_starSet_iff]
    · simp [ha']
  rw [starFn, hlevels]
  by_cases hp : p ∈ starSet E
  · rw [show {a : ℝ | a ∈ Ioo 0 1 ∧ p ∈ starSet E} = Ioo 0 1 by
      ext a
      exact and_iff_left hp, Real.volume_Ioo]
    simp [charFn, hp]
  · simp [charFn, hp]

theorem sliceFn_charFn (E : Set (Space k)) (u : ℝ × (Fin k → ℝ)) :
    sliceFn (charFn E) u = (sliceSet E u).indicator fun _ => (1 : ℝ) := by
  funext α
  by_cases h : polar u α ∈ E <;> simp [sliceFn, charFn, sliceSet, h]

private theorem measurable_polar_slice (u : ℝ × (Fin k → ℝ)) : Measurable (polar u) := by
  unfold polar
  fun_prop

theorem measurableSet_sliceSet {E : Set (Space k)} (hE : MeasurableSet E)
    (u : ℝ × (Fin k → ℝ)) : MeasurableSet (sliceSet E u) := by
  exact measurable_polar_slice u hE

private theorem lt_volume_inter_period_div_four_iff (A : Set ℝ) (α : ℝ) :
    ENNReal.ofReal (Real.arccos |Real.cos α|) < volume (Ioc 0 (2 * π) ∩ A) / 4 ↔
      α ∈ dblArc 0 (mass A) := by
  let L := volume (Ioc 0 (2 * π) ∩ A)
  have hL : L ≠ ∞ := ((volume_inter_period_le A).trans_lt ENNReal.ofReal_lt_top).ne
  have hmass : mass A = L.toReal / (2 * π) := by
    rw [mass, angMeas, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioc,
      inter_comm A, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos.le,
      div_eq_mul_inv, mul_comm]
  have hdiv : L / 4 = ENNReal.ofReal (L.toReal / 4) := by
    rw [ofReal_div_four, ENNReal.ofReal_toReal hL]
  change ENNReal.ofReal (Real.arccos |Real.cos α|) < L / 4 ↔ _
  rw [hdiv, ENNReal.ofReal_lt_iff_lt_toReal (Real.arccos_nonneg _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), hmass]
  change _ ↔ Real.arccos |Real.cos (α - 0)| < π * (L.toReal / (2 * π)) / 2
  rw [sub_zero, show π * (L.toReal / (2 * π)) / 2 = L.toReal / 4 by
    field_simp [Real.pi_ne_zero]
    ring]

/-- The slice of `E⋆` is the centred double arc with the same mass. -/
theorem sliceSet_starSet (E : Set (Space k)) {u : ℝ × (Fin k → ℝ)} (hu : 0 < u.1) :
    sliceSet (starSet E) u = dblArc 0 (mass (sliceSet E u)) := by
  ext α
  change polar u α ∈ starSet E ↔ _
  rw [mem_starSet_iff, axisAngle_polar hu, norm_polar_fst hu.le]
  exact lt_volume_inter_period_div_four_iff (sliceSet E u) α

private theorem rot_rot (θ φ : ℝ) (p : Space k) : rot θ (rot φ p) = rot (θ + φ) p := by
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

private theorem rot_neg_rot (θ : ℝ) (p : Space k) : rot (-θ) (rot θ p) = p := by
  rw [rot_rot, neg_add_cancel]
  simp [rot]

private theorem rot_image_eq_preimage (θ : ℝ) (E : Set (Space k)) :
    rot θ '' E = rot (-θ) ⁻¹' E := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change rot (-θ) (rot θ q) ∈ E
    rwa [rot_neg_rot]
  · intro hp
    exact ⟨rot (-θ) p, hp, by simpa only [neg_neg] using rot_neg_rot (-θ) p⟩

private theorem rot_polar (θ : ℝ) (u : ℝ × (Fin k → ℝ)) (α : ℝ) :
    rot θ (polar u α) = polar u (α + θ) := by
  simp only [rot, polar, Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  ac_rfl

/-- The slice of `R_θ E⋆` is the double arc centred at `θ`. -/
theorem sliceSet_rot_starSet (E : Set (Space k)) (θ : ℝ) {u : ℝ × (Fin k → ℝ)} (hu : 0 < u.1) :
    sliceSet (rot θ '' starSet E) u = dblArc θ (mass (sliceSet E u)) := by
  rw [rot_image_eq_preimage]
  ext α
  change rot (-θ) (polar u α) ∈ starSet E ↔ _
  rw [rot_polar, ← sub_eq_add_neg]
  change α - θ ∈ sliceSet (starSet E) u ↔ _
  rw [sliceSet_starSet E hu]
  simp only [dblArc, mem_ofPred_eq, sub_zero]

/-- Measurability of the rearranged function. -/
theorem measurable_starFn {f : Space k → ℝ} (hf : Measurable f) : Measurable (starFn f) := by
  have hdist : Measurable fun q : Space k × ℝ => angDist f q.2 ‖q.1.1‖ q.1.2 := by
    have hpolar : Measurable fun z : (Space k × ℝ) × ℝ => polar (‖z.1.1.1‖, z.1.1.2) z.2 := by
      unfold polar
      fun_prop
    have h : MeasurableSet {z : (Space k × ℝ) × ℝ | z.2 ∈ Ioc 0 (2 * π) ∧
        z.1.2 < f (polar (‖z.1.1.1‖, z.1.1.2) z.2)} :=
      (measurable_snd measurableSet_Ioc).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) (hf.comp hpolar))
    exact measurable_measure_prodMk_left (ν := volume) h
  have haxis : Measurable fun p : Space k => ENNReal.ofReal (axisAngle p.1) := by
    unfold axisAngle
    fun_prop
  have h : MeasurableSet {q : Space k × ℝ | 0 < q.2 ∧
      ENNReal.ofReal (axisAngle q.1.1) < angDist f q.2 ‖q.1.1‖ q.1.2 / 4} :=
    (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const measurable_snd).inter
      (measurableSet_lt (haxis.comp measurable_fst) (hdist.div_const 4))
  exact (measurable_measure_prodMk_left (ν := volume) h).ennreal_toReal

/-- Measurability of the rearranged set. -/
theorem measurableSet_starSet {E : Set (Space k)} (hE : MeasurableSet E) :
    MeasurableSet (starSet E) := by
  have hm := measurable_starFn (f := charFn E) (measurable_const.indicator hE)
  rw [starFn_charFn E] at hm
  have heq : starSet E = charFn (starSet E) ⁻¹' {(1 : ℝ)} := by
    ext p
    by_cases hp : p ∈ starSet E <;> simp [charFn, hp]
  rw [heq]
  exact hm (measurableSet_singleton _)

/-- The mass of the slice is a measurable function of the base point. -/
theorem measurable_mass_sliceSet {E : Set (Space k)} (hE : MeasurableSet E) :
    Measurable fun u : ℝ × (Fin k → ℝ) => mass (sliceSet E u) := by
  exact (measurable_measure_prodMk_left (ν := angMeas) (measurable_polar hE)).ennreal_toReal

/-- The angular moment of the slice is a measurable function of the base point. -/
theorem measurable_zeta_sliceSet {E : Set (Space k)} (hE : MeasurableSet E) :
    Measurable fun u : ℝ × (Fin k → ℝ) => zeta (sliceSet E u) := by
  let F : (ℝ × (Fin k → ℝ)) × ℝ → ℂ := fun z => Complex.exp (2 * z.2 * Complex.I)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hint : Measurable fun u : ℝ × (Fin k → ℝ) =>
      ∫ α, (sliceSet E u).indicator (fun a : ℝ => Complex.exp (2 * a * Complex.I)) α ∂angMeas :=
    ((hF.indicator (measurable_polar hE)).stronglyMeasurable.integral_prod_right'
      (ν := angMeas)).measurable
  simpa only [integral_indicator (measurableSet_sliceSet hE _), zeta] using hint

private theorem stdGauss_isProbability (k : ℕ) : IsProbabilityMeasure (stdGauss k) := by
  unfold stdGauss gaussianPlane
  infer_instance

private theorem polar_add_pi (u : ℝ × (Fin k → ℝ)) (α : ℝ) :
    polar u (α + π) = (-(polar u α).1, (polar u α).2) := by
  simp only [polar, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    mul_neg, mul_one]

private theorem sliceFn_periodic (f : Space k → ℝ) (u : ℝ × (Fin k → ℝ)) :
    Function.Periodic (sliceFn f u) (2 * π) := by
  intro α
  simp only [sliceFn, two_mul, ← add_assoc, polar_add_pi, neg_neg]

private theorem ae_volume_of_ae_angMeas {P : ℝ → Prop}
    (hper : Function.Periodic P (2 * π)) (h : ∀ᵐ α ∂angMeas, P α) :
    ∀ᵐ α ∂(volume : Measure ℝ), P α := by
  rw [angMeas, Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
    ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have hfund := isAddFundamentalDomain_Ioc Real.two_pi_pos 0 (volume : Measure ℝ)
  rw [zero_add] at hfund
  rw [ae_iff]
  refine hfund.measure_zero_of_invariant _ ?_ h
  intro g
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change ¬ P ((-g) +ᵥ x) ↔ ¬ P x
  rw [hper.map_vadd_zmultiples (-g) x]

/-- Almost every slice of a nonnegative `L²` function satisfying (1.1) satisfies the
standing hypotheses on slices. -/
theorem ae_isSlice_sliceFn {f : Space k → ℝ} (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hf2 : MemLp f 2 (stdGauss k)) (hfs : AntipodalSymm f) :
    ∀ᵐ u ∂baseMeas k, IsSlice (sliceFn f u) := by
  have := stdGauss_isProbability k
  have hfi : Integrable f (stdGauss k) :=
    memLp_one_iff_integrable.mp (hf2.mono_exponent one_le_two)
  have hfinite := hfi.lintegral_lt_top
  rw [lintegral_stdGauss_polar hf.ennreal_ofReal] at hfinite
  have hint := ae_lt_top (μ := baseMeas k)
    (hf.ennreal_ofReal.comp measurable_polar).lintegral_prod_right' hfinite.ne
  have hsymm : MeasurableSet {p : Space k | f (-p.1, p.2) = f p} :=
    measurableSet_eq_fun (hf.comp (by fun_prop)) hf
  filter_upwards [hint, (ae_stdGauss_iff_polar hsymm).mp hfs] with u hu hs
  have hm : Measurable (sliceFn f u) := hf.comp (measurable_polar_slice u)
  have hp := sliceFn_periodic f u
  refine ⟨hm, fun α => hf0 (polar u α), hp, ?_, ?_⟩
  · apply (integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr two_pi_pos).ne')).mp
    change Integrable (sliceFn f u) angMeas
    exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun α => hf0 (polar u α))).mp hu.ne
  · apply ae_volume_of_ae_angMeas
    · intro α
      change (sliceFn f u (α + 2 * π + π) = sliceFn f u (α + 2 * π)) =
        (sliceFn f u (α + π) = sliceFn f u α)
      rw [add_right_comm α (2 * π) π, hp (α + π), hp α]
    · filter_upwards [hs] with α hα
      simpa only [sliceFn, polar_add_pi] using hα

/-- Almost every slice of a half-turn symmetric set is antipodally symmetric. -/
theorem ae_isSlice_sliceSet {E : Set (Space k)} (hE : MeasurableSet E)
    (hEs : AntipodalSymm (charFn E)) :
    ∀ᵐ u ∂baseMeas k, IsSlice ((sliceSet E u).indicator fun _ => (1 : ℝ)) := by
  have := stdGauss_isProbability k
  have h2 : MemLp (charFn E) 2 (stdGauss k) :=
    memLp_indicator_const 2 hE.nullMeasurableSet 1 (.inr (measure_ne_top _ _))
  have h0 (p : Space k) : 0 ≤ charFn E p :=
    indicator_nonneg (fun _ _ => zero_le_one) p
  simpa only [sliceFn_charFn] using
    ae_isSlice_sliceFn (f := charFn E) (measurable_const.indicator hE) h0 h2 hEs

private theorem angMeas_dblArc_mass (A : Set ℝ) :
    angMeas (dblArc 0 (mass A)) = angMeas A := by
  have h := mass_dblArc 0 (m := mass A)
    (measureReal_nonneg (μ := angMeas)) (measureReal_le_one (μ := angMeas))
  simpa only [mass, ENNReal.ofReal_toReal (measure_ne_top angMeas _)] using
    congrArg ENNReal.ofReal h

private theorem angMeas_starAng_superlevel_le (a : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    angMeas {α | t < starAng a α} ≤ angMeas {α | t < a α} := by
  let A : Set ℝ := {α | t < a α}
  change _ ≤ angMeas A
  rw [← angMeas_dblArc_mass A]
  apply measure_mono
  intro α hα
  apply (lt_volume_inter_period_div_four_iff A α).mp
  by_contra! h
  let S : Set ℝ := {s | 0 < s ∧ ENNReal.ofReal (Real.arccos |Real.cos α|) <
    volume {β : ℝ | β ∈ Ioc 0 (2 * π) ∧ s < a β} / 4}
  have hsub : S ⊆ Ioc 0 t := by
    intro s hs
    refine ⟨hs.1, le_of_not_gt fun hts => ?_⟩
    have hmono : volume {β : ℝ | β ∈ Ioc 0 (2 * π) ∧ s < a β} ≤
        volume (Ioc 0 (2 * π) ∩ A) :=
      measure_mono (fun _ hβ => ⟨hβ.1, hts.trans hβ.2⟩)
    exact hs.2.not_ge ((ENNReal.div_le_div_right hmono 4).trans h)
  have hbound : volume S ≤ ENNReal.ofReal t := by
    simpa only [Real.volume_Ioc, sub_zero] using measure_mono (μ := volume) hsub
  change t < (volume S).toReal at hα
  exact hα.not_ge (by
    simpa only [ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound)

private theorem lintegral_sq_starAng_le {a : ℝ → ℝ} (ha : Measurable a)
    (ha0 : ∀ α, 0 ≤ a α) :
    (∫⁻ α, ENNReal.ofReal (starAng a α ^ 2) ∂angMeas) ≤
      ∫⁻ α, ENNReal.ofReal (a α ^ 2) ∂angMeas := by
  have hstar := lintegral_rpow_eq_lintegral_meas_lt_mul angMeas
    (ae_of_all _ (starAng_nonneg a)) (measurable_starAng ha).aemeasurable (p := 2) (by norm_num)
  have ha' := lintegral_rpow_eq_lintegral_meas_lt_mul angMeas
    (ae_of_all _ ha0) ha.aemeasurable (p := 2) (by norm_num)
  simp only [Real.rpow_two] at hstar ha'
  rw [hstar, ha']
  refine mul_le_mul_right ?_ _
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact mul_le_mul_left (angMeas_starAng_superlevel_le a (mem_Ioi.mp ht).le) _

/-- One direction of (2.4) with `p = 2`. -/
theorem memLp_starFn {f : Space k → ℝ} (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hf2 : MemLp f 2 (stdGauss k)) : MemLp (starFn f) 2 (stdGauss k) := by
  have hstar := measurable_starFn hf
  have hf_sq : Measurable (fun p => f p ^ 2) := hf.pow_const _
  have hstar_sq : Measurable (fun p => starFn f p ^ 2) := hstar.pow_const _
  apply (memLp_two_iff_integrable_sq hstar.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable hstar_sq.aestronglyMeasurable
    (ae_of_all _ fun p => sq_nonneg (starFn f p))).mp
  have hfinite := hf2.integrable_sq.lintegral_lt_top
  suffices h : (∫⁻ p, ENNReal.ofReal (starFn f p ^ 2) ∂stdGauss k) ≤
      ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂stdGauss k from (h.trans_lt hfinite).ne
  rw [lintegral_stdGauss_polar hstar_sq.ennreal_ofReal, lintegral_stdGauss_polar hf_sq.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_baseMeas_pos k] with u hu
  simp only [starFn_polar f hu]
  exact lintegral_sq_starAng_le (hf.comp (measurable_polar_slice u)) (fun α => hf0 (polar u α))

/-- Formula (2.5). -/
theorem stdGauss_starSet {E : Set (Space k)} (hE : MeasurableSet E) :
    stdGauss k (starSet E) = stdGauss k E := by
  rw [stdGauss_eq_lintegral_slice (measurableSet_starSet hE), stdGauss_eq_lintegral_slice hE]
  apply lintegral_congr_ae
  filter_upwards [ae_baseMeas_pos k] with u hu
  rw [sliceSet_starSet E hu, angMeas_dblArc_mass]

/-- `f⋆` satisfies (1.1). -/
theorem antipodalSymm_starFn (f : Space k → ℝ) : AntipodalSymm (starFn f) := by
  exact ae_of_all _ fun p => by simp only [starFn, axisAngle, Complex.neg_re, abs_neg, norm_neg]

/-- The Gaussian distance between `E` and `R_θ E⋆` through the slices. -/
theorem stdGauss_symmDiff_rot_starSet {E : Set (Space k)} (hE : MeasurableSet E) (θ : ℝ) :
    stdGauss k (symmDiff E (rot θ '' starSet E))
      = ∫⁻ u, angMeas (symmDiff (sliceSet E u) (dblArc θ (mass (sliceSet E u)))) ∂baseMeas k := by
  have hrot : MeasurableSet (rot θ '' starSet E) := by
    rw [rot_image_eq_preimage]
    have hm : Measurable (rot (-θ) : Space k → Space k) := by
      unfold rot
      fun_prop
    exact hm (measurableSet_starSet hE)
  rw [stdGauss_eq_lintegral_slice (hE.symmDiff hrot)]
  apply lintegral_congr_ae
  filter_upwards [ae_baseMeas_pos k] with u hu
  change angMeas (symmDiff (sliceSet E u) (sliceSet (rot θ '' starSet E) u)) = _
  rw [sliceSet_rot_starSet E θ hu]

end NoiseStability
