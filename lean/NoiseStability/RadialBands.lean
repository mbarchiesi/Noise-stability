import NoiseStability.DeficitFormula

/-!
# Gaussian radial bands and angular gaps

The planar Gaussian tail coordinate is uniform. The two-band estimates in §6.2
and the radial selection in §4.4 use these facts independently of the
supplementary example with perpendicular axes.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

noncomputable section

namespace NoiseStability

abbrev PlanarBase := ℝ × (Fin 0 → ℝ)

def tailProb (r : ℝ) : ℝ := Real.exp (-(r ^ 2) / 2)

theorem measurable_tailProb : Measurable tailProb := by
  unfold tailProb
  fun_prop

theorem tailProb_pos (r : ℝ) : 0 < tailProb r := Real.exp_pos _

theorem log_tailProb (r : ℝ) : Real.log (tailProb r) = -(r ^ 2) / 2 :=
  Real.log_exp _

theorem tailProb_image : tailProb '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨tailProb_pos r, Real.exp_lt_one_iff.mpr (by
      nlinarith only [sq_pos_of_pos (mem_Ioi.mp hr)])⟩
  · intro hq
    have hlog : 0 < -2 * Real.log q := by linarith [Real.log_neg hq.1 hq.2]
    refine ⟨Real.sqrt (-2 * Real.log q), Real.sqrt_pos.mpr hlog, ?_⟩
    rw [tailProb, Real.sq_sqrt hlog.le,
      show -(-2 * Real.log q) / 2 = Real.log q by ring, Real.exp_log hq.1]

theorem map_tailProb : Measure.map tailProb radMeas = volume.restrict (Ioo 0 1) := by
  have hderiv (r : ℝ) : HasDerivAt tailProb (-(r * tailProb r)) r := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
    have hexp : HasDerivAt tailProb (tailProb r * (-(2 * r) / 2)) r :=
      (hpow.neg.div_const 2).exp
    rwa [show tailProb r * (-(2 * r) / 2) = -(r * tailProb r) by ring] at hexp
  have hanti : AntitoneOn tailProb (Ioi (0 : ℝ)) := by
    intro r hr s hs hrs
    apply Real.exp_le_exp.mpr
    linarith only [(sq_le_sq₀ (mem_Ioi.mp hr).le (mem_Ioi.mp hs).le).mpr hrs]
  refine Measure.ext fun s hs => ?_
  have hpre := measurable_tailProb hs
  rw [Measure.map_apply measurable_tailProb hs, radMeas, withDensity_apply _ hpre,
    Measure.restrict_restrict hpre, Measure.restrict_apply hs]
  have h := lintegral_deriv_eq_volume_image_of_antitoneOn (hpre.inter measurableSet_Ioi)
    (fun r _ => (hderiv r).hasDerivWithinAt) (hanti.mono inter_subset_right)
  rw [image_preimage_inter, tailProb_image] at h
  simpa only [neg_neg, tailProb] using h

def radialBand (a b : ℝ) : Set PlanarBase := (tailProb ∘ Prod.fst) ⁻¹' Ioo a b

theorem measurableSet_radialBand (a b : ℝ) : MeasurableSet (radialBand a b) :=
  (measurable_tailProb.comp measurable_fst) measurableSet_Ioo

theorem measure_radialBand {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    baseMeas 0 (radialBand a b) = ENNReal.ofReal (b - a) := by
  have hfst : Measure.map (Prod.fst : PlanarBase → ℝ) (baseMeas 0) = radMeas := by
    rw [baseMeas, Measure.map_fst_prod, measure_univ, one_smul]
  rw [radialBand, ← Measure.map_apply (measurable_tailProb.comp measurable_fst) measurableSet_Ioo,
    ← Measure.map_map measurable_tailProb measurable_fst, hfst, map_tailProb,
    Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha hb), Real.volume_Ioo]

theorem disjoint_radialBands {a b c d : ℝ} (hbc : b ≤ c) :
    Disjoint (radialBand a b) (radialBand c d) :=
  Set.disjoint_left.mpr fun _ hu hv => (hu.2.trans_le hbc).not_gt hv.1

def angularGap (κ : ℝ) (A B : Set ℝ) : ℝ :=
  Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) - Ikap κ (ind A) (ind B)

theorem angularGap_comm (κ : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : angularGap κ A B = angularGap κ B A := by
  have hi {S : Set ℝ} (hS : MeasurableSet S) : IntegrableOn (ind S) (Ioc 0 (2 * π)) :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator hS
  have hcomm {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
      Ikap κ (ind S) (ind T) = Ikap κ (ind T) (ind S) :=
    Ikap_comm κ (measurable_const.indicator hS) (measurable_const.indicator hT) (hi hS) (hi hT)
  unfold angularGap
  rw [hcomm (measurableSet_dblArc 0 (mass A)) (measurableSet_dblArc 0 (mass B)), hcomm hA hB]

theorem angularGap_empty (κ : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    angularGap κ ∅ B = 0 := by
  have hzero : mass (∅ : Set ℝ) = 0 := by simp [mass]
  have hArc : mass (dblArc 0 (mass ∅)) = 0 := by
    rw [hzero]
    exact mass_dblArc _ le_rfl zero_le_one
  rw [angularGap, Ikap_ind_of_mass_eq_zero κ (measurableSet_dblArc _ _)
    (measurableSet_dblArc _ _) hArc, Ikap_ind_of_mass_eq_zero κ MeasurableSet.empty hB hzero,
    sub_self]

theorem angularGap_univ (κ : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    angularGap κ univ B = 0 := by
  have hmass : mass (dblArc 0 1) = 1 := mass_dblArc 0 zero_le_one le_rfl
  have hae : dblArc 0 1 =ᵐ[angMeas] univ := by
    rw [ae_eq_univ, prob_compl_eq_zero_iff (measurableSet_dblArc _ _)]
    exact (ENNReal.toReal_eq_one_iff _).mp hmass
  have hind : ind (dblArc 0 1) =ᵐ[angMeas] ind univ := indicator_ae_eq_of_ae_eq_set hae
  have hpair : Ikap κ (ind (dblArc 0 1)) (ind (dblArc 0 (mass B))) =
      Ikap κ (ind univ) (ind (dblArc 0 (mass B))) := by
    unfold Ikap
    apply integral_congr_ae
    filter_upwards [hind] with α hα
    simp only [hα]
  have hBmass : mass (dblArc 0 (mass B)) = mass B :=
    mass_dblArc 0 (measureReal_nonneg (μ := angMeas)) (measureReal_le_one (μ := angMeas))
  rw [angularGap, show mass (univ : Set ℝ) = 1 from probReal_univ, hpair,
    Ikap_ind_of_mass_eq_one κ MeasurableSet.univ hB (measurableSet_dblArc _ _)
      probReal_univ hBmass, sub_self]

theorem wRho_planar (ρ : ℝ) (u v : PlanarBase) :
    wRho ρ u v = (1 - ρ ^ 2)⁻¹ *
      (tailProb u.1 ^ (ρ ^ 2 / (1 - ρ ^ 2)) * tailProb v.1 ^ (ρ ^ 2 / (1 - ρ ^ 2))) := by
  simp only [wRho, Finset.sum_of_isEmpty, Nat.cast_zero, zero_add, add_zero, mul_zero, zero_div,
    show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, tailProb, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  rw [div_mul_eq_div_div]
  ring

theorem integral_le_cross {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {I O : Set α} (hI : MeasurableSet I) (hO : MeasurableSet O)
    {F : α → α → ℝ} {M : ℝ}
    (hF : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, ‖F u v‖ ≤
      M * I.indicator (fun _ => 1) u * O.indicator (fun _ => 1) v +
      M * O.indicator (fun _ => 1) u * I.indicator (fun _ => 1) v) :
    (∫ u, ∫ v, F u v ∂μ ∂μ) ≤ 2 * M * (μ.real I * μ.real O) := by
  let a := I.indicator (fun _ => (1 : ℝ))
  let b := O.indicator (fun _ => (1 : ℝ))
  have ha : Integrable a μ := (integrable_const 1).indicator hI
  have hb : Integrable b μ := (integrable_const 1).indicator hO
  have hintA : (∫ u, a u ∂μ) = μ.real I := by
    simpa only [smul_eq_mul, mul_one] using (integral_indicator_const (μ := μ) (1 : ℝ) hI)
  have hintB : (∫ u, b u ∂μ) = μ.real O := by
    simpa only [smul_eq_mul, mul_one] using (integral_indicator_const (μ := μ) (1 : ℝ) hO)
  have hinner : ∀ᵐ u ∂μ, ‖∫ v, F u v ∂μ‖ ≤ (M * μ.real O) * a u + (M * μ.real I) * b u := by
    filter_upwards [hF] with u hu
    have h₁ := hb.const_mul (M * a u)
    have h₂ := ha.const_mul (M * b u)
    have h := norm_integral_le_of_norm_le (h₁.add h₂) hu
    rw [integral_add' h₁ h₂] at h
    simp only [integral_const_mul, hintA, hintB] at h
    exact h.trans_eq (by ring)
  have h₁ := ha.const_mul (M * μ.real O)
  have h₂ := hb.const_mul (M * μ.real I)
  calc
    _ ≤ ‖∫ u, ∫ v, F u v ∂μ ∂μ‖ := le_abs_self _
    _ ≤ ∫ u, (M * μ.real O) * a u + (M * μ.real I) * b u ∂μ :=
      norm_integral_le_of_norm_le (h₁.add h₂) hinner
    _ = _ := by
      rw [integral_add h₁ h₂]
      simp only [integral_const_mul, hintA, hintB]
      ring

end NoiseStability
