import NoiseStability.Theorem12

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

private theorem mem_arc_cos_two {x a m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    x ∈ dblArc a m ↔ Real.cos (π * m) < Real.cos (2 * (x - a)) := by
  have hr : π * m ∈ Icc 0 π :=
    ⟨mul_nonneg Real.pi_pos.le hm, mul_le_of_le_one_right Real.pi_pos.le hm'⟩
  have hd : Real.arccos (Real.cos (2 * (x - a))) ∈ Icc 0 π :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have h := Real.strictAntiOn_cos.lt_iff_gt hr hd
  rw [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _), arccos_cos_two_mul] at h
  rw [h]
  change Real.arccos |Real.cos (x - a)| < π * m / 2 ↔ _
  constructor <;> intro hx <;> linarith

/-- Complementation amounts to a quarter turn and a change of mass, up to endpoints. -/
private theorem arc_quarter_turn {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a : ℝ) :
    dblArc (a + π / 2) t =ᵐ[angMeas] (dblArc a (1 - t))ᶜ := by
  have hsub : dblArc (a + π / 2) t ⊆ (dblArc a (1 - t))ᶜ := by
    intro x hx hy
    rw [mem_arc_cos_two ht ht', show 2 * (x - (a + π / 2)) = 2 * (x - a) - π by ring,
      Real.cos_sub_pi] at hx
    rw [mem_arc_cos_two (sub_nonneg.mpr ht') (by linarith), mul_sub, mul_one,
      Real.cos_pi_sub] at hy
    linarith
  refine ae_eq_of_subset_of_measure_ge hsub ?_
    (measurableSet_dblArc _ _).nullMeasurableSet (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hc : mass (dblArc a (1 - t))ᶜ = 1 - mass (dblArc a (1 - t)) :=
    probReal_compl_eq_one_sub (measurableSet_dblArc _ _)
  change mass (dblArc a (1 - t))ᶜ ≤ mass (dblArc (a + π / 2) t)
  rw [hc, mass_dblArc _ (sub_nonneg.mpr ht') (by linarith), mass_dblArc _ ht ht']
  linarith

private theorem angMeas_symmDiff_shift (a b t δ : ℝ) :
    angMeas (symmDiff (dblArc (a + δ) t) (dblArc (b + δ) t)) =
      angMeas (symmDiff (dblArc a t) (dblArc b t)) := by
  let f (u v : ℝ) := (symmDiff (dblArc u t) (dblArc v t)).indicator (1 : ℝ → ℝ)
  have hind {A B : Set ℝ} {x y : ℝ} (h : x ∈ A ↔ y ∈ B) :
      A.indicator (1 : ℝ → ℝ) x = B.indicator 1 y := by
    by_cases hy : y ∈ B
    · simp [hy, h.mpr hy]
    · simp [hy, mt h.mp hy]
  have hper : Function.Periodic (f a b) (2 * π) := by
    intro x
    have hmem (c : ℝ) : x + 2 * π ∈ dblArc c t ↔ x ∈ dblArc c t := by
      simp only [dblArc, mem_ofPred_eq, show x + 2 * π - c = x - c + 2 * π by ring,
        Real.cos_add_two_pi]
    apply hind
    simp only [Set.mem_symmDiff, hmem]
  have hshift : f (a + δ) (b + δ) = fun x => f a b (x - δ) := by
    funext x
    have hmem (c : ℝ) : x ∈ dblArc (c + δ) t ↔ x - δ ∈ dblArc c t := by
      simp only [dblArc, mem_ofPred_eq, show x - (c + δ) = x - δ - c by ring]
    apply hind
    simp only [Set.mem_symmDiff, hmem]
  have hnorm (g : ℝ → ℝ) :
      (∫ x, g x ∂angMeas) = (2 * π)⁻¹ * ∫ x in 0..2 * π, g x := by
    rw [angMeas, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hmass (u v : ℝ) :
      (∫ x, f u v x ∂angMeas) = mass (symmDiff (dblArc u t) (dblArc v t)) :=
    integral_indicator_one ((measurableSet_dblArc _ _).symmDiff (measurableSet_dblArc _ _))
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change mass _ = mass _
  rw [← hmass, ← hmass, hshift, hnorm, hnorm, intervalIntegral.integral_comp_sub_right,
    zero_sub, show 2 * π - δ = -δ + 2 * π by ring, hper.intervalIntegral_add_eq (-δ) 0, zero_add]

private theorem disjoint_annuli_arcs {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    Disjoint (dblArc 0 t) (dblArc (π * t) t) := by
  have hcos : 0 ≤ Real.cos (π * t) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rw [mem_arc_cos_two ht.le (by linarith), sub_zero] at hx
  rw [mem_arc_cos_two ht.le (by linarith)] at hy
  have h := add_lt_add hx hy
  rw [Real.cos_add_cos (2 * x) (2 * (x - π * t)),
    show (2 * x - 2 * (x - π * t)) / 2 = π * t by ring] at h
  have hu := mul_le_mul_of_nonneg_right
    (Real.cos_le_one ((2 * x + 2 * (x - π * t)) / 2)) hcos
  linarith

/-- Lemma 6.2, Step 1. No common comparison axis can give an angular cost below `2t`. -/
theorem annuli_separation {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4) (θ : ℝ) :
    ENNReal.ofReal (2 * t) ≤ angMeas (symmDiff (dblArc 0 t) (dblArc θ t)) +
      angMeas (symmDiff (dblArc (π * t) (1 - t)) (dblArc θ (1 - t))) := by
  have ht1 : t ≤ 1 := by linarith
  have hlarge :
      angMeas (symmDiff (dblArc (π * t) (1 - t)) (dblArc θ (1 - t))) =
        angMeas (symmDiff (dblArc θ t) (dblArc (π * t) t)) := by
    rw [← angMeas_symmDiff_shift θ (π * t) t (π / 2),
      measure_congr ((arc_quarter_turn ht.le ht1 θ).symmDiff (arc_quarter_turn ht.le ht1 (π * t))),
      compl_symmDiff_compl, symmDiff_comm]
  have harc (a : ℝ) : angMeas (dblArc a t) = ENNReal.ofReal t := by
    calc
      _ = ENNReal.ofReal (mass (dblArc a t)) :=
        (ENNReal.ofReal_toReal (measure_ne_top angMeas (dblArc a t))).symm
      _ = _ := by rw [mass_dblArc _ ht.le ht1]
  have hd := disjoint_annuli_arcs ht ht'
  rw [hlarge]
  refine le_trans ?_ (measure_symmDiff_le _ _ _)
  rw [hd.symmDiff_eq_sup, measure_union hd (measurableSet_dblArc _ _),
    harc, harc, two_mul, ENNReal.ofReal_add ht.le ht.le]

end NoiseStability
