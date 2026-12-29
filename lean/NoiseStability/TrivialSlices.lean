import NoiseStability.Theorem11
import NoiseStability.Theorem12

/-!
# Bilinear equality for trivial slices

No symmetry is needed. A null slice annihilates the angular pairing, and a
full slice makes it depend on the other slice only through its angular mass.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

/-- Conversion to the real angular pairing for arbitrary measurable sets. -/
private theorem ikapENN_ind (κ : ℝ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    IkapENN κ (fun α => ENNReal.ofReal (ind A α)) (fun β => ENNReal.ofReal (ind B β)) =
      ENNReal.ofReal (Ikap κ (ind A) (ind B)) := by
  let F (z : ℝ × ℝ) := ind A z.1 * ind B z.2 * Real.exp (κ * Real.cos (z.1 - z.2))
  have hi {S : Set ℝ} (hS : MeasurableSet S) : Integrable (ind S) angMeas :=
    (integrable_const (1 : ℝ)).indicator hS
  have hn (S : Set ℝ) : ∀ t, 0 ≤ ind S t := indicator_nonneg (fun _ _ => zero_le_one)
  have hp (z : ℝ × ℝ) : 0 ≤ F z :=
    mul_nonneg (mul_nonneg (hn A _) (hn B _)) (Real.exp_pos _).le
  have hF : Integrable F (angMeas.prod angMeas) := by
    refine ((hi hA).mul_prod (hi hB)).mul_bdd (c := Real.exp |κ|) ?_ ?_
    · have hcont : Continuous fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2)) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
  calc
    _ = ∫⁻ α, ∫⁻ β, ENNReal.ofReal (F (α, β)) ∂angMeas ∂angMeas := by
      refine lintegral_congr fun α => lintegral_congr fun β => ?_
      dsimp only [F]
      rw [ENNReal.ofReal_mul (mul_nonneg (hn A α) (hn B β)), ENNReal.ofReal_mul (hn A α)]
    _ = _ := by
      change _ = ENNReal.ofReal (∫ α, ∫ β, F (α, β) ∂angMeas ∂angMeas)
      rw [← integral_prod F hF, ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hp),
        lintegral_prod _ hF.aemeasurable.ennreal_ofReal]

private theorem ikap_trivial_left (κ : ℝ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (ht : mass A = 0 ∨ mass A = 1) :
    Ikap κ (ind A) (ind B) =
      Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) := by
  have hm (S : Set ℝ) : mass (dblArc 0 (mass S)) = mass S :=
    mass_dblArc 0 (measureReal_nonneg (μ := angMeas)) (measureReal_le_one (μ := angMeas))
  have hA' := measurableSet_dblArc 0 (mass A)
  have hB' := measurableSet_dblArc 0 (mass B)
  rcases ht with h | h
  · rw [Ikap_ind_of_mass_eq_zero κ hA hB h, Ikap_ind_of_mass_eq_zero κ hA' hB' ((hm A).trans h)]
  · have full {S : Set ℝ} (hS : MeasurableSet S) (hs : mass S = 1) : S =ᵐ[angMeas] univ := by
      rw [ae_eq_univ, prob_compl_eq_zero_iff hS]
      exact (ENNReal.toReal_eq_one_iff _).mp hs
    have heq : ind A =ᵐ[angMeas] ind (dblArc 0 (mass A)) :=
      indicator_ae_eq_of_ae_eq_set ((full hA h).trans (full hA' ((hm A).trans h)).symm)
    rw [← Ikap_ind_of_mass_eq_one κ hA hB hB' h (hm B)]
    unfold Ikap
    apply integral_congr_ae
    filter_upwards [heq] with α hα
    rw [hα]

private theorem bilinENN_trivial_left {k : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H)
    (ht : ∀ᵐ u ∂baseMeas k, mass (sliceSet E u) = 0 ∨ mass (sliceSet E u) = 1) :
    bilinENN ρ (fun x => ENNReal.ofReal (charFn E x)) (fun y => ENNReal.ofReal (charFn H y)) =
      bilinENN ρ (fun x => ENNReal.ofReal (charFn (starSet E) x))
        (fun y => ENNReal.ofReal (charFn (starSet H) y)) := by
  rw [bilinENN_eq_slices hρ (measurable_charFn hE).ennreal_ofReal
      (measurable_charFn hH).ennreal_ofReal,
    bilinENN_eq_slices hρ (measurable_charFn (measurableSet_starSet hE)).ennreal_ofReal
      (measurable_charFn (measurableSet_starSet hH)).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ht, ae_baseMeas_pos k] with u hu hur
  apply lintegral_congr_ae
  filter_upwards [ae_baseMeas_pos k] with v hvr
  refine congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (wRho ρ u v) * z) ?_
  change IkapENN (kap ρ u v) (fun α => ENNReal.ofReal (sliceFn (charFn E) u α))
    (fun β => ENNReal.ofReal (sliceFn (charFn H) v β)) =
    IkapENN (kap ρ u v) (fun α => ENNReal.ofReal (sliceFn (charFn (starSet E)) u α))
      (fun β => ENNReal.ofReal (sliceFn (charFn (starSet H)) v β))
  have hA := measurableSet_sliceSet hE u
  have hB := measurableSet_sliceSet hH v
  rw [sliceFn_charFn E u, sliceFn_charFn H v,
    sliceFn_charFn (starSet E) u, sliceFn_charFn (starSet H) v,
    sliceSet_starSet E hur, sliceSet_starSet H hvr,
    ikapENN_ind _ hA hB, ikapENN_ind _ (measurableSet_dblArc _ _) (measurableSet_dblArc _ _),
    ikap_trivial_left _ hA hB hu]

/-- The trivial-slice case, also valid at zero correlation. -/
theorem bilinear_trivial_slices {k : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) {E H : Set (Space k)}
    (hE : MeasurableSet E) (hH : MeasurableSet H)
    (ht : (∀ᵐ u ∂baseMeas k, mass (sliceSet E u) = 0 ∨ mass (sliceSet E u) = 1) ∨
      (∀ᵐ u ∂baseMeas k, mass (sliceSet H u) = 0 ∨ mass (sliceSet H u) = 1)) :
    bilin ρ (charFn E) (charFn H) = bilin ρ (charFn (starSet E)) (charFn (starSet H)) := by
  have hE' := measurableSet_starSet hE
  have hH' := measurableSet_starSet hH
  rw [bilin_eq_toReal hρ (measurable_charFn hE) (measurable_charFn hH)
      (memLp_charFn hE) (memLp_charFn hH) (charFn_nonneg E) (charFn_nonneg H),
    bilin_eq_toReal hρ (measurable_charFn hE') (measurable_charFn hH')
      (memLp_charFn hE') (memLp_charFn hH') (charFn_nonneg _) (charFn_nonneg _)]
  apply congrArg ENNReal.toReal
  rcases ht with ht | ht
  · exact bilinENN_trivial_left hρ hE hH ht
  · rw [bilinENN_comm hρ (measurable_charFn hE).ennreal_ofReal
        (measurable_charFn hH).ennreal_ofReal,
      bilinENN_comm hρ (measurable_charFn hE').ennreal_ofReal
        (measurable_charFn hH').ennreal_ofReal]
    exact bilinENN_trivial_left hρ hH hE ht

end NoiseStability
