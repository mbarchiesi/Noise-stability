import NoiseStability.Gauss.Bilinear
import NoiseStability.Gauss.SpaceStar
import NoiseStability.Angular.AngularIneq

/-!
# Theorem 1.1

Proof (Section 3 of the manuscript). By `bilin_eq_toReal` and `bilinENN_eq_slices` the pairing
is the integral over pairs of base points `(u, v)` of `wRho ρ u v` times the angular pairing
`IkapENN` of the two slices. For almost every `u, v` the slices satisfy `IsSlice`
(`ae_isSlice_sliceFn`), so the extended angular pairing is `ofReal` of `Ikap`, and Lemma 3.1
(`Ikap_le_Ikap_starAng`) applies. By `starFn_polar` the slices of `f⋆` are the rearranged
slices. Integrate the inequality; both sides are finite by `bilinENN_lt_top` and
`memLp_starFn`. The statements for sets follow from `starFn_charFn`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

/-- For slices, the extended angular pairing is the real one. -/
theorem IkapENN_ofReal (κ : ℝ) {a b : ℝ → ℝ} (ha : IsSlice a) (hb : IsSlice b) :
    IkapENN κ (fun α => ENNReal.ofReal (a α)) (fun β => ENNReal.ofReal (b β))
      = ENNReal.ofReal (Ikap κ a b) := by
  let F (z : ℝ × ℝ) := a z.1 * b z.2 * Real.exp (κ * Real.cos (z.1 - z.2))
  have hF_nonneg (z : ℝ × ℝ) : 0 ≤ F z :=
    mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _)) (Real.exp_pos _).le
  have hscale : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have ha_int : Integrable a angMeas := ha.integrable.integrable.smul_measure hscale
  have hb_int : Integrable b angMeas := hb.integrable.integrable.smul_measure hscale
  have hF : Integrable F (angMeas.prod angMeas) := by
    refine ((ha_int.mul_prod hb_int).const_mul (Real.exp |κ|)).mono' ?_ ?_
    · have hkernel : Continuous (fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2))) := by
        fun_prop
      exact (((ha.meas.comp measurable_fst).mul (hb.meas.comp measurable_snd)).mul
        hkernel.measurable).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      have hcos : κ * Real.cos (z.1 - z.2) ≤ |κ| := calc
        _ ≤ |κ * Real.cos (z.1 - z.2)| := le_abs_self _
        _ = |κ| * |Real.cos (z.1 - z.2)| := abs_mul _ _
        _ ≤ |κ| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      change ‖F z‖ ≤ Real.exp |κ| * (a z.1 * b z.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg z), mul_comm (Real.exp |κ|)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcos)
        (mul_nonneg (ha.nonneg _) (hb.nonneg _))
  calc
    _ = ∫⁻ α, ∫⁻ β, ENNReal.ofReal (F (α, β)) ∂angMeas ∂angMeas := by
      unfold IkapENN
      refine lintegral_congr fun α => lintegral_congr fun β => ?_
      dsimp only [F]
      rw [ENNReal.ofReal_mul (mul_nonneg (ha.nonneg α) (hb.nonneg β)),
        ENNReal.ofReal_mul (ha.nonneg α)]
    _ = _ := by
      change _ = ENNReal.ofReal (∫ α, ∫ β, F (α, β) ∂angMeas ∂angMeas)
      rw [← integral_prod F hF, ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF_nonneg),
        lintegral_prod _ hF.aemeasurable.ennreal_ofReal]

/-- T1a: the bilinear inequality (1.3) for every correlation `|ρ| < 1`. -/
theorem bilin_le_bilin_starFn (hR : CircleRiesz) {f g : Space k → ℝ} {ρ : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 (stdGauss k)) (hg2 : MemLp g 2 (stdGauss k))
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p)
    (hfs : AntipodalSymm f) (hgs : AntipodalSymm g) (hρ : |ρ| < 1) :
    bilin ρ f g ≤ bilin ρ (starFn f) (starFn g) := by
  have hf_star := measurable_starFn hf
  have hg_star := measurable_starFn hg
  have hf2_star := memLp_starFn hf hf0 hf2
  have hg2_star := memLp_starFn hg hg0 hg2
  rw [bilin_eq_toReal hρ hf hg hf2 hg2 hf0 hg0,
    bilin_eq_toReal hρ hf_star hg_star hf2_star hg2_star (starFn_nonneg f) (starFn_nonneg g)]
  refine ENNReal.toReal_mono (bilinENN_lt_top hρ hf_star hg_star hf2_star hg2_star).ne ?_
  rw [bilinENN_eq_slices hρ hf.ennreal_ofReal hg.ennreal_ofReal,
    bilinENN_eq_slices hρ hf_star.ennreal_ofReal hg_star.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_isSlice_sliceFn hf hf0 hf2 hfs, ae_baseMeas_pos k] with u hu hur
  apply lintegral_mono_ae
  filter_upwards [ae_isSlice_sliceFn hg hg0 hg2 hgs, ae_baseMeas_pos k] with v hv hvr
  refine mul_le_mul_right ?_ _
  change IkapENN (kap ρ u v) (fun α => ENNReal.ofReal (sliceFn f u α))
    (fun β => ENNReal.ofReal (sliceFn g v β)) ≤ _
  simp_rw [starFn_polar f hur, starFn_polar g hvr]
  rw [IkapENN_ofReal _ hu hv, IkapENN_ofReal _ (isSlice_starAng hu) (isSlice_starAng hv)]
  exact ENNReal.ofReal_le_ofReal (Ikap_le_Ikap_starAng hR _ hu hv)

/-- T1b for a pair of sets and every correlation `|ρ| < 1`. -/
theorem bilin_charFn_le (hR : CircleRiesz) {E H : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hH : MeasurableSet H)
    (hEs : AntipodalSymm (charFn E)) (hHs : AntipodalSymm (charFn H)) (hρ : |ρ| < 1) :
    bilin ρ (charFn E) (charFn H) ≤ bilin ρ (charFn (starSet E)) (charFn (starSet H)) := by
  have hchar (A : Set (Space k)) : ∀ p, 0 ≤ charFn A p :=
    indicator_nonneg (fun _ _ => zero_le_one)
  simpa only [starFn_charFn] using
    bilin_le_bilin_starFn hR (measurable_charFn hE) (measurable_charFn hH)
      (memLp_charFn hE) (memLp_charFn hH) (hchar E) (hchar H) hEs hHs hρ

/-- The deficit is nonnegative for every correlation `|ρ| < 1`. -/
theorem deficit_nonneg (hR : CircleRiesz) {E : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hEs : AntipodalSymm (charFn E)) (hρ : |ρ| < 1) :
    0 ≤ deficit ρ E := by
  exact sub_nonneg.mpr (bilin_charFn_le hR hE hE hEs hEs hρ)

/-- **Theorem 1.1**, inequality (1.3). -/
theorem theorem_1_1_bilinear (hR : CircleRiesz) : Theorem_1_1_bilinear := by
  intro k f g ρ hf hg hf2 hg2 hf0 hg0 hfs hgs _ hlt
  exact bilin_le_bilin_starFn hR hf hg hf2 hg2 hf0 hg0 hfs hgs hlt

/-- **Theorem 1.1**, inequalities (1.4) and (1.5). -/
theorem theorem_1_1_sets (hR : CircleRiesz) : Theorem_1_1_sets := by
  intro k E H ρ hE hH hEs hHs _ hlt
  exact ⟨bilin_charFn_le hR hE hH hEs hHs hlt, bilin_charFn_le hR hE hE hEs hEs hlt⟩

end NoiseStability
