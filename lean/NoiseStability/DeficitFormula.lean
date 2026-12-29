import NoiseStability.Theorem11

/-!
# The deficit as an integral over pairs of slices (used for the examples of Section 6)
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

private noncomputable def weightedSlicePairing (ρ : ℝ) (E : Set (Space k))
    (p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ))) : ℝ :=
  wRho ρ p.1 p.2 * Ikap (kap ρ p.1 p.2) (ind (sliceSet E p.1)) (ind (sliceSet E p.2))

private theorem measurable_weightedSlicePairing (ρ : ℝ) {E : Set (Space k)}
    (hE : MeasurableSet E) : Measurable (weightedSlicePairing ρ E) := by
  let F : (((ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ))) × ℝ) × ℝ → ℝ :=
    fun p => charFn E (polar p.1.1.1 p.1.2) * charFn E (polar p.1.1.2 p.2) *
      Real.exp (kap ρ p.1.1.1 p.1.1.2 * Real.cos (p.1.2 - p.2))
  have hF : Measurable F := by
    have hc := measurable_charFn hE
    dsimp only [F, kap, polar]
    fun_prop
  have hIkap : Measurable (fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) =>
      Ikap (kap ρ p.1 p.2) (sliceFn (charFn E) p.1) (sliceFn (charFn E) p.2)) :=
    ((hF.stronglyMeasurable.integral_prod_right' (ν := angMeas)).integral_prod_right'
      (ν := angMeas)).measurable
  simp only [sliceFn_charFn] at hIkap
  exact (measurable_wRho ρ).mul hIkap

private theorem noiseStab_weightedSlicePairing {E : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hEs : AntipodalSymm (charFn E)) (hρ : |ρ| < 1) :
    Integrable (weightedSlicePairing ρ E) ((baseMeas k).prod (baseMeas k)) ∧
      noiseStab ρ E = ∫ p, weightedSlicePairing ρ E p ∂(baseMeas k).prod (baseMeas k) := by
  have hchar := measurable_charFn hE
  have hmem := memLp_charFn hE
  have hchar0 : ∀ p, 0 ≤ charFn E p := indicator_nonneg fun _ _ => zero_le_one
  have hind (A : Set ℝ) : ∀ α, 0 ≤ ind A α := indicator_nonneg fun _ _ => zero_le_one
  have hpair0 : 0 ≤ᵐ[(baseMeas k).prod (baseMeas k)] weightedSlicePairing ρ E :=
    ae_of_all _ fun p => mul_nonneg (wRho_pos hρ p.1 p.2).le <|
      integral_nonneg fun α => integral_nonneg fun β =>
        mul_nonneg (mul_nonneg (hind _ α) (hind _ β)) (Real.exp_pos _).le
  have hmeas := measurable_weightedSlicePairing ρ hE
  have heq : (∫⁻ p, ENNReal.ofReal (weightedSlicePairing ρ E p) ∂(baseMeas k).prod (baseMeas k)) =
      bilinENN ρ (fun p => ENNReal.ofReal (charFn E p)) (fun p => ENNReal.ofReal (charFn E p)) := by
    rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable,
      bilinENN_eq_slices hρ hchar.ennreal_ofReal hchar.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [ae_isSlice_sliceSet hE hEs] with u hu
    apply lintegral_congr_ae
    filter_upwards [ae_isSlice_sliceSet hE hEs] with v hv
    change ENNReal.ofReal (weightedSlicePairing ρ E (u, v)) =
      ENNReal.ofReal (wRho ρ u v) * IkapENN (kap ρ u v)
        (fun α => ENNReal.ofReal (sliceFn (charFn E) u α))
        (fun β => ENNReal.ofReal (sliceFn (charFn E) v β))
    rw [weightedSlicePairing, ENNReal.ofReal_mul (wRho_pos hρ u v).le,
      sliceFn_charFn E u, sliceFn_charFn E v, IkapENN_ofReal _ hu hv]
  constructor
  · rw [← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hpair0, heq]
    exact (bilinENN_lt_top hρ hchar hchar hmem hmem).ne
  · rw [integral_eq_lintegral_of_nonneg_ae hpair0 hmeas.aestronglyMeasurable, heq]
    exact bilin_eq_toReal hρ hchar hchar hmem hmem hchar0 hchar0

/-- The noise stability through the slices: formula (3.7)/(3.6) for `f = g = 𝟙_E`. -/
theorem noiseStab_eq_integral {E : Set (Space k)} {ρ : ℝ} (hE : MeasurableSet E)
    (hEs : AntipodalSymm (charFn E)) (hρ : |ρ| < 1) :
    noiseStab ρ E
      = ∫ u, ∫ v, wRho ρ u v *
          Ikap (kap ρ u v) (ind (sliceSet E u)) (ind (sliceSet E v)) ∂baseMeas k ∂baseMeas k := by
  obtain ⟨hint, hnoise⟩ := noiseStab_weightedSlicePairing hE hEs hρ
  exact hnoise.trans (integral_prod _ hint)

/-- The deficit as the integral of the angular deficits of pairs of slices. -/
theorem deficit_eq_integral {E : Set (Space k)} {ρ : ℝ} (hE : MeasurableSet E)
    (hEs : AntipodalSymm (charFn E)) (hρ : |ρ| < 1) :
    deficit ρ E
      = ∫ u, ∫ v, wRho ρ u v *
          (Ikap (kap ρ u v) (ind (dblArc 0 (mass (sliceSet E u))))
              (ind (dblArc 0 (mass (sliceSet E v))))
            - Ikap (kap ρ u v) (ind (sliceSet E u)) (ind (sliceSet E v)))
          ∂baseMeas k ∂baseMeas k := by
  have hstar : AntipodalSymm (charFn (starSet E)) := by
    rw [← starFn_charFn]
    exact antipodalSymm_starFn _
  obtain ⟨hint, hnoise⟩ := noiseStab_weightedSlicePairing hE hEs hρ
  obtain ⟨hintStar, hnoiseStar⟩ :=
    noiseStab_weightedSlicePairing (measurableSet_starSet hE) hstar hρ
  rw [deficit, hnoiseStar, hnoise, ← integral_sub' hintStar hint,
    integral_prod _ (hintStar.sub hint)]
  apply integral_congr_ae
  filter_upwards [ae_baseMeas_pos k] with u hu
  apply integral_congr_ae
  filter_upwards [ae_baseMeas_pos k] with v hv
  simp only [Pi.sub_apply, weightedSlicePairing, sliceSet_starSet E hu, sliceSet_starSet E hv,
    mul_sub]

/-- An unconditional planar set satisfies (1.1). -/
theorem antipodalSymm_of_unconditional {E : Set (Space 0)} (hE : Unconditional E) :
    AntipodalSymm (charFn E) := by
  refine ae_of_all _ fun p => ?_
  have hmem : (-p.1, p.2) ∈ E ↔ p ∈ E := by
    simpa only [Prod.fst, Prod.snd, starRingEnd_self_apply] using
      (hE ((starRingEnd ℂ) p.1, p.2)).2.trans (hE p).1
  by_cases hp : p ∈ E
  · simp [charFn, hp, hmem.mpr hp]
  · simp [charFn, hp, mt hmem.mp hp]

end NoiseStability
