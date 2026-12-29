import NoiseStability.Theorem12

open MeasureTheory

namespace NoiseStability

/-- Equation (1.7). Reflect the first member of the Gaussian pair to reverse
the correlation. Central symmetry is needed only almost everywhere. -/
theorem noiseStab_neg_of_central {k : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    {E : Set (Space k)} (hE : MeasurableSet E)
    (hc : ∀ᵐ p ∂stdGauss k, charFn E (-p) = charFn E p) :
    noiseStab (-ρ) E = noiseStab ρ E := by
  have hn : MeasurePreserving (MeasurableEquiv.neg (Space k)) (stdGauss k) (stdGauss k) :=
    ⟨(MeasurableEquiv.neg _).measurable, stdGauss_map_neg k⟩
  have hm := measurable_charFn hE
  have hi := memLp_charFn hE
  have hp := charFn_nonneg E
  have hρ' : |-ρ| < 1 := by rwa [abs_neg]
  unfold noiseStab
  rw [bilin_eq_toReal hρ' hm hm hi hi hp hp, bilin_eq_toReal hρ hm hm hi hi hp hp]
  apply congrArg ENNReal.toReal
  unfold bilinENN
  refine (hn.lintegral_map_equiv _ _).trans ?_
  apply lintegral_congr_ae
  filter_upwards [hc] with x hx
  exact lintegral_congr fun z => by
    simp only [MeasurableEquiv.neg_apply, hx, neg_smul, smul_neg, neg_neg, neg_sq]

end NoiseStability
