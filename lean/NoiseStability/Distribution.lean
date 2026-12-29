import NoiseStability.Theorem11
import Mathlib.Probability.IdentDistrib

/-!
# Equidistribution and the case of independent Gaussian vectors

For the functions of Theorem 1.1 the rearrangement preserves the entire
distribution. In particular it preserves every extended Lᵖ norm, including
the essential supremum. At zero correlation the pairing factors.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

theorem superlevel_measure_starFn {f : Space k → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f) (t : ℝ) :
    stdGauss k {x | t < starFn f x} = stdGauss k {x | t < f x} := by
  rcases le_or_gt 0 t with ht | ht
  · rw [stdGauss_eq_lintegral_slice (measurableSet_lt measurable_const (measurable_starFn hf)),
      stdGauss_eq_lintegral_slice (measurableSet_lt measurable_const hf)]
    apply lintegral_congr_ae
    filter_upwards [ae_baseMeas_pos k, ae_isSlice_sliceFn hf hf0 hf2 hs] with u hu ha
    simp only [sliceSet, mem_ofPred_eq, starFn_polar f hu, angMeas, smul_apply,
      Measure.restrict_apply' measurableSet_Ioc]
    rw [inter_comm _ (Ioc _ _), inter_comm _ (Ioc _ _)]
    exact congrArg (fun m : ℝ≥0∞ => (ENNReal.ofReal (2 * π))⁻¹ • m) (volume_starAng_gt ha ht)
  · have h₁ : {x | t < starFn f x} = univ := eq_univ_of_forall fun x =>
      ht.trans_le (starFn_nonneg f x)
    have h₂ : {x | t < f x} = univ := eq_univ_of_forall fun x => ht.trans_le (hf0 x)
    rw [h₁, h₂]

theorem starFn_identDistrib {f : Space k → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f) :
    IdentDistrib (starFn f) f (stdGauss k) (stdGauss k) := by
  refine ⟨(measurable_starFn hf).aemeasurable, hf.aemeasurable, Measure.ext_of_Iic _ _ ?_⟩
  intro t
  rw [Measure.map_apply (measurable_starFn hf) measurableSet_Iic,
    Measure.map_apply hf measurableSet_Iic, ← compl_Ioi, preimage_compl, preimage_compl,
    prob_compl_eq_one_sub ((measurable_starFn hf) measurableSet_Ioi),
    prob_compl_eq_one_sub (hf measurableSet_Ioi)]
  exact congrArg (fun a : ℝ≥0∞ => 1 - a) (superlevel_measure_starFn hf hf0 hf2 hs t)

/-- Equation (2.4) under the standing hypotheses of Theorem 1.1. -/
theorem eLpNorm_starFn {f : Space k → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f)
    (p : ℝ≥0∞) : eLpNorm (starFn f) p (stdGauss k) = eLpNorm f p (stdGauss k) :=
  (starFn_identDistrib hf hf0 hf2 hs).eLpNorm_eq p

theorem bilin_zero (f g : Space k → ℝ) :
    bilin 0 f g = (∫ x, f x ∂stdGauss k) * ∫ x, g x ∂stdGauss k := by
  simp [bilin, noiseOp, integral_mul_const]

theorem bilin_zero_starFn {f g : Space k → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 (stdGauss k)) (hg2 : MemLp g 2 (stdGauss k))
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p)
    (hfs : AntipodalSymm f) (hgs : AntipodalSymm g) :
    bilin 0 f g = bilin 0 (starFn f) (starFn g) := by
  rw [bilin_zero, bilin_zero, (starFn_identDistrib hf hf0 hf2 hfs).integral_eq,
    (starFn_identDistrib hg hg0 hg2 hgs).integral_eq]

end NoiseStability
