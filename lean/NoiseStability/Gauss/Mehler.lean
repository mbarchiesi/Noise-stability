import NoiseStability.Gauss.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Gaussian density and the Mehler kernel

`γ_n` has Lebesgue density `gaussDensity`. For `|ρ| < 1`, the substitution
`X' = ρ X + √(1-ρ²) Z` in the inner integral (an affine change of variables in Lebesgue
measure on a space of dimension `k + 2`) gives the Mehler formula: the law of
`(X, ρ X + √(1-ρ²) Z)` under `γ ⊗ γ` has density `mehler ρ` with respect to `γ ⊗ γ`.
Indeed `-|X' - ρX|²/(2(1-ρ²)) + |X'|²/2 = (-ρ²|X|² - ρ²|X'|² + 2ρ X·X')/(2(1-ρ²))`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

instance instIsProbabilityMeasureGaussianPlane : IsProbabilityMeasure gaussianPlane := by
  unfold gaussianPlane
  infer_instance

instance instIsProbabilityMeasureStdGauss (k : ℕ) : IsProbabilityMeasure (stdGauss k) := by
  unfold stdGauss
  infer_instance

theorem measurable_normSq : Measurable (normSq : Space k → ℝ) := by
  unfold normSq
  fun_prop

theorem measurable_dot : Measurable fun p : Space k × Space k => dot p.1 p.2 := by
  unfold dot
  have hconj := Complex.continuous_conj.measurable.comp
    (measurable_snd.fst : Measurable fun p : Space k × Space k => p.2.1)
  exact (Complex.continuous_re.measurable.comp (measurable_fst.fst.mul hconj)).add
    (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst.snd).mul
        ((measurable_pi_apply i).comp measurable_snd.snd))

private theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (w : α → ℝ≥0∞) :
    (μ.withDensity w).map e = (μ.map e).withDensity (w ∘ e.symm) := by
  ext1 s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs,
    e.measurableEmbedding.lintegral_map]
  simp

private theorem sqrt_pow_inv {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (√a ^ n)⁻¹ = a ^ (-(n : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ ha, ← Real.rpow_neg ha, neg_div]

private theorem gaussianPDFReal_standard (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal]

private theorem gaussianPlane_withDensity :
    gaussianPlane = (volume : Measure ℂ).withDensity
      fun z => ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2)) := by
  rw [gaussianPlane, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
  change ((volume : Measure (ℝ × ℝ)).withDensity _).map _ = _
  rw [map_withDensity_equiv, Complex.volume_preserving_equiv_real_prod.symm.map_eq]
  congr 1
  funext z
  change ENNReal.ofReal (gaussianPDFReal 0 1 z.re) *
    ENNReal.ofReal (gaussianPDFReal 0 1 z.im) = _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_standard, Complex.sq_norm, Complex.normSq_apply]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
  congr 2
  ring

private theorem gaussianPi_withDensity (k : ℕ) :
    Measure.pi (fun _ : Fin k => gaussianReal 0 1) =
      (volume : Measure (Fin k → ℝ)).withDensity
        fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpdf (i : Fin k) :
      Integrable (gaussianPDFReal 0 1) ((volume : Measure ℝ).restrict (s i)) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hn (y : Fin k → ℝ) : 0 ≤ ∏ i, gaussianPDFReal 0 1 (y i) :=
    Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hpdf) (ae_of_all _ hn),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

private theorem gaussianPDFReal_prod (y : Fin k → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (y i)) =
      (2 * π) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i, y i ^ 2) / 2) := by
  simp_rw [gaussianPDFReal_standard]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, sqrt_pow_inv (by positivity), ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib]

/-- `γ_n` has density `(2π)^{-n/2} e^{-|X|²/2}` with respect to Lebesgue measure. -/
theorem stdGauss_eq_withDensity (k : ℕ) :
    stdGauss k = (volume : Measure (Space k)).withDensity
      fun X => ENNReal.ofReal (gaussDensity k X) := by
  rw [stdGauss, gaussianPlane_withDensity, gaussianPi_withDensity]
  have hplane : Measurable
      (fun z : ℂ => ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(‖z‖ ^ 2) / 2))) := by
    fun_prop
  have hpi : Measurable (fun y : Fin k → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i))) :=
    (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [prod_withDensity hplane hpi]
  change (volume : Measure (Space k)).withDensity _ = _
  congr 1
  funext X
  rw [← ENNReal.ofReal_mul (by positivity), gaussianPDFReal_prod]
  congr 1
  unfold gaussDensity normSq
  rw [show -(‖X.1‖ ^ 2 + ∑ i, X.2 i ^ 2) / 2 =
      -(‖X.1‖ ^ 2) / 2 + -(∑ i, X.2 i ^ 2) / 2 by ring,
    Real.exp_add, mul_mul_mul_comm, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
  congr 2
  ring

/-- The polar identity behind the Mehler kernel. -/
theorem normSq_affine (ρ : ℝ) (X X' : Space k) :
    normSq (X' - ρ • X) = normSq X' - 2 * ρ * dot X X' + ρ ^ 2 * normSq X := by
  have hplane : ‖X'.1 - ρ • X.1‖ ^ 2 =
      ‖X'.1‖ ^ 2 - 2 * ρ * (X.1 * (starRingEnd ℂ) X'.1).re + ρ ^ 2 * ‖X.1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have hcoords : (∑ i, (X'.2 i - ρ * X.2 i) ^ 2) =
      (∑ i, X'.2 i ^ 2) - 2 * ρ * (∑ i, X.2 i * X'.2 i) + ρ ^ 2 * (∑ i, X.2 i ^ 2) := by
    calc
      _ = ∑ i, (X'.2 i ^ 2 - (2 * ρ) * (X.2 i * X'.2 i) + ρ ^ 2 * X.2 i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold normSq dot
  change ‖X'.1 - ρ • X.1‖ ^ 2 + (∑ i, (X'.2 i - ρ * X.2 i) ^ 2) = _
  rw [hplane, hcoords]
  ring

private theorem normSq_smul (a : ℝ) (X : Space k) :
    normSq (a • X) = a ^ 2 * normSq X := by
  change ‖a • X.1‖ ^ 2 + (∑ i, (a * X.2 i) ^ 2) = a ^ 2 * (‖X.1‖ ^ 2 + ∑ i, X.2 i ^ 2)
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add, Finset.mul_sum]

private theorem measurable_gaussDensity (k : ℕ) : Measurable (gaussDensity k) := by
  unfold gaussDensity
  exact measurable_const.mul ((measurable_normSq.neg.div_const 2).exp)

private theorem measurable_mehler (ρ : ℝ) :
    Measurable (fun p : Space k × Space k => mehler ρ p.1 p.2) := by
  unfold mehler
  have hnorm := (measurable_normSq.comp (measurable_fst : Measurable (@Prod.fst (Space k) (Space k)))).add
    (measurable_normSq.comp measurable_snd)
  exact measurable_const.mul
    (((measurable_const.mul hnorm).neg.div_const _).add
      ((measurable_const.mul measurable_dot).div_const _)).exp

private theorem affine_gaussDensity {ρ : ℝ} (h : 0 < 1 - ρ ^ 2) (X Y : Space k) :
    (1 - ρ ^ 2) ^ (-((k : ℝ) + 2) / 2) *
        gaussDensity k ((√(1 - ρ ^ 2))⁻¹ • (Y - ρ • X)) =
      gaussDensity k Y * mehler ρ X Y := by
  have hexp : -(normSq ((√(1 - ρ ^ 2))⁻¹ • (Y - ρ • X))) / 2 =
      -normSq Y / 2 +
        (-(ρ ^ 2 * (normSq X + normSq Y)) / (2 * (1 - ρ ^ 2)) +
          ρ * dot X Y / (1 - ρ ^ 2)) := by
    rw [normSq_smul, inv_pow, Real.sq_sqrt h.le, normSq_affine]
    field_simp [h.ne']
    ring
  unfold gaussDensity mehler
  rw [hexp, Real.exp_add]
  ac_rfl

private theorem map_volume_affine {a : ℝ} (ha : a ≠ 0) (b : Space k) :
    (volume : Measure (Space k)).map (fun Z => b + a • Z) =
      ENNReal.ofReal |(a ^ (k + 2))⁻¹| • (volume : Measure (Space k)) := by
  have : (volume : Measure (Fin k → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi (Fin k)
  have : (volume : Measure (Space k)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure (Fin k → ℝ))
  have hdim : Module.finrank ℝ (Space k) = k + 2 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun, Nat.add_comm]
  have hadd : Measurable (fun Z : Space k => b + Z) := measurable_const_add b
  change (volume : Measure (Space k)).map ((fun Z => b + Z) ∘ (a • ·)) = _
  rw [← Measure.map_map hadd (measurable_const_smul a),
    Measure.map_addHaar_smul (volume : Measure (Space k)) ha, hdim,
    Measure.map_smul _ hadd.aemeasurable,
    (measurePreserving_add_left (volume : Measure (Space k)) b).map_eq]

theorem map_stdGauss_affine {ρ : ℝ} (h : 0 < 1 - ρ ^ 2) (X : Space k) :
    (stdGauss k).map (fun Z => ρ • X + √(1 - ρ ^ 2) • Z) =
      (stdGauss k).withDensity (fun Y => ENNReal.ofReal (mehler ρ X Y)) := by
  let s := √(1 - ρ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 h
  let e : Space k ≃ᵐ Space k :=
    (MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft (ρ • X))
  have hinv (Y : Space k) : e.symm Y = s⁻¹ • (Y - ρ • X) := by
    change s⁻¹ • (-(ρ • X) + Y) = _
    rw [sub_eq_add_neg, add_comm]
  have hscale : (s ^ (k + 2))⁻¹ = (1 - ρ ^ 2) ^ (-((k : ℝ) + 2) / 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using sqrt_pow_inv h.le (k + 2)
  have hmap : (volume : Measure (Space k)).map e =
      ENNReal.ofReal ((s ^ (k + 2))⁻¹) • (volume : Measure (Space k)) := by
    change (volume : Measure (Space k)).map (fun Z => ρ • X + s • Z) = _
    rw [map_volume_affine hs.ne', abs_of_nonneg (by positivity)]
  have hw := (measurable_gaussDensity k).ennreal_ofReal
  have hm : Measurable (fun Y => ENNReal.ofReal (mehler ρ X Y)) :=
    ((measurable_mehler ρ).comp measurable_prodMk_left).ennreal_ofReal
  change (stdGauss k).map e = _
  simp only [stdGauss_eq_withDensity]
  rw [map_withDensity_equiv, hmap, hscale, withDensity_smul_measure,
    ← withDensity_smul _ (hw.comp e.symm.measurable), ← withDensity_mul _ hw hm]
  congr 1
  funext Y
  change ENNReal.ofReal ((1 - ρ ^ 2) ^ (-((k : ℝ) + 2) / 2)) *
    ENNReal.ofReal (gaussDensity k (e.symm Y)) =
      ENNReal.ofReal (gaussDensity k Y) * ENNReal.ofReal (mehler ρ X Y)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _),
    ← ENNReal.ofReal_mul (by unfold gaussDensity; positivity), hinv, affine_gaussDensity h X Y]

/-- The Mehler formula (3.5), in extended form. -/
theorem lintegral_mehler {ρ : ℝ} (hρ : |ρ| < 1) {F : Space k × Space k → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ X, ∫⁻ Z, F (X, ρ • X + Real.sqrt (1 - ρ ^ 2) • Z) ∂stdGauss k ∂stdGauss k
      = ∫⁻ X, ∫⁻ X', F (X, X') * ENNReal.ofReal (mehler ρ X X') ∂stdGauss k ∂stdGauss k := by
  have hvar : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  refine lintegral_congr fun X => ?_
  have hFX : Measurable (fun Y => F (X, Y)) := hF.comp measurable_prodMk_left
  have hm : Measurable (fun Y => ENNReal.ofReal (mehler ρ X Y)) :=
    ((measurable_mehler ρ).comp measurable_prodMk_left).ennreal_ofReal
  rw [← lintegral_map hFX (by fun_prop), map_stdGauss_affine hvar X,
    lintegral_withDensity_eq_lintegral_mul _ hm hFX]
  exact lintegral_congr fun _ => mul_comm _ _

private theorem dot_comm (X Y : Space k) : dot X Y = dot Y X := by
  unfold dot
  congr 1
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem mehler_symmetric (ρ : ℝ) (X Y : Space k) : mehler ρ X Y = mehler ρ Y X := by
  simp only [mehler, dot_comm X Y, add_comm (normSq X) (normSq Y)]

private theorem lintegral_noise_swap {ρ : ℝ} (hρ : |ρ| < 1)
    {F : Space k × Space k → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, ∫⁻ Z, F (X, ρ • X + √(1 - ρ ^ 2) • Z) ∂stdGauss k ∂stdGauss k =
      ∫⁻ X, ∫⁻ Z, F (ρ • X + √(1 - ρ ^ 2) • Z, X) ∂stdGauss k ∂stdGauss k := by
  have hswap : Measurable (fun p : Space k × Space k => F p.swap) := hF.comp measurable_swap
  change _ = ∫⁻ X, ∫⁻ Z, (fun p : Space k × Space k => F p.swap)
    (X, ρ • X + √(1 - ρ ^ 2) • Z) ∂stdGauss k ∂stdGauss k
  rw [lintegral_mehler hρ hF, lintegral_mehler hρ hswap]
  calc
    _ = ∫⁻ Y, ∫⁻ X, F (X, Y) * ENNReal.ofReal (mehler ρ X Y) ∂stdGauss k ∂stdGauss k :=
      lintegral_lintegral_swap (hF.mul (measurable_mehler ρ).ennreal_ofReal).aemeasurable
    _ = _ := lintegral_congr fun Y => lintegral_congr fun X => by
      rw [mehler_symmetric ρ X Y]
      rfl

theorem stdGauss_map_neg (k : ℕ) :
    (stdGauss k).map (fun X => -X) = stdGauss k := by
  have hmap : (volume : Measure (Space k)).map (MeasurableEquiv.neg (Space k)) = volume := by
    change (volume : Measure (Space k)).map (fun X => -X) = volume
    simpa only [neg_one_smul, zero_add, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
      ENNReal.ofReal_one, one_smul] using
      map_volume_affine (show (-1 : ℝ) ≠ 0 by norm_num) (0 : Space k)
  change (stdGauss k).map (MeasurableEquiv.neg (Space k)) = _
  rw [stdGauss_eq_withDensity, map_withDensity_equiv, hmap]
  congr 1
  funext X
  change ENNReal.ofReal (gaussDensity k (-X)) = _
  have hn : normSq (-X) = normSq X := by simp [normSq]
  simp only [gaussDensity, hn]

/-- `ρ X + √(1-ρ²) Z` is again distributed as `γ_n`. -/
theorem lintegral_noise_marginal {ρ : ℝ} (hρ : |ρ| ≤ 1) {G : Space k → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ X, ∫⁻ Z, G (ρ • X + Real.sqrt (1 - ρ ^ 2) • Z) ∂stdGauss k ∂stdGauss k
      = ∫⁻ X, G X ∂stdGauss k := by
  rcases lt_or_eq_of_le hρ with h | h
  · have hG' : Measurable (fun p : Space k × Space k => G p.2) := hG.comp measurable_snd
    simpa [lintegral_const] using lintegral_noise_swap h hG'
  · rcases (abs_eq (show 0 ≤ (1 : ℝ) by norm_num)).mp h with rfl | rfl
    · simp [lintegral_const]
    · simp only [neg_sq, one_pow, sub_self, Real.sqrt_zero, zero_smul, add_zero, neg_one_smul,
        lintegral_const, measure_univ, mul_one]
      rw [← lintegral_map hG (by fun_prop : Measurable (fun X : Space k => -X)), stdGauss_map_neg]

/-- The Mehler kernel is symmetric. -/
theorem mehler_comm (ρ : ℝ) (X X' : Space k) : mehler ρ X X' = mehler ρ X' X := by
  exact mehler_symmetric ρ X X'

/-- The extended pairing is symmetric. -/
theorem bilinENN_comm {ρ : ℝ} (hρ : |ρ| < 1) {f g : Space k → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : bilinENN ρ f g = bilinENN ρ g f := by
  have hfg : Measurable (fun p : Space k × Space k => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  unfold bilinENN
  refine (lintegral_noise_swap hρ hfg).trans ?_
  exact lintegral_congr fun X => lintegral_congr fun Z => mul_comm _ _

end NoiseStability
