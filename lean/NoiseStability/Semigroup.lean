import NoiseStability.Compact

/-!
# The noise pairing as a square

The elementary Gaussian marginal formula suffices to compose two noise operators.
Together with symmetry of the Mehler kernel this gives the square representation
used in the planar maximization problem, also at negative correlations for even
indicators.
-/

open Filter MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

/-- Duality between smoothing a bounded test function and smoothing an indicator. -/
theorem noise_dual {r : ℝ} (hr : |r| < 1) {g : Space 0 → ℝ} (hg : Measurable g)
    (hg1 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {E : Set (Space 0)} (hE : MeasurableSet E) :
    (∫ x, g x * noiseOp r (charFn E) x ∂stdGauss 0) =
      ∫ x, noiseOp r g x * charFn E x ∂stdGauss 0 := by
  have hg2 : MemLp g 2 (stdGauss 0) :=
    memLp_of_bounded (ae_of_all _ hg1) hg.aestronglyMeasurable _
  have hg0 : ∀ x, 0 ≤ g x := fun x => (hg1 x).1
  have hm := measurable_charFn hE
  have hi := memLp_charFn hE
  calc
    _ = bilin r (charFn E) g := by
      change bilin r g (charFn E) = _
      rw [bilin_eq_toReal hr hg hm hg2 hi hg0 (charFn_nonneg E),
        bilin_eq_toReal hr hm hg hi hg2 (charFn_nonneg E) hg0,
        bilinENN_comm hr hg.ennreal_ofReal hm.ennreal_ofReal]
    _ = _ := integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

private theorem noise_marginal_real {a : ℝ} (ha : |a| ≤ 1) {f : Space 0 → ℝ}
    (hf : Measurable f) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ y, ∫ z, f (a • y + √(1 - a ^ 2) • z) ∂stdGauss 0 ∂stdGauss 0) =
      ∫ z, f z ∂stdGauss 0 := by
  let T (p : Space 0 × Space 0) := a • p.1 + √(1 - a ^ 2) • p.2
  have hT : Measurable T := by unfold T; fun_prop
  have hmap : ((stdGauss 0).prod (stdGauss 0)).map T = stdGauss 0 := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF hT]
    exact (lintegral_prod (fun p => F (T p)) (hF.comp hT).aemeasurable).trans
      (lintegral_noise_marginal ha hF)
  have hi : Integrable (fun p => f (T p)) ((stdGauss 0).prod (stdGauss 0)) :=
    memLp_one_iff_integrable.mp
      (memLp_of_bounded (ae_of_all _ fun p => hf1 (T p)) (hf.comp hT).aestronglyMeasurable 1)
  exact (integral_prod _ hi).symm.trans
    ((integral_map hT.aemeasurable hf.aestronglyMeasurable).symm.trans (by rw [hmap]))

private theorem noise_scalars {r : ℝ} (hr : |r| < 1) :
    ∃ a : ℝ, |a| ≤ 1 ∧
      √(1 - (r ^ 2) ^ 2) * a = r * √(1 - r ^ 2) ∧
      √(1 - (r ^ 2) ^ 2) * √(1 - a ^ 2) = √(1 - r ^ 2) := by
  have h₁ : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one r).mpr hr).le
  have h₂ : 0 < 1 + r ^ 2 := by positivity
  have hs : √(1 - (r ^ 2) ^ 2) = √(1 - r ^ 2) * √(1 + r ^ 2) := by
    rw [← Real.sqrt_mul h₁]
    ring_nf
  have hn := (Real.sqrt_pos.mpr h₂).ne'
  let a := r / √(1 + r ^ 2)
  have ha : 1 - a ^ 2 = (1 + r ^ 2)⁻¹ := by
    unfold a
    rw [div_pow, Real.sq_sqrt h₂.le]
    field_simp
    ring
  refine ⟨a, ?_, ?_, ?_⟩
  · have hlt : 0 < 1 - a ^ 2 := by rw [ha]; positivity
    exact ((sq_lt_one_iff_abs_lt_one a).mp (sub_pos.mp hlt)).le
  · rw [hs]
    unfold a
    field_simp
  · rw [ha, Real.sqrt_inv, hs, mul_assoc, mul_inv_cancel₀ hn, mul_one]

private theorem noise_twice {r : ℝ} (hr : |r| < 1)
    {E : Set (Space 0)} (hE : MeasurableSet E) :
    noiseOp r (noiseOp r (charFn E)) = noiseOp (r ^ 2) (charFn E) := by
  obtain ⟨a, ha, h₁, h₂⟩ := noise_scalars hr
  funext x
  let f (z : Space 0) := charFn E ((r ^ 2) • x + √(1 - (r ^ 2) ^ 2) • z)
  have hf : Measurable f := (measurable_charFn hE).comp (by fun_prop)
  have hf1 (z : Space 0) : f z ∈ Icc (0 : ℝ) 1 := ⟨charFn_nonneg _ _, charFn_le_one _ _⟩
  refine Eq.trans ?_ (noise_marginal_real ha hf hf1)
  unfold noiseOp
  refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun z => ?_))
  simp only [smul_add, smul_smul, h₁, h₂, add_assoc]
  rw [sq r]

/-- The sign of the correlation does not affect the smoothing of an even indicator. -/
theorem noise_abs (ρ : ℝ) {E : Set (Space 0)} (hE : MeasurableSet E)
    (hs : ∀ x : Space 0, charFn E (-x) = charFn E x) :
    noiseOp ρ (charFn E) = noiseOp |ρ| (charFn E) := by
  rcases le_total 0 ρ with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  funext x
  let F (z : Space 0) := charFn E (ρ • x + √(1 - ρ ^ 2) • z)
  have hF : Measurable F := (measurable_charFn hE).comp (by fun_prop)
  have hn : Measurable (fun z : Space 0 => -z) := measurable_neg
  change (∫ z, F z ∂stdGauss 0) = _
  calc
    _ = ∫ z, F (-z) ∂stdGauss 0 := by
      rw [← integral_map hn.aemeasurable hF.aestronglyMeasurable, stdGauss_map_neg]
    _ = _ := by
      unfold noiseOp
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [F]
      rw [← hs (ρ • x + _), neg_add, smul_neg, neg_neg, neg_smul, neg_sq]

/-- Factor the stability of an even planar set through smoothing at `√|ρ|`. -/
theorem noise_square {ρ : ℝ} (hρ : |ρ| < 1) {E : Set (Space 0)} (hE : MeasurableSet E)
    (hs : ∀ x : Space 0, charFn E (-x) = charFn E x) :
    noiseStab ρ E = ∫ x, (noiseOp (Real.sqrt |ρ|) (charFn E) x) ^ 2 ∂stdGauss 0 := by
  let r := √|ρ|
  have hr : |r| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, show r ^ 2 = |ρ| from Real.sq_sqrt (abs_nonneg _)]
    exact hρ
  have htwo : noiseOp r (noiseOp r (charFn E)) = noiseOp ρ (charFn E) := by
    rw [noise_twice hr hE, show r ^ 2 = |ρ| from Real.sq_sqrt (abs_nonneg _), noise_abs ρ hE hs]
  have hm := measurable_charFn hE
  have h1 (x : Space 0) : charFn E x ∈ Icc (0 : ℝ) 1 := ⟨charFn_nonneg _ _, charFn_le_one _ _⟩
  have hdual := noise_dual hr (noise_measurable r hm) (noise_mem_Icc r hm h1) hE
  rw [htwo] at hdual
  change (∫ x, charFn E x * noiseOp ρ (charFn E) x ∂stdGauss 0) =
    ∫ x, (noiseOp r (charFn E) x) ^ 2 ∂stdGauss 0
  simp only [pow_two]
  rw [hdual]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end NoiseStability
