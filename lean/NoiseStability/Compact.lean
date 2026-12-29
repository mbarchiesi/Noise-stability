import NoiseStability.Theorem11

/-!
# Compactness for the planar maximization problem

The dual unit ball of the separable space `L¹(γ₂)` is weak-star sequentially compact.
Testing a subsequential limit of the functionals `f ↦ ∫_E f dγ₂` against each Mehler
density gives pointwise convergence of the smoothed indicators. All these functions
take values in `[0,1]`, so dominated convergence also applies to their squares.
-/

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

noncomputable section

namespace NoiseStability

section Indicator

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

private def integrateOn (E : Set α) : (α →₁[μ] ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x in E, f x ∂μ
  map_add' f g := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))).trans ?_
    exact integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn
  map_smul' c f := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans ?_
    exact integral_smul c f

private theorem integrateOn_bound (E : Set α) (f : α →₁[μ] ℝ) :
    ‖integrateOn μ E f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm f).trans
    (setIntegral_le_integral (L1.integrable_coeFn f).norm (ae_of_all _ fun _ => norm_nonneg _))

private def testSet (E : Set α) : WeakDual ℝ (α →₁[μ] ℝ) :=
  StrongDual.toWeakDual ((integrateOn μ E).mkContinuous 1 (integrateOn_bound μ E))

private theorem testSet_mem (E : Set α) :
    testSet μ E ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (α →₁[μ] ℝ)) 1 := by
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  exact (integrateOn μ E).mkContinuous_norm_le zero_le_one (integrateOn_bound μ E)

end Indicator

private theorem measurable_density (r : ℝ) (x : Space 0) :
    Measurable (fun y : Space 0 => ENNReal.ofReal (mehler r x y)) := by
  unfold mehler normSq dot
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  fun_prop

private theorem noise_density {r : ℝ} (hr : |r| < 1) (x : Space 0) :
    ∃ d : Space 0 →₁[stdGauss 0] ℝ, ∀ E : Set (Space 0), MeasurableSet E →
      noiseOp r (charFn E) x = testSet (stdGauss 0) E d := by
  let T (z : Space 0) := r • x + √(1 - r ^ 2) • z
  let w (y : Space 0) := ENNReal.ofReal (mehler r x y)
  have hT : Measurable T := by unfold T; fun_prop
  have hw : Measurable w := measurable_density r x
  have hmap : (stdGauss 0).map T = (stdGauss 0).withDensity w :=
    map_stdGauss_affine (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one r).mpr hr)) x
  have hwfin (y : Space 0) : w y < ∞ := ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure ((stdGauss 0).withDensity w) := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hd : Integrable (fun y => (w y).toReal) (stdGauss 0) := by
    simpa only [one_mul] using (integrable_withDensity_iff hw (ae_of_all _ hwfin)).mp
      (integrable_const (μ := (stdGauss 0).withDensity w) (1 : ℝ))
  refine ⟨hd.toL1 _, fun E hE => ?_⟩
  change (∫ z, charFn E (T z) ∂stdGauss 0) = ∫ y in E, (hd.toL1 _) y ∂stdGauss 0
  rw [← integral_map hT.aemeasurable (measurable_charFn hE).aestronglyMeasurable,
    hmap, charFn, integral_indicator hE, setIntegral_withDensity_eq_setIntegral_toReal_smul hw
      (ae_of_all _ hwfin) _ hE]
  simp only [smul_eq_mul, mul_one]
  exact integral_congr_ae (ae_restrict_of_ae hd.coeFn_toL1.symm)

/-- Smoothing a measurable function yields a measurable function. -/
theorem noise_measurable (r : ℝ) {g : Space 0 → ℝ} (hg : Measurable g) :
    Measurable (noiseOp r g) := by
  have hm : Measurable (fun p : Space 0 × Space 0 =>
      g (r • p.1 + √(1 - r ^ 2) • p.2)) := hg.comp (by fun_prop)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := stdGauss 0)).measurable

/-- Smoothing preserves the pointwise bounds zero and one. -/
theorem noise_mem_Icc (r : ℝ) {g : Space 0 → ℝ} (hg : Measurable g)
    (hg1 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (x : Space 0) : noiseOp r g x ∈ Set.Icc (0 : ℝ) 1 := by
  let T (z : Space 0) := r • x + √(1 - r ^ 2) • z
  have hT : Measurable T := by unfold T; fun_prop
  have hi : Integrable (fun z => g (T z)) (stdGauss 0) :=
    memLp_one_iff_integrable.mp
      (memLp_of_bounded (ae_of_all _ fun z => hg1 (T z)) (hg.comp hT).aestronglyMeasurable 1)
  change (∫ z, g (T z) ∂stdGauss 0) ∈ _
  refine ⟨integral_nonneg (fun z => (hg1 (T z)).1), ?_⟩
  simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun z => (hg1 (T z)).2)

/-- Pointwise sequential compactness of the planar smoothed indicators. -/
theorem compact_noise {r : ℝ} (hr : |r| < 1) (E : ℕ → Set (Space 0))
    (hE : ∀ n, MeasurableSet (E n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Space 0 → ℝ, Measurable g ∧
      (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x, Filter.Tendsto (fun n => noiseOp r (charFn (E (φ n))) x) Filter.atTop (nhds (g x)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : MeasureTheory.IsSeparable (stdGauss 0) :=
    isSeparable_of_sigmaFinite (stdGauss 0)
  have : SecondCountableTopology (Space 0 →₁[stdGauss 0] ℝ) := Lp.SecondCountableTopology
  have hc := WeakDual.isSeqCompact_closedBall ℝ (Space 0 →₁[stdGauss 0] ℝ) 0 1
  obtain ⟨a, _, φ, hφ, hlim⟩ := hc (x := fun n => testSet (stdGauss 0) (E n))
    (fun n => testSet_mem _ _)
  choose d hd using noise_density hr
  let g (x : Space 0) := a (d x)
  have ht (x : Space 0) :
      Tendsto (fun n => noiseOp r (charFn (E (φ n))) x) atTop (𝓝 (g x)) := by
    simp_rw [fun n => hd x (E (φ n)) (hE _)]
    exact ((WeakDual.eval_continuous (d x)).tendsto a).comp hlim
  refine ⟨φ, hφ, g, ?_, ?_, ht⟩
  · exact measurable_of_tendsto_metrizable
      (fun n => noise_measurable r (measurable_charFn (hE (φ n)))) (tendsto_pi_nhds.mpr ht)
  · exact fun x => isClosed_Icc.mem_of_tendsto (ht x)
      (Eventually.of_forall fun n => noise_mem_Icc r (measurable_charFn (hE (φ n)))
        (fun y => ⟨charFn_nonneg _ y, charFn_le_one _ y⟩) x)

end NoiseStability
