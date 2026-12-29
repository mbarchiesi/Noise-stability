import NoiseStability.Gauss.Defs

/-!
# Polar disintegration of the Gaussian measure (2.1)

`∫ h dγ_n = ∫_{ℝ^{n-2}} ∫₀^∞ ∫_𝕋 h(r ω_α, y) dσ(α) r e^{-r²/2} dr dγ_{n-2}(y)`.
The planar Gaussian is `(2π)⁻¹ e^{-|x|²/2}` times Lebesgue measure on `ℂ`; use polar
coordinates on `ℂ` (`Complex.lintegral_comp_polarCoord_symm`, angle in `(-π, π)`) and the
`2π`-periodicity of `α ↦ exp (α * I)` to move the angular window to `(0, 2π]`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

instance instIsProbabilityMeasureAngMeas : IsProbabilityMeasure angMeas := by
  constructor
  rw [angMeas, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

private noncomputable def planeDensity (z : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * π))⁻¹ * ENNReal.ofReal (Real.exp (-(‖z‖ ^ 2) / 2))

private theorem measurable_planeDensity : Measurable planeDensity := by
  unfold planeDensity
  fun_prop

private theorem gaussianPDF_prod_eq_planeDensity (p : ℝ × ℝ) :
    gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 =
      planeDensity (Complex.measurableEquivRealProd.symm p) := by
  have hnorm : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change p.1 * p.1 + p.2 * p.2 = _
    simp only [pow_two]
  have hscale : (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt two_pi_pos.le]
  unfold gaussianPDF planeDensity
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1),
    ← ENNReal.ofReal_inv_of_pos two_pi_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr two_pi_pos.le),
    hnorm]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, hscale, ← Real.exp_add]
  congr 2
  ring

private theorem gaussianPlane_withDensity :
    gaussianPlane = (volume : Measure ℂ).withDensity planeDensity := by
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  let e := Complex.measurableEquivRealProd.symm
  have hpdf : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  rw [gaussianPlane, lintegral_map hh e.measurable,
    gaussianReal_of_var_ne_zero 0 (v := 1) one_ne_zero, prod_withDensity hpdf hpdf]
  calc
    _ = ∫⁻ p : ℝ × ℝ, (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) * h (e p) :=
      lintegral_withDensity_eq_lintegral_mul _ ((hpdf.comp measurable_fst).mul
        (hpdf.comp measurable_snd)) (hh.comp e.measurable)
    _ = ∫⁻ p : ℝ × ℝ, (planeDensity * h) (e p) :=
      lintegral_congr fun p => by simp only [Pi.mul_apply, e, gaussianPDF_prod_eq_planeDensity]
    _ = ∫⁻ z, (planeDensity * h) z :=
      Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb e.measurableEmbedding _
    _ = _ := (lintegral_withDensity_eq_lintegral_mul _ measurable_planeDensity hh).symm

private theorem lintegral_period_window {f : ℝ → ℝ≥0∞} {T : ℝ}
    (hT : 0 < T) (hf : Function.Periodic f T) (a b : ℝ) :
    (∫⁻ α in Ioc a (a + T), f α) = ∫⁻ α in Ioc b (b + T), f α := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  apply IsAddFundamentalDomain.setLIntegral_eq (G := AddSubgroup.zmultiples T)
  · exact isAddFundamentalDomain_Ioc hT a volume
  · exact isAddFundamentalDomain_Ioc hT b volume
  · exact hf.map_vadd_zmultiples

private theorem polarCoord_symm_eq_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem polar_density (p : ℝ × ℝ) :
    ENNReal.ofReal p.1 * planeDensity (Complex.polarCoord.symm p) =
      ENNReal.ofReal (p.1 * Real.exp (-(p.1 ^ 2) / 2)) * (ENNReal.ofReal (2 * π))⁻¹ := by
  rw [planeDensity, Complex.norm_polarCoord_symm, sq_abs, ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  ac_rfl

private theorem lintegral_gaussianPlane_polar_aux {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂gaussianPlane
      = ∫⁻ r, ∫⁻ α, h ((r : ℂ) * Complex.exp (α * Complex.I)) ∂angMeas ∂radMeas := by
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * π))⁻¹
  let d : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2))
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => h ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))
  have hd : Measurable d := by
    dsimp only [d]
    fun_prop
  have hF : Measurable F := by
    dsimp only [F]
    fun_prop
  have hFper (r : ℝ) : Function.Periodic (fun α => F (r, α)) (2 * π) := by
    intro α
    dsimp only [F]
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact congrArg (fun z => h ((r : ℂ) * z)) (Complex.exp_mul_I_periodic (α : ℂ))
  calc
    _ = ∫⁻ z, (planeDensity * h) z := by
      rw [gaussianPlane_withDensity, lintegral_withDensity_eq_lintegral_mul _ measurable_planeDensity hh]
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, d p.1 * (c * F p) := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      refine lintegral_congr fun p => ?_
      rw [smul_eq_mul, Pi.mul_apply, ← mul_assoc, polar_density, polarCoord_symm_eq_exp]
      exact mul_assoc _ _ _
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ α in Ioo (-π) π, d r * (c * F (r, α)) := by
      exact setLIntegral_prod _ ((hd.comp measurable_fst).mul (measurable_const.mul hF)).aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ), d r * ∫⁻ α, F (r, α) ∂angMeas := by
      refine lintegral_congr fun r => ?_
      have hFr : Measurable (fun α => F (r, α)) := hF.comp measurable_prodMk_left
      have hScaled : Measurable (fun α => c * F (r, α)) := measurable_const.mul hFr
      have hwindow : (∫⁻ α in Ioo (-π) π, F (r, α)) =
          ∫⁻ α in Ioc 0 (2 * π), F (r, α) := by
        rw [restrict_Ioo_eq_restrict_Ioc]
        simpa only [show -π + 2 * π = π by ring, zero_add] using
          lintegral_period_window two_pi_pos (hFper r) (-π) 0
      rw [lintegral_const_mul (d r) hScaled, lintegral_const_mul c hFr, hwindow,
        angMeas, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
      exact (lintegral_withDensity_eq_lintegral_mul _ hd hF.lintegral_prod_right').symm

private theorem gaussianPlane_isProbability : IsProbabilityMeasure gaussianPlane := by
  unfold gaussianPlane
  infer_instance

instance instIsProbabilityMeasureRadMeas : IsProbabilityMeasure radMeas := by
  have := gaussianPlane_isProbability
  constructor
  have h := lintegral_gaussianPlane_polar_aux
    (h := fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa only [lintegral_one, measure_univ (μ := gaussianPlane), measure_univ (μ := angMeas)]
    using h.symm

instance instIsProbabilityMeasureBaseMeas (k : ℕ) : IsProbabilityMeasure (baseMeas k) := by
  unfold baseMeas
  infer_instance

theorem measurable_polar :
    Measurable fun p : (ℝ × (Fin k → ℝ)) × ℝ => (polar p.1 p.2 : Space k) := by
  unfold polar
  fun_prop

/-- The radial coordinate is positive `η`-almost everywhere. -/
theorem ae_baseMeas_pos (k : ℕ) : ∀ᵐ u ∂baseMeas k, 0 < u.1 := by
  have hr : ∀ᵐ r ∂radMeas, 0 < r := by
    rw [radMeas]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [baseMeas]
  exact Measure.quasiMeasurePreserving_fst.ae hr

/-- Formula (2.1), for the planar Gaussian. -/
theorem lintegral_gaussianPlane_polar {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂gaussianPlane
      = ∫⁻ r, ∫⁻ α, h ((r : ℂ) * Complex.exp (α * Complex.I)) ∂angMeas ∂radMeas := by
  exact lintegral_gaussianPlane_polar_aux hh

/-- Formula (2.1). -/
theorem lintegral_stdGauss_polar {h : Space k → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂stdGauss k = ∫⁻ u, ∫⁻ α, h (polar u α) ∂angMeas ∂baseMeas k := by
  have := gaussianPlane_isProbability
  have hSlice : Measurable (fun u : ℝ × (Fin k → ℝ) => ∫⁻ α, h (polar u α) ∂angMeas) :=
    (hh.comp measurable_polar).lintegral_prod_right'
  rw [stdGauss, lintegral_prod_symm' _ hh, baseMeas, lintegral_prod_symm' _ hSlice]
  exact lintegral_congr fun y => lintegral_gaussianPlane_polar (hh.comp measurable_prodMk_right)

private theorem stdGauss_eq_polar_map (k : ℕ) :
    stdGauss k = ((baseMeas k).prod angMeas).map (fun p => polar p.1 p.2) := by
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_map hh measurable_polar]
  exact (lintegral_stdGauss_polar hh).trans
    (lintegral_prod (μ := baseMeas k) (ν := angMeas)
      (fun p => h (polar p.1 p.2)) (hh.comp measurable_polar).aemeasurable).symm

/-- A measurable property holds `γ_n`-a.e. iff it holds a.e. on a.e. circular slice. -/
theorem ae_stdGauss_iff_polar {S : Set (Space k)} (hS : MeasurableSet S) :
    (∀ᵐ p ∂stdGauss k, p ∈ S) ↔ ∀ᵐ u ∂baseMeas k, ∀ᵐ α ∂angMeas, polar u α ∈ S := by
  rw [stdGauss_eq_polar_map k]
  exact (mem_ae_map_iff (μ := (baseMeas k).prod angMeas) measurable_polar.aemeasurable hS).trans
    (Measure.ae_prod_mem_iff_ae_ae_mem (μ := baseMeas k) (ν := angMeas) (measurable_polar hS))

/-- Measure of a set through its slices. -/
theorem stdGauss_eq_lintegral_slice {E : Set (Space k)} (hE : MeasurableSet E) :
    stdGauss k E = ∫⁻ u, angMeas (sliceSet E u) ∂baseMeas k := by
  rw [stdGauss_eq_polar_map k, Measure.map_apply measurable_polar hE]
  exact Measure.prod_apply (measurable_polar hE)

end NoiseStability
