import NoiseStability.Theorem11
import NoiseStability.Theorem12
import NoiseStability.Angular.Elementary
import Mathlib.Analysis.Convex.Integral

/-!
# Localized stability on compact sets of base points

Local bounds in (5.3). Restrict the global deficit to `U × U`,
use the infimum on `U × U` and choose one axis
from the average moment of the slices over `U`. The two bounds follow from
the same estimate by applying Jensen's inequality to powers two and three.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

variable {k : ℕ}

private abbrev BaseSpace (k : ℕ) := ℝ × (Fin k → ℝ)

/-- Infimum of the weight over all pairs from a set of base points, as in (5.3). -/
def lambdaK (ρ : ℝ) (K : Set (ℝ × (Fin k → ℝ))) : ℝ :=
  sInf ((fun p : BaseSpace k × BaseSpace k => Lam ρ p.1 p.2) '' (K ×ˢ K))

private theorem continuous_Lam (ρ : ℝ) :
    Continuous (fun p : BaseSpace k × BaseSpace k => Lam ρ p.1 p.2) := by
  unfold Lam kap wRho
  fun_prop

theorem lambdaK_pos {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1)
    {K : Set (ℝ × (Fin k → ℝ))} (hK : IsCompact K) (hne : K.Nonempty)
    (hpos : ∀ u ∈ K, 0 < u.1) : 0 < lambdaK ρ K := by
  refine ((hK.prod hK).lt_sInf_iff_of_continuous (hne.prod hne)
    (continuous_Lam ρ).continuousOn 0).mpr ?_
  intro p hp
  exact Lam_pos (abs_pos.mp hρ0) hρ (hpos _ hp.1) (hpos _ hp.2)

private theorem lambdaK_le (ρ : ℝ) {K : Set (BaseSpace k)} (hK : IsCompact K)
    {u v : BaseSpace k} (hu : u ∈ K) (hv : v ∈ K) : lambdaK ρ K ≤ Lam ρ u v :=
  csInf_le ((hK.prod hK).image (continuous_Lam ρ)).bddBelow ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- The compact envelope supplies a positive lower bound even when U is not closed. -/
theorem lambdaU_pos {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1)
    {K U : Set (ℝ × (Fin k → ℝ))} (hK : IsCompact K)
    (hpos : ∀ u ∈ K, 0 < u.1) (hsub : U ⊆ K) (hu : 0 < baseMeas k U) :
    0 < lambdaK ρ U := by
  have hn := nonempty_of_measure_ne_zero hu.ne'
  apply lt_of_lt_of_le (lambdaK_pos hρ0 hρ hK (hn.mono hsub) hpos)
  refine le_csInf ((hn.prod hn).image _) ?_
  rintro _ ⟨⟨u,v⟩, huv, rfl⟩
  exact lambdaK_le ρ hK (hsub huv.1) (hsub huv.2)

private theorem lambdaU_le (ρ : ℝ) {K U : Set (BaseSpace k)} (hK : IsCompact K)
    (hsub : U ⊆ K) {u v : BaseSpace k} (hu : u ∈ U) (hv : v ∈ U) :
    lambdaK ρ U ≤ Lam ρ u v := by
  refine csInf_le ?_ ⟨(u,v), ⟨hu,hv⟩, rfl⟩
  refine ⟨lambdaK ρ K, ?_⟩
  rintro _ ⟨⟨x,y⟩, hxy, rfl⟩
  exact lambdaK_le ρ hK (hsub hxy.1) (hsub hxy.2)

/-- Gaussian asymmetry above `U`, with one common rotation for all its slices. -/
def localAsymmetry (E : Set (Space k)) (U : Set (ℝ × (Fin k → ℝ))) : ℝ :=
  (⨅ θ : ℝ, stdGauss k
    (symmDiff E (rot θ '' starSet E) ∩ {x | (‖x.1‖, x.2) ∈ U})).toReal

private def localDist (E : Set (Space k)) (θ : ℝ) (u : BaseSpace k) : ℝ :=
  mass (symmDiff (sliceSet E u) (dblArc θ (mass (sliceSet E u))))

private theorem measurable_localDist {E : Set (Space k)} (hE : MeasurableSet E) (θ : ℝ) :
    Measurable (localDist E θ) := by
  have hArc : MeasurableSet {p : BaseSpace k × ℝ | p.2 ∈ dblArc θ (mass (sliceSet E p.1))} := by
    change MeasurableSet {p : BaseSpace k × ℝ |
      Real.arccos |Real.cos (p.2 - θ)| < π * mass (sliceSet E p.1) / 2}
    exact measurableSet_lt (by fun_prop)
      ((((measurable_mass_sliceSet hE).comp measurable_fst).const_mul π).div_const 2)
  exact (measurable_measure_prodMk_left (ν := angMeas)
    ((measurable_polar hE).symmDiff hArc)).ennreal_toReal

private theorem localDist_nonneg (E : Set (Space k)) (θ : ℝ) (u : BaseSpace k) :
    0 ≤ localDist E θ u := ENNReal.toReal_nonneg

private theorem localDist_le_one (E : Set (Space k)) (θ : ℝ) (u : BaseSpace k) :
    localDist E θ u ≤ 1 := measureReal_le_one (μ := angMeas)

private theorem integrable_localDist_pow {E : Set (Space k)} (hE : MeasurableSet E)
    (θ : ℝ) (n : ℕ) {U : Set (BaseSpace k)} :
    IntegrableOn (fun u => localDist E θ u ^ n) U (baseMeas k) := by
  refine Integrable.of_bound ((measurable_localDist hE θ).pow_const n).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (localDist_nonneg E θ u) n)]
  exact pow_le_one₀ (localDist_nonneg E θ u) (localDist_le_one E θ u)

private theorem integrable_localDist {E : Set (Space k)} (hE : MeasurableSet E)
    (θ : ℝ) {U : Set (BaseSpace k)} : IntegrableOn (localDist E θ) U (baseMeas k) := by
  simpa only [pow_one] using integrable_localDist_pow hE θ 1 (U := U)

private theorem localDistance_eq {E : Set (Space k)} (hE : MeasurableSet E)
    {U : Set (BaseSpace k)} (hU : MeasurableSet U) (θ : ℝ) :
    stdGauss k (symmDiff E (rot θ '' starSet E) ∩ {x | (‖x.1‖, x.2) ∈ U}) =
      ENNReal.ofReal (∫ u in U, localDist E θ u ∂baseMeas k) := by
  let B := symmDiff E (rot θ '' starSet E)
  let A := {x : Space k | (‖x.1‖, x.2) ∈ U}
  have hB : MeasurableSet B := hE.symmDiff (measurableSet_rot_image θ (measurableSet_starSet hE))
  have hA : MeasurableSet A := (measurable_fst.norm.prodMk measurable_snd) hU
  have hi := integrable_localDist hE θ (U := U)
  have heq : stdGauss k (B ∩ A) =
      ENNReal.ofReal (∫ u in U, localDist E θ u ∂baseMeas k) := by
    rw [stdGauss_eq_lintegral_slice (hB.inter hA),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (localDist_nonneg E θ)),
      ← lintegral_indicator hU]
    apply lintegral_congr_ae
    filter_upwards [ae_baseMeas_pos k] with u hu
    have huA (α : ℝ) : polar u α ∈ A ↔ u ∈ U := by
      simp only [A, mem_ofPred_eq, polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, Prod.mk.eta]
    by_cases h : u ∈ U
    · have hslice : sliceSet (B ∩ A) u = sliceSet B u := by
        ext α
        simp only [sliceSet, mem_ofPred_eq, mem_inter_iff, huA, h, and_true]
      rw [hslice, indicator_of_mem h]
      change angMeas (symmDiff (sliceSet E u) (sliceSet (rot θ '' starSet E) u)) = _
      rw [sliceSet_rot_starSet E θ hu]
      exact (ENNReal.ofReal_toReal (measure_ne_top angMeas _)).symm
    · have hslice : sliceSet (B ∩ A) u = ∅ := by
        ext α
        simp [sliceSet, huA, h]
      rw [hslice, measure_empty, indicator_of_notMem h]
  exact heq

private theorem localAsymmetry_le {E : Set (Space k)} (hE : MeasurableSet E)
    {U : Set (BaseSpace k)} (hU : MeasurableSet U) (θ : ℝ) :
    localAsymmetry E U ≤ ∫ u in U, localDist E θ u ∂baseMeas k := by
  unfold localAsymmetry
  refine (ENNReal.toReal_mono (measure_ne_top (stdGauss k) _) (iInf_le _ θ)).trans ?_
  rw [localDistance_eq hE hU, ENNReal.toReal_ofReal (integral_nonneg (localDist_nonneg E θ))]

/-- The Gaussian definition agrees with the infimum of angular integrals in §5.1. -/
theorem localAsymmetry_eq_iInf {E : Set (Space k)} (hE : MeasurableSet E)
    {U : Set (ℝ × (Fin k → ℝ))} (hU : MeasurableSet U) :
    localAsymmetry E U = ⨅ θ : ℝ, ∫ u in U,
      mass (symmDiff (sliceSet E u) (dblArc θ (mass (sliceSet E u)))) ∂baseMeas k := by
  let f (θ : ℝ) := ∫ u in U, localDist E θ u ∂baseMeas k
  have hf (θ : ℝ) : 0 ≤ f θ := integral_nonneg (localDist_nonneg E θ)
  have hlo : 0 ≤ ⨅ θ, f θ := le_ciInf hf
  have hb : BddBelow (range f) := ⟨0, forall_mem_range.mpr hf⟩
  change localAsymmetry E U = ⨅ θ, f θ
  refine le_antisymm (le_ciInf (localAsymmetry_le hE hU)) ?_
  unfold localAsymmetry
  rw [← ENNReal.toReal_ofReal hlo]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top _ _) (iInf_le _ 0)) ?_
  apply le_iInf
  intro θ
  rw [localDistance_eq hE hU]
  exact ENNReal.ofReal_le_ofReal (ciInf_le hb θ)

private theorem localDist_jensen {E : Set (Space k)} (hE : MeasurableSet E)
    (θ : ℝ) (U : Set (BaseSpace k)) (n : ℕ) :
    (∫ u in U, localDist E θ u ∂baseMeas k) ^ (n + 1) ≤
      (baseMeas k).real U ^ n * ∫ u in U, localDist E θ u ^ (n + 1) ∂baseMeas k := by
  by_cases hu : baseMeas k U = 0
  · simp [Measure.restrict_eq_zero.mpr hu]
  have hp := ENNReal.toReal_pos hu (measure_ne_top (baseMeas k) U)
  have h := (convexOn_pow (𝕜 := ℝ) (n + 1)).map_set_average_le (continuousOn_pow _)
    isClosed_Ici hu (measure_ne_top _ _) (ae_of_all _ (fun u => localDist_nonneg E θ u))
    (integrable_localDist hE θ) (integrable_localDist_pow hE θ (n + 1))
  simp only [average_eq, measureReal_restrict_apply_univ, smul_eq_mul] at h
  change 0 < (baseMeas k).real U at hp
  rw [mul_pow, pow_succ ((baseMeas k).real U)⁻¹, inv_pow] at h
  rw [mul_comm _ ((baseMeas k).real U)⁻¹, mul_assoc] at h
  exact (inv_mul_le_iff₀ (pow_pos hp n)).mp (le_of_mul_le_mul_left h (inv_pos.mpr hp))

private def localTau (E : Set (Space k)) (u : BaseSpace k) := tau (mass (sliceSet E u))

private theorem localTau_nonneg {E : Set (Space k)} (hE : MeasurableSet E) (u : BaseSpace k) :
    0 ≤ localTau E u :=
  (norm_nonneg _).trans (norm_zeta_le_tau (measurableSet_sliceSet hE u))

private theorem localTau_le (E : Set (Space k)) (u : BaseSpace k) :
    localTau E u ≤ 1 / π :=
  div_le_div_of_nonneg_right (Real.sin_le_one _) Real.pi_pos.le

private theorem integrable_localTau {E : Set (Space k)} (hE : MeasurableSet E)
    {U : Set (BaseSpace k)} : IntegrableOn (localTau E) U (baseMeas k) := by
  have htau : Measurable tau := by unfold tau; fun_prop
  refine Integrable.of_bound (htau.comp (measurable_mass_sliceSet hE)).aestronglyMeasurable
    (1 / π) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (localTau_nonneg hE u)]
  exact localTau_le E u

private theorem integrable_localZeta {E : Set (Space k)} (hE : MeasurableSet E)
    {U : Set (BaseSpace k)} :
    IntegrableOn (fun u => zeta (sliceSet E u)) U (baseMeas k) :=
  Integrable.of_bound (measurable_zeta_sliceSet hE).aestronglyMeasurable (1 / π)
    (ae_of_all _ fun u => (norm_zeta_le_tau (measurableSet_sliceSet hE u)).trans (localTau_le E u))

private theorem localized_kernel_integral {E : Set (Space k)} (hE : MeasurableSet E)
    {K U : Set (BaseSpace k)} (hK : IsCompact K) (hU : MeasurableSet U) (hsub : U ⊆ K) (ρ : ℝ) :
    (∫⁻ u in U, ∫⁻ v in U, ENNReal.ofReal (lambdaK ρ U * defect E E u v)
      ∂baseMeas k ∂baseMeas k) ≤
    ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Lam ρ u v * defect E E u v) ∂baseMeas k ∂baseMeas k := by
  refine le_trans ?_ (setLIntegral_le_lintegral U _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hU] with u hu
  refine le_trans ?_ (setLIntegral_le_lintegral U _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hU] with v hv
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (lambdaU_le ρ hK hsub hu hv) (defect_nonneg hE hE u v))

private theorem localized_moments (hR : CircleRiesz) {ρ : ℝ} (hρ : |ρ| < 1)
    {E : Set (Space k)} (hE : MeasurableSet E) (hes : AntipodalSymm (charFn E))
    {K U : Set (BaseSpace k)} (hK : IsCompact K) (hU : MeasurableSet U) (hsub : U ⊆ K)
    (hlam : 0 ≤ lambdaK ρ U) :
    lambdaK ρ U * ((∫ u in U, localTau E u ∂baseMeas k) ^ 2 -
      ‖∫ u in U, zeta (sliceSet E u) ∂baseMeas k‖ ^ 2) ≤ deficit ρ E := by
  let μ := (baseMeas k).restrict U
  let t := localTau E
  let z (u : BaseSpace k) := zeta (sliceSet E u)
  let P (p : BaseSpace k × BaseSpace k) := z p.1 * (starRingEnd ℂ) (z p.2)
  let F (p : BaseSpace k × BaseSpace k) := lambdaK ρ U * (t p.1 * t p.2 - (P p).re)
  have ht : Integrable t μ := integrable_localTau hE
  have hz : Integrable z μ := integrable_localZeta hE
  have hP : Integrable P (μ.prod μ) := hz.mul_prod (Complex.conjLIE.integrable_comp_iff.mpr hz)
  have hPre : Integrable (fun p => (P p).re) (μ.prod μ) := Complex.reCLM.integrable_comp hP
  have hF : Integrable F (μ.prod μ) := ((ht.mul_prod ht).sub hPre).const_mul _
  have hF0 : 0 ≤ᵐ[μ.prod μ] F := ae_of_all _ fun p =>
    mul_nonneg hlam (defect_nonneg hE hE p.1 p.2)
  have hZeval : (∫ p, (P p).re ∂μ.prod μ) = ‖∫ u, z u ∂μ‖ ^ 2 := by
    calc
      _ = (∫ p, P p ∂μ.prod μ).re := Complex.reCLM.integral_comp_comm hP
      _ = _ := by
        dsimp only [P]
        rw [integral_prod_mul z (fun u => (starRingEnd ℂ) (z u)), integral_conj (f := z),
          Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  apply (ENNReal.ofReal_le_ofReal_iff (deficit_nonneg hR hE hes hρ)).mp
  calc
    _ = ENNReal.ofReal (∫ p, F p ∂μ.prod μ) := by
      dsimp only [F]
      rw [integral_const_mul, integral_sub (ht.mul_prod ht) hPre, hZeval, integral_prod_mul, pow_two]
    _ = ∫⁻ p, ENNReal.ofReal (F p) ∂μ.prod μ := ofReal_integral_eq_lintegral_ofReal hF hF0
    _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (lambdaK ρ U * defect E E u v) ∂μ ∂μ := by
      rw [lintegral_prod _ hF.aemeasurable.ennreal_ofReal]
      rfl
    _ ≤ _ := (localized_kernel_integral hE hK hU hsub ρ).trans (global_deficit_self hR hE hes hρ)

private theorem local_phase (z : ℂ) :
    Complex.exp (-(2 * (z.arg / 2 : ℝ) * Complex.I)) * z = (‖z‖ : ℂ) := by
  rw [show 2 * (z.arg / 2 : ℝ) * Complex.I = z.arg * Complex.I by push_cast; ring]
  calc
    _ = Complex.exp (-(z.arg * Complex.I)) * ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private theorem integrable_local_product {E : Set (Space k)} (hE : MeasurableSet E)
    (θ : ℝ) {U : Set (BaseSpace k)} :
    IntegrableOn (fun u => localTau E u * localDist E θ u ^ 2) U (baseMeas k) := by
  refine (integrable_localTau hE (U := U)).mul_bdd (c := 1)
    ((measurable_localDist hE θ).pow_const (2 : ℕ)).aestronglyMeasurable ?_
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (localDist_nonneg E θ u) (localDist_le_one E θ u)

private theorem localized_axis (hR : CircleRiesz) {ρ : ℝ} (hρ : |ρ| < 1)
    {E : Set (Space k)} (hE : MeasurableSet E) (hes : AntipodalSymm (charFn E))
    {K U : Set (BaseSpace k)} (hK : IsCompact K) (hU : MeasurableSet U) (hsub : U ⊆ K)
    (hlam : 0 ≤ lambdaK ρ U) :
    ∃ θ : ℝ, 2 * lambdaK ρ U * ((∫ u in U, localTau E u ∂baseMeas k) *
      (∫ u in U, localTau E u * localDist E θ u ^ 2 ∂baseMeas k)) ≤ deficit ρ E := by
  let μ := (baseMeas k).restrict U
  let t := localTau E
  let z (u : BaseSpace k) := zeta (sliceSet E u)
  let T := ∫ u, t u ∂μ
  let Z := ∫ u, z u ∂μ
  let θ := Z.arg / 2
  let c := Complex.exp (-(2 * θ * Complex.I))
  let Y := ∫ u, t u * localDist E θ u ^ 2 ∂μ
  have ht : Integrable t μ := integrable_localTau hE
  have hz : Integrable z μ := integrable_localZeta hE
  have hY : Integrable (fun u => t u * localDist E θ u ^ 2) μ := integrable_local_product hE θ
  have hReInt : Integrable (fun u => (c * z u).re) μ :=
    Complex.reCLM.integrable_comp (hz.const_mul c)
  have hRe : (∫ u, (c * z u).re ∂μ) = ‖Z‖ := by
    change (∫ u, Complex.reCLM (c * z u) ∂μ) = _
    rw [Complex.reCLM.integral_comp_comm (hz.const_mul c), integral_const_mul]
    change (c * Z).re = _
    rw [show c * Z = (‖Z‖ : ℂ) from local_phase Z, Complex.ofReal_re]
  have hgap : 2 * Y ≤ T - ‖Z‖ := by
    dsimp only [Y, T]
    rw [← hRe, ← integral_sub ht hReInt, ← integral_const_mul]
    apply integral_mono (hY.const_mul _) (ht.sub hReInt)
    intro u
    change 2 * (t u * localDist E θ u ^ 2) ≤ t u - (c * z u).re
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (sq_le_one_sub_cos (localDist_nonneg E θ u) (localDist_le_one E θ u))
      (mul_nonneg (by norm_num) (localTau_nonneg hE u))).trans
      (bathtub_quant (measurableSet_sliceSet hE u) θ)
  have hT0 : 0 ≤ T := integral_nonneg (localTau_nonneg hE)
  have hY0 : 0 ≤ Y := integral_nonneg fun u =>
    mul_nonneg (localTau_nonneg hE u) (sq_nonneg _)
  refine ⟨θ, ?_⟩
  calc
    _ = lambdaK ρ U * (T * (2 * Y)) := by
      change 2 * lambdaK ρ U * (T * Y) = _
      ring
    _ ≤ lambdaK ρ U * ((T + ‖Z‖) * (T - ‖Z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) hgap
        (by positivity) (by positivity)) hlam
    _ = lambdaK ρ U * (T ^ 2 - ‖Z‖ ^ 2) := by ring
    _ ≤ _ := localized_moments hR hρ hE hes hK hU hsub hlam

private theorem tau_le_interior {δ m : ℝ} (hd : 0 < δ) (hm : m ∈ Icc δ (1 - δ)) :
    tau δ ≤ tau m := by
  have hleft : -(π / 2) ≤ π * δ := by linarith only [Real.pi_pos, mul_pos Real.pi_pos hd]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rcases le_total m (1 / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two hleft
      (by linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
      (mul_le_mul_of_nonneg_left hm.1 Real.pi_pos.le)
  · rw [← Real.sin_pi_sub (π * m)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two hleft
      (by linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
      (by linarith only [mul_le_mul_of_nonneg_left hm.2 Real.pi_pos.le])

/-- Equation (5.3), quadratic estimate for interior proportions. -/
theorem localized_quadratic (hR : CircleRiesz) {k : ℕ} {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1)
    {E : Set (Space k)} (hE : MeasurableSet E) (hes : AntipodalSymm (charFn E))
    {K U : Set (ℝ × (Fin k → ℝ))} (hK : IsCompact K)
    (hpos : ∀ u ∈ K, 0 < u.1) (hU : MeasurableSet U) (hsub : U ⊆ K)
    (hu : 0 < baseMeas k U) {δ : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2)
    (hm : ∀ᵐ u ∂(baseMeas k).restrict U, mass (sliceSet E u) ∈ Icc δ (1 - δ)) :
    2 * lambdaK ρ U * tau δ ^ 2 * localAsymmetry E U ^ 2 ≤ deficit ρ E := by
  have hlam := lambdaU_pos hρ0 hρ hK hpos hsub hu
  obtain ⟨θ, hθ⟩ := localized_axis hR hρ hE hes hK hU hsub hlam.le
  let μ := (baseMeas k).restrict U
  let m := (baseMeas k).real U
  let T := ∫ u, localTau E u ∂μ
  let X := ∫ u, localDist E θ u ∂μ
  let V := ∫ u, localDist E θ u ^ 2 ∂μ
  let Y := ∫ u, localTau E u * localDist E θ u ^ 2 ∂μ
  have hd0 : 0 < tau δ := div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd)
    (mul_lt_of_lt_one_right Real.pi_pos (by linarith only [hd1]))) Real.pi_pos
  have hlow : ∀ᵐ u ∂μ, tau δ ≤ localTau E u := hm.mono fun _ h => tau_le_interior hd h
  have hT : m * tau δ ≤ T := by
    calc
      _ = ∫ _ in U, tau δ ∂baseMeas k := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := integral_mono_ae (integrable_const _) (integrable_localTau hE) hlow
  have hY : tau δ * V ≤ Y := by
    dsimp only [V, Y]
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_localDist_pow hE θ 2).const_mul _)
      (integrable_local_product hE θ) ?_
    exact hlow.mono fun u hu => mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have hT0 : 0 ≤ T := integral_nonneg (localTau_nonneg hE)
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hx : X ^ 2 ≤ m * V := by
    simpa only [pow_one] using localDist_jensen hE θ U 1
  have ha : localAsymmetry E U ^ 2 ≤ X ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (localAsymmetry_le hE hU θ) 2
  calc
    _ ≤ 2 * lambdaK ρ U * tau δ ^ 2 * (m * V) :=
      mul_le_mul_of_nonneg_left (ha.trans hx) (by positivity)
    _ = 2 * lambdaK ρ U * (m * tau δ * (tau δ * V)) := by ring
    _ ≤ 2 * lambdaK ρ U * (T * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hT hY (by positivity) hT0) (by positivity)
    _ ≤ _ := hθ

private theorem localDist_div_pi {E : Set (Space k)} (hE : MeasurableSet E)
    (θ : ℝ) (u : BaseSpace k) : localDist E θ u / π ≤ localTau E u := by
  have h : localDist E θ u ≤ π * localTau E u :=
    (mass_symmDiff_dblArc_le (measurableSet_sliceSet hE u) θ).trans
      (two_min_le_pi_tau ENNReal.toReal_nonneg (measureReal_le_one (μ := angMeas)))
  exact (div_le_iff₀ Real.pi_pos).mpr (by rwa [mul_comm])

/-- Equation (5.3), quartic estimate without a restriction on slice proportions. -/
theorem localized_quartic (hR : CircleRiesz) {k : ℕ} {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1)
    {E : Set (Space k)} (hE : MeasurableSet E) (hes : AntipodalSymm (charFn E))
    {K U : Set (ℝ × (Fin k → ℝ))} (hK : IsCompact K)
    (hpos : ∀ u ∈ K, 0 < u.1) (hU : MeasurableSet U) (hsub : U ⊆ K)
    (hu : 0 < baseMeas k U) :
    2 * lambdaK ρ U / (π ^ 2 * (baseMeas k).real U ^ 2) * localAsymmetry E U ^ 4 ≤
      deficit ρ E := by
  have hlam := lambdaU_pos hρ0 hρ hK hpos hsub hu
  obtain ⟨θ, hθ⟩ := localized_axis hR hρ hE hes hK hU hsub hlam.le
  let μ := (baseMeas k).restrict U
  let m := (baseMeas k).real U
  let T := ∫ u, localTau E u ∂μ
  let X := ∫ u, localDist E θ u ∂μ
  let V := ∫ u, localDist E θ u ^ 3 ∂μ
  let Y := ∫ u, localTau E u * localDist E θ u ^ 2 ∂μ
  have hm : 0 < m := ENNReal.toReal_pos hu.ne' (measure_ne_top (baseMeas k) U)
  have hT : X / π ≤ T := by
    dsimp only [X, T]
    rw [← integral_div]
    exact integral_mono ((integrable_localDist hE θ).div_const π) (integrable_localTau hE)
      (localDist_div_pi hE θ)
  have hY : V / π ≤ Y := by
    dsimp only [V, Y]
    rw [← integral_div]
    apply integral_mono ((integrable_localDist_pow hE θ 3).div_const π)
      (integrable_local_product hE θ)
    intro u
    change localDist E θ u ^ 3 / π ≤ localTau E u * localDist E θ u ^ 2
    rw [show localDist E θ u ^ 3 / π = localDist E θ u / π * localDist E θ u ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (localDist_div_pi hE θ u) (sq_nonneg _)
  have hX0 : 0 ≤ X := integral_nonneg (localDist_nonneg E θ)
  have hV0 : 0 ≤ V := integral_nonneg fun u => pow_nonneg (localDist_nonneg E θ u) _
  have hT0 : 0 ≤ T := integral_nonneg (localTau_nonneg hE)
  have hx : X ^ 3 ≤ m ^ 2 * V := localDist_jensen hE θ U 2
  have ha : localAsymmetry E U ^ 4 ≤ X * (m ^ 2 * V) := by
    calc
      _ ≤ X ^ 4 := pow_le_pow_left₀ ENNReal.toReal_nonneg (localAsymmetry_le hE hU θ) 4
      _ = X * X ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hX0
  calc
    _ ≤ 2 * lambdaK ρ U / (π ^ 2 * m ^ 2) * (X * (m ^ 2 * V)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 2 * lambdaK ρ U * (X / π * (V / π)) := by field_simp [Real.pi_ne_zero, hm.ne']
    _ ≤ 2 * lambdaK ρ U * (T * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hT hY (by positivity) hT0) (by positivity)
    _ ≤ _ := hθ

end NoiseStability
