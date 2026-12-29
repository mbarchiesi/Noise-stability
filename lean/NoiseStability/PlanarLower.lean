import NoiseStability.Theorem11
import NoiseStability.Theorem12
import NoiseStability.Angular.Elementary
import NoiseStability.Angular.Interpolation

/-!
# Theorem 1.4(i) and Proposition 5.1 (Section 5 of the manuscript)

Here `k = 0`. Write `d = 1 - ρ²`, `ν = ρ²/d`, and `bw r = r² e^{-ν r²/2}`, which is the
weight `b(q) = -2 q^ν log q` of (5.4) in the radial variable `q = e^{-r²/2}`. Then
`Lam ρ u v = ρ²/(4 d³) * bw u.1 * bw v.1` (formula (5.4)).

Let `T = ∫ bw τ_u dη`, `Z = ∫ bw ζ_u dη`, choose `θ` with `e^{-2iθ} Z = |Z|` (`θ = 0` if
`Z = 0`), and let `a(u) = σ(A_u △ D_{θ,m_u})`. By Fubini and `global_deficit_self`,
`Δ_ρ(E) ≥ ρ²/(4 d³) (T² - |Z|²)`. By `mass_symmDiff_dblArc_le`, `two_min_le_pi_tau`,
`bathtub_quant` and `sq_le_one_sub_cos`: `a ≤ π τ`, so `T ≥ (1/π) ∫ bw a`, and
`T - |Z| = ∫ bw (τ - Re(e^{-2iθ} ζ)) ≥ 2 ∫ bw τ a² ≥ (2/π) ∫ bw a³`. Hence (5.6):
`Δ_ρ(E) ≥ ρ²/(2 π² d³) (∫ bw a)(∫ bw a³)`.

If `|ρ| ≤ 1/√2` then `ν ≤ 1` and `bw r ≥ min{q, 1-q}` with `q = e^{-r²/2}`
(`nu_le_one`, `two_mul_le_bweight`, `min_le_two_mul`). Under the radial law, `q` is uniform
on `(0, 1)` (`radMeas_map_exp`), so `integral_le_interpolation` gives
`∫ a dη ≤ (1 + 4^{2/3}) ((∫ bw a)(∫ bw a³))^{1/4}`. Finally
`𝒜(E) ≤ ∫ a dη` by `stdGauss_symmDiff_rot_starSet`. This gives the constant
`c = ρ²/(2 π² d³ (1 + 4^{2/3})⁴)`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

/-- The radial weight `b` of (5.4) in the variable `r`: `r² e^{-ν r²/2}`, `ν = ρ²/(1-ρ²)`. -/
def bw (ρ r : ℝ) : ℝ := r ^ 2 * Real.exp (-(ρ ^ 2 / (1 - ρ ^ 2)) * r ^ 2 / 2)

private def radialQ (r : ℝ) : ℝ := Real.exp (-(r ^ 2) / 2)

private def radiusOfQ (q : ℝ) : ℝ := Real.sqrt (-2 * Real.log q)

private theorem measurable_radialQ : Measurable radialQ := by
  unfold radialQ
  fun_prop

private theorem radialQ_mem_Ioo {r : ℝ} (hr : 0 < r) : radialQ r ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [sq_pos_of_pos hr])⟩

private theorem radialQ_image : radialQ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact radialQ_mem_Ioo hr
  · intro hq
    have hlog := Real.log_neg hq.1 hq.2
    have hpos : 0 < -2 * Real.log q := by linarith
    refine ⟨radiusOfQ q, Real.sqrt_pos.mpr hpos, ?_⟩
    rw [radialQ, radiusOfQ, Real.sq_sqrt hpos.le,
      show -(-2 * Real.log q) / 2 = Real.log q by ring, Real.exp_log hq.1]

private theorem hasDerivAt_radialQ (r : ℝ) : HasDerivAt radialQ (-(r * radialQ r)) r := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have hdiv : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-(2 * r) / 2) r := by
    simpa only [Pi.neg_apply] using hpow.neg.div_const 2
  rw [show -(r * radialQ r) = radialQ r * (-(2 * r) / 2) by ring]
  exact hdiv.exp

/-- Under the radial law, `q = e^{-r²/2}` is uniform on `(0, 1)`. -/
theorem radMeas_map_exp :
    Measure.map (fun r : ℝ => Real.exp (-(r ^ 2) / 2)) radMeas = volume.restrict (Ioo (0 : ℝ) 1) := by
  change Measure.map radialQ radMeas = _
  have hanti : AntitoneOn radialQ (Ioi (0 : ℝ)) := by
    intro r hr s hs hrs
    apply Real.exp_le_exp.mpr
    have hsq := (sq_le_sq₀ (mem_Ioi.mp hr).le (mem_Ioi.mp hs).le).mpr hrs
    linarith only [hsq]
  refine Measure.ext fun s hs => ?_
  have hpre := measurable_radialQ hs
  rw [Measure.map_apply measurable_radialQ hs, radMeas, withDensity_apply _ hpre,
    Measure.restrict_restrict hpre, Measure.restrict_apply hs]
  have h := lintegral_deriv_eq_volume_image_of_antitoneOn (hpre.inter measurableSet_Ioi)
    (fun r _ => (hasDerivAt_radialQ r).hasDerivWithinAt) (hanti.mono inter_subset_right)
  rw [image_preimage_inter, radialQ_image] at h
  simpa only [neg_neg, radialQ] using h

/-- Formula (5.4): in the plane the weight `Λ_ρ` factors. -/
theorem Lam_eq_bw (ρ : ℝ) (u v : ℝ × (Fin 0 → ℝ)) :
    Lam ρ u v = ρ ^ 2 / (4 * (1 - ρ ^ 2) ^ 3) * (bw ρ u.1 * bw ρ v.1) := by
  have hexp : -(ρ ^ 2 * (u.1 ^ 2 + v.1 ^ 2)) / (2 * (1 - ρ ^ 2)) =
      -(ρ ^ 2 / (1 - ρ ^ 2)) * u.1 ^ 2 / 2 + -(ρ ^ 2 / (1 - ρ ^ 2)) * v.1 ^ 2 / 2 := by
    rw [div_mul_eq_div_div]
    ring
  simp only [Lam, kap, wRho, bw, Finset.sum_of_isEmpty, Nat.cast_zero, zero_add, add_zero,
    mul_zero, zero_div]
  rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, hexp, Real.exp_add]
  by_cases hd : 1 - ρ ^ 2 = 0
  · simp [hd]
  · field_simp [hd]

private theorem abs_lt_one_of_small_rho {ρ : ℝ} (hρ : |ρ| ≤ 1 / Real.sqrt 2) : |ρ| < 1 := by
  have hsq := (sq_le_sq₀ (abs_nonneg ρ) (show 0 ≤ 1 / Real.sqrt 2 by positivity)).mpr hρ
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  exact (sq_lt_one_iff_abs_lt_one ρ).mp (by linarith only [hsq])

/-- Lower bound for the weight in the radial variable. -/
theorem min_le_bw {ρ : ℝ} (hρ : |ρ| ≤ 1 / Real.sqrt 2) {r : ℝ} (hr : 0 < r) :
    min (Real.exp (-(r ^ 2) / 2)) (1 - Real.exp (-(r ^ 2) / 2)) ≤ bw ρ r := by
  change min (radialQ r) (1 - radialQ r) ≤ _
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr (abs_lt_one_of_small_rho hρ))
  have hq := radialQ_mem_Ioo hr
  have hweight : -2 * (radialQ r) ^ (ρ ^ 2 / (1 - ρ ^ 2)) * Real.log (radialQ r) = bw ρ r := by
    rw [Real.rpow_def_of_pos hq.1, radialQ, Real.log_exp, bw]
    rw [show -(r ^ 2) / 2 * (ρ ^ 2 / (1 - ρ ^ 2)) = -(ρ ^ 2 / (1 - ρ ^ 2)) * r ^ 2 / 2 by ring]
    ring
  rw [← hweight]
  exact (min_le_two_mul hq.1.le hq.2.le).trans
    (two_mul_le_bweight (div_nonneg (sq_nonneg ρ) hd.le) (nu_le_one hρ) hq.1 hq.2)

private abbrev LowerPlanarBase := ℝ × (Fin 0 → ℝ)

private theorem bw_nonneg (ρ r : ℝ) : 0 ≤ bw ρ r := by
  unfold bw
  positivity

private theorem bw_le (ρ : ℝ) (hν : 0 < ρ ^ 2 / (1 - ρ ^ 2)) (r : ℝ) :
    bw ρ r ≤ 2 / (ρ ^ 2 / (1 - ρ ^ 2)) := by
  let ν := ρ ^ 2 / (1 - ρ ^ 2)
  let x := ν * r ^ 2 / 2
  have hx : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have hprod : x * Real.exp (-x) ≤ 1 := by
    calc
      _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hscaled : bw ρ r * ν / 2 = x * Real.exp (-x) := by
    rw [bw, show -(ρ ^ 2 / (1 - ρ ^ 2)) * r ^ 2 / 2 = -x by dsimp only [x, ν]; ring]
    dsimp only [x]
    ring
  exact (le_div_iff₀ hν).mpr (by linarith only [hscaled, hprod])

private theorem integrable_bw_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hν : 0 < ρ ^ 2 / (1 - ρ ^ 2)) {f : LowerPlanarBase → F}
    (hf : AEStronglyMeasurable f (baseMeas 0)) {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C) :
    Integrable (fun u => bw ρ u.1 • f u) (baseMeas 0) := by
  have hw : Measurable fun u : LowerPlanarBase => bw ρ u.1 := by
    unfold bw
    fun_prop
  refine Integrable.of_bound (hw.aestronglyMeasurable.smul hf) (2 / (ρ ^ 2 / (1 - ρ ^ 2)) * C)
    (ae_of_all _ fun u => ?_)
  rw [norm_smul, Real.norm_of_nonneg (bw_nonneg ρ u.1)]
  exact mul_le_mul (bw_le ρ hν u.1) (hC u) (norm_nonneg _) (div_nonneg (by norm_num) hν.le)

private def sliceTau (E : Set (Space 0)) (u : LowerPlanarBase) : ℝ := tau (mass (sliceSet E u))

private def sliceDistance (E : Set (Space 0)) (θ : ℝ) (u : LowerPlanarBase) : ℝ :=
  mass (symmDiff (sliceSet E u) (dblArc θ (mass (sliceSet E u))))

private theorem measurable_sliceDistance {E : Set (Space 0)} (hE : MeasurableSet E) (θ : ℝ) :
    Measurable (sliceDistance E θ) := by
  have hArc : MeasurableSet {p : LowerPlanarBase × ℝ | p.2 ∈ dblArc θ (mass (sliceSet E p.1))} := by
    change MeasurableSet {p : LowerPlanarBase × ℝ |
      Real.arccos |Real.cos (p.2 - θ)| < π * mass (sliceSet E p.1) / 2}
    exact measurableSet_lt (by fun_prop)
      ((((measurable_mass_sliceSet hE).comp measurable_fst).const_mul π).div_const 2)
  exact (measurable_measure_prodMk_left (ν := angMeas) ((measurable_polar hE).symmDiff hArc)).ennreal_toReal

private theorem sliceDistance_nonneg (E : Set (Space 0)) (θ : ℝ) (u : LowerPlanarBase) :
    0 ≤ sliceDistance E θ u := ENNReal.toReal_nonneg

private theorem sliceDistance_le_one (E : Set (Space 0)) (θ : ℝ) (u : LowerPlanarBase) :
    sliceDistance E θ u ≤ 1 := measureReal_le_one (μ := angMeas)

private theorem integrable_bw_sliceDistance_pow {ρ : ℝ} (hν : 0 < ρ ^ 2 / (1 - ρ ^ 2))
    {E : Set (Space 0)} (hE : MeasurableSet E) (θ : ℝ) (n : ℕ) :
    Integrable (fun u : LowerPlanarBase => bw ρ u.1 * sliceDistance E θ u ^ n) (baseMeas 0) := by
  simpa only [smul_eq_mul] using integrable_bw_smul hν
    ((measurable_sliceDistance hE θ).pow_const n).aestronglyMeasurable (C := 1) (fun u => by
      rw [Real.norm_of_nonneg (pow_nonneg (sliceDistance_nonneg E θ u) n)]
      exact pow_le_one₀ (sliceDistance_nonneg E θ u) (sliceDistance_le_one E θ u))

private theorem sliceDistance_le_pi_tau {E : Set (Space 0)} (hE : MeasurableSet E) (θ : ℝ)
    (u : LowerPlanarBase) : sliceDistance E θ u ≤ π * sliceTau E u :=
  (mass_symmDiff_dblArc_le (measurableSet_sliceSet hE u) θ).trans
    (two_min_le_pi_tau ENNReal.toReal_nonneg (measureReal_le_one (μ := angMeas)))

private theorem sliceDistance_cubed_le {E : Set (Space 0)} (hE : MeasurableSet E) (θ : ℝ)
    (u : LowerPlanarBase) : (2 / π) * sliceDistance E θ u ^ 3 ≤
      sliceTau E u - (Complex.exp (-(2 * θ * Complex.I)) * zeta (sliceSet E u)).re := by
  have hdist : sliceDistance E θ u / π ≤ sliceTau E u :=
    (div_le_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using sliceDistance_le_pi_tau hE θ u)
  have htau : 0 ≤ sliceTau E u :=
    (norm_nonneg _).trans (norm_zeta_le_tau (measurableSet_sliceSet hE u))
  have hcos := sq_le_one_sub_cos (sliceDistance_nonneg E θ u) (sliceDistance_le_one E θ u)
  calc
    _ = 2 * (sliceDistance E θ u / π) * sliceDistance E θ u ^ 2 := by ring
    _ ≤ 2 * sliceTau E u * sliceDistance E θ u ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num)) (sq_nonneg _)
    _ ≤ 2 * sliceTau E u * (1 - Real.cos (π * sliceDistance E θ u / 2)) :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    _ ≤ _ := bathtub_quant (measurableSet_sliceSet hE u) θ

private theorem integral_defect_le_deficit (hR : CircleRiesz) {E : Set (Space 0)}
    (hE : MeasurableSet E) (hEs : AntipodalSymm (charFn E)) {ρ : ℝ} (hρ : |ρ| < 1)
    {t : LowerPlanarBase → ℝ} {z : LowerPlanarBase → ℂ}
    (ht : Integrable t (baseMeas 0)) (hz : Integrable z (baseMeas 0)) {C : ℝ}
    (hfactor : ∀ u v, Lam ρ u v * defect E E u v =
      C * (t u * t v - (z u * (starRingEnd ℂ) (z v)).re)) :
    C * ((∫ u, t u ∂baseMeas 0) ^ 2 - ‖∫ u, z u ∂baseMeas 0‖ ^ 2) ≤ deficit ρ E := by
  let μ := baseMeas 0
  let P (p : LowerPlanarBase × LowerPlanarBase) := z p.1 * (starRingEnd ℂ) (z p.2)
  let F (p : LowerPlanarBase × LowerPlanarBase) := C * (t p.1 * t p.2 - (P p).re)
  have hP : Integrable P (μ.prod μ) := hz.mul_prod (Complex.conjLIE.integrable_comp_iff.mpr hz)
  have hPre : Integrable (fun p => (P p).re) (μ.prod μ) := Complex.reCLM.integrable_comp hP
  have hF : Integrable F (μ.prod μ) := ((ht.mul_prod ht).sub hPre).const_mul C
  have hF0 : 0 ≤ᵐ[μ.prod μ] F := ae_of_all _ fun p => by
    change 0 ≤ C * (t p.1 * t p.2 - (z p.1 * (starRingEnd ℂ) (z p.2)).re)
    rw [← hfactor, Lam]
    exact mul_nonneg (mul_nonneg (by positivity) (wRho_pos hρ _ _).le) (defect_nonneg hE hE _ _)
  have hZeval : (∫ p, (P p).re ∂μ.prod μ) = ‖∫ u, z u ∂μ‖ ^ 2 := by
    calc
      _ = (∫ p, P p ∂μ.prod μ).re := Complex.reCLM.integral_comp_comm hP
      _ = _ := by
        dsimp only [P]
        rw [integral_prod_mul z (fun u => (starRingEnd ℂ) (z u)), integral_conj (f := z),
          Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  apply (ENNReal.ofReal_le_ofReal_iff (deficit_nonneg hR hE hEs hρ)).mp
  calc
    _ = ENNReal.ofReal (∫ p, F p ∂μ.prod μ) := by
      dsimp only [F]
      rw [integral_const_mul, integral_sub (ht.mul_prod ht) hPre, hZeval, integral_prod_mul, pow_two]
    _ = ∫⁻ p, ENNReal.ofReal (F p) ∂μ.prod μ := ofReal_integral_eq_lintegral_ofReal hF hF0
    _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Lam ρ u v * defect E E u v) ∂μ ∂μ := by
      rw [lintegral_prod _ hF.aemeasurable.ennreal_ofReal]
      simp only [F, P, hfactor]
    _ ≤ _ := global_deficit_self hR hE hEs hρ

private theorem phase_mul_eq_norm (z : ℂ) :
    Complex.exp (-(2 * (z.arg / 2 : ℝ) * Complex.I)) * z = (‖z‖ : ℂ) := by
  rw [show 2 * (z.arg / 2 : ℝ) * Complex.I = z.arg * Complex.I by push_cast; ring]
  calc
    _ = Complex.exp (-(z.arg * Complex.I)) * ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private theorem weighted_distance_le_deficit (hR : CircleRiesz) {E : Set (Space 0)}
    (hE : MeasurableSet E) (hEs : AntipodalSymm (charFn E)) {ρ : ℝ} (hρ : |ρ| < 1)
    (hν : 0 < ρ ^ 2 / (1 - ρ ^ 2)) :
    ∃ θ : ℝ, ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3) *
      ((∫ u : LowerPlanarBase, bw ρ u.1 * sliceDistance E θ u ∂baseMeas 0) *
        (∫ u : LowerPlanarBase, bw ρ u.1 * sliceDistance E θ u ^ 3 ∂baseMeas 0)) ≤ deficit ρ E := by
  let μ := baseMeas 0
  let t (u : LowerPlanarBase) := bw ρ u.1 * sliceTau E u
  let z (u : LowerPlanarBase) := (bw ρ u.1 : ℂ) * zeta (sliceSet E u)
  let T := ∫ u, t u ∂μ
  let Z := ∫ u, z u ∂μ
  have hnorm (u : LowerPlanarBase) : ‖zeta (sliceSet E u)‖ ≤ sliceTau E u :=
    norm_zeta_le_tau (measurableSet_sliceSet hE u)
  have ht0 (u : LowerPlanarBase) : 0 ≤ sliceTau E u := (norm_nonneg _).trans (hnorm u)
  have ht1 (u : LowerPlanarBase) : sliceTau E u ≤ 1 / π :=
    div_le_div_of_nonneg_right (Real.sin_le_one _) Real.pi_pos.le
  have htm : Measurable (sliceTau E) := by
    have hτ : Measurable tau := by unfold tau; fun_prop
    exact hτ.comp (measurable_mass_sliceSet hE)
  have ht : Integrable t μ := by
    simpa only [t, smul_eq_mul] using integrable_bw_smul hν htm.aestronglyMeasurable
      (fun u => by rw [Real.norm_of_nonneg (ht0 u)]; exact ht1 u)
  have hz : Integrable z μ := by
    simpa only [z, Complex.real_smul] using integrable_bw_smul hν
      (measurable_zeta_sliceSet hE).aestronglyMeasurable (fun u => (hnorm u).trans (ht1 u))
  let C := ρ ^ 2 / (4 * (1 - ρ ^ 2) ^ 3)
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hdeficit : C * (T ^ 2 - ‖Z‖ ^ 2) ≤ deficit ρ E := by
    apply integral_defect_le_deficit hR hE hEs hρ ht hz
    intro u v
    rw [Lam_eq_bw, defect]
    dsimp only [C, t, z, sliceTau]
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm (↑(bw ρ u.1) : ℂ), ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  let θ := Z.arg / 2
  let c : ℂ := Complex.exp (-(2 * θ * Complex.I))
  let a := sliceDistance E θ
  let X := ∫ u : LowerPlanarBase, bw ρ u.1 * a u ∂μ
  let Y := ∫ u : LowerPlanarBase, bw ρ u.1 * a u ^ 3 ∂μ
  have hc : c * Z = (‖Z‖ : ℂ) := phase_mul_eq_norm Z
  have hcz := hz.const_mul c
  have hReInt : Integrable (fun u => (c * z u).re) μ := Complex.reCLM.integrable_comp hcz
  have hRe : (∫ u, (c * z u).re ∂μ) = ‖Z‖ := by
    change (∫ u, Complex.reCLM (c * z u) ∂μ) = _
    rw [Complex.reCLM.integral_comp_comm hcz, integral_const_mul]
    change (c * Z).re = _
    rw [hc, Complex.ofReal_re]
  have hXi : Integrable (fun u : LowerPlanarBase => bw ρ u.1 * a u) μ := by
    simpa only [pow_one] using integrable_bw_sliceDistance_pow hν hE θ 1
  have hYi : Integrable (fun u : LowerPlanarBase => bw ρ u.1 * a u ^ 3) μ :=
    integrable_bw_sliceDistance_pow hν hE θ 3
  have hX : X / π ≤ T := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    rw [mul_comm T π]
    dsimp only [X, T]
    rw [← integral_const_mul]
    apply integral_mono hXi (ht.const_mul π)
    intro u
    dsimp only [t, Pi.mul_apply]
    rw [mul_left_comm π]
    exact mul_le_mul_of_nonneg_left (sliceDistance_le_pi_tau hE θ u) (bw_nonneg ρ u.1)
  have hY : (2 / π) * Y ≤ T - ‖Z‖ := by
    dsimp only [Y, T]
    rw [← hRe, ← integral_sub ht hReInt, ← integral_const_mul]
    apply integral_mono (hYi.const_mul _) (ht.sub hReInt)
    intro u
    dsimp only [t, z, Pi.mul_apply, Pi.sub_apply]
    rw [mul_left_comm c, Complex.re_ofReal_mul, ← mul_sub, mul_left_comm (2 / π)]
    exact mul_le_mul_of_nonneg_left (sliceDistance_cubed_le hE θ u) (bw_nonneg ρ u.1)
  have hT0 : 0 ≤ T := integral_nonneg fun u => mul_nonneg (bw_nonneg ρ u.1) (ht0 u)
  have hY0 : 0 ≤ (2 / π) * Y := mul_nonneg (by positivity)
    (integral_nonneg fun u => mul_nonneg (bw_nonneg ρ u.1) (pow_nonneg (sliceDistance_nonneg E θ u) _))
  refine ⟨θ, ?_⟩
  change ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3) * (X * Y) ≤ deficit ρ E
  calc
    _ = C * ((X / π) * ((2 / π) * Y)) := by
      dsimp only [C]
      field_simp [Real.pi_ne_zero, hd.ne']
      ring
    _ ≤ C * ((T + ‖Z‖) * (T - ‖Z‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hX.trans (le_add_of_nonneg_right (norm_nonneg _))) hY hY0
        (add_nonneg hT0 (norm_nonneg _))) hC
    _ = C * (T ^ 2 - ‖Z‖ ^ 2) := by ring
    _ ≤ _ := hdeficit

private theorem integral_radial_interpolation {a : LowerPlanarBase → ℝ} (ha : Measurable a)
    (h0 : ∀ u, 0 ≤ a u) (h1 : ∀ u, a u ≤ 1) {ρ : ℝ} (hρ : |ρ| ≤ 1 / Real.sqrt 2)
    (hX : Integrable (fun u => bw ρ u.1 * a u) (baseMeas 0))
    (hY : Integrable (fun u => bw ρ u.1 * a u ^ 3) (baseMeas 0)) :
    (∫ u, a u ∂baseMeas 0) ≤ (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) *
      ((∫ u : LowerPlanarBase, bw ρ u.1 * a u ∂baseMeas 0) *
        (∫ u : LowerPlanarBase, bw ρ u.1 * a u ^ 3 ∂baseMeas 0)) ^ (1 / 4 : ℝ) := by
  let q (u : LowerPlanarBase) := radialQ u.1
  let f (s : ℝ) := a (radiusOfQ s, 0)
  let w (s : ℝ) := min s (1 - s)
  let moment (n : ℕ) := ∫ s in Ioo (0 : ℝ) 1, w s * f s ^ n
  have hradius : Measurable radiusOfQ :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.const_mul (-2))
  have hf : Measurable f := ha.comp (hradius.prodMk measurable_const)
  have hw : Measurable w := measurable_id.min (measurable_const.sub measurable_id)
  have hq : Measurable q := measurable_radialQ.comp measurable_fst
  have hmap : Measure.map q (baseMeas 0) = volume.restrict (Ioo (0 : ℝ) 1) := by
    change Measure.map (radialQ ∘ Prod.fst) (baseMeas 0) = _
    rw [baseMeas, ← Measure.map_map measurable_radialQ measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact radMeas_map_exp
  have hinv : ∀ᵐ u ∂baseMeas 0, f (q u) = a u := by
    filter_upwards [ae_baseMeas_pos 0] with u hu
    have hr : radiusOfQ (radialQ u.1) = u.1 := by
      rw [radiusOfQ, radialQ, Real.log_exp, show -2 * (-(u.1 ^ 2) / 2) = u.1 ^ 2 by ring,
        Real.sqrt_sq_eq_abs, abs_of_pos hu]
    dsimp only [f, q]
    rw [hr, show (0 : Fin 0 → ℝ) = u.2 from Subsingleton.elim _ _]
  have hmapInt (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ s in Ioo (0 : ℝ) 1, g s) = ∫ u, g (q u) ∂baseMeas 0 := by
    rw [← hmap]
    exact integral_map hq.aemeasurable hg.aestronglyMeasurable
  have hw0 {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ w s :=
    le_min hs.1.le (sub_nonneg.mpr hs.2.le)
  have hm0 (n : ℕ) : 0 ≤ moment n := setIntegral_nonneg measurableSet_Ioo fun s hs =>
    mul_nonneg (hw0 hs) (pow_nonneg (h0 _) n)
  have hmoment (n : ℕ) (hi : Integrable (fun u => bw ρ u.1 * a u ^ n) (baseMeas 0)) :
      moment n ≤ ∫ u : LowerPlanarBase, bw ρ u.1 * a u ^ n ∂baseMeas 0 := by
    have hn : 0 ≤ᵐ[baseMeas 0] fun u => w (q u) * f (q u) ^ n :=
      (ae_baseMeas_pos 0).mono fun u hu =>
        mul_nonneg (hw0 (radialQ_mem_Ioo hu)) (pow_nonneg (h0 _) n)
    calc
      moment n = ∫ u, w (q u) * f (q u) ^ n ∂baseMeas 0 :=
        hmapInt (fun s => w s * f s ^ n) (hw.mul (hf.pow_const n))
      _ ≤ _ := by
        refine integral_mono_of_nonneg hn hi ?_
        filter_upwards [hinv, ae_baseMeas_pos 0] with u hu hur
        change min (radialQ u.1) (1 - radialQ u.1) * f (q u) ^ n ≤ _
        rw [hu]
        exact mul_le_mul_of_nonneg_right (min_le_bw hρ hur) (pow_nonneg (h0 u) n)
  have hx : moment 1 ≤ ∫ u : LowerPlanarBase, bw ρ u.1 * a u ∂baseMeas 0 := by
    simpa only [pow_one] using hmoment 1 (by simpa only [pow_one] using hX)
  have hx0 : 0 ≤ ∫ u : LowerPlanarBase, bw ρ u.1 * a u ∂baseMeas 0 :=
    integral_nonneg fun u => mul_nonneg (bw_nonneg ρ u.1) (h0 u)
  have h := integral_le_interpolation f hf (fun s => h0 _) (fun s => h1 _)
  rw [hmapInt f hf, integral_congr_ae hinv] at h
  have h' : (∫ u, a u ∂baseMeas 0) ≤
      (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) * (moment 1 * moment 3) ^ (1 / 4 : ℝ) := by
    simpa only [moment, w, pow_one] using h
  exact h'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg (hm0 1) (hm0 3)) (mul_le_mul hx (hmoment 3 hY) (hm0 3) hx0)
      (by norm_num)) (by positivity))

private theorem asymmetry_le_integral_sliceDistance {E : Set (Space 0)} (hE : MeasurableSet E)
    (θ : ℝ) : asymmetry E ≤ ∫ u, sliceDistance E θ u ∂baseMeas 0 := by
  have h0 : 0 ≤ᵐ[baseMeas 0] sliceDistance E θ := ae_of_all _ (sliceDistance_nonneg E θ)
  have hi : Integrable (sliceDistance E θ) (baseMeas 0) :=
    Integrable.of_bound (measurable_sliceDistance hE θ).aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (sliceDistance_nonneg E θ u)]
      exact sliceDistance_le_one E θ u)
  have hreal : ENNReal.ofReal (∫ u, sliceDistance E θ u ∂baseMeas 0) =
      stdGauss 0 (symmDiff E (rot θ '' starSet E)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi h0, stdGauss_symmDiff_rot_starSet hE θ]
    exact lintegral_congr fun u => ENNReal.ofReal_toReal (measure_ne_top angMeas _)
  calc
    _ ≤ (stdGauss 0 (symmDiff E (rot θ '' starSet E))).toReal :=
      ENNReal.toReal_mono (measure_ne_top (stdGauss 0) _) (iInf_le _ θ)
    _ = _ := by rw [← hreal, ENNReal.toReal_ofReal (integral_nonneg_of_ae h0)]

/-- Theorem 1.4(i) below the threshold and at the threshold, with constant (5.8). -/
theorem quartic_lower_bound (hR : CircleRiesz) {ρ : ℝ} (hρ0 : 0 < |ρ|)
    (hρ : |ρ| ≤ 1 / Real.sqrt 2) {E : Set (Space 0)} (hE : MeasurableSet E)
    (hEs : AntipodalSymm (charFn E)) :
    ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3 * (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) ^ 4) * asymmetry E ^ 4
      ≤ deficit ρ E := by
  have hρ' := abs_lt_one_of_small_rho hρ
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ')
  have hne : ρ ≠ 0 := by
    intro hz
    simp [hz] at hρ0
  have hν := div_pos (sq_pos_of_ne_zero hne) hd
  obtain ⟨θ, hθ⟩ := weighted_distance_le_deficit hR hE hEs hρ' hν
  let a := sliceDistance E θ
  let X := ∫ u : LowerPlanarBase, bw ρ u.1 * a u ∂baseMeas 0
  let Y := ∫ u : LowerPlanarBase, bw ρ u.1 * a u ^ 3 ∂baseMeas 0
  let K := 1 + (4 : ℝ) ^ (2 / 3 : ℝ)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hX0 : 0 ≤ X := integral_nonneg fun u =>
    mul_nonneg (bw_nonneg ρ u.1) (sliceDistance_nonneg E θ u)
  have hY0 : 0 ≤ Y := integral_nonneg fun u =>
    mul_nonneg (bw_nonneg ρ u.1) (pow_nonneg (sliceDistance_nonneg E θ u) _)
  have hX : Integrable (fun u : LowerPlanarBase => bw ρ u.1 * a u) (baseMeas 0) := by
    simpa only [pow_one] using integrable_bw_sliceDistance_pow hν hE θ 1
  have hY := integrable_bw_sliceDistance_pow hν hE θ 3
  have hb : asymmetry E ≤ K * (X * Y) ^ (1 / 4 : ℝ) :=
    (asymmetry_le_integral_sliceDistance hE θ).trans
      (integral_radial_interpolation (measurable_sliceDistance hE θ)
        (sliceDistance_nonneg E θ) (sliceDistance_le_one E θ) hρ hX hY)
  have hasy0 : 0 ≤ asymmetry E := ENNReal.toReal_nonneg
  have hpow := pow_le_pow_left₀ hasy0 hb 4
  have hroot : ((X * Y) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = X * Y := by
    rw [← Real.rpow_ofNat _ 4, ← Real.rpow_mul (mul_nonneg hX0 hY0),
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, hroot] at hpow
  change ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3 * K ^ 4) * asymmetry E ^ 4 ≤ deficit ρ E
  calc
    _ ≤ ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3 * K ^ 4) * (K ^ 4 * (X * Y)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3) * (X * Y) := by
      field_simp [Real.pi_ne_zero, hd.ne', hK.ne']
    _ ≤ _ := hθ

/-- Theorem 1.4(i) in the quartic regime. -/
theorem quartic_regime (hR : CircleRiesz) : QuarticLower := by
  intro ρ hρ0 hρ
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr (abs_lt_one_of_small_rho hρ))
  have hne : ρ ≠ 0 := by
    intro hz
    simp [hz] at hρ0
  refine ⟨ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3 * (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) ^ 4),
    by positivity, ?_⟩
  intro E hE hEs
  exact quartic_lower_bound hR hρ0 hρ hE hEs

/-! ## The high-correlation regime (Proposition 5.1)

Write `s = ν - 1 > 0` and `A = 𝒜(E)`. It suffices to discard `q < A / 2`:
on the remaining interval we bound `A^s log(e/A)` by a constant times
`q^s log(e/q)`, using `s log(q/A) ≤ (q/A)^s`. This avoids differentiating
the weight and gives a different positive constant in the same estimate.
-/

private def loss (s : ℝ) : ℝ := 2 * ((2 : ℝ) ^ s + 1 / s)

private theorem loss_pos {s : ℝ} (hs : 0 < s) : 0 < loss s := by
  unfold loss
  positivity

private theorem log_scale {s A q : ℝ} (hs : 0 < s) (hA : 0 < A) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hcut : A / 2 ≤ q) :
    A ^ s * Real.log (Real.exp 1 / A) ≤
      ((2 : ℝ) ^ s + 1 / s) * q ^ s * (1 - Real.log q) := by
  have hlog := Real.log_nonpos hq.1.le hq.2.le
  have hqA := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hq.1 hA) s)
  rw [Real.log_rpow (div_pos hq.1 hA), Real.div_rpow hq.1.le hA.le] at hqA
  have h₁ : A ^ s * Real.log (q / A) ≤ q ^ s / s := by
    apply (le_div_iff₀ hs).mpr
    have hc : s * Real.log (q / A) ≤ q ^ s / A ^ s := by linarith only [hqA]
    linarith only [(le_div_iff₀ (Real.rpow_pos_of_pos hA s)).mp hc]
  have h₂ : A ^ s ≤ (2 : ℝ) ^ s * q ^ s := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq.1.le]
    exact Real.rpow_le_rpow hA.le (by linarith only [hcut]) hs.le
  calc
    _ = A ^ s * (1 - Real.log q) + A ^ s * Real.log (q / A) := by
      rw [Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp,
        Real.log_div hq.1.ne' hA.ne']
      ring
    _ ≤ (2 : ℝ) ^ s * q ^ s * (1 - Real.log q) + q ^ s / s * (1 - Real.log q) :=
      add_le_add (mul_le_mul_of_nonneg_right h₂ (by linarith only [hlog]))
        (h₁.trans (le_mul_of_one_le_right (div_nonneg (Real.rpow_nonneg hq.1.le _) hs.le)
          (by linarith only [hlog])))
    _ = _ := by ring

private theorem weight_on_tail_cutoff {ρ A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hs : 0 < ρ ^ 2 / (1 - ρ ^ 2) - 1) (hcut : A / 2 ≤ radialQ r) :
    A ^ (ρ ^ 2 / (1 - ρ ^ 2) - 1) * Real.log (Real.exp 1 / A) *
        min (radialQ r) (1 - radialQ r) ≤ loss (ρ ^ 2 / (1 - ρ ^ 2) - 1) * bw ρ r := by
  let q := radialQ r
  let s := ρ ^ 2 / (1 - ρ ^ 2) - 1
  have hq : q ∈ Ioo (0 : ℝ) 1 := radialQ_mem_Ioo hr
  have hq0 := hq.1
  have hg : 0 ≤ min q (1 - q) := le_min hq0.le (sub_nonneg.mpr hq.2.le)
  have hlog := Real.log_nonpos hq0.le hq.2.le
  have hedge : (1 - Real.log q) * min q (1 - q) ≤ 2 * (-2 * q * Real.log q) := by
    have h := (min_le_two_mul hq0.le hq.2.le).trans
      (two_mul_le_bweight (ν := 1) zero_le_one le_rfl hq0 hq.2)
    rw [Real.rpow_one] at h
    linarith only [h, mul_le_mul_of_nonneg_right (min_le_left q (1 - q)) (neg_nonneg.mpr hlog),
      mul_nonpos_of_nonneg_of_nonpos hq0.le hlog]
  have hw : q ^ s * (-2 * q * Real.log q) = bw ρ r := by
    rw [show q ^ s * (-2 * q * Real.log q) = -2 * (q ^ s * q) * Real.log q by ring,
      ← Real.rpow_add_one hq0.ne', show s + 1 = ρ ^ 2 / (1 - ρ ^ 2) by dsimp [s]; ring,
      Real.rpow_def_of_pos hq0]
    dsimp only [q, radialQ, bw]
    rw [Real.log_exp, show -(r ^ 2) / 2 * (ρ ^ 2 / (1 - ρ ^ 2)) =
      -(ρ ^ 2 / (1 - ρ ^ 2)) * r ^ 2 / 2 by ring]
    ring
  calc
    _ ≤ ((2 : ℝ) ^ s + 1 / s) * q ^ s * (1 - Real.log q) * min q (1 - q) :=
      mul_le_mul_of_nonneg_right (log_scale hs hA hq hcut) hg
    _ ≤ ((2 : ℝ) ^ s + 1 / s) * q ^ s * (2 * (-2 * q * Real.log q)) := by
      rw [mul_assoc _ (1 - Real.log q)]
      have hs' : 0 < s := hs
      exact mul_le_mul_of_nonneg_left hedge (by positivity)
    _ = _ := by
      change _ = loss s * bw ρ r
      rw [← hw, loss]
      ring

private theorem integral_cutoff {a : ℝ → ℝ} (ha : Measurable a)
    (h0 : ∀ q, 0 ≤ a q) (h1 : ∀ q, a q ≤ 1) {A : ℝ} (hA : 0 < A)
    (hAint : A ≤ ∫ q in Ioo (0 : ℝ) 1, a q) :
    A / 2 ≤ ∫ q in Ioo (0 : ℝ) 1, (Ici (A / 2)).indicator a q := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hi : Integrable a μ := IntegrableOn.of_bound (by simp [Real.volume_Ioo])
    ha.aestronglyMeasurable 1 (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (h0 q)]
      exact h1 q)
  let f := (Ici (A / 2)).indicator a
  let g := (Ioo 0 (A / 2)).indicator (1 : ℝ → ℝ)
  have hf : Integrable f μ := hi.indicator measurableSet_Ici
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
  have hgi : (∫ q, g q ∂μ) ≤ A / 2 := by
    dsimp only [g, μ]
    rw [integral_indicator_one measurableSet_Ioo, measureReal_restrict_apply measurableSet_Ioo]
    refine (measureReal_mono inter_subset_left (by simp [Real.volume_Ioo])).trans ?_
    rw [Real.volume_real_Ioo_of_le (by positivity : 0 ≤ A / 2), sub_zero]
  have hbound : A ≤ (∫ q, f q ∂μ) + ∫ q, g q ∂μ := by
    rw [← integral_add hf hg]
    refine hAint.trans (integral_mono_ae hi (hf.add hg) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    change a q ≤ f q + g q
    dsimp only [f, g]
    rcases lt_or_ge q (A / 2) with h | h
    · rw [indicator_of_notMem (notMem_Ici.mpr h), indicator_of_mem (show q ∈ Ioo 0 (A / 2)
        from ⟨hq.1, h⟩), zero_add]
      exact h1 q
    · rw [indicator_of_mem (mem_Ici.mpr h)]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _)
  change A / 2 ≤ ∫ q, f q ∂μ
  linarith only [hbound, hgi]

private theorem high_interpolation {a : LowerPlanarBase → ℝ} (ha : Measurable a)
    (h0 : ∀ u, 0 ≤ a u) (h1 : ∀ u, a u ≤ 1) {ρ A : ℝ}
    (hs : 0 < ρ ^ 2 / (1 - ρ ^ 2) - 1) (hA : 0 < A) (hA1 : A ≤ 1)
    (hAint : A ≤ ∫ u, a u ∂baseMeas 0)
    (hi : ∀ n : ℕ, Integrable (fun u => bw ρ u.1 * a u ^ n) (baseMeas 0)) :
    (A ^ (ρ ^ 2 / (1 - ρ ^ 2) - 1) * Real.log (Real.exp 1 / A)) ^ 2 * (A / 2) ^ 4 ≤
      (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) ^ 4 * loss (ρ ^ 2 / (1 - ρ ^ 2) - 1) ^ 2 *
      ((∫ u : LowerPlanarBase, bw ρ u.1 * a u ∂baseMeas 0) *
        (∫ u : LowerPlanarBase, bw ρ u.1 * a u ^ 3 ∂baseMeas 0)) := by
  let q (u : LowerPlanarBase) := radialQ u.1
  let g (t : ℝ) := a (radiusOfQ t, 0)
  let f := (Ici (A / 2)).indicator g
  let w (t : ℝ) := min t (1 - t)
  let J (n : ℕ) := ∫ t in Ioo (0 : ℝ) 1, w t * f t ^ n
  let X (n : ℕ) := ∫ u : LowerPlanarBase, bw ρ u.1 * a u ^ n ∂baseMeas 0
  let s := ρ ^ 2 / (1 - ρ ^ 2) - 1
  let L := A ^ s * Real.log (Real.exp 1 / A)
  have hL : 0 ≤ L := by
    refine mul_nonneg (Real.rpow_nonneg hA.le _) ?_
    rw [Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp]
    linarith only [Real.log_nonpos hA.le hA1]
  have hradius : Measurable radiusOfQ :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.const_mul (-2))
  have hg : Measurable g := ha.comp (hradius.prodMk measurable_const)
  have hf : Measurable f := hg.indicator measurableSet_Ici
  have hf0 : ∀ t, 0 ≤ f t := indicator_nonneg fun _ _ => h0 _
  have hf1 : ∀ t, f t ≤ 1 := fun t => by
    by_cases ht : t ∈ Ici (A / 2)
    · rw [show f t = g t from indicator_of_mem ht _]
      exact h1 _
    · rw [show f t = 0 from indicator_of_notMem ht _]
      exact zero_le_one
  have hw : Measurable w := measurable_id.min (measurable_const.sub measurable_id)
  have hq : Measurable q := measurable_radialQ.comp measurable_fst
  have hmap : Measure.map q (baseMeas 0) = volume.restrict (Ioo (0 : ℝ) 1) := by
    change Measure.map (radialQ ∘ Prod.fst) (baseMeas 0) = _
    rw [baseMeas, ← Measure.map_map measurable_radialQ measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact radMeas_map_exp
  have hinv : ∀ᵐ u ∂baseMeas 0, g (q u) = a u := by
    filter_upwards [ae_baseMeas_pos 0] with u hu
    have hr : radiusOfQ (radialQ u.1) = u.1 := by
      rw [radiusOfQ, radialQ, Real.log_exp, show -2 * (-(u.1 ^ 2) / 2) = u.1 ^ 2 by ring,
        Real.sqrt_sq_eq_abs, abs_of_pos hu]
    dsimp only [g, q]
    rw [hr, show (0 : Fin 0 → ℝ) = u.2 from Subsingleton.elim _ _]
  have hmapInt (b : ℝ → ℝ) (hb : Measurable b) :
      (∫ t in Ioo (0 : ℝ) 1, b t) = ∫ u, b (q u) ∂baseMeas 0 := by
    rw [← hmap]
    exact integral_map hq.aemeasurable hb.aestronglyMeasurable
  have hw0 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ w t :=
    le_min ht.1.le (sub_nonneg.mpr ht.2.le)
  have hJ0 (n : ℕ) : 0 ≤ J n := setIntegral_nonneg measurableSet_Ioo fun t ht =>
    mul_nonneg (hw0 ht) (pow_nonneg (hf0 t) n)
  have hX0 (n : ℕ) : 0 ≤ X n := integral_nonneg fun u =>
    mul_nonneg (bw_nonneg ρ u.1) (pow_nonneg (h0 u) n)
  have hd := loss_pos hs
  have hmoment (n : ℕ) (hn : n ≠ 0) : L * J n ≤ loss s * X n := by
    dsimp only [J, X]
    rw [hmapInt (fun t => w t * f t ^ n) (hw.mul (hf.pow_const n)), ← integral_const_mul,
      ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((hi n).const_mul _) ?_
    · filter_upwards [ae_baseMeas_pos 0] with u hu
      exact mul_nonneg hL (mul_nonneg (hw0 (radialQ_mem_Ioo hu)) (pow_nonneg (hf0 _) _))
    filter_upwards [hinv, ae_baseMeas_pos 0] with u hu hur
    change L * (w (q u) * f (q u) ^ n) ≤ loss s * (bw ρ u.1 * a u ^ n)
    by_cases hcut : q u ∈ Ici (A / 2)
    · rw [show f (q u) = g (q u) from indicator_of_mem hcut _, hu, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_on_tail_cutoff hA hur hs hcut)
        (pow_nonneg (h0 u) _)
    · rw [show f (q u) = 0 from indicator_of_notMem hcut _, zero_pow hn, mul_zero, mul_zero]
      exact mul_nonneg hd.le (mul_nonneg (bw_nonneg ρ u.1) (pow_nonneg (h0 u) n))
  have hcut : A / 2 ≤ ∫ t in Ioo (0 : ℝ) 1, f t := by
    apply integral_cutoff hg (fun _ => h0 _) (fun _ => h1 _) hA
    rw [hmapInt g hg, integral_congr_ae hinv]
    exact hAint
  let K := 1 + (4 : ℝ) ^ (2 / 3 : ℝ)
  have hb : A / 2 ≤ K * (J 1 * J 3) ^ (1 / 4 : ℝ) := by
    apply hcut.trans
    simpa only [K, J, w, pow_one] using integral_le_interpolation f hf hf0 hf1
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ A / 2) hb 4
  have hroot : ((J 1 * J 3) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = J 1 * J 3 := by
    rw [← Real.rpow_ofNat _ 4, ← Real.rpow_mul (mul_nonneg (hJ0 1) (hJ0 3)),
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, hroot] at hp
  have hprod := mul_le_mul (hmoment 1 (by decide)) (hmoment 3 (by decide))
    (mul_nonneg hL (hJ0 3)) (mul_nonneg hd.le (hX0 1))
  calc
    _ ≤ L ^ 2 * (K ^ 4 * (J 1 * J 3)) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = K ^ 4 * (L * J 1 * (L * J 3)) := by ring
    _ ≤ K ^ 4 * (loss s * X 1 * (loss s * X 3)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = K ^ 4 * loss s ^ 2 * (X 1 * X 3) := by ring
    _ = _ := by simp only [K, s, X, pow_one]

theorem planar_asymmetry_le_one (E : Set (Space 0)) : asymmetry E ≤ 1 := by
  calc
    _ ≤ (stdGauss 0 (symmDiff E (rot 0 '' starSet E))).toReal :=
      ENNReal.toReal_mono (measure_ne_top (stdGauss 0) _) (iInf_le _ (0 : ℝ))
    _ ≤ 1 := measureReal_le_one (μ := stdGauss 0)

private theorem exponent_identity {ρ A : ℝ} (hd : 0 < 1 - ρ ^ 2) (hA : 0 < A) :
    A ^ (2 / (1 - ρ ^ 2)) =
      (A ^ (ρ ^ 2 / (1 - ρ ^ 2) - 1)) ^ 2 * A ^ 4 := by
  have he : 2 / (1 - ρ ^ 2) = (ρ ^ 2 / (1 - ρ ^ 2) - 1) * 2 + 4 := by
    field_simp [hd.ne']
    ring
  rw [he, Real.rpow_add hA, Real.rpow_mul hA.le, Real.rpow_two, Real.rpow_ofNat]

/-- Proposition 5.1. At `𝒜(E) = 0` the left side evaluates to zero. -/
theorem beyond_log_lower_bound (hR : CircleRiesz) {ρ : ℝ} (hlarge : 1 / Real.sqrt 2 < |ρ|)
    (hρ1 : |ρ| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      c * asymmetry E ^ (2 / (1 - ρ ^ 2)) * Real.log (Real.exp 1 / asymmetry E) ^ 2 ≤
        deficit ρ E := by
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ1)
  have hthreshold : 0 < 1 / Real.sqrt 2 := by positivity
  have hsq := (sq_lt_sq₀ hthreshold.le (abs_nonneg ρ)).mpr hlarge
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs] at hsq
  have hs : 0 < ρ ^ 2 / (1 - ρ ^ 2) - 1 :=
    sub_pos.mpr ((lt_div_iff₀ hd).mpr (by linarith only [hsq]))
  have hν : 0 < ρ ^ 2 / (1 - ρ ^ 2) := by linarith only [hs]
  let C := ρ ^ 2 / (2 * π ^ 2 * (1 - ρ ^ 2) ^ 3)
  let K := 1 + (4 : ℝ) ^ (2 / 3 : ℝ)
  let D := loss (ρ ^ 2 / (1 - ρ ^ 2) - 1)
  have hC : 0 < C := div_pos (by linarith only [hsq]) (by positivity)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hD : 0 < D := loss_pos hs
  refine ⟨C / (16 * (K ^ 4 * D ^ 2)), by positivity, ?_⟩
  intro E hE hEs
  have hA0 : 0 ≤ asymmetry E := ENNReal.toReal_nonneg
  rcases hA0.eq_or_lt with hz | hA
  · rw [← hz, Real.zero_rpow (by positivity : 2 / (1 - ρ ^ 2) ≠ 0), mul_zero, zero_mul]
    exact deficit_nonneg hR hE hEs hρ1
  obtain ⟨θ, hθ⟩ := weighted_distance_le_deficit hR hE hEs hρ1 hν
  have hi := high_interpolation (measurable_sliceDistance hE θ)
    (sliceDistance_nonneg E θ) (sliceDistance_le_one E θ) hs hA
    (planar_asymmetry_le_one E) (asymmetry_le_integral_sliceDistance hE θ)
    (integrable_bw_sliceDistance_pow hν hE θ)
  let s := ρ ^ 2 / (1 - ρ ^ 2) - 1
  let L := Real.log (Real.exp 1 / asymmetry E)
  let X := ∫ u : LowerPlanarBase, bw ρ u.1 * sliceDistance E θ u ∂baseMeas 0
  let Y := ∫ u : LowerPlanarBase, bw ρ u.1 * sliceDistance E θ u ^ 3 ∂baseMeas 0
  calc
    _ = C / (K ^ 4 * D ^ 2) * ((asymmetry E ^ s * L) ^ 2 * (asymmetry E / 2) ^ 4) := by
      rw [exponent_identity hd hA, mul_comm (16 : ℝ), div_mul_eq_div_div]
      dsimp only [L, s]
      ring
    _ ≤ C / (K ^ 4 * D ^ 2) * (K ^ 4 * D ^ 2 * (X * Y)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = C * (X * Y) := by field_simp [hK.ne', hD.ne']
    _ ≤ _ := hθ

/-- Theorem 1.4(i) for `1/√2 < |ρ| < 1`. -/
theorem beyond_lower_bound (hR : CircleRiesz) {ρ : ℝ} (hlarge : 1 / Real.sqrt 2 < |ρ|)
    (hρ1 : |ρ| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      c * asymmetry E ^ (2 / (1 - ρ ^ 2)) ≤ deficit ρ E := by
  obtain ⟨c, hc, h⟩ := beyond_log_lower_bound hR hlarge hρ1
  refine ⟨c, hc, ?_⟩
  intro E hE hEs
  have hA0 : 0 ≤ asymmetry E := ENNReal.toReal_nonneg
  rcases hA0.eq_or_lt with hz | hA
  · have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ1)
    rw [← hz, Real.zero_rpow (by positivity : 2 / (1 - ρ ^ 2) ≠ 0), mul_zero]
    exact deficit_nonneg hR hE hEs hρ1
  have hl : 1 ≤ Real.log (Real.exp 1 / asymmetry E) := by
    rw [Real.log_div (Real.exp_pos _).ne' hA.ne', Real.log_exp]
    exact (le_sub_self_iff 1).mpr (Real.log_nonpos hA.le (planar_asymmetry_le_one E))
  apply le_trans _ (h E hE hEs)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)

end NoiseStability
