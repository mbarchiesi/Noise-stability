import NoiseStability.Angular.Defs

/-!
# The quantitative angular bathtub inequality (Lemma 4.1)

Let `A` be a measurable subset of the circle, `m = σ(A)`, `D = D_{θ,m}`, and
`c(α) = cos(2(α - θ))`, so that `Re(e^{-2iθ} ζ(A)) = ∫_A c dσ` and `∫_D c dσ = τ(m)`.

Both `D \ A` and `A \ D` have `σ`-measure `d/2`, where `d = σ(A △ D)`. On `D` one has
`c > cos(π m)`, on the complement `c ≤ cos(π m)`. Among subsets of `D` of measure `d/2` the
integral of `c` is smallest on the layer of `D` where `c` is smallest (four pieces adjacent to
the endpoints of the two arcs); among subsets of the complement of `D` it is largest on the
adjacent outer layer. Subtracting the integrals over the two layers gives, with `a = π m`
and `ℓ = π d / 2`,
`[2 sin a - sin(a - ℓ) - sin(a + ℓ)]/π = 2 τ(m) (1 - cos ℓ)`.

Equivalently `τ(m) - ∫_A c dσ = ∫ (𝟙_D - 𝟙_A)(c - cos(π m)) dσ`, with a nonnegative integrand.
No symmetry of `A` is needed.
-/

open MeasureTheory Set Real

namespace NoiseStability

private theorem angMeas_isProbability : IsProbabilityMeasure angMeas := by
  constructor
  rw [angMeas, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

attribute [local instance] angMeas_isProbability

private theorem mass_nonneg (A : Set ℝ) : 0 ≤ mass A := ENNReal.toReal_nonneg

private theorem mass_le_one (A : Set ℝ) : mass A ≤ 1 :=
  measureReal_le_one (μ := angMeas)

private theorem dblArc_measurable (θ m : ℝ) : MeasurableSet (dblArc θ m) := by
  exact measurableSet_lt (f := fun x => Real.arccos |Real.cos (x - θ)|) (by fun_prop)
    measurable_const

private theorem mem_dblArc_zero_iff {m x : ℝ} (hx : x ∈ Ioc (-(π / 2)) (π / 2)) :
    x ∈ dblArc 0 m ↔ x ∈ Ioo (-(π * m / 2)) (π * m / 2) := by
  have habs : |x| ≤ π / 2 := abs_le.mpr ⟨hx.1.le, hx.2⟩
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩
  change Real.arccos |Real.cos (x - 0)| < π * m / 2 ↔ _
  rw [sub_zero, abs_of_nonneg hcos, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg x) (by linarith [Real.pi_pos] : |x| ≤ π)]
  exact abs_lt

-- Translate the period window to the center of the arc, then integrate over one period.
private theorem integral_dblArc {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f π) (θ : ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (∫ x in dblArc θ m, f (x - θ) ∂angMeas) =
      (∫ x in -(π * m / 2)..π * m / 2, f x) / π := by
  let g := (dblArc 0 m).indicator f
  have hshift : (dblArc θ m).indicator (fun x => f (x - θ)) = fun x => g (x - θ) := by
    funext x
    have hx : x ∈ dblArc θ m ↔ x - θ ∈ dblArc 0 m := by simp [dblArc]
    dsimp only [g]
    by_cases h : x ∈ dblArc θ m
    · rw [indicator_of_mem h, indicator_of_mem (hx.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mpr h)]
  have hπ : Function.Periodic g π := by
    intro x
    have hx : x + π ∈ dblArc 0 m ↔ x ∈ dblArc 0 m := by simp [dblArc, Real.cos_add_pi]
    dsimp only [g]
    by_cases h : x ∈ dblArc 0 m
    · rw [indicator_of_mem (hx.mpr h), indicator_of_mem h, hp x]
    · rw [indicator_of_notMem (mt hx.mp h), indicator_of_notMem h]
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    ⟨hf.integrableOn_Ioc.indicator (dblArc_measurable 0 m),
      hf.integrableOn_Ioc.indicator (dblArc_measurable 0 m)⟩
  have htwice : (∫ x in (0 - θ)..(2 * π - θ), g x) =
      2 * ∫ x in -(π / 2)..π / 2, g x := by
    rw [show 2 * π - θ = (0 - θ + π) + π by ring,
      hπ.intervalIntegral_add_eq_add (0 - θ) (0 - θ + π) hi,
      hπ.intervalIntegral_add_eq (0 - θ) (-(π / 2)),
      show -(π / 2) + π = π / 2 by ring, two_mul]
  have hwindow : (∫ x in -(π / 2)..π / 2, g x) =
      ∫ x in -(π * m / 2)..π * m / 2, f x := by
    have hr : π * m / 2 ≤ π / 2 := by
      gcongr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1 Real.pi_pos.le
    have hr0 : 0 ≤ π * m / 2 := by positivity
    have hsets : Ioc (-(π / 2)) (π / 2) ∩ dblArc 0 m = Ioo (-(π * m / 2)) (π * m / 2) := by
      ext x
      constructor
      · rintro ⟨hx, hD⟩
        exact (mem_dblArc_zero_iff hx).1 hD
      · intro hx
        have hx' : x ∈ Ioc (-(π / 2)) (π / 2) :=
          ⟨(neg_le_neg hr).trans_lt hx.1, hx.2.le.trans hr⟩
        exact ⟨hx', (mem_dblArc_zero_iff hx').2 hx⟩
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2),
      intervalIntegral.integral_of_le (by linarith : -(π * m / 2) ≤ π * m / 2)]
    dsimp only [g]
    rw [setIntegral_indicator (dblArc_measurable 0 m), hsets, ← integral_Ioc_eq_integral_Ioo]
  rw [← integral_indicator (dblArc_measurable θ m), hshift, angMeas, integral_smul_measure,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * π),
    intervalIntegral.integral_comp_sub_right, htwice, hwindow,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem mass_dblArc_eq (θ : ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    mass (dblArc θ m) = m := by
  have h := integral_dblArc (f := fun _ => (1 : ℝ)) continuous_const (fun _ => rfl) θ hm0 hm1
  rw [setIntegral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h
  change angMeas.real (dblArc θ m) = m
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

private noncomputable def angularCos (θ x : ℝ) : ℝ := Real.cos (2 * (x - θ))

private theorem integral_angularCos_dblArc (θ : ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (∫ x in dblArc θ m, angularCos θ x ∂angMeas) = tau m := by
  have hp : Function.Periodic (fun x => Real.cos (2 * x)) π := by
    intro x
    change Real.cos (2 * (x + π)) = Real.cos (2 * x)
    rw [mul_add, Real.cos_add_two_pi]
  unfold angularCos tau
  rw [integral_dblArc (by fun_prop) hp θ hm0 hm1,
    intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (2 : ℝ) ≠ 0), integral_cos,
    show 2 * (π * m / 2) = π * m by ring, show 2 * -(π * m / 2) = -(π * m) by ring,
    Real.sin_neg, smul_eq_mul]
  ring

private theorem mem_dblArc_iff_cos {θ m x : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    x ∈ dblArc θ m ↔ Real.cos (π * m) < angularCos θ x := by
  let d := Real.arccos |Real.cos (x - θ)|
  have hd0 : 0 ≤ d := Real.arccos_nonneg _
  have hd1 : d ≤ π / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  have hc' : Real.cos d = |Real.cos (x - θ)| :=
    Real.cos_arccos (by linarith [abs_nonneg (Real.cos (x - θ))]) (Real.abs_cos_le_one _)
  have hc : Real.cos (2 * d) = angularCos θ x := by
    rw [angularCos, Real.cos_two_mul, Real.cos_two_mul, hc', sq_abs]
  have hm : π * m ∈ Icc 0 π :=
    ⟨mul_nonneg Real.pi_pos.le hm0, mul_le_of_le_one_right Real.pi_pos.le hm1⟩
  have hd : 2 * d ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  change d < π * m / 2 ↔ Real.cos (π * m) < angularCos θ x
  rw [← hc, Real.strictAntiOn_cos.lt_iff_gt hm hd]
  constructor <;> intro h <;> linarith

private theorem integrable_angularCos (θ : ℝ) : Integrable (angularCos θ) angMeas := by
  refine Integrable.of_bound (by unfold angularCos; fun_prop) 1 (ae_of_all _ fun x => ?_)
  simpa only [angularCos, Real.norm_eq_abs] using Real.abs_cos_le_one (2 * (x - θ))

private theorem integral_angularCos_le_tau {A : Set ℝ} (hA : MeasurableSet A) (θ : ℝ) :
    (∫ x in A, angularCos θ x ∂angMeas) ≤ tau (mass A) := by
  let m := mass A
  let D := dblArc θ m
  let t := Real.cos (π * m)
  let f := fun x => angularCos θ x - t
  have hm0 : 0 ≤ m := mass_nonneg A
  have hm1 : m ≤ 1 := mass_le_one A
  have hD : MeasurableSet D := dblArc_measurable θ m
  have hf : Integrable f angMeas := (integrable_angularCos θ).sub (integrable_const t)
  have hcmp : A.indicator f ≤ D.indicator f := by
    intro x
    have hx : x ∈ D ↔ t < angularCos θ x := mem_dblArc_iff_cos hm0 hm1
    by_cases hDmem : x ∈ D
    · rw [indicator_of_mem hDmem]
      by_cases hAmem : x ∈ A
      · rw [indicator_of_mem hAmem]
      · rw [indicator_of_notMem hAmem]
        exact sub_nonneg.mpr (hx.mp hDmem).le
    · rw [indicator_of_notMem hDmem]
      by_cases hAmem : x ∈ A
      · rw [indicator_of_mem hAmem]
        exact sub_nonpos.mpr (le_of_not_gt (mt hx.mpr hDmem))
      · rw [indicator_of_notMem hAmem]
  have hle := integral_mono (hf.indicator hA) (hf.indicator hD) hcmp
  rw [integral_indicator hA, integral_indicator hD] at hle
  have hsub (S : Set ℝ) :
      (∫ x in S, f x ∂angMeas) = (∫ x in S, angularCos θ x ∂angMeas) - mass S * t := by
    dsimp only [f]
    rw [integral_sub (integrable_angularCos θ).integrableOn (integrable_const t),
      setIntegral_const, smul_eq_mul]
    rfl
  rw [hsub A, hsub D, show mass D = m from mass_dblArc_eq θ hm0 hm1,
    show (∫ x in D, angularCos θ x ∂angMeas) = tau m from integral_angularCos_dblArc θ hm0 hm1] at hle
  exact (sub_le_sub_iff_right (m * t)).mp hle

private theorem re_zeta_eq_integral (A : Set ℝ) (θ : ℝ) :
    (Complex.exp (-(2 * θ * Complex.I)) * zeta A).re = ∫ x in A, angularCos θ x ∂angMeas := by
  let f : ℝ → ℂ := fun x => Complex.exp (2 * x * Complex.I)
  let c := Complex.exp (-(2 * θ * Complex.I))
  have hf : Integrable f angMeas := by
    refine Integrable.of_bound (by dsimp only [f]; fun_prop) 1 (ae_of_all _ fun x => ?_)
    simpa only [f, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (Complex.norm_exp_ofReal_mul_I (2 * x)).le
  change (c * (∫ x in A, f x ∂angMeas)).re = _
  rw [← integral_const_mul, ← RCLike.re_eq_complex_re, ← integral_re (hf.integrableOn.const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (Complex.exp (-(2 * θ * Complex.I)) * Complex.exp (2 * x * Complex.I)).re = _
  rw [← Complex.exp_add, show -(2 * θ * Complex.I) + 2 * x * Complex.I =
    ((2 * (x - θ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rfl

/-- `Re(e^{-2iθ} ζ(A)) ≤ τ(σ(A))`. -/
theorem re_zeta_le_tau {A : Set ℝ} (hA : MeasurableSet A) (θ : ℝ) :
    (Complex.exp (-(2 * θ * Complex.I)) * zeta A).re ≤ tau (mass A) := by
  rw [re_zeta_eq_integral]
  exact integral_angularCos_le_tau hA θ

/-- `|ζ(A)| ≤ τ(σ(A))`. -/
theorem norm_zeta_le_tau {A : Set ℝ} (hA : MeasurableSet A) : ‖zeta A‖ ≤ tau (mass A) := by
  let θ := (zeta A).arg / 2
  have hphase : 2 * θ * Complex.I = (zeta A).arg * Complex.I := by
    dsimp only [θ]
    push_cast
    ring
  have hrot : Complex.exp (-(2 * θ * Complex.I)) * zeta A = (‖zeta A‖ : ℂ) := by
    rw [hphase]
    calc
      _ = Complex.exp (-((zeta A).arg * Complex.I)) *
          ((‖zeta A‖ : ℂ) * Complex.exp ((zeta A).arg * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  simpa only [hrot, Complex.ofReal_re] using re_zeta_le_tau hA θ

private theorem setIntegral_union_add_inter {f : ℝ → ℝ} (hf : Integrable f angMeas)
    {A B : Set ℝ} (hB : MeasurableSet B) :
    (∫ x in A ∪ B, f x ∂angMeas) + (∫ x in A ∩ B, f x ∂angMeas) =
      (∫ x in A, f x ∂angMeas) + (∫ x in B, f x ∂angMeas) := by
  have hU := integral_inter_add_sdiff (s := A ∪ B) (t := B) hB hf.integrableOn
  have hA := integral_inter_add_sdiff (s := A) (t := B) hB hf.integrableOn
  rw [union_inter_cancel_right, union_sdiff_right] at hU
  linarith only [hU, hA]

private theorem bathtub_quant_integral {A : Set ℝ} (hA : MeasurableSet A) (θ : ℝ) :
    2 * tau (mass A) * (1 - Real.cos (π * mass (symmDiff A (dblArc θ (mass A))) / 2))
      ≤ tau (mass A) - ∫ x in A, angularCos θ x ∂angMeas := by
  let m := mass A
  let D := dblArc θ m
  let d := mass (symmDiff A D)
  have hm0 : 0 ≤ m := mass_nonneg A
  have hm1 : m ≤ 1 := mass_le_one A
  have hD : MeasurableSet D := dblArc_measurable θ m
  have hDmass : mass D = m := mass_dblArc_eq θ hm0 hm1
  have htotal : mass (A ∪ D) + mass (A ∩ D) = m + m := by
    have h := measureReal_union_add_inter (μ := angMeas) (s := A) hD
      (measure_ne_top _ _) (measure_ne_top _ _)
    change mass (A ∪ D) + mass (A ∩ D) = m + mass D at h
    rwa [hDmass] at h
  have hsplit : mass (A ∩ D) + d = mass (A ∪ D) := by
    have h := measureReal_inter_add_sdiff (μ := angMeas) (s := A ∪ D) (hA.inter hD)
      (measure_ne_top _ _)
    have hs : A ∩ D ⊆ A ∪ D := inter_subset_left.trans subset_union_left
    change mass ((A ∪ D) ∩ (A ∩ D)) + mass ((A ∪ D) \ (A ∩ D)) = _ at h
    rw [inter_eq_right.mpr hs,
      ← show symmDiff A D = (A ∪ D) \ (A ∩ D) from symmDiff_eq_sup_sdiff_inf A D] at h
    exact h
  have hminus : mass (A ∩ D) = m - d / 2 := by linarith only [htotal, hsplit]
  have hplus : mass (A ∪ D) = m + d / 2 := by linarith only [htotal, hsplit]
  -- The intersection and union have masses m − d/2 and m + d/2, respectively.
  have hbound := add_le_add (integral_angularCos_le_tau (hA.union hD) θ)
    (integral_angularCos_le_tau (hA.inter hD) θ)
  rw [setIntegral_union_add_inter (integrable_angularCos θ) hD,
    show (∫ x in D, angularCos θ x ∂angMeas) = tau m from integral_angularCos_dblArc θ hm0 hm1,
    hplus, hminus] at hbound
  have htau : tau (m + d / 2) + tau (m - d / 2) = 2 * tau m * Real.cos (π * d / 2) := by
    unfold tau
    rw [show π * (m + d / 2) = π * m + π * d / 2 by ring,
      show π * (m - d / 2) = π * m - π * d / 2 by ring, Real.sin_add, Real.sin_sub]
    ring
  rw [htau] at hbound
  change 2 * tau m * (1 - Real.cos (π * d / 2)) ≤ tau m - _
  calc
    _ = 2 * tau m - 2 * tau m * Real.cos (π * d / 2) := by ring
    _ ≤ _ := by linarith only [hbound]

/-- Equality case: if `0 < σ(A) < 1` and `Re(e^{-2iθ} ζ(A)) = τ(σ(A))`, then `A` is the
double arc `D_{θ,σ(A)}` up to a `σ`-null set. -/
theorem symmDiff_dblArc_null_of_re_zeta_eq {A : Set ℝ} (hA : MeasurableSet A) {θ : ℝ}
    (hm0 : 0 < mass A) (hm1 : mass A < 1)
    (h : (Complex.exp (-(2 * θ * Complex.I)) * zeta A).re = tau (mass A)) :
    angMeas (symmDiff A (dblArc θ (mass A))) = 0 := by
  rw [re_zeta_eq_integral] at h
  have hq := bathtub_quant_integral hA θ
  rw [h, sub_self] at hq
  let d := mass (symmDiff A (dblArc θ (mass A)))
  change 2 * tau (mass A) * (1 - Real.cos (π * d / 2)) ≤ 0 at hq
  have ht : 0 < tau (mass A) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hm0)
      (mul_lt_of_lt_one_right Real.pi_pos hm1)) Real.pi_pos
  by_contra hn
  have hd : 0 < d := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hxπ : π * d / 2 ≤ π := by
    have hd1 : d ≤ 1 := mass_le_one _
    linarith [mul_le_of_le_one_right Real.pi_pos.le hd1, Real.pi_pos]
  have hcos : Real.cos (π * d / 2) < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_rfl : (0 : ℝ) ≤ 0) hxπ (by positivity)
  exact (not_lt_of_ge hq) (mul_pos (by positivity) (sub_pos.mpr hcos))

/-- The first inequality of (4.2), with `d = σ(A △ D_{θ,m})`, `m = σ(A)`:
`τ(m) - Re(e^{-2iθ} ζ(A)) ≥ 2 τ(m) (1 - cos(π d / 2))`. -/
theorem bathtub_quant {A : Set ℝ} (hA : MeasurableSet A) (θ : ℝ) :
    2 * tau (mass A) * (1 - Real.cos (π * mass (symmDiff A (dblArc θ (mass A))) / 2))
      ≤ tau (mass A) - (Complex.exp (-(2 * θ * Complex.I)) * zeta A).re := by
  rw [re_zeta_eq_integral]
  exact bathtub_quant_integral hA θ

end NoiseStability
