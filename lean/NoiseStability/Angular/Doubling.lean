import NoiseStability.Angular.StarDefs
import NoiseStability.Angular.Kernel

/-!
# Antipodal averaging and angle doubling

Manuscript, proof of Lemma 3.1. For slices `a, b` that are `2π`-periodic and antipodally
invariant a.e.:
* (3.3) replacing `α` by `α + π` and averaging turns `e^{κ cos(α-β)}` into
  `cosh(κ cos(α-β))`;
* a kernel of the form `K(cos(2α - 2β))` is `π`-periodic in each variable, so the change of
  variables `q = 2α`, `p = 2β` gives formula (3.4) with no extra factor for the normalized
  measure; with Lebesgue measure on a period the factor is `(2π)⁻²`;
* `cosh(κ cos(α-β)) = h_κ(cos(2α - 2β))` by `hker_cos`.
-/

open MeasureTheory Set Real

namespace NoiseStability

private theorem integral_angMeas_eq_interval (f : ℝ → ℝ) :
    (∫ x, f x ∂angMeas) = (2 * π)⁻¹ * ∫ x in 0..2 * π, f x := by
  rw [angMeas, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

private theorem integral_angMeas_sub {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (φ : ℝ) : (∫ x, f (x - φ) ∂angMeas) = ∫ x, f x ∂angMeas := by
  rw [integral_angMeas_eq_interval, integral_angMeas_eq_interval,
    intervalIntegral.integral_comp_sub_right, zero_sub,
    show 2 * π - φ = -φ + 2 * π by ring, hf.intervalIntegral_add_eq (-φ) 0, zero_add]

private theorem ae_angMeas_of_ae_volume {P : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume : Measure ℝ), P x) : ∀ᵐ x ∂angMeas, P x :=
  Measure.ae_smul_measure (ae_restrict_of_ae h) _

private theorem periodic_angular_integral {a b k : ℝ → ℝ}
    (ha : Function.Periodic a (2 * π)) (hk : Function.Periodic k (2 * π)) :
    Function.Periodic (fun α => ∫ β, a α * b β * k (α - β) ∂angMeas) (2 * π) := by
  intro α
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun β =>
    congrArg₂ (fun u v => u * b β * v) (ha α) ((hk.sub_const β) α)

private theorem integrable_exp_kernel (κ : ℝ) {a b : ℝ → ℝ}
    (ha : IntegrableOn a (Ioc 0 (2 * π))) (hb : IntegrableOn b (Ioc 0 (2 * π))) :
    Integrable (fun z : ℝ × ℝ => a z.1 * b z.2 * Real.exp (κ * Real.cos (z.1 - z.2)))
      (angMeas.prod angMeas) := by
  have hscale : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have ha' : Integrable a angMeas := ha.integrable.smul_measure hscale
  have hb' : Integrable b angMeas := hb.integrable.smul_measure hscale
  refine (ha'.mul_prod hb').mul_bdd (c := Real.exp |κ|) ?_ ?_
  · have hc : Continuous (fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2))) := by
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc
      κ * Real.cos (z.1 - z.2) ≤ |κ * Real.cos (z.1 - z.2)| := le_abs_self _
      _ ≤ |κ| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Formula (3.3). Only `a` needs to be antipodally invariant. -/
theorem Ikap_eq_cosh (κ : ℝ) {a b : ℝ → ℝ} (ha : IsSlice a)
    (hb : Measurable b) (hbi : IntegrableOn b (Ioc 0 (2 * π))) :
    Ikap κ a b
      = ∫ α, ∫ β, a α * b β * Real.cosh (κ * Real.cos (α - β)) ∂angMeas ∂angMeas := by
  have : IsProbabilityMeasure angMeas := ⟨by
    rw [angMeas, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top⟩
  let k (t : ℝ) := Real.exp (κ * Real.cos t)
  have hk : Function.Periodic k (2 * π) := Real.cos_periodic.comp (fun u => Real.exp (κ * u))
  let F (α : ℝ) := ∫ β, a α * b β * k (α - β) ∂angMeas
  have hF : Function.Periodic F (2 * π) := periodic_angular_integral ha.periodic hk
  have hshift : Ikap (-κ) a b = Ikap κ a b := by
    calc
      Ikap (-κ) a b = ∫ α, F (α + π) ∂angMeas := by
        unfold Ikap
        apply integral_congr_ae
        filter_upwards [ae_angMeas_of_ae_volume ha.antipodal] with α hα
        dsimp only [F, k]
        have harg (β : ℝ) : α + π - β = (α - β) + π := by ring
        simp_rw [hα, harg, Real.cos_add_pi, mul_neg, neg_mul]
      _ = Ikap κ a b := by
        simpa only [sub_neg_eq_add, F, k, Ikap] using integral_angMeas_sub hF (-π)
  symm
  calc
    _ = ∫ α, ∫ β, (a α * b β * Real.exp (κ * Real.cos (α - β)) +
        a α * b β * Real.exp (-κ * Real.cos (α - β))) / 2 ∂angMeas ∂angMeas := by
      apply integral_congr_ae₂
      exact Filter.Eventually.of_forall fun α => Filter.Eventually.of_forall fun β => by
        simp only [Real.cosh_eq, neg_mul]
        ring
    _ = (Ikap κ a b + Ikap (-κ) a b) / 2 := by
      simp only [integral_div]
      rw [integral_integral_add (integrable_exp_kernel κ ha.integrable hbi)
        (integrable_exp_kernel (-κ) ha.integrable hbi)]
      rfl
    _ = Ikap κ a b := by
      rw [hshift]
      ring

private theorem integral_two_angular_periods {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    (∫ x in 0..2 * (2 * π), f x) = 2 * ∫ x in 0..2 * π, f x := by
  by_cases hi : IntervalIntegrable f volume 0 (2 * π)
  · rw [two_mul (2 * π), hf.intervalIntegral_add_eq_add 0 (2 * π)
      (hf.intervalIntegrable₀ Real.two_pi_pos.ne' hi), zero_add]
    exact (two_mul _).symm
  · have hi' : ¬ IntervalIntegrable f volume 0 (2 * (2 * π)) := by
      intro h
      apply hi
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      exact h.1.mono_set (Ioc_subset_Ioc_right (by linarith [Real.pi_pos]))
    rw [intervalIntegral.integral_undef hi', intervalIntegral.integral_undef hi, mul_zero]

private theorem integral_angMeas_comp_two {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    (∫ x, f (2 * x) ∂angMeas) = (2 * π)⁻¹ * ∫ q in Ioc (-π) π, f q := by
  have hcenter := hf.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hcenter
  rw [integral_angMeas_eq_interval,
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
    integral_two_angular_periods hf, smul_eq_mul, hcenter,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  ring

private theorem dbl_two_mul_ae {a : ℝ → ℝ} (ha : IsSlice a) :
    ∀ᵐ x ∂angMeas, dbl a (2 * x) = a x := by
  have hshift : ∀ᵐ x ∂(volume : Measure ℝ), a (x - π + π) = a (x - π) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-π)).quasiMeasurePreserving.ae ha.antipodal
  have hmem : ∀ᵐ x ∂angMeas, x ∈ Ioc 0 (2 * π) :=
    Measure.ae_smul_measure (ae_restrict_mem (μ := volume) measurableSet_Ioc) _
  filter_upwards [hmem, ae_angMeas_of_ae_volume hshift] with x hx hax
  obtain ⟨hx0, hx2π⟩ := hx
  by_cases hxπ : x ≤ π
  · have hq : 2 * x ∈ Ioc (0 : ℝ) (0 + 2 * π) := ⟨by linarith, by linarith⟩
    rw [dbl, (toIocMod_eq_self Real.two_pi_pos).mpr hq, show 2 * x / 2 = x by ring]
  · have hq : 2 * (x - π) ∈ Ioc (0 : ℝ) (0 + 2 * π) := ⟨by linarith, by linarith⟩
    rw [dbl, show 2 * x = 2 * (x - π) + 2 * π by ring, toIocMod_add_right,
      (toIocMod_eq_self Real.two_pi_pos).mpr hq, show 2 * (x - π) / 2 = x - π by ring,
      ← hax, sub_add_cancel]

private theorem integral_dbl_slice {a f : ℝ → ℝ} (ha : IsSlice a)
    (hf : Function.Periodic f (2 * π)) :
    (∫ x, a x * f (2 * x) ∂angMeas) = (2 * π)⁻¹ * ∫ q in Ioc (-π) π, dbl a q * f q := by
  have hd : Function.Periodic (dbl a) (2 * π) :=
    (toIocMod_periodic Real.two_pi_pos (0 : ℝ)).comp (fun x => a (x / 2))
  calc
    _ = ∫ x, dbl a (2 * x) * f (2 * x) ∂angMeas := by
      apply integral_congr_ae
      filter_upwards [dbl_two_mul_ae ha] with x hx
      rw [hx]
    _ = _ := integral_angMeas_comp_two (hd.mul hf)

/-- Angle doubling for a general continuous kernel. -/
theorem integral_doubling {a b : ℝ → ℝ} (ha : IsSlice a) (hb : IsSlice b)
    {K : ℝ → ℝ} (hK : Continuous K) :
    ∫ α, ∫ β, a α * b β * K (Real.cos (2 * α - 2 * β)) ∂angMeas ∂angMeas
      = ((2 * π)⁻¹) ^ 2 *
          ∫ q in Ioc (-π) π, ∫ p in Ioc (-π) π, dbl a q * dbl b p * K (Real.cos (q - p)) := by
  let F (q : ℝ) := ∫ β, b β * K (Real.cos (q - 2 * β)) ∂angMeas
  have hF : Function.Periodic F (2 * π) := by
    intro q
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun β =>
      congrArg (fun u => b β * K u) ((Real.cos_periodic.sub_const (2 * β)) q)
  have hFb (q : ℝ) : F q = (2 * π)⁻¹ * ∫ p in Ioc (-π) π, dbl b p * K (Real.cos (q - p)) :=
    integral_dbl_slice hb ((Real.cos_periodic.const_sub q).comp K)
  calc
    _ = ∫ α, a α * F (2 * α) ∂angMeas := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun α => by
        simp only [F, ← integral_const_mul, mul_assoc]
    _ = (2 * π)⁻¹ * ∫ q in Ioc (-π) π, dbl a q * F q := integral_dbl_slice ha hF
    _ = _ := by
      simp_rw [hFb, mul_left_comm (dbl a _), mul_assoc (dbl a _), integral_const_mul]
      rw [← mul_assoc, ← pow_two]

/-- Formulas (3.3)–(3.4). -/
theorem Ikap_eq_dbl (κ : ℝ) {a b : ℝ → ℝ} (ha : IsSlice a) (hb : IsSlice b) :
    Ikap κ a b
      = ((2 * π)⁻¹) ^ 2 *
          ∫ q in Ioc (-π) π, ∫ p in Ioc (-π) π,
            dbl a q * dbl b p * hker κ (Real.cos (q - p)) := by
  rw [Ikap_eq_cosh κ ha hb.meas hb.integrable]
  calc
    _ = ∫ α, ∫ β, a α * b β * hker κ (Real.cos (2 * α - 2 * β)) ∂angMeas ∂angMeas := by
      apply integral_congr_ae₂
      exact Filter.Eventually.of_forall fun α => Filter.Eventually.of_forall fun β => by
        simp only [hker_cos, show (2 * α - 2 * β) / 2 = α - β by ring]
    _ = _ := integral_doubling ha hb (hker_continuous κ)

/-- Simultaneous translation of both slices does not change `I_κ`. -/
theorem Ikap_translate (κ φ : ℝ) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hap : Function.Periodic a (2 * π)) (hbp : Function.Periodic b (2 * π))
    (hai : IntegrableOn a (Ioc 0 (2 * π))) (hbi : IntegrableOn b (Ioc 0 (2 * π))) :
    Ikap κ (fun α => a (α - φ)) (fun β => b (β - φ)) = Ikap κ a b := by
  let k (t : ℝ) := Real.exp (κ * Real.cos t)
  have hk : Function.Periodic k (2 * π) := Real.cos_periodic.comp (fun u => Real.exp (κ * u))
  let F (α : ℝ) := ∫ β, a α * b β * k (α - β) ∂angMeas
  have hF : Function.Periodic F (2 * π) := periodic_angular_integral hap hk
  calc
    _ = ∫ α, F (α - φ) ∂angMeas := by
      unfold Ikap
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun α => by
        let G (β : ℝ) := a (α - φ) * b β * k (α - φ - β)
        have hG : Function.Periodic G (2 * π) := by
          intro β
          exact congrArg₂ (fun u v => a (α - φ) * u * v) (hbp β) ((hk.const_sub (α - φ)) β)
        calc
          _ = ∫ β, G (β - φ) ∂angMeas := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun β => by
              dsimp only [G, k]
              rw [show α - φ - (β - φ) = α - β by ring]
          _ = F (α - φ) := integral_angMeas_sub hG φ
    _ = Ikap κ a b := integral_angMeas_sub hF φ

end NoiseStability
