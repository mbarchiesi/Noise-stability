import NoiseStability.DeficitFormula
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 1.4(ii): the power four cannot be lowered (manuscript, Section 6.1)

For small `ε > 0` let `b_ε > ε` be defined by `1 - e^{-b_ε²/2} = m + (1 - e^{-ε²/2})/2` and
`E_ε = {0 < |x| < ε, Re(x⁴) > 0} ∪ {ε < |x| < b_ε}` (formula (6.3); `Re(x⁴) > 0` is
`cos 4α > 0`). It is unconditional and has Gaussian measure `m`. Its slices are the four-arc
set `{cos 4α > 0}` for `r < ε`, full for `ε < r < b_ε`, empty for `r > b_ε`.

* For every angle the symmetric difference on the inner slices has mass 1/2.
  Integration gives (6.1) exactly and hence the lower bound ε²/8 for small ε.
* Compare the two nonnegative integrals from `bilinENN_eq_slices` before subtraction.
  A full or empty slice gives no difference. On pairs of inner slices the moment
  bound `norm_zeta_le_tau` and the remainder estimate `abs_Ikap_sub_le` give an
  angular difference at most κ² when |κ| ≤ 1. This is O(ε⁴) on a product of
  radial mass O(ε⁴), giving the one-sided estimate Δ ≤ C ε⁸.

No use of `CircleRiesz` is needed here.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

private def sharpAngular : Set ℝ := {α | 0 < Real.cos (4 * α)}

private theorem measurableSet_sharpAngular : MeasurableSet sharpAngular :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem mass_preimage_add_of_periodic {A : Set ℝ} (hA : MeasurableSet A)
    (hper : ∀ α : ℝ, α + 2 * π ∈ A ↔ α ∈ A) (δ : ℝ) :
    mass ((fun α : ℝ => α + δ) ⁻¹' A) = mass A := by
  let f := ind A
  have hf : Function.Periodic f (2 * π) := by
    intro α
    by_cases h : α ∈ A
    · simp [f, ind, h, (hper α).mpr h]
    · simp [f, ind, h, mt (hper α).mp h]
  have hpre : MeasurableSet ((fun α : ℝ => α + δ) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  have heq : ind ((fun α : ℝ => α + δ) ⁻¹' A) = fun α => f (α + δ) := by
    funext α
    by_cases h : α + δ ∈ A <;> simp [ind, f, h]
  have hmass (S : Set ℝ) (hS : MeasurableSet S) :
      (∫ α, ind S α ∂angMeas) = mass S := by
    simpa [ind, mass, Measure.real] using integral_indicator_const (μ := angMeas) (1 : ℝ) hS
  have hnorm (g : ℝ → ℝ) :
      (∫ α, g α ∂angMeas) = (2 * π)⁻¹ * ∫ α in 0..2 * π, g α := by
    rw [angMeas, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [← hmass _ hpre, ← hmass _ hA, heq, hnorm, hnorm,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) δ,
    hf.intervalIntegral_add_eq δ 0, zero_add]

private theorem mass_eq_half_of_shift {A : Set ℝ} (hA : MeasurableSet A)
    (hper : ∀ α : ℝ, α + 2 * π ∈ A ↔ α ∈ A) (δ : ℝ)
    (hshift : ∀ᵐ α ∂angMeas, α + δ ∈ A ↔ α ∉ A) : mass A = 1 / 2 := by
  have hae : ((fun α : ℝ => α + δ) ⁻¹' A) =ᵐ[angMeas] Aᶜ := by
    filter_upwards [hshift] with α hα
    exact hα
  have h := mass_preimage_add_of_periodic hA hper δ
  have hcompl : mass Aᶜ = 1 - mass A := probReal_compl_eq_one_sub hA
  change (angMeas ((fun α : ℝ => α + δ) ⁻¹' A)).toReal = mass A at h
  rw [measure_congr hae, ← show mass Aᶜ = (angMeas Aᶜ).toReal from rfl, hcompl] at h
  linarith

private theorem ae_cos_mul_sub_ne_zero {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    ∀ᵐ α ∂angMeas, Real.cos (c * (α - θ)) ≠ 0 := by
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  rw [ae_iff]
  refine measure_mono_null (t := range (fun n : ℤ => θ + ((2 * n + 1) * π / 2) / c))
    ?_ ((countable_range _).measure_zero volume)
  intro α hα
  have hz : Real.cos (c * (α - θ)) = 0 := not_ne_iff.mp hα
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hz
  refine ⟨n, ?_⟩
  have heq : ((2 * (n : ℝ) + 1) * π / 2) / c = α - θ :=
    (div_eq_iff hc).mpr (by simpa only [mul_comm (α - θ) c] using hn.symm)
  linarith

private theorem cos_nat_mul_add_two_pi (n : ℕ) (α : ℝ) :
    Real.cos ((n : ℝ) * (α + 2 * π)) = Real.cos ((n : ℝ) * α) := by
  rw [mul_add, ← nsmul_eq_mul n (2 * π)]
  exact (Real.cos_periodic.nsmul n) _

private theorem sharpAngular_periodic (α : ℝ) :
    α + 2 * π ∈ sharpAngular ↔ α ∈ sharpAngular := by
  change 0 < Real.cos (4 * (α + 2 * π)) ↔ 0 < Real.cos (4 * α)
  exact (congrArg (fun x : ℝ => 0 < x) (cos_nat_mul_add_two_pi 4 α)).to_iff

private theorem mass_sharpAngular : mass sharpAngular = 1 / 2 := by
  apply mass_eq_half_of_shift measurableSet_sharpAngular sharpAngular_periodic (π / 4)
  filter_upwards [ae_cos_mul_sub_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) 0] with α hα
  simp only [sub_zero] at hα
  change 0 < Real.cos (4 * (α + π / 4)) ↔ ¬ 0 < Real.cos (4 * α)
  rw [show 4 * (α + π / 4) = 4 * α + π by ring, Real.cos_add_pi, neg_pos]
  exact ⟨not_lt_of_ge ∘ le_of_lt, fun h => lt_of_le_of_ne (le_of_not_gt h) hα⟩

private theorem mem_dblArc_half_iff (θ α : ℝ) :
    α ∈ dblArc θ (1 / 2) ↔ 0 < Real.cos (2 * (α - θ)) := by
  rw [← Real.arccos_lt_pi_div_two, arccos_cos_two_mul]
  change Real.arccos |Real.cos (α - θ)| < π * (1 / 2) / 2 ↔
    2 * Real.arccos |Real.cos (α - θ)| < π / 2
  constructor <;> intro h <;> linarith

private theorem mass_sharpAngular_symmDiff (θ : ℝ) :
    mass (symmDiff sharpAngular (dblArc θ (1 / 2))) = 1 / 2 := by
  refine mass_eq_half_of_shift
    (measurableSet_sharpAngular.symmDiff (measurableSet_dblArc θ _)) ?_ (π / 2) ?_
  · intro α
    have hcos : Real.cos (2 * (α + 2 * π - θ)) = Real.cos (2 * (α - θ)) := by
      rw [show α + 2 * π - θ = α - θ + 2 * π by ring]
      exact cos_nat_mul_add_two_pi 2 (α - θ)
    simp only [mem_symmDiff, sharpAngular_periodic, mem_dblArc_half_iff, hcos]
  · filter_upwards [ae_cos_mul_sub_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) θ] with α hα
    have hA : α + π / 2 ∈ sharpAngular ↔ α ∈ sharpAngular := by
      change 0 < Real.cos (4 * (α + π / 2)) ↔ 0 < Real.cos (4 * α)
      rw [show 4 * (α + π / 2) = 4 * α + 2 * π by ring, Real.cos_add_two_pi]
    have hD : α + π / 2 ∈ dblArc θ (1 / 2) ↔ α ∉ dblArc θ (1 / 2) := by
      rw [mem_dblArc_half_iff, mem_dblArc_half_iff,
        show 2 * (α + π / 2 - θ) = 2 * (α - θ) + π by ring, Real.cos_add_pi, neg_pos]
      exact ⟨not_lt_of_ge ∘ le_of_lt, fun h => lt_of_le_of_ne (le_of_not_gt h) hα⟩
    simp only [mem_symmDiff, hA, hD]
    have hxor (p q : Prop) : (p ∧ ¬¬q ∨ ¬q ∧ ¬p) ↔ ¬ (p ∧ ¬q ∨ q ∧ ¬p) := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    exact hxor _ _

private theorem ofReal_mass (A : Set ℝ) : ENNReal.ofReal (mass A) = angMeas A :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

private noncomputable def radialCDF (r : ℝ) : ℝ := 1 - Real.exp (-(r ^ 2) / 2)

private def radialBand (a b : ℝ) : Set (ℝ × (Fin 0 → ℝ)) := Prod.fst ⁻¹' Ioo a b

private theorem measurableSet_radialBand (a b : ℝ) : MeasurableSet (radialBand a b) :=
  measurable_fst measurableSet_Ioo

private theorem radialCDF_zero : radialCDF 0 = 0 := by simp [radialCDF]

private theorem radialCDF_monotoneOn : MonotoneOn radialCDF (Ici 0) := by
  intro a ha b _ hab
  have hsq := pow_le_pow_left₀ (mem_Ici.mp ha) hab 2
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

private theorem baseMeas_radialBand {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    baseMeas 0 (radialBand a b) = ENNReal.ofReal (radialCDF b - radialCDF a) := by
  have hband : radialBand a b = Ioo a b ×ˢ (univ : Set (Fin 0 → ℝ)) := by
    ext u
    simp [radialBand]
  rw [hband, baseMeas, Measure.prod_prod, measure_univ, mul_one, radMeas,
    withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (show Ioo a b ⊆ Ioi 0 from
      fun _ hr => ha.trans_lt hr.1)]
  have hcont : Continuous (fun r : ℝ => r * Real.exp (-(r ^ 2) / 2)) := by fun_prop
  have hint := (hcont.intervalIntegrable (μ := volume) a b).1
  have hint' : IntegrableOn (fun r : ℝ => r * Real.exp (-(r ^ 2) / 2)) (Ioo a b) :=
    hint.mono_set Ioo_subset_Ioc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun r => r * Real.exp (-(r ^ 2) / 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    exact mul_nonneg (ha.trans hr.1.le) (Real.exp_pos _).le
  have hderiv (r : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2) / 2))
      (r * Real.exp (-(r ^ 2) / 2)) r := by
    convert ((((hasDerivAt_id' r).pow 2).neg.div_const 2).exp).neg using 1
    simp only [Pi.neg_apply, Pi.pow_apply]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint' hnonneg, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
      (hcont.intervalIntegrable (μ := volume) a b)]
  congr 1
  unfold radialCDF
  ring

private theorem radialCDF_le (r : ℝ) : radialCDF r ≤ r ^ 2 / 2 := by
  unfold radialCDF
  linarith [Real.add_one_le_exp (-(r ^ 2) / 2)]

private theorem le_radialCDF {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    r ^ 2 / 4 ≤ radialCDF r := by
  let t := r ^ 2 / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by dsimp [t]; nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  unfold radialCDF
  rw [show r ^ 2 / 4 = t / 2 by dsimp [t]; ring,
    show -(r ^ 2) / 2 = -t by dsimp [t]; ring]
  have h := Real.add_one_le_exp t
  have hinv := one_div_le_one_div_of_le (show 0 < t + 1 by linarith) h
  rw [Real.exp_neg, ← one_div]
  have hrat : t / 2 ≤ 1 - 1 / (t + 1) := by
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply (div_le_iff₀ (show 0 < t + 1 by linarith)).mpr
    nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  linarith

private theorem exists_outer_radius {ε m : ℝ} (hε : 0 ≤ ε)
    (hlo : radialCDF ε / 2 < m) (hhi : m + radialCDF ε / 2 < 1) :
    ∃ b : ℝ, ε < b ∧ radialCDF b = m + radialCDF ε / 2 := by
  let q := 1 - (m + radialCDF ε / 2)
  have hq : 0 < q := sub_pos.mpr hhi
  have hF : 0 ≤ radialCDF ε := by
    rw [← radialCDF_zero]
    exact radialCDF_monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hε) hε
  have hq₁ : q < 1 := by dsimp [q]; linarith
  let b := Real.sqrt (-2 * Real.log q)
  have hlog : 0 ≤ -2 * Real.log q := by linarith [Real.log_neg hq hq₁]
  have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
  have hb : radialCDF b = m + radialCDF ε / 2 := by
    unfold radialCDF
    rw [show b ^ 2 = -2 * Real.log q from Real.sq_sqrt hlog,
      show -(-2 * Real.log q) / 2 = Real.log q by ring, Real.exp_log hq]
    dsimp [q, radialCDF]
    ring
  refine ⟨b, lt_of_not_ge (fun h => ?_), hb⟩
  have hmono := radialCDF_monotoneOn (mem_Ici.mpr hb₀) (mem_Ici.mpr hε) h
  linarith

private def sharpSet (ε b : ℝ) : Set (Space 0) :=
  {p | ‖p.1‖ ∈ Ioo 0 ε ∧ 0 < (p.1 ^ 4).re} ∪ {p | ‖p.1‖ ∈ Ioo ε b}

private theorem measurableSet_sharpSet (ε b : ℝ) : MeasurableSet (sharpSet ε b) := by
  let r (p : Space 0) := ‖p.1‖
  have hnorm : Measurable r := by dsimp [r]; fun_prop
  have hpow : Measurable (fun p : Space 0 => (p.1 ^ 4).re) := by fun_prop
  change MeasurableSet ((r ⁻¹' Ioo 0 ε ∩ {p | 0 < (p.1 ^ 4).re}) ∪ r ⁻¹' Ioo ε b)
  exact ((hnorm measurableSet_Ioo).inter (measurableSet_lt measurable_const hpow)).union
    (hnorm measurableSet_Ioo)

private theorem unconditional_sharpSet (ε b : ℝ) : Unconditional (sharpSet ε b) := by
  intro p
  have hneg (z : ℂ) : (-z) ^ 4 = z ^ 4 := by ring
  simp [sharpSet, norm_neg, hneg, ← map_pow, Complex.conj_re]

private theorem antipodalSymm_sharpSet (ε b : ℝ) : AntipodalSymm (charFn (sharpSet ε b)) := by
  apply ae_of_all
  intro p
  have hneg (z : ℂ) : (-z) ^ 4 = z ^ 4 := by ring
  have hmem : (-p.1, p.2) ∈ sharpSet ε b ↔ p ∈ sharpSet ε b := by
    simp [sharpSet, norm_neg, hneg]
  by_cases hp : p ∈ sharpSet ε b
  · simp [charFn, hp, hmem.mpr hp]
  · simp [charFn, hp, mt hmem.mp hp]

open Classical in
private theorem sliceSet_sharpSet (ε b : ℝ) {u : ℝ × (Fin 0 → ℝ)} (hu : 0 < u.1) :
    sliceSet (sharpSet ε b) u = if u ∈ radialBand 0 ε then sharpAngular
      else if u ∈ radialBand ε b then univ else ∅ := by
  classical
  ext α
  have hn : ‖(u.1 : ℂ) * Complex.exp (α * Complex.I)‖ = u.1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu]
  have hre : (((u.1 : ℂ) * Complex.exp (α * Complex.I)) ^ 4).re =
      u.1 ^ 4 * Real.cos (4 * α) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nsmul,
      show (4 : ℕ) • ((α : ℂ) * Complex.I) = ((4 * α : ℝ) : ℂ) * Complex.I by
        push_cast
        simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc],
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  change ((‖(u.1 : ℂ) * Complex.exp (α * Complex.I)‖ ∈ Ioo 0 ε ∧
      0 < (((u.1 : ℂ) * Complex.exp (α * Complex.I)) ^ 4).re) ∨
      ‖(u.1 : ℂ) * Complex.exp (α * Complex.I)‖ ∈ Ioo ε b) ↔ _
  rw [hn, hre, mul_pos_iff_of_pos_left (pow_pos hu 4)]
  by_cases h : u ∈ radialBand 0 ε
  · have hnot : u.1 ∉ Ioo ε b := fun h' => (not_lt_of_ge h'.1.le) h.2
    rw [ite_eq_left h]
    simp [show u.1 ∈ Ioo 0 ε from h, hnot, sharpAngular]
  · by_cases ho : u ∈ radialBand ε b <;>
      simp [h, show u.1 ∉ Ioo 0 ε from h,
        show (u.1 ∈ Ioo ε b) = (u ∈ radialBand ε b) from rfl, ho]

private theorem radialCDF_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialCDF r := by
  rw [← radialCDF_zero]
  exact radialCDF_monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr

private theorem stdGauss_sharpSet {ε b : ℝ} (hε : 0 ≤ ε) (hb : ε ≤ b) :
    stdGauss 0 (sharpSet ε b) = ENNReal.ofReal (radialCDF b - radialCDF ε / 2) := by
  let c := ENNReal.ofReal (1 / 2)
  have hc : angMeas sharpAngular = c := by rw [← ofReal_mass, mass_sharpAngular]
  rw [stdGauss_eq_lintegral_slice (measurableSet_sharpSet ε b)]
  calc
    _ = ∫⁻ u, (radialBand 0 ε).indicator (fun _ => c) u +
        (radialBand ε b).indicator (fun _ => (1 : ℝ≥0∞)) u ∂baseMeas 0 := by
      apply lintegral_congr_ae
      filter_upwards [ae_baseMeas_pos 0] with u hu
      rw [sliceSet_sharpSet ε b hu]
      by_cases hi : u ∈ radialBand 0 ε
      · have ho : u ∉ radialBand ε b := fun h => (not_lt_of_ge h.1.le) hi.2
        simp [hi, ho, hc]
      · by_cases ho : u ∈ radialBand ε b <;> simp [hi, ho]
    _ = _ := by
      have hF : radialCDF ε ≤ radialCDF b :=
        radialCDF_monotoneOn (mem_Ici.mpr hε) (mem_Ici.mpr (hε.trans hb)) hb
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
      rw [lintegral_add_left (measurable_const.indicator (measurableSet_radialBand 0 ε)),
        lintegral_indicator_const (measurableSet_radialBand 0 ε),
        lintegral_indicator_const (measurableSet_radialBand ε b),
        baseMeas_radialBand le_rfl hε, baseMeas_radialBand hε hb, radialCDF_zero, sub_zero, one_mul]
      dsimp only [c]
      rw [← ENNReal.ofReal_mul hhalf,
        ← ENNReal.ofReal_add (mul_nonneg hhalf (radialCDF_nonneg hε)) (sub_nonneg.mpr hF)]
      congr 1
      ring

private theorem mass_sliceSet_sharpSet_of_notMem {ε b : ℝ} {u : ℝ × (Fin 0 → ℝ)}
    (hu : 0 < u.1) (h : u ∉ radialBand 0 ε) :
    mass (sliceSet (sharpSet ε b) u) = 0 ∨ mass (sliceSet (sharpSet ε b) u) = 1 := by
  rw [sliceSet_sharpSet ε b hu, ite_eq_right h]
  by_cases hb : u ∈ radialBand ε b
  · right
    simp [hb, mass]
  · left
    simp [hb, mass]

private theorem asymmetry_sharpSet {ε : ℝ} (b : ℝ) (hε : 0 ≤ ε) :
    asymmetry (sharpSet ε b) = radialCDF ε / 2 := by
  let E := sharpSet ε b
  let dist (θ : ℝ) := stdGauss 0 (symmDiff E (rot θ '' starSet E))
  have hdist (θ : ℝ) : ENNReal.ofReal (radialCDF ε / 2) = dist θ := by
    let c := ENNReal.ofReal (1 / 2)
    rw [show dist θ = _ from stdGauss_symmDiff_rot_starSet (measurableSet_sharpSet ε b) θ]
    calc
      _ = ∫⁻ u, (radialBand 0 ε).indicator (fun _ => c) u ∂baseMeas 0 := by
        rw [lintegral_indicator_const (measurableSet_radialBand 0 ε),
          baseMeas_radialBand le_rfl hε, radialCDF_zero, sub_zero]
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        ring
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_baseMeas_pos 0] with u hu
        by_cases hi : u ∈ radialBand 0 ε
        · rw [indicator_of_mem hi, sliceSet_sharpSet ε b hu, ite_eq_left hi,
            mass_sharpAngular, ← ofReal_mass, mass_sharpAngular_symmDiff θ]
        · rw [indicator_of_notMem hi]
          have hA := measurableSet_sliceSet (measurableSet_sharpSet ε b) u
          rw [← ofReal_mass]
          symm
          apply ENNReal.ofReal_eq_zero.mpr
          have hbound := mass_symmDiff_dblArc_le hA θ
          rcases mass_sliceSet_sharpSet_of_notMem (b := b) hu hi with h | h <;>
            simpa [h, min_def] using hbound
  change (⨅ θ, dist θ).toReal = _
  simp_rw [← hdist]
  rw [iInf_const, ENNReal.toReal_ofReal (div_nonneg (radialCDF_nonneg hε) (by norm_num))]

private theorem mass_centeredArc (A : Set ℝ) : mass (dblArc 0 (mass A)) = mass A :=
  mass_dblArc 0 (measureReal_nonneg (μ := angMeas)) (measureReal_le_one (μ := angMeas))

private theorem angular_pair_eq_of_extreme (κ : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : mass A = 0 ∨ mass A = 1) :
    Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) =
      Ikap κ (ind A) (ind B) := by
  let B' := dblArc 0 (mass B)
  have hB' : MeasurableSet B' := measurableSet_dblArc 0 _
  have hzero : mass (symmDiff A (dblArc 0 (mass A))) ≤ 0 := by
    have hbound := mass_symmDiff_dblArc_le hA 0
    rcases h with h | h <;> simpa [h, min_def] using hbound
  have hae : A =ᵐ[angMeas] (dblArc 0 (mass A)) := by
    rw [← measure_symmDiff_eq_zero_iff, ← ofReal_mass]
    exact ENNReal.ofReal_eq_zero.mpr hzero
  have hind : ind A =ᵐ[angMeas] ind (dblArc 0 (mass A)) :=
    indicator_ae_eq_of_ae_eq_set hae
  calc
    _ = Ikap κ (ind A) (ind B') := by
      unfold Ikap
      apply integral_congr_ae
      filter_upwards [hind] with α hα
      rw [hα]
    _ = _ := by
      rcases h with h | h
      · rw [Ikap_ind_of_mass_eq_zero κ hA hB' h, Ikap_ind_of_mass_eq_zero κ hA hB h]
      · exact Ikap_ind_of_mass_eq_one κ hA hB hB' h (mass_centeredArc B)

private theorem angular_pair_eq_of_right_extreme (κ : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAs : IsSlice (ind A))
    (hBs : IsSlice (ind B)) (h : mass B = 0 ∨ mass B = 1) :
    Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) =
      Ikap κ (ind A) (ind B) := by
  have hsA := isSlice_ind_dblArc 0 (mass A)
  have hsB := isSlice_ind_dblArc 0 (mass B)
  calc
    _ = Ikap κ (ind (dblArc 0 (mass B))) (ind (dblArc 0 (mass A))) :=
      Ikap_comm κ hsA.meas hsB.meas hsA.integrable hsB.integrable
    _ = Ikap κ (ind B) (ind A) := angular_pair_eq_of_extreme κ hB hA h
    _ = _ := Ikap_comm κ hBs.meas hAs.meas hBs.integrable hAs.integrable

private theorem cosh_sub_one_le_sq {κ : ℝ} (hκ : |κ| ≤ 1) : Real.cosh κ - 1 ≤ κ ^ 2 := by
  have hplus := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hκ)
  have hminus := (le_abs_self _).trans
    (Real.abs_exp_sub_one_sub_id_le (x := -κ) (by rwa [abs_neg]))
  rw [neg_sq] at hminus
  rw [Real.cosh_eq]
  linarith

private theorem angular_self_sub_le_sq {κ : ℝ} (hκ : |κ| ≤ 1) {A : Set ℝ}
    (hA : MeasurableSet A) (hAs : IsSlice (ind A)) (hmA : mass A = 1 / 2) :
    Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass A))) - Ikap κ (ind A) (ind A)
      ≤ κ ^ 2 := by
  let D := dblArc 0 (mass A)
  have hD : MeasurableSet D := measurableSet_dblArc 0 _
  have hDs : IsSlice (ind D) := isSlice_ind_dblArc 0 _
  have hmassD : mass D = mass A := mass_centeredArc A
  have hz : ‖zeta D‖ ≤ 1 := by
    refine (norm_zeta_le_tau hD).trans ?_
    rw [hmassD, tau]
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.sin_le_one (π * mass A), Real.pi_gt_three]
  have hAA : 0 ≤ (zeta A * (starRingEnd ℂ) (zeta A)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hDD : (zeta D * (starRingEnd ℂ) (zeta D)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hz
  have hmoment := mul_le_mul_of_nonneg_left ((sub_le_self _ hAA).trans hDD)
    (by positivity : 0 ≤ κ ^ 2 / 4)
  have hrem := (le_abs_self _).trans
    (abs_Ikap_sub_le κ hA hD hA hD hAs hDs hAs hDs hmassD hmassD)
  change Ikap κ (ind D) (ind D) - Ikap κ (ind A) (ind A) ≤ κ ^ 2
  rw [hmA] at hrem
  linarith only [hrem, hmoment, cosh_sub_one_le_sq hκ, sq_nonneg κ]

private theorem wRho_planar_le {ρ : ℝ} (hρ : |ρ| < 1) (u v : ℝ × (Fin 0 → ℝ)) :
    wRho ρ u v ≤ (1 - ρ ^ 2)⁻¹ := by
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  simp only [wRho, Nat.cast_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    mul_zero, zero_div]
  rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hn : -(ρ ^ 2 * (u.1 ^ 2 + v.1 ^ 2)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hden : 0 ≤ 2 * (1 - ρ ^ 2) := by positivity
  exact mul_le_of_le_one_right (inv_nonneg.mpr hd.le)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hn hden))

private theorem sharpKap_bounds {ρ ε : ℝ} (hρ : |ρ| < 1) (hε : 0 < ε) (hcut : ε ≤ 1 - |ρ|)
    {u v : ℝ × (Fin 0 → ℝ)} (hu : u ∈ radialBand 0 ε) (hv : v ∈ radialBand 0 ε) :
    |kap ρ u v| ≤ (|ρ| / (1 - ρ ^ 2)) * ε ^ 2 ∧ |kap ρ u v| ≤ 1 := by
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hmul : u.1 * v.1 ≤ ε ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hu.2.le hv.2.le hv.1.le hε.le
  have hkap : |kap ρ u v| ≤ (|ρ| / (1 - ρ ^ 2)) * ε ^ 2 := by
    rw [kap, abs_div, abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos hv.1, abs_of_pos hd]
    calc
      _ = (|ρ| / (1 - ρ ^ 2)) * (u.1 * v.1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (div_nonneg (abs_nonneg _) hd.le)
  refine ⟨hkap, hkap.trans ?_⟩
  rw [show (|ρ| / (1 - ρ ^ 2)) * ε ^ 2 = (|ρ| * ε ^ 2) / (1 - ρ ^ 2) by ring, div_le_one hd]
  have hε₁ : ε ≤ 1 := by linarith [abs_nonneg ρ]
  calc
    _ ≤ ε ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hρ.le
    _ ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    _ ≤ 1 - |ρ| := hcut
    _ ≤ _ := by
      have hsq := mul_le_of_le_one_right (abs_nonneg ρ) hρ.le
      rw [← pow_two, sq_abs] at hsq
      linarith

private noncomputable def sharpConstant (ρ : ℝ) : ℝ :=
  (|ρ| / (1 - ρ ^ 2)) ^ 2 / (1 - ρ ^ 2)

private noncomputable def planarSlicePair (ρ : ℝ) (E : Set (Space 0))
    (u v : ℝ × (Fin 0 → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (wRho ρ u v) *
    IkapENN (kap ρ u v) (fun α => ENNReal.ofReal (sliceFn (charFn E) u α))
      (fun β => ENNReal.ofReal (sliceFn (charFn E) v β))

private theorem planarSlicePair_eq {ρ : ℝ} (hρ : |ρ| < 1) {E : Set (Space 0)}
    {u v : ℝ × (Fin 0 → ℝ)} (hu : IsSlice (ind (sliceSet E u))) (hv : IsSlice (ind (sliceSet E v))) :
    planarSlicePair ρ E u v = ENNReal.ofReal
      (wRho ρ u v * Ikap (kap ρ u v) (ind (sliceSet E u)) (ind (sliceSet E v))) := by
  rw [planarSlicePair, sliceFn_charFn, sliceFn_charFn, IkapENN_ofReal _ hu hv,
    ENNReal.ofReal_mul (wRho_pos hρ u v).le]

private theorem sharpSlicePair_le {ρ ε b : ℝ} (hρ : |ρ| < 1) (hε : 0 < ε) (hcut : ε ≤ 1 - |ρ|)
    {u v : ℝ × (Fin 0 → ℝ)} (hu : 0 < u.1) (hv : 0 < v.1)
    (hUs : IsSlice (ind (sliceSet (sharpSet ε b) u))) (hVs : IsSlice (ind (sliceSet (sharpSet ε b) v))) :
    planarSlicePair ρ (starSet (sharpSet ε b)) u v ≤
      (radialBand 0 ε).indicator (fun _ => (radialBand 0 ε).indicator
        (fun _ => ENNReal.ofReal (sharpConstant ρ * ε ^ 4)) u) v + planarSlicePair ρ (sharpSet ε b) u v := by
  let E := sharpSet ε b
  let A := sliceSet E u
  let B := sliceSet E v
  let κ := kap ρ u v
  let w := wRho ρ u v
  have hUs' : IsSlice (ind (sliceSet (starSet E) u)) := by
    rw [sliceSet_starSet E hu]
    exact isSlice_ind_dblArc 0 _
  have hVs' : IsSlice (ind (sliceSet (starSet E) v)) := by
    rw [sliceSet_starSet E hv]
    exact isSlice_ind_dblArc 0 _
  rw [planarSlicePair_eq hρ hUs' hVs', planarSlicePair_eq hρ hUs hVs,
    sliceSet_starSet E hu, sliceSet_starSet E hv]
  change ENNReal.ofReal (w * Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B)))) ≤
    _ + ENNReal.ofReal (w * Ikap κ (ind A) (ind B))
  by_cases h : u ∈ radialBand 0 ε ∧ v ∈ radialBand 0 ε
  · rw [indicator_of_mem h.2, indicator_of_mem h.1]
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have hA : A = sharpAngular := by
      change sliceSet (sharpSet ε b) u = _
      rw [sliceSet_sharpSet ε b hu, ite_eq_left h.1]
    have hB : B = sharpAngular := by
      change sliceSet (sharpSet ε b) v = _
      rw [sliceSet_sharpSet ε b hv, ite_eq_left h.2]
    have hk := sharpKap_bounds hρ hε hcut h.1 h.2
    have hI : Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) -
        Ikap κ (ind A) (ind B) ≤ κ ^ 2 := by
      rw [hA, hB]
      exact angular_self_sub_le_sq hk.2 measurableSet_sharpAngular (hA ▸ hUs) mass_sharpAngular
    have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
    have hprod : w * (Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) -
        Ikap κ (ind A) (ind B)) ≤ sharpConstant ρ * ε ^ 4 := calc
      _ ≤ w * κ ^ 2 := mul_le_mul_of_nonneg_left hI (wRho_pos hρ u v).le
      _ ≤ (1 - ρ ^ 2)⁻¹ * ((|ρ| / (1 - ρ ^ 2)) * ε ^ 2) ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hk.1 2
        rw [sq_abs] at hsq
        exact mul_le_mul (wRho_planar_le hρ u v) hsq (sq_nonneg _) (inv_nonneg.mpr hd.le)
      _ = _ := by unfold sharpConstant; ring
    rw [mul_sub] at hprod
    exact sub_le_iff_le_add.mp hprod
  · have hA := measurableSet_sliceSet (measurableSet_sharpSet ε b) u
    have hB := measurableSet_sliceSet (measurableSet_sharpSet ε b) v
    have hI : Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) =
        Ikap κ (ind A) (ind B) := by
      by_cases hi : u ∈ radialBand 0 ε
      · exact angular_pair_eq_of_right_extreme κ hA hB hUs hVs
          (mass_sliceSet_sharpSet_of_notMem hv (fun hj => h ⟨hi, hj⟩))
      · exact angular_pair_eq_of_extreme κ hA hB (mass_sliceSet_sharpSet_of_notMem hu hi)
    rw [hI]
    exact le_add_of_nonneg_left zero_le

private theorem lintegral_pair_le_of_le_add_indicator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {F G : X → X → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, F u v ≤ S.indicator (fun _ => S.indicator (fun _ => a) u) v + G u v) :
    (∫⁻ u, ∫⁻ v, F u v ∂μ ∂μ) ≤ a * μ S * μ S + ∫⁻ u, ∫⁻ v, G u v ∂μ ∂μ := by
  calc
    _ ≤ ∫⁻ u, S.indicator (fun _ => a * μ S) u + (∫⁻ v, G u v ∂μ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with u hu
      calc
        _ ≤ ∫⁻ v, S.indicator (fun _ => S.indicator (fun _ => a) u) v + G u v ∂μ :=
          lintegral_mono_ae hu
        _ = _ := by
          rw [lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS]
          by_cases hmem : u ∈ S <;> simp [hmem]
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS]

private theorem noiseStab_eq_toReal_planarSlicePair {ρ : ℝ} (hρ : |ρ| < 1)
    {E : Set (Space 0)} (hE : MeasurableSet E) :
    noiseStab ρ E = (∫⁻ u, ∫⁻ v, planarSlicePair ρ E u v ∂baseMeas 0 ∂baseMeas 0).toReal := by
  have hm := measurable_charFn hE
  have hL := memLp_charFn hE
  have h0 : ∀ p, 0 ≤ charFn E p := indicator_nonneg (fun _ _ => zero_le_one)
  rw [noiseStab, bilin_eq_toReal hρ hm hm hL hL h0 h0]
  exact congrArg ENNReal.toReal (bilinENN_eq_slices hρ hm.ennreal_ofReal hm.ennreal_ofReal)

private theorem deficit_sharpSet {ρ ε : ℝ} (hρ : |ρ| < 1) (hε : 0 < ε) (hcut : ε ≤ 1 - |ρ|) (b : ℝ) :
    deficit ρ (sharpSet ε b) ≤ sharpConstant ρ * ε ^ 8 := by
  let E := sharpSet ε b
  have hE : MeasurableSet E := measurableSet_sharpSet ε b
  let μ := baseMeas 0
  let S := radialBand 0 ε
  let R (A : Set (Space 0)) := ∫⁻ u, ∫⁻ v, planarSlicePair ρ A u v ∂μ ∂μ
  have hslices := ae_isSlice_sliceSet hE (antipodalSymm_sharpSet ε b)
  -- The difference is bounded by an error supported on pairs of inner slices.
  have hcompare : R (starSet E) ≤ ENNReal.ofReal (sharpConstant ρ * ε ^ 4) * μ S * μ S + R E := by
    apply lintegral_pair_le_of_le_add_indicator (measurableSet_radialBand 0 ε)
    filter_upwards [ae_baseMeas_pos 0, hslices] with u hu hUs
    filter_upwards [ae_baseMeas_pos 0, hslices] with v hv hVs
    exact sharpSlicePair_le hρ hε hcut hu hv hUs hVs
  have hmass : μ S ≤ ENNReal.ofReal (ε ^ 2) := by
    change baseMeas 0 (radialBand 0 ε) ≤ _
    rw [baseMeas_radialBand le_rfl hε.le, radialCDF_zero, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith [radialCDF_le ε, sq_nonneg ε])
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hC : 0 ≤ sharpConstant ρ := div_nonneg (sq_nonneg _) hd.le
  have hbound : ENNReal.ofReal (sharpConstant ρ * ε ^ 4) * μ S * μ S ≤
      ENNReal.ofReal (sharpConstant ρ * ε ^ 8) := calc
    _ ≤ ENNReal.ofReal (sharpConstant ρ * ε ^ 4) * ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (ε ^ 2) :=
      mul_le_mul' (mul_le_mul' le_rfl hmass) hmass
    _ = _ := by
      have hCε := mul_nonneg hC (pow_nonneg hε.le 4)
      rw [← ENNReal.ofReal_mul hCε, ← ENNReal.ofReal_mul (mul_nonneg hCε (sq_nonneg _))]
      congr 1
      ring
  have hfin : R E ≠ ⊤ := by
    have hm := (measurable_charFn hE).ennreal_ofReal
    have hL := memLp_charFn hE
    have h := (bilinENN_lt_top hρ (measurable_charFn hE) (measurable_charFn hE) hL hL).ne
    rw [bilinENN_eq_slices hρ hm hm] at h
    exact h
  have hadd : R (starSet E) ≤ ENNReal.ofReal (sharpConstant ρ * ε ^ 8) + R E :=
    hcompare.trans (add_le_add hbound le_rfl)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩) hadd
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
    ENNReal.toReal_ofReal (mul_nonneg hC (pow_nonneg hε.le _))] at h
  rw [deficit, noiseStab_eq_toReal_planarSlicePair hρ (measurableSet_starSet hE),
    noiseStab_eq_toReal_planarSlicePair hρ hE]
  exact sub_le_iff_le_add.mpr h

/-- The family of §6.1 with the exact identity in (6.1) and the upper bound from (6.4). -/
theorem exists_family_origin {ρ m : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ E : Set (Space 0), MeasurableSet E ∧ Unconditional E ∧
        stdGauss 0 E = ENNReal.ofReal m ∧ asymmetry E = (1 - Real.exp (-(ε ^ 2) / 2)) / 2 ∧ deficit ρ E ≤ C * ε ^ 8 := by
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ1)
  have hC : 0 < sharpConstant ρ := div_pos (pow_pos (div_pos hρ0 hd) 2) hd
  refine ⟨sharpConstant ρ, min (1 - |ρ|) (min m (1 - m)), hC,
    lt_min (sub_pos.mpr hρ1) (lt_min hm0 (sub_pos.mpr hm1)), ?_⟩
  intro ε hε hcut
  obtain ⟨hερ, hm⟩ := lt_min_iff.mp hcut
  obtain ⟨hεm, hεm'⟩ := lt_min_iff.mp hm
  have hε₁ := (hεm.trans hm1).le
  have hmass : radialCDF ε / 2 < ε := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    linarith [radialCDF_le ε]
  obtain ⟨b, hb, hbmass⟩ :=
    exists_outer_radius hε.le (hmass.trans hεm) (by linarith [hmass, hεm'])
  refine ⟨sharpSet ε b, measurableSet_sharpSet ε b, unconditional_sharpSet ε b, ?_,
    asymmetry_sharpSet b hε.le, deficit_sharpSet hρ1 hε hερ.le b⟩
  rw [stdGauss_sharpSet hε.le hb.le, hbmass]
  congr 1
  ring

/-- The lower estimate on the asymmetry used to exclude powers below four. -/
theorem exists_family_sharp {ρ m : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ E : Set (Space 0), MeasurableSet E ∧ Unconditional E ∧
        stdGauss 0 E = ENNReal.ofReal m ∧ ε ^ 2 / 8 ≤ asymmetry E ∧ deficit ρ E ≤ C * ε ^ 8 := by
  obtain ⟨C, ε₀, hC, hε₀, hf⟩ := exists_family_origin hρ0 hρ1 hm0 hm1
  refine ⟨C, min ε₀ 1, hC, lt_min hε₀ zero_lt_one, ?_⟩
  intro ε hε hsmall
  obtain ⟨hε₀',hε₁⟩ := lt_min_iff.mp hsmall
  obtain ⟨E, hE, hU, hM, hA, hD⟩ := hf ε hε hε₀'
  refine ⟨E, hE, hU, hM, ?_, hD⟩
  rw [hA]
  change ε ^ 2 / 8 ≤ radialCDF ε / 2
  linarith only [le_radialCDF hε.le hε₁.le]

/-- Necessary lower bound of four in Theorem 1.4(ii). -/
theorem origin_sharp : OriginSharp := by
  intro ρ m p hρ₀ hρ₁ hm₀ hm₁ hp₀ hp₄
  rintro ⟨c, hc, hlower⟩
  obtain ⟨C, ε₀, hC, hε₀, hfamily⟩ := exists_family_sharp hρ₀ hρ₁ hm₀ hm₁
  let q := 8 - 2 * p
  let a := (c / (8 : ℝ) ^ p) / C
  have hq : 0 < q := by dsimp [q]; linarith
  have ha : 0 < a := div_pos (div_pos hc (Real.rpow_pos_of_pos (by norm_num) _)) hC
  let ε := min ε₀ (a ^ q⁻¹) / 2
  have hmin : 0 < min ε₀ (a ^ q⁻¹) := lt_min hε₀ (Real.rpow_pos_of_pos ha _)
  have hε : 0 < ε := div_pos hmin (by norm_num)
  have hεmin : ε < min ε₀ (a ^ q⁻¹) := half_lt_self_iff.mpr hmin
  have hsmall : ε ^ q < a := by
    calc
      _ < (a ^ q⁻¹) ^ q := Real.rpow_lt_rpow hε.le (hεmin.trans_le (min_le_right _ _)) hq
      _ = a := Real.rpow_inv_rpow ha.le hq.ne'
  obtain ⟨E, hE, hEs, hmass, hA, hD⟩ := hfamily ε hε (hεmin.trans_le (min_le_left _ _))
  have hscale : (ε ^ 2 / 8) ^ p = ε ^ (2 * p) / (8 : ℝ) ^ p := by
    rw [Real.div_rpow (sq_nonneg _) (by norm_num)]
    rw [← Real.rpow_natCast_mul hε.le 2 p, Nat.cast_ofNat]
  have hpow : ε ^ 8 = ε ^ q * ε ^ (2 * p) := by
    rw [← Real.rpow_add hε, show q + 2 * p = (8 : ℝ) by dsimp [q]; ring, Real.rpow_ofNat]
  have hratio : C * ε ^ q < c / (8 : ℝ) ^ p := by
    simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hsmall
  have hstrict : C * ε ^ 8 < c * (ε ^ 2 / 8) ^ p := by
    calc
      _ = (C * ε ^ q) * ε ^ (2 * p) := by rw [hpow, mul_assoc]
      _ < (c / (8 : ℝ) ^ p) * ε ^ (2 * p) :=
        mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hε _)
      _ = _ := by rw [hscale]; ring
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hA hp₀.le) hc.le).trans
      ((hlower E hE hEs hmass).trans hD))) hstrict

end NoiseStability
