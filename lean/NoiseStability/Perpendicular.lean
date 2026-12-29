import NoiseStability.RadialBands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Supplement. Perpendicular axes in two radial bands

Write `q(r) = e^{-r²/2}`; under the radial law `q` is uniform on `(0, 1)`. For
`0 < h < min{m, (1-m)/2}` the set `E_h` is defined by its slices: the double arc
`D_{0,1/2} = {Re(x²) > 0}` for `q ∈ (1-h, 1)`, the perpendicular double arc
`{Re(x²) < 0}` for `q ∈ (h, 2h)`, full circles for `q ∈ (1-m, 1-h)`, empty otherwise. It is
unconditional and `γ₂(E_h) = h/2 + h/2 + (m - h) = m`.

* Asymmetry: for every rotation `C` of `D = D_{0,1/2}`,
  `σ(D △ C) + σ(Dᶜ △ C) = 1`, and the two families have the same radial measure `h`, so
  `𝒜(E_h) ≥ h` (`stdGauss_symmDiff_rot_starSet`).
* Deficit: by `deficit_eq_integral` only the cross pairs (inner, outer) and
  (outer, inner) contribute: a full or empty slice gives zero
  (`Ikap_ind_of_mass_eq_zero`, `Ikap_ind_of_mass_eq_one`, `Ikap_comm`), inner–inner pairs are
  already centred, and outer–outer pairs cancel exactly by `Ikap_translate` (there `κ` is
  not small). On a cross pair `abs_Ikap_sub_le` bounds the angular deficit by
  `κ²/(2π²) + (cosh κ - 1 - κ²/2)`, with `κ² = ρ² r² s²/(1-ρ²)² = O(h log(1/h))` uniformly.
  For `k = 0`, `wRho ρ u v = (1-ρ²)⁻¹ (q q')^ν` with `ν = ρ²/(1-ρ²)`. The inner integral of
  `q^ν r²` over `q ∈ (1-h, 1)` is `O(h²)`, the outer one over `q ∈ (h, 2h)` is
  `O(h^{1+ν} log(1/h))`, and `1 + ν = 1/(1-ρ²)`.

No use of `CircleRiesz` is needed here.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

noncomputable section

namespace NoiseStability

abbrev innerBand (h : ℝ) := radialBand (1 - h) 1
abbrev outerBand (h : ℝ) := radialBand h (2 * h)
abbrev fullBand (h m : ℝ) := radialBand (1 - m) (1 - h)
abbrev halfArc (θ : ℝ) := dblArc θ (1 / 2)

theorem mass_halfArc (θ : ℝ) : mass (halfArc θ) = 1 / 2 :=
  mass_dblArc θ (by norm_num) (by norm_num)

theorem mem_halfArc_iff (θ α : ℝ) :
    α ∈ halfArc θ ↔ 0 < Real.cos (2 * (α - θ)) := by
  rw [← Real.arccos_lt_pi_div_two, arccos_cos_two_mul]
  change Real.arccos |Real.cos (α - θ)| < π * (1 / 2) / 2 ↔
    2 * Real.arccos |Real.cos (α - θ)| < π / 2
  constructor <;> intro h <;> linarith

theorem mem_perpendicular_halfArc_iff (α : ℝ) :
    α ∈ halfArc (π / 2) ↔ Real.cos (2 * α) < 0 := by
  rw [mem_halfArc_iff, show 2 * (α - π / 2) = 2 * α - π by ring, Real.cos_sub_pi, neg_pos]

theorem perpendicular_ae_compl :
    halfArc (π / 2) =ᵐ[angMeas] (halfArc 0)ᶜ := by
  have hzero : ∀ᵐ α ∂angMeas, Real.cos (2 * α) ≠ 0 := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    rw [ae_iff]
    refine measure_mono_null (t := range (fun n : ℤ => (2 * n + 1) * π / 4))
      ?_ ((countable_range _).measure_zero volume)
    intro α hα
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp (not_ne_iff.mp hα)
    exact ⟨n, by linarith⟩
  filter_upwards [hzero] with α hα
  change α ∈ halfArc (π / 2) ↔ α ∉ halfArc 0
  rw [mem_perpendicular_halfArc_iff, mem_halfArc_iff, sub_zero, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hα⟩

theorem halfArc_symmDiff_sum (θ : ℝ) :
    angMeas (symmDiff (halfArc 0) (halfArc θ)) +
      angMeas (symmDiff (halfArc (π / 2)) (halfArc θ)) = 1 := by
  have hcompl : symmDiff (halfArc 0)ᶜ (halfArc θ) =
      (symmDiff (halfArc 0) (halfArc θ))ᶜ := by
    calc
      _ = symmDiff (symmDiff (⊤ : Set ℝ) (halfArc 0)) (halfArc θ) :=
        congrArg (fun A => symmDiff A (halfArc θ)) (top_symmDiff (halfArc 0)).symm
      _ = symmDiff (⊤ : Set ℝ) (symmDiff (halfArc 0) (halfArc θ)) := symmDiff_assoc _ _ _
      _ = _ := top_symmDiff _
  have hrefl : halfArc θ =ᵐ[angMeas] halfArc θ := ae_of_all _ fun _ => Iff.rfl
  rw [measure_congr (ae_eq_set_symmDiff perpendicular_ae_compl hrefl),
    hcompl, measure_add_measure_compl
      ((measurableSet_dblArc _ _).symmDiff (measurableSet_dblArc _ _)), angMeas_univ]

def failingSet (h m : ℝ) : Set (Space 0) :=
  {p | (‖p.1‖, p.2) ∈ innerBand h ∧ 0 < (p.1 ^ 2).re} ∪
  {p | (‖p.1‖, p.2) ∈ outerBand h ∧ (p.1 ^ 2).re < 0} ∪
  {p | (‖p.1‖, p.2) ∈ fullBand h m}

theorem measurableSet_failingSet (h m : ℝ) : MeasurableSet (failingSet h m) := by
  have hbase : Measurable (fun p : Space 0 => (‖p.1‖, p.2)) := by fun_prop
  have hsq : Measurable (fun p : Space 0 => (p.1 ^ 2).re) := by fun_prop
  have hzero : Measurable (fun _ : Space 0 => (0 : ℝ)) := measurable_const
  have hi := (hbase (measurableSet_radialBand (1 - h) 1)).inter (measurableSet_lt hzero hsq)
  have ho := (hbase (measurableSet_radialBand h (2 * h))).inter (measurableSet_lt hsq hzero)
  exact (hi.union ho).union (hbase (measurableSet_radialBand (1 - m) (1 - h)))

theorem unconditional_failingSet (h m : ℝ) : Unconditional (failingSet h m) := by
  intro p
  have hneg (z : ℂ) : (-z) ^ 2 = z ^ 2 := by ring
  simp [failingSet, norm_neg, hneg, ← map_pow, Complex.conj_re]

open scoped Classical in
theorem sliceSet_failingSet {h m : ℝ} (hm : h < m) (hsep : 2 * h < 1 - m)
    {u : PlanarBase} (hu : 0 < u.1) :
    sliceSet (failingSet h m) u = if u ∈ innerBand h then halfArc 0
      else if u ∈ outerBand h then halfArc (π / 2) else if u ∈ fullBand h m then univ else ∅ := by
  have hOI : Disjoint (outerBand h) (innerBand h) :=
    disjoint_radialBands (by linarith)
  have hFI : Disjoint (fullBand h m) (innerBand h) := disjoint_radialBands le_rfl
  have hOF : Disjoint (outerBand h) (fullBand h m) := disjoint_radialBands hsep.le
  ext α
  have hn : ‖(polar u α).1‖ = u.1 := by
    simp only [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu]
  have hre : ((polar u α).1 ^ 2).re = u.1 ^ 2 * Real.cos (2 * α) := by
    change (((u.1 : ℂ) * Complex.exp (α * Complex.I)) ^ 2).re = _
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nsmul,
      show (2 : ℕ) • ((α : ℂ) * Complex.I) = ((2 * α : ℝ) : ℂ) * Complex.I by
        push_cast
        simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc],
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  change (((‖(polar u α).1‖, u.2) ∈ innerBand h ∧ 0 < ((polar u α).1 ^ 2).re) ∨
    ((‖(polar u α).1‖, u.2) ∈ outerBand h ∧ ((polar u α).1 ^ 2).re < 0)) ∨
    (‖(polar u α).1‖, u.2) ∈ fullBand h m ↔ _
  have hneg : u.1 ^ 2 * Real.cos (2 * α) < 0 ↔ Real.cos (2 * α) < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_iff_right₀ (b := Real.cos (2 * α)) (c := 0) (pow_pos hu 2))
  rw [hn, hre, mul_pos_iff_of_pos_left (pow_pos hu 2), hneg]
  by_cases hi : u ∈ innerBand h
  · have ho := Set.disjoint_left.mp hOI.symm hi
    have hf := Set.disjoint_left.mp hFI.symm hi
    simp [hi, ho, hf, mem_halfArc_iff]
  · by_cases ho : u ∈ outerBand h
    · have hf := Set.disjoint_left.mp hOF ho
      simp [hi, ho, hf, mem_perpendicular_halfArc_iff]
    · by_cases hf : u ∈ fullBand h m <;> simp [hi, ho, hf]

theorem lintegral_failingSlices {h m : ℝ} (hh : 0 < h) (hm : h < m)
    (hm₁ : m < 1) (hsep : 2 * h < 1 - m) (f : Set ℝ → ℝ≥0∞) (hf : f ∅ = 0) :
    (∫⁻ u, f (sliceSet (failingSet h m) u) ∂baseMeas 0) =
      f (halfArc 0) * ENNReal.ofReal h + f (halfArc (π / 2)) * ENNReal.ofReal h +
        f univ * ENNReal.ofReal (m - h) := by
  let a := (innerBand h).indicator (fun _ => f (halfArc 0))
  let b := (outerBand h).indicator (fun _ => f (halfArc (π / 2)))
  let c := (fullBand h m).indicator (fun _ => f univ)
  have hb : Measurable b := measurable_const.indicator (measurableSet_radialBand _ _)
  have hc : Measurable c := measurable_const.indicator (measurableSet_radialBand _ _)
  have hIO : Disjoint (innerBand h) (outerBand h) :=
    (disjoint_radialBands (by linarith : 2 * h ≤ 1 - h)).symm
  have hIF : Disjoint (innerBand h) (fullBand h m) := (disjoint_radialBands le_rfl).symm
  have hOF : Disjoint (outerBand h) (fullBand h m) := disjoint_radialBands hsep.le
  calc
    _ = ∫⁻ u, a u + b u + c u ∂baseMeas 0 := by
      apply lintegral_congr_ae
      filter_upwards [ae_baseMeas_pos 0] with u hu
      rw [sliceSet_failingSet hm hsep hu]
      by_cases hi : u ∈ innerBand h
      · have ho := Set.disjoint_left.mp hIO hi
        have hfull := Set.disjoint_left.mp hIF hi
        simp [a, b, c, hi, ho, hfull]
      · by_cases ho : u ∈ outerBand h
        · have hfull := Set.disjoint_left.mp hOF ho
          simp [a, b, c, hi, ho, hfull]
        · by_cases hfull : u ∈ fullBand h m <;> simp [a, b, c, hi, ho, hfull, hf]
    _ = _ := by
      rw [lintegral_add_right _ hc, lintegral_add_right _ hb]
      dsimp only [a, b, c]
      rw [lintegral_indicator_const (measurableSet_radialBand _ _),
        lintegral_indicator_const (measurableSet_radialBand _ _),
        lintegral_indicator_const (measurableSet_radialBand _ _),
        measure_radialBand (by linarith only [hm, hm₁] : 0 ≤ 1 - h) le_rfl,
        measure_radialBand hh.le (by linarith only [hsep, hh, hm] : 2 * h ≤ 1),
        measure_radialBand (sub_nonneg.mpr hm₁.le) (by linarith : 1 - h ≤ 1),
        show 1 - (1 - h) = h by ring, show 2 * h - h = h by ring,
        show 1 - h - (1 - m) = m - h by ring]

theorem measure_failingSet {h m : ℝ} (hh : 0 < h) (hm : h < m)
    (hm₁ : m < 1) (hsep : 2 * h < 1 - m) :
    stdGauss 0 (failingSet h m) = ENNReal.ofReal m := by
  have hArc (θ : ℝ) : angMeas (halfArc θ) = ENNReal.ofReal (1 / 2) := by
    rw [← mass_halfArc θ]
    exact (ENNReal.ofReal_toReal (measure_ne_top angMeas _)).symm
  have hmul : ENNReal.ofReal (1 / 2) * ENNReal.ofReal h = ENNReal.ofReal ((1 / 2) * h) :=
    (ENNReal.ofReal_mul (by norm_num)).symm
  rw [stdGauss_eq_lintegral_slice (measurableSet_failingSet h m),
    lintegral_failingSlices hh hm hm₁ hsep angMeas measure_empty,
    hArc 0, hArc (π / 2), angMeas_univ, one_mul, hmul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hm.le)]
  congr 1
  ring

theorem asymmetry_failingSet {h m : ℝ} (hh : 0 < h) (hm : h < m)
    (hm₁ : m < 1) (hsep : 2 * h < 1 - m) : h ≤ asymmetry (failingSet h m) := by
  have hbound (θ : ℝ) : ENNReal.ofReal h ≤
      stdGauss 0 (symmDiff (failingSet h m) (rot θ '' starSet (failingSet h m))) := by
    let f (A : Set ℝ) := angMeas (symmDiff A (dblArc θ (mass A)))
    have hmassEmpty : mass ∅ = 0 := by simp [mass]
    have hArcEmpty : dblArc θ 0 = ∅ := by
      ext α
      simp [dblArc, not_lt.mpr (Real.arccos_nonneg _)]
    have hf : f ∅ = 0 := by simp [f, hmassEmpty, hArcEmpty]
    have hsum : f (halfArc 0) + f (halfArc (π / 2)) = 1 := by
      simpa only [f, mass_halfArc] using halfArc_symmDiff_sum θ
    rw [stdGauss_symmDiff_rot_starSet (measurableSet_failingSet h m) θ]
    change ENNReal.ofReal h ≤ ∫⁻ u, f (sliceSet (failingSet h m) u) ∂baseMeas 0
    rw [lintegral_failingSlices hh hm hm₁ hsep f hf, ← add_mul, hsum, one_mul]
    exact le_add_right le_rfl
  let : IsProbabilityMeasure (stdGauss 0) := by
    unfold stdGauss gaussianPlane
    infer_instance
  have hfin : (⨅ θ, stdGauss 0
      (symmDiff (failingSet h m) (rot θ '' starSet (failingSet h m)))) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (stdGauss 0) _) (iInf_le _ 0)
  simpa only [asymmetry, ENNReal.toReal_ofReal hh.le] using
    ENNReal.toReal_mono hfin (le_iInf hbound)

theorem angularGap_sameHalfArc (κ θ : ℝ) :
    angularGap κ (halfArc θ) (halfArc θ) = 0 := by
  have hS := isSlice_ind_dblArc 0 (1 / 2)
  have hshift : (fun α => ind (halfArc 0) (α - θ)) = ind (halfArc θ) := by
    funext α
    have hmem : α - θ ∈ halfArc 0 ↔ α ∈ halfArc θ := by
      rw [mem_halfArc_iff, mem_halfArc_iff, sub_zero]
    by_cases h : α ∈ halfArc θ
    · simp [ind, h, hmem.mpr h]
    · simp [ind, h, mt hmem.mp h]
  have h := Ikap_translate κ θ hS.meas hS.meas hS.periodic hS.periodic hS.integrable hS.integrable
  rw [hshift] at h
  simp only [angularGap, mass_halfArc, ← h, sub_self]

theorem angularGap_cross_le {κ : ℝ} (hκ : κ ^ 2 ≤ 1) :
    |angularGap κ (halfArc 0) (halfArc (π / 2))| ≤ κ ^ 2 := by
  let t := tau (1 / 2)
  have hm₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hm₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hmeas (θ : ℝ) : MeasurableSet (halfArc θ) := measurableSet_dblArc _ _
  have hslice (θ : ℝ) : IsSlice (ind (halfArc θ)) := isSlice_ind_dblArc _ _
  have hz₀ : zeta (halfArc 0) = (t : ℂ) := by
    simpa [halfArc, t] using zeta_dblArc 0 hm₀ hm₁
  have hz₁ : zeta (halfArc (π / 2)) = -(t : ℂ) := by
    have he : (2 : ℂ) * (↑(π / 2) : ℂ) * Complex.I = (π : ℂ) * Complex.I := by
      push_cast
      ring
    rw [zeta_dblArc _ hm₀ hm₁, he, Complex.exp_pi_mul_I, neg_one_mul]
  have hmoment :
      (zeta (halfArc 0) * (starRingEnd ℂ) (zeta (halfArc 0))).re -
        (zeta (halfArc 0) * (starRingEnd ℂ) (zeta (halfArc (π / 2)))).re = 2 * t ^ 2 := by
    simp only [hz₀, hz₁, map_neg, Complex.conj_ofReal, mul_neg, Complex.neg_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have ht : |t| ≤ 1 := by
    change |Real.sin (π * (1 / 2)) / π| ≤ 1
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, one_mul]
    exact (Real.abs_sin_le_one _).trans (by linarith only [Real.one_le_pi_div_two])
  have ht₂ : t ^ 2 ≤ 1 := by
    rw [← sq_abs t]
    simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg t) zero_le_one).mpr ht
  have hquad : κ ^ 2 / 4 * (2 * t ^ 2) ≤ κ ^ 2 / 2 := by
    calc
      _ ≤ κ ^ 2 / 4 * 2 := mul_le_mul_of_nonneg_left (by linarith only [ht₂]) (by positivity)
      _ = _ := by ring
  have hsmall : |κ ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hexp := (le_abs_self (Real.exp (κ ^ 2 / 2) - 1)).trans
    (Real.abs_exp_sub_one_le hsmall)
  rw [abs_of_nonneg (show 0 ≤ κ ^ 2 / 2 by positivity)] at hexp
  have hrem : (1 / 2 : ℝ) * (1 / 2) * (Real.cosh κ - 1 - κ ^ 2 / 2) ≤ κ ^ 2 / 8 := by
    linarith only [hexp, Real.cosh_le_exp_half_sq κ]
  have habs := abs_Ikap_sub_le κ (hmeas 0) (hmeas 0) (hmeas (π / 2)) (hmeas 0)
    (hslice 0) (hslice 0) (hslice (π / 2)) (hslice 0) rfl (by simp only [mass_halfArc])
  simp only [hmoment, mass_halfArc] at habs
  have hbounds := abs_le.mp (habs.trans hrem)
  have hnonneg : 0 ≤ κ ^ 2 / 4 * (2 * t ^ 2) := by positivity
  rw [angularGap, mass_halfArc 0, mass_halfArc (π / 2)]
  exact abs_le.mpr ⟨by linarith only [hbounds.1, hnonneg, sq_nonneg κ],
    by linarith only [hbounds.2, hquad, sq_nonneg κ]⟩

theorem inner_radius_sq_le {h : ℝ} (hh : 0 < h) (hh₂ : h < 1 / 2)
    {u : PlanarBase} (hu : u ∈ innerBand h) : u.1 ^ 2 ≤ 4 * h := by
  have hq : 1 - h < tailProb u.1 := hu.1
  have hp := tailProb_pos u.1
  have hexp := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, log_tailProb] at hexp
  have hinv : (tailProb u.1)⁻¹ ≤ 1 + 2 * h := by
    rw [← one_div, div_le_iff₀ hp]
    have hmul := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ tailProb u.1 by linarith)
      (show 0 ≤ 2 * h by positivity)
    nlinarith only [hq, hmul]
  linarith only [hexp, hinv]

theorem outer_radius_sq_le {h : ℝ} (hh : 0 < h)
    {u : PlanarBase} (hu : u ∈ outerBand h) : u.1 ^ 2 ≤ 2 * Real.log (1 / h) := by
  have hq : h < tailProb u.1 := hu.1
  have hlog := Real.log_le_log hh hq.le
  rw [log_tailProb] at hlog
  rw [one_div, Real.log_inv]
  linarith only [hlog]

theorem kap_sq_le_on_bands {ρ h : ℝ} (hh : 0 < h) (hh₂ : h < 1 / 2)
    {u v : PlanarBase} (hu : u ∈ innerBand h) (hv : v ∈ outerBand h) :
    kap ρ u v ^ 2 ≤ 8 * (ρ / (1 - ρ ^ 2)) ^ 2 * (h * Real.log (1 / h)) := by
  rw [show kap ρ u v ^ 2 = (ρ / (1 - ρ ^ 2)) ^ 2 * (u.1 ^ 2 * v.1 ^ 2) by
    unfold kap
    ring]
  calc
    _ ≤ (ρ / (1 - ρ ^ 2)) ^ 2 * (4 * h * (2 * Real.log (1 / h))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (inner_radius_sq_le hh hh₂ hu) (outer_radius_sq_le hh hv)
          (sq_nonneg _) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

theorem wRho_le_on_outerBand {ρ h : ℝ} (hd : 0 < 1 - ρ ^ 2) (hh : 0 < h)
    {u v : PlanarBase} (hv : v ∈ outerBand h) :
    wRho ρ u v ≤ ((1 - ρ ^ 2)⁻¹ * (2 : ℝ) ^ (ρ ^ 2 / (1 - ρ ^ 2))) *
      h ^ (ρ ^ 2 / (1 - ρ ^ 2)) := by
  let ν := ρ ^ 2 / (1 - ρ ^ 2)
  have hν : 0 ≤ ν := div_nonneg (sq_nonneg _) hd.le
  have hu : tailProb u.1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg u.1])
  have hq : tailProb v.1 < 2 * h := hv.2
  rw [wRho_planar]
  calc
    _ ≤ (1 - ρ ^ 2)⁻¹ * (1 * (2 * h) ^ ν) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.rpow_le_one (tailProb_pos _).le hu hν)
          (Real.rpow_le_rpow (tailProb_pos _).le hq.le hν)
          (Real.rpow_nonneg (tailProb_pos _).le _) zero_le_one) (inv_nonneg.mpr hd.le)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hh.le]; ring

def crossCoefficient (ρ : ℝ) : ℝ :=
  (8 * (ρ / (1 - ρ ^ 2)) ^ 2) * ((1 - ρ ^ 2)⁻¹ * (2 : ℝ) ^ (ρ ^ 2 / (1 - ρ ^ 2)))

theorem weighted_crossPair_le {ρ h : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hh₂ : h < 1 / 2)
    (hsmall : 8 * (ρ / (1 - ρ ^ 2)) ^ 2 * (h * Real.log (1 / h)) ≤ 1)
    {u v : PlanarBase} (hu : u ∈ innerBand h) (hv : v ∈ outerBand h) :
    |wRho ρ u v * angularGap (kap ρ u v) (halfArc 0) (halfArc (π / 2))| ≤
      crossCoefficient ρ * h ^ (1 / (1 - ρ ^ 2)) * Real.log (1 / h) := by
  let d := 1 - ρ ^ 2
  have hd : 0 < d := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hkap := kap_sq_le_on_bands (ρ := ρ) hh hh₂ hu hv
  have hgap := angularGap_cross_le (hkap.trans hsmall)
  have hweight := wRho_le_on_outerBand (u := u) hd hh hv
  rw [abs_mul, abs_of_pos (wRho_pos hρ u v)]
  calc
    _ ≤ (d⁻¹ * (2 : ℝ) ^ (ρ ^ 2 / d) * h ^ (ρ ^ 2 / d)) *
        (8 * (ρ / d) ^ 2 * (h * Real.log (1 / h))) :=
      mul_le_mul hweight (hgap.trans hkap) (abs_nonneg _) (by positivity)
    _ = _ := by
      have hpow : 1 / d = ρ ^ 2 / d + 1 := by
        rw [add_comm (ρ ^ 2 / d) 1, add_div' (ρ ^ 2) 1 d hd.ne', one_mul]
        congr 1
        dsimp [d]
        ring
      change _ = crossCoefficient ρ * h ^ (1 / d) * Real.log (1 / h)
      rw [hpow, Real.rpow_add_one hh.ne']
      change _ = (8 * (ρ / d) ^ 2) * (d⁻¹ * (2 : ℝ) ^ (ρ ^ 2 / d)) *
        (h ^ (ρ ^ 2 / d) * h) * Real.log (1 / h)
      ring

theorem weighted_failingSlices_le {ρ h m : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hh₂ : h < 1 / 2) (hm : h < m) (hsep : 2 * h < 1 - m)
    (hsmall : 8 * (ρ / (1 - ρ ^ 2)) ^ 2 * (h * Real.log (1 / h)) ≤ 1)
    {u v : PlanarBase} (hu : 0 < u.1) (hv : 0 < v.1) :
    let M := crossCoefficient ρ * h ^ (1 / (1 - ρ ^ 2)) * Real.log (1 / h)
    ‖wRho ρ u v * angularGap (kap ρ u v) (sliceSet (failingSet h m) u)
        (sliceSet (failingSet h m) v)‖ ≤
      M * (innerBand h).indicator (fun _ => 1) u * (outerBand h).indicator (fun _ => 1) v +
      M * (outerBand h).indicator (fun _ => 1) u * (innerBand h).indicator (fun _ => 1) v := by
  let A (x : PlanarBase) := sliceSet (failingSet h m) x
  have hA (x : PlanarBase) : MeasurableSet (A x) :=
    measurableSet_sliceSet (measurableSet_failingSet h m) x
  have hzero {x y : PlanarBase} (hx : 0 < x.1) (hi : x ∉ innerBand h) (ho : x ∉ outerBand h) :
      angularGap (kap ρ x y) (A x) (A y) = 0 := by
    change angularGap (kap ρ x y) (sliceSet (failingSet h m) x) (A y) = 0
    rw [sliceSet_failingSet hm hsep hx, ite_eq_right hi, ite_eq_right ho]
    by_cases hfull : x ∈ fullBand h m
    · rw [ite_eq_left hfull, angularGap_univ _ (hA y)]
    · rw [ite_eq_right hfull, angularGap_empty _ (hA y)]
  have hinner {x : PlanarBase} (hx : 0 < x.1) (hi : x ∈ innerBand h) :
      A x = halfArc 0 := by
    change sliceSet (failingSet h m) x = _
    rw [sliceSet_failingSet hm hsep hx, ite_eq_left hi]
  have houter {x : PlanarBase} (hx : 0 < x.1) (hi : x ∉ innerBand h) (ho : x ∈ outerBand h) :
      A x = halfArc (π / 2) := by
    change sliceSet (failingSet h m) x = _
    rw [sliceSet_failingSet hm hsep hx, ite_eq_right hi, ite_eq_left ho]
  have hswap : wRho ρ u v * angularGap (kap ρ u v) (A u) (A v) =
      wRho ρ v u * angularGap (kap ρ v u) (A v) (A u) := by
    have hw : wRho ρ u v = wRho ρ v u := by
      rw [wRho_planar ρ u v, wRho_planar ρ v u, mul_comm (tailProb u.1 ^ _) (tailProb v.1 ^ _)]
    have hk : kap ρ u v = kap ρ v u := by unfold kap; ring
    rw [hw, hk, angularGap_comm _ (hA u) (hA v)]
  have hIO : Disjoint (innerBand h) (outerBand h) :=
    (disjoint_radialBands (by linarith : 2 * h ≤ 1 - h)).symm
  dsimp only
  change |wRho ρ u v * angularGap (kap ρ u v) (A u) (A v)| ≤ _
  by_cases huAB : u ∈ innerBand h ∨ u ∈ outerBand h
  · by_cases hvAB : v ∈ innerBand h ∨ v ∈ outerBand h
    · rcases huAB with hui | huo
      · have huo := Set.disjoint_left.mp hIO hui
        rcases hvAB with hvi | hvo
        · have hvo := Set.disjoint_left.mp hIO hvi
          rw [hinner hu hui, hinner hv hvi, angularGap_sameHalfArc]
          simp [huo, hvo]
        · have hvi := Set.disjoint_left.mp hIO.symm hvo
          rw [hinner hu hui, houter hv hvi hvo]
          simpa [hui, huo, hvi, hvo] using weighted_crossPair_le hρ hh hh₂ hsmall hui hvo
      · have hui := Set.disjoint_left.mp hIO.symm huo
        rcases hvAB with hvi | hvo
        · have hvo := Set.disjoint_left.mp hIO hvi
          rw [hswap, hinner hv hvi, houter hu hui huo]
          simpa [hui, huo, hvi, hvo] using weighted_crossPair_le hρ hh hh₂ hsmall hvi huo
        · have hvi := Set.disjoint_left.mp hIO.symm hvo
          rw [houter hu hui huo, houter hv hvi hvo, angularGap_sameHalfArc]
          simp [hui, hvi]
    · have hvi : v ∉ innerBand h := fun hi => hvAB (Or.inl hi)
      have hvo : v ∉ outerBand h := fun ho => hvAB (Or.inr ho)
      rw [hswap, hzero hv hvi hvo]
      simp [hvi, hvo]
  · have hui : u ∉ innerBand h := fun hi => huAB (Or.inl hi)
    have huo : u ∉ outerBand h := fun ho => huAB (Or.inr ho)
    rw [hzero hu hui huo]
    simp [hui, huo]

theorem deficit_failingSet {ρ h m : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hh₂ : h < 1 / 2) (hm : h < m) (hsep : 2 * h < 1 - m)
    (hsmall : 8 * (ρ / (1 - ρ ^ 2)) ^ 2 * (h * Real.log (1 / h)) ≤ 1) :
    deficit ρ (failingSet h m) ≤
      (2 * crossCoefficient ρ) * h ^ (2 + 1 / (1 - ρ ^ 2)) * Real.log (1 / h) := by
  let M := crossCoefficient ρ * h ^ (1 / (1 - ρ ^ 2)) * Real.log (1 / h)
  let F (u v : PlanarBase) := wRho ρ u v *
    angularGap (kap ρ u v) (sliceSet (failingSet h m) u) (sliceSet (failingSet h m) v)
  have hF : ∀ᵐ u ∂baseMeas 0, ∀ᵐ v ∂baseMeas 0, ‖F u v‖ ≤
      M * (innerBand h).indicator (fun _ => 1) u * (outerBand h).indicator (fun _ => 1) v +
      M * (outerBand h).indicator (fun _ => 1) u * (innerBand h).indicator (fun _ => 1) v := by
    filter_upwards [ae_baseMeas_pos 0] with u hu
    filter_upwards [ae_baseMeas_pos 0] with v hv
    exact weighted_failingSlices_le hρ hh hh₂ hm hsep hsmall hu hv
  have hi : (baseMeas 0).real (innerBand h) = h := by
    rw [Measure.real, measure_radialBand (by linarith : 0 ≤ 1 - h) le_rfl,
      show 1 - (1 - h) = h by ring, ENNReal.toReal_ofReal hh.le]
  have ho : (baseMeas 0).real (outerBand h) = h := by
    rw [Measure.real, measure_radialBand hh.le (by linarith : 2 * h ≤ 1),
      show 2 * h - h = h by ring, ENNReal.toReal_ofReal hh.le]
  have hint := integral_le_cross (measurableSet_radialBand (1 - h) 1)
    (measurableSet_radialBand h (2 * h)) hF
  rw [hi, ho] at hint
  rw [deficit_eq_integral (measurableSet_failingSet h m)
    (antipodalSymm_of_unconditional (unconditional_failingSet h m)) hρ]
  calc
    _ ≤ 2 * M * (h * h) := hint
    _ = _ := by
      rw [Real.rpow_add hh, Real.rpow_two]
      dsimp only [M]
      ring

theorem exists_small_rpow_log {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → h ^ p * Real.log (1 / h) < ε := by
  have hlim := (tendsto_log_mul_rpow_nhdsGT_zero hp).neg
  rw [neg_zero] at hlim
  have hev : {h : ℝ | -(Real.log h * h ^ p) < ε} ∈ 𝓝[>] (0 : ℝ) :=
    hlim.eventually (eventually_lt_nhds hε)
  obtain ⟨δ, hδ, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ, hδ, fun h hh hδh => ?_⟩
  rw [one_div, Real.log_inv, mul_neg, mul_comm (h ^ p)]
  exact ht ⟨hh, hδh⟩

/-- The supplementary family `E_h`, with one-sided
bounds. -/
theorem exists_family_fails {ρ m : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∃ E : Set (Space 0), MeasurableSet E ∧ Unconditional E ∧
        stdGauss 0 E = ENNReal.ofReal m ∧ h ≤ asymmetry E ∧
        deficit ρ E ≤ C * h ^ (2 + 1 / (1 - ρ ^ 2)) * Real.log (1 / h) := by
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ1)
  have hK : 0 < 8 * (ρ / (1 - ρ ^ 2)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (div_ne_zero (abs_pos.mp hρ0) hd.ne'))
  have hC : 0 < 2 * crossCoefficient ρ := by
    unfold crossCoefficient
    exact mul_pos (by norm_num) (mul_pos hK (mul_pos (inv_pos.mpr hd)
      (Real.rpow_pos_of_pos (by norm_num) _)))
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_rpow_log zero_lt_one (one_div_pos.mpr hK)
  refine ⟨2 * crossCoefficient ρ, min δ (min m ((1 - m) / 2)),
    hC, lt_min hδ (lt_min hm0 (by linarith)), ?_⟩
  intro h hh hh₀
  have hhδ := hh₀.trans_le (min_le_left _ _)
  have hhrest := hh₀.trans_le (min_le_right _ _)
  have hm := hhrest.trans_le (min_le_left _ _)
  have hsep : 2 * h < 1 - m := by linarith only [hhrest.trans_le (min_le_right m _)]
  have hh₂ : h < 1 / 2 := by linarith only [hm0, hsep]
  have hsmall' := hsmall h hh hhδ
  rw [Real.rpow_one, lt_div_iff₀ hK] at hsmall'
  have hκ : 8 * (ρ / (1 - ρ ^ 2)) ^ 2 * (h * Real.log (1 / h)) ≤ 1 := by
    rw [mul_comm (8 * (ρ / (1 - ρ ^ 2)) ^ 2)]
    exact hsmall'.le
  exact ⟨failingSet h m, measurableSet_failingSet h m, unconditional_failingSet h m,
    measure_failingSet hh hm hm1 hsep, asymmetry_failingSet hh hm hm1 hsep,
    deficit_failingSet hρ1 hh hh₂ hm hsep hκ⟩

/-- Failure of the quartic estimate: for `1/√2 < |ρ| < 1` and every `m ∈ (0, 1)` no constant
works, even among unconditional sets of measure `m`. -/
def QuarticFailure : Prop :=
  ∀ ρ m : ℝ, 1 / Real.sqrt 2 < |ρ| → |ρ| < 1 → 0 < m → m < 1 →
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ E : Set (Space 0), MeasurableSet E → Unconditional E →
        stdGauss 0 E = ENNReal.ofReal m →
        c * asymmetry E ^ 4 ≤ deficit ρ E

/-- Failure of the quartic estimate above the threshold. -/
theorem quartic_failure : QuarticFailure := by
  unfold QuarticFailure
  rintro ρ m hlarge hρ1 hm0 hm1 ⟨c, hc, hlower⟩
  have hthreshold : 0 < 1 / Real.sqrt 2 := by positivity
  obtain ⟨C, h₀, hC, hh₀, hfamily⟩ :=
    exists_family_fails (hthreshold.trans hlarge) hρ1 hm0 hm1
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ1)
  have hsq := (sq_lt_sq₀ hthreshold.le (abs_nonneg ρ)).mpr hlarge
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs] at hsq
  let p := 1 / (1 - ρ ^ 2) - 2
  have hp : 0 < p := sub_pos.mpr ((lt_div_iff₀ hd).mpr (by linarith only [hsq]))
  obtain ⟨δ, hδ, hs⟩ := exists_small_rpow_log hp (div_pos hc hC)
  let h := min h₀ δ / 2
  have hmin : 0 < min h₀ δ := lt_min hh₀ hδ
  have hh : 0 < h := div_pos hmin (by norm_num)
  have hlt : h < min h₀ δ := by dsimp [h]; linarith only [hmin]
  obtain ⟨E, hE, hU, hmass, hA, hD⟩ := hfamily h hh (hlt.trans_le (min_le_left _ _))
  have hsmall := (lt_div_iff₀ hC).mp (hs h hh (hlt.trans_le (min_le_right _ _)))
  have hpower : 2 + 1 / (1 - ρ ^ 2) = 4 + p := by dsimp [p]; ring
  have hupper : C * h ^ (2 + 1 / (1 - ρ ^ 2)) * Real.log (1 / h) < c * h ^ 4 := by
    calc
      _ = h ^ 4 * ((h ^ p * Real.log (1 / h)) * C) := by
        rw [hpower, Real.rpow_add hh, Real.rpow_ofNat]
        ring
      _ < h ^ 4 * c := mul_lt_mul_of_pos_left hsmall (pow_pos hh 4)
      _ = _ := mul_comm _ _
  have hl : c * h ^ 4 ≤ c * asymmetry E ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hA 4) hc.le
  exact hupper.not_ge (hl.trans ((hlower E hE hU hmass).trans hD))

end NoiseStability
