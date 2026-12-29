import NoiseStability.RadialBands
import NoiseStability.AnnuliAngular

/-!
# Sharpness for centrally symmetric sets at large correlation

We use the two annuli from Section 6.2. To exclude a given exponent strictly
below the critical power, it suffices to keep the arc proportions and tilt
fixed (depending on that exponent). The kernel then costs an arbitrarily
small power of the annulus mass. For the logarithmic estimate we instead take
the shrinking proportions and tilt of the manuscript and keep the angular area factor.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

private abbrev firstBand (h : ℝ) := radialBand h (2 * h)
private abbrev secondBand (h : ℝ) := radialBand (2 * h) (3 * h)
private abbrev coreBand (h m : ℝ) := radialBand (1 - m + h) 1

private def tiltedSector (θ t : ℝ) : Set (Space 0) :=
  {p | axisAngle (rot (-θ) p).1 < π * t / 2}

private theorem measurableSet_tiltedSector (θ t : ℝ) : MeasurableSet (tiltedSector θ t) := by
  have ha : Measurable fun p : Space 0 => axisAngle (rot (-θ) p).1 := by
    unfold axisAngle rot
    fun_prop
  exact measurableSet_lt ha measurable_const

private theorem mem_tiltedSector {u : PlanarBase} (hu : 0 < u.1) (α θ t : ℝ) :
    polar u α ∈ tiltedSector θ t ↔ α ∈ dblArc θ t := by
  have hr : rot (-θ) (polar u α) = polar u (α - θ) := by
    simp only [sub_eq_add_neg, rot, polar, Complex.ofReal_add, add_mul, Complex.exp_add]
    congr 1
    ac_rfl
  change axisAngle (rot (-θ) (polar u α)).1 < π * t / 2 ↔ _
  rw [hr]
  simp only [dblArc, mem_ofPred_eq, axisAngle, polar, norm_mul, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hu,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re, abs_mul,
    mul_div_cancel_left₀ _ hu.ne']

private def annuliSet (h m t β : ℝ) : Set (Space 0) :=
  {p | (‖p.1‖, p.2) ∈ firstBand h ∧ p ∈ tiltedSector 0 t} ∪
  {p | (‖p.1‖, p.2) ∈ secondBand h ∧ p ∈ tiltedSector β (1 - t)} ∪
  {p | (‖p.1‖, p.2) ∈ coreBand h m}

private theorem measurableSet_annuliSet (h m t β : ℝ) : MeasurableSet (annuliSet h m t β) := by
  have hbase : Measurable (fun p : Space 0 => (‖p.1‖, p.2)) := by fun_prop
  have hi := (hbase (measurableSet_radialBand h (2 * h))).inter (measurableSet_tiltedSector 0 t)
  have ho := (hbase (measurableSet_radialBand (2 * h) (3 * h))).inter
    (measurableSet_tiltedSector β (1 - t))
  exact (hi.union ho).union (hbase (measurableSet_radialBand (1 - m + h) 1))

private theorem antipodalSymm_annuliSet (h m t β : ℝ) :
    AntipodalSymm (charFn (annuliSet h m t β)) := by
  refine ae_of_all _ fun p => ?_
  have hmem : (-p.1, p.2) ∈ annuliSet h m t β ↔ p ∈ annuliSet h m t β := by
    simp only [annuliSet, mem_union, mem_ofPred_eq, norm_neg, tiltedSector, rot, mul_neg,
      axisAngle, Complex.neg_re, abs_neg]
  by_cases hp : p ∈ annuliSet h m t β
  · simp [charFn, hp, hmem.mpr hp]
  · simp [charFn, hp, mt hmem.mp hp]

open scoped Classical in
private theorem sliceSet_annuliSet {h m t β : ℝ} (hh : 0 < h) (hsep : 2 * h < 1 - m)
    {u : PlanarBase} (hu : 0 < u.1) :
    sliceSet (annuliSet h m t β) u = if u ∈ firstBand h then dblArc 0 t
      else if u ∈ secondBand h then dblArc β (1 - t)
      else if u ∈ coreBand h m then univ else ∅ := by
  have hIO : Disjoint (firstBand h) (secondBand h) := disjoint_radialBands le_rfl
  have hIF : Disjoint (firstBand h) (coreBand h m) := disjoint_radialBands (by linarith)
  have hOF : Disjoint (secondBand h) (coreBand h m) := disjoint_radialBands (by linarith)
  ext α
  have hn : ‖(polar u α).1‖ = u.1 := by
    simp only [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu]
  change (((‖(polar u α).1‖, u.2) ∈ firstBand h ∧ polar u α ∈ tiltedSector 0 t) ∨
    ((‖(polar u α).1‖, u.2) ∈ secondBand h ∧ polar u α ∈ tiltedSector β (1 - t))) ∨
    (‖(polar u α).1‖, u.2) ∈ coreBand h m ↔ _
  rw [hn, mem_tiltedSector hu, mem_tiltedSector hu]
  by_cases hi : u ∈ firstBand h
  · have ho := Set.disjoint_left.mp hIO hi
    have hf := Set.disjoint_left.mp hIF hi
    simp [hi, ho, hf]
  · by_cases ho : u ∈ secondBand h
    · have hf := Set.disjoint_left.mp hOF ho
      simp [hi, ho, hf]
    · by_cases hf : u ∈ coreBand h m <;> simp [hi, ho, hf]

private theorem lintegral_annuliSlices {h m t β : ℝ} (hh : 0 < h) (hm : h < m)
    (hsep : 2 * h < 1 - m) (f : Set ℝ → ℝ≥0∞) (hf : f ∅ = 0) :
    (∫⁻ u, f (sliceSet (annuliSet h m t β) u) ∂baseMeas 0) =
      f (dblArc 0 t) * ENNReal.ofReal h + f (dblArc β (1 - t)) * ENNReal.ofReal h +
        f univ * ENNReal.ofReal (m - h) := by
  let a := (firstBand h).indicator (fun _ => f (dblArc 0 t))
  let b := (secondBand h).indicator (fun _ => f (dblArc β (1 - t)))
  let c := (coreBand h m).indicator (fun _ => f univ)
  have hb : Measurable b := measurable_const.indicator (measurableSet_radialBand _ _)
  have hc : Measurable c := measurable_const.indicator (measurableSet_radialBand _ _)
  have hIO : Disjoint (firstBand h) (secondBand h) := disjoint_radialBands le_rfl
  have hIF : Disjoint (firstBand h) (coreBand h m) := disjoint_radialBands (by linarith)
  have hOF : Disjoint (secondBand h) (coreBand h m) := disjoint_radialBands (by linarith)
  calc
    _ = ∫⁻ u, a u + b u + c u ∂baseMeas 0 := by
      apply lintegral_congr_ae
      filter_upwards [ae_baseMeas_pos 0] with u hu
      rw [sliceSet_annuliSet hh hsep hu]
      by_cases hi : u ∈ firstBand h
      · have ho := Set.disjoint_left.mp hIO hi
        have hfull := Set.disjoint_left.mp hIF hi
        simp [a, b, c, hi, ho, hfull]
      · by_cases ho : u ∈ secondBand h
        · have hfull := Set.disjoint_left.mp hOF ho
          simp [a, b, c, hi, ho, hfull]
        · by_cases hfull : u ∈ coreBand h m <;> simp [a, b, c, hi, ho, hfull, hf]
    _ = _ := by
      rw [lintegral_add_right _ hc, lintegral_add_right _ hb]
      dsimp only [a, b, c]
      rw [lintegral_indicator_const (measurableSet_radialBand _ _),
        lintegral_indicator_const (measurableSet_radialBand _ _),
        lintegral_indicator_const (measurableSet_radialBand _ _),
        measure_radialBand hh.le (by linarith : 2 * h ≤ 1),
        measure_radialBand (by linarith : 0 ≤ 2 * h) (by linarith : 3 * h ≤ 1),
        measure_radialBand (by linarith : 0 ≤ 1 - m + h) le_rfl,
        show 2 * h - h = h by ring, show 3 * h - 2 * h = h by ring,
        show 1 - (1 - m + h) = m - h by ring]

private theorem measure_annuliSet {h m t β : ℝ} (hh : 0 < h) (hm : h < m)
    (hsep : 2 * h < 1 - m) (ht : 0 < t) (ht₁ : t < 1) :
    stdGauss 0 (annuliSet h m t β) = ENNReal.ofReal m := by
  have hArc (θ a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
      angMeas (dblArc θ a) = ENNReal.ofReal a := by
    calc
      _ = ENNReal.ofReal (mass (dblArc θ a)) :=
        (ENNReal.ofReal_toReal (measure_ne_top angMeas _)).symm
      _ = _ := by rw [mass_dblArc θ ha ha₁]
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht₁.le
  rw [stdGauss_eq_lintegral_slice (measurableSet_annuliSet h m t β),
    lintegral_annuliSlices hh hm hsep angMeas measure_empty,
    hArc 0 t ht.le ht₁.le, hArc β (1 - t) ht' (by linarith),
    angMeas_univ, one_mul, ← add_mul, ← ENNReal.ofReal_add ht.le ht',
    show t + (1 - t) = 1 by ring, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_add hh.le (sub_nonneg.mpr hm.le)]
  congr 1
  ring

private theorem asymmetry_annuliSet {h m t β d : ℝ} (hh : 0 < h) (hm : h < m)
    (hsep : 2 * h < 1 - m) (ht : 0 < t) (ht₁ : t < 1) (hd : 0 < d)
    (hsepArc : ∀ θ : ℝ, ENNReal.ofReal d ≤ angMeas (symmDiff (dblArc 0 t) (dblArc θ t)) +
      angMeas (symmDiff (dblArc β (1 - t)) (dblArc θ (1 - t)))) :
    d * h ≤ asymmetry (annuliSet h m t β) := by
  have hbound (θ : ℝ) : ENNReal.ofReal (d * h) ≤
      stdGauss 0 (symmDiff (annuliSet h m t β) (rot θ '' starSet (annuliSet h m t β))) := by
    let f (A : Set ℝ) := angMeas (symmDiff A (dblArc θ (mass A)))
    have hmassEmpty : mass ∅ = 0 := by simp [mass]
    have hArcEmpty : dblArc θ 0 = ∅ := by
      ext α
      simp [dblArc, not_lt.mpr (Real.arccos_nonneg _)]
    have hf : f ∅ = 0 := by simp [f, hmassEmpty, hArcEmpty]
    have hsum : ENNReal.ofReal d ≤ f (dblArc 0 t) + f (dblArc β (1 - t)) := by
      simpa only [f, mass_dblArc _ ht.le ht₁.le,
        mass_dblArc _ (sub_nonneg.mpr ht₁.le) (by linarith : 1 - t ≤ 1)] using hsepArc θ
    rw [stdGauss_symmDiff_rot_starSet (measurableSet_annuliSet h m t β) θ]
    change ENNReal.ofReal (d * h) ≤ ∫⁻ u, f (sliceSet (annuliSet h m t β) u) ∂baseMeas 0
    rw [lintegral_annuliSlices hh hm hsep f hf, ← add_mul, ENNReal.ofReal_mul hd.le]
    exact le_add_right (mul_le_mul_left hsum _)
  let : IsProbabilityMeasure (stdGauss 0) := by
    unfold stdGauss gaussianPlane
    infer_instance
  have hfin : (⨅ θ, stdGauss 0
      (symmDiff (annuliSet h m t β) (rot θ '' starSet (annuliSet h m t β)))) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (stdGauss 0) _) (iInf_le _ 0)
  simpa only [asymmetry, ENNReal.toReal_ofReal (mul_nonneg hd.le hh.le)] using
    ENNReal.toReal_mono hfin (le_iInf hbound)

private theorem angularGap_sameArc (κ θ a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    angularGap κ (dblArc θ a) (dblArc θ a) = 0 := by
  have hS := isSlice_ind_dblArc 0 a
  have hshift : (fun α => ind (dblArc 0 a) (α - θ)) = ind (dblArc θ a) := by
    funext α
    have hmem : α - θ ∈ dblArc 0 a ↔ α ∈ dblArc θ a := by simp [dblArc]
    by_cases h : α ∈ dblArc θ a
    · simp [ind, h, hmem.mpr h]
    · simp [ind, h, mt hmem.mp h]
  have h := Ikap_translate κ θ hS.meas hS.meas hS.periodic hS.periodic hS.integrable hS.integrable
  rw [hshift] at h
  simp only [angularGap, mass_dblArc θ ha ha₁, ← h, sub_self]

private theorem annuli_kernel_bound {ρ h δ : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hδ : 0 < δ)
    {u v : PlanarBase} (hu : u ∈ firstBand h) (hv : v ∈ secondBand h) :
    Real.exp (|kap ρ u v| * (δ * (1 - ρ ^ 2) / 2)) ≤ h ^ (-δ) := by
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have huq : h < tailProb u.1 := hu.1
  have hvq : 2 * h < tailProb v.1 := hv.1
  have hu' := Real.log_le_log hh huq.le
  have hv' := Real.log_le_log hh (by linarith only [hh, hvq] : h ≤ tailProb v.1)
  rw [log_tailProb] at hu' hv'
  have huv : |u.1| * |v.1| ≤ -2 * Real.log h := by
    have hab := sq_nonneg (|u.1| - |v.1|)
    rw [sub_sq, sq_abs, sq_abs] at hab
    linarith only [hu', hv', hab]
  rw [Real.rpow_def_of_pos hh]
  apply Real.exp_le_exp.mpr
  rw [kap, abs_div, abs_of_pos hd, abs_mul, abs_mul]
  calc
    _ = (|ρ| * (|u.1| * |v.1|)) * (δ / 2) := by field_simp
    _ ≤ (-2 * Real.log h) * (δ / 2) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (by positivity) hρ.le).trans huv) (by positivity)
    _ = _ := by ring

private def annuliCoeff (ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2)⁻¹ * (3 : ℝ) ^ (ρ ^ 2 / (1 - ρ ^ 2)) *
    (3 : ℝ) ^ (ρ ^ 2 / (1 - ρ ^ 2)) * 2

private theorem weighted_annuli_cross {ρ h t β δ a : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hδ : 0 < δ) (ha : 0 < a)
    (hgap : ∀ κ : ℝ, |angularGap κ (dblArc 0 t) (dblArc β (1 - t))| ≤
      2 * a * Real.exp (|κ| * (δ * (1 - ρ ^ 2) / 2)))
    {u v : PlanarBase} (hu : u ∈ firstBand h) (hv : v ∈ secondBand h) :
    |wRho ρ u v * angularGap (kap ρ u v) (dblArc 0 t) (dblArc β (1 - t))| ≤
      annuliCoeff ρ * a * h ^ (2 * (ρ ^ 2 / (1 - ρ ^ 2)) - δ) := by
  let d := 1 - ρ ^ 2
  have hd : 0 < d := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  let ν := ρ ^ 2 / d
  have hν : 0 ≤ ν := div_nonneg (sq_nonneg _) hd.le
  have hq : tailProb u.1 < 2 * h := hu.2
  have hq' : tailProb v.1 < 3 * h := hv.2
  have hweight : wRho ρ u v ≤ d⁻¹ * ((3 * h) ^ ν * (3 * h) ^ ν) := by
    rw [wRho_planar]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.rpow_le_rpow (tailProb_pos _).le (by linarith : tailProb u.1 ≤ 3 * h) hν)
        (Real.rpow_le_rpow (tailProb_pos _).le hq'.le hν)
        (Real.rpow_nonneg (tailProb_pos _).le _) (by positivity)) (inv_nonneg.mpr hd.le)
  rw [abs_mul, abs_of_pos (wRho_pos hρ u v)]
  calc
    _ ≤ (d⁻¹ * ((3 * h) ^ ν * (3 * h) ^ ν)) * (2 * a * h ^ (-δ)) :=
      mul_le_mul hweight ((hgap _).trans
        (mul_le_mul_of_nonneg_left (annuli_kernel_bound hρ hh hδ hu hv) (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = annuliCoeff ρ * a * h ^ (2 * ν - δ) := by
      rw [show 2 * ν - δ = ν + ν + -δ by ring, Real.rpow_add hh, Real.rpow_add hh,
        Real.mul_rpow (by norm_num) hh.le]
      change _ = d⁻¹ * (3 : ℝ) ^ ν * (3 : ℝ) ^ ν * 2 * a * _
      ring

private theorem weighted_annuliSlices_le {ρ h m t β δ a : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hδ : 0 < δ) (ha : 0 < a) (hsep : 2 * h < 1 - m)
    (ht : 0 < t) (ht₁ : t < 1)
    (hgap : ∀ κ : ℝ, |angularGap κ (dblArc 0 t) (dblArc β (1 - t))| ≤
      2 * a * Real.exp (|κ| * (δ * (1 - ρ ^ 2) / 2)))
    {u v : PlanarBase} (hu : 0 < u.1) (hv : 0 < v.1) :
    let M := annuliCoeff ρ * a * h ^ (2 * (ρ ^ 2 / (1 - ρ ^ 2)) - δ)
    ‖wRho ρ u v * angularGap (kap ρ u v) (sliceSet (annuliSet h m t β) u)
        (sliceSet (annuliSet h m t β) v)‖ ≤
      M * (firstBand h).indicator (fun _ => 1) u * (secondBand h).indicator (fun _ => 1) v +
      M * (secondBand h).indicator (fun _ => 1) u * (firstBand h).indicator (fun _ => 1) v := by
  let A (x : PlanarBase) := sliceSet (annuliSet h m t β) x
  have hA (x : PlanarBase) : MeasurableSet (A x) :=
    measurableSet_sliceSet (measurableSet_annuliSet h m t β) x
  have hzero {x y : PlanarBase} (hx : 0 < x.1) (hi : x ∉ firstBand h) (ho : x ∉ secondBand h) :
      angularGap (kap ρ x y) (A x) (A y) = 0 := by
    change angularGap (kap ρ x y) (sliceSet (annuliSet h m t β) x) (A y) = 0
    rw [sliceSet_annuliSet hh hsep hx, ite_eq_right hi, ite_eq_right ho]
    by_cases hfull : x ∈ coreBand h m
    · rw [ite_eq_left hfull, angularGap_univ _ (hA y)]
    · rw [ite_eq_right hfull, angularGap_empty _ (hA y)]
  have hinner {x : PlanarBase} (hx : 0 < x.1) (hi : x ∈ firstBand h) :
      A x = dblArc 0 t := by
    change sliceSet (annuliSet h m t β) x = _
    rw [sliceSet_annuliSet hh hsep hx, ite_eq_left hi]
  have houter {x : PlanarBase} (hx : 0 < x.1) (hi : x ∉ firstBand h) (ho : x ∈ secondBand h) :
      A x = dblArc β (1 - t) := by
    change sliceSet (annuliSet h m t β) x = _
    rw [sliceSet_annuliSet hh hsep hx, ite_eq_right hi, ite_eq_left ho]
  have hswap : wRho ρ u v * angularGap (kap ρ u v) (A u) (A v) =
      wRho ρ v u * angularGap (kap ρ v u) (A v) (A u) := by
    have hw : wRho ρ u v = wRho ρ v u := by
      rw [wRho_planar ρ u v, wRho_planar ρ v u, mul_comm (tailProb u.1 ^ _) (tailProb v.1 ^ _)]
    have hk : kap ρ u v = kap ρ v u := by unfold kap; ring
    rw [hw, hk, angularGap_comm _ (hA u) (hA v)]
  have hIO : Disjoint (firstBand h) (secondBand h) := disjoint_radialBands le_rfl
  dsimp only
  change |wRho ρ u v * angularGap (kap ρ u v) (A u) (A v)| ≤ _
  by_cases huAB : u ∈ firstBand h ∨ u ∈ secondBand h
  · by_cases hvAB : v ∈ firstBand h ∨ v ∈ secondBand h
    · rcases huAB with hui | huo
      · have huo := Set.disjoint_left.mp hIO hui
        rcases hvAB with hvi | hvo
        · have hvo := Set.disjoint_left.mp hIO hvi
          rw [hinner hu hui, hinner hv hvi, angularGap_sameArc _ _ _ ht.le ht₁.le]
          simp [huo, hvo]
        · have hvi := Set.disjoint_left.mp hIO.symm hvo
          rw [hinner hu hui, houter hv hvi hvo]
          simpa [hui, huo, hvi, hvo] using weighted_annuli_cross hρ hh hδ ha hgap hui hvo
      · have hui := Set.disjoint_left.mp hIO.symm huo
        rcases hvAB with hvi | hvo
        · have hvo := Set.disjoint_left.mp hIO hvi
          rw [hswap, hinner hv hvi, houter hu hui huo]
          simpa [hui, huo, hvi, hvo] using weighted_annuli_cross hρ hh hδ ha hgap hvi huo
        · have hvi := Set.disjoint_left.mp hIO.symm hvo
          rw [houter hu hui huo, houter hv hvi hvo,
            angularGap_sameArc _ _ _ (sub_nonneg.mpr ht₁.le) (by linarith : 1 - t ≤ 1)]
          simp [hui, hvi]
    · have hvi : v ∉ firstBand h := fun hi => hvAB (Or.inl hi)
      have hvo : v ∉ secondBand h := fun ho => hvAB (Or.inr ho)
      rw [hswap, hzero hv hvi hvo]
      simp [hvi, hvo]
  · have hui : u ∉ firstBand h := fun hi => huAB (Or.inl hi)
    have huo : u ∉ secondBand h := fun ho => huAB (Or.inr ho)
    rw [hzero hu hui huo]
    simp [hui, huo]

private theorem deficit_annuliSet {ρ h m t β δ a : ℝ} (hρ : |ρ| < 1)
    (hh : 0 < h) (hm : h < m) (hsep : 2 * h < 1 - m) (hδ : 0 < δ) (ha : 0 < a)
    (ht : 0 < t) (ht₁ : t < 1)
    (hgap : ∀ κ : ℝ, |angularGap κ (dblArc 0 t) (dblArc β (1 - t))| ≤
      2 * a * Real.exp (|κ| * (δ * (1 - ρ ^ 2) / 2))) :
    |deficit ρ (annuliSet h m t β)| ≤
      (2 * annuliCoeff ρ * a) * h ^ (2 / (1 - ρ ^ 2) - δ) := by
  let M := annuliCoeff ρ * a * h ^ (2 * (ρ ^ 2 / (1 - ρ ^ 2)) - δ)
  let F (u v : PlanarBase) := wRho ρ u v *
    angularGap (kap ρ u v) (sliceSet (annuliSet h m t β) u) (sliceSet (annuliSet h m t β) v)
  have hF : ∀ᵐ u ∂baseMeas 0, ∀ᵐ v ∂baseMeas 0, ‖F u v‖ ≤
      M * (firstBand h).indicator (fun _ => 1) u * (secondBand h).indicator (fun _ => 1) v +
      M * (secondBand h).indicator (fun _ => 1) u * (firstBand h).indicator (fun _ => 1) v := by
    filter_upwards [ae_baseMeas_pos 0] with u hu
    filter_upwards [ae_baseMeas_pos 0] with v hv
    exact weighted_annuliSlices_le hρ hh hδ ha hsep ht ht₁ hgap hu hv
  have hi : (baseMeas 0).real (firstBand h) = h := by
    rw [Measure.real, measure_radialBand hh.le (by linarith : 2 * h ≤ 1),
      show 2 * h - h = h by ring, ENNReal.toReal_ofReal hh.le]
  have ho : (baseMeas 0).real (secondBand h) = h := by
    rw [Measure.real, measure_radialBand (by linarith : 0 ≤ 2 * h) (by linarith : 3 * h ≤ 1),
      show 3 * h - 2 * h = h by ring, ENNReal.toReal_ofReal hh.le]
  have hint := integral_le_cross (measurableSet_radialBand h (2 * h))
    (measurableSet_radialBand (2 * h) (3 * h)) hF
  have hneg := integral_le_cross (μ := baseMeas 0) (F := fun u v => -F u v) (M := M)
    (measurableSet_radialBand h (2 * h)) (measurableSet_radialBand (2 * h) (3 * h))
    (by simpa only [norm_neg] using hF)
  simp only [integral_neg] at hneg
  rw [hi, ho] at hint hneg
  rw [deficit_eq_integral (measurableSet_annuliSet h m t β)
    (antipodalSymm_annuliSet h m t β) hρ]
  have hd : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have he : 2 / (1 - ρ ^ 2) - δ = 2 + (2 * (ρ ^ 2 / (1 - ρ ^ 2)) - δ) := by
    field_simp
    ring
  calc
    _ ≤ 2 * M * (h * h) := abs_le.mpr ⟨neg_le.mp hneg, hint⟩
    _ = _ := by
      rw [he, Real.rpow_add hh, Real.rpow_two]
      dsimp only [M]
      ring

/-- The two annuli exclude every positive power below the tail exponent. -/
theorem annuli_sharp_all {ρ m p : ℝ} (hρ1 : |ρ| < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (hp : 0 < p) (hpt : p < 2 / (1 - ρ ^ 2)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E := by
  rintro ⟨c, hc, hlower⟩
  let δ := (2 / (1 - ρ ^ 2) - p) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hpt)
  have hdρ : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ1)
  obtain ⟨t, β, d, ht, ht₁, hd, hsepArc, hgap⟩ :=
    annuli_angular (show 0 < δ * (1 - ρ ^ 2) / 2 by positivity)
  have hC : 0 < 2 * annuliCoeff ρ := by
    unfold annuliCoeff
    positivity
  let a := (c * d ^ p) / (2 * annuliCoeff ρ)
  have ha : 0 < a := div_pos (mul_pos hc (Real.rpow_pos_of_pos hd _)) hC
  let h := min (min m ((1 - m) / 2)) (a ^ δ⁻¹) / 2
  have hmin : 0 < min (min m ((1 - m) / 2)) (a ^ δ⁻¹) :=
    lt_min (lt_min hm0 (by linarith)) (Real.rpow_pos_of_pos ha _)
  have hh : 0 < h := half_pos hmin
  have hhmin : h < min (min m ((1 - m) / 2)) (a ^ δ⁻¹) := half_lt_self_iff.mpr hmin
  obtain ⟨hmb, hcut⟩ := lt_min_iff.mp hhmin
  obtain ⟨hm, hm'⟩ := lt_min_iff.mp hmb
  have hsep : 2 * h < 1 - m := by linarith only [hm']
  have hsmall : h ^ δ < a := by
    calc
      _ < (a ^ δ⁻¹) ^ δ := Real.rpow_lt_rpow hh.le hcut hδ
      _ = a := Real.rpow_inv_rpow ha.le hδ.ne'
  have hratio : 2 * annuliCoeff ρ * h ^ δ < c * d ^ p := by
    rw [mul_comm (2 * annuliCoeff ρ)]
    exact (lt_div_iff₀ hC).mp hsmall
  have hstrict : (2 * annuliCoeff ρ) * h ^ (2 / (1 - ρ ^ 2) - δ) < c * (d * h) ^ p := by
    calc
      _ = (2 * annuliCoeff ρ * h ^ δ) * h ^ p := by
        rw [show 2 / (1 - ρ ^ 2) - δ = δ + p by dsimp [δ]; ring,
          Real.rpow_add hh, ← mul_assoc (2 * annuliCoeff ρ) (h ^ δ) (h ^ p)]
      _ < (c * d ^ p) * h ^ p := mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hh _)
      _ = _ := by rw [Real.mul_rpow hd.le hh.le, mul_assoc]
  have hA := asymmetry_annuliSet hh hm hsep ht ht₁ hd hsepArc
  have hD := deficit_annuliSet hρ1 hh hm hsep hδ zero_lt_one ht ht₁
    (t := t) (β := β) (by simpa only [mul_one] using hgap)
  rw [mul_one] at hD
  have hL := hlower _ (measurableSet_annuliSet h m t β) (antipodalSymm_annuliSet h m t β)
    (measure_annuliSet hh hm hsep ht ht₁)
  exact hstrict.not_ge ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hd.le hh.le) hA hp.le) hc.le).trans (hL.trans ((le_abs_self _).trans hD)))

/-- Theorem 1.4(ii) in the large-correlation regime. -/
theorem annuli_sharp {ρ m p : ℝ} (hlarge : 1 / Real.sqrt 2 < |ρ|) (hρ1 : |ρ| < 1)
    (hm0 : 0 < m) (hm1 : m < 1) (hp : 0 < p) (hpt : p < 2 / (1 - ρ ^ 2)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E := by
  have hρ : |ρ| ∈ Ioo (1 / Real.sqrt 2) 1 := ⟨hlarge, hρ1⟩
  exact annuli_sharp_all hρ.2 hm0 hm1 hp hpt

/-- Comparison with the unrotated rearrangement. Only the second annulus
can differ, on a set of angles of measure at most twice the missing mass. -/
private theorem asymmetry_annuliSet_le {h m t β : ℝ} (hh : 0 < h) (hm : h < m)
    (hsep : 2 * h < 1 - m) (ht : 0 < t) (ht₁ : t < 1) :
    asymmetry (annuliSet h m t β) ≤ 2 * t * h := by
  let f (A : Set ℝ) := angMeas (symmDiff A (dblArc 0 (mass A)))
  have hb (A : Set ℝ) (hA : MeasurableSet A) :
      f A ≤ ENNReal.ofReal (2 * min (mass A) (1 - mass A)) := by
    have hc := ENNReal.ofReal_le_ofReal (mass_symmDiff_dblArc_le hA 0)
    unfold mass at hc
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hc
    exact hc
  have he : f ∅ = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa [mass, min_def] using hb ∅ MeasurableSet.empty
  have hu : f univ = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa [mass, min_def] using hb univ MeasurableSet.univ
  have hA : f (dblArc 0 t) = 0 := by
    simp [f, mass_dblArc 0 ht.le ht₁.le]
  have hB : f (dblArc β (1 - t)) ≤ ENNReal.ofReal (2 * t) := by
    refine (hb _ (measurableSet_dblArc _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mass_dblArc _ (by linarith : 0 ≤ 1 - t) (by linarith)]
    linarith [min_le_right (1 - t) (1 - (1 - t))]
  have hbound : stdGauss 0 (symmDiff (annuliSet h m t β)
      (rot 0 '' starSet (annuliSet h m t β))) ≤ ENNReal.ofReal (2 * t * h) := by
    rw [stdGauss_symmDiff_rot_starSet (measurableSet_annuliSet h m t β) 0]
    change (∫⁻ u, f (sliceSet (annuliSet h m t β) u) ∂baseMeas 0) ≤ _
    rw [lintegral_annuliSlices hh hm hsep f he, hA, hu, zero_mul, zero_mul, zero_add,
      add_zero, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left hB _
  unfold asymmetry
  rw [← ENNReal.toReal_ofReal (show 0 ≤ 2 * t * h by positivity)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  exact le_trans (iInf_le _ (0 : ℝ)) hbound

/-- The two estimates of Lemma 6.2, equation (6.5), with the exact asymmetry.
The construction is valid for both signs. No perimeter assertion is needed here. -/
theorem exists_family_log_annuli {ρ : ℝ} (hρ : |ρ| < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 0 < m → m < 1 →
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∃ E : Set (Space 0), MeasurableSet E ∧ AntipodalSymm (charFn E) ∧
        stdGauss 0 E = ENNReal.ofReal m ∧ asymmetry E = 2 * h / Real.log (1 / h) ∧
        |deficit ρ E| ≤ C * h ^ (2 / (1 - ρ ^ 2)) / Real.log (1 / h) ^ 2 := by
  let d := 1 - ρ ^ 2
  have hd : 0 < d := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hc : 0 < annuliCoeff ρ := by
    change 0 < 1 - ρ ^ 2 at hd
    unfold annuliCoeff
    positivity
  refine ⟨2 * annuliCoeff ρ * Real.exp (4 * π / d), by positivity, ?_⟩
  intro m hm0 hm1
  refine ⟨min (min m ((1 - m) / 2)) (Real.exp (-4)), lt_min (lt_min hm0 (by linarith)) (Real.exp_pos _), ?_⟩
  intro h hh hcut
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hcut
  obtain ⟨hm,hm'⟩ := lt_min_iff.mp hc₁
  have hsep : 2 * h < 1 - m := by linarith
  let L := Real.log (1 / h)
  have hlog : L = -Real.log h := by simp [L, one_div]
  have hL : 4 < L := by
    have ha := Real.log_lt_log hh hc₂
    rw [Real.log_exp] at ha
    linarith
  have hL0 : 0 < L := by linarith
  let t := 1 / L
  have ht : 0 < t := by unfold t; positivity
  have htq : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL.le
  have ht₁ : t < 1 := by linarith
  let β := π * t
  refine ⟨annuliSet h m t β, measurableSet_annuliSet _ _ _ _, antipodalSymm_annuliSet _ _ _ _,
    measure_annuliSet hh hm hsep ht ht₁, ?_, ?_⟩
  · rw [show 2 * h / Real.log (1 / h) = 2 * t * h by change 2 * h / L = _; unfold t; ring]
    exact le_antisymm (asymmetry_annuliSet_le hh hm hsep ht ht₁)
      (asymmetry_annuliSet hh hm hsep ht ht₁ (by positivity) (annuli_separation ht htq))
  · let δ := 4 * π * t / d
    have hδ : 0 < δ := by unfold δ; positivity
    have he : δ * (1 - ρ ^ 2) / 2 = 2 * π * t := by
      change 4 * π * t / d * d / 2 = _
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    have hpow : h ^ (-δ) = Real.exp (4 * π / d) := by
      rw [Real.rpow_def_of_pos hh, show Real.log h = -L by linarith only [hlog]]
      congr 1
      unfold δ t
      field_simp
    refine (deficit_annuliSet hρ hh hm hsep hδ (sq_pos_of_pos ht) ht ht₁
      (β := β) (by rw [he]; exact annuli_gap ht ht₁)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hh, hpow]
    change 2 * annuliCoeff ρ * (1 / L) ^ 2 * _ = _ / L ^ 2
    ring

end NoiseStability
