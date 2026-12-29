import NoiseStability.Imports

/-!
# The interpolation inequality in the proof of Theorem 1.4

Manuscript, Section 5.2: with `g(q) = min{q, 1-q}`, `X = ∫ g a`, `Y = ∫ g a³`, for every
`ℓ > 0`, Hölder on `{g ≤ ℓ}` and `a ≤ g a / ℓ` on `{g > ℓ}` give
`∫ a ≤ Y^{1/3} (4√ℓ)^{2/3} + X/ℓ`; the choice `ℓ = X^{3/4} Y^{-1/4}` gives the claim.
If `X Y = 0` then `a = 0` almost everywhere.
-/

open Set Real MeasureTheory

namespace NoiseStability

private def edgeWeight (q : ℝ) : ℝ := min q (1 - q)

private theorem edgeWeight_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) : 0 < edgeWeight q :=
  lt_min hq.1 (sub_pos.mpr hq.2)

private theorem measurable_edgeWeight : Measurable edgeWeight :=
  measurable_id.min (measurable_const.sub measurable_id)

private def edgeRegion (ℓ : ℝ) : Set ℝ := Ioo 0 1 ∩ {q | edgeWeight q ≤ ℓ}

private theorem measurableSet_edgeRegion (ℓ : ℝ) : MeasurableSet (edgeRegion ℓ) :=
  measurableSet_Ioo.inter (measurableSet_le measurable_edgeWeight measurable_const)

private theorem integral_inverse_edgeWeight_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IntegrableOn (fun q => edgeWeight q ^ (-1 / 2 : ℝ)) (edgeRegion ℓ) ∧
      (∫ q in edgeRegion ℓ, edgeWeight q ^ (-1 / 2 : ℝ)) ≤ 4 * ℓ ^ (1 / 2 : ℝ) := by
  let left := (Ioc 0 ℓ).indicator (fun q => q ^ (-1 / 2 : ℝ))
  let right := (Ico (1 - ℓ) 1).indicator (fun q => (1 - q) ^ (-1 / 2 : ℝ))
  have hl : IntervalIntegrable (fun q : ℝ => q ^ (-1 / 2 : ℝ)) volume 0 ℓ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hr : IntervalIntegrable (fun q : ℝ => (1 - q) ^ (-1 / 2 : ℝ)) volume (1 - ℓ) 1 := by
    simpa only [sub_zero] using (hl.comp_sub_left 1).symm
  have hrle : 1 - ℓ ≤ 1 := by linarith
  have hlInt : Integrable left volume := hl.1.integrable_indicator measurableSet_Ioc
  have hrInt : Integrable right volume :=
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hrle).1 hr).integrable_indicator measurableSet_Ico
  have hl0 (q : ℝ) : 0 ≤ left q :=
    indicator_nonneg (s := Ioc 0 ℓ) (fun _ hq => rpow_nonneg hq.1.le _) q
  have hr0 (q : ℝ) : 0 ≤ right q :=
    indicator_nonneg (s := Ico (1 - ℓ) 1) (fun _ hq => rpow_nonneg (sub_nonneg.mpr hq.2.le) _) q
  -- The two endpoint intervals cover the region where the weight is at most ℓ.
  have hbound (q : ℝ) (hq : q ∈ edgeRegion ℓ) :
      edgeWeight q ^ (-1 / 2 : ℝ) ≤ left q + right q := by
    have hg : edgeWeight q ≤ ℓ := hq.2
    rcases le_total q (1 - q) with h | h
    · have hqL : q ∈ Ioc 0 ℓ := ⟨hq.1.1, by simpa only [edgeWeight, min_eq_left h] using hg⟩
      rw [edgeWeight, min_eq_left h, show left q = q ^ (-1 / 2 : ℝ) from indicator_of_mem hqL _]
      exact le_add_of_nonneg_right (hr0 q)
    · have hqR : q ∈ Ico (1 - ℓ) 1 := by
        rw [edgeWeight, min_eq_right h] at hg
        exact ⟨by linarith, hq.1.2⟩
      rw [edgeWeight, min_eq_right h,
        show right q = (1 - q) ^ (-1 / 2 : ℝ) from indicator_of_mem hqR _]
      exact le_add_of_nonneg_left (hl0 q)
  have hsum : Integrable (fun q => left q + right q) volume := hlInt.add hrInt
  have hs := measurableSet_edgeRegion ℓ
  have hwInt : IntegrableOn (fun q => edgeWeight q ^ (-1 / 2 : ℝ)) (edgeRegion ℓ) := by
    refine hsum.integrableOn.mono' (measurable_edgeWeight.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with q hq
    rw [Real.norm_of_nonneg (rpow_nonneg (edgeWeight_pos hq.1).le _)]
    exact hbound q hq
  have hlValue : (∫ q in Ioc 0 ℓ, q ^ (-1 / 2 : ℝ)) = 2 * ℓ ^ (1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hℓ.le, integral_rpow (Or.inl (by norm_num)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      sub_zero]
    ring
  have hrValue : (∫ q in Ico (1 - ℓ) 1, (1 - q) ^ (-1 / 2 : ℝ)) = 2 * ℓ ^ (1 / 2 : ℝ) := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrle,
      intervalIntegral.integral_comp_sub_left (fun q : ℝ => q ^ (-1 / 2 : ℝ)) 1,
      sub_self, sub_sub_cancel, intervalIntegral.integral_of_le hℓ.le, hlValue]
  refine ⟨hwInt, ?_⟩
  calc
    _ ≤ ∫ q in edgeRegion ℓ, left q + right q :=
      setIntegral_mono_on hwInt hsum.integrableOn hs hbound
    _ ≤ ∫ q, left q + right q :=
      setIntegral_le_integral hsum (ae_of_all _ fun q => add_nonneg (hl0 q) (hr0 q))
    _ = _ := by
      rw [integral_add hlInt hrInt]
      dsimp only [left, right]
      rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ico, hlValue, hrValue]
      ring

private theorem memLp_of_integrable_rpow_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hf : Measurable f) (hf0 : 0 ≤ᵐ[μ] f) (hp : 0 < p)
    (hi : Integrable (fun q => f q ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hp.le]
  refine hi.congr ?_
  filter_upwards [hf0] with q hq
  rw [Real.norm_of_nonneg hq]

private theorem integral_edgeRegion_le {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ q, 0 ≤ a q)
    (hY : IntegrableOn (fun q => edgeWeight q * a q ^ 3) (Ioo (0 : ℝ) 1))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ q in edgeRegion ℓ, a q) ≤
      (∫ q in Ioo (0 : ℝ) 1, edgeWeight q * a q ^ 3) ^ (1 / 3 : ℝ) *
        (4 * ℓ ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  let s := edgeRegion ℓ
  let f := fun q => edgeWeight q ^ (1 / 3 : ℝ) * a q
  let b := fun q => edgeWeight q ^ (-1 / 3 : ℝ)
  have hs := measurableSet_edgeRegion ℓ
  have hsub : s ⊆ Ioo (0 : ℝ) 1 := inter_subset_left
  have hf0 : 0 ≤ᵐ[volume.restrict s] f := (ae_restrict_mem hs).mono fun q hq =>
    mul_nonneg (rpow_nonneg (edgeWeight_pos hq.1).le _) (h0 q)
  have hb0 : 0 ≤ᵐ[volume.restrict s] b := (ae_restrict_mem hs).mono fun _ hq =>
    rpow_nonneg (edgeWeight_pos hq.1).le _
  have hprod : EqOn (fun q => f q * b q) a s := by
    intro q hq
    dsimp only [f, b]
    rw [mul_right_comm, ← rpow_add (edgeWeight_pos hq.1),
      show (1 / 3 : ℝ) + -1 / 3 = 0 by norm_num, rpow_zero, one_mul]
  have hfPow : EqOn (fun q => f q ^ (3 : ℝ)) (fun q => edgeWeight q * a q ^ 3) s := by
    intro q hq
    have hg := (edgeWeight_pos hq.1).le
    dsimp only [f]
    rw [mul_rpow (rpow_nonneg hg _) (h0 q), ← rpow_mul hg,
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, rpow_one, rpow_ofNat]
  have hbPow : EqOn (fun q => b q ^ (3 / 2 : ℝ)) (fun q => edgeWeight q ^ (-1 / 2 : ℝ)) s := by
    intro q hq
    dsimp only [b]
    rw [← rpow_mul (edgeWeight_pos hq.1).le, show (-1 / 3 : ℝ) * (3 / 2) = -1 / 2 by norm_num]
  obtain ⟨hbInt, hbBound⟩ := integral_inverse_edgeWeight_le hℓ
  have hfLp : MemLp f (ENNReal.ofReal 3) (volume.restrict s) :=
    memLp_of_integrable_rpow_nonneg ((measurable_edgeWeight.pow_const _).mul ha) hf0
      (by norm_num) ((hY.mono_set hsub).congr_fun hfPow.symm hs)
  have hbLp : MemLp b (ENNReal.ofReal (3 / 2)) (volume.restrict s) :=
    memLp_of_integrable_rpow_nonneg (measurable_edgeWeight.pow_const _) hb0
      (by norm_num) (hbInt.congr_fun hbPow.symm hs)
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.2 (by norm_num)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 hb0 hfLp hbLp
  rw [setIntegral_congr_fun hs hprod, setIntegral_congr_fun hs hfPow,
    setIntegral_congr_fun hs hbPow, show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at hholder
  have hY0 (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) : 0 ≤ edgeWeight q * a q ^ 3 :=
    mul_nonneg (edgeWeight_pos hq).le (pow_nonneg (h0 q) _)
  have hYae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun q => edgeWeight q * a q ^ 3) :=
    (ae_restrict_mem measurableSet_Ioo).mono hY0
  have hYmono := setIntegral_mono_set hY hYae (ae_of_all _ fun _ hq => hsub hq)
  have hYs := setIntegral_nonneg (μ := volume) hs (fun q hq => hY0 q (hsub hq))
  have hbS := setIntegral_nonneg (μ := volume) hs
    (fun _ hq => rpow_nonneg (edgeWeight_pos hq.1).le (-1 / 2 : ℝ))
  exact hholder.trans (mul_le_mul (rpow_le_rpow hYs hYmono (by norm_num))
    (rpow_le_rpow hbS hbBound (by norm_num)) (rpow_nonneg hbS _)
    (rpow_nonneg (integral_nonneg_of_ae hYae) _))

private theorem integral_le_threshold {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ q, 0 ≤ a q)
    (haInt : IntegrableOn a (Ioo (0 : ℝ) 1))
    (hX : IntegrableOn (fun q => edgeWeight q * a q) (Ioo (0 : ℝ) 1))
    (hY : IntegrableOn (fun q => edgeWeight q * a q ^ 3) (Ioo (0 : ℝ) 1))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ q in Ioo (0 : ℝ) 1, a q) ≤
      (∫ q in Ioo (0 : ℝ) 1, edgeWeight q * a q ^ 3) ^ (1 / 3 : ℝ) *
        (4 * ℓ ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) +
        (∫ q in Ioo (0 : ℝ) 1, edgeWeight q * a q) / ℓ := by
  let s := Ioo (0 : ℝ) 1
  let far := s \ edgeRegion ℓ
  have hnear : edgeRegion ℓ ⊆ s := inter_subset_left
  have hfar : far ⊆ s := sdiff_subset
  have hfarMeas : MeasurableSet far := measurableSet_Ioo.diff (measurableSet_edgeRegion ℓ)
  have hX0 : 0 ≤ᵐ[volume.restrict s] (fun q => edgeWeight q * a q) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun q hq => mul_nonneg (edgeWeight_pos hq).le (h0 q)
  have hfarBound : (∫ q in far, a q) ≤ (∫ q in s, edgeWeight q * a q) / ℓ := by
    calc
      _ ≤ ∫ q in far, edgeWeight q * a q / ℓ := by
        refine setIntegral_mono_on (haInt.mono_set hfar) ((hX.mono_set hfar).div_const ℓ)
          hfarMeas ?_
        intro q hq
        have hgℓ : ℓ ≤ edgeWeight q := (lt_of_not_ge (fun h => hq.2 ⟨hq.1, h⟩)).le
        apply (le_div_iff₀ hℓ).2
        rw [mul_comm (a q) ℓ]
        exact mul_le_mul_of_nonneg_right hgℓ (h0 q)
      _ = (∫ q in far, edgeWeight q * a q) / ℓ := integral_div ℓ _
      _ ≤ _ := div_le_div_of_nonneg_right
        (setIntegral_mono_set hX hX0 (ae_of_all _ fun _ hq => hfar hq)) hℓ.le
  have hsplit : (∫ q in s, a q) = (∫ q in edgeRegion ℓ, a q) + ∫ q in far, a q := by
    rw [← setIntegral_union Set.disjoint_sdiff_right hfarMeas
      (haInt.mono_set hnear) (haInt.mono_set hfar), Set.union_sdiff_cancel hnear]
  rw [hsplit]
  exact add_le_add (integral_edgeRegion_le ha h0 hY hℓ) hfarBound

theorem integral_le_interpolation (a : ℝ → ℝ) (ha : Measurable a)
    (h0 : ∀ q, 0 ≤ a q) (h1 : ∀ q, a q ≤ 1) :
    ∫ q in Ioo (0 : ℝ) 1, a q ≤
      (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) *
        ((∫ q in Ioo (0 : ℝ) 1, min q (1 - q) * a q) *
          (∫ q in Ioo (0 : ℝ) 1, min q (1 - q) * a q ^ 3)) ^ (1 / 4 : ℝ) := by
  let s := Ioo (0 : ℝ) 1
  let X := ∫ q in s, edgeWeight q * a q
  let Y := ∫ q in s, edgeWeight q * a q ^ 3
  change (∫ q in s, a q) ≤ (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) * (X * Y) ^ (1 / 4 : ℝ)
  have hsfin : volume s < ⊤ := by simp [s, Real.volume_Ioo]
  have hs : ∀ᵐ q ∂volume.restrict s, q ∈ s := ae_restrict_mem measurableSet_Ioo
  have haInt : IntegrableOn a s := IntegrableOn.of_bound hsfin ha.aestronglyMeasurable 1
    (ae_of_all _ fun q => by simpa only [Real.norm_of_nonneg (h0 q)] using h1 q)
  have hmoment0 (n : ℕ) (q : ℝ) (hq : q ∈ s) : 0 ≤ edgeWeight q * a q ^ n :=
    mul_nonneg (edgeWeight_pos hq).le (pow_nonneg (h0 q) _)
  have hmomentInt (n : ℕ) : IntegrableOn (fun q => edgeWeight q * a q ^ n) s := by
    refine IntegrableOn.of_bound hsfin (measurable_edgeWeight.mul (ha.pow_const n)).aestronglyMeasurable
      1 ?_
    filter_upwards [hs] with q hq
    have hg : edgeWeight q ≤ 1 := (min_le_left q (1 - q)).trans hq.2.le
    rw [Real.norm_of_nonneg (hmoment0 n q hq)]
    exact (mul_le_of_le_one_right (edgeWeight_pos hq).le (pow_le_one₀ (h0 q) (h1 q))).trans hg
  have hX0 : 0 ≤ X := setIntegral_nonneg measurableSet_Ioo fun q hq =>
    mul_nonneg (edgeWeight_pos hq).le (h0 q)
  have hY0 : 0 ≤ Y := setIntegral_nonneg measurableSet_Ioo (hmoment0 3)
  by_cases hA : (∫ q in s, a q) ≤ 0
  · exact hA.trans (by positivity)
  have hApos : 0 < ∫ q in s, a q := lt_of_not_ge hA
  have hmomentPos (n : ℕ) : 0 < ∫ q in s, edgeWeight q * a q ^ n := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (hs.mono (hmoment0 n)) (hmomentInt n)).2
    refine ((setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ h0) haInt).1 hApos).trans_le
      (measure_mono ?_)
    intro q hq
    exact ⟨mul_ne_zero (edgeWeight_pos hq.2).ne' (pow_ne_zero _ hq.1), hq.2⟩
  have hX : 0 < X := by simpa only [X, pow_one] using hmomentPos 1
  have hY : 0 < Y := hmomentPos 3
  let P := (X * Y) ^ (1 / 4 : ℝ)
  have hP : 0 < P := rpow_pos_of_pos (mul_pos hX hY) _
  let ℓ := X / P
  have hℓ : 0 < ℓ := div_pos hX hP
  -- With this threshold, X / ℓ = P and Y * ℓ = P³.
  have hPpow : P ^ (4 : ℕ) = X * Y := by
    change ((X * Y) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = X * Y
    rw [← rpow_ofNat _ 4, ← rpow_mul (mul_nonneg hX0 hY0),
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, rpow_one]
  have hXℓ : X / ℓ = P := by
    change X / (X / P) = P
    field_simp [hX.ne', hP.ne']
  have hYℓ : Y * ℓ = P ^ 3 := by
    change Y * (X / P) = P ^ 3
    rw [← mul_div_assoc, div_eq_iff hP.ne', mul_comm Y X, ← hPpow]
    ring
  have hbalance : Y ^ (1 / 3 : ℝ) * (4 * ℓ ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
      (4 : ℝ) ^ (2 / 3 : ℝ) * P := by
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (rpow_nonneg hℓ.le _), ← rpow_mul hℓ.le,
      show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num, mul_left_comm (Y ^ (1 / 3 : ℝ)),
      ← mul_rpow hY.le hℓ.le, hYℓ, ← rpow_ofNat _ 3, ← rpow_mul hP.le,
      show (3 : ℝ) * (1 / 3) = 1 by norm_num, rpow_one]
  have hXInt : IntegrableOn (fun q => edgeWeight q * a q) s := by
    simpa only [pow_one] using hmomentInt 1
  have hbound : (∫ q in s, a q) ≤ Y ^ (1 / 3 : ℝ) * (4 * ℓ ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) + X / ℓ :=
    integral_le_threshold ha h0 haInt hXInt (hmomentInt 3) hℓ
  rw [hbalance, hXℓ] at hbound
  calc
    _ ≤ (4 : ℝ) ^ (2 / 3 : ℝ) * P + P := hbound
    _ = (1 + (4 : ℝ) ^ (2 / 3 : ℝ)) * P := by ring

end NoiseStability
