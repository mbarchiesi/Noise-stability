import NoiseStability.Angular.StarDefs

/-!
# Properties of the angular rearrangement

Key facts. With `L(t) = |{β ∈ (0, 2π] : a(β) > t}|`:
* `arccos (cos (2α)) = 2 arccos |cos α|`;
* if `a` is `2π`-periodic and antipodally invariant a.e., then
  `|{p ∈ (-π, π] : dbl a p > t}| = L(t)`, hence `starAng a α = symmDecr (dbl a) (2α)`
  for every `α` (this is the pullback identity (2.6));
* layer cake: `starAng a` and `a` are equidistributed on a period.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

theorem dbl_periodic (a : ℝ → ℝ) : Function.Periodic (dbl a) (2 * π) := by
  intro q
  unfold dbl
  rw [toIocMod_add_right]

theorem measurable_dbl {a : ℝ → ℝ} (ha : Measurable a) : Measurable (dbl a) := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hquot : Measurable ((↑) : ℝ → AddCircle (2 * π)) := AddCircle.measurable_mk'
  have hmod := measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIoc (2 * π) 0).measurable.comp hquot)
  have hmeas : Measurable (toIocMod Real.two_pi_pos 0) := hmod
  exact ha.comp (hmeas.div_const 2)

theorem arccos_cos_two_mul (α : ℝ) :
    Real.arccos (Real.cos (2 * α)) = 2 * Real.arccos |Real.cos α| := by
  let d := Real.arccos |Real.cos α|
  have hd0 : 0 ≤ d := Real.arccos_nonneg _
  have hd1 : d ≤ π / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  have hcos : Real.cos d = |Real.cos α| :=
    Real.cos_arccos (by linarith [abs_nonneg (Real.cos α)]) (Real.abs_cos_le_one α)
  change Real.arccos (Real.cos (2 * α)) = 2 * d
  apply Real.arccos_eq_of_eq_cos (by linarith) (by linarith)
  rw [Real.cos_two_mul, Real.cos_two_mul, hcos, sq_abs]

theorem starAng_nonneg (a : ℝ → ℝ) (α : ℝ) : 0 ≤ starAng a α := by
  exact ENNReal.toReal_nonneg

/-- The rearranged slice is `π`-periodic everywhere. -/
theorem starAng_periodic (a : ℝ → ℝ) : Function.Periodic (starAng a) π := by
  intro α
  simp only [starAng, Real.cos_add_pi, abs_neg]

private noncomputable def angularDistance (α : ℝ) : ℝ :=
  Real.arccos |Real.cos α|

private theorem angularDistance_nonneg (α : ℝ) : 0 ≤ angularDistance α :=
  Real.arccos_nonneg _

private theorem angularDistance_periodic : Function.Periodic angularDistance π := by
  intro α
  simp only [angularDistance, Real.cos_add_pi, abs_neg]

private theorem measurable_angularDistance : Measurable angularDistance := by
  unfold angularDistance
  fun_prop

private def angularSuperlevel (a : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {β | β ∈ Ioc 0 (2 * π) ∧ t < a β}

private noncomputable def angularTail (a : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume (angularSuperlevel a t)

private theorem angularSuperlevel_antitone (a : ℝ → ℝ) :
    Antitone (angularSuperlevel a) :=
  fun _ _ h _ hx => ⟨hx.1, h.trans_lt hx.2⟩

private theorem angularTail_antitone (a : ℝ → ℝ) : Antitone (angularTail a) :=
  fun _ _ h => measure_mono (angularSuperlevel_antitone a h)

private theorem angularTail_le (a : ℝ → ℝ) (t : ℝ) :
    angularTail a t ≤ ENNReal.ofReal (2 * π) := by
  rw [← sub_zero (2 * π), ← Real.volume_Ioc]
  exact measure_mono (fun _ hx => hx.1)

private theorem angularTail_ne_top (a : ℝ → ℝ) (t : ℝ) : angularTail a t ≠ ∞ :=
  ne_of_lt ((angularTail_le a t).trans_lt ENNReal.ofReal_lt_top)

private theorem ofReal_lt_div {c : ℝ} (hc : 0 < c) (d : ℝ) (L : ℝ≥0∞) :
    ENNReal.ofReal d < L / ENNReal.ofReal c ↔ ENNReal.ofReal (c * d) < L := by
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hc).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← ENNReal.ofReal_mul hc.le]

private theorem starAng_eq_tail (a : ℝ → ℝ) (α : ℝ) :
    starAng a α = (volume {t : ℝ | 0 < t ∧
      ENNReal.ofReal (4 * angularDistance α) < angularTail a t}).toReal := by
  unfold starAng
  apply congrArg ENNReal.toReal
  apply congrArg (volume : Measure ℝ)
  ext t
  exact and_congr_right (fun _ => by
    change ENNReal.ofReal (angularDistance α) < angularTail a t / 4 ↔ _
    simpa only [ENNReal.ofReal_ofNat] using
      ofReal_lt_div (by norm_num : (0 : ℝ) < 4) (angularDistance α) (angularTail a t))

theorem measurable_starAng {a : ℝ → ℝ} (ha : Measurable a) : Measurable (starAng a) := by
  have htail : Measurable (angularTail a) := by
    have h : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc 0 (2 * π) ∧ z.1 < a z.2} :=
      (measurable_snd measurableSet_Ioc).inter
        (measurableSet_lt measurable_fst (ha.comp measurable_snd))
    exact measurable_measure_prodMk_left (ν := volume) h
  have hdist : Measurable (fun α => ENNReal.ofReal (4 * angularDistance α)) :=
    (measurable_angularDistance.const_mul 4).ennreal_ofReal
  have h : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧
      ENNReal.ofReal (4 * angularDistance z.1) < angularTail a z.2} :=
    (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const measurable_snd).inter
      (measurableSet_lt (hdist.comp measurable_fst) (htail.comp measurable_snd))
  have heq : starAng a = fun α =>
      (volume {t : ℝ | 0 < t ∧ ENNReal.ofReal (4 * angularDistance α) < angularTail a t}).toReal :=
    funext (starAng_eq_tail a)
  rw [heq]
  exact (measurable_measure_prodMk_left (ν := volume) h).ennreal_toReal

private theorem volume_periodic_window {T : ℝ} (hT : 0 < T) {S : Set ℝ}
    (hS : MeasurableSet S) (hp : ∀ x, x + T ∈ S ↔ x ∈ S) (c d : ℝ) :
    volume (Ioc c (c + T) ∩ S) = volume (Ioc d (d + T) ∩ S) := by
  have hperiod : Function.Periodic (fun x => x ∈ S) T := fun x => propext (hp x)
  rw [inter_comm (Ioc c (c + T)), inter_comm (Ioc d (d + T))]
  refine (isAddFundamentalDomain_Ioc hT c).measure_set_eq
    (isAddFundamentalDomain_Ioc hT d) hS (fun g => ?_)
  ext x
  exact iff_of_eq (hperiod.map_vadd_zmultiples g x)

private theorem volume_double_period {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ᵐ x ∂(volume : Measure ℝ), x + π ∈ S ↔ x ∈ S) :
    volume (Ioc 0 (2 * π) ∩ S) = 2 * volume (Ioc 0 π ∩ S) := by
  have hpre : (fun x : ℝ => x + π) ⁻¹' Ioc π (2 * π) = Ioc 0 π := by
    ext x
    change (π < x + π ∧ x + π ≤ 2 * π) ↔ (0 < x ∧ x ≤ π)
    rw [two_mul, lt_add_iff_pos_left π, add_le_add_iff_right]
  have hsecond : volume (Ioc π (2 * π) ∩ S) = volume (Ioc 0 π ∩ S) := by
    rw [← measure_preimage_add_right volume π (Ioc π (2 * π) ∩ S), preimage_inter, hpre]
    apply measure_congr
    filter_upwards [hp] with x hx
    exact and_congr_right (fun _ => hx)
  have hdisj : Disjoint (Ioc 0 π ∩ S) (Ioc π (2 * π) ∩ S) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_left inter_subset_left
  rw [← Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos] : π ≤ 2 * π),
    union_inter_distrib_right, measure_union hdisj (measurableSet_Ioc.inter hS), hsecond, two_mul]

private theorem angularTail_dbl (a : ℝ → ℝ) (ha : IsSlice a) (t : ℝ) :
    volume {p : ℝ | p ∈ Ioc (-π) π ∧ t < dbl a p} = angularTail a t := by
  let S : Set ℝ := {x | t < a x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ha.meas
  have hSper : ∀ᵐ x ∂(volume : Measure ℝ), x + π ∈ S ↔ x ∈ S := by
    filter_upwards [ha.antipodal] with x hx
    change t < a (x + π) ↔ t < a x
    rw [hx]
  have hwindow := volume_periodic_window Real.two_pi_pos
    (S := {q : ℝ | t < dbl a q}) (measurableSet_lt measurable_const (measurable_dbl ha.meas))
    (fun q => by change t < dbl a (q + 2 * π) ↔ t < dbl a q; rw [dbl_periodic a q]) (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hwindow
  change volume (Ioc (-π) π ∩ {q | t < dbl a q}) = _
  rw [hwindow]
  have hpre : Ioc 0 (2 * π) ∩ {q | t < dbl a q} =
      ((2 : ℝ)⁻¹ * ·) ⁻¹' (Ioc 0 π ∩ S) := by
    ext q
    have hI : q ∈ Ioc 0 (2 * π) ↔ (2 : ℝ)⁻¹ * q ∈ Ioc 0 π := by
      change (0 < q ∧ q ≤ 2 * π) ↔ (0 < (2 : ℝ)⁻¹ * q ∧ (2 : ℝ)⁻¹ * q ≤ π)
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    change (q ∈ Ioc 0 (2 * π) ∧ t < dbl a q) ↔ ((2 : ℝ)⁻¹ * q ∈ Ioc 0 π ∧
      t < a ((2 : ℝ)⁻¹ * q))
    rw [← hI]
    refine and_congr_right (fun hq => ?_)
    have hmod : toIocMod Real.two_pi_pos 0 q = q :=
      (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa only [zero_add] using hq)
    rw [dbl, hmod, div_eq_inv_mul]
  change _ = volume (Ioc 0 (2 * π) ∩ S)
  rw [hpre, Real.volume_preimage_mul_left (by norm_num), volume_double_period hS hSper]
  norm_num

/-- The pullback identity (2.6), pointwise. -/
theorem starAng_eq_symmDecr_dbl {a : ℝ → ℝ} (ha : IsSlice a) (α : ℝ) :
    starAng a α = symmDecr (dbl a) (2 * α) := by
  rw [starAng_eq_tail, symmDecr, arccos_cos_two_mul]
  apply congrArg ENNReal.toReal
  apply congrArg (volume : Measure ℝ)
  ext t
  refine and_congr_right (fun _ => ?_)
  change ENNReal.ofReal (4 * angularDistance α) < angularTail a t ↔
    ENNReal.ofReal (2 * angularDistance α) <
      volume {p : ℝ | p ∈ Ioc (-π) π ∧ t < dbl a p} / 2
  rw [angularTail_dbl a ha t, ← ENNReal.ofReal_ofNat 2, ofReal_lt_div (by norm_num)]
  rw [show (2 : ℝ) * (2 * angularDistance α) = 4 * angularDistance α by ring]

private theorem angularTail_iInf_nat {a : ℝ → ℝ} (ha : Measurable a) :
    (⨅ n : ℕ, angularTail a n) = 0 := by
  let s (n : ℕ) := angularSuperlevel a n
  have hs : Antitone s := fun _ _ h => angularSuperlevel_antitone a (by exact_mod_cast h)
  have hm (n : ℕ) : MeasurableSet (s n) := by
    change MeasurableSet (Ioc 0 (2 * π) ∩ {x : ℝ | (n : ℝ) < a x})
    exact measurableSet_Ioc.inter
      (measurableSet_lt (f := fun _ => (n : ℝ)) measurable_const ha)
  have hempty : ⋂ n, s n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt (a x)
    exact (not_lt_of_ge hn.le) ((mem_iInter.mp hx n).2)
  change (⨅ n, volume (s n)) = 0
  rw [← hs.measure_iInter (fun n => (hm n).nullMeasurableSet)
    ⟨0, angularTail_ne_top a (↑(0 : ℕ))⟩, hempty, measure_empty]

private theorem exists_angularTail_gt {a : ℝ → ℝ} {t : ℝ} {d : ℝ≥0∞}
    (hd : d < angularTail a t) : ∃ u > t, d < angularTail a u := by
  let u (n : ℕ) : ℝ := t + 1 / ((n : ℝ) + 1)
  have hu (n : ℕ) : t < u n := lt_add_of_pos_right _ (by positivity)
  have huanti : Antitone u := by
    intro n m hnm
    dsimp only [u]
    gcongr
  have hset : angularSuperlevel a t = ⋃ n, angularSuperlevel a (u n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
      exact mem_iUnion.mpr ⟨n, hx.1, by dsimp only [u]; linarith⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨hn.1, (hu n).trans hn.2⟩
  have hmono : Monotone (fun n => angularSuperlevel a (u n)) :=
    (angularSuperlevel_antitone a).comp huanti
  have hsup : angularTail a t = ⨆ n, angularTail a (u n) := by
    unfold angularTail
    rw [hset, hmono.measure_iUnion]
  rw [hsup, lt_iSup_iff] at hd
  obtain ⟨n, hn⟩ := hd
  exact ⟨u n, hu n, hn⟩

-- A positive angular distance gives a finite range of contributing levels.
private theorem volume_tail_levels_ne_top {a : ℝ → ℝ} (ha : Measurable a)
    {d : ℝ≥0∞} (hd : 0 < d) :
    volume {u : ℝ | 0 < u ∧ d < angularTail a u} ≠ ∞ := by
  have hInf : (⨅ n : ℕ, angularTail a n) < d := by rw [angularTail_iInf_nat ha]; exact hd
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp hInf
  have hsub : {u : ℝ | 0 < u ∧ d < angularTail a u} ⊆ Ioc 0 (n : ℝ) := by
    intro u hu
    refine ⟨hu.1, le_of_not_gt (fun hnu => ?_)⟩
    exact (not_le_of_gt hu.2) (((angularTail_antitone a) hnu.le).trans hn.le)
  exact ne_of_lt ((measure_mono hsub).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))

private theorem starAng_gt_iff {a : ℝ → ℝ} (ha : Measurable a) {t α : ℝ}
    (ht : 0 ≤ t) (hα : 0 < angularDistance α) :
    t < starAng a α ↔ ENNReal.ofReal (4 * angularDistance α) < angularTail a t := by
  rw [starAng_eq_tail]
  let d := ENNReal.ofReal (4 * angularDistance α)
  let S : Set ℝ := {u | 0 < u ∧ d < angularTail a u}
  have hd : 0 < d := ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hα)
  have hS : volume S ≠ ∞ := volume_tail_levels_ne_top ha hd
  change t < (volume S).toReal ↔ d < angularTail a t
  constructor
  · intro h
    by_contra! htail
    have hsub : S ⊆ Ioc 0 t := by
      intro u hu
      refine ⟨hu.1, le_of_not_gt (fun htu => ?_)⟩
      exact (not_le_of_gt hu.2) (((angularTail_antitone a) htu.le).trans htail)
    have hm : volume S ≤ ENNReal.ofReal t := by
      simpa only [Real.volume_Ioc, sub_zero] using measure_mono (μ := volume) hsub
    exact h.not_ge (by
      simpa only [ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm)
  · intro h
    obtain ⟨u, htu, htail⟩ := exists_angularTail_gt h
    have hsub : Ioc 0 u ⊆ S := fun _ hx =>
      ⟨hx.1, htail.trans_le ((angularTail_antitone a) hx.2)⟩
    have hm : ENNReal.ofReal u ≤ volume S := by
      simpa only [Real.volume_Ioc, sub_zero] using measure_mono (μ := volume) hsub
    exact htu.trans_le ((ENNReal.ofReal_le_iff_le_toReal hS).mp hm)

private theorem angularDistance_lt_toReal_div_four {L : ℝ≥0∞} (hL : L ≠ ∞) (α : ℝ) :
    ENNReal.ofReal (4 * angularDistance α) < L ↔ angularDistance α < L.toReal / 4 := by
  rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg (by norm_num) (angularDistance_nonneg α)) hL,
    lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]

private theorem volume_angularDistance_lt {r : ℝ} (hr : r ≤ π / 2) :
    volume (Ioc 0 (2 * π) ∩ {α | angularDistance α < r}) = ENNReal.ofReal (4 * r) := by
  let S : Set ℝ := {α | angularDistance α < r}
  have hS : MeasurableSet S := measurableSet_lt measurable_angularDistance measurable_const
  have hp (x : ℝ) : x + π ∈ S ↔ x ∈ S := by
    change angularDistance (x + π) < r ↔ angularDistance x < r
    rw [angularDistance_periodic x]
  have hwin : Ioc (-(π / 2)) (-(π / 2) + π) ∩ S = Ioo (-r) r := by
    rw [show -(π / 2) + π = π / 2 by ring]
    ext x
    have hdist (hx : x ∈ Ioc (-(π / 2)) (π / 2)) : angularDistance x = |x| := by
      have hcos := Real.cos_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩
      have habs : |x| ≤ π / 2 := abs_le.mpr ⟨hx.1.le, hx.2⟩
      unfold angularDistance
      rw [abs_of_nonneg hcos, ← Real.cos_abs,
        Real.arccos_cos (abs_nonneg x) (by linarith [Real.pi_pos])]
    change (x ∈ Ioc (-(π / 2)) (π / 2) ∧ angularDistance x < r) ↔ x ∈ Ioo (-r) r
    constructor
    · rintro ⟨hx, h⟩
      exact abs_lt.mp (by simpa only [hdist hx] using h)
    · intro hx
      have hx' : x ∈ Ioc (-(π / 2)) (π / 2) :=
        ⟨(neg_le_neg hr).trans_lt hx.1, hx.2.le.trans hr⟩
      exact ⟨hx', by rw [hdist hx']; exact abs_lt.mpr hx⟩
  calc
    volume (Ioc 0 (2 * π) ∩ S) = 2 * volume (Ioc 0 π ∩ S) :=
      volume_double_period hS (ae_of_all _ hp)
    _ = 2 * volume (Ioo (-r) r) := by
      rw [← hwin, ← volume_periodic_window Real.pi_pos hS hp 0 (-(π / 2)), zero_add]
    _ = ENNReal.ofReal (4 * r) := by
      rw [Real.volume_Ioo, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

-- The centers may have infinite defining volume, but form a countable set.
private theorem ae_angularDistance_pos : ∀ᵐ α ∂(volume : Measure ℝ), 0 < angularDistance α := by
  rw [ae_iff]
  refine measure_mono_null (t := range (fun n : ℤ => (n : ℝ) * π)) ?_
    ((countable_range _).measure_zero volume)
  intro α hα
  have hd : angularDistance α = 0 := le_antisymm (le_of_not_gt hα) (angularDistance_nonneg α)
  have hzero : Real.arccos (Real.cos (2 * α)) = 0 := by
    rw [arccos_cos_two_mul]
    change 2 * angularDistance α = 0
    rw [hd, mul_zero]
  have hcos : Real.cos (2 * α) = 1 :=
    le_antisymm (Real.cos_le_one _) (Real.arccos_eq_zero.mp hzero)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
  exact ⟨n, by linarith only [hn]⟩

/-- `a⋆` and `a` are equidistributed on a period. -/
theorem volume_starAng_gt {a : ℝ → ℝ} (ha : IsSlice a) {t : ℝ} (ht : 0 ≤ t) :
    volume {α : ℝ | α ∈ Ioc 0 (2 * π) ∧ t < starAng a α}
      = volume {β : ℝ | β ∈ Ioc 0 (2 * π) ∧ t < a β} := by
  let L := angularTail a t
  let r := L.toReal / 4
  have hL : L ≠ ∞ := angularTail_ne_top a t
  have hr : r ≤ π / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (angularTail_le a t)
    rw [ENNReal.toReal_ofReal Real.two_pi_pos.le] at h
    change (angularTail a t).toReal / 4 ≤ π / 2
    linarith
  calc
    _ = volume (Ioc 0 (2 * π) ∩ {α | angularDistance α < r}) := by
      apply measure_congr
      filter_upwards [ae_angularDistance_pos] with α hα
      change (_ ∧ t < starAng a α) ↔ (_ ∧ angularDistance α < r)
      exact and_congr_right (fun _ =>
        (starAng_gt_iff ha.meas ht hα).trans (angularDistance_lt_toReal_div_four hL α))
    _ = ENNReal.ofReal (4 * r) := volume_angularDistance_lt hr
    _ = L := by
      rw [show 4 * r = L.toReal by dsimp only [r]; ring, ENNReal.ofReal_toReal hL]

private theorem angularTail_eq_measure_restrict (a : ℝ → ℝ) (t : ℝ) :
    angularTail a t = (volume.restrict (Ioc 0 (2 * π))) {x | t < a x} := by
  rw [Measure.restrict_apply' measurableSet_Ioc, inter_comm]
  rfl

private theorem lintegral_starAng {a : ℝ → ℝ} (ha : IsSlice a) :
    (∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (starAng a x)) =
      ∫⁻ x in Ioc 0 (2 * π), ENNReal.ofReal (a x) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  change (∫⁻ x, ENNReal.ofReal (starAng a x) ∂μ) = ∫⁻ x, ENNReal.ofReal (a x) ∂μ
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ (starAng_nonneg a))
    (measurable_starAng ha.meas).aemeasurable,
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ ha.nonneg) ha.meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  change (volume.restrict (Ioc 0 (2 * π))) {x | t < starAng a x} =
    (volume.restrict (Ioc 0 (2 * π))) {x | t < a x}
  rw [← angularTail_eq_measure_restrict, ← angularTail_eq_measure_restrict]
  exact volume_starAng_gt ha (le_of_lt ht)

private theorem integrableOn_starAng {a : ℝ → ℝ} (ha : IsSlice a) :
    IntegrableOn (starAng a) (Ioc 0 (2 * π)) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (measurable_starAng ha.meas).aestronglyMeasurable
    (ae_of_all _ (starAng_nonneg a))).mp
  rw [lintegral_starAng ha]
  exact ha.integrable.lintegral_lt_top.ne

/-- The rearrangement preserves the integral over a period. -/
theorem integral_starAng {a : ℝ → ℝ} (ha : IsSlice a) :
    ∫ α in Ioc 0 (2 * π), starAng a α = ∫ α in Ioc 0 (2 * π), a α := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (starAng_nonneg a))
    (measurable_starAng ha.meas).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ ha.nonneg) ha.meas.aestronglyMeasurable,
    lintegral_starAng ha]

/-- The rearranged slice satisfies the standing hypotheses again. -/
theorem isSlice_starAng {a : ℝ → ℝ} (ha : IsSlice a) : IsSlice (starAng a) := by
  refine ⟨measurable_starAng ha.meas, starAng_nonneg a, ?_, integrableOn_starAng ha,
    ae_of_all _ (starAng_periodic a)⟩
  intro α
  rw [two_mul, ← add_assoc, starAng_periodic a (α + π), starAng_periodic a α]

private theorem angularTail_indicator (A : Set ℝ) {t : ℝ} (ht : 0 < t) :
    angularTail (A.indicator fun _ => (1 : ℝ)) t =
      if t < 1 then volume (Ioc 0 (2 * π) ∩ A) else 0 := by
  classical
  unfold angularTail
  split_ifs with h
  · congr 1
    ext x
    change (x ∈ Ioc 0 (2 * π) ∧ t < A.indicator (fun _ => (1 : ℝ)) x) ↔
      (x ∈ Ioc 0 (2 * π) ∧ x ∈ A)
    by_cases hx : x ∈ A <;>
      simp [indicator_of_mem, indicator_of_notMem, hx, h, ht.not_gt]
  · rw [← measure_empty (μ := (volume : Measure ℝ))]
    congr 1
    ext x
    change (x ∈ Ioc 0 (2 * π) ∧ t < A.indicator (fun _ => (1 : ℝ)) x) ↔ False
    by_cases hx : x ∈ A <;>
      simp [indicator_of_mem, indicator_of_notMem, hx, h, ht.not_gt]

/-- The rearrangement of an indicator is the indicator of the centred
double arc of the same mass. -/
theorem starAng_indicator {A : Set ℝ} (hA : MeasurableSet A) (α : ℝ) :
    starAng (A.indicator fun _ => (1 : ℝ)) α
      = (dblArc 0 (mass A)).indicator (fun _ => (1 : ℝ)) α := by
  classical
  let L := volume (Ioc 0 (2 * π) ∩ A)
  have hL : L ≠ ∞ := by
    apply ne_of_lt
    calc
      L ≤ volume (Ioc 0 (2 * π)) := measure_mono inter_subset_left
      _ < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hmass : mass A = L.toReal / (2 * π) := by
    rw [mass, angMeas, smul_apply, smul_eq_mul, Measure.restrict_apply hA, inter_comm A,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    exact mul_comm _ _
  have harc : ENNReal.ofReal (4 * angularDistance α) < L ↔ α ∈ dblArc 0 (mass A) := by
    rw [angularDistance_lt_toReal_div_four hL α, hmass]
    change angularDistance α < L.toReal / 4 ↔
      Real.arccos |Real.cos (α - 0)| < π * (L.toReal / (2 * π)) / 2
    rw [sub_zero, show π * (L.toReal / (2 * π)) / 2 = L.toReal / 4 by
      field_simp [Real.pi_ne_zero]
      ring]
    rfl
  have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal (4 * angularDistance α) <
      angularTail (A.indicator fun _ => (1 : ℝ)) t} =
        {t : ℝ | t ∈ Ioo 0 1 ∧ α ∈ dblArc 0 (mass A)} := by
    ext t
    change (0 < t ∧ _) ↔ (0 < t ∧ t < 1) ∧ _
    rw [and_assoc]
    refine and_congr_right (fun ht => ?_)
    rw [angularTail_indicator A ht]
    by_cases h : t < 1
    · rw [ite_eq_left h]
      exact harc.trans ⟨fun hα => ⟨h, hα⟩, And.right⟩
    · simp [h]
  rw [starAng_eq_tail, hset]
  by_cases h : α ∈ dblArc 0 (mass A)
  · rw [indicator_of_mem h]
    have hI : {t : ℝ | t ∈ Ioo 0 1 ∧ α ∈ dblArc 0 (mass A)} = Ioo 0 1 := by
      ext t
      simp [h]
    rw [hI, Real.volume_Ioo]
    simp
  · rw [indicator_of_notMem h]
    simp [h]

end NoiseStability
