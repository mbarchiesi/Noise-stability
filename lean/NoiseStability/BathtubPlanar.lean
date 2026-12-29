import NoiseStability.Slicing

/-!
# Maximizing a linear functional at fixed Gaussian mass

For an even score, take the strict superlevel set at a quantile and select the
remaining mass symmetrically within its level set. Subtracting the quantile
from the score makes the optimality comparison pointwise.
-/

open MeasureTheory Set
open scoped ENNReal

namespace NoiseStability

private theorem score_quantile {g : Space 0 → ℝ} (hg : Measurable g)
    (hg1 : ∀ x, g x ∈ Icc (0 : ℝ) 1) {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    ∃ t : ℝ, (stdGauss 0).real {x | t < g x} ≤ m ∧
      m ≤ (stdGauss 0).real {x | t ≤ g x} := by
  let μ := stdGauss 0
  let S (r : ℝ) := {x | r < g x}
  let T := {r : ℝ | ENNReal.ofReal m ≤ μ (S r)}
  have hT : T.Nonempty := by
    refine ⟨-1, ?_⟩
    have hu : S (-1) = univ := eq_univ_of_forall fun x =>
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (hg1 x).1
    change ENNReal.ofReal m ≤ μ (S (-1))
    rw [hu, measure_univ]
    exact ENNReal.ofReal_le_one.mpr hm1.le
  have hb : BddAbove T := by
    refine ⟨1, fun r hr => ?_⟩
    by_contra! h
    have he : S r = ∅ := eq_empty_iff_forall_notMem.mpr fun x =>
      not_lt_of_ge ((hg1 x).2.trans h.le)
    change ENNReal.ofReal m ≤ μ (S r) at hr
    rw [he, measure_empty] at hr
    exact (ENNReal.ofReal_pos.mpr hm).not_ge hr
  let t := sSup T
  have hanti : Antitone S := fun _ _ hab _ hx => lt_of_le_of_lt hab hx
  refine ⟨t, ?_, ?_⟩
  · have hu : S t = ⋃ r : Ioi t, S r := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨r, hr, hrx⟩ := exists_between (show t < g x from hx)
        exact ⟨⟨r, hr⟩, hrx⟩
      · rintro ⟨r, hr⟩
        exact hanti r.property.le hr
    have ha : Antitone (fun r : Ioi t => S r) := fun _ _ hab => hanti hab
    have hu' : μ (S t) ≤ ENNReal.ofReal m := by
      rw [hu, ha.measure_iUnion]
      refine iSup_le fun r => le_of_not_ge ?_
      intro h
      exact (show t < r from r.property).not_ge (le_csSup hb h)
    change (μ (S t)).toReal ≤ m
    simpa only [ENNReal.toReal_ofReal hm.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu'
  · have hi : {x | t ≤ g x} = ⋂ r : Iio t, S r := by
      ext x
      rw [mem_iInter, mem_ofPred_eq]
      constructor
      · exact fun hx r => lt_of_lt_of_le (show (r : ℝ) < t from r.property) hx
      · intro hx
        exact le_of_not_gt fun h => (lt_irrefl (g x)) (hx ⟨g x, h⟩)
    have ha : Antitone (fun r : Iio t => S r) := fun _ _ hab => hanti hab
    have hm' : ENNReal.ofReal m ≤ μ {x | t ≤ g x} := by
      have hmeas (r : Iio t) : NullMeasurableSet (S r) μ :=
        (measurableSet_lt measurable_const hg).nullMeasurableSet
      rw [hi, ha.measure_iInter hmeas ⟨⟨t - 1, by simp⟩, measure_ne_top _ _⟩]
      refine le_iInf fun r => ?_
      obtain ⟨a, haT, hra⟩ := exists_lt_of_lt_csSup hT (show (r : ℝ) < t from r.property)
      exact le_trans haT (measure_mono (hanti hra.le))
    change m ≤ (μ {x | t ≤ g x}).toReal
    simpa only [ENNReal.toReal_ofReal hm.le] using ENNReal.toReal_mono (measure_ne_top μ _) hm'

private theorem score_comparison {g : Space 0 → ℝ} (hg : Integrable g (stdGauss 0))
    {t : ℝ} {E H : Set (Space 0)} (hE : MeasurableSet E) (hH : MeasurableSet H)
    (heq : (stdGauss 0).real H = (stdGauss 0).real E)
    (hl : {x | t < g x} ⊆ E) (hu : E ⊆ {x | t ≤ g x}) :
    (∫ x, g x * charFn H x ∂stdGauss 0) ≤ ∫ x, g x * charFn E x ∂stdGauss 0 := by
  let f (x : Space 0) := g x - t
  have hf : Integrable f (stdGauss 0) := hg.sub (integrable_const t)
  have hc : (∫ x, H.indicator f x ∂stdGauss 0) ≤ ∫ x, E.indicator f x ∂stdGauss 0 := by
    refine integral_mono (hf.indicator hH) (hf.indicator hE) fun x => ?_
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      by_cases hh : x ∈ H
      · rw [indicator_of_mem hh]
      · rw [indicator_of_notMem hh]
        exact sub_nonneg.mpr (hu he)
    · rw [indicator_of_notMem he]
      by_cases hh : x ∈ H
      · rw [indicator_of_mem hh]
        exact sub_nonpos.mpr (le_of_not_gt fun h => he (hl h))
      · rw [indicator_of_notMem hh]
  rw [integral_indicator hH, integral_indicator hE] at hc
  dsimp only [f] at hc
  rw [integral_sub hg.integrableOn (integrable_const t), integral_sub hg.integrableOn
    (integrable_const t), setIntegral_const, setIntegral_const, heq, sub_le_sub_iff_right] at hc
  simp only [charFn, ← indicator_mul_right, mul_one, integral_indicator hH, integral_indicator hE]
  exact hc

/-- A symmetric maximizer of the linear score among all sets of the prescribed measure. -/
theorem maximize_linear {g : Space 0 → ℝ} (hg : Measurable g)
    (hg1 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ x, g (-x) = g x)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    ∃ E : Set (Space 0), MeasurableSet E ∧ (∀ x, -x ∈ E ↔ x ∈ E) ∧ (stdGauss 0).real E = m ∧
      ∀ H : Set (Space 0), MeasurableSet H → (stdGauss 0).real H = m →
        (∫ x, g x * charFn H x ∂stdGauss 0) ≤ ∫ x, g x * charFn E x ∂stdGauss 0 := by
  obtain ⟨t, ht, ht'⟩ := score_quantile hg hg1 hm hm1
  let S := {x | t < g x}
  let L := {x | g x = t}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hg
  have hL : MeasurableSet L := measurableSet_eq_fun hg measurable_const
  have hsym (x : Space 0) : -x ∈ L ↔ x ∈ L := by simp only [L, mem_ofPred_eq, hs x]
  have hdis : Disjoint S L := disjoint_left.mpr fun x hx hx' =>
    (show t < g x from hx).ne' hx'
  have hu : {x | t ≤ g x} = S ∪ L := by
    ext x
    simp only [S, L, mem_ofPred_eq, mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  rw [hu, measureReal_union hdis hL] at ht'
  obtain ⟨A, hAL, hA, hsA, hmA⟩ := symmetric_slice hL hsym (sub_nonneg.mpr ht)
    (by linarith only [ht'])
  have hmass : (stdGauss 0).real (S ∪ A) = m := by
    rw [measureReal_union (hdis.mono_right hAL) hA, hmA]
    change (stdGauss 0).real S + (m - (stdGauss 0).real S) = m
    ring
  refine ⟨S ∪ A, hS.union hA, ?_, hmass, ?_⟩
  · intro x
    simp only [S, mem_union, hsA x, mem_ofPred_eq, hs x]
  intro H hH hmH
  have hgi : Integrable g (stdGauss 0) := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg1 x).1]; exact (hg1 x).2)
  apply score_comparison hgi (t := t) (hS.union hA) hH (hmH.trans hmass.symm) subset_union_left
  rw [hu]
  exact union_subset_union (Subset.refl _) hAL

end NoiseStability
