import NoiseStability.RadialBands

/-!
# Choosing a symmetric part of a level set

Cut the set at a radial quantile. The radial quantile is uniform under Gaussian
measure, so the mass selected is a Lipschitz function of the cut parameter.
This permits exact selection even if a level set has positive measure.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

private def quantileCut (t : ℝ) : Set (Space 0) := {x | tailProb ‖x.1‖ ≤ t}

private theorem measurable_quantileCut (t : ℝ) : MeasurableSet (quantileCut t) :=
  measurableSet_le (measurable_tailProb.comp measurable_fst.norm) measurable_const

private theorem quantileCut_measure {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stdGauss 0).real (quantileCut t) = t := by
  let B : Set PlanarBase := (tailProb ∘ Prod.fst) ⁻¹' Iic t
  have hB : MeasurableSet B := (measurable_tailProb.comp measurable_fst) measurableSet_Iic
  have hfst : Measure.map (Prod.fst : PlanarBase → ℝ) (baseMeas 0) = radMeas := by
    rw [baseMeas, Measure.map_fst_prod, measure_univ, one_smul]
  have hbase : baseMeas 0 B = ENNReal.ofReal t := by
    unfold B
    rw [← Measure.map_apply (measurable_tailProb.comp measurable_fst) measurableSet_Iic,
      ← Measure.map_map measurable_tailProb measurable_fst, hfst, map_tailProb,
      restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le ht.2, Real.volume_Ioc, sub_zero]
  have hprob : stdGauss 0 (quantileCut t) = baseMeas 0 B := by
    rw [stdGauss_eq_lintegral_slice (measurable_quantileCut _), ← lintegral_indicator_one hB]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_baseMeas_pos 0] with u hu
    have hn (α : ℝ) : ‖(polar u α).1‖ = u.1 := by
      simp only [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu]
    by_cases h : tailProb u.1 ≤ t
    · have hfull : sliceSet (quantileCut t) u = univ := by
        ext α
        simp [sliceSet, quantileCut, hn, h]
      simp [hfull, show u ∈ B from h]
    · have hempty : sliceSet (quantileCut t) u = ∅ := by
        ext α
        simp [sliceSet, quantileCut, hn, h]
      simp [hempty, show u ∉ B from h]
  rw [measureReal_def, hprob, hbase, ENNReal.toReal_ofReal ht.1]

private theorem quantileCut_lipschitz {S : Set (Space 0)} (hS : MeasurableSet S) :
    LipschitzOnWith 1 (fun t => (stdGauss 0).real (S ∩ quantileCut t)) (Icc (0 : ℝ) 1) := by
  let F (t : ℝ) := (stdGauss 0).real (S ∩ quantileCut t)
  have bound {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (F t) (F s) ≤ dist t s := by
    have hcut : quantileCut s ⊆ quantileCut t := fun _ hx => le_trans hx hst
    have hsub : S ∩ quantileCut s ⊆ S ∩ quantileCut t :=
      inter_subset_inter_right _ hcut
    have hmono : F s ≤ F t := measureReal_mono hsub
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono),
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    unfold F
    rw [← measureReal_sdiff hsub (hS.inter (measurable_quantileCut s))]
    calc
      _ ≤ (stdGauss 0).real (quantileCut t \ quantileCut s) :=
        by
          refine measureReal_mono ?_
          exact fun _ hx => ⟨hx.1.2, fun hy => hx.2 ⟨hx.1.1, hy⟩⟩
      _ = _ := by
        rw [measureReal_sdiff hcut (measurable_quantileCut s),
          quantileCut_measure ht, quantileCut_measure hs]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro s hs t ht
  rw [NNReal.coe_one, one_mul]
  rcases le_total t s with h | h
  · exact bound ht hs h
  · rw [dist_comm, dist_comm s t]
    exact bound hs ht h

/-- A centrally symmetric measurable set admits symmetric subsets of every smaller mass. -/
theorem symmetric_slice {S : Set (Space 0)} (hS : MeasurableSet S)
    (hs : ∀ x, -x ∈ S ↔ x ∈ S) {m : ℝ} (hm : 0 ≤ m) (hmS : m ≤ (stdGauss 0).real S) :
    ∃ A ⊆ S, MeasurableSet A ∧ (∀ x, -x ∈ A ↔ x ∈ A) ∧ (stdGauss 0).real A = m := by
  have hzero : (stdGauss 0).real (S ∩ quantileCut 0) ≤ m := by
    apply (measureReal_mono (μ := stdGauss 0)
      (inter_subset_right (s := S) (t := quantileCut 0))).trans
    rwa [quantileCut_measure (left_mem_Icc.mpr zero_le_one)]
  have hone : m ≤ (stdGauss 0).real (S ∩ quantileCut 1) := by
    have hsub : S ⊆ quantileCut 1 := fun x _ =>
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x.1‖])
    rwa [inter_eq_left.mpr hsub]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one
    (quantileCut_lipschitz hS).continuousOn (show m ∈ Icc _ _ from ⟨hzero, hone⟩)
  refine ⟨S ∩ quantileCut t, inter_subset_left, hS.inter (measurable_quantileCut t), ?_, ht⟩
  intro x
  simp only [mem_inter_iff, hs x, quantileCut, mem_ofPred_eq, Prod.fst_neg, norm_neg]

end NoiseStability
