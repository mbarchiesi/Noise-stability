import NoiseStability.RadialBands
import NoiseStability.ArcSeparation

/-!
# The angular estimate on the adjacent annuli of §6.2

The smaller double arc and the complement of the larger one are nearly
perpendicular. Their masses give the quadratic factor in the logarithmic estimate.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

private theorem small_cos {x y t b : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hx : x ∈ dblArc 0 t) (hy : y ∉ dblArc b (1 - t)) :
    |Real.cos (x - y)| ≤ π * t + |b| := by
  simp only [dblArc, mem_ofPred_eq, sub_zero, not_lt] at hx hy
  have hx' : |Real.sin x| ≤ π * t / 2 := by
    have hid : Real.sin (Real.arccos |Real.cos x|) = |Real.sin x| := by
      rw [Real.sin_arccos, sq_abs, ← Real.sin_sq, Real.sqrt_sq_eq_abs]
    rw [← hid]
    exact (Real.sin_le (Real.arccos_nonneg _)).trans hx.le
  have hy' : |Real.cos (y - b)| ≤ π * t / 2 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos] :
      0 ≤ π * (1 - t) / 2) (Real.arccos_le_pi _) hy
    rw [Real.cos_arccos (by linarith [abs_nonneg (Real.cos (y - b))]) (Real.abs_cos_le_one _),
      show π * (1 - t) / 2 = π / 2 - π * t / 2 by ring, Real.cos_pi_div_two_sub] at h
    exact h.trans (Real.sin_le (by positivity))
  have hy'' : |Real.cos y| ≤ π * t / 2 + |b| := by
    have h := Real.abs_cos_sub_cos_le y (y - b)
    rw [sub_sub_cancel] at h
    linarith [abs_sub_abs_le_abs_sub (Real.cos y) (Real.cos (y - b))]
  rw [Real.cos_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_of_le_one_left (abs_nonneg (Real.cos y)) (Real.abs_cos_le_one x)
  have h₂ := mul_le_of_le_one_right (abs_nonneg (Real.sin x)) (Real.abs_sin_le_one y)
  linarith

/-- For tilt `π * t`, both missing arcs have mass `t`. The two contributions thus
carry the full factor `t ^ 2` even for large angular parameters. -/
theorem annuli_gap {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (κ : ℝ) :
    |angularGap κ (dblArc 0 t) (dblArc (π * t) (1 - t))| ≤
      2 * t ^ 2 * Real.exp (|κ| * (2 * π * t)) := by
  let β := π * t
  let ε := 2 * π * t
  have he : π * t + |β| = ε := by
    rw [abs_of_pos (show 0 < β from mul_pos Real.pi_pos ht)]
    dsimp [β, ε]
    ring
  let A := dblArc 0 t
  let B (b : ℝ) := dblArc b (1 - t)
  let F (b x y : ℝ) := ind A x * ind (B b) y * Real.exp (κ * Real.cos (x - y))
  have hi (b : ℝ) : Integrable (fun z : ℝ × ℝ => F b z.1 z.2) (angMeas.prod angMeas) := by
    have h₁ := (isSlice_ind_dblArc 0 t).meas
    have h₂ := (isSlice_ind_dblArc b (1 - t)).meas
    refine Integrable.of_bound (((h₁.comp measurable_fst).mul (h₂.comp measurable_snd) |>.mul
      (by fun_prop : Measurable (fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2)))))
      |>.aestronglyMeasurable) (Real.exp |κ|) ?_
    refine ae_of_all _ fun ⟨x, y⟩ => ?_
    have h : κ * Real.cos (x - y) ≤ |κ| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    change ‖F b x y‖ ≤ _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B b <;>
      simp [F, ind, hx, hy, h] <;> positivity
  rw [angularGap, mass_dblArc _ ht.le ht1.le, mass_dblArc _ (by linarith : 0 ≤ 1 - t)
    (by linarith), ← Real.norm_eq_abs]
  change ‖(∫ x, ∫ y, F 0 x y ∂angMeas ∂angMeas) - ∫ x, ∫ y, F β x y ∂angMeas ∂angMeas‖ ≤ _
  rw [← integral_prod _ (hi 0), ← integral_prod _ (hi β), ← integral_sub (hi 0) (hi β)]
  let G := ind (B 0)ᶜ + ind (B β)ᶜ
  have hbd (x y : ℝ) :
      ‖F 0 x y - F β x y‖ ≤ ind A x * G y * Real.exp (|κ| * ε) := by
    have hk (h : |Real.cos (x - y)| ≤ ε) :
        Real.exp (κ * Real.cos (x - y)) ≤ Real.exp (|κ| * ε) := by
      apply Real.exp_le_exp.mpr
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    by_cases hx : x ∈ A
    · by_cases h₀ : y ∈ B 0
      · by_cases hβ : y ∈ B β
        · simp [F, G, ind, hx, h₀, hβ]
        · simpa [F, G, ind, hx, h₀, hβ] using hk ((small_cos ht ht1 hx hβ).trans he.le)
      · by_cases hβ : y ∈ B β
        · have hb := small_cos ht ht1 hx (show y ∉ dblArc 0 (1-t) from h₀)
          simpa [F, G, ind, hx, h₀, hβ] using hk (by rw [abs_zero] at hb; linarith [abs_nonneg β])
        · simp [F, G, ind, hx, h₀, hβ]; positivity
    · simp [F, ind, hx]
  have hiA : Integrable (ind A) angMeas :=
    (integrable_const _).indicator (measurableSet_dblArc _ _)
  have hiB (b : ℝ) : Integrable (ind (B b)ᶜ) angMeas :=
    (integrable_const _).indicator (measurableSet_dblArc _ _).compl
  have hA : (∫ x, ind A x ∂angMeas) = t :=
    (integral_indicator_one (measurableSet_dblArc 0 t)).trans (mass_dblArc _ ht.le ht1.le)
  have hB (b : ℝ) : (∫ y, ind (B b)ᶜ y ∂angMeas) = t := by
    have hb : MeasurableSet (B b) := measurableSet_dblArc _ _
    calc
      _ = angMeas.real (B b)ᶜ := integral_indicator_one hb.compl
      _ = 1 - mass (B b) := probReal_compl_eq_one_sub hb
      _ = t := by rw [mass_dblArc _ (by linarith : 0 ≤ 1 - t) (by linarith)]; ring
  have hiG : Integrable G angMeas := (hiB 0).add (hiB β)
  have hG : (∫ y, G y ∂angMeas) = t + t := by
    simp only [G, Pi.add_apply, integral_add (hiB 0) (hiB β), hB]
  refine (norm_integral_le_of_norm_le ((hiA.mul_prod hiG).mul_const (Real.exp (|κ| * ε)))
    (ae_of_all _ fun z => hbd z.1 z.2)).trans ?_
  rw [integral_mul_const, integral_prod_mul, hA, hG]
  dsimp only [ε]
  exact le_of_eq (by ring)

theorem annuli_angular {ε : ℝ} (hε : 0 < ε) :
    ∃ t β d : ℝ, 0 < t ∧ t < 1 ∧ 0 < d ∧
      (∀ θ : ℝ, ENNReal.ofReal d ≤ angMeas (symmDiff (dblArc 0 t) (dblArc θ t)) +
        angMeas (symmDiff (dblArc β (1 - t)) (dblArc θ (1 - t)))) ∧
      (∀ κ : ℝ, |angularGap κ (dblArc 0 t) (dblArc β (1 - t))| ≤ 2 * Real.exp (|κ| * ε)) := by
  let β := min (π / 4) (ε / 2)
  have hb : 0 < β := lt_min (by positivity) (by positivity)
  have hπ : β ≤ π / 4 := min_le_left _ _
  have he : β ≤ ε / 2 := min_le_right _ _
  have ht := div_pos hb Real.pi_pos
  have ht' : β / π < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_pos])
  let t := β / π
  have htq : t ≤ 1 / 4 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  refine ⟨t, π * t, 2 * t, ht, ht', by unfold t; positivity, annuli_separation ht htq, ?_⟩
  intro κ
  have he' : 2 * π * t ≤ ε := by
    rw [mul_assoc, show π * t = β from mul_div_cancel₀ _ Real.pi_pos.ne']
    linarith
  exact (annuli_gap ht ht' κ).trans (mul_le_mul
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ ht.le ht'.le))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he' (abs_nonneg _)))
    (Real.exp_pos _).le (by norm_num))

end NoiseStability
