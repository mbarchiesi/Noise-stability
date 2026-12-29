import NoiseStability.Annuli
import NoiseStability.PlanarLower

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

/-- The adjacent annuli in §6.2 force the logarithmic exponent to be at most `2ν`. -/
theorem log_power_necessary_of_family {ρ m b : ℝ} (hρ : |ρ| < 1)
    (family : ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∃ E : Set (Space 0), MeasurableSet E ∧ AntipodalSymm (charFn E) ∧
        stdGauss 0 E = ENNReal.ofReal m ∧ asymmetry E = 2 * h / Real.log (1 / h) ∧
        deficit ρ E ≤ C * h ^ (2 / (1 - ρ ^ 2)) / Real.log (1 / h) ^ 2)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E →
      AntipodalSymm (charFn E) → stdGauss 0 E = ENNReal.ofReal m → 0 < asymmetry E →
      c * asymmetry E ^ (2 / (1 - ρ ^ 2)) * Real.log (Real.exp 1 / asymmetry E) ^ b ≤
        deficit ρ E) :
    b ≤ 2 * (ρ ^ 2 / (1 - ρ ^ 2)) := by
  by_contra! hb
  obtain ⟨C, h₀, hC, hh₀, hfamily⟩ := family
  obtain ⟨c, hc, hlower⟩ := hlower
  have hd := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hb₀ : 0 ≤ b := le_trans (by positivity) hb.le
  let p := 2 / (1 - ρ ^ 2)
  have hp : 0 < p := by unfold p; positivity
  let δ := b - 2 * (ρ ^ 2 / (1 - ρ ^ 2))
  have hδ : 0 < δ := sub_pos.mpr hb
  have he : b = δ + p - 2 := by
    unfold δ p
    field_simp
    ring
  -- Choose L = log(1/h) so that c L^δ already exceeds the upper constant C.
  obtain ⟨L, hcut⟩ := exists_gt (max (max 2 (-Real.log h₀)) ((C / c) ^ δ⁻¹))
  obtain ⟨⟨hL₂, hL₀⟩, hLc⟩ := (max_lt_iff.mp hcut).imp_left max_lt_iff.mp
  have hL : 0 < L := by linarith only [hL₂]
  have hlarge : C < c * L ^ δ := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    calc
      C / c = ((C / c) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow (by positivity) hδ.ne').symm
      _ < L ^ δ := Real.rpow_lt_rpow (by positivity) hLc hδ
  let h := Real.exp (-L)
  have hh : 0 < h := Real.exp_pos _
  have hsmall : h < h₀ := (Real.lt_log_iff_exp_lt hh₀).mp (by linarith only [hL₀])
  have hlog : Real.log (1 / h) = L := by
    rw [one_div, Real.log_inv, show Real.log h = -L from Real.log_exp _, neg_neg]
  obtain ⟨E, hE, hEs, hEm, hA, hD⟩ := hfamily h hh hsmall
  rw [hlog] at hA hD
  have hA₁ : h / L ≤ asymmetry E := by
    rw [hA]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) hL.le
  have hA₀ : 0 < asymmetry E := (div_pos hh hL).trans_le hA₁
  have hA₂ : asymmetry E ≤ h := by
    rw [hA, div_le_iff₀ hL, mul_comm h]
    exact mul_le_mul_of_nonneg_right hL₂.le hh.le
  have hAL : L ≤ Real.log (Real.exp 1 / asymmetry E) := by
    rw [← hlog]
    exact Real.log_le_log (by positivity)
      (div_le_div₀ (by positivity) (Real.one_le_exp_iff.mpr (by norm_num)) hA₀ hA₂)
  apply (not_lt_of_ge (hlower E hE hEs hEm hA₀))
  calc
    deficit ρ E ≤ C * h ^ p / L ^ 2 := hD
    _ < c * L ^ δ * h ^ p / L ^ 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlarge (by positivity)) (by positivity)
    _ = c * (h / L) ^ p * L ^ b := by
      rw [he, Real.rpow_sub hL (δ + p) 2, Real.rpow_two, Real.rpow_add hL δ p,
        Real.div_rpow hh.le hL.le]
      field_simp [Real.rpow_pos_of_pos hL p]
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hA₁ hp.le) hc.le)
      (Real.rpow_le_rpow hL.le hAL hb₀) (by positivity) (by positivity)

/-- Logarithmic powers in the global planar estimate, tested at positive asymmetry.
Zero asymmetry contributes only the nonnegativity of the deficit. -/
def admissibleLogPowers (ρ : ℝ) : Set ℝ :=
  {b | ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E →
    AntipodalSymm (charFn E) → 0 < asymmetry E →
    c * asymmetry E ^ (2 / (1 - ρ ^ 2)) * Real.log (Real.exp 1 / asymmetry E) ^ b ≤
      deficit ρ E}

/-- Necessity at any fixed mass, independent of Theorem A. -/
theorem log_power_necessary {ρ m b : ℝ} (hρ : |ρ| < 1) (hm : 0 < m) (hm' : m < 1)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E →
      AntipodalSymm (charFn E) → stdGauss 0 E = ENNReal.ofReal m → 0 < asymmetry E →
      c * asymmetry E ^ (2 / (1 - ρ ^ 2)) * Real.log (Real.exp 1 / asymmetry E) ^ b ≤
        deficit ρ E) :
    b ≤ 2 * (ρ ^ 2 / (1 - ρ ^ 2)) :=
  by
    refine log_power_necessary_of_family hρ ?_ hlower
    obtain ⟨C, hC, hf⟩ := exists_family_log_annuli hρ
    obtain ⟨h₀, hh₀, hfam⟩ := hf m hm hm'
    refine ⟨C, h₀, hC, hh₀, ?_⟩
    intro h hh hs
    obtain ⟨E, hE, hS, hM, ha, hD⟩ := hfam h hh hs
    exact ⟨E, hE, hS, hM, ha, (le_abs_self _).trans hD⟩

/-- Last assertion of §6.2. The supremum lies in the closed interval [2, 2ν].
The lower endpoint follows from Proposition 5.1 and the upper bound from (6.5). -/
theorem log_power_sup_bounds (hR : CircleRiesz) {ρ : ℝ}
    (hlarge : 1 / Real.sqrt 2 < |ρ|) (hρ : |ρ| < 1) :
    sSup (admissibleLogPowers ρ) ∈ Icc 2 (2 * (ρ ^ 2 / (1 - ρ ^ 2))) := by
  have hupper : 2 * (ρ ^ 2 / (1 - ρ ^ 2)) ∈ upperBounds (admissibleLogPowers ρ) := by
    rintro b ⟨c, hc, hl⟩
    exact log_power_necessary (m := 1 / 2) hρ (by norm_num) (by norm_num)
      ⟨c, hc, fun E hE hs _ => hl E hE hs⟩
  have hlower : (2 : ℝ) ∈ admissibleLogPowers ρ := by
    obtain ⟨c, hc, hl⟩ := beyond_log_lower_bound hR hlarge hρ
    refine ⟨c, hc, fun E hE hs _ => ?_⟩
    rw [Real.rpow_two]
    exact hl E hE hs
  exact ⟨le_csSup ⟨_, hupper⟩ hlower, csSup_le ⟨2, hlower⟩ hupper⟩

end NoiseStability
