import NoiseStability.Imports

/-!
# Elementary real inequalities
-/

open Set Real

namespace NoiseStability

/-- `1 - cos(π d / 2) ≥ d²` for `0 ≤ d ≤ 1` (proof of Lemma 4.1). -/
theorem sq_le_one_sub_cos {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    d ^ 2 ≤ 1 - Real.cos (π * d / 2) := by
  have hquarter : π / 4 ∈ Icc (0 : ℝ) π :=
    ⟨by positivity, by linarith only [Real.pi_pos]⟩
  have hchord : d * (Real.sqrt 2 / 2) ≤ Real.sin (d * (π / 4)) := by
    simpa only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_four] using
      strictConcaveOn_sin_Icc.concaveOn.2
        (show (0 : ℝ) ∈ Icc (0 : ℝ) π from ⟨le_rfl, Real.pi_pos.le⟩)
        hquarter (sub_nonneg.mpr h1) h0 (by ring : 1 - d + d = 1)
  have hnonneg : 0 ≤ d * (Real.sqrt 2 / 2) := mul_nonneg h0 (by positivity)
  have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hchord)).2 hchord
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  rw [show π * d / 2 = 2 * (d * (π / 4)) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [hsq]

/-- `ν = ρ²/(1-ρ²) ≤ 1` when `|ρ| ≤ 1/√2`. -/
theorem nu_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1 / Real.sqrt 2) : ρ ^ 2 / (1 - ρ ^ 2) ≤ 1 := by
  have hnonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hsq := (sq_le_sq₀ (abs_nonneg ρ) hnonneg).2 hρ
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hdenom : 0 < 1 - ρ ^ 2 := by linarith only [hsq]
  apply (div_le_iff₀ hdenom).2
  linarith only [hsq]

/-- For `0 ≤ ν ≤ 1` the planar radial weight `b(q) = -2 q^ν log q` satisfies
`b(q) ≥ 2q(1-q)` on `(0, 1)`. -/
theorem two_mul_le_bweight {ν q : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * q * (1 - q) ≤ -2 * q ^ ν * Real.log q := by
  have hpow : q ≤ q ^ ν := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hq0.le hq1.le hν0 hν1
  have hlog : 1 - q ≤ -Real.log q := by
    linarith only [Real.log_le_sub_one_of_pos hq0]
  calc
    2 * q * (1 - q) ≤ 2 * q ^ ν * (-Real.log q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog
        (sub_nonneg.mpr hq1.le) (by positivity)
    _ = -2 * q ^ ν * Real.log q := by ring

/-- `2q(1-q) ≥ min{q, 1-q}` on `[0, 1]`. -/
theorem min_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : min q (1 - q) ≤ 2 * q * (1 - q) := by
  have hleft := mul_le_mul_of_nonneg_left (min_le_right q (1 - q)) hq0
  have hright := mul_le_mul_of_nonneg_left (min_le_left q (1 - q)) (sub_nonneg.mpr hq1)
  nlinarith only [hleft, hright]

end NoiseStability
