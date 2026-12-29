import NoiseStability.Imports


/-!
# The folded angular kernel

`h_κ(u) = cosh(κ √((1+u)/2))` is the kernel (3.3) of the manuscript, and
`G_κ(w) = h_κ(w) - 1 - (κ²/4)(1+w)` is the remainder in the expansion (4.4).
-/

open Set Real

noncomputable section

namespace NoiseStability

/-- The folded kernel `h_κ(u) = cosh(κ √((1+u)/2))`, formula (3.3). -/
def hker (κ u : ℝ) : ℝ := Real.cosh (κ * Real.sqrt ((1 + u) / 2))

/-- The remainder `G_κ(w) = h_κ(w) - 1 - (κ²/4)(1+w)` of the expansion (4.4). -/
def Gker (κ w : ℝ) : ℝ := hker κ w - 1 - κ ^ 2 / 4 * (1 + w)

theorem hker_nonneg (κ u : ℝ) : 0 ≤ hker κ u := by
  exact (Real.cosh_pos _).le

theorem hker_continuous (κ : ℝ) : Continuous (hker κ) := by
  unfold hker
  fun_prop

private theorem monotone_abs_kernel_arg (κ : ℝ) :
    Monotone (fun u : ℝ => |κ * Real.sqrt ((1 + u) / 2)|) := by
  intro u v huv
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg κ)

/-- `h_κ` is nondecreasing on `[-1, 1]`, for either sign of `κ`. -/
theorem hker_monotoneOn (κ : ℝ) : MonotoneOn (hker κ) (Icc (-1) 1) := by
  intro u _ v _ huv
  exact Real.cosh_le_cosh.mpr (monotone_abs_kernel_arg κ huv)

/-- (3.3): `cosh(κ cos(v/2)) = h_κ(cos v)`. -/
theorem hker_cos (κ v : ℝ) : hker κ (Real.cos v) = Real.cosh (κ * Real.cos (v / 2)) := by
  have hcos : (1 + Real.cos v) / 2 = Real.cos (v / 2) ^ 2 := by
    have h := Real.cos_two_mul (x := v / 2)
    rw [show 2 * (v / 2) = v by ring] at h
    linarith only [h]
  rw [hker, hcos, Real.sqrt_sq_eq_abs, ← Real.cosh_abs (κ * |Real.cos (v / 2)|),
    ← Real.cosh_abs (κ * Real.cos (v / 2))]
  simp only [abs_mul, abs_abs]

theorem Gker_continuous (κ : ℝ) : Continuous (Gker κ) := by
  unfold Gker
  exact ((hker_continuous κ).sub continuous_const).sub
    (continuous_const.mul (continuous_const.add continuous_id))

private theorem cosh_remainder_monotoneOn :
    MonotoneOn (fun x : ℝ => Real.cosh x - 1 - x ^ 2 / 2) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (f' := fun x => Real.sinh x - x) ?_ ?_ ?_
  · fun_prop
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    have hquad : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
      ring
    exact ((Real.hasDerivAt_cosh x).sub_const 1).sub hquad
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hx.le)

private theorem Gker_monotoneOn_Ici (κ : ℝ) : MonotoneOn (Gker κ) (Ici (-1)) := by
  have hG (w : ℝ) (hw : -1 ≤ w) :
      Gker κ w = Real.cosh |κ * Real.sqrt ((1 + w) / 2)| - 1 -
        |κ * Real.sqrt ((1 + w) / 2)| ^ 2 / 2 := by
    rw [Gker, hker, Real.cosh_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  intro u hu v hv huv
  rw [hG u (mem_Ici.mp hu), hG v (mem_Ici.mp hv)]
  exact cosh_remainder_monotoneOn (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _))
    (monotone_abs_kernel_arg κ huv)

/-- The remainder is nonnegative on `[-1, 1]`. -/
theorem Gker_nonneg (κ : ℝ) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) : 0 ≤ Gker κ w := by
  have hzero : Gker κ (-1) = 0 := by norm_num [Gker, hker]
  have hminus_one : (-1 : ℝ) ∈ Ici (-1) := mem_Ici.mpr le_rfl
  simpa only [hzero] using Gker_monotoneOn_Ici κ hminus_one (mem_Ici.mpr hw.1) hw.1

/-- The remainder is nondecreasing on `[-1, 1]`, for either sign of `κ`. -/
theorem Gker_monotoneOn (κ : ℝ) : MonotoneOn (Gker κ) (Icc (-1) 1) := by
  intro u hu v hv huv
  exact Gker_monotoneOn_Ici κ (mem_Ici.mpr hu.1) (mem_Ici.mpr hv.1) huv

/-- `G_κ ≤ G_κ(1) = cosh κ - 1 - κ²/2` on `[-1, 1]`. -/
theorem Gker_le (κ : ℝ) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) :
    Gker κ w ≤ Real.cosh κ - 1 - κ ^ 2 / 2 := by
  have hone : (1 : ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
  have hG_one : Gker κ 1 = Real.cosh κ - 1 - κ ^ 2 / 2 := by
    norm_num [Gker, hker]
    ring
  simpa only [hG_one] using Gker_monotoneOn κ hw hone hw.2

end NoiseStability
