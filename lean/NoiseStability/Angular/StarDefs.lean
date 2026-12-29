import NoiseStability.Statements
import NoiseStability.Angular.Defs

/-!
# The angular double-arc rearrangement and the doubled-angle function

For a slice `a(α) = f(r ω_α, y)`, `starAng a` is the slice of `f⋆` (formula (2.2) on one
circle), and `dbl a` is the function `ā(q) = a(q/2)` of Section 2.2, read on the window
`(0, 2π]` and extended `2π`-periodically.
-/

open MeasureTheory Set Real

noncomputable section

namespace NoiseStability

/-- The angular double-arc rearrangement:
`a⋆(α) = ∫₀^∞ 𝟙{d_π(α, 0) < |{β ∈ (0, 2π] : a(β) > t}| / 4} dt`. -/
def starAng (a : ℝ → ℝ) (α : ℝ) : ℝ :=
  (volume {t : ℝ | 0 < t ∧
    ENNReal.ofReal (Real.arccos |Real.cos α|) <
      volume {β : ℝ | β ∈ Ioc 0 (2 * π) ∧ t < a β} / 4}).toReal

/-- The doubled-angle function `ā(q) = a(q/2)` for `q ∈ (0, 2π]`, extended `2π`-periodically. -/
def dbl (a : ℝ → ℝ) (q : ℝ) : ℝ := a (toIocMod Real.two_pi_pos 0 q / 2)

/-- Standing hypotheses on an angular slice: measurable, nonnegative, `2π`-periodic,
integrable on a period, and antipodally invariant almost everywhere. -/
structure IsSlice (a : ℝ → ℝ) : Prop where
  meas : Measurable a
  nonneg : ∀ α, 0 ≤ a α
  periodic : Function.Periodic a (2 * π)
  integrable : IntegrableOn a (Ioc 0 (2 * π))
  antipodal : ∀ᵐ α ∂(volume : Measure ℝ), a (α + π) = a α

end NoiseStability
