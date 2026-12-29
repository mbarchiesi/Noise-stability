import NoiseStability.Imports

/-!
# Angular objects on the circle (manuscript, Sections 2 and 4)

The circle `𝕋 = ℝ/2πℤ` is represented by the period window `(0, 2π]` of `ℝ`.
Subsets of the circle are subsets of `ℝ`; only their part in the window is measured.
-/

open MeasureTheory Set Real

noncomputable section

namespace NoiseStability

/-- The normalized angular measure `σ = dα/(2π)` on the period window `(0, 2π]`. -/
def angMeas : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

/-- `m(A) = σ(A)` as a real number. -/
def mass (A : Set ℝ) : ℝ := (angMeas A).toReal

/-- `τ(m) = sin(π m)/π`. -/
def tau (m : ℝ) : ℝ := Real.sin (π * m) / π

/-- The first angular moment `ζ(A) = ∫_A e^{2iα} dσ(α)`. -/
def zeta (A : Set ℝ) : ℂ := ∫ α in A, Complex.exp (2 * α * Complex.I) ∂angMeas

/-- The double arc `D_{θ,m}` of measure `m` centred at `θ` and `θ + π`:
`{α : d_π(α - θ, 0) < π m / 2}` with `d_π(α, 0) = arccos |cos α|`. -/
def dblArc (θ m : ℝ) : Set ℝ := {α | Real.arccos |Real.cos (α - θ)| < π * m / 2}

/-- `I_κ(a, b) = ∬ a(α) b(β) e^{κ cos(α - β)} dσ(α) dσ(β)`. -/
def Ikap (κ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  ∫ α, ∫ β, a α * b β * Real.exp (κ * Real.cos (α - β)) ∂angMeas ∂angMeas

end NoiseStability
