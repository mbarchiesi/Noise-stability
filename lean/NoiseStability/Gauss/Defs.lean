import NoiseStability.Statements
import NoiseStability.Angular.Defs

/-!
# Gaussian layer: definitions

Polar coordinates on `Space k = ℂ × (Fin k → ℝ)`, the base measure `η` of formula (2.1),
the Mehler kernel (3.5) relative to `γ ⊗ γ`, the normalized weight (3.6), and the extended
(`ℝ≥0∞`-valued) versions of the pairings `𝓑_ρ` and `I_κ` for nonnegative functions.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

variable {k : ℕ}

/-- The squared Euclidean norm `|X|²` on `ℝ² × ℝ^k`. -/
def normSq (X : Space k) : ℝ := ‖X.1‖ ^ 2 + ∑ i, X.2 i ^ 2

/-- The Euclidean inner product `X · X'` on `ℝ² × ℝ^k`. -/
def dot (X X' : Space k) : ℝ := (X.1 * (starRingEnd ℂ) X'.1).re + ∑ i, X.2 i * X'.2 i

/-- The Lebesgue density `(2π)^{-n/2} e^{-|X|²/2}` of `γ_n`, `n = k + 2`. -/
def gaussDensity (k : ℕ) (X : Space k) : ℝ :=
  (2 * π) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-normSq X / 2)

/-- The Mehler kernel: the density of the law of `(X, ρ X + √(1-ρ²) Z)` with respect to
`γ_n ⊗ γ_n`, i.e. `q_ρ(X, X')` of (3.5) divided by the two Gaussian densities:
`(1-ρ²)^{-n/2} exp(-ρ²(|X|² + |X'|²)/(2(1-ρ²)) + ρ X·X'/(1-ρ²))`. -/
def mehler (ρ : ℝ) (X X' : Space k) : ℝ :=
  (1 - ρ ^ 2) ^ (-((k : ℝ) + 2) / 2) *
    Real.exp (-(ρ ^ 2 * (normSq X + normSq X')) / (2 * (1 - ρ ^ 2)) + ρ * dot X X' / (1 - ρ ^ 2))

/-- The extended pairing `𝓑_ρ(f, g)` for `[0, ∞]`-valued functions. -/
def bilinENN (ρ : ℝ) (f g : Space k → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ X, ∫⁻ Z, f X * g (ρ • X + Real.sqrt (1 - ρ ^ 2) • Z) ∂stdGauss k ∂stdGauss k

/-- The radial law `r e^{-r²/2} dr` on `(0, ∞)`. -/
def radMeas : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2))

/-- The base measure `η` on the parameters `u = (r, y)` of the circular slices. -/
def baseMeas (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  radMeas.prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)

/-- The polar map `(r, y), α ↦ (r ω_α, y)`. -/
def polar (u : ℝ × (Fin k → ℝ)) (α : ℝ) : Space k :=
  ((u.1 : ℂ) * Complex.exp (α * Complex.I), u.2)

/-- The angular slice `a_u(α) = f(r ω_α, y)` of a function. -/
def sliceFn (f : Space k → ℝ) (u : ℝ × (Fin k → ℝ)) : ℝ → ℝ := fun α => f (polar u α)

/-- The angular slice `A_u = {α : (r ω_α, y) ∈ E}` of a set. -/
def sliceSet (E : Set (Space k)) (u : ℝ × (Fin k → ℝ)) : Set ℝ := {α | polar u α ∈ E}

/-- The extended angular pairing `I_κ(a, b)` for `[0, ∞]`-valued functions. -/
def IkapENN (κ : ℝ) (a b : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ α, ∫⁻ β, a α * b β * ENNReal.ofReal (Real.exp (κ * Real.cos (α - β))) ∂angMeas ∂angMeas

/-- The normalized weight `w_ρ(u, v)` of (3.6). -/
def wRho (ρ : ℝ) (u v : ℝ × (Fin k → ℝ)) : ℝ :=
  (1 - ρ ^ 2) ^ (-((k : ℝ) + 2) / 2) *
    Real.exp (-(ρ ^ 2 * (u.1 ^ 2 + v.1 ^ 2 + ∑ i, u.2 i ^ 2 + ∑ i, v.2 i ^ 2)) / (2 * (1 - ρ ^ 2))
      + ρ * (∑ i, u.2 i * v.2 i) / (1 - ρ ^ 2))

/-- The angular parameter `κ = ρ r s/(1-ρ²)`. -/
def kap (ρ : ℝ) (u v : ℝ × (Fin k → ℝ)) : ℝ := ρ * u.1 * v.1 / (1 - ρ ^ 2)

end NoiseStability
