import NoiseStability.Imports

/-!
# Gaussian noise stability under double-arc rearrangement: statements

Definitions and statements of Theorems 1.1–1.4 of `Noise_stability.tex` (29 December 2026).

Carrier. `ℝ^n = ℝ² × ℝ^{n-2}` is modelled as `ℂ × (Fin k → ℝ)` with `n = k + 2`.
The plane `ℝ²` is `ℂ`, so `x = r ω_α` is `r * exp (α * I)`, `e₁ = 1`, and the planar
rotation `𝓡_θ` is multiplication by `exp (θ * I)`. For `n = 2` take `k = 0`.

-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

noncomputable section

namespace NoiseStability

/-! ## The space and the Gaussian measure -/

/-- `ℝ^n = ℝ² × ℝ^{n-2}` with `n = k + 2`; the plane is `ℂ`. -/
abbrev Space (k : ℕ) : Type := ℂ × (Fin k → ℝ)

/-- The standard Gaussian measure `γ₂` on the plane `ℂ ≅ ℝ²`. -/
def gaussianPlane : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.measurableEquivRealProd.symm

/-- The standard Gaussian measure `γ_n` on `ℝ^n`, `n = k + 2`. -/
def stdGauss (k : ℕ) : Measure (Space k) :=
  gaussianPlane.prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)

/-! ## The noise operator, the bilinear form and noise stability -/

/-- `T_ρ g (X) = ∫ g(ρ X + √(1-ρ²) Z) dγ_n(Z)`. -/
def noiseOp {k : ℕ} (ρ : ℝ) (g : Space k → ℝ) (X : Space k) : ℝ :=
  ∫ Z, g (ρ • X + Real.sqrt (1 - ρ ^ 2) • Z) ∂stdGauss k

/-- `𝓑_ρ(f, g) = ⟨f, T_ρ g⟩_{L²(γ_n)}`. -/
def bilin {k : ℕ} (ρ : ℝ) (f g : Space k → ℝ) : ℝ :=
  ∫ X, f X * noiseOp ρ g X ∂stdGauss k

/-- The characteristic function `𝟙_E`. -/
def charFn {k : ℕ} (E : Set (Space k)) : Space k → ℝ :=
  E.indicator fun _ => (1 : ℝ)

/-- Noise stability `F_ρ(E) = 𝓑_ρ(𝟙_E, 𝟙_E)`. -/
def noiseStab {k : ℕ} (ρ : ℝ) (E : Set (Space k)) : ℝ :=
  bilin ρ (charFn E) (charFn E)

/-! ## Symmetry assumptions -/

/-- Assumption (1.1): `f(-x, y) = f(x, y)` for `γ_n`-almost every `(x, y)`. -/
def AntipodalSymm {k : ℕ} (f : Space k → ℝ) : Prop :=
  ∀ᵐ p ∂stdGauss k, f (-p.1, p.2) = f p

/-- A planar set is unconditional: invariant under `x₂ ↦ -x₂` and under `x₁ ↦ -x₁`. -/
def Unconditional (E : Set (Space 0)) : Prop :=
  ∀ p : Space 0,
    (((starRingEnd ℂ) p.1, p.2) ∈ E ↔ p ∈ E) ∧ ((-(starRingEnd ℂ) p.1, p.2) ∈ E ↔ p ∈ E)

/-! ## The double-arc rearrangement -/

/-- `arccos |x/|x| · e₁|`, the angular distance of `x ≠ 0` from the `x₁`-axis. -/
def axisAngle (x : ℂ) : ℝ :=
  Real.arccos (|x.re| / ‖x‖)

/-- `ℓ_f(a; r, y) = ∫₀^{2π} 𝟙{f(r ω_α, y) > a} dα`, the angular distribution of `f`. -/
def angDist {k : ℕ} (f : Space k → ℝ) (a r : ℝ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  volume {α : ℝ | α ∈ Ioc 0 (2 * π) ∧ a < f ((r : ℂ) * Complex.exp (α * Complex.I), y)}

/-- The functional double-arc rearrangement (2.2):
`f⋆(r ω_α, y) = ∫₀^∞ 𝟙{d_π(α, 0) < ℓ_f(a; r, y)/4} da`. -/
def starFn {k : ℕ} (f : Space k → ℝ) (p : Space k) : ℝ :=
  (volume {a : ℝ | 0 < a ∧ ENNReal.ofReal (axisAngle p.1) < angDist f a ‖p.1‖ p.2 / 4}).toReal

/-- `ξ_{μ_E}(r, y)`: the angular length of the circular slice `E_{(r,y)}`. -/
def sliceLength {k : ℕ} (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) : ℝ≥0∞ :=
  volume {α : ℝ | α ∈ Ioc 0 (2 * π) ∧ ((r : ℂ) * Complex.exp (α * Complex.I), y) ∈ E}

/-- The double-arc rearrangement (2.2):
`E⋆ = {(x, y) : x ≠ 0, arccos |x/|x| · e₁| < ξ_{μ_E}(|x|, y)/4}`. -/
def starSet {k : ℕ} (E : Set (Space k)) : Set (Space k) :=
  {p | p.1 ≠ 0 ∧ ENNReal.ofReal (axisAngle p.1) < sliceLength E ‖p.1‖ p.2 / 4}

/-- `R_θ(x, y) = (𝓡_θ x, y)`. -/
def rot {k : ℕ} (θ : ℝ) (p : Space k) : Space k :=
  (Complex.exp (θ * Complex.I) * p.1, p.2)

/-- The deficit `Δ_ρ(E) = F_ρ(E⋆) - F_ρ(E)`. -/
def deficit {k : ℕ} (ρ : ℝ) (E : Set (Space k)) : ℝ :=
  noiseStab ρ (starSet E) - noiseStab ρ E

/-- The planar asymmetry (1.8): `𝒜(E) = inf_θ γ₂(E △ R_θ E⋆)`. -/
def asymmetry (E : Set (Space 0)) : ℝ :=
  (⨅ θ : ℝ, stdGauss 0 (symmDiff E (rot θ '' starSet E))).toReal

/-! ## The assumed circular Riesz inequality (3.1) -/

/-- Symmetric decreasing rearrangement on the circle `ℝ/2πℤ`, centred at `0`, of a
`2π`-periodic function `A ≥ 0`. The geodesic distance of `q` from `0` is `arccos (cos q)`;
the superlevel set `{A♯ > a}` is the centred arc with the length of `{A > a}`. -/
def symmDecr (A : ℝ → ℝ) (q : ℝ) : ℝ :=
  (volume {a : ℝ | 0 < a ∧
    ENNReal.ofReal (Real.arccos (Real.cos q)) < volume {p : ℝ | p ∈ Ioc (-π) π ∧ a < A p} / 2}).toReal

/-- The circular Riesz rearrangement inequality (3.1) of Baernstein–Taylor and
Friedberg–Luttinger, for `A, B ≥ 0` in `L¹(𝕋)` and `h : [-1, 1] → [0, ∞)` measurable and
nondecreasing (hence bounded). Stated with Lebesgue measure on a period; the normalization
of the measure multiplies both sides by the same constant. -/
def CircleRiesz : Prop :=
  ∀ (A B h : ℝ → ℝ),
    Function.Periodic A (2 * π) → Function.Periodic B (2 * π) →
    (∀ q, 0 ≤ A q) → (∀ q, 0 ≤ B q) →
    IntegrableOn A (Ioc (-π) π) → IntegrableOn B (Ioc (-π) π) →
    Measurable h → MonotoneOn h (Icc (-1) 1) → (∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ h u) →
    (∫ q in Ioc (-π) π, ∫ p in Ioc (-π) π, A q * B p * h (Real.cos (q - p)))
      ≤ ∫ q in Ioc (-π) π, ∫ p in Ioc (-π) π,
          symmDecr A q * symmDecr B p * h (Real.cos (q - p))

/-! ## The principal theorems -/

/-- **Theorem 1.1**, inequality (1.3). -/
def Theorem_1_1_bilinear : Prop :=
  ∀ (k : ℕ) (f g : Space k → ℝ) (ρ : ℝ),
    Measurable f → Measurable g →
    MemLp f 2 (stdGauss k) → MemLp g 2 (stdGauss k) →
    (∀ p, 0 ≤ f p) → (∀ p, 0 ≤ g p) →
    AntipodalSymm f → AntipodalSymm g →
    0 < |ρ| → |ρ| < 1 →
    bilin ρ f g ≤ bilin ρ (starFn f) (starFn g)

/-- **Theorem 1.1**, inequalities (1.4) and (1.5). -/
def Theorem_1_1_sets : Prop :=
  ∀ (k : ℕ) (E H : Set (Space k)) (ρ : ℝ),
    MeasurableSet E → MeasurableSet H →
    AntipodalSymm (charFn E) → AntipodalSymm (charFn H) →
    0 < |ρ| → |ρ| < 1 →
    bilin ρ (charFn E) (charFn H) ≤ bilin ρ (charFn (starSet E)) (charFn (starSet H)) ∧
    noiseStab ρ E ≤ noiseStab ρ (starSet E)

/-- **Theorem 1.2** (common-axis rigidity), equivalence (1.6). -/
def Theorem_1_2 : Prop :=
  ∀ (k : ℕ) (E : Set (Space k)) (ρ : ℝ),
    MeasurableSet E → AntipodalSymm (charFn E) →
    0 < |ρ| → |ρ| < 1 →
    (noiseStab ρ E = noiseStab ρ (starSet E) ↔
      ∃ θ : ℝ, E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k)))

/-- Theorem 1.3. A common maximizer and characterization of every central maximizer.
The two symmetry axes of the representative are the rotated coordinate axes. -/
def Theorem_1_3 : Prop :=
  ∀ ρ m : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < m → m < 1 →
    ∃ U : Set (Space 0), MeasurableSet U ∧ Unconditional U ∧
      AntipodalSymm (charFn U) ∧ stdGauss 0 U = ENNReal.ofReal m ∧
      (∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
        stdGauss 0 E = ENNReal.ofReal m → noiseStab ρ E ≤ noiseStab ρ U) ∧
      (∀ E : Set (Space 0), MeasurableSet E → Unconditional E →
        stdGauss 0 E = ENNReal.ofReal m → noiseStab ρ E ≤ noiseStab ρ U) ∧
      (∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
        stdGauss 0 E = ENNReal.ofReal m → noiseStab ρ E = noiseStab ρ U →
          Unconditional (starSet E) ∧
          ∃ θ : ℝ, E =ᵐ[stdGauss 0] (rot θ '' starSet E : Set (Space 0)))

/-- The power in (1.9). -/
def planarPower (ρ : ℝ) : ℝ := max 4 (2 / (1 - ρ ^ 2))

/-- Theorem 1.4(i), uniform over the mass of the set. -/
def Theorem_1_4_lower : Prop :=
  ∀ ρ : ℝ, 0 < |ρ| → |ρ| < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      c * asymmetry E ^ planarPower ρ ≤ deficit ρ E

/-- Theorem 1.4(ii), with the very same exponent as in the lower bound. -/
def Theorem_1_4_sharp : Prop :=
  ∀ ρ m p : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < m → m < 1 → p < planarPower ρ →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E

/-- Theorem 1.4(ii), second assertion. No power below four works on unconditional sets. -/
def Theorem_1_4_unconditional : Prop :=
  ∀ ρ m p : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < m → m < 1 → p < 4 →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → Unconditional E →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E

/-- Final assertion of Theorem 1.4. One constant works for all centrally symmetric
sets in the plane if and only if the correlation is in the quartic regime. -/
def QuarticThreshold : Prop :=
  ∀ ρ : ℝ, 0 < |ρ| → |ρ| < 1 →
    ((∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
       c * asymmetry E ^ 4 ≤ deficit ρ E) ↔ |ρ| ≤ 1 / Real.sqrt 2)

/-- All four main results. The sharpness statements have no external premise. -/
def MainGoal : Prop :=
  (CircleRiesz → Theorem_1_1_bilinear ∧ Theorem_1_1_sets ∧ Theorem_1_2 ∧
    Theorem_1_3 ∧ Theorem_1_4_lower ∧ QuarticThreshold) ∧
    Theorem_1_4_sharp ∧ Theorem_1_4_unconditional

/-! ## Intermediate bounds used in the proof of Theorem 1.4 -/

/-- Quartic regime of Theorem 1.4(i): for `0 < |ρ| ≤ 1/√2` the quartic bound (1.9) holds with a
constant independent of the measure `m`. -/
def QuarticLower : Prop :=
  ∀ ρ : ℝ, 0 < |ρ| → |ρ| ≤ 1 / Real.sqrt 2 →
    ∃ c : ℝ, 0 < c ∧
      ∀ E : Set (Space 0), MeasurableSet E → AntipodalSymm (charFn E) →
        c * asymmetry E ^ 4 ≤ deficit ρ E

/-- Lemma 6.1 excludes powers below four, even among unconditional sets
of any prescribed measure `m ∈ (0, 1)`. -/
def OriginSharp : Prop :=
  ∀ ρ m p : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < m → m < 1 → 0 < p → p < 4 →
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ E : Set (Space 0), MeasurableSet E → Unconditional E →
        stdGauss 0 E = ENNReal.ofReal m →
        c * asymmetry E ^ p ≤ deficit ρ E

end NoiseStability
