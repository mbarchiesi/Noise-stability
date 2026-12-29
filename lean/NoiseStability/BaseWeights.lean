import NoiseStability.Theorem11

/-!
# Base weights and double-arc rearrangement

For the localization argument of §7.1, restriction to any family of whole circles
commutes with rearrangement. Applying preservation of Gaussian measure to every
such restriction gives equality of the projected measures and of the weighted integrals.
-/

open MeasureTheory Set
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

/-- Radius and transverse coordinate, defined also on the axis. -/
noncomputable def baseProjection (p : Space k) : ℝ × (Fin k → ℝ) := (‖p.1‖, p.2)

theorem measurable_baseProjection :
    Measurable (baseProjection : Space k → ℝ × (Fin k → ℝ)) := by
  unfold baseProjection
  fun_prop

/-- On each circle the extra restriction either leaves the whole slice or removes it. -/
theorem starSet_inter_baseProjection (E : Set (Space k)) (B : Set (ℝ × (Fin k → ℝ))) :
    starSet (E ∩ baseProjection ⁻¹' B) = starSet E ∩ baseProjection ⁻¹' B := by
  ext p
  by_cases hp : (‖p.1‖, p.2) ∈ B <;>
    simp [starSet, sliceLength, baseProjection, Complex.norm_exp_ofReal_mul_I, hp]

/-- Superlevel sets of the weighted indicator are restrictions to whole circles. -/
theorem superlevel_base_mul_charFn (E : Set (Space k)) (ψ : ℝ × (Fin k → ℝ) → ℝ)
    {s : ℝ} (hs : 0 < s) :
    {p | s < ψ (baseProjection p) * charFn E p} = E ∩ baseProjection ⁻¹' {u | s < ψ u} := by
  ext p
  by_cases hp : p ∈ E <;> simp [charFn, hp, hs.not_gt]

/-- The superlevel identity of §7.1 holds pointwise and for arbitrary base functions. -/
theorem starSet_superlevel_base_mul_charFn (E : Set (Space k)) (ψ : ℝ × (Fin k → ℝ) → ℝ)
    {s : ℝ} (hs : 0 < s) :
    starSet {p | s < ψ (baseProjection p) * charFn E p} =
      {p | s < ψ (baseProjection p) * charFn (starSet E) p} := by
  rw [superlevel_base_mul_charFn E ψ hs, superlevel_base_mul_charFn (starSet E) ψ hs,
    starSet_inter_baseProjection]

theorem measurableSet_superlevel_base_mul_charFn {E : Set (Space k)} (hE : MeasurableSet E)
    {ψ : ℝ × (Fin k → ℝ) → ℝ} (hψ : Measurable ψ) (s : ℝ) :
    MeasurableSet {p | s < ψ (baseProjection p) * charFn E p} :=
  measurableSet_lt measurable_const ((hψ.comp measurable_baseProjection).mul (measurable_charFn hE))

/-- Every weighted superlevel inherits the half-turn symmetry used in the global bound. -/
theorem antipodalSymm_superlevel_base_mul_charFn {E : Set (Space k)}
    (hEs : AntipodalSymm (charFn E)) (ψ : ℝ × (Fin k → ℝ) → ℝ) (s : ℝ) :
    AntipodalSymm (charFn {p | s < ψ (baseProjection p) * charFn E p}) := by
  filter_upwards [hEs] with p hp
  let A := {q | s < ψ (baseProjection q) * charFn E q}
  have h : (-p.1, p.2) ∈ A ↔ p ∈ A := by simp [A, baseProjection, hp]
  change charFn A (-p.1, p.2) = charFn A p
  by_cases ha : p ∈ A <;> simp [charFn, h, ha]

/-- Gaussian measure restricted to either set has the same projection to the base. -/
theorem map_baseProjection_restrict_starSet {E : Set (Space k)} (hE : MeasurableSet E) :
    ((stdGauss k).restrict (starSet E)).map baseProjection =
      ((stdGauss k).restrict E).map baseProjection := by
  ext B hB
  have hp := measurable_baseProjection (k := k)
  rw [Measure.map_apply hp hB, Measure.map_apply hp hB, Measure.restrict_apply (hp hB),
    Measure.restrict_apply (hp hB), inter_comm _ (starSet E), inter_comm _ E,
    ← starSet_inter_baseProjection, stdGauss_starSet (hE.inter (hp hB))]

/-- Nonnegative base weights, including those with infinite integral. -/
theorem setLIntegral_base_starSet {E : Set (Space k)} (hE : MeasurableSet E)
    {w : ℝ × (Fin k → ℝ) → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ p in starSet E, w (baseProjection p) ∂stdGauss k) =
      ∫⁻ p in E, w (baseProjection p) ∂stdGauss k := by
  rw [← lintegral_map hw measurable_baseProjection, map_baseProjection_restrict_starSet hE,
    lintegral_map hw measurable_baseProjection]

/-- The real integral identity used for the gradient term in §7.1. -/
theorem setIntegral_base_starSet {E : Set (Space k)} (hE : MeasurableSet E)
    {w : ℝ × (Fin k → ℝ) → ℝ} (hw : Measurable w) :
    (∫ p in starSet E, w (baseProjection p) ∂stdGauss k) =
      ∫ p in E, w (baseProjection p) ∂stdGauss k := by
  rw [← integral_map_of_stronglyMeasurable measurable_baseProjection hw.stronglyMeasurable,
    map_baseProjection_restrict_starSet hE,
    integral_map_of_stronglyMeasurable measurable_baseProjection hw.stronglyMeasurable]

end NoiseStability
