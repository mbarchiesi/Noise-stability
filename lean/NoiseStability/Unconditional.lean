import NoiseStability.Perpendicular
import NoiseStability.Origin

/-!
# Necessary powers for unconditional sets

The near-origin example from Section 6.1 excludes powers below four.
A supplementary perpendicular-axis example excludes every power
strictly below `2 + 1 / (1 - ρ ^ 2)` at fixed mass.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace NoiseStability

/-- Supplement to Theorem 1.4(ii). No smaller positive power works at the prescribed mass. -/
theorem unconditional_sharp {ρ m p : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    (hm0 : 0 < m) (hm1 : m < 1) (hp : 0 < p) (hpt : p < max 4 (2 + 1 / (1 - ρ ^ 2))) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ E : Set (Space 0), MeasurableSet E → Unconditional E →
      stdGauss 0 E = ENNReal.ofReal m → c * asymmetry E ^ p ≤ deficit ρ E := by
  rcases lt_max_iff.mp hpt with hp4 | hpp
  · exact origin_sharp ρ m p hρ0 hρ1 hm0 hm1 hp hp4
  rintro ⟨c, hc, hlower⟩
  obtain ⟨C, h₀, hC, hh₀, hfamily⟩ := exists_family_fails hρ0 hρ1 hm0 hm1
  let q := 2 + 1 / (1 - ρ ^ 2) - p
  have hq : 0 < q := sub_pos.mpr hpp
  obtain ⟨δ, hδ, hs⟩ := exists_small_rpow_log hq (div_pos hc hC)
  let h := min h₀ δ / 2
  have hmin : 0 < min h₀ δ := lt_min hh₀ hδ
  have hh : 0 < h := half_pos hmin
  have hlt : h < min h₀ δ := half_lt_self_iff.mpr hmin
  obtain ⟨E, hE, hU, hmass, hA, hD⟩ := hfamily h hh (hlt.trans_le (min_le_left _ _))
  have hsmall := (lt_div_iff₀ hC).mp (hs h hh (hlt.trans_le (min_le_right _ _)))
  have hpower : 2 + 1 / (1 - ρ ^ 2) = p + q := by dsimp [q]; ring
  have hupper : C * h ^ (2 + 1 / (1 - ρ ^ 2)) * Real.log (1 / h) < c * h ^ p := by
    calc
      _ = h ^ p * ((h ^ q * Real.log (1 / h)) * C) := by
        rw [hpower, Real.rpow_add hh]
        ring
      _ < h ^ p * c := mul_lt_mul_of_pos_left hsmall (Real.rpow_pos_of_pos hh _)
      _ = _ := mul_comm _ _
  have hl : c * h ^ p ≤ c * asymmetry E ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hA hp.le) hc.le
  exact hupper.not_ge (hl.trans ((hlower E hE hU hmass).trans hD))

end NoiseStability
