import NoiseStability.Maximizers
import NoiseStability.Theorem14

/-! # The four main results of the current manuscript -/

namespace NoiseStability

/-- Theorem A is the only external input. Both sharpness results are independent of it. -/
theorem main_goal : MainGoal :=
  ⟨fun hR => ⟨theorem_1_1_bilinear hR, theorem_1_1_sets hR, theorem_1_2 hR,
    theorem_1_3 hR, theorem_1_4_lower hR, quartic_threshold hR⟩,
    theorem_1_4_sharp, theorem_1_4_unconditional⟩

end NoiseStability
