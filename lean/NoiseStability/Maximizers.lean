import NoiseStability.Semigroup
import NoiseStability.BathtubPlanar
import NoiseStability.Theorem12

/-!
# Attainment and rigidity in the plane

Smooth the indicators of an even maximizing sequence at correlation √|ρ|.
After subsequence extraction their limit g has squared integral equal to
the supremum. Maximizing the linear score T_{√|ρ|} g gives an even set E.
The inequality 2ab ≤ a² + b² shows that E attains the supremum. This avoids
any need to identify the extreme points of a relaxed feasible set.
-/

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace NoiseStability

private theorem even_noise (r : ℝ) {f : Space 0 → ℝ} (hf : Measurable f)
    (hs : ∀ x, f (-x) = f x) (x : Space 0) : noiseOp r f (-x) = noiseOp r f x := by
  let F (z : Space 0) := f (r • (-x) + √(1 - r ^ 2) • z)
  have hF : Measurable F := hf.comp (by fun_prop)
  change (∫ z, F z ∂stdGauss 0) = _
  calc
    _ = ∫ z, F (-z) ∂stdGauss 0 := by
      rw [← integral_map measurable_neg.aemeasurable hF.aestronglyMeasurable, stdGauss_map_neg]
    _ = _ := by
      unfold noiseOp
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [F, smul_neg, ← neg_add, hs]

private theorem even_char {E : Set (Space 0)} (hs : ∀ x, -x ∈ E ↔ x ∈ E) (x : Space 0) :
    charFn E (-x) = charFn E x := by
  by_cases hx : x ∈ E <;> simp [charFn, hs x, hx]

private theorem smooth_range (r : ℝ) {E : Set (Space 0)} (hE : MeasurableSet E) :
    ∀ x, noiseOp r (charFn E) x ∈ Icc (0 : ℝ) 1 :=
  noise_mem_Icc r (measurable_charFn hE) (fun x => ⟨charFn_nonneg E x, charFn_le_one E x⟩)

private theorem limit_product {f g : Space 0 → ℝ} {F G : ℕ → Space 0 → ℝ}
    (hf : ∀ n, Measurable (F n)) (hg : ∀ n, Measurable (G n))
    (hf1 : ∀ n x, F n x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ n x, G n x ∈ Icc (0 : ℝ) 1)
    (hf' : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hg' : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, F n x * G n x ∂stdGauss 0) atTop
      (𝓝 (∫ x, f x * g x ∂stdGauss 0)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hf n).mul (hg n)).aestronglyMeasurable) (integrable_const _) ?_
    (ae_of_all _ fun x => (hf' x).mul (hg' x))
  intro n
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hf1 n x).1 (hg1 n x).1)]
  exact (mul_le_of_le_one_left (hg1 n x).1 (hf1 n x).2).trans (hg1 n x).2

private theorem energy_le {f g : Space 0 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (h : (∫ x, f x * f x ∂stdGauss 0) ≤ ∫ x, f x * g x ∂stdGauss 0) :
    (∫ x, f x * f x ∂stdGauss 0) ≤ ∫ x, g x * g x ∂stdGauss 0 := by
  have hf2 : MemLp f 2 (stdGauss 0) :=
    memLp_of_bounded (ae_of_all _ hf1) hf.aestronglyMeasurable _
  have hg2 : MemLp g 2 (stdGauss 0) :=
    memLp_of_bounded (ae_of_all _ hg1) hg.aestronglyMeasurable _
  have hff : Integrable (fun x => f x * f x) (stdGauss 0) := hf2.integrable_mul hf2
  have hfg : Integrable (fun x => f x * g x) (stdGauss 0) := hf2.integrable_mul hg2
  have hgg : Integrable (fun x => g x * g x) (stdGauss 0) := hg2.integrable_mul hg2
  have hab : (∫ x, f x * g x + f x * g x ∂stdGauss 0) ≤
      ∫ x, f x * f x + g x * g x ∂stdGauss 0 :=
    integral_mono (hfg.add hfg) (hff.add hgg) (fun x => by
      change f x * g x + f x * g x ≤ f x * f x + g x * g x
      nlinarith [sq_nonneg (f x - g x)])
  rw [integral_add hfg hfg, integral_add hff hgg] at hab
  linarith

/-- Existence in the pointwise centrally symmetric class. No rearrangement input. -/
theorem even_maximum {ρ m : ℝ} (hρ : |ρ| < 1) (hm : 0 < m) (hm1 : m < 1) :
    ∃ U : Set (Space 0), MeasurableSet U ∧ (∀ x, -x ∈ U ↔ x ∈ U) ∧ (stdGauss 0).real U = m ∧
      ∀ H : Set (Space 0), MeasurableSet H → (∀ x, -x ∈ H ↔ x ∈ H) →
        (stdGauss 0).real H = m → noiseStab ρ H ≤ noiseStab ρ U := by
  let S := {v : ℝ | ∃ E : Set (Space 0), MeasurableSet E ∧ (∀ x, -x ∈ E ↔ x ∈ E) ∧
    (stdGauss 0).real E = m ∧ noiseStab ρ E = v}
  have hne : S.Nonempty := by
    obtain ⟨A, _, hA, hs, ha⟩ := symmetric_slice MeasurableSet.univ (fun _ => Iff.rfl)
      hm.le (by rw [probReal_univ]; exact hm1.le)
    exact ⟨_, A, hA, hs, ha, rfl⟩
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro v ⟨E, hE, _, _, rfl⟩
    exact (bilin_charFn_mem_Icc hρ hE hE).2
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hne hb
  change ∀ n, ∃ E : Set (Space 0), MeasurableSet E ∧ (∀ x, -x ∈ E ↔ x ∈ E) ∧
    (stdGauss 0).real E = m ∧ noiseStab ρ E = u n at hmem
  choose E hE hs hM hval using hmem
  let r := √|ρ|
  have hr : |r| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, show r ^ 2 = |ρ| from Real.sq_sqrt (abs_nonneg _)]
    exact hρ
  obtain ⟨φ, hφ, g, hg, hg1, ht⟩ := compact_noise hr E hE
  let F (n : ℕ) := noiseOp r (charFn (E (φ n)))
  have hF (n : ℕ) : Measurable (F n) := noise_measurable r (measurable_charFn (hE _))
  have hF1 (n : ℕ) : ∀ x, F n x ∈ Icc (0 : ℝ) 1 := smooth_range r (hE _)
  have heven (x : Space 0) : g (-x) = g x := by
    apply tendsto_nhds_unique (ht (-x))
    exact (ht x).congr' (Eventually.of_forall fun n =>
      (even_noise r (measurable_charFn (hE _)) (even_char (hs _)) x).symm)
  have hsup : sSup S = ∫ x, g x * g x ∂stdGauss 0 := by
    apply tendsto_nhds_unique _ (limit_product hF hF hF1 hF1 ht ht)
    refine (hu.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    change u (φ n) = _
    rw [← hval, noise_square hρ (hE _) (even_char (hs _))]
    simp only [F, r, pow_two]
  obtain ⟨U, hU, hUs, hUm, hbest⟩ := maximize_linear (noise_measurable r hg)
    (noise_mem_Icc r hg hg1) (even_noise r hg heven) hm hm1
  have htest : (∫ x, g x * g x ∂stdGauss 0) ≤ ∫ x, g x * noiseOp r (charFn U) x ∂stdGauss 0 := by
    apply le_of_tendsto (limit_product (F := fun _ => g) (f := g) (fun _ => hg) hF
      (fun _ => hg1) hF1 (fun _ => tendsto_const_nhds) ht)
    refine Eventually.of_forall fun n => ?_
    dsimp only [F]
    rw [noise_dual hr hg hg1 (hE _), noise_dual hr hg hg1 hU]
    exact hbest _ (hE _) (hM _)
  refine ⟨U, hU, hUs, hUm, fun H hH hHs hHm => ?_⟩
  have hle : noiseStab ρ H ≤ sSup S := le_csSup hb ⟨H, hH, hHs, hHm, rfl⟩
  refine hle.trans ?_
  rw [hsup, noise_square hρ hU (even_char hUs)]
  simp only [pow_two]
  exact energy_le hg (noise_measurable r (measurable_charFn hU)) hg1 (smooth_range r hU) htest

theorem unconditional_starSet (E : Set (Space 0)) : Unconditional (starSet E) := by
  intro p
  simp [starSet, axisAngle]

private theorem even_starSet (E : Set (Space 0)) (x : Space 0) :
    -x ∈ starSet E ↔ x ∈ starSet E := by
  have h : -x.2 = x.2 := Subsingleton.elim _ _
  simp [starSet, axisAngle, h]

/-- Theorem 1.3. The same set attains both maxima, and equality forces a common axis. -/
theorem theorem_1_3 (hR : CircleRiesz) : Theorem_1_3 := by
  intro ρ m hρ0 hρ hm hm1
  obtain ⟨V, hV, hs, hvm, hmax⟩ := even_maximum hρ hm hm1
  have hvs : AntipodalSymm (charFn V) := by
    refine ae_of_all _ fun x => ?_
    have heq : (-x.1, x.2) = -x := Prod.ext rfl (Subsingleton.elim _ _)
    rw [heq, even_char hs]
  have hmass : stdGauss 0 (starSet V) = ENNReal.ofReal m := by
    rw [stdGauss_starSet hV, ← hvm, ofReal_measureReal]
  have hupper (E : Set (Space 0)) (hE : MeasurableSet E) (hes : AntipodalSymm (charFn E))
      (hem : stdGauss 0 E = ENNReal.ofReal m) : noiseStab ρ E ≤ noiseStab ρ (starSet V) := by
    calc
      _ ≤ noiseStab ρ (starSet E) := bilin_charFn_le hR hE hE hes hes hρ
      _ ≤ noiseStab ρ V := hmax _ (measurableSet_starSet hE) (even_starSet E) (by
        rw [measureReal_def, stdGauss_starSet hE, hem, ENNReal.toReal_ofReal hm.le])
      _ ≤ _ := bilin_charFn_le hR hV hV hvs hvs hρ
  refine ⟨starSet V, measurableSet_starSet hV, unconditional_starSet V,
    antipodalSymm_of_unconditional (unconditional_starSet V), hmass, hupper,
    fun E hE hU => hupper E hE (antipodalSymm_of_unconditional hU), ?_⟩
  intro E hE hes hem heq
  refine ⟨unconditional_starSet E, (theorem_1_2 hR 0 E ρ hE hes hρ0 hρ).mp ?_⟩
  exact le_antisymm (bilin_charFn_le hR hE hE hes hes hρ)
    ((hupper _ (measurableSet_starSet hE) (antipodalSymm_of_unconditional (unconditional_starSet E))
      ((stdGauss_starSet hE).trans hem)).trans heq.ge)

end NoiseStability
