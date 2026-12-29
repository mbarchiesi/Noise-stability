import NoiseStability.Gauss.Mehler
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import NoiseStability.Gauss.Polar

/-!
# The bilinear form through circular slices

By `lintegral_mehler` with `F (X, X') = f X * g X'`, the extended pairing is the integral of
`f(X) g(X') mehler ρ X X'` against `γ ⊗ γ`. In polar coordinates
`X·X' = r s cos(α - β) + y·z`, so `mehler ρ = wRho ρ * exp (kap ρ * cos (α - β))`;
`lintegral_stdGauss_polar` in both variables and Tonelli give formulas (3.7)/(3.6).
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace NoiseStability

variable {k : ℕ}

private theorem normSq_polar (u : ℝ × (Fin k → ℝ)) (α : ℝ) :
    normSq (polar u α) = u.1 ^ 2 + ∑ i, u.2 i ^ 2 := by
  simp only [normSq, polar, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    Real.norm_eq_abs, mul_one, sq_abs]

private theorem dot_polar (u v : ℝ × (Fin k → ℝ)) (α β : ℝ) :
    dot (polar u α) (polar v β) = u.1 * v.1 * Real.cos (α - β) + ∑ i, u.2 i * v.2 i := by
  simp only [dot, polar, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_sub, zero_mul, sub_zero, add_zero]
  ring

/-- The Mehler kernel in polar coordinates. -/
theorem mehler_polar (ρ : ℝ) (u v : ℝ × (Fin k → ℝ)) (α β : ℝ) :
    mehler ρ (polar u α) (polar v β) = wRho ρ u v * Real.exp (kap ρ u v * Real.cos (α - β)) := by
  simp only [mehler, wRho, kap, normSq_polar, dot_polar, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem wRho_pos {ρ : ℝ} (hρ : |ρ| < 1) (u v : ℝ × (Fin k → ℝ)) : 0 < wRho ρ u v := by
  have hvar : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  unfold wRho
  exact mul_pos (Real.rpow_pos_of_pos hvar _) (Real.exp_pos _)

theorem measurable_wRho (ρ : ℝ) :
    Measurable fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) => wRho ρ p.1 p.2 := by
  unfold wRho
  fun_prop

private theorem measurable_polar_angle (u : ℝ × (Fin k → ℝ)) : Measurable (polar u) := by
  unfold polar
  fun_prop

private theorem lintegral_polar_slice {G : Space k × Space k → ℝ≥0∞}
    (hG : Measurable G) (u : ℝ × (Fin k → ℝ)) :
    (∫⁻ α, ∫⁻ Y, G (polar u α, Y) ∂stdGauss k ∂angMeas) =
      ∫⁻ v, ∫⁻ α, ∫⁻ β, G (polar u α, polar v β) ∂angMeas ∂angMeas ∂baseMeas k := by
  let F : ℝ × Space k → ℝ≥0∞ := G ∘ Prod.map (polar u) id
  have hF : Measurable F := hG.comp ((measurable_polar_angle u).prodMap measurable_id)
  have hinner : Measurable (fun Y => ∫⁻ α, F (α, Y) ∂angMeas) := hF.lintegral_prod_left'
  calc
    _ = ∫⁻ Y, ∫⁻ α, F (α, Y) ∂angMeas ∂stdGauss k :=
      (lintegral_prod (μ := angMeas) (ν := stdGauss k) F hF.aemeasurable).symm.trans
        (lintegral_prod_symm' F hF)
    _ = ∫⁻ v, ∫⁻ β, ∫⁻ α, F (α, polar v β) ∂angMeas ∂angMeas ∂baseMeas k :=
      lintegral_stdGauss_polar hinner
    _ = _ := by
      refine lintegral_congr (μ := baseMeas k) fun v => ?_
      let H : ℝ × ℝ → ℝ≥0∞ := F ∘ Prod.map id (polar v)
      have hH : Measurable H := hF.comp (measurable_id.prodMap (measurable_polar_angle v))
      exact (lintegral_prod_symm' (μ := angMeas) (ν := angMeas) H hH).symm.trans
        (lintegral_prod H hH.aemeasurable)

private theorem lintegral_stdGauss_polar_pair {G : Space k × Space k → ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ X, ∫⁻ Y, G (X, Y) ∂stdGauss k ∂stdGauss k) =
      ∫⁻ u, ∫⁻ v, ∫⁻ α, ∫⁻ β, G (polar u α, polar v β)
        ∂angMeas ∂angMeas ∂baseMeas k ∂baseMeas k := by
  have houter : Measurable (fun X => ∫⁻ Y, G (X, Y) ∂stdGauss k) :=
    hG.lintegral_prod_right'
  exact (lintegral_stdGauss_polar houter).trans
    (lintegral_congr (μ := baseMeas k) (lintegral_polar_slice hG))

private theorem lintegral_polar_kernel {ρ : ℝ} (hρ : |ρ| < 1) (f g : Space k → ℝ≥0∞)
    (u v : ℝ × (Fin k → ℝ)) :
    (∫⁻ α, ∫⁻ β, f (polar u α) * g (polar v β) * ENNReal.ofReal (mehler ρ (polar u α) (polar v β))
      ∂angMeas ∂angMeas) = ENNReal.ofReal (wRho ρ u v) *
        IkapENN (kap ρ u v) (fun α => f (polar u α)) (fun β => g (polar v β)) := by
  let w := ENNReal.ofReal (wRho ρ u v)
  let A (α β : ℝ) := f (polar u α) * g (polar v β) *
    ENNReal.ofReal (Real.exp (kap ρ u v * Real.cos (α - β)))
  have hw : w ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ = ∫⁻ α, ∫⁻ β, w * A α β ∂angMeas ∂angMeas := by
      refine lintegral_congr fun α => lintegral_congr fun β => ?_
      dsimp only [w, A]
      rw [mehler_polar, ENNReal.ofReal_mul (wRho_pos hρ u v).le]
      exact mul_left_comm _ _ _
    _ = ∫⁻ α, w * (∫⁻ β, A α β ∂angMeas) ∂angMeas :=
      lintegral_congr fun α => lintegral_const_mul' w (A α) hw
    _ = _ := lintegral_const_mul' w _ hw

private theorem measurable_mehler_pair (ρ : ℝ) :
    Measurable (fun p : Space k × Space k => mehler ρ p.1 p.2) := by
  have hnorm : Measurable (fun p : Space k × Space k => normSq p.1 + normSq p.2) :=
    ((measurable_normSq (k := k)).comp measurable_fst).add
      ((measurable_normSq (k := k)).comp measurable_snd)
  unfold mehler
  exact measurable_const.mul (((measurable_const.mul hnorm).neg.div_const _).add
    ((measurable_const.mul (measurable_dot (k := k))).div_const _)).exp

/-- Formulas (3.7) and (3.6): the pairing disintegrated along circular slices. -/
theorem bilinENN_eq_slices {ρ : ℝ} (hρ : |ρ| < 1) {f g : Space k → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    bilinENN ρ f g
      = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (wRho ρ u v) *
          IkapENN (kap ρ u v) (fun α => f (polar u α)) (fun β => g (polar v β))
            ∂baseMeas k ∂baseMeas k := by
  have hfg : Measurable (fun p : Space k × Space k => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hG : Measurable (fun p : Space k × Space k =>
      f p.1 * g p.2 * ENNReal.ofReal (mehler ρ p.1 p.2)) :=
    hfg.mul (measurable_mehler_pair (k := k) ρ).ennreal_ofReal
  unfold bilinENN
  refine (lintegral_mehler hρ hfg).trans ?_
  refine (lintegral_stdGauss_polar_pair hG).trans ?_
  exact lintegral_congr (μ := baseMeas k) fun u =>
    lintegral_congr (μ := baseMeas k) (lintegral_polar_kernel hρ f g u)

private noncomputable def noisePoint (ρ : ℝ) (p : Space k × Space k) : Space k :=
  ρ • p.1 + Real.sqrt (1 - ρ ^ 2) • p.2

private theorem measurable_noisePoint (ρ : ℝ) :
    Measurable (noisePoint ρ : Space k × Space k → Space k) := by
  unfold noisePoint
  fun_prop

private theorem measurePreserving_noisePoint {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    MeasurePreserving (noisePoint ρ) ((stdGauss k).prod (stdGauss k)) (stdGauss k) := by
  refine ⟨measurable_noisePoint ρ, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have hN := measurable_noisePoint (k := k) ρ
  rw [lintegral_map hF hN]
  exact (lintegral_prod (fun p => F (noisePoint ρ p)) (hF.comp hN).aemeasurable).trans
    (lintegral_noise_marginal hρ hF)

private theorem bilinENN_eq_prod (ρ : ℝ) {f g : Space k → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    bilinENN ρ f g = ∫⁻ p, f p.1 * g (noisePoint ρ p) ∂(stdGauss k).prod (stdGauss k) :=
  (lintegral_prod _ ((hf.comp measurable_fst).mul (hg.comp (measurable_noisePoint ρ))).aemeasurable).symm

private theorem integrable_bilin_product {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : Space k → ℝ}
    (hf2 : MemLp f 2 (stdGauss k)) (hg2 : MemLp g 2 (stdGauss k)) :
    Integrable (fun p => f p.1 * g (noisePoint ρ p)) ((stdGauss k).prod (stdGauss k)) :=
  (hf2.comp_measurePreserving measurePreserving_fst).integrable_mul
    (hg2.comp_measurePreserving (measurePreserving_noisePoint hρ))

/-- For nonnegative `L²` functions the extended pairing is finite. -/
theorem bilinENN_lt_top {ρ : ℝ} (hρ : |ρ| < 1) {f g : Space k → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 (stdGauss k)) (hg2 : MemLp g 2 (stdGauss k)) :
    bilinENN ρ (fun p => ENNReal.ofReal (f p)) (fun p => ENNReal.ofReal (g p)) < ⊤ := by
  rw [bilinENN_eq_prod ρ hf.ennreal_ofReal hg.ennreal_ofReal]
  have hfinite := (hasFiniteIntegral_iff_norm _).mp
    (integrable_bilin_product hρ.le hf2 hg2).hasFiniteIntegral
  refine (lintegral_mono fun p => ?_).trans_lt hfinite
  rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.le_norm_self _))
    (ENNReal.ofReal_le_ofReal (Real.le_norm_self _))

/-- For nonnegative `L²` functions the real pairing is the extended one. -/
theorem bilin_eq_toReal {ρ : ℝ} (hρ : |ρ| < 1) {f g : Space k → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp f 2 (stdGauss k)) (hg2 : MemLp g 2 (stdGauss k))
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p) :
    bilin ρ f g
      = (bilinENN ρ (fun p => ENNReal.ofReal (f p)) (fun p => ENNReal.ofReal (g p))).toReal := by
  let F : Space k × Space k → ℝ := fun p => f p.1 * g (noisePoint ρ p)
  have hF : Integrable F ((stdGauss k).prod (stdGauss k)) :=
    integrable_bilin_product hρ.le hf2 hg2
  have hF0 : ∀ p, 0 ≤ F p := fun p => mul_nonneg (hf0 p.1) (hg0 (noisePoint ρ p))
  calc
    bilin ρ f g = ∫ p, F p ∂(stdGauss k).prod (stdGauss k) := by
      rw [integral_prod F hF]
      simp only [bilin, noiseOp, F, noisePoint, integral_const_mul]
    _ = _ := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hF.aestronglyMeasurable,
        bilinENN_eq_prod ρ hf.ennreal_ofReal hg.ennreal_ofReal]
      exact congrArg ENNReal.toReal (lintegral_congr fun p => ENNReal.ofReal_mul (hf0 p.1))

theorem measurable_charFn {E : Set (Space k)} (hE : MeasurableSet E) : Measurable (charFn E) := by
  exact measurable_const.indicator hE

theorem memLp_charFn {E : Set (Space k)} (hE : MeasurableSet E) :
    MemLp (charFn E) 2 (stdGauss k) := by
  exact (memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet

theorem charFn_nonneg (E : Set (Space k)) (p : Space k) : 0 ≤ charFn E p := by
  by_cases hp : p ∈ E <;> simp [charFn, hp]

theorem charFn_le_one (E : Set (Space k)) (p : Space k) : charFn E p ≤ 1 := by
  by_cases hp : p ∈ E <;> simp [charFn, hp]

private theorem bilin_charFn_eq_toReal {ρ : ℝ} (hρ : |ρ| < 1) {E H : Set (Space k)}
    (hE : MeasurableSet E) (hH : MeasurableSet H) :
    bilin ρ (charFn E) (charFn H) = (bilinENN ρ (fun p => ENNReal.ofReal (charFn E p))
      (fun p => ENNReal.ofReal (charFn H p))).toReal :=
  bilin_eq_toReal hρ (measurable_charFn hE) (measurable_charFn hH)
    (memLp_charFn hE) (memLp_charFn hH) (charFn_nonneg E) (charFn_nonneg H)

/-- For sets, `0 ≤ 𝓑_ρ(𝟙_E, 𝟙_H) ≤ 1`. -/
theorem bilin_charFn_mem_Icc {ρ : ℝ} (hρ : |ρ| < 1) {E H : Set (Space k)}
    (hE : MeasurableSet E) (hH : MeasurableSet H) :
    bilin ρ (charFn E) (charFn H) ∈ Icc (0 : ℝ) 1 := by
  rw [bilin_charFn_eq_toReal hρ hE hH]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : bilinENN ρ (fun p => ENNReal.ofReal (charFn E p))
      (fun p => ENNReal.ofReal (charFn H p)) ≤ 1 := by
    rw [bilinENN_eq_prod ρ (measurable_charFn hE).ennreal_ofReal (measurable_charFn hH).ennreal_ofReal]
    calc
      _ ≤ ∫⁻ _ : Space k × Space k, 1 ∂(stdGauss k).prod (stdGauss k) := by
        refine lintegral_mono fun p => ?_
        simpa only [one_mul] using mul_le_mul'
          (ENNReal.ofReal_le_one.mpr (charFn_le_one E p.1))
          (ENNReal.ofReal_le_one.mpr (charFn_le_one H (noisePoint ρ p)))
      _ = 1 := by simp
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hle

theorem measurable_rot (θ : ℝ) : Measurable (rot θ : Space k → Space k) := by
  unfold rot
  fun_prop

/-- The Gaussian measure is invariant under the rotations `R_θ`. -/
theorem stdGauss_map_rot (θ : ℝ) : (stdGauss k).map (rot θ) = stdGauss k := by
  have hvol : MeasurePreserving (rot θ : Space k → Space k) volume volume :=
    (rotation (Circle.exp θ)).measurePreserving.prod (MeasurePreserving.id volume)
  have hn (p : Space k) : normSq (rot θ p) = normSq p := by
    simp only [normSq, rot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let w : Space k → ℝ≥0∞ := fun p => ENNReal.ofReal (gaussDensity k p)
  have hw : Measurable w := by
    dsimp only [w, gaussDensity]
    exact (measurable_const.mul (measurable_normSq.neg.div_const 2).exp).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_rot θ), stdGauss_eq_withDensity k]
  change (∫⁻ p, F (rot θ p) ∂volume.withDensity w) = ∫⁻ p, F p ∂volume.withDensity w
  have hFR : Measurable (fun p => F (rot θ p)) := hF.comp (measurable_rot θ)
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hFR, lintegral_withDensity_eq_lintegral_mul _ hw hF]
  calc
    _ = ∫⁻ p, (w * F) (rot θ p) := by
      exact lintegral_congr fun p => by simp only [Pi.mul_apply, w, gaussDensity, hn]
    _ = _ := hvol.lintegral_comp (hw.mul hF)

private theorem rot_noisePoint (θ ρ : ℝ) (p : Space k × Space k) :
    rot θ (noisePoint ρ p) = noisePoint ρ (rot θ p.1, rot θ p.2) := by
  apply Prod.ext
  · change Complex.exp (θ * Complex.I) * (ρ • p.1.1 + Real.sqrt (1 - ρ ^ 2) • p.2.1) =
      ρ • (Complex.exp (θ * Complex.I) * p.1.1) +
        Real.sqrt (1 - ρ ^ 2) • (Complex.exp (θ * Complex.I) * p.2.1)
    rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
  · rfl

/-- Simultaneous rotation invariance of the pairing. -/
theorem bilinENN_rot (ρ θ : ℝ) {f g : Space k → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    bilinENN ρ (fun p => f (rot θ p)) (fun p => g (rot θ p)) = bilinENN ρ f g := by
  have hrot : MeasurePreserving (rot θ) (stdGauss k) (stdGauss k) :=
    ⟨measurable_rot θ, stdGauss_map_rot θ⟩
  let F : Space k × Space k → ℝ≥0∞ := fun p => f p.1 * g (noisePoint ρ p)
  have hF : Measurable F :=
    (hf.comp measurable_fst).mul (hg.comp (measurable_noisePoint ρ))
  have hfr : Measurable (fun p => f (rot θ p)) := hf.comp hrot.measurable
  have hgr : Measurable (fun p => g (rot θ p)) := hg.comp hrot.measurable
  rw [bilinENN_eq_prod ρ hfr hgr, bilinENN_eq_prod ρ hf hg]
  calc
    _ = ∫⁻ p, F (Prod.map (rot θ) (rot θ) p) ∂(stdGauss k).prod (stdGauss k) :=
      lintegral_congr fun p => by simp only [F, Prod.map, rot_noisePoint]
    _ = _ := (hrot.prod hrot).lintegral_comp hF

/-- The pairing depends only on the almost-everywhere classes. -/
theorem bilinENN_congr_ae {ρ : ℝ} (hρ : |ρ| < 1) {f f' g g' : Space k → ℝ≥0∞}
    (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g) (hg' : Measurable g')
    (hff : f =ᵐ[stdGauss k] f') (hgg : g =ᵐ[stdGauss k] g') :
    bilinENN ρ f g = bilinENN ρ f' g' := by
  rw [bilinENN_eq_prod ρ hf hg, bilinENN_eq_prod ρ hf' hg']
  apply lintegral_congr_ae
  have hfst : MeasurePreserving Prod.fst ((stdGauss k).prod (stdGauss k)) (stdGauss k) :=
    measurePreserving_fst
  filter_upwards [hfst.quasiMeasurePreserving.ae_eq_comp hff,
    (measurePreserving_noisePoint hρ.le).quasiMeasurePreserving.ae_eq_comp hgg] with p hp hq
  exact congrArg₂ (· * ·) hp hq

/-- Set version of invariance under changes on null sets. -/
theorem noiseStab_congr_ae {ρ : ℝ} (hρ : |ρ| < 1) {E E' : Set (Space k)}
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (h : E =ᵐ[stdGauss k] E') :
    noiseStab ρ E = noiseStab ρ E' := by
  have hchar : charFn E =ᵐ[stdGauss k] charFn E' :=
    indicator_eventuallyEq (f := fun _ => (1 : ℝ)) Filter.EventuallyEq.rfl h
  have heq : (fun p => ENNReal.ofReal (charFn E p)) =ᵐ[stdGauss k]
      (fun p => ENNReal.ofReal (charFn E' p)) :=
    hchar.mono fun _ hp => congrArg ENNReal.ofReal hp
  have h₁ := (measurable_charFn hE).ennreal_ofReal
  have h₂ := (measurable_charFn hE').ennreal_ofReal
  unfold noiseStab
  rw [bilin_charFn_eq_toReal hρ hE hE, bilin_charFn_eq_toReal hρ hE' hE']
  exact congrArg ENNReal.toReal (bilinENN_congr_ae hρ h₁ h₂ h₁ h₂ heq heq)

private theorem rot_neg_rot (θ : ℝ) (p : Space k) : rot (-θ) (rot θ p) = p := by
  have hexp : Complex.exp ((-θ : ℝ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]
  apply Prod.ext
  · change Complex.exp ((-θ : ℝ) * Complex.I) * (Complex.exp (θ * Complex.I) * p.1) = p.1
    rw [← mul_assoc, hexp, one_mul]
  · rfl

private theorem rot_image_eq_preimage (θ : ℝ) (E : Set (Space k)) :
    rot θ '' E = rot (-θ) ⁻¹' E := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change rot (-θ) (rot θ q) ∈ E
    rwa [rot_neg_rot]
  · intro hp
    refine ⟨rot (-θ) p, hp, ?_⟩
    simpa only [neg_neg] using rot_neg_rot (-θ) p

private theorem charFn_rot_image (θ : ℝ) (E : Set (Space k)) :
    charFn (rot θ '' E) = fun p => charFn E (rot (-θ) p) := by
  rw [rot_image_eq_preimage θ E]
  exact funext fun p => Set.indicator_comp_right (s := E) (rot (-θ))
    (g := fun _ => (1 : ℝ)) (x := p)

/-- For sets, `F_ρ(R_θ E) = F_ρ(E)`. -/
theorem noiseStab_rot_image {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) {E : Set (Space k)}
    (hE : MeasurableSet E) : noiseStab ρ (rot θ '' E) = noiseStab ρ E := by
  have hImage : MeasurableSet (rot θ '' E) := by
    rw [rot_image_eq_preimage]
    exact hE.preimage (measurable_rot (-θ))
  let F (p : Space k) := ENNReal.ofReal (charFn E p)
  let G (p : Space k) := ENNReal.ofReal (charFn (rot θ '' E) p)
  have hG : G = fun p => F (rot (-θ) p) :=
    congrArg (fun q : Space k → ℝ => fun p => ENNReal.ofReal (q p)) (charFn_rot_image θ E)
  have hF : Measurable F := (measurable_charFn hE).ennreal_ofReal
  calc
    noiseStab ρ (rot θ '' E) = (bilinENN ρ G G).toReal := bilin_charFn_eq_toReal hρ hImage hImage
    _ = (bilinENN ρ (fun p => F (rot (-θ) p)) (fun p => F (rot (-θ) p))).toReal :=
      congrArg (fun q => (bilinENN ρ q q).toReal) hG
    _ = (bilinENN ρ F F).toReal := congrArg ENNReal.toReal (bilinENN_rot ρ (-θ) hF hF)
    _ = noiseStab ρ E := (bilin_charFn_eq_toReal hρ hE hE).symm

theorem measurableSet_rot_image (θ : ℝ) {E : Set (Space k)} (hE : MeasurableSet E) :
    MeasurableSet (rot θ '' E) := by
  rw [rot_image_eq_preimage]
  exact hE.preimage (measurable_rot (-θ))

end NoiseStability
