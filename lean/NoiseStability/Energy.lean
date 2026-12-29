import NoiseStability.Distribution
import NoiseStability.Theorem12
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Noise sensitivity and fractional Gaussian energy

Section 7 uses the Ornstein–Uhlenbeck semigroup at correlation `exp (-t)`.
The fractional energy comparison is supplementary. It uses the semigroup
integral. We allow infinite energy. The spectral representation via
Hermite coefficients is not needed for this comparison.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

variable {k : ℕ}

/-- The noise sensitivity in §7.1, half the probability of disagreement. -/
def noiseSensitivity (t : ℝ) (E : Set (Space k)) : ℝ :=
  (stdGauss k).real E - noiseStab (Real.exp (-t)) E

/-- The gap `‖f‖₂² - ⟨f, P_t f⟩` in the fractional energy integral. -/
def timeGap (t : ℝ) (f : Space k → ℝ) : ℝ :=
  (∫ x, f x ^ 2 ∂stdGauss k) - bilin (Real.exp (-t)) f f

/-- The time-dependent energy. -/
def timeEnergy (t : ℝ) (f : Space k → ℝ) : ℝ := timeGap t f / t

/-- The integrand of the fractional energy, with respect to Lebesgue measure in time. -/
def fractionalIntegrand (s : ℝ) (f : Space k → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (timeGap t f / t ^ (1 + s))

/-- The semigroup integral for the supplementary fractional energy, for `0 < s < 1`. -/
def fractionalEnergy (s : ℝ) (f : Space k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s / Real.Gamma (1 - s)) * ∫⁻ t in Ioi (0 : ℝ), fractionalIntegrand s f t

private theorem abs_exp_neg_lt_one {t : ℝ} (ht : 0 < t) : |Real.exp (-t)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr ht

private def coupledPoint (r : ℝ) (p : Space k × Space k) : Space k :=
  r • p.1 + √(1 - r ^ 2) • p.2

private theorem coupledPoint_preserving {r : ℝ} (hr : |r| ≤ 1) :
    MeasurePreserving (coupledPoint r) ((stdGauss k).prod (stdGauss k)) (stdGauss k) := by
  have hm : Measurable (coupledPoint r : Space k × Space k → Space k) := by
    unfold coupledPoint
    fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm]
  exact (lintegral_prod (fun p => F (coupledPoint r p)) (hF.comp hm).aemeasurable).trans
    (lintegral_noise_marginal hr hF)

private theorem square_marginal {f : Space k → ℝ} (hf : Measurable f)
    {T : Space k × Space k → Space k}
    (hT : MeasurePreserving T ((stdGauss k).prod (stdGauss k)) (stdGauss k)) :
    (∫ p, f (T p) ^ 2 ∂(stdGauss k).prod (stdGauss k)) = ∫ x, f x ^ 2 ∂stdGauss k := by
  have hm : Measurable (fun x => f x ^ 2) := hf.pow_const _
  rw [← integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable, hT.map_eq]

/-- Twice the gap is the mean square increment across the Gaussian coupling. -/
theorem timeGap_eq_increment {t : ℝ} (ht : 0 < t) {f : Space k → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 (stdGauss k)) :
    2 * timeGap t f = ∫ p : Space k × Space k,
      (f p.1 - f (Real.exp (-t) • p.1 + √(1 - Real.exp (-t) ^ 2) • p.2)) ^ 2
        ∂(stdGauss k).prod (stdGauss k) := by
  let μ := (stdGauss k).prod (stdGauss k)
  let r := Real.exp (-t)
  let T : Space k × Space k → Space k := coupledPoint r
  have hfst : MeasurePreserving Prod.fst μ (stdGauss k) := measurePreserving_fst
  have hT : MeasurePreserving T μ (stdGauss k) :=
    coupledPoint_preserving (abs_exp_neg_lt_one ht).le
  have h₁ := hf2.comp_measurePreserving hfst
  have h₂ := hf2.comp_measurePreserving hT
  have hi : Integrable (fun p => f p.1 * f (T p)) μ := h₁.integrable_mul h₂
  have hbilin : (∫ p, f p.1 * f (T p) ∂μ) = bilin r f f := by
    rw [integral_prod _ hi]
    simp only [bilin, noiseOp, T, coupledPoint, integral_const_mul]
  change 2 * timeGap t f = ∫ p, (f p.1 - f (T p)) ^ 2 ∂μ
  have hs : (fun p => (f p.1 - f (T p)) ^ 2) =
      fun p => (f p.1 ^ 2 + f (T p) ^ 2) - 2 * (f p.1 * f (T p)) := by
    funext p
    ring
  have hi₁ : Integrable (fun p => f p.1 ^ 2) μ := h₁.integrable_sq
  have hi₂ : Integrable (fun p => f (T p) ^ 2) μ := h₂.integrable_sq
  have hi₃ : Integrable (fun p => f p.1 ^ 2 + f (T p) ^ 2) μ := hi₁.add hi₂
  rw [hs, integral_sub hi₃ (hi.const_mul 2), integral_add hi₁ hi₂,
    integral_const_mul, hbilin, square_marginal hf hfst, square_marginal hf hT]
  unfold timeGap r
  ring

/-- Nonnegativity before conversion to an extended nonnegative real. -/
theorem timeGap_nonneg {t : ℝ} (ht : 0 < t) {f : Space k → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 (stdGauss k)) : 0 ≤ timeGap t f := by
  have h : 0 ≤ 2 * timeGap t f := by
    rw [timeGap_eq_increment ht hf hf2]
    exact integral_nonneg fun _ => sq_nonneg _
  linarith

theorem fractionalIntegrand_toReal (s : ℝ) {t : ℝ} (ht : 0 < t) {f : Space k → ℝ}
    (hf : Measurable f) (hf2 : MemLp f 2 (stdGauss k)) :
    (fractionalIntegrand s f t).toReal = timeGap t f / t ^ (1 + s) :=
  ENNReal.toReal_ofReal (div_nonneg (timeGap_nonneg ht hf hf2)
    (Real.rpow_pos_of_pos ht _).le)

theorem timeGap_charFn (t : ℝ) {E : Set (Space k)} (hE : MeasurableSet E) :
    timeGap t (charFn E) = noiseSensitivity t E := by
  have hs : (fun x => charFn E x ^ 2) = charFn E := by
    funext x
    by_cases h : x ∈ E <;> simp [charFn, h]
  rw [timeGap, hs, charFn, integral_indicator hE, setIntegral_one_eq_measureReal]
  rfl

theorem noiseSensitivity_nonneg {t : ℝ} (ht : 0 < t) {E : Set (Space k)}
    (hE : MeasurableSet E) : 0 ≤ noiseSensitivity t E := by
  rw [← timeGap_charFn t hE]
  exact timeGap_nonneg ht (measurable_charFn hE) (memLp_charFn hE)

private theorem smooth_compl (r : ℝ) {E : Set (Space k)} (hE : MeasurableSet E)
    (x : Space k) :
    noiseOp r (charFn Eᶜ) x = 1 - noiseOp r (charFn E) x := by
  let T (z : Space k) := r • x + √(1 - r ^ 2) • z
  have hm : Measurable T := by unfold T; fun_prop
  have hi : Integrable (fun z => charFn E (T z)) (stdGauss k) :=
    memLp_one_iff_integrable.mp (memLp_of_bounded
      (ae_of_all _ fun z => ⟨charFn_nonneg E (T z), charFn_le_one E (T z)⟩)
      ((measurable_charFn hE).comp hm).aestronglyMeasurable 1)
  have he : (fun z => charFn Eᶜ (T z)) = fun z => 1 - charFn E (T z) := by
    funext z
    by_cases hz : T z ∈ E <;> simp [charFn, hz]
  change (∫ z, charFn Eᶜ (T z) ∂stdGauss k) = _
  rw [he, integral_sub (integrable_const _) hi]
  simp [noiseOp, T]

/-- Both integral identities for the noise sensitivity in §7.1. -/
theorem noiseSensitivity_identities {t : ℝ} (ht : 0 < t)
    {E : Set (Space k)} (hE : MeasurableSet E) :
    noiseSensitivity t E = (∫ x in E, noiseOp (Real.exp (-t)) (charFn Eᶜ) x ∂stdGauss k) ∧
    noiseSensitivity t E = (1 / 2 : ℝ) *
      ∫ x, |noiseOp (Real.exp (-t)) (charFn E) x - charFn E x| ∂stdGauss k := by
  let r := Real.exp (-t)
  let g := noiseOp r (charFn E)
  let μ := (stdGauss k).prod (stdGauss k)
  let T : Space k × Space k → Space k := coupledPoint r
  have hT : MeasurePreserving T μ (stdGauss k) :=
    coupledPoint_preserving (abs_exp_neg_lt_one ht).le
  have hi : Integrable (fun p => charFn E (T p)) μ :=
    (memLp_charFn hE |>.comp_measurePreserving hT).integrable (by norm_num)
  have hg : Integrable g (stdGauss k) := hi.integral_prod_left
  have hmass : (∫ x, g x ∂stdGauss k) = (stdGauss k).real E := by
    change (∫ x, ∫ z, charFn E (T (x, z)) ∂stdGauss k ∂stdGauss k) = _
    rw [← integral_prod _ hi, ← integral_map hT.measurable.aemeasurable
      (measurable_charFn hE).aestronglyMeasurable, hT.map_eq, charFn, integral_indicator hE,
      setIntegral_one_eq_measureReal]
  have hpair : noiseStab r E = ∫ x in E, g x ∂stdGauss k := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change charFn E x * g x = E.indicator g x
    by_cases hx : x ∈ E <;> simp [charFn, hx]
  have hns : noiseSensitivity t E = ∫ x in E, 1 - g x ∂stdGauss k := by
    rw [integral_sub (integrable_const _) hg.integrableOn, setIntegral_one_eq_measureReal, ← hpair]
    rfl
  constructor
  · simp only [smooth_compl _ hE]
    exact hns
  · have hpos (S : Set (Space k)) (x : Space k) : 0 ≤ noiseOp r (charFn S) x :=
      integral_nonneg fun _ => charFn_nonneg _ _
    have hl : (fun x => |g x - charFn E x|) =
        fun x => g x + E.indicator (fun y => 1 - 2 * g y) x := by
      funext x
      by_cases hx : x ∈ E
      · have hb : 0 ≤ 1 - g x := (smooth_compl r hE x) ▸ hpos Eᶜ x
        rw [show charFn E x = 1 from indicator_of_mem hx _, indicator_of_mem hx,
          abs_of_nonpos (by linarith : g x - 1 ≤ 0)]
        ring
      · simp [charFn, hx, abs_of_nonneg (show 0 ≤ g x from hpos E x)]
    have hi' : Integrable (fun y => 1 - 2 * g y) (stdGauss k) :=
      (integrable_const _).sub (hg.const_mul 2)
    change (stdGauss k).real E - noiseStab r E =
      1 / 2 * ∫ x, |g x - charFn E x| ∂stdGauss k
    rw [hl, integral_add hg (hi'.indicator hE), hmass, integral_indicator hE,
      integral_sub (integrable_const _) (hg.integrableOn.const_mul 2),
      integral_const_mul, setIntegral_one_eq_measureReal, hpair]
    ring

/-- Noise sensitivity comparison in the proof of Corollary 7.1. -/
theorem noiseSensitivity_starSet_le (hR : CircleRiesz) {t : ℝ} (ht : 0 < t)
    {E : Set (Space k)} (hE : MeasurableSet E) (hs : AntipodalSymm (charFn E)) :
    noiseSensitivity t (starSet E) ≤ noiseSensitivity t E := by
  unfold noiseSensitivity
  rw [measureReal_def, stdGauss_starSet hE]
  exact sub_le_sub_left (bilin_charFn_le hR hE hE hs hs (abs_exp_neg_lt_one ht)) _

theorem timeGap_starFn_le (hR : CircleRiesz) {t : ℝ} (ht : 0 < t)
    {f : Space k → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f) :
    timeGap t (starFn f) ≤ timeGap t f := by
  have heq : (∫ x, starFn f x ^ 2 ∂stdGauss k) = ∫ x, f x ^ 2 ∂stdGauss k :=
    ((starFn_identDistrib hf hf0 hf2 hs).comp (u := fun x : ℝ => x ^ 2) (by fun_prop)).integral_eq
  unfold timeGap
  rw [heq]
  exact sub_le_sub_left
    (bilin_le_bilin_starFn hR hf hf hf2 hf2 hf0 hf0 hs hs (abs_exp_neg_lt_one ht)) _

/-- Supplementary time energy inequality. -/
theorem timeEnergy_starFn_le (hR : CircleRiesz) {t : ℝ} (ht : 0 < t)
    {f : Space k → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f) :
    timeEnergy t (starFn f) ≤ timeEnergy t f :=
  div_le_div_of_nonneg_right (timeGap_starFn_le hR ht hf hf0 hf2 hs) ht.le

/-- Supplementary comparison for the semigroup integral. -/
theorem fractionalEnergy_starFn_le (hR : CircleRiesz) {s : ℝ} (_hs0 : 0 < s) (_hs1 : s < 1)
    {f : Space k → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f) :
    fractionalEnergy s (starFn f) ≤ fractionalEnergy s f := by
  apply mul_le_mul_right _ _
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (timeGap_starFn_le hR ht hf hf0 hf2 hs) (Real.rpow_pos_of_pos ht _).le)

/-- Finiteness of the semigroup energy is preserved by rearrangement. -/
theorem fractionalEnergy_starFn_lt_top (hR : CircleRiesz) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : Space k → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f) (hfin : fractionalEnergy s f < ∞) :
    fractionalEnergy s (starFn f) < ∞ :=
  (fractionalEnergy_starFn_le hR hs0 hs1 hf hf0 hf2 hs).trans_lt hfin

/-- Set version of the semigroup integral. -/
theorem fractionalEnergy_charFn (s : ℝ) {E : Set (Space k)} (hE : MeasurableSet E) :
    fractionalEnergy s (charFn E) = ENNReal.ofReal (s / Real.Gamma (1 - s)) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (noiseSensitivity t E / t ^ (1 + s)) := by
  simp only [fractionalEnergy, fractionalIntegrand, timeGap_charFn _ hE]

theorem measurable_timeGap {f : Space k → ℝ} (hf : Measurable f) :
    Measurable (fun t => timeGap t f) := by
  have hm : Measurable fun p : (ℝ × Space k) × Space k =>
      f (Real.exp (-p.1.1) • p.1.2 + √(1 - Real.exp (-p.1.1) ^ 2) • p.2) :=
    hf.comp (by fun_prop)
  have hn : Measurable fun p : ℝ × Space k => noiseOp (Real.exp (-p.1)) f p.2 :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := stdGauss k)).measurable
  have hb : Measurable (fun t => bilin (Real.exp (-t)) f f) :=
    (((hf.comp measurable_snd).mul hn).stronglyMeasurable.integral_prod_right'
      (ν := stdGauss k)).measurable
  exact measurable_const.sub hb

theorem measurable_fractionalIntegrand (s : ℝ) {f : Space k → ℝ} (hf : Measurable f) :
    Measurable (fractionalIntegrand s f) :=
  ((measurable_timeGap hf).div (measurable_id.pow_const (1 + s))).ennreal_ofReal

/-- At finite energy, equality implies equality of the gaps at almost every positive time. -/
theorem ae_timeGap_eq_of_fractionalEnergy_eq (hR : CircleRiesz) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {f : Space k → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf2 : MemLp f 2 (stdGauss k)) (hs : AntipodalSymm f)
    (hfin : fractionalEnergy s f < ∞) (heq : fractionalEnergy s (starFn f) = fractionalEnergy s f) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), timeGap t (starFn f) = timeGap t f := by
  have hc : ENNReal.ofReal (s / Real.Gamma (1 - s)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos hs0 (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)))).ne'
  have hlt : fractionalEnergy s (starFn f) < ∞ := heq.trans_lt hfin
  have hne : (∫⁻ t in Ioi (0 : ℝ), fractionalIntegrand s (starFn f) t) ≠ ∞ := by
    intro ht
    rw [fractionalEnergy, ht, ENNReal.mul_top hc] at hlt
    exact lt_irrefl _ hlt
  have hle : fractionalIntegrand s (starFn f) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fractionalIntegrand s f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (timeGap_starFn_le hR ht hf hf0 hf2 hs) (Real.rpow_pos_of_pos ht _).le)
  rw [fractionalEnergy, fractionalEnergy, ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top] at heq
  have hae := (lintegral_eq_iff_ae_eq_of_ae_le hne
    (measurable_fractionalIntegrand s hf).aemeasurable hle).mp heq
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht hpos
  have hd := congrArg ENNReal.toReal ht
  rw [fractionalIntegrand_toReal s hpos (measurable_starFn hf) (memLp_starFn hf hf0 hf2),
    fractionalIntegrand_toReal s hpos hf hf2,
    div_left_inj₀ (Real.rpow_pos_of_pos hpos (1 + s)).ne'] at hd
  exact hd

/-- Supplementary equality case for sets of finite fractional energy. -/
theorem fractionalEnergy_rigidity (hR : CircleRiesz) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E : Set (Space k)} (hE : MeasurableSet E) (hs : AntipodalSymm (charFn E))
    (hfin : fractionalEnergy s (charFn E) < ∞) :
    fractionalEnergy s (charFn (starSet E)) = fractionalEnergy s (charFn E) ↔
      ∃ θ : ℝ, E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k)) := by
  have hgap (t : ℝ) : timeGap t (charFn (starSet E)) = timeGap t (charFn E) ↔
      noiseStab (Real.exp (-t)) E = noiseStab (Real.exp (-t)) (starSet E) := by
    rw [timeGap_charFn t (measurableSet_starSet hE), timeGap_charFn t hE,
      noiseSensitivity, noiseSensitivity, measureReal_def, measureReal_def, stdGauss_starSet hE]
    constructor <;> intro h <;> linarith
  constructor
  · intro heq
    rw [← starFn_charFn] at heq
    have hae := ae_timeGap_eq_of_fractionalEnergy_eq hR hs0 hs1
      (measurable_charFn hE) (charFn_nonneg E) (memLp_charFn hE) hs hfin heq
    rw [starFn_charFn] at hae
    obtain ⟨t, ht, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioi (0 : ℝ)) ≠ 0 by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero) hae
    exact (theorem_1_2 hR k E (Real.exp (-t)) hE hs
      (abs_pos.mpr (Real.exp_pos _).ne') (abs_exp_neg_lt_one ht)).mp ((hgap t).mp he)
  · rintro ⟨θ, hθ⟩
    unfold fractionalEnergy
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have he := (hgap t).mpr (noiseStab_eq_of_ae_eq_rot hE (abs_exp_neg_lt_one ht) hθ)
    simp only [fractionalIntegrand, he]

end NoiseStability
