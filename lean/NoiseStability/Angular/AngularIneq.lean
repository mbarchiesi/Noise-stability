import NoiseStability.Angular.Star
import NoiseStability.Angular.Doubling
import NoiseStability.Angular.Moments
import NoiseStability.Angular.Bathtub

/-!
# The angular inequalities (Lemma 3.1 and Lemma 4.2)

Everything here follows from the lemmas already available in `Star`, `Doubling`, `Moments`,
`Bathtub` and `Kernel`, plus the assumed inequality `CircleRiesz`.

* Lemma 3.1: `Ikap_eq_dbl` writes `I_κ(a, b)` as a double integral of `dbl a`, `dbl b` against
  `hker κ (cos (q - p))`. Apply `CircleRiesz` with `h = hker κ`. By `starAng_eq_symmDecr_dbl`
  and `dbl_periodic`, `dbl (starAng a) = symmDecr (dbl a)`, and `isSlice_starAng` lets
  `Ikap_eq_dbl` be applied to the rearranged slices.
* Lemma 4.2: expand `hker κ w = 1 + κ²/4 (1 + w) + Gker κ w`. By `integral_doubling` each term
  is an integral in the original angles. The constant terms depend only on the masses. The
  cosine term is `Re(ζ(A) conj ζ(B))` by `integral_cos_two_sub`, equal to `τ τ` for centred
  double arcs by `zeta_dblArc`. The `Gker` term increases under rearrangement by
  `CircleRiesz` with `h = Gker κ`; it lies between `0` and `σ(A) σ(B) (cosh κ - 1 - κ²/2)`.
-/

open MeasureTheory Set Real

namespace NoiseStability

/-- The indicator of a subset of the circle, as a real function. -/
noncomputable abbrev ind (A : Set ℝ) : ℝ → ℝ := A.indicator fun _ => (1 : ℝ)

/-- The indicator of a double arc satisfies the standing hypotheses on slices. -/
theorem isSlice_ind_dblArc (θ m : ℝ) : IsSlice (ind (dblArc θ m)) := by
  have hArc := measurableSet_dblArc θ m
  have hπ : Function.Periodic (ind (dblArc θ m)) π := by
    intro x
    have hmem : x + π ∈ dblArc θ m ↔ x ∈ dblArc θ m := by
      change Real.arccos |Real.cos (x + π - θ)| < π * m / 2 ↔
        Real.arccos |Real.cos (x - θ)| < π * m / 2
      rw [show x + π - θ = x - θ + π by ring, Real.cos_add_pi, abs_neg]
    by_cases hx : x ∈ dblArc θ m
    · simp [ind, hx, hmem.mpr hx]
    · simp [ind, hx, mt hmem.mp hx]
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (2 * π)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine ⟨measurable_const.indicator hArc, indicator_nonneg (fun _ _ => zero_le_one), ?_,
    hi.indicator hArc, ae_of_all _ hπ⟩
  simpa only [two_mul] using hπ.add_period hπ

private theorem integrableOn_dbl {a : ℝ → ℝ} (ha : IsSlice a) :
    IntegrableOn (dbl a) (Ioc (-π) π) := by
  have hhalf : IntervalIntegrable a volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      (ha.integrable.mono_set (Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))
  have hscale : IntervalIntegrable (fun q => a (q / 2)) volume 0 (2 * π) := by
    simpa only [div_eq_inv_mul, inv_inv, mul_zero] using
      hhalf.comp_mul_left (c := (2 : ℝ)⁻¹)
  have hperiod : IntervalIntegrable (dbl a) volume 0 (2 * π) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
    refine hscale.1.congr_fun (fun q hq => ?_) measurableSet_Ioc
    rw [dbl, (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa only [zero_add] using hq)]
  exact ((dbl_periodic a).intervalIntegrable₀ Real.two_pi_pos.ne' hperiod (-π) π).1

private theorem dbl_starAng {a : ℝ → ℝ} (ha : IsSlice a) :
    dbl (starAng a) = symmDecr (dbl a) := by
  funext q
  rw [dbl, starAng_eq_symmDecr_dbl ha,
    show 2 * (toIocMod Real.two_pi_pos 0 q / 2) = toIocMod Real.two_pi_pos 0 q by ring]
  unfold symmDecr
  rw [← self_sub_toIocDiv_zsmul Real.two_pi_pos 0 q, Real.cos_periodic.sub_zsmul_eq]

private noncomputable def foldedIntegral (K : ℝ → ℝ) (a b : ℝ → ℝ) : ℝ :=
  ∫ α, ∫ β, a α * b β * K (Real.cos (2 * α - 2 * β)) ∂angMeas ∂angMeas

private theorem foldedIntegral_le_starAng (hR : CircleRiesz) {a b K : ℝ → ℝ}
    (ha : IsSlice a) (hb : IsSlice b) (hK : Continuous K)
    (hmono : MonotoneOn K (Icc (-1) 1)) (hnonneg : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ K u) :
    foldedIntegral K a b ≤ foldedIntegral K (starAng a) (starAng b) := by
  unfold foldedIntegral
  rw [integral_doubling ha hb hK, integral_doubling (isSlice_starAng ha) (isSlice_starAng hb) hK,
    dbl_starAng ha, dbl_starAng hb]
  exact mul_le_mul_of_nonneg_left
    (hR (dbl a) (dbl b) K (dbl_periodic a) (dbl_periodic b) (fun _ => ha.nonneg _)
      (fun _ => hb.nonneg _) (integrableOn_dbl ha) (integrableOn_dbl hb)
      hK.measurable hmono hnonneg) (sq_nonneg _)

private theorem Ikap_eq_foldedIntegral (κ : ℝ) {a b : ℝ → ℝ} (ha : IsSlice a) (hb : IsSlice b) :
    Ikap κ a b = foldedIntegral (hker κ) a b := by
  rw [foldedIntegral, integral_doubling ha hb (hker_continuous κ), Ikap_eq_dbl κ ha hb]

/-- Lemma 3.1, inequality (3.2). -/
theorem Ikap_le_Ikap_starAng (hR : CircleRiesz) (κ : ℝ) {a b : ℝ → ℝ}
    (ha : IsSlice a) (hb : IsSlice b) :
    Ikap κ a b ≤ Ikap κ (starAng a) (starAng b) := by
  rw [Ikap_eq_foldedIntegral κ ha hb, Ikap_eq_foldedIntegral κ (isSlice_starAng ha) (isSlice_starAng hb)]
  exact foldedIntegral_le_starAng hR ha hb (hker_continuous κ) (hker_monotoneOn κ)
    (fun u _ => hker_nonneg κ u)

/-- Second inequality of (4.3). -/
theorem tau_mul_tau_sub_re_nonneg {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    0 ≤ tau (mass A) * tau (mass B) - (zeta A * (starRingEnd ℂ) (zeta B)).re := by
  apply sub_nonneg.mpr
  calc
    _ ≤ ‖zeta A * (starRingEnd ℂ) (zeta B)‖ := Complex.re_le_norm _
    _ = ‖zeta A‖ * ‖zeta B‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ _ := mul_le_mul (norm_zeta_le_tau hA) (norm_zeta_le_tau hB) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_zeta_le_tau hA))

private theorem integral_ind_mul {A : Set ℝ} (hA : MeasurableSet A) (f : ℝ → ℝ) :
    (∫ x, ind A x * f x ∂angMeas) = ∫ x in A, f x ∂angMeas := by
  rw [← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simpa only [ind, one_mul] using (indicator_mul_left A (fun _ => (1 : ℝ)) f (i := x)).symm

private theorem integral_integral_ind {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : ℝ → ℝ → ℝ) :
    (∫ x, ∫ y, ind A x * ind B y * f x y ∂angMeas ∂angMeas) =
      ∫ x in A, ∫ y in B, f x y ∂angMeas ∂angMeas := by
  simp_rw [mul_assoc, integral_const_mul, integral_ind_mul hB]
  exact integral_ind_mul hA _

private noncomputable def angularRemainder (κ : ℝ) (A B : Set ℝ) : ℝ :=
  ∫ x in A, ∫ y in B, Gker κ (Real.cos (2 * x - 2 * y)) ∂angMeas ∂angMeas

private theorem Ikap_ind_expand (κ : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAs : IsSlice (ind A)) (hBs : IsSlice (ind B)) :
    Ikap κ (ind A) (ind B) =
      (1 + κ ^ 2 / 4) * (mass A * mass B) +
        κ ^ 2 / 4 * (zeta A * (starRingEnd ℂ) (zeta B)).re + angularRemainder κ A B := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  let c := κ ^ 2 / 4
  let f (z : ℝ × ℝ) := Real.cos (2 * z.1 - 2 * z.2)
  let μ := angMeas.restrict A
  let ν := angMeas.restrict B
  have hfcont : Continuous f := by dsimp only [f]; fun_prop
  have hf : Integrable f (μ.prod ν) :=
    Integrable.of_bound hfcont.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hg : Integrable (fun z => Gker κ (f z)) (μ.prod ν) :=
    Integrable.of_bound ((Gker_continuous κ).comp hfcont).aestronglyMeasurable
      (Real.cosh κ - 1 - κ ^ 2 / 2) (ae_of_all _ fun z => by
        have hz : f z ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc _
        rw [Real.norm_eq_abs, abs_of_nonneg (Gker_nonneg κ hz)]
        exact Gker_le κ hz)
  have hsum : Integrable (fun z => 1 + c + c * f z) (μ.prod ν) :=
    (integrable_const (1 + c)).add (hf.const_mul c)
  have hexpand (w : ℝ) : hker κ w = 1 + c + c * w + Gker κ w := by
    unfold Gker c
    ring
  rw [Ikap_eq_foldedIntegral κ hAs hBs, foldedIntegral, integral_integral_ind hA hB]
  simp_rw [hexpand]
  rw [integral_integral_add hsum hg,
    integral_integral_add (integrable_const (1 + c)) (hf.const_mul c)]
  change ((∫ _ in A, ∫ _ in B, (1 + c) ∂angMeas ∂angMeas) +
    (∫ x in A, ∫ y in B, c * Real.cos (2 * x - 2 * y) ∂angMeas ∂angMeas)) +
    angularRemainder κ A B = _
  simp_rw [integral_const_mul, setIntegral_const, smul_eq_mul, integral_cos_two_sub hA hB]
  change mass A * (mass B * (1 + c)) + c * _ + _ = (1 + c) * (mass A * mass B) + c * _ + _
  ring

private theorem angularRemainder_bounds (κ : ℝ) (A B : Set ℝ) :
    0 ≤ angularRemainder κ A B ∧
      angularRemainder κ A B ≤ mass A * mass B * (Real.cosh κ - 1 - κ ^ 2 / 2) := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  let c := Real.cosh κ - 1 - κ ^ 2 / 2
  have hnonneg (x y : ℝ) : 0 ≤ Gker κ (Real.cos (2 * x - 2 * y)) :=
    Gker_nonneg κ (Real.cos_mem_Icc _)
  have hinner (x : ℝ) : (∫ y in B, Gker κ (Real.cos (2 * x - 2 * y)) ∂angMeas) ≤ mass B * c := by
    calc
      _ ≤ ∫ _ in B, c ∂angMeas := integral_mono_of_nonneg (ae_of_all _ (hnonneg x))
        (integrable_const c) (ae_of_all _ fun _ => Gker_le κ (Real.cos_mem_Icc _))
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl
  have houter (x : ℝ) : 0 ≤ ∫ y in B, Gker κ (Real.cos (2 * x - 2 * y)) ∂angMeas :=
    integral_nonneg (hnonneg x)
  unfold angularRemainder
  refine ⟨integral_nonneg houter, ?_⟩
  calc
    _ ≤ ∫ _ in A, mass B * c ∂angMeas :=
      integral_mono_of_nonneg (ae_of_all _ houter) (integrable_const _) (ae_of_all _ hinner)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      exact (mul_assoc (mass A) (mass B) c).symm

/-- Lemma 4.2, first inequality of (4.3). The rearranged slices are the centred double
arcs of the same masses (`starAng_indicator`). -/
theorem angular_deficit (hR : CircleRiesz) (κ : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAs : IsSlice (ind A)) (hBs : IsSlice (ind B)) :
    κ ^ 2 / 4 * (tau (mass A) * tau (mass B) - (zeta A * (starRingEnd ℂ) (zeta B)).re)
      ≤ Ikap κ (ind (dblArc 0 (mass A))) (ind (dblArc 0 (mass B))) - Ikap κ (ind A) (ind B) := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  let A₀ := dblArc 0 (mass A)
  let B₀ := dblArc 0 (mass B)
  have hA₀ : MeasurableSet A₀ := measurableSet_dblArc _ _
  have hB₀ : MeasurableSet B₀ := measurableSet_dblArc _ _
  have hmass (S : Set ℝ) : 0 ≤ mass S ∧ mass S ≤ 1 :=
    ⟨measureReal_nonneg (μ := angMeas), measureReal_le_one (μ := angMeas)⟩
  have hmA : mass A₀ = mass A := mass_dblArc 0 (hmass A).1 (hmass A).2
  have hmB : mass B₀ = mass B := mass_dblArc 0 (hmass B).1 (hmass B).2
  have hmoment : (zeta A₀ * (starRingEnd ℂ) (zeta B₀)).re = tau (mass A) * tau (mass B) := by
    change (zeta (dblArc 0 (mass A)) * (starRingEnd ℂ) (zeta (dblArc 0 (mass B)))).re = _
    rw [zeta_dblArc 0 (hmass A).1 (hmass A).2, zeta_dblArc 0 (hmass B).1 (hmass B).2]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hstarA : starAng (ind A) = ind A₀ := funext (starAng_indicator hA)
  have hstarB : starAng (ind B) = ind B₀ := funext (starAng_indicator hB)
  have hG := foldedIntegral_le_starAng hR hAs hBs (Gker_continuous κ) (Gker_monotoneOn κ)
    (fun _ hu => Gker_nonneg κ hu)
  rw [hstarA, hstarB] at hG
  unfold foldedIntegral at hG
  rw [integral_integral_ind hA hB, integral_integral_ind hA₀ hB₀] at hG
  change angularRemainder κ A B ≤ angularRemainder κ A₀ B₀ at hG
  change _ ≤ Ikap κ (ind A₀) (ind B₀) - _
  rw [Ikap_ind_expand κ hA₀ hB₀ (isSlice_ind_dblArc 0 _) (isSlice_ind_dblArc 0 _),
    Ikap_ind_expand κ hA hB hAs hBs, hmA, hmB, hmoment]
  calc
    _ ≤ _ + (angularRemainder κ A₀ B₀ - angularRemainder κ A B) :=
      le_add_of_nonneg_right (sub_nonneg.mpr hG)
    _ = _ := by ring

/-- Exact two-term formula with a controlled remainder, for slices of equal masses. -/
theorem abs_Ikap_sub_le (κ : ℝ) {A A' B B' : Set ℝ}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (hAs : IsSlice (ind A)) (hAs' : IsSlice (ind A'))
    (hBs : IsSlice (ind B)) (hBs' : IsSlice (ind B'))
    (hmA : mass A' = mass A) (hmB : mass B' = mass B) :
    |Ikap κ (ind A') (ind B') - Ikap κ (ind A) (ind B)
        - κ ^ 2 / 4 * ((zeta A' * (starRingEnd ℂ) (zeta B')).re
            - (zeta A * (starRingEnd ℂ) (zeta B)).re)|
      ≤ mass A * mass B * (Real.cosh κ - 1 - κ ^ 2 / 2) := by
  have hdiff : Ikap κ (ind A') (ind B') - Ikap κ (ind A) (ind B) -
        κ ^ 2 / 4 * ((zeta A' * (starRingEnd ℂ) (zeta B')).re -
          (zeta A * (starRingEnd ℂ) (zeta B)).re) =
      angularRemainder κ A' B' - angularRemainder κ A B := by
    rw [Ikap_ind_expand κ hA' hB' hAs' hBs', Ikap_ind_expand κ hA hB hAs hBs, hmA, hmB]
    ring
  obtain ⟨h0, h1⟩ := angularRemainder_bounds κ A B
  obtain ⟨h0', h1'⟩ := angularRemainder_bounds κ A' B'
  rw [hmA, hmB] at h1'
  rw [hdiff, abs_sub_le_iff]
  exact ⟨(sub_le_self _ h0).trans h1', (sub_le_self _ h0').trans h1⟩

/-- A null slice contributes nothing. -/
theorem Ikap_ind_of_mass_eq_zero (κ : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : mass A = 0) :
    Ikap κ (ind A) (ind B) = 0 := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  have hnull := (measureReal_eq_zero_iff (measure_ne_top angMeas A)).mp h
  rw [Ikap, integral_integral_ind hA hB, Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]

private theorem continuous_exp_cos (κ : ℝ) :
    Continuous (fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2))) := by
  fun_prop

private theorem norm_exp_cos_le (κ t : ℝ) : ‖Real.exp (κ * Real.cos t)‖ ≤ Real.exp |κ| := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    κ * Real.cos t ≤ |κ * Real.cos t| := le_abs_self _
    _ = |κ| * |Real.cos t| := abs_mul _ _
    _ ≤ |κ| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem integral_exp_cos_sub (κ t : ℝ) :
    (∫ x, Real.exp (κ * Real.cos (x - t)) ∂angMeas) =
      ∫ x, Real.exp (κ * Real.cos x) ∂angMeas := by
  let f (x : ℝ) := Real.exp (κ * Real.cos x)
  have hperiod : Function.Periodic f (2 * π) :=
    Real.cos_periodic.comp (fun u => Real.exp (κ * u))
  have hnormalize (g : ℝ → ℝ) :
      (∫ x, g x ∂angMeas) = (2 * π)⁻¹ * ∫ x in 0..2 * π, g x := by
    rw [angMeas, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (∫ x, f (x - t) ∂angMeas) = ∫ x, f x ∂angMeas
  rw [hnormalize, hnormalize, intervalIntegral.integral_comp_sub_right, zero_sub,
    show 2 * π - t = -t + 2 * π by ring, hperiod.intervalIntegral_add_eq (-t) 0, zero_add]

/-- Against a full slice, `I_κ` depends on the other slice only through its mass. -/
theorem Ikap_ind_of_mass_eq_one (κ : ℝ) {A B B' : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h : mass A = 1) (hm : mass B' = mass B) :
    Ikap κ (ind A) (ind B') = Ikap κ (ind A) (ind B) := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  have hfull : angMeas.restrict A = angMeas := by
    apply Measure.restrict_eq_self_of_ae_mem
    change A ∈ ae angMeas
    rw [mem_ae_iff, ← measureReal_eq_zero_iff (measure_ne_top angMeas Aᶜ),
      probReal_compl_eq_one_sub hA, show angMeas.real A = 1 from h, sub_self]
  have hformula {S : Set ℝ} (hS : MeasurableSet S) :
      Ikap κ (ind A) (ind S) = mass S * ∫ x, Real.exp (κ * Real.cos x) ∂angMeas := by
    have hint : Integrable (fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2)))
        (angMeas.prod (angMeas.restrict S)) :=
      Integrable.of_bound (continuous_exp_cos κ).aestronglyMeasurable (Real.exp |κ|)
        (ae_of_all _ fun z => norm_exp_cos_le κ (z.1 - z.2))
    rw [Ikap, integral_integral_ind hA hS, hfull,
      integral_integral_swap (f := fun x y => Real.exp (κ * Real.cos (x - y))) hint]
    simp_rw [integral_exp_cos_sub, setIntegral_const, smul_eq_mul, mass, Measure.real]
  rw [hformula hB', hformula hB, hm]

/-- `I_κ` is symmetric. -/
theorem Ikap_comm (κ : ℝ) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hai : IntegrableOn a (Ioc 0 (2 * π))) (hbi : IntegrableOn b (Ioc 0 (2 * π))) :
    Ikap κ a b = Ikap κ b a := by
  let : IsProbabilityMeasure angMeas := ⟨angMeas_univ⟩
  have hscale : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have ha' : Integrable a angMeas := hai.integrable.smul_measure hscale
  have hb' : Integrable b angMeas := hbi.integrable.smul_measure hscale
  have hint : Integrable (fun z : ℝ × ℝ => a z.1 * b z.2 * Real.exp (κ * Real.cos (z.1 - z.2)))
      (angMeas.prod angMeas) := by
    refine ((ha'.mul_prod hb').norm.const_mul (Real.exp |κ|)).mono' ?_ ?_
    · exact (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).mul
        (continuous_exp_cos κ).measurable).aestronglyMeasurable
    · filter_upwards with z
      change ‖a z.1 * b z.2 * Real.exp (κ * Real.cos (z.1 - z.2))‖ ≤
        Real.exp |κ| * ‖a z.1 * b z.2‖
      rw [norm_mul, mul_comm (Real.exp |κ|)]
      exact mul_le_mul_of_nonneg_left (norm_exp_cos_le κ (z.1 - z.2)) (norm_nonneg _)
  unfold Ikap
  rw [integral_integral_swap (f := fun x y => a x * b y * Real.exp (κ * Real.cos (x - y))) hint]
  exact integral_congr_ae₂ (ae_of_all _ fun y => ae_of_all _ fun x => by
    change a x * b y * Real.exp (κ * Real.cos (x - y)) =
      b y * a x * Real.exp (κ * Real.cos (y - x))
    rw [← neg_sub y x, Real.cos_neg, mul_comm (a x) (b y)])

end NoiseStability
