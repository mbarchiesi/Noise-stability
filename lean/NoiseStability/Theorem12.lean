import NoiseStability.Gauss.Bilinear
import NoiseStability.Gauss.SpaceStar
import NoiseStability.Angular.AngularIneq

/-!
# Theorem 1.2: common-axis rigidity

Section 4 of the manuscript. `Lam ρ u v` is the weight `Λ_ρ(u, v)` of (4.5) and
`defect E H u v` is `τ_u^E τ_v^H - Re(ζ_u^E conj ζ_v^H)`.

* Lemma 4.3: by `bilin_eq_toReal` and `bilinENN_eq_slices`, both pairings are integrals of
  `wRho` times the angular pairing of the slices; apply Lemma 4.2 (`angular_deficit`) to
  almost every pair of slices (`ae_isSlice_sliceSet`, `sliceSet_starSet`, `IkapENN_ofReal`
  is not imported here: reprove what is needed).
* If the deficit vanishes, the nonnegative integrand vanishes almost everywhere, and
  `Lam > 0` gives `defect E E u v = 0` for a.e. `(u, v)`.
* Common phase: choose by Fubini a typical `v₀` with `0 < m_{v₀} < 1`; then
  `τ_u τ_{v₀} = Re(ζ_u conj ζ_{v₀}) ≤ |ζ_u| |ζ_{v₀}| ≤ τ_u τ_{v₀}` forces
  `|ζ_{v₀}| = τ_{v₀} > 0`; with `e^{2iθ} = ζ_{v₀}/|ζ_{v₀}|` one gets
  `Re(e^{-2iθ} ζ_u) = τ_u` for a.e. nontrivial `u`. Do not substitute `v = u`.
* Identification: `symmDiff_dblArc_null_of_re_zeta_eq` on nontrivial slices; slices of mass
  `0` or `1` agree with every double arc of the same mass up to null sets; conclude with
  `stdGauss_symmDiff_rot_starSet`.
* Converse: `noiseStab_congr_ae` and `noiseStab_rot_image`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

variable {k : ℕ}

/-- The weight `Λ_ρ(u, v) = (1/4)(ρ r s/(1-ρ²))² w_ρ(u, v)` of (4.5). -/
def Lam (ρ : ℝ) (u v : ℝ × (Fin k → ℝ)) : ℝ := kap ρ u v ^ 2 / 4 * wRho ρ u v

/-- `τ_u^E τ_v^H - Re(ζ_u^E conj ζ_v^H)`. -/
def defect (E H : Set (Space k)) (u v : ℝ × (Fin k → ℝ)) : ℝ :=
  tau (mass (sliceSet E u)) * tau (mass (sliceSet H v))
    - (zeta (sliceSet E u) * (starRingEnd ℂ) (zeta (sliceSet H v))).re

/-- `Λ_ρ > 0` when `ρ ≠ 0` and both radii are positive. -/
theorem Lam_pos {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ : |ρ| < 1) {u v : ℝ × (Fin k → ℝ)}
    (hu : 0 < u.1) (hv : 0 < v.1) : 0 < Lam ρ u v := by
  have hden : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have hkap : kap ρ u v ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hρ0 hu.ne') hv.ne') hden.ne'
  exact mul_pos (div_pos (sq_pos_of_ne_zero hkap) (by norm_num)) (wRho_pos hρ u v)

theorem defect_nonneg {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H)
    (u v : ℝ × (Fin k → ℝ)) : 0 ≤ defect E H u v := by
  exact tau_mul_tau_sub_re_nonneg (measurableSet_sliceSet hE u) (measurableSet_sliceSet hH v)

theorem measurable_defect {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H) :
    Measurable fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) => defect E H p.1 p.2 := by
  have htau : Measurable tau := by
    unfold tau
    fun_prop
  unfold defect
  exact (((htau.comp (measurable_mass_sliceSet hE)).comp measurable_fst).mul
    ((htau.comp (measurable_mass_sliceSet hH)).comp measurable_snd)).sub
      (Complex.continuous_re.measurable.comp
        (((measurable_zeta_sliceSet hE).comp measurable_fst).mul
          ((Complex.continuous_conj.measurable.comp (measurable_zeta_sliceSet hH)).comp
            measurable_snd)))

private theorem measurable_weighted_defect (ρ : ℝ) {E H : Set (Space k)}
    (hE : MeasurableSet E) (hH : MeasurableSet H) :
    Measurable fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) =>
      ENNReal.ofReal (Lam ρ p.1 p.2 * defect E H p.1 p.2) := by
  have hkap : Measurable fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) =>
      kap ρ p.1 p.2 := by
    unfold kap
    fun_prop
  unfold Lam
  exact ((((hkap.pow_const (2 : ℕ)).div_const 4).mul (measurable_wRho ρ)).mul
    (measurable_defect hE hH)).ennreal_ofReal

private theorem ikapENN_ofReal (κ : ℝ) {a b : ℝ → ℝ} (ha : IsSlice a) (hb : IsSlice b) :
    IkapENN κ (fun α => ENNReal.ofReal (a α)) (fun β => ENNReal.ofReal (b β)) =
      ENNReal.ofReal (Ikap κ a b) := by
  let F (z : ℝ × ℝ) := a z.1 * b z.2 * Real.exp (κ * Real.cos (z.1 - z.2))
  have hF_nonneg (z : ℝ × ℝ) : 0 ≤ F z :=
    mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _)) (Real.exp_pos _).le
  have hscale : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have ha_int : Integrable a angMeas := ha.integrable.integrable.smul_measure hscale
  have hb_int : Integrable b angMeas := hb.integrable.integrable.smul_measure hscale
  have hF : Integrable F (angMeas.prod angMeas) := by
    refine (ha_int.mul_prod hb_int).mul_bdd (c := Real.exp |κ|) ?_ ?_
    · have hkernel : Continuous (fun z : ℝ × ℝ => Real.exp (κ * Real.cos (z.1 - z.2))) := by
        fun_prop
      exact hkernel.aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc
        _ ≤ |κ * Real.cos (z.1 - z.2)| := le_abs_self _
        _ = |κ| * |Real.cos (z.1 - z.2)| := abs_mul _ _
        _ ≤ |κ| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc
    _ = ∫⁻ α, ∫⁻ β, ENNReal.ofReal (F (α, β)) ∂angMeas ∂angMeas := by
      unfold IkapENN
      refine lintegral_congr fun α => lintegral_congr fun β => ?_
      dsimp only [F]
      rw [ENNReal.ofReal_mul (mul_nonneg (ha.nonneg α) (hb.nonneg β)),
        ENNReal.ofReal_mul (ha.nonneg α)]
    _ = _ := by
      change _ = ENNReal.ofReal (∫ α, ∫ β, F (α, β) ∂angMeas ∂angMeas)
      rw [← integral_prod F hF, ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ hF_nonneg),
        lintegral_prod _ hF.aemeasurable.ennreal_ofReal]

private def weightedSlicePairing (ρ : ℝ) (E H : Set (Space k))
    (u v : ℝ × (Fin k → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (wRho ρ u v) *
    IkapENN (kap ρ u v) (fun α => ENNReal.ofReal (sliceFn (charFn E) u α))
      (fun β => ENNReal.ofReal (sliceFn (charFn H) v β))

private theorem ofReal_bilin_charFn_eq_slices {ρ : ℝ} (hρ : |ρ| < 1)
    {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H) :
    ENNReal.ofReal (bilin ρ (charFn E) (charFn H)) =
      ∫⁻ u, ∫⁻ v, weightedSlicePairing ρ E H u v ∂baseMeas k ∂baseMeas k := by
  have hnonneg (A : Set (Space k)) : ∀ p, 0 ≤ charFn A p :=
    indicator_nonneg (fun _ _ => zero_le_one)
  have hEmeas := measurable_charFn hE
  have hHmeas := measurable_charFn hH
  have hEint := memLp_charFn hE
  have hHint := memLp_charFn hH
  unfold weightedSlicePairing sliceFn
  rw [bilin_eq_toReal hρ hEmeas hHmeas hEint hHint (hnonneg E) (hnonneg H),
    ENNReal.ofReal_toReal (bilinENN_lt_top hρ hEmeas hHmeas hEint hHint).ne,
    bilinENN_eq_slices hρ hEmeas.ennreal_ofReal hHmeas.ennreal_ofReal]

private theorem weighted_slice_deficit (hR : CircleRiesz) {ρ : ℝ} (hρ : |ρ| < 1)
    {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H)
    {u v : ℝ × (Fin k → ℝ)} (hu : 0 < u.1) (hv : 0 < v.1)
    (hAs : IsSlice (ind (sliceSet E u))) (hBs : IsSlice (ind (sliceSet H v))) :
    ENNReal.ofReal (Lam ρ u v * defect E H u v) + weightedSlicePairing ρ E H u v ≤
      weightedSlicePairing ρ (starSet E) (starSet H) u v := by
  have hw := (wRho_pos hρ u v).le
  have hd : 0 ≤ kap ρ u v ^ 2 / 4 * defect E H u v :=
    mul_nonneg (by positivity) (defect_nonneg hE hH u v)
  have hi : 0 ≤ Ikap (kap ρ u v) (ind (sliceSet E u)) (ind (sliceSet H v)) :=
    integral_nonneg fun α => integral_nonneg fun β =>
      mul_nonneg (mul_nonneg (hAs.nonneg α) (hBs.nonneg β)) (Real.exp_pos _).le
  have hangular := angular_deficit hR (kap ρ u v)
    (measurableSet_sliceSet hE u) (measurableSet_sliceSet hH v) hAs hBs
  unfold weightedSlicePairing
  rw [sliceFn_charFn E u, sliceFn_charFn H v,
    sliceFn_charFn (starSet E) u, sliceFn_charFn (starSet H) v,
    sliceSet_starSet E hu, sliceSet_starSet H hv,
    ikapENN_ofReal _ hAs hBs, ikapENN_ofReal _ (isSlice_ind_dblArc 0 _) (isSlice_ind_dblArc 0 _)]
  rw [Lam, mul_comm (kap ρ u v ^ 2 / 4) (wRho ρ u v), mul_assoc,
    ENNReal.ofReal_mul hw, ← mul_add, ← ENNReal.ofReal_add hd hi]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (add_le_of_le_sub_right hangular)) _

private theorem lintegral_lintegral_add_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f g h : α → β → ℝ≥0∞}
    (hpointwise : ∀ᵐ u ∂μ, ∀ᵐ v ∂ν, f u v + g u v ≤ h u v) :
    (∫⁻ u, ∫⁻ v, f u v ∂ν ∂μ) + (∫⁻ u, ∫⁻ v, g u v ∂ν ∂μ) ≤
      ∫⁻ u, ∫⁻ v, h u v ∂ν ∂μ := by
  calc
    _ ≤ ∫⁻ u, (∫⁻ v, f u v ∂ν) + (∫⁻ v, g u v ∂ν) ∂μ :=
      le_lintegral_add _ _
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hpointwise] with u hu
      exact (le_lintegral_add (f u) (g u)).trans (lintegral_mono_ae hu)

private theorem lintegral_weighted_slice_deficit (hR : CircleRiesz) {E H : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hH : MeasurableSet H)
    (hEs : AntipodalSymm (charFn E)) (hHs : AntipodalSymm (charFn H)) (hρ : |ρ| < 1) :
    (∫⁻ u, ∫⁻ v, ENNReal.ofReal (Lam ρ u v * defect E H u v) ∂baseMeas k ∂baseMeas k) +
        (∫⁻ u, ∫⁻ v, weightedSlicePairing ρ E H u v ∂baseMeas k ∂baseMeas k) ≤
      ∫⁻ u, ∫⁻ v, weightedSlicePairing ρ (starSet E) (starSet H) u v ∂baseMeas k ∂baseMeas k := by
  refine lintegral_lintegral_add_le (μ := baseMeas k) (ν := baseMeas k)
    (f := fun u v => ENNReal.ofReal (Lam ρ u v * defect E H u v))
    (g := weightedSlicePairing ρ E H) (h := weightedSlicePairing ρ (starSet E) (starSet H)) ?_
  filter_upwards [ae_baseMeas_pos k, ae_isSlice_sliceSet hE hEs] with u hu hAs
  filter_upwards [ae_baseMeas_pos k, ae_isSlice_sliceSet hH hHs] with v hv hBs
  exact weighted_slice_deficit hR hρ hE hH hu hv hAs hBs

/-- Lemma 4.3, inequality (1.11), in extended form. -/
theorem global_deficit (hR : CircleRiesz) {E H : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hH : MeasurableSet H)
    (hEs : AntipodalSymm (charFn E)) (hHs : AntipodalSymm (charFn H)) (hρ : |ρ| < 1) :
    ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Lam ρ u v * defect E H u v) ∂baseMeas k ∂baseMeas k
      ≤ ENNReal.ofReal (bilin ρ (charFn (starSet E)) (charFn (starSet H))
          - bilin ρ (charFn E) (charFn H)) := by
  rw [ENNReal.ofReal_sub _ (bilin_charFn_mem_Icc hρ hE hH).1]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  rw [ofReal_bilin_charFn_eq_slices hρ hE hH,
    ofReal_bilin_charFn_eq_slices hρ (measurableSet_starSet hE) (measurableSet_starSet hH)]
  exact lintegral_weighted_slice_deficit hR hE hH hEs hHs hρ

/-- (1.11): the case `H = E`. -/
theorem global_deficit_self (hR : CircleRiesz) {E : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hEs : AntipodalSymm (charFn E)) (hρ : |ρ| < 1) :
    ∫⁻ u, ∫⁻ v, ENNReal.ofReal (Lam ρ u v * defect E E u v) ∂baseMeas k ∂baseMeas k
      ≤ ENNReal.ofReal (deficit ρ E) := by
  exact global_deficit hR hE hE hEs hEs hρ

/-- The implication from right to left in (1.6). -/
theorem noiseStab_eq_of_ae_eq_rot {E : Set (Space k)} {ρ θ : ℝ} (hE : MeasurableSet E)
    (hρ : |ρ| < 1) (h : E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k))) :
    noiseStab ρ E = noiseStab ρ (starSet E) := by
  have hstar := measurableSet_starSet hE
  exact (noiseStab_congr_ae hρ hE (measurableSet_rot_image θ hstar) h).trans
    (noiseStab_rot_image hρ θ hstar)

/-- If the deficit vanishes, the integrand of (1.11) vanishes almost everywhere. -/
theorem ae_defect_eq_zero (hR : CircleRiesz) {E : Set (Space k)} {ρ : ℝ}
    (hE : MeasurableSet E) (hEs : AntipodalSymm (charFn E)) (hρ0 : ρ ≠ 0) (hρ : |ρ| < 1)
    (h : noiseStab ρ E = noiseStab ρ (starSet E)) :
    ∀ᵐ u ∂baseMeas k, ∀ᵐ v ∂baseMeas k, defect E E u v = 0 := by
  have hle := global_deficit_self hR hE hEs hρ
  rw [deficit, h, sub_self, ENNReal.ofReal_zero] at hle
  have hm := measurable_weighted_defect ρ hE hE
  have houter := (lintegral_eq_zero_iff hm.lintegral_prod_right').mp (le_antisymm hle bot_le)
  filter_upwards [houter, ae_baseMeas_pos k] with u hu hur
  have hinner := (lintegral_eq_zero_iff (hm.comp (measurable_prodMk_left (x := u)))).mp hu
  filter_upwards [hinner, ae_baseMeas_pos k] with v hv hvr
  have hprod : Lam ρ u v * defect E E u v ≤ 0 := ENNReal.ofReal_eq_zero.mp hv
  refine le_antisymm (le_of_mul_le_mul_left ?_ (Lam_pos hρ0 hρ hur hvr)) (defect_nonneg hE hE u v)
  simpa only [mul_zero] using hprod

private theorem tau_pos_of_nontrivial_mass {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    0 < tau m :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hm0)
    (mul_lt_of_lt_one_right Real.pi_pos hm1)) Real.pi_pos

private theorem re_mul_conj_eq_arg (z w : ℂ) :
    (z * (starRingEnd ℂ) w).re =
      (Complex.exp (-(2 * (w.arg / 2 : ℝ) * Complex.I)) * z).re * ‖w‖ := by
  have hangle : 2 * (w.arg / 2 : ℝ) * Complex.I = w.arg * Complex.I := by
    push_cast
    ring
  have hconj := congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I w)
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg] at hconj
  rw [hangle]
  calc
    _ = ((Complex.exp (-(w.arg * Complex.I)) * z) * (‖w‖ : ℂ)).re := by
      rw [← hconj]
      congr 1
      ac_rfl
    _ = _ := Complex.re_mul_ofReal _ _

/-- A common phase for almost all nontrivial slices. -/
theorem exists_common_phase {E : Set (Space k)} (hE : MeasurableSet E)
    (h : ∀ᵐ u ∂baseMeas k, ∀ᵐ v ∂baseMeas k, defect E E u v = 0) :
    ∃ θ : ℝ, ∀ᵐ u ∂baseMeas k, 0 < mass (sliceSet E u) → mass (sliceSet E u) < 1 →
      (Complex.exp (-(2 * θ * Complex.I)) * zeta (sliceSet E u)).re
        = tau (mass (sliceSet E u)) := by
  by_cases htrivial : ∀ᵐ v ∂baseMeas k, ¬ (0 < mass (sliceSet E v) ∧ mass (sliceSet E v) < 1)
  · refine ⟨0, ?_⟩
    filter_upwards [htrivial] with u hu hm0 hm1
    exact (hu ⟨hm0, hm1⟩).elim
  · have hnontrivial : ∃ᶠ v in ae (baseMeas k),
        0 < mass (sliceSet E v) ∧ mass (sliceSet E v) < 1 := by
      simpa only [not_not] using Filter.not_eventually.mp htrivial
    have hswap := (Measure.ae_ae_comm (p := fun u v => defect E E u v = 0)
      (measurableSet_eq_fun (measurable_defect hE hE) measurable_const)).mp h
    obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := (hnontrivial.and_eventually hswap).exists
    have hτv := tau_pos_of_nontrivial_mass hv0 hv1
    refine ⟨(zeta (sliceSet E v)).arg / 2, ?_⟩
    filter_upwards [hv] with u hu hu0 hu1
    have hτu := tau_pos_of_nontrivial_mass hu0 hu1
    unfold defect at hu
    have hp := sub_eq_zero.mp hu
    rw [re_mul_conj_eq_arg] at hp
    have hnorm : 0 < ‖zeta (sliceSet E v)‖ := by
      by_contra! hle
      have hz := le_antisymm hle (norm_nonneg _)
      rw [hz, mul_zero] at hp
      exact (mul_pos hτu hτv).ne' hp
    refine le_antisymm (re_zeta_le_tau (measurableSet_sliceSet hE u) _) ?_
    refine le_of_mul_le_mul_right ?_ hnorm
    rw [← hp]
    exact mul_le_mul_of_nonneg_left (norm_zeta_le_tau (measurableSet_sliceSet hE v)) hτu.le

private theorem symmDiff_dblArc_null_of_slice_phase {A : Set ℝ} (hA : MeasurableSet A) {θ : ℝ}
    (h : 0 < mass A → mass A < 1 →
      (Complex.exp (-(2 * θ * Complex.I)) * zeta A).re = tau (mass A)) :
    angMeas (symmDiff A (dblArc θ (mass A))) = 0 := by
  by_cases hm : 0 < mass A ∧ mass A < 1
  · exact symmDiff_dblArc_null_of_re_zeta_eq hA hm.1 hm.2 (h hm.1 hm.2)
  have hmin : min (mass A) (1 - mass A) ≤ 0 := by
    rcases not_and_or.mp hm with hm0 | hm1
    · exact (min_le_left _ _).trans (not_lt.mp hm0)
    · exact (min_le_right _ _).trans (sub_nonpos.mpr (not_lt.mp hm1))
  have hd := (mass_symmDiff_dblArc_le hA θ).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hmin)
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hd ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top angMeas _)

/-- Identification of the set from the common phase. -/
theorem ae_eq_rot_starSet_of_phase {E : Set (Space k)} (hE : MeasurableSet E) {θ : ℝ}
    (h : ∀ᵐ u ∂baseMeas k, 0 < mass (sliceSet E u) → mass (sliceSet E u) < 1 →
      (Complex.exp (-(2 * θ * Complex.I)) * zeta (sliceSet E u)).re
        = tau (mass (sliceSet E u))) :
    E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k)) := by
  rw [← measure_symmDiff_eq_zero_iff, stdGauss_symmDiff_rot_starSet hE θ,
    ← lintegral_zero (μ := baseMeas k)]
  apply lintegral_congr_ae
  filter_upwards [h] with u hu
  exact symmDiff_dblArc_null_of_slice_phase (measurableSet_sliceSet hE u) hu

/-- **Theorem 1.2**, equivalence (1.6). -/
theorem theorem_1_2 (hR : CircleRiesz) : Theorem_1_2 := by
  intro k E ρ hE hEs hρ0 hρ
  constructor
  · intro h
    have hne : ρ ≠ 0 := by
      intro hz
      simp [hz] at hρ0
    obtain ⟨θ, hθ⟩ := exists_common_phase hE (ae_defect_eq_zero hR hE hEs hne hρ h)
    exact ⟨θ, ae_eq_rot_starSet_of_phase hE hθ⟩
  · rintro ⟨θ, hθ⟩
    exact noiseStab_eq_of_ae_eq_rot hE hρ hθ

end NoiseStability
