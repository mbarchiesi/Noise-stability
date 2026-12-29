import NoiseStability.Theorem12
import NoiseStability.Theorem11

/-!
# Bilinear equality for sets

The supplementary two-set result uses two successive applications of Fubini to select
nontrivial slices, one in each family. No diagonal restriction is needed.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable section

namespace NoiseStability

variable {k : ℕ}

private theorem bilinear_ae_defect_eq_zero (hR : CircleRiesz) {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1) {E H : Set (Space k)}
    (hE : MeasurableSet E) (hH : MeasurableSet H)
    (hes : AntipodalSymm (charFn E)) (hhs : AntipodalSymm (charFn H))
    (h : bilin ρ (charFn E) (charFn H) = bilin ρ (charFn (starSet E)) (charFn (starSet H))) :
    ∀ᵐ u ∂baseMeas k, ∀ᵐ v ∂baseMeas k, defect E H u v = 0 := by
  have hle := global_deficit hR hE hH hes hhs hρ
  rw [h, sub_self, ENNReal.ofReal_zero] at hle
  have hm : Measurable fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) =>
      ENNReal.ofReal (Lam ρ p.1 p.2 * defect E H p.1 p.2) := by
    have hkap : Measurable fun p : (ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ)) =>
        kap ρ p.1 p.2 := by unfold kap; fun_prop
    unfold Lam
    exact ((((hkap.pow_const (2 : ℕ)).div_const 4).mul (measurable_wRho ρ)).mul
      (measurable_defect hE hH)).ennreal_ofReal
  have houter := (lintegral_eq_zero_iff hm.lintegral_prod_right').mp (le_antisymm hle bot_le)
  filter_upwards [houter, ae_baseMeas_pos k] with u hu hur
  have hinner := (lintegral_eq_zero_iff (hm.comp (measurable_prodMk_left (x := u)))).mp hu
  filter_upwards [hinner, ae_baseMeas_pos k] with v hv hvr
  have hprod : Lam ρ u v * defect E H u v ≤ 0 := ENNReal.ofReal_eq_zero.mp hv
  refine le_antisymm (le_of_mul_le_mul_left ?_ (Lam_pos (abs_pos.mp hρ0) hρ hur hvr))
    (defect_nonneg hE hH u v)
  simpa only [mul_zero] using hprod

private theorem positive_tau {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < tau m :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hm0)
    (mul_lt_of_lt_one_right Real.pi_pos hm1)) Real.pi_pos

private theorem paired_phase {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : 0 < mass A) (hA1 : mass A < 1) (hB0 : 0 < mass B) (hB1 : mass B < 1)
    (h : tau (mass A) * tau (mass B) = (zeta A * (starRingEnd ℂ) (zeta B)).re) :
    (Complex.exp (-(2 * ((zeta B).arg / 2 : ℝ) * Complex.I)) * zeta A).re =
      tau (mass A) := by
  have hτA := positive_tau hA0 hA1
  have hτB := positive_tau hB0 hB1
  have hpolar (z w : ℂ) : (z * (starRingEnd ℂ) w).re =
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
  rw [hpolar] at h
  have hnorm : 0 < ‖zeta B‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg _), mul_zero] at h
    exact (mul_pos hτA hτB).ne' h
  refine le_antisymm (re_zeta_le_tau hA _) (le_of_mul_le_mul_right ?_ hnorm)
  rw [← h]
  exact mul_le_mul_of_nonneg_left (norm_zeta_le_tau hB) hτA.le

private theorem transfer_phase {A B : Set ℝ} (hA : MeasurableSet A) {θ : ℝ}
    (hA0 : 0 < mass A) (hA1 : mass A < 1)
    (hθ : (Complex.exp (-(2 * θ * Complex.I)) * zeta A).re = tau (mass A))
    (h : tau (mass A) * tau (mass B) = (zeta A * (starRingEnd ℂ) (zeta B)).re) :
    (Complex.exp (-(2 * θ * Complex.I)) * zeta B).re = tau (mass B) := by
  have hArc := measure_symmDiff_eq_zero_iff.mp
    (symmDiff_dblArc_null_of_re_zeta_eq hA hA0 hA1 hθ)
  have hz : zeta A = Complex.exp (2 * θ * Complex.I) * (tau (mass A) : ℂ) :=
    (show zeta A = zeta (dblArc θ (mass A)) from setIntegral_congr_set hArc).trans
      (zeta_dblArc θ hA0.le hA1.le)
  have hconj : (starRingEnd ℂ) (Complex.exp (2 * θ * Complex.I)) =
      Complex.exp (-(2 * θ * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, mul_neg]
  rw [hz, ← Complex.conj_re, map_mul, map_mul, hconj, Complex.conj_ofReal,
    starRingEnd_self_apply, mul_comm _ (tau (mass A) : ℂ), mul_assoc,
    Complex.re_ofReal_mul] at h
  exact (mul_left_cancel₀ (positive_tau hA0 hA1).ne' h).symm

private theorem bilinear_common_phase {E H : Set (Space k)} (hE : MeasurableSet E)
    (hH : MeasurableSet H)
    (he : 0 < baseMeas k {u | 0 < mass (sliceSet E u) ∧ mass (sliceSet E u) < 1})
    (hh : 0 < baseMeas k {u | 0 < mass (sliceSet H u) ∧ mass (sliceSet H u) < 1})
    (h : ∀ᵐ u ∂baseMeas k, ∀ᵐ v ∂baseMeas k, defect E H u v = 0) :
    ∃ θ : ℝ, E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k)) ∧
      H =ᵐ[stdGauss k] (rot θ '' starSet H : Set (Space k)) := by
  have hswap := (Measure.ae_ae_comm (p := fun u v => defect E H u v = 0)
    (measurableSet_eq_fun (measurable_defect hE hH) measurable_const)).mp h
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := ((frequently_ae_iff.mpr hh.ne').and_eventually hswap).exists
  let θ := (zeta (sliceSet H v)).arg / 2
  have heθ : ∀ᵐ u ∂baseMeas k, 0 < mass (sliceSet E u) → mass (sliceSet E u) < 1 →
      (Complex.exp (-(2 * θ * Complex.I)) * zeta (sliceSet E u)).re =
        tau (mass (sliceSet E u)) := by
    filter_upwards [hv] with u hu hu0 hu1
    exact paired_phase (measurableSet_sliceSet hE u) (measurableSet_sliceSet hH v)
      hu0 hu1 hv0 hv1 (sub_eq_zero.mp hu)
  obtain ⟨u, ⟨hu0, hu1⟩, huθ, hu⟩ :=
    ((frequently_ae_iff.mpr he.ne').and_eventually (heθ.and h)).exists
  refine ⟨θ, ae_eq_rot_starSet_of_phase hE heθ, ae_eq_rot_starSet_of_phase hH ?_⟩
  filter_upwards [hu] with w hw _ _
  exact transfer_phase (measurableSet_sliceSet hE u) hu0 hu1 (huθ hu0 hu1) (sub_eq_zero.mp hw)

private theorem charFn_rot_star_ae {E : Set (Space k)} {θ : ℝ}
    (h : E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k))) :
    (fun p => ENNReal.ofReal (charFn E (rot θ p))) =ᵐ[stdGauss k]
      (fun p => ENNReal.ofReal (charFn (starSet E) p)) := by
  have hrot : MeasurePreserving (rot θ) (stdGauss k) (stdGauss k) :=
    ⟨measurable_rot θ, stdGauss_map_rot θ⟩
  have hinj : Function.Injective (rot θ : Space k → Space k) := by
    intro p q hpq
    have hq := congrArg Prod.snd hpq
    exact Prod.ext (mul_left_cancel₀ (Complex.exp_ne_zero _) (congrArg Prod.fst hpq))
      hq
  have ha : ∀ᵐ p ∂stdGauss k, p ∈ E ↔ p ∈ rot θ '' starSet E := h
  filter_upwards [hrot.quasiMeasurePreserving.ae ha] with p hp
  have hmem : rot θ p ∈ E ↔ p ∈ starSet E := by
    change rot θ p ∈ E ↔ rot θ p ∈ rot θ '' starSet E at hp
    exact hp.trans (hinj.mem_set_image)
  by_cases hp : p ∈ starSet E
  · simp [charFn, hp, hmem.mpr hp]
  · simp [charFn, hp, mt hmem.mp hp]

private theorem bilin_charFn_repr {ρ : ℝ} (hρ : |ρ| < 1)
    {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H) :
    bilin ρ (charFn E) (charFn H) = (bilinENN ρ (fun p => ENNReal.ofReal (charFn E p))
      (fun p => ENNReal.ofReal (charFn H p))).toReal :=
  bilin_eq_toReal hρ (measurable_charFn hE) (measurable_charFn hH)
    (memLp_charFn hE) (memLp_charFn hH) (charFn_nonneg E) (charFn_nonneg H)

/-- Supplement to Theorem 1.2. The two families of arcs have one common axis. -/
theorem bilinear_equality (hR : CircleRiesz) {k : ℕ} {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| < 1)
    {E H : Set (Space k)} (hE : MeasurableSet E) (hH : MeasurableSet H)
    (hes : AntipodalSymm (charFn E)) (hhs : AntipodalSymm (charFn H))
    (he : 0 < baseMeas k {u | 0 < mass (sliceSet E u) ∧ mass (sliceSet E u) < 1})
    (hh : 0 < baseMeas k {u | 0 < mass (sliceSet H u) ∧ mass (sliceSet H u) < 1}) :
    bilin ρ (charFn E) (charFn H) = bilin ρ (charFn (starSet E)) (charFn (starSet H)) ↔
      ∃ θ : ℝ, E =ᵐ[stdGauss k] (rot θ '' starSet E : Set (Space k)) ∧
        H =ᵐ[stdGauss k] (rot θ '' starSet H : Set (Space k)) := by
  constructor
  · intro h
    exact bilinear_common_phase hE hH he hh (bilinear_ae_defect_eq_zero hR hρ0 hρ hE hH hes hhs h)
  · rintro ⟨θ, heθ, hhθ⟩
    have hF := (measurable_charFn hE).ennreal_ofReal
    have hG := (measurable_charFn hH).ennreal_ofReal
    have hF' := (measurable_charFn (measurableSet_starSet hE)).ennreal_ofReal
    have hG' := (measurable_charFn (measurableSet_starSet hH)).ennreal_ofReal
    rw [bilin_charFn_repr hρ hE hH,
      bilin_charFn_repr hρ (measurableSet_starSet hE) (measurableSet_starSet hH),
      ← bilinENN_rot ρ θ hF hG]
    exact congrArg ENNReal.toReal (bilinENN_congr_ae hρ
      (hF.comp (measurable_rot θ)) hF' (hG.comp (measurable_rot θ)) hG'
      (charFn_rot_star_ae heθ) (charFn_rot_star_ae hhθ))

end NoiseStability
