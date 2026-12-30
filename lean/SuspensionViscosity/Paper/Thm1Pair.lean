-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Proofs.BallGauss
public import SuspensionViscosity.Defs
/-!
# Theorem 1 (ii) and (iii): one pair of particles in the whole space

Lengths are scaled with the radius `a`, energies with `k_BT`. `g` is the pair distribution function.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
/-- The constant: with `n²/2` pairs per volume, `n = 3φ/(4πa³)`, relative mobility `2M₀`,
`M₀ = 1/(6πμ₀a)`, and `Pe = 6πμ₀a³γ/(k_BT)`, the entropy production per volume divided by `2|E|²`,
`|E|² = γ² |Ê|²`, is `μ₀ φ²` times the expression above. `Is` is the scaled integral; one length `a` remains
from the volume element and the two gradients. -/
theorem thm1_ii_pair_constant {μ a γ kT φ e2 Is : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hγ : 0 < γ) (hkT : 0 < kT)
    (he : 0 < e2) :
    (1 / 2 * (3 * φ / (4 * Real.pi * a ^ 3)) ^ 2 * (2 * (6 * Real.pi * μ * a)⁻¹) * kT ^ 2 * (a * Is)) /
        (2 * (γ ^ 2 * e2)) =
      μ * φ ^ 2 * (27 / (16 * Real.pi * e2 * (6 * Real.pi * μ * a ^ 3 * γ / kT) ^ 2) * Is) := by
  have hπ := Real.pi_pos
  field_simp
  <;> ring
private def pairDiv (w : E3 → E3) (x : E3) : ℝ :=
  ∑ i, fderiv ℝ w x (basisVec i) i
private def radialFlux (w : E3 → E3) (R : ℝ) : ℝ :=
  sphereInt 0 R fun x => ⟪w x, R⁻¹ • x⟫
private def exterior (d : ℝ) : Set E3 := {x | d < ‖x‖}
private lemma exterior_measurable (d : ℝ) : MeasurableSet (exterior d) :=
  measurableSet_lt measurable_const continuous_norm.measurable
private lemma pair_basis_sum (y : E3) : (∑ i, y i • basisVec i) = y := by
  rw [Fin.sum_univ_three]
  ext i
  fin_cases i <;> simp [basisVec, PiLp.single_apply]
private lemma pair_div_weight {f : E3 → ℝ} {w : E3 → E3} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hw : DifferentiableAt ℝ w x) :
    pairDiv (fun y => f y • w y) x =
      fderiv ℝ f x (w x) + f x * pairDiv w x := by
  have hs : (∑ i, fderiv ℝ f x (basisVec i) * w x i) =
      fderiv ℝ f x (w x) := by
    conv_rhs => rw [← pair_basis_sum (w x)]
    simp [map_sum, mul_comm]
  unfold pairDiv
  rw [← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (f • w) x (basisVec i) i = _
  rw [(hf.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
  simp [add_comm, mul_comm]
private lemma pair_compact_integrable {f : E3 → ℝ} {R : ℝ}
    (hc : Continuous f) (hz : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable f volume := by
  let K := Metric.closedBall (0 : E3) R
  have hi : IntegrableOn f K volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (hz x (by simpa [K, Metric.mem_closedBall] using hx)).symm
  rw [← he]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr hi
private lemma pair_compact_div (w : E3 → E3) (hw : ContDiff ℝ 1 w)
    {R : ℝ} (hz : ∀ x, R < ‖x‖ → w x = 0) :
    (∫ x, pairDiv w x) = 0 := by
  have hd (x : E3) (hx : R < ‖x‖) : fderiv ℝ w x = 0 := by
    have he : w =ᶠ[𝓝 x] fun _ => (0 : E3) := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds hx)] with y hy
      exact hz y hy
    rw [he.fderiv_eq]
    simp
  have hi (i : Fin 3) :
      Integrable (fun x => fderiv ℝ w x (basisVec i) i) volume ∧
      (∫ x, fderiv ℝ w x (basisVec i) i) = 0 := by
    let P : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : Continuous (fun x => fderiv ℝ w x (basisVec i) i) :=
      P.continuous.comp ((hw.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := basisVec i)))
    have hi := pair_compact_integrable (R := R) hc (by
      intro x hx
      simp [hd x hx])
    have hf : Integrable (P ∘ w) volume :=
      pair_compact_integrable (R := R) (P.continuous.comp hw.continuous)
        (by intro x hx; simp [hz x hx])
    have he (x : E3) :
        fderiv ℝ (P ∘ w) x (basisVec i) = fderiv ℝ w x (basisVec i) i := by
      rw [(P.hasFDerivAt.comp x
        (hw.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      <;> rfl
    have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E3)) (v := basisVec i)
      (f := fun _ : E3 => (1 : ℝ)) (g := P ∘ w)
      (by simp)
      (by simpa only [one_mul, he] using hi)
      (by simpa only [one_mul] using hf)
      (fun _ _ => differentiableAt_const _)
      (fun x _ => P.differentiableAt.comp x (hw.differentiable one_ne_zero x))
    exact ⟨hi, by simpa [he] using H⟩
  unfold pairDiv
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hi i).2)
/-- A field that is `C¹` near the closed exterior of a ball agrees there with a `C¹` field on the whole space. -/
private lemma pair_extend (w : E3 → E3) {d : ℝ} (hd : 0 ≤ d) (hw : ∀ x, d ≤ ‖x‖ → ContDiffAt ℝ 1 w x) :
    ∃ W : E3 → E3, ContDiff ℝ 1 W ∧ ∀ x, d ≤ ‖x‖ → W x = w x := by
  rcases hd.eq_or_lt with h0 | h0
  · exact ⟨w, contDiff_iff_contDiffAt.mpr fun x => hw x (h0 ▸ norm_nonneg x), fun _ _ => rfl⟩
  let O : Set E3 := {y | ContDiffAt ℝ 1 w y}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun x hx => ContDiffAt.eventually hx (by simp)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : E3) d).exists_thickening_subset_open hO
    fun x hx => hw x (by simpa using (mem_sphere_zero_iff_norm.mp hx).ge)
  let e : ℝ := max (d / 2) (d - δ / 2)
  have he0 : 0 < e := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hed : e < d := max_lt (by linarith) (by linarith)
  have hin (y : E3) (hy : e ≤ ‖y‖) : ContDiffAt ℝ 1 w y := by
    rcases le_or_gt d ‖y‖ with h | h
    · exact hw y h
    · have hy0 : 0 < ‖y‖ := he0.trans_le hy
      refine hsub (Metric.mem_thickening_iff.mpr ⟨(d / ‖y‖) • y, ?_, ?_⟩)
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      · have h1 : y - (d / ‖y‖) • y = (1 - d / ‖y‖) • y := by module
        have h2 : 1 - d / ‖y‖ ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hy0]
          linarith
        have h3 : d - δ / 2 ≤ ‖y‖ := (le_max_right _ _).trans hy
        rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonpos h2]
        have h4 : -(1 - d / ‖y‖) * ‖y‖ = d - ‖y‖ := by field_simp; ring
        rw [h4]
        linarith
  let χ : E3 → ℝ := fun x => Real.smoothTransition ((‖x‖ ^ 2 - e ^ 2) / (d ^ 2 - e ^ 2))
  have hde : 0 < d ^ 2 - e ^ 2 := by nlinarith
  have hχ : ContDiff ℝ 1 χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  refine ⟨fun x => χ x • w x, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · rcases le_or_gt e ‖x‖ with h | h
    · exact hχ.contDiffAt.smul (hin x h)
    · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      have hy' : ‖y‖ < e := hy
      have h1 : χ y = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) hde.le)
      simp [h1]
  · have h1 : χ x = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hde).mpr (by nlinarith [norm_nonneg x]))
    simp [h1]
private lemma pair_div_continuous {W : E3 → E3} (hW : ContDiff ℝ 1 W) : Continuous (pairDiv W) := by
  unfold pairDiv
  refine continuous_finsetSum _ fun i _ => ?_
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
    ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const)
private lemma pair_gauss_ball {W : E3 → E3} (hW : ContDiff ℝ 1 W) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.closedBall (0 : E3) R, pairDiv W x = radialFlux W R := by
  have hWi (i : Fin 3) : ContDiff ℝ 1 fun x => W x i := (contDiff_euclidean.mp hW) i
  have hd (i : Fin 3) (x : E3) : fderiv ℝ (fun x => W x i) x (basisVec i) = fderiv ℝ W x (basisVec i) i := by
    have h : fderiv ℝ (fun x => W x i) x = _ := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
      (hW.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [h]
    rfl
  have hi (i : Fin 3) : IntegrableOn (fun x => fderiv ℝ W x (basisVec i) i) (Metric.closedBall (0 : E3) R) volume := by
    simp only [← hd]
    exact (((hWi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  unfold pairDiv
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [← hd, fun i => ball_gauss_sphereInt (hWi i) i 0 hR]
  unfold radialFlux sphereInt
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun om => ?_)
    simp [PiLp.inner_apply, mul_comm]
  · intro i _
    have hc : Continuous fun om : Metric.sphere (0 : E3) 1 =>
        W (0 + R • (om : E3)) i * (R⁻¹ • (0 + R • (om : E3) - 0)) i := by
      have := (hWi i).continuous
      have h1 : Continuous fun om : Metric.sphere (0 : E3) 1 => W (0 + R • (om : E3)) i :=
        this.comp (by fun_prop)
      have h2 : Continuous fun om : Metric.sphere (0 : E3) 1 => (R⁻¹ • (0 + R • (om : E3) - 0)) i := by fun_prop
      exact h1.mul h2
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma pair_gauss_shell (w : E3 → E3) {d R : ℝ} (hd : 0 ≤ d) (hR : d < R)
    (hw : ∀ x, d ≤ ‖x‖ → ContDiffAt ℝ 1 w x) :
    (∫ x in Metric.ball (0 : E3) R ∩ exterior d, pairDiv w x) =
      radialFlux w R - radialFlux w d := by
  obtain ⟨W, hW, he⟩ := pair_extend w hd hw
  have hflux {r : ℝ} (hr : d ≤ r) : radialFlux w r = radialFlux W r := by
    unfold radialFlux sphereInt
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun om => ?_)
    have h1 : ‖(0 : E3) + r • (om : E3)‖ = r := by
      rw [zero_add]
      exact norm_smul_direction (hd.trans hr) om
    beta_reduce
    rw [he _ (h1.symm ▸ hr)]
  have hball {r : ℝ} (hr : 0 ≤ r) : ∫ x in Metric.closedBall (0 : E3) r, pairDiv W x = radialFlux W r := by
    rcases hr.eq_or_lt with h | h
    · subst h
      have : volume (Metric.closedBall (0 : E3) 0) = 0 := by simp
      rw [setIntegral_measure_zero _ this]
      simp [radialFlux, sphereInt]
    · exact pair_gauss_ball hW h
  have hr : (volume : Measure E3).restrict (Metric.ball 0 R ∩ exterior d) =
      volume.restrict (Metric.closedBall 0 R \ Metric.closedBall 0 d) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [ae_norm_ne R] with x hx
    change x ∈ Metric.ball (0 : E3) R ∩ exterior d ↔ x ∈ Metric.closedBall (0 : E3) R \ Metric.closedBall 0 d
    simp [exterior, lt_iff_le_and_ne, hx]
  have hc := pair_div_continuous hW
  have hdiv : ∫ x in Metric.ball (0 : E3) R ∩ exterior d, pairDiv w x =
      ∫ x in Metric.ball (0 : E3) R ∩ exterior d, pairDiv W x := by
    refine setIntegral_congr_fun (measurableSet_ball.inter (exterior_measurable d)) fun x hx => ?_
    have h1 : W =ᶠ[𝓝 x] w := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx.2] with y hy
      exact he y (le_of_lt hy)
    unfold pairDiv
    rw [h1.fderiv_eq]
  have hsplit : ∫ x in Metric.closedBall (0 : E3) R \ Metric.closedBall 0 d, pairDiv W x =
      (∫ x in Metric.closedBall (0 : E3) R, pairDiv W x) - ∫ x in Metric.closedBall (0 : E3) d, pairDiv W x := by
    have hi : IntegrableOn (pairDiv W) (Metric.closedBall (0 : E3) R) volume :=
      hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact setIntegral_sdiff measurableSet_closedBall hi (Metric.closedBall_subset_closedBall hR.le)
  rw [hdiv, hr, hsplit, hball (hd.trans hR.le), hball hd, hflux hR.le, hflux le_rfl]
private lemma pair_unit_ball_volume :
    volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
  have hg : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Real.Gamma_one_half_eq]
    ring
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one,
    one_pow, one_mul, hg]
  congr 1
  have hp := Real.pi_pos
  apply (div_eq_iff (by positivity : (3 : ℝ) / 4 * Real.sqrt Real.pi ≠ 0)).mpr
  rw [show Real.sqrt Real.pi ^ 3 =
    Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi by ring, Real.sq_sqrt hp.le]
  ring
open MeasureTheory.Measure in
private lemma pair_radial_integral {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s => s ^ 2 * f s) (Ioi 0) volume) :
    Integrable (fun x : E3 => f ‖x‖) volume ∧
      (∫ x : E3, f ‖x‖) = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * f s := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hp : 0 ≤ 4 * Real.pi / 3 := by positivity
  constructor
  · rw [integrable_fun_norm_addHaar]
    simpa [hdim, smul_eq_mul] using hf
  · rw [integral_fun_norm_addHaar]
    simp [hdim, smul_eq_mul, nsmul_eq_mul, measureReal_def,
      pair_unit_ball_volume, ENNReal.toReal_ofReal hp]
    try rw [ENNReal.toReal_ofReal (by positivity)]
    ring
private lemma pair_total_div (w : E3 → E3) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ x, d ≤ ‖x‖ → ContDiffAt ℝ 1 w x)
    {F : E3 → ℝ} (hF : IntegrableOn F (exterior d) volume)
    (he : ∀ x, d < ‖x‖ → pairDiv w x = F x)
    (hb : Tendsto (radialFlux w) atTop (𝓝 0)) :
    (∫ x in exterior d, F x) = -radialFlux w d := by
  let μ : Measure E3 := volume.restrict (exterior d)
  let B : ℕ → Set E3 := fun n => Metric.ball 0 (n : ℝ)
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_ball
  have hi : Integrable F μ := hF
  have ht : Tendsto (fun n : ℕ => ∫ x, (B n).indicator F x ∂μ) atTop
      (𝓝 (∫ x, F x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun n => (hi.indicator (hB n)).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ B n
        · simp [hx]
        · simp [hx]
    · refine Eventually.of_forall fun x => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ‖x‖)] with n hn
      have hx : x ∈ B n := by simpa [B, Metric.mem_ball] using hn
      simp [hx]
  have ht' : Tendsto (fun n : ℕ => ∫ x, (B n).indicator F x ∂μ) atTop
      (𝓝 (-radialFlux w d)) := by
    have hlim := (hb.comp tendsto_natCast_atTop_atTop).sub
      (tendsto_const_nhds (x := radialFlux w d))
    rw [zero_sub] at hlim
    apply hlim.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop d)] with n hn
    change radialFlux w (n : ℝ) - radialFlux w d = _
    rw [← pair_gauss_shell w hd hn hw, integral_indicator (hB n)]
    unfold μ
    rw [Measure.restrict_restrict (hB n)]
    apply setIntegral_congr_fun ((hB n).inter (exterior_measurable d))
    intro x hx
    exact he x hx.2
  exact tendsto_nhds_unique ht ht'
private lemma pair_ae_nonzero : ∀ᵐ x : E3, x ≠ 0 := by
  rw [ae_iff]
  simp
private lemma pair_whole_div (w : E3 → E3) (hw : ContDiff ℝ 1 w)
    {F : E3 → ℝ} (hF : Integrable F volume)
    (he : ∀ x, x ≠ 0 → pairDiv w x = F x)
    (hb : Tendsto (radialFlux w) atTop (𝓝 0)) :
    (∫ x, F x) = 0 := by
  have hm : volume.restrict (exterior 0) = (volume : Measure E3) := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [pair_ae_nonzero] with x hx
    exact norm_pos_iff.mpr hx
  have H := pair_total_div w (d := 0) le_rfl (fun x _ => hw.contDiffAt)
    hF.integrableOn (fun x hx => he x (norm_pos_iff.mp hx)) hb
  rw [hm] at H
  simpa [radialFlux, sphereInt] using H
private lemma sphere_point_norm {R : ℝ} (hR : 0 < R)
    (om : Metric.sphere (0 : E3) 1) : ‖(0 : E3) + R • (om : E3)‖ = R := by
  have hom : ‖(om : E3)‖ = 1 := by
    simpa [Metric.mem_sphere] using om.property
  simp [norm_smul, hom, abs_of_pos hR]
private lemma pair_flux_sub {w z : E3 → E3} (hw : Continuous w) (hz : Continuous z)
    (R : ℝ) :
    radialFlux (fun x => w x - z x) R = radialFlux w R - radialFlux z R := by
  let μ := (volume : Measure E3).toSphere
  have hi (a : E3 → E3) (ha : Continuous a) :
      Integrable (fun om : Metric.sphere (0 : E3) 1 =>
        ⟪a (0 + R • (om : E3)), R⁻¹ • (0 + R • (om : E3))⟫) μ := by
    have hc : Continuous (fun om : Metric.sphere (0 : E3) 1 =>
        ⟪a (0 + R • (om : E3)), R⁻¹ • (0 + R • (om : E3))⟫) := by
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold radialFlux sphereInt
  simp only [inner_sub_left]
  rw [integral_sub (hi w hw) (hi z hz), mul_sub]
private lemma pair_flux_eq {w : E3 → E3} {R c : ℝ} (hR : 0 < R) (f : E3 → ℝ)
    (he : ∀ x, ‖x‖ = R → ⟪w x, R⁻¹ • x⟫ = c * f x) :
    radialFlux w R = c * sphereInt 0 R f := by
  unfold radialFlux sphereInt
  rw [mul_left_comm c]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun om => he _ (sphere_point_norm hR om)
private lemma pair_flux_decay (w : E3 → E3) (B : ℝ → ℝ)
    (hB : Tendsto (fun R => R ^ 2 * B R) atTop (𝓝 0))
    (hw : ∀ᶠ R in atTop, 0 ≤ B R ∧
      ∀ x : E3, ‖x‖ = R → |⟪w x, R⁻¹ • x⟫| ≤ B R) :
    Tendsto (radialFlux w) atTop (𝓝 0) := by
  let μ := (volume : Measure E3).toSphere
  let m := ∫ _ : Metric.sphere (0 : E3) 1, (1 : ℝ) ∂μ
  have hm : 0 ≤ m := integral_nonneg fun _ => zero_le_one
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun R => R ^ 2 * B R * m) atTop (𝓝 0) := by
    simpa using hB.mul_const m
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hw, eventually_gt_atTop (0 : ℝ)] with R hR hpos
  let f := fun om : Metric.sphere (0 : E3) 1 =>
    ⟪w (0 + R • (om : E3)), R⁻¹ • (0 + R • (om : E3))⟫
  have hf : ‖∫ om, f om ∂μ‖ ≤ B R * m := by
    by_cases hi : Integrable f μ
    · calc
        ‖∫ om, f om ∂μ‖ ≤ ∫ om, ‖f om‖ ∂μ := norm_integral_le_integral_norm f
        _ ≤ ∫ _ : Metric.sphere (0 : E3) 1, B R * 1 ∂μ := by
          apply integral_mono hi.norm (integrable_const _)
          intro om
          change ‖f om‖ ≤ B R * 1
          rw [Real.norm_eq_abs, mul_one]
          exact hR.2 _ (sphere_point_norm hpos om)
        _ = B R * m := by rw [integral_const_mul]
    · rw [integral_undef hi, norm_zero]
      exact mul_nonneg hR.1 hm
  change ‖R ^ 2 * ∫ om, f om ∂μ‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R), mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (sq_nonneg R)
private def pairLinear (A : M3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := mulV A
      map_add' := by
        intro x y
        ext i
        simp [mulV, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        simp [mulV, Finset.mul_sum, mul_left_comm] }
private lemma pair_mat_smooth (A : M3) : ContDiff ℝ 1 (mulV A) :=
  (pairLinear A).contDiff
private lemma pair_mat_basis (A : M3) (i j : Fin 3) :
    mulV A (basisVec i) j = A j i := by
  simp [mulV, basisVec, PiLp.single_apply]
private lemma pair_mat_div (A : M3) (x : E3) :
    pairDiv (mulV A) x = A.trace := by
  change (∑ i, fderiv ℝ (pairLinear A) x (basisVec i) i) = _
  rw [ContinuousLinearMap.fderiv]
  change (∑ i, mulV A (basisVec i) i) = _
  simp [pair_mat_basis, Matrix.trace, Matrix.diag]
private lemma pair_grad_eval (f : E3 → ℝ) (x y : E3) :
    ⟪gradient f x, y⟫ = fderiv ℝ f x y := by
  change (InnerProductSpace.toDual ℝ E3 (gradient f x)) y = _
  unfold gradient
  rw [LinearIsometryEquiv.apply_symm_apply]
private lemma pair_grad_cont {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)
private lemma pair_grad_smooth {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  exact (InnerProductSpace.toDual ℝ E3).symm.contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))
private lemma pair_div_smul {f : E3 → ℝ} {w : E3 → E3} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hw : DifferentiableAt ℝ w x) :
    pairDiv (fun y => f y • w y) x =
      ⟪gradient f x, w x⟫ + f x * pairDiv w x := by
  rw [pair_div_weight hf hw, pair_grad_eval]
private lemma pair_div_sub {w z : E3 → E3} {x : E3}
    (hw : DifferentiableAt ℝ w x) (hz : DifferentiableAt ℝ z x) :
    pairDiv (fun y => w y - z y) x = pairDiv w x - pairDiv z x := by
  unfold pairDiv
  change (∑ i, fderiv ℝ (w - z) x (basisVec i) i) = _
  rw [(hw.hasFDerivAt.sub hz.hasFDerivAt).fderiv, ← Finset.sum_sub_distrib]
  rfl
private lemma pair_inner_eval (L K : E3 →L[ℝ] E3) (x y : E3) :
    fderiv ℝ (fun z => ⟪L z, K z⟫) x y = ⟪L x, K y⟫ + ⟪L y, K x⟫ := by
  let T : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ E3).toContinuousLinearEquiv.toContinuousLinearMap
  let D := T.comp L
  have hD : HasFDerivAt D D x := D.hasFDerivAt
  have hK : HasFDerivAt K K x := K.hasFDerivAt
  change fderiv ℝ (fun z => D z (K z)) x y = _
  erw [(hD.clm_apply hK).fderiv]
  first
  | rfl
  | exact add_comm _ _
private lemma pair_norm_sq_deriv (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E3 x) x := by
  let I := ContinuousLinearMap.id ℝ E3
  have hd : DifferentiableAt ℝ (fun z : E3 => ⟪z, z⟫) x :=
    differentiableAt_id.inner ℝ differentiableAt_id
  have he : fderiv ℝ (fun z : E3 => ⟪z, z⟫) x =
      (2 : ℝ) • InnerProductSpace.toDual ℝ E3 x := by
    ext y
    change fderiv ℝ (fun z => ⟪I z, I z⟫) x y = _
    rw [pair_inner_eval]
    change ⟪x, y⟫ + ⟪y, x⟫ = 2 * ⟪x, y⟫
    rw [real_inner_comm x y, two_mul]
  have h := hd.hasFDerivAt
  rw [he] at h
  simpa only [real_inner_self_eq_norm_sq] using h
private lemma pair_norm_deriv {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖)
      (‖x‖⁻¹ • InnerProductSpace.toDual ℝ E3 x) x := by
  have hp := norm_pos_iff.mpr hx
  have h := (Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt
    x (pair_norm_sq_deriv x)
  have he : (2 * ‖x‖)⁻¹ * 2 = ‖x‖⁻¹ := by field_simp
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), smul_smul,
    one_div, he] using h
private lemma pair_radial_grad {v : ℝ → ℝ} {x : E3} {a : ℝ}
    (hx : x ≠ 0) (hv : HasDerivAt v a ‖x‖) :
    gradient (fun y : E3 => v ‖y‖) x = (a / ‖x‖) • x := by
  apply ext_inner_right ℝ
  intro y
  rw [pair_grad_eval]
  change fderiv ℝ (v ∘ (fun z : E3 => ‖z‖)) x y = _
  rw [(hv.comp_hasFDerivAt x (pair_norm_deriv hx)).fderiv]
  simp [real_inner_smul_left, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
private lemma pair_radial_grad_norm {v dv : ℝ → ℝ}
    (hv : ∀ s > 0, HasDerivAt v (dv s) s) {x : E3} (hx : x ≠ 0) :
    ‖gradient (fun y : E3 => v ‖y‖) x‖ = |dv ‖x‖| := by
  have hp := norm_pos_iff.mpr hx
  rw [pair_radial_grad hx (hv _ hp), norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
private def pairU (v : ℝ → ℝ) (x : E3) : ℝ := v ‖x‖
private def pairPhi (v : ℝ → ℝ) (g : E3 → ℝ) (x : E3) : ℝ :=
  Real.log (g x) + v ‖x‖
private def pairD (v : ℝ → ℝ) (g : E3 → ℝ) (x : E3) : ℝ :=
  g x * ‖gradient (pairPhi v g) x‖ ^ 2
private def pairC (v : ℝ → ℝ) (g : E3 → ℝ) (x : E3) : ℝ :=
  g x * ⟪gradient (pairPhi v g) x, gradient (pairU v) x⟫
private def pairV (v : ℝ → ℝ) (x : E3) : ℝ :=
  ‖gradient (pairU v) x‖ ^ 2
private def pairLap (dv ddv : ℝ → ℝ) (x : E3) : ℝ :=
  ddv ‖x‖ + 2 / ‖x‖ * dv ‖x‖
private lemma pair_bounded_mul {g F : E3 → ℝ} {M : ℝ}
    (hg : Continuous g) (hp : ∀ x, 0 < g x) (hM : ∀ x, g x ≤ M)
    (hF : Integrable F volume) :
    Integrable (fun x => g x * F x) volume := by
  refine (hF.norm.const_mul M).mono'
    (hg.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs (g x), abs_of_pos (hp x)]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
private lemma pair_V_integral {v dv : ℝ → ℝ}
    (hv : ∀ s > 0, HasDerivAt v (dv s) s)
    (hi : IntegrableOn (fun s => s ^ 2 * dv s ^ 2) (Ioi 0) volume) :
    Integrable (pairV v) volume ∧
      (∫ x, pairV v x) = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2 := by
  obtain ⟨h1, h2⟩ := pair_radial_integral (f := fun s => dv s ^ 2) hi
  have he : pairV v =ᵐ[volume] fun x : E3 => dv ‖x‖ ^ 2 := by
    filter_upwards [pair_ae_nonzero] with x hx
    unfold pairV pairU
    rw [pair_radial_grad_norm hv hx, sq_abs]
  exact ⟨h1.congr he.symm, (integral_congr_ae he).trans h2⟩
section SoftPair
variable {Pe gmax : ℝ} {Lh : M3} {v dv : ℝ → ℝ} {g : E3 → ℝ}
private lemma pair_phi_smooth (h : IsPairState Pe Lh v dv g gmax) :
    ContDiff ℝ 1 (pairPhi v g) :=
  (h.smooth.log (fun x => (h.pos x).ne')).add h.potential_smooth
private lemma pair_grad_relation (h : IsPairState Pe Lh v dv g gmax) (x : E3) :
    g x • gradient (pairPhi v g) x =
      gradient g x + g x • gradient (pairU v) x := by
  have hg := h.smooth.differentiable one_ne_zero x
  have hu : DifferentiableAt ℝ (pairU v) x :=
    h.potential_smooth.differentiable one_ne_zero x
  have hl := (Real.hasDerivAt_log (h.pos x).ne').comp_hasFDerivAt x hg.hasFDerivAt
  apply ext_inner_right ℝ
  intro y
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
    pair_grad_eval, pair_grad_eval, pair_grad_eval]
  change g x * fderiv ℝ (fun z => Real.log (g z) + pairU v z) x y = _
  erw [(hl.add hu.hasFDerivAt).fderiv]
  simp
  have hx := (h.pos x).ne'
  field_simp
  <;> ring
private lemma pair_C_integrable (h : IsPairState Pe Lh v dv g gmax) :
    Integrable (pairC v g) volume := by
  have hD : Integrable (pairD v g) volume := h.finite_entropy
  have hV := pair_bounded_mul h.smooth.continuous h.pos h.le_max
    (pair_V_integral h.potential_deriv h.sq_int).1
  have hφ := pair_grad_cont (pair_phi_smooth h)
  have hu : Continuous (gradient (pairU v)) := pair_grad_cont h.potential_smooth
  have hc : Continuous (pairC v g) :=
    h.smooth.continuous.mul (hφ.inner hu)
  refine (hD.add hV).mono' hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  unfold pairC pairD pairV
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (h.pos x)]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.pos x).le
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg
    (‖gradient (pairPhi v g) x‖ - ‖gradient (pairU v) x‖),
    sq_nonneg ‖gradient (pairPhi v g) x‖, sq_nonneg ‖gradient (pairU v) x‖]
private lemma pair_entropy_identity (h : IsPairState Pe Lh v dv g gmax) :
    (∫ x, pairD v g x) = ∫ x, pairC v g x := by
  let u := pairU v
  let p := pairPhi v g
  let J := pairFlux Pe Lh g u
  let A : E3 → E3 := fun x => p x • J x - (g x * Pe) • mulV Lh x
  let B : E3 → E3 := fun x => u x • J x
  have hu : ContDiff ℝ 1 u := h.potential_smooth
  have hp : ContDiff ℝ 1 p := pair_phi_smooth h
  have hJ : ContDiff ℝ 1 J := h.flux_smooth
  have hL := pair_mat_smooth Lh
  have hgp : ContDiff ℝ 1 (fun x => g x * Pe) := h.smooth.mul contDiff_const
  have hA : ContDiff ℝ 1 A := (hp.smul hJ).sub (hgp.smul hL)
  have hB : ContDiff ℝ 1 B := hu.smul hJ
  have ha : Tendsto (radialFlux A) atTop (𝓝 0) := h.boundary_entropy
  have hb : Tendsto (radialFlux B) atTop (𝓝 0) := h.boundary_energy
  have hlim : Tendsto (radialFlux (fun x => A x - B x)) atTop (𝓝 0) := by
    have hh := ha.sub hb
    rw [sub_zero] at hh
    exact hh.congr' (Eventually.of_forall fun R =>
      (pair_flux_sub hA.continuous hB.continuous R).symm)
  have hD : Integrable (pairD v g) volume := h.finite_entropy
  have hC := pair_C_integrable h
  have hi : Integrable (fun x => 2 * (pairC v g x - pairD v g x)) volume :=
    (hC.sub hD).const_mul 2
  have he : ∀ x : E3, x ≠ 0 →
      pairDiv (fun y => A y - B y) x = 2 * (pairC v g x - pairD v g x) := by
    intro x _
    have hdx := hJ.differentiable one_ne_zero x
    have hpx := hp.differentiable one_ne_zero x
    have hux := hu.differentiable one_ne_zero x
    have hlx := hL.differentiable one_ne_zero x
    have hgx := hgp.differentiable one_ne_zero x
    have hj : pairDiv J x = 0 := h.stationary x
    have htr : pairDiv (mulV Lh) x = 0 := (pair_mat_div Lh x).trans h.Lh_trace
    have hgp' : gradient (fun y => g y * Pe) x = Pe • gradient g x := by
      apply ext_inner_right ℝ
      intro y
      rw [real_inner_smul_left, pair_grad_eval, pair_grad_eval]
      erw [((h.smooth.differentiable one_ne_zero x).hasFDerivAt.mul_const Pe).fderiv]
      simp [mul_comm]
    have hrel : gradient g x = g x • gradient p x - g x • gradient u x :=
      eq_sub_of_add_eq (pair_grad_relation h x).symm
    have hjx : J x = (Pe * g x) • mulV Lh x - (2 : ℝ) • (g x • gradient p x) := by
      change (Pe * g x) • mulV Lh x -
        (2 : ℝ) • (gradient g x + g x • gradient u x) = _
      rw [← pair_grad_relation h x]
    rw [pair_div_sub (hA.differentiable one_ne_zero x)
      (hB.differentiable one_ne_zero x)]
    unfold A B
    rw [pair_div_sub (w := fun y => p y • J y)
      (z := fun y => (g y * Pe) • mulV Lh y) (hpx.smul hdx) (hgx.smul hlx),
      pair_div_smul hpx hdx, pair_div_smul hgx hlx, pair_div_smul hux hdx,
      hj, htr, hgp', hrel, hjx]
    change _ = 2 * (g x * ⟪gradient p x, gradient u x⟫ -
      g x * ‖gradient p x‖ ^ 2)
    simp only [inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (gradient u x) (gradient p x)]
    ring
  have H := pair_whole_div _ (hA.sub hB) hi he hlim
  rw [integral_const_mul, integral_sub hC hD] at H
  linarith
private lemma pair_entropy_bound (h : IsPairState Pe Lh v dv g gmax) :
    (∫ x, pairD v g x) ≤
      gmax * (4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2) := by
  have hD : Integrable (pairD v g) volume := h.finite_entropy
  have hC := pair_C_integrable h
  obtain ⟨hV, hVe⟩ := pair_V_integral h.potential_deriv h.sq_int
  have hU := pair_bounded_mul h.smooth.continuous h.pos h.le_max hV
  have hpoint (x : E3) :
      2 * pairC v g x ≤ pairD v g x + g x * pairV v x := by
    unfold pairC pairD pairV
    rw [← mul_add, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (h.pos x).le
    have hinner := real_inner_le_norm (gradient (pairPhi v g) x) (gradient (pairU v) x)
    nlinarith [sq_nonneg
      (‖gradient (pairPhi v g) x‖ - ‖gradient (pairU v) x‖)]
  have H := integral_mono (hC.const_mul 2) (hD.add hU) hpoint
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, integral_add hD hU, ← pair_entropy_identity h] at H
  calc
    (∫ x, pairD v g x) ≤ ∫ x, g x * pairV v x := by linarith
    _ ≤ ∫ x, gmax * pairV v x := by
      apply integral_mono hU (hV.const_mul _)
      intro x
      exact mul_le_mul_of_nonneg_right (h.le_max x) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, hVe]
end SoftPair
private lemma pair_radial_laplacian {v dv ddv : ℝ → ℝ}
    (hv : ∀ s > 0, HasDerivAt v (dv s) s)
    (hdv : ∀ s > 0, HasDerivAt dv (ddv s) s)
    {x : E3} (hx : x ≠ 0) :
    pairDiv (gradient (pairU v)) x = pairLap dv ddv x := by
  let f : E3 → ℝ := fun y => dv ‖y‖ / ‖y‖
  have hp := norm_pos_iff.mpr hx
  have he : gradient (pairU v) =ᶠ[𝓝 x] fun y => f y • y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact pair_radial_grad hy (hv _ (norm_pos_iff.mpr hy))
  have hd := (hdv _ hp).div (hasDerivAt_id' ‖x‖) hp.ne'
  have hf : DifferentiableAt ℝ f x :=
    (hd.comp_hasFDerivAt x (pair_norm_deriv hx)).differentiableAt
  have hg : gradient f x =
      ((ddv ‖x‖ * ‖x‖ - dv ‖x‖ * 1) / ‖x‖ ^ 2 / ‖x‖) • x :=
    pair_radial_grad hx hd
  have hid : pairDiv (fun y : E3 => y) x = 3 := by
    simp [pairDiv, basisVec, PiLp.single_apply]
  have hde : pairDiv (gradient (pairU v)) x = pairDiv (fun y => f y • y) x := by
    unfold pairDiv
    rw [he.fderiv_eq]
  rw [hde, pair_div_smul (w := fun y : E3 => y) hf differentiableAt_id,
    hg, hid, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  unfold f pairLap
  field_simp
  <;> ring
private lemma pair_potential_boundary {v dv : ℝ → ℝ} {g : E3 → ℝ} {M : ℝ}
    (hv : ∀ s > 0, HasDerivAt v (dv s) s)
    (hdec : Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0))
    (hg : ∀ x, |g x| ≤ M) :
    Tendsto (radialFlux (fun x => g x • gradient (pairU v) x)) atTop (𝓝 0) := by
  have hM := (abs_nonneg (g 0)).trans (hg 0)
  apply pair_flux_decay _ (fun R => M * |dv R|)
  · have ht := hdec.abs.const_mul M
    simp only [abs_zero, mul_zero] at ht
    apply ht.congr'
    refine Eventually.of_forall fun R => ?_
    change M * |R ^ 2 * dv R| = R ^ 2 * (M * |dv R|)
    rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    refine ⟨mul_nonneg hM (abs_nonneg _), ?_⟩
    intro x hx
    have hp : 0 < ‖x‖ := hx.symm ▸ hR
    have hn : ‖R⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hx,
        inv_mul_cancel₀ hR.ne']
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, mul_one, norm_smul, Real.norm_eq_abs]
    unfold pairU
    rw [pair_radial_grad_norm hv (norm_pos_iff.mp hp), hx]
    exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
private lemma pair_lap_integral {v dv ddv : ℝ → ℝ}
    (hv : ∀ s > 0, HasDerivAt v (dv s) s)
    (hC2 : ContDiff ℝ 2 (fun r : E3 => v ‖r‖))
    (hdv : ∀ s > 0, HasDerivAt dv (ddv s) s)
    (hdec : Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0))
    (hi : IntegrableOn (fun s => s ^ 2 * (ddv s + 2 / s * dv s)) (Ioi 0) volume) :
    Integrable (pairLap dv ddv) volume ∧
      (∫ x, pairLap dv ddv x) = 0 ∧
      (∫ s in Ioi (0 : ℝ), s ^ 2 * (ddv s + 2 / s * dv s)) = 0 := by
  obtain ⟨h1, h2⟩ := pair_radial_integral (f := fun s => ddv s + 2 / s * dv s) hi
  have hB : Tendsto (radialFlux (gradient (pairU v))) atTop (𝓝 0) := by
    simpa using pair_potential_boundary (g := fun _ => 1) (M := 1)
      hv hdec (by simp)
  have hG : ContDiff ℝ 1 (gradient (pairU v)) := pair_grad_smooth hC2
  have hz : (∫ x, pairLap dv ddv x) = 0 :=
    pair_whole_div _ hG h1 (fun _ hx => pair_radial_laplacian hv hdv hx) hB
  refine ⟨h1, hz, ?_⟩
  change (∫ x, pairLap dv ddv x) = _ at h2
  rw [hz] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left (by positivity)
private lemma pair_positive_part {dv ddv : ℝ → ℝ}
    (hsq : IntegrableOn (fun s => s ^ 2 * dv s ^ 2) (Ioi 0) volume)
    (hlap : IntegrableOn (fun s => s ^ 2 * (ddv s + 2 / s * dv s)) (Ioi 0) volume)
    (hz : (∫ s in Ioi (0 : ℝ), s ^ 2 * (ddv s + 2 / s * dv s)) = 0) :
    (∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2) ≤
      ∫ s in Ioi (0 : ℝ), s ^ 2 * max (dv s ^ 2 - (ddv s + 2 / s * dv s)) 0 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f := fun s : ℝ => s ^ 2 * dv s ^ 2
  let l := fun s : ℝ => s ^ 2 * (ddv s + 2 / s * dv s)
  have hf : Integrable f μ := hsq
  have hl : Integrable l μ := hlap
  have hmax : Integrable (fun s => max (f s - l s) 0) μ := by
    have hi := hf.sub hl
    refine ((hi.add hi.norm).div_const 2).congr ?_
    refine Eventually.of_forall fun s => ?_
    change (f s - l s + ‖f s - l s‖) / 2 = max (f s - l s) 0
    rw [Real.norm_eq_abs]
    rcases le_total 0 (f s - l s) with hs | hs
    · rw [abs_of_nonneg hs, max_eq_left hs]
      ring
    · rw [abs_of_nonpos hs, max_eq_right hs]
      ring
  have he (s : ℝ) : s ^ 2 * max (dv s ^ 2 - (ddv s + 2 / s * dv s)) 0 =
      max (f s - l s) 0 := by
    unfold f l
    rw [mul_max_of_nonneg _ _ (sq_nonneg s), mul_zero, mul_sub]
  simp_rw [he]
  have H := integral_mono (hf.sub hl) hmax
    (fun s => le_max_left (f s - l s) 0)
  change (∫ s, l s ∂μ) = 0 at hz
  simp only [Pi.sub_apply] at H
  rw [integral_sub hf hl, hz, sub_zero] at H
  exact H
private lemma pair_weighted_identity {Pe gmax : ℝ} {Lh : M3}
    {v dv ddv : ℝ → ℝ} {g : E3 → ℝ}
    (h : IsPairState Pe Lh v dv g gmax)
    (hC2 : ContDiff ℝ 2 (fun r : E3 => v ‖r‖))
    (hdv : ∀ s > 0, HasDerivAt dv (ddv s) s)
    (hdec : Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0))
    (hl : Integrable (pairLap dv ddv) volume) :
    (∫ x, pairD v g x) = ∫ x, g x * (pairV v x - pairLap dv ddv x) := by
  have hG : ContDiff ℝ 1 (gradient (pairU v)) := pair_grad_smooth hC2
  have hC := pair_C_integrable h
  have hV := (pair_V_integral h.potential_deriv h.sq_int).1
  have hK : Integrable (fun x => g x * (pairV v x - pairLap dv ddv x)) volume :=
    pair_bounded_mul h.smooth.continuous h.pos h.le_max (hV.sub hl)
  have hB := pair_potential_boundary (g := g) (M := gmax)
    h.potential_deriv hdec (fun x => by rw [abs_of_pos (h.pos x)]; exact h.le_max x)
  have he (x : E3) (hx : x ≠ 0) :
      pairDiv (fun y => g y • gradient (pairU v) y) x =
        pairC v g x - g x * (pairV v x - pairLap dv ddv x) := by
    have hr : gradient g x =
        g x • gradient (pairPhi v g) x - g x • gradient (pairU v) x :=
      eq_sub_of_add_eq (pair_grad_relation h x).symm
    rw [pair_div_smul (h.smooth.differentiable one_ne_zero x)
      (hG.differentiable one_ne_zero x), pair_radial_laplacian h.potential_deriv hdv hx,
      hr, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    unfold pairC pairV
    ring
  have H := pair_whole_div _ (h.smooth.smul hG) (hC.sub hK) he hB
  simp only [Pi.sub_apply] at H
  rw [integral_sub hC hK] at H
  rw [pair_entropy_identity h]
  exact sub_eq_zero.mp H
/-- Eq. (2.8), the two ceilings: the first needs `ũ ∈ C¹` only, the second is the weaker one with the positive
part of `ũ'² - Δũ` for `ũ ∈ C²`. -/
theorem thm1_ii_pair_ceiling {Pe gmax : ℝ} (hPe : 0 < Pe) {Lh : M3} (hE : 0 < frob (symPart Lh) (symPart Lh))
    {v dv : ℝ → ℝ} {g : E3 → ℝ} (h : IsPairState Pe Lh v dv g gmax) :
    0 ≤ pairExcess Pe Lh v g ∧
    pairExcess Pe Lh v g ≤ 27 * gmax / (4 * frob (symPart Lh) (symPart Lh) * Pe ^ 2) *
      ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2 ∧
    ∀ ddv : ℝ → ℝ, ContDiff ℝ 2 (fun r : E3 => v ‖r‖) → (∀ s > 0, HasDerivAt dv (ddv s) s) →
      Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0) →
      IntegrableOn (fun s => s ^ 2 * (ddv s + 2 / s * dv s)) (Ioi 0) volume →
      27 * gmax / (4 * frob (symPart Lh) (symPart Lh) * Pe ^ 2) * (∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2) ≤
        27 * gmax / (4 * frob (symPart Lh) (symPart Lh) * Pe ^ 2) *
          ∫ s in Ioi (0 : ℝ), s ^ 2 * max (dv s ^ 2 - (ddv s + 2 / s * dv s)) 0 := by
  have hmax : 0 < gmax := (h.pos 0).trans_le (h.le_max 0)
  have hπ := Real.pi_pos
  have hc : 0 < 27 / (16 * Real.pi * frob (symPart Lh) (symPart Lh) * Pe ^ 2) := by
    positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold pairExcess
    apply mul_nonneg hc.le
    apply integral_nonneg
    intro x
    exact mul_nonneg (h.pos x).le (sq_nonneg _)
  · unfold pairExcess
    calc
      _ ≤ 27 / (16 * Real.pi * frob (symPart Lh) (symPart Lh) * Pe ^ 2) *
          (gmax * (4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2)) :=
        mul_le_mul_of_nonneg_left (pair_entropy_bound h) hc.le
      _ = _ := by
        field_simp
        <;> ring
  · intro ddv hC2 hddv hdec hlap
    have hz := (pair_lap_integral h.potential_deriv hC2 hddv hdec hlap).2.2
    exact mul_le_mul_of_nonneg_left (pair_positive_part h.sq_int hlap hz)
      (by positivity)
/-- Eq. (2.8), the limit of strong shear, under the condition that `g → 1` almost everywhere:
`Pe² Δμ_therm/(μ₀φ²) → 27/(4|Ê|²) ∫ s² ũ'(s)² ds`. -/
theorem thm1_ii_pair_limit {gmax : ℝ} {Lh : M3} (hE : 0 < frob (symPart Lh) (symPart Lh)) {v dv ddv : ℝ → ℝ}
    {Pe : ℕ → ℝ} (hPe : ∀ n, 0 < Pe n) (hPe' : Tendsto Pe atTop atTop) {g : ℕ → E3 → ℝ}
    (h : ∀ n, IsPairState (Pe n) Lh v dv (g n) gmax) (hC2 : ContDiff ℝ 2 fun r : E3 => v ‖r‖)
    (hddv : ∀ s > 0, HasDerivAt dv (ddv s) s) (hdec : Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0))
    (hlap : IntegrableOn (fun s => s ^ 2 * (ddv s + 2 / s * dv s)) (Ioi 0) volume)
    (hg : ∀ᵐ r, Tendsto (fun n => g n r) atTop (𝓝 1)) :
    Tendsto (fun n => Pe n ^ 2 * pairExcess (Pe n) Lh v (g n)) atTop
      (𝓝 (27 / (4 * frob (symPart Lh) (symPart Lh)) * ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2)) := by
  let K : E3 → ℝ := fun x => pairV v x - pairLap dv ddv x
  obtain ⟨hV, hVi⟩ := pair_V_integral (h 0).potential_deriv (h 0).sq_int
  obtain ⟨hL, hLi, _⟩ := pair_lap_integral (h 0).potential_deriv hC2 hddv hdec hlap
  have hK : Integrable K volume := hV.sub hL
  have hKi : (∫ x, K x) = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2 := by
    unfold K
    rw [integral_sub hV hL, hLi, sub_zero, hVi]
  have ht : Tendsto (fun n => ∫ x, g n x * K x) atTop (𝓝 (∫ x, K x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => gmax * ‖K x‖)
      (fun n => ((h n).smooth.continuous.aestronglyMeasurable.mul
        hK.aestronglyMeasurable)) (hK.norm.const_mul _) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs (g n x), abs_of_pos ((h n).pos x)]
      exact mul_le_mul_of_nonneg_right ((h n).le_max x) (norm_nonneg _)
    · filter_upwards [hg] with x hx
      simpa using hx.mul_const (K x)
  let c := 27 / (16 * Real.pi * frob (symPart Lh) (symPart Lh))
  have hπ := Real.pi_pos
  have hval : c * (∫ x, K x) =
      27 / (4 * frob (symPart Lh) (symPart Lh)) *
        ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2 := by
    rw [hKi]
    unfold c
    field_simp
    <;> ring
  rw [← hval]
  apply (ht.const_mul c).congr'
  refine Eventually.of_forall fun n => ?_
  have he : (∫ x, pairD v (g n) x) = ∫ x, g n x * K x :=
    pair_weighted_identity (h n) hC2 hddv hdec hL
  change c * (∫ x, g n x * K x) = Pe n ^ 2 * pairExcess (Pe n) Lh v (g n)
  rw [← he]
  change c * (∫ x, pairD v (g n) x) =
    Pe n ^ 2 * (27 / (16 * Real.pi * frob (symPart Lh) (symPart Lh) * Pe n ^ 2) *
      ∫ x, pairD v (g n) x)
  have hn := hPe n
  unfold c
  field_simp
  <;> ring
/-! ## Hard spheres in weak shear -/
private def hardModel (E : M3) (x : E3) : ℝ := quad E x / ‖x‖ ^ 5
private lemma pair_dot (x y : E3) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]
private lemma hard_quad_eq (E : M3) (x : E3) :
    quad E x = ⟪x, mulV E x⟫ := by
  rw [pair_dot]
  simp [quad, mulV, Finset.mul_sum, mul_assoc]
private lemma hard_symm {E : M3} (hE : IsStrainRate E) (x y : E3) :
    ⟪x, mulV E y⟫ = ⟪mulV E x, y⟫ := by
  have hs (i j : Fin 3) : E j i = E i j := by
    exact congrArg (fun A : M3 => A i j) hE.symm
  rw [pair_dot, pair_dot]
  simp only [mulV, WithLp.ofLp_toLp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  ring
private lemma hard_quad_smooth (E : M3) : ContDiff ℝ 1 (quad E) := by
  have he : quad E = fun x => ⟪x, mulV E x⟫ := funext (hard_quad_eq E)
  rw [he]
  exact contDiff_id.inner ℝ (pair_mat_smooth E)
private lemma hard_quad_grad {E : M3} (hE : IsStrainRate E) (x : E3) :
    gradient (quad E) x = (2 : ℝ) • mulV E x := by
  apply ext_inner_right ℝ
  intro y
  rw [pair_grad_eval, real_inner_smul_left]
  have he : quad E = fun z => ⟪z, mulV E z⟫ := funext (hard_quad_eq E)
  rw [he]
  change fderiv ℝ (fun z => ⟪ContinuousLinearMap.id ℝ E3 z, pairLinear E z⟫) x y = _
  rw [pair_inner_eval]
  change ⟪x, mulV E y⟫ + ⟪y, mulV E x⟫ = 2 * ⟪mulV E x, y⟫
  rw [hard_symm hE x y, real_inner_comm (mulV E x) y, two_mul]
private lemma pair_mul_grad {f g : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z => f z * g z) x =
      f x • gradient g x + g x • gradient f x := by
  apply ext_inner_right ℝ
  intro y
  rw [pair_grad_eval, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    pair_grad_eval, pair_grad_eval]
  change fderiv ℝ (f * g) x y = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]
private def hardRad (c : ℝ) (k : ℕ) (x : E3) : ℝ := c / ‖x‖ ^ k
private lemma hard_rad_smooth (c : ℝ) (k : ℕ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (hardRad c k) x := by
  have hn : ContDiffAt ℝ 1 (fun y : E3 => ‖y‖) x := by
    have hs : ContDiffAt ℝ 1 (fun y : E3 => ⟪y, y⟫) x :=
      (contDiff_id.inner ℝ contDiff_id).contDiffAt
    have hp : ⟪x, x⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      using hs.sqrt hp
  exact contDiffAt_const.div (hn.pow k) (pow_ne_zero k (norm_ne_zero_iff.mpr hx))
private lemma hard_rad_grad (c : ℝ) (k : ℕ) {x : E3} (hx : x ≠ 0) :
    gradient (hardRad c (k + 1)) x =
      hardRad (-((k : ℝ) + 1) * c) (k + 3) x • x := by
  have hp := norm_pos_iff.mpr hx
  have ht := (hasDerivAt_const ‖x‖ c).div
    ((hasDerivAt_id' ‖x‖).pow (k + 1))
    (by change ‖x‖ ^ (k + 1) ≠ 0; exact pow_ne_zero _ hp.ne')
  have hh := pair_radial_grad hx ht
  change gradient (hardRad c (k + 1)) x = _ at hh
  rw [hh]
  congr 1
  unfold hardRad
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  simp only [pow_succ]
  field_simp
  <;> ring
private lemma hard_model_eq (E : M3) :
    hardModel E = fun x => quad E x * hardRad 1 5 x := by
  funext x
  simp [hardModel, hardRad, div_eq_mul_inv]
private lemma hard_model_grad {E : M3} (hE : IsStrainRate E)
    {x : E3} (hx : x ≠ 0) :
    gradient (hardModel E) x =
      hardRad 2 5 x • mulV E x - (quad E x * hardRad 5 7 x) • x := by
  have hq := (hard_quad_smooth E).differentiable one_ne_zero x
  have hr := (hard_rad_smooth 1 5 hx).differentiableAt one_ne_zero
  have h5 : gradient (hardRad 1 5) x = hardRad (-5) 7 x • x := by
    have h := hard_rad_grad 1 4 hx
    norm_num at h
    exact h
  rw [hard_model_eq, pair_mul_grad hq hr, h5, hard_quad_grad hE,
    smul_smul, smul_smul]
  have ha : quad E x * hardRad (-5) 7 x = -(quad E x * hardRad 5 7 x) := by
    unfold hardRad
    ring
  have hb : hardRad 1 5 x * 2 = hardRad 2 5 x := by
    unfold hardRad
    ring
  rw [ha, hb, neg_smul, add_comm, sub_eq_add_neg]
private lemma hard_model_local {E : M3} (hE : IsStrainRate E)
    {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (gradient (hardModel E)) x ∧
    pairDiv (gradient (hardModel E)) x = 0 ∧
    ⟪gradient (hardModel E) x, x⟫ = -3 * hardModel E x := by
  let a := hardRad 2 5
  let b := fun y => quad E y * hardRad 5 7 y
  let W := fun y => a y • mulV E y - b y • y
  have he : gradient (hardModel E) =ᶠ[𝓝 x] W := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact hard_model_grad hE hy
  have ha : ContDiffAt ℝ 1 a x := hard_rad_smooth _ _ hx
  have hq := (hard_quad_smooth E).contDiffAt (x := x)
  have hr := hard_rad_smooth 5 7 hx
  have hb : ContDiffAt ℝ 1 b x := hq.mul hr
  have hL := (pair_mat_smooth E).contDiffAt (x := x)
  have hI : ContDiffAt ℝ 1 (fun y : E3 => y) x := contDiffAt_id
  have hw : ContDiffAt ℝ 1 W x := (ha.smul hL).sub (hb.smul hI)
  have hp := norm_pos_iff.mpr hx
  have hdot : ⟪mulV E x, x⟫ = quad E x :=
    (real_inner_comm x (mulV E x)).trans (hard_quad_eq E x).symm
  refine ⟨hw.congr_of_eventuallyEq he, ?_, ?_⟩
  · have hdiv : pairDiv (gradient (hardModel E)) x = pairDiv W x := by
      unfold pairDiv
      rw [he.fderiv_eq]
    have hda := ha.differentiableAt one_ne_zero
    have hdb := hb.differentiableAt one_ne_zero
    have hdL := hL.differentiableAt one_ne_zero
    have hdI := hI.differentiableAt one_ne_zero
    have hid : pairDiv (fun y : E3 => y) x = 3 := by
      simp [pairDiv, basisVec, PiLp.single_apply]
    have ga : gradient a x = hardRad (-10) 7 x • x := by
      have h := hard_rad_grad 2 4 hx
      norm_num at h
      exact h
    have gr : gradient (hardRad 5 7) x = hardRad (-35) 9 x • x := by
      have h := hard_rad_grad 5 6 hx
      norm_num at h
      exact h
    have gb : gradient b x =
        quad E x • (hardRad (-35) 9 x • x) +
          hardRad 5 7 x • ((2 : ℝ) • mulV E x) := by
      unfold b
      rw [pair_mul_grad (hq.differentiableAt one_ne_zero)
        (hr.differentiableAt one_ne_zero), gr, hard_quad_grad hE]
    rw [hdiv]
    unfold W
    rw [pair_div_sub (w := fun y => a y • mulV E y)
      (z := fun y => b y • y) (hda.smul hdL) (hdb.smul hdI),
      pair_div_smul hda hdL, pair_div_smul hdb hdI, pair_mat_div,
      hE.trace_zero, hid, ga, gb]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hdot, ← hard_quad_eq E x]
    unfold a b hardRad
    field_simp
    <;> ring
  · rw [hard_model_grad hE hx, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hdot, real_inner_self_eq_norm_sq]
    unfold hardRad hardModel
    field_simp
    <;> ring
private lemma hard_model_properties {d : ℝ} (hd : 0 < d) {E : M3}
    (hE : IsStrainRate E) :
    IsExteriorPotential d (hardModel E) ∧
      ∀ x : E3, x ≠ 0 →
        ContDiffAt ℝ 1 (gradient (hardModel E)) x ∧
        pairDiv (gradient (hardModel E)) x = 0 ∧
        ⟪gradient (hardModel E) x, x⟫ = -3 * hardModel E x := by
  refine ⟨⟨?_, ?_⟩, fun _ hx => hard_model_local hE hx⟩
  · refine ⟨{x : E3 | x ≠ 0}, isOpen_ne, ?_, ?_⟩
    · intro x hx
      exact norm_pos_iff.mp (hd.trans_le hx)
    · intro x hx
      rw [hard_model_eq]
      exact ((hard_quad_smooth E).contDiffAt.mul
        (hard_rad_smooth 1 5 hx)).contDiffWithinAt
  · let K := ‖pairLinear E‖
    have hK : 0 ≤ K := norm_nonneg _
    refine ⟨7 * K / d ^ 2, ?_⟩
    intro x hx
    have hp := hd.trans_le hx
    have hn := norm_pos_iff.mp hp
    have hl : ‖mulV E x‖ ≤ K * ‖x‖ := (pairLinear E).le_opNorm x
    have hq : |quad E x| ≤ K * ‖x‖ ^ 2 := by
      rw [hard_quad_eq]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc
        _ ≤ ‖x‖ * (K * ‖x‖) := mul_le_mul_of_nonneg_left hl hp.le
        _ = _ := by ring
    have hd2 := pow_le_pow_left₀ hd.le hx 2
    have hbound : 7 * K / ‖x‖ ^ 2 ≤ 7 * K / d ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd2
    constructor
    · rw [hardModel, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ ^ 5)]
      calc
        _ ≤ K * ‖x‖ ^ 2 / ‖x‖ ^ 5 := div_le_div_of_nonneg_right hq (by positivity)
        _ = (K / ‖x‖ ^ 2) / ‖x‖ := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
          ((div_le_div_of_nonneg_right (by linarith : K ≤ 7 * K) (sq_nonneg _)).trans
            hbound) hp.le
    · rw [hard_model_grad hE hn]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul]
      unfold hardRad
      rw [abs_of_pos (by positivity : 0 < 2 / ‖x‖ ^ 5),
        abs_of_pos (by positivity : 0 < 5 / ‖x‖ ^ 7)]
      calc
        _ ≤ 2 / ‖x‖ ^ 5 * (K * ‖x‖) +
            (K * ‖x‖ ^ 2 * (5 / ‖x‖ ^ 7)) * ‖x‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hq (by positivity)) hp.le)
        _ = 7 * K / ‖x‖ ^ 2 / ‖x‖ ^ 2 := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right hbound (sq_nonneg _)
private lemma hard_double_div {E : M3} (hE : IsStrainRate E) (x : E3) :
    pairDiv (fun y => mulV E (mulV E y)) x = frob E E := by
  let L := (pairLinear E).comp (pairLinear E)
  change (∑ i, fderiv ℝ L x (basisVec i) i) = _
  rw [ContinuousLinearMap.fderiv]
  change (∑ i, mulV E (mulV E (basisVec i)) i) = _
  unfold frob
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, E i j * mulV E (basisVec i) j) = _
  apply Finset.sum_congr rfl
  intro j _
  have hs : E j i = E i j := congrArg (fun A : M3 => A i j) hE.symm
  rw [pair_mat_basis, hs]
private lemma hard_ball_integral {d : ℝ} (hd : 0 < d) (c : ℝ) :
    (∫ x in Metric.ball (0 : E3) d ∩ exterior 0, (d ^ 2 - ‖x‖ ^ 2) * c) =
      d ^ 5 * (8 * Real.pi / 15 * c) := by
  let F := fun s : ℝ => (d ^ 2 - s ^ 2) * c
  let f := (Iio d).indicator F
  let G := fun s : ℝ => s ^ 2 * F s
  have he : (fun s : ℝ => s ^ 2 * f s) = (Iio d).indicator G := by
    funext s
    by_cases hs : s ∈ Iio d <;> simp [f, G, hs]
  have hm : (volume.restrict (Ioi (0 : ℝ))).restrict (Iio d) =
      volume.restrict (Ioo 0 d) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext s
    simp [and_comm]
  have hc : Continuous G := by unfold G F; fun_prop
  have hi : IntegrableOn (fun s => s ^ 2 * f s) (Ioi 0) volume := by
    rw [he]
    apply (integrable_indicator_iff measurableSet_Iio).mpr
    unfold IntegrableOn
    rw [hm]
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h := (pair_radial_integral hi).2
  have hset : MeasurableSet (Metric.ball (0 : E3) d ∩ exterior 0) :=
    measurableSet_ball.inter (exterior_measurable _)
  have ha : (∫ x in Metric.ball (0 : E3) d ∩ exterior 0, (d ^ 2 - ‖x‖ ^ 2) * c) =
      ∫ x : E3, f ‖x‖ := by
    rw [← integral_indicator hset]
    apply integral_congr_ae
    filter_upwards [pair_ae_nonzero] with x hx
    have hp := norm_pos_iff.mpr hx
    by_cases hs : ‖x‖ < d
    · simp [f, F, exterior, Metric.mem_ball, hp, hs, hx]
    · simp [f, F, exterior, Metric.mem_ball, hp, hs, hx]
  rw [ha, h, he, integral_indicator measurableSet_Iio, hm,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hd.le]
  have hg : G = fun s : ℝ => c * (d ^ 2 * s ^ 2 - s ^ 4) := by
    funext s
    unfold G F
    ring
  have h₂ : IntervalIntegrable (fun s : ℝ => d ^ 2 * s ^ 2) volume 0 d :=
    (by fun_prop : Continuous (fun s : ℝ => d ^ 2 * s ^ 2)).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun s : ℝ => s ^ 4) volume 0 d :=
    (by fun_prop : Continuous (fun s : ℝ => s ^ 4)).intervalIntegrable _ _
  rw [hg, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h₂ h₄,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num
  <;> ring
private lemma hard_sphere_moment {d : ℝ} (hd : 0 < d) {E : M3}
    (hE : IsStrainRate E) :
    sphereInt 0 d (fun x => quad E x ^ 2) =
      d ^ 6 * (8 * Real.pi / 15 * frob E E) := by
  let L := mulV E
  let K := fun x => L (L x)
  let p := fun x : E3 => ‖x‖ ^ 2 - d ^ 2
  let W := fun x => quad E x • L x - p x • K x
  have hL : ContDiff ℝ 1 L := pair_mat_smooth E
  have hK : ContDiff ℝ 1 K := hL.comp hL
  have hp : ContDiff ℝ 1 p := by
    have he : p = fun x : E3 => ⟪x, x⟫ - d ^ 2 := by
      funext x
      simp [p, real_inner_self_eq_norm_sq]
    rw [he]
    exact (contDiff_id.inner ℝ contDiff_id).sub contDiff_const
  have hQ := hard_quad_smooth E
  have hW : ContDiff ℝ 1 W := (hQ.smul hL).sub (hp.smul hK)
  have hdiv (x : E3) : pairDiv W x = (d ^ 2 - ‖x‖ ^ 2) * frob E E := by
    have hl := hL.differentiable one_ne_zero x
    have hk := hK.differentiable one_ne_zero x
    have hq := hQ.differentiable one_ne_zero x
    have ht := hp.differentiable one_ne_zero x
    have hg : gradient p x = (2 : ℝ) • x := by
      apply ext_inner_right ℝ
      intro y
      rw [pair_grad_eval, real_inner_smul_left]
      unfold p
      erw [((pair_norm_sq_deriv x).sub_const (d ^ 2)).fderiv]
      rfl
    have hdl : pairDiv L x = 0 := (pair_mat_div E x).trans hE.trace_zero
    have hdk : pairDiv K x = frob E E := hard_double_div hE x
    have hs : ⟪x, K x⟫ = ⟪L x, L x⟫ := hard_symm hE x (L x)
    unfold W
    rw [pair_div_sub (w := fun y => quad E y • L y)
      (z := fun y => p y • K y) (hq.smul hl) (ht.smul hk), pair_div_smul hq hl,
      pair_div_smul ht hk, hdl, hdk, hg, hard_quad_grad hE,
      real_inner_smul_left, real_inner_smul_left, hs]
    change 2 * ⟪L x, L x⟫ + quad E x * 0 -
      (2 * ⟪L x, L x⟫ + (‖x‖ ^ 2 - d ^ 2) * frob E E) = _
    ring
  have hflux : radialFlux W d = d⁻¹ * sphereInt 0 d (fun x => quad E x ^ 2) := by
    apply pair_flux_eq hd
    intro x hx
    have hp0 : p x = 0 := by simp [p, hx]
    have hl : ⟪L x, x⟫ = quad E x :=
      (real_inner_comm x (L x)).trans (hard_quad_eq E x).symm
    unfold W
    rw [hp0, zero_smul, sub_zero, real_inner_smul_left,
      real_inner_smul_right, hl]
    ring
  have H := pair_gauss_shell W (d := 0) le_rfl hd (fun _ _ => hW.contDiffAt)
  have hz : radialFlux W 0 = 0 := by simp [radialFlux, sphereInt]
  simp_rw [hdiv] at H
  rw [hard_ball_integral hd, hflux, hz, sub_zero] at H
  calc
    _ = d * (d⁻¹ * sphereInt 0 d (fun x => quad E x ^ 2)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    _ = _ := by rw [← H]; ring
private lemma exterior_grad_cont {d : ℝ} {ψ : E3 → ℝ} (hψ : IsExteriorPotential d ψ) :
    ContinuousOn (gradient ψ) (exterior d) := by
  obtain ⟨⟨U, hU, hsub, hc⟩, _⟩ := hψ
  intro x hx
  have hx' : d < ‖x‖ := hx
  have h₁ := hc.contDiffAt (hU.mem_nhds (hsub hx'.le))
  have h₂ : ContinuousAt (fderiv ℝ ψ) x := h₁.continuousAt_fderiv one_ne_zero
  exact ((InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp h₂).continuousWithinAt
private lemma exterior_inv_four {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x : E3 => (‖x‖ ^ 4)⁻¹) (exterior d) volume := by
  let f := (Ioi d).indicator (fun s : ℝ => (s ^ 4)⁻¹)
  have hi : IntegrableOn (fun s => s ^ 2 * f s) (Ioi 0) volume := by
    have hr : IntegrableOn (fun s : ℝ => s ^ (-2 : ℝ)) (Ioi d) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hd
    have he : (fun s => s ^ 2 * f s) =
        (Ioi d).indicator (fun s : ℝ => s ^ (-2 : ℝ)) := by
      funext s
      by_cases hs : s ∈ Ioi d
      · have hp := hd.trans hs
        simp only [f, indicator_of_mem hs]
        rw [Real.rpow_neg hp.le, Real.rpow_two]
        field_simp
      · simp [f, hs]
    rw [he]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hr).integrableOn
  have h := (pair_radial_integral hi).1
  apply h.integrableOn.congr
  filter_upwards [ae_restrict_mem (exterior_measurable d)] with x hx
  have hx' : ‖x‖ ∈ Ioi d := hx
  simp [f, hx']
private lemma exterior_grad_sq {d : ℝ} (hd : 0 < d) {ψ : E3 → ℝ}
    (hψ : IsExteriorPotential d ψ) :
    IntegrableOn (fun x => ‖gradient ψ x‖ ^ 2) (exterior d) volume := by
  obtain ⟨C, hC⟩ := hψ.2
  have hm : AEStronglyMeasurable (fun x => ‖gradient ψ x‖ ^ 2)
      (volume.restrict (exterior d)) :=
    ((exterior_grad_cont hψ).norm.pow 2).aestronglyMeasurable
      (exterior_measurable d)
  refine ((exterior_inv_four hd).const_mul (C ^ 2)).mono' hm ?_
  filter_upwards [ae_restrict_mem (exterior_measurable d)] with x hx
  have hx' : d < ‖x‖ := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖gradient ψ x‖ ^ 2 ≤ (C / ‖x‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC x hx'.le).2 2
    _ = _ := by rw [div_pow, ← pow_mul]; norm_num [div_eq_mul_inv]
private lemma pair_inner_integrable {μ : Measure E3} {u v : E3 → E3}
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ)
    (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hm : AEStronglyMeasurable (fun x => ⟪u x, v x⟫) μ) :
    Integrable (fun x => ⟪u x, v x⟫) μ := by
  refine (hu.add hv).mono' hm ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  change ‖u x‖ * ‖v x‖ ≤ ‖u x‖ ^ 2 + ‖v x‖ ^ 2
  nlinarith [sq_nonneg (‖u x‖ - ‖v x‖), sq_nonneg ‖u x‖, sq_nonneg ‖v x‖]
private lemma hard_boundary_decay {d : ℝ} (hd : 0 < d)
    {ψ χ : E3 → ℝ} (hψ : IsExteriorPotential d ψ) (hχ : IsExteriorPotential d χ) :
    Tendsto (radialFlux (fun x => ψ x • gradient χ x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hψ.2
  obtain ⟨D, hD⟩ := hχ.2
  apply pair_flux_decay _ (fun R => C / R * (D / R ^ 2))
  · have ht : Tendsto (fun R : ℝ => C * D * R⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (C * D))
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
    <;> ring
  · filter_upwards [eventually_gt_atTop d] with R hR
    have hp := hd.trans hR
    have hn : ‖R • basisVec 0‖ = R := by
      simp [norm_smul, basisVec, abs_of_pos hp]
    have hC' := (hC (R • basisVec 0) (by rw [hn]; exact hR.le)).1
    have hD' := (hD (R • basisVec 0) (by rw [hn]; exact hR.le)).2
    rw [hn] at hC' hD'
    refine ⟨mul_nonneg ((abs_nonneg _).trans hC') ((norm_nonneg _).trans hD'), ?_⟩
    intro x hx
    have hx' : d ≤ ‖x‖ := by rw [hx]; exact hR.le
    have hn' : ‖R⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, hx,
        inv_mul_cancel₀ hp.ne']
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn', mul_one, norm_smul, Real.norm_eq_abs]
    have hc := (hC x hx').1
    have hd' := (hD x hx').2
    rw [hx] at hc hd'
    exact mul_le_mul hc hd' (norm_nonneg _) ((abs_nonneg _).trans hc)
private lemma hard_green {d : ℝ} (hd : 0 < d) {E : M3} (hE : IsStrainRate E)
    {ψ : E3 → ℝ} (hψ : IsExteriorPotential d ψ) :
    (∫ x in exterior d, ⟪gradient (hardModel E) x, gradient ψ x⟫) =
      -radialFlux (fun x => ψ x • gradient (hardModel E) x) d := by
  obtain ⟨hmodel, hder⟩ := hard_model_properties hd hE
  have hlocal (x : E3) (hx : d ≤ ‖x‖) : ContDiffAt ℝ 1 ψ x := by
    obtain ⟨U, hU, hsub, hc⟩ := hψ.1
    exact hc.contDiffAt (hU.mem_nhds (hsub hx))
  have hi := pair_inner_integrable (exterior_grad_sq hd hmodel)
    (exterior_grad_sq hd hψ)
    (((exterior_grad_cont hmodel).inner (exterior_grad_cont hψ)).aestronglyMeasurable
      (exterior_measurable d))
  apply pair_total_div _ hd.le _ hi _ (hard_boundary_decay hd hψ hmodel)
  · intro x hx
    have hne := norm_pos_iff.mp (hd.trans_le hx)
    exact (hlocal x hx).smul (hder x hne).1
  · intro x hx
    have hne := norm_pos_iff.mp (hd.trans hx)
    rw [pair_div_smul ((hlocal x hx.le).differentiableAt one_ne_zero)
      ((hder x hne).1.differentiableAt one_ne_zero), (hder x hne).2.1,
      mul_zero, add_zero, real_inner_comm]
private lemma hard_representation {d : ℝ} (hd : 0 < d) {E : M3} (hE : IsStrainRate E)
    (n : ℝ) {ψ : E3 → ℝ} (hψ : IsExteriorPotential d ψ) :
    pairShear n d E ψ = n ^ 2 / 2 * (-(d ^ 5 / 3) *
      ∫ x in exterior d, ⟪gradient (hardModel E) x, gradient ψ x⟫) := by
  have hder := (hard_model_properties hd hE).2
  have hf : radialFlux (fun x => ψ x • gradient (hardModel E) x) d =
      (3 / d ^ 5) * sphereInt 0 d (fun x => ψ x * (-(quad E x / ‖x‖))) := by
    apply pair_flux_eq hd
    intro x hx
    have hne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hd)
    rw [real_inner_smul_left, real_inner_smul_right, (hder x hne).2.2]
    unfold hardModel
    rw [hx]
    field_simp
    <;> ring
  rw [hard_green hd hE hψ, hf]
  unfold pairShear
  field_simp
  <;> ring
private lemma hard_energy {d : ℝ} (hd : 0 < d) {E : M3} (hE : IsStrainRate E) :
    (∫ x in exterior d, ‖gradient (hardModel E) x‖ ^ 2) =
      8 * Real.pi / 5 * frob E E / d ^ 5 := by
  obtain ⟨hmodel, hder⟩ := hard_model_properties hd hE
  have H := hard_green hd hE hmodel
  simp only [real_inner_self_eq_norm_sq] at H
  have hf : radialFlux (fun x => hardModel E x • gradient (hardModel E) x) d =
      (-3 / d ^ 11) * sphereInt 0 d (fun x => quad E x ^ 2) := by
    apply pair_flux_eq hd
    intro x hx
    have hne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hd)
    rw [real_inner_smul_left, real_inner_smul_right, (hder x hne).2.2]
    unfold hardModel
    rw [hx]
    field_simp
    <;> ring
  rw [H, hf, hard_sphere_moment hd hE]
  field_simp
  <;> ring
private lemma pair_integral_cauchy {μ : Measure E3} {u v : E3 → E3}
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ)
    (hv : Integrable (fun x => ‖v x‖ ^ 2) μ)
    (hp : 0 < ∫ x, ‖u x‖ ^ 2 ∂μ) :
    (∫ x, ⟪u x, v x⟫ ∂μ) ^ 2 ≤
      (∫ x, ‖u x‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂μ := by
  by_cases hi : Integrable (fun x => ⟪u x, v x⟫) μ
  · let A := ∫ x, ‖u x‖ ^ 2 ∂μ
    let B := ∫ x, ‖v x‖ ^ 2 ∂μ
    let C := ∫ x, ⟪u x, v x⟫ ∂μ
    have hA : 0 < A := hp
    have hp' (t : ℝ) : 0 ≤ B - 2 * t * C + t ^ 2 * A := by
      have h0 : 0 ≤ ∫ x, (‖v x‖ ^ 2 - 2 * t * ⟪u x, v x⟫ +
          t ^ 2 * ‖u x‖ ^ 2) ∂μ := by
        apply integral_nonneg
        intro x
        have hsq := sq_nonneg ‖v x - t • u x‖
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (u x) (v x)] at hsq
        change 0 ≤ ‖v x‖ ^ 2 - 2 * t * ⟪u x, v x⟫ + t ^ 2 * ‖u x‖ ^ 2
        nlinarith
      have hsub : Integrable (fun x => ‖v x‖ ^ 2 - 2 * t * ⟪u x, v x⟫) μ :=
        hv.sub (hi.const_mul (2 * t))
      rw [integral_add hsub (hu.const_mul (t ^ 2)),
        integral_sub hv (hi.const_mul (2 * t)), integral_const_mul,
        integral_const_mul] at h0
      exact h0
    have H := hp' (C / A)
    have he : B - 2 * (C / A) * C + (C / A) ^ 2 * A = (A * B - C ^ 2) / A := by
      field_simp
      <;> ring
    rw [he] at H
    exact sub_nonneg.mp ((le_div_iff₀ hA).mp H |>.trans' (by simp))
  · rw [integral_undef hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hp.le (integral_nonneg fun _ => sq_nonneg _)
private lemma pair_coordinate_norm_sq (x : E3) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]
private lemma pair_coordinate_integrable {μ : Measure E3} {q : E3 → E3}
    (hq : ∀ i, MemLp (fun x => q x i) 2 μ) :
    Integrable (fun x => ‖q x‖ ^ 2) μ := by
  simp_rw [pair_coordinate_norm_sq]
  exact integrable_finsetSum _ (fun i _ => (hq i).integrable_sq)
private lemma hard_gradient_memLp {d : ℝ} (hd : 0 < d)
    {ψ : E3 → ℝ} (hψ : IsExteriorPotential d ψ) (i : Fin 3) :
    MemLp (fun x => gradient ψ x i) 2 (volume.restrict (exterior d)) := by
  have hc : ContinuousOn (fun x => gradient ψ x i) (exterior d) :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
      (exterior_grad_cont hψ)
  have hm : AEStronglyMeasurable (fun x => gradient ψ x i)
      (volume.restrict (exterior d)) :=
    hc.aestronglyMeasurable (exterior_measurable d)
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (exterior_grad_sq hd hψ).mono'
    ((hc.pow 2).aestronglyMeasurable (exterior_measurable d)) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pair_coordinate_norm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (gradient ψ x j)) (Finset.mem_univ i)
private lemma hard_value_algebra {μ a b φ e : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hb : 0 < b) (he : 0 < e) :
    let n := 3 * φ / (4 * Real.pi * a ^ 3)
    let M := (6 * Real.pi * μ * a)⁻¹
    let d := 2 * b
    let A := 8 * Real.pi / 5 * e / d ^ 5
    n ^ 2 / 2 / (2 * e) / (2 * M) * ((-(d ^ 5 / 3)) ^ 2 * A) =
      12 / 5 * μ * φ ^ 2 * (b / a) ^ 5 := by
  dsimp
  have hπ := Real.pi_pos
  field_simp
  <;> ring
private lemma hard_ratio_algebra {n M e B : ℝ} (hn : 0 < n) (hM : 0 < M)
    (he : 0 < e) (hB : 0 < B) (t C : ℝ) :
    (n ^ 2 / 2 * (t * C)) ^ 2 /
      (2 * e * (n ^ 2 / 2 * (2 * M * B))) =
      n ^ 2 / 2 / (2 * e) / (2 * M) * (t ^ 2 * (C ^ 2 / B)) := by
  field_simp
  <;> ring
/-- Free-draining hard spheres of radius `a` with contact distance `2 b`, `b ≥ a`, in weak shear. The maximum
principle and the dual minimum principle give the same value `(12/5) μ₀ φ² (b/a)⁵`. The maximum is attained
at `ψ = (r̂·E r̂)/r³`, the minimum at the flux of a multiple of its gradient. -/
theorem thm1_iii_hard_spheres {μ a b φ : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a ≤ b) (hφ : 0 < φ) {E : M3}
    (hE : IsStrainRate E) :
    let n := 3 * φ / (4 * Real.pi * a ^ 3)
    let M0 := (6 * Real.pi * μ * a)⁻¹
    let ψ₀ : E3 → ℝ := fun r => quad E r / ‖r‖ ^ 5
    let val := 12 / 5 * μ * φ ^ 2 * (b / a) ^ 5
    IsExteriorPotential (2 * b) ψ₀ ∧ 0 < pairMobility n (2 * b) M0 ψ₀ ∧
    pairShear n (2 * b) E ψ₀ ^ 2 / (2 * frob E E * pairMobility n (2 * b) M0 ψ₀) = val ∧
    (∀ ψ, IsExteriorPotential (2 * b) ψ → 0 < pairMobility n (2 * b) M0 ψ →
      pairShear n (2 * b) E ψ ^ 2 / (2 * frob E E * pairMobility n (2 * b) M0 ψ) ≤ val) ∧
    IsLeast {I | ∃ q : E3 → E3, (∀ i, MemLp (fun r => q r i) 2 (volume.restrict {r | 2 * b < ‖r‖})) ∧
      (∀ ψ, IsExteriorPotential (2 * b) ψ →
        n ^ 2 / 2 * ∫ r in {r : E3 | 2 * b < ‖r‖}, ⟪q r, gradient ψ r⟫ = pairShear n (2 * b) E ψ) ∧
      I = (n ^ 2 / 2 * ∫ r in {r : E3 | 2 * b < ‖r‖}, ‖q r‖ ^ 2 / (2 * M0)) / (2 * frob E E)} val := by
  intro n M0 ψ₀ val
  let d := 2 * b
  let t := -(d ^ 5 / 3)
  let K := n ^ 2 / 2 / (2 * frob E E) / (2 * M0)
  let A := ∫ x in exterior d, ‖gradient ψ₀ x‖ ^ 2
  have hb : 0 < b := ha.trans_le hab
  have hd : 0 < d := by unfold d; positivity
  have he := hE.ne_zero
  have hπ := Real.pi_pos
  have hn : 0 < n := by unfold n; positivity
  have hM : 0 < M0 := by unfold M0; positivity
  have hK : 0 < K := by unfold K; positivity
  have hψ₀ : IsExteriorPotential d ψ₀ := (hard_model_properties hd hE).1
  have hAeq : A = 8 * Real.pi / 5 * frob E E / d ^ 5 := hard_energy hd hE
  have hA : 0 < A := by rw [hAeq]; positivity
  have hval : K * (t ^ 2 * A) = val := by
    rw [hAeq]
    exact hard_value_algebra hμ ha hb he
  have hrep (ψ : E3 → ℝ) (hψ : IsExteriorPotential d ψ) :
      pairShear n d E ψ = n ^ 2 / 2 * (t *
        ∫ x in exterior d, ⟪gradient ψ₀ x, gradient ψ x⟫) :=
    hard_representation hd hE n hψ
  have hmob (ψ : E3 → ℝ) :
      pairMobility n d M0 ψ =
        n ^ 2 / 2 * (2 * M0 * ∫ x in exterior d, ‖gradient ψ x‖ ^ 2) := by
    unfold pairMobility exterior
    rw [integral_const_mul]
  have hm0 : 0 < pairMobility n d M0 ψ₀ := by
    rw [hmob]
    change 0 < n ^ 2 / 2 * (2 * M0 * A)
    positivity
  have hself : (∫ x in exterior d, ⟪gradient ψ₀ x, gradient ψ₀ x⟫) = A := by
    simp only [real_inner_self_eq_norm_sq, A]
  have hcost (q : E3 → E3) :
      (n ^ 2 / 2 * ∫ x in exterior d, ‖q x‖ ^ 2 / (2 * M0)) / (2 * frob E E) =
        K * ∫ x in exterior d, ‖q x‖ ^ 2 := by
    rw [integral_div]
    unfold K
    field_simp
    <;> ring
  refine ⟨hψ₀, hm0, ?_, ?_, ?_⟩
  · change pairShear n d E ψ₀ ^ 2 /
        (2 * frob E E * pairMobility n d M0 ψ₀) = val
    rw [hrep ψ₀ hψ₀, hself, hmob]
    change (n ^ 2 / 2 * (t * A)) ^ 2 /
      (2 * frob E E * (n ^ 2 / 2 * (2 * M0 * A))) = val
    rw [hard_ratio_algebra hn hM he hA, ← hval]
    have ha' : A ^ 2 / A = A := by field_simp
    rw [ha']
  · intro ψ hψ hm
    let B := ∫ x in exterior d, ‖gradient ψ x‖ ^ 2
    let C := ∫ x in exterior d, ⟪gradient ψ₀ x, gradient ψ x⟫
    have hB : 0 < B := by
      change 0 < pairMobility n d M0 ψ at hm
      rw [hmob] at hm
      by_contra! hle
      have hnon : n ^ 2 / 2 * (2 * M0 * B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
      exact (not_lt_of_ge hnon) hm
    have hcs : C ^ 2 ≤ A * B :=
      pair_integral_cauchy (exterior_grad_sq hd hψ₀) (exterior_grad_sq hd hψ) hA
    change pairShear n d E ψ ^ 2 / (2 * frob E E * pairMobility n d M0 ψ) ≤ val
    rw [hrep ψ hψ, hmob]
    change (n ^ 2 / 2 * (t * C)) ^ 2 /
      (2 * frob E E * (n ^ 2 / 2 * (2 * M0 * B))) ≤ val
    rw [hard_ratio_algebra hn hM he hB, ← hval]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).mpr hcs) (sq_nonneg t)) hK.le
  · constructor
    · let q : E3 → E3 := fun x => t • gradient ψ₀ x
      refine ⟨q, ?_, ?_, ?_⟩
      · intro i
        have hi := (hard_gradient_memLp hd hψ₀ i).const_mul t
        simpa [q, d, exterior] using hi
      · intro ψ hψ
        change n ^ 2 / 2 * (∫ x in exterior d, ⟪q x, gradient ψ x⟫) =
          pairShear n d E ψ
        rw [hrep ψ hψ]
        simp only [q, real_inner_smul_left, integral_const_mul]
      · change val =
          (n ^ 2 / 2 * ∫ x in exterior d, ‖q x‖ ^ 2 / (2 * M0)) / (2 * frob E E)
        rw [hcost, ← hval]
        simp only [q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          integral_const_mul, A]
    · intro I hI
      obtain ⟨q, hq, htest, hI⟩ := hI
      have hi : IntegrableOn (fun x => ‖q x‖ ^ 2) (exterior d) volume :=
        pair_coordinate_integrable hq
      have ht := htest ψ₀ hψ₀
      change n ^ 2 / 2 * (∫ x in exterior d, ⟪q x, gradient ψ₀ x⟫) =
        pairShear n d E ψ₀ at ht
      rw [hrep ψ₀ hψ₀, hself] at ht
      have ht' : (∫ x in exterior d, ⟪q x, gradient ψ₀ x⟫) = t * A :=
        mul_left_cancel₀ (by positivity : n ^ 2 / 2 ≠ 0) ht
      have heq : (∫ x in exterior d, ⟪gradient ψ₀ x, q x⟫) = t * A := by
        rw [← ht']
        apply integral_congr_ae
        exact Eventually.of_forall fun x => real_inner_comm _ _
      have hcs := pair_integral_cauchy (exterior_grad_sq hd hψ₀) hi hA
      rw [heq] at hcs
      have hlower : t ^ 2 * A ≤ ∫ x in exterior d, ‖q x‖ ^ 2 := by
        apply le_of_mul_le_mul_left _ hA
        calc
          A * (t ^ 2 * A) = (t * A) ^ 2 := by ring
          _ ≤ _ := hcs
      rw [hI]
      change val ≤
        (n ^ 2 / 2 * ∫ x in exterior d, ‖q x‖ ^ 2 / (2 * M0)) / (2 * frob E E)
      rw [hcost, ← hval]
      exact mul_le_mul_of_nonneg_left hlower hK.le
end SuspensionViscosity