-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Fields

/-!
# Theorem 1 (i): the viscosity and the entropy production
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {N : ℕ}

private theorem cfg_inner (u v : Cfg N) :
    ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]

private theorem cfg_coord (i : Fin N × Fin 3) :
    ContDiff ℝ 1 (fun Q : Cfg N => Q i) := by
  exact (EuclideanSpace.proj i : Cfg N →L[ℝ] ℝ).contDiff

private theorem cfg_inner_cont {u v : Cfg N → Cfg N}
    (hu : ∀ i, Continuous fun Q => u Q i)
    (hv : ∀ i, Continuous fun Q => v Q i) :
    Continuous fun Q => ⟪u Q, v Q⟫ := by
  simp only [cfg_inner]
  exact continuous_finsetSum _ fun i _ => (hu i).mul (hv i)

private theorem box_compact_bound (N : ℕ) (Lb : Fin 3 → ℝ) :
    ∃ K : Set (Cfg N), IsCompact K ∧ closure (boxQ N Lb) ⊆ K := by
  let R := Real.sqrt (∑ i : Fin N × Fin 3, Lb i.2 ^ 2)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  apply closure_minimal _ Metric.isClosed_closedBall
  intro Q hQ
  rw [Metric.mem_closedBall, dist_zero_right]
  unfold R
  rw [← Real.sqrt_sq (norm_nonneg Q)]
  apply Real.sqrt_le_sqrt
  rw [← real_inner_self_eq_norm_sq, cfg_inner]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hQ i
  rw [← sq]
  exact pow_le_pow_left₀ hi.1 hi.2.le 2

private theorem box_integrable (Lb : Fin 3 → ℝ) {f : Cfg N → ℝ}
    (hf : Continuous f) : IntegrableOn f (boxQ N Lb) volume := by
  obtain ⟨K, hK, hsub⟩ := box_compact_bound N Lb
  exact (hf.continuousOn.integrableOn_compact hK).mono_set
    (subset_closure.trans hsub)

private theorem box_measurable (N : ℕ) (Lb : Fin 3 → ℝ) :
    MeasurableSet (boxQ N Lb) := by
  have he : boxQ N Lb =
      ⋂ i : Fin N × Fin 3, (fun Q : Cfg N => Q i) ⁻¹' Ico 0 (Lb i.2) := by
    ext Q
    simp [boxQ, mem_Ico]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (cfg_coord i).continuous.measurable

private theorem space_slice {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × Cfg N => f p.1 p.2)) (t : ℝ) :
    ContDiff ℝ 1 (f t) := by
  exact hf.comp (contDiff_const.prodMk contDiff_id)

private theorem time_slice {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × Cfg N => f p.1 p.2)) (Q : Cfg N) :
    ContDiff ℝ 1 (fun t => f t Q) := by
  exact hf.comp (contDiff_id.prodMk contDiff_const)

private theorem time_deriv_cont {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × Cfg N => f p.1 p.2)) :
    Continuous fun p : ℝ × Cfg N => deriv (fun s => f s p.2) p.1 := by
  have he : (fun p : ℝ × Cfg N => deriv (fun s => f s p.2) p.1) =
      fun p => fderiv ℝ (fun q : ℝ × Cfg N => f q.1 q.2) p (1, 0) := by
    funext p
    have hg : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hg).deriv
  rw [he]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem time_deriv_slice {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × Cfg N => f p.1 p.2)) (t : ℝ) :
    Continuous fun Q => deriv (fun s => f s Q) t := by
  exact (time_deriv_cont (f := f) hf).comp (continuous_const.prodMk continuous_id)

private theorem grad_coord_cont (A : M3) {f : Cfg N → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin N × Fin 3) :
    Continuous fun Q => gradX A f Q i := by
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem avg_zero_of_zero {f : ℝ → ℝ} {a : ℝ}
    (ha : HasLongTimeAverage f a) (hf : ∀ t, f t = 0) : a = 0 := by
  unfold HasLongTimeAverage at ha
  refine tendsto_nhds_unique ha ?_
  simp only [hf, intervalIntegral.integral_zero, mul_zero]
  exact tendsto_const_nhds

private theorem periodic_average_zero {f : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hper : ∀ t, f (t + p) = f t)
    (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (ha : HasLongTimeAverage f 0) : ∀ t, f t = 0 := by
  have hadd (a b c : ℝ) :
      (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)
  have hstep (a : ℝ) :
      (∫ x in a..a + p, f x) = ∫ x in (0 : ℝ)..p, f x := by
    have hs : (∫ x in (0 : ℝ)..a, f (x + p)) = ∫ x in p..a + p, f x := by
      rw [intervalIntegral.integral_comp_add_right, zero_add]
    simp_rw [hper] at hs
    linarith only [hs, hadd 0 a (a + p), hadd 0 p (a + p)]
  have hnat (n : ℕ) :
      (∫ x in (0 : ℝ)..(n : ℝ) * p, f x) =
        (n : ℝ) * ∫ x in (0 : ℝ)..p, f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        ← hadd 0 ((n : ℝ) * p) ((n : ℝ) * p + p), ih, hstep]
      ring
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  unfold HasLongTimeAverage at ha
  have hl : Tendsto (fun _ : ℕ => p⁻¹ * ∫ x in (0 : ℝ)..p, f x)
      atTop (𝓝 0) := by
    refine (ha.comp ht).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    dsimp only [Function.comp_apply]
    rw [hnat]
    have hn'' : 0 < (n : ℝ) := by exact_mod_cast hn'
    field_simp
  have hz : p⁻¹ * (∫ x in (0 : ℝ)..p, f x) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hl
  have hz' := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hp.ne')
  intro t
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hn t) (Ne.symm hne)
  have hmem : {x | f t / 2 < f x} ∈ 𝓝 t :=
    (hc.tendsto t).eventually (Ioi_mem_nhds (show f t / 2 < f t by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let d := min (ε / 2) p
  have hd : 0 < d := lt_min (by linarith) hp
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdp : d ≤ p := min_le_right _ _
  have hlow : (∫ _x in t..t + d, f t / 2) ≤ ∫ x in t..t + d, f x := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro x hx
    have hx' : x ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact le_of_lt (hball hx')
  have hstrict : 0 < ∫ _x in t..t + d, f t / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : 0 < t + d - t := by linarith
    positivity
  have hrest : 0 ≤ ∫ x in t + d..t + p, f x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => hn x)
  linarith only [hstrict, hlow, hrest, hadd t (t + d) (t + p), hstep t, hz']

namespace BrownianState

variable (S : BrownianState N)

private theorem volume_pos : 0 < S.V := by
  exact mul_pos (mul_pos (S.Lb_pos 0) (S.Lb_pos 1)) (S.Lb_pos 2)

private theorem denom_pos : 0 < 2 * S.V * frob S.E S.E := by
  exact mul_pos (mul_pos (by norm_num) S.volume_pos) S.L_strain

private theorem dom_integrable (t : ℝ) {f : Cfg N → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (S.dom t)) := by
  exact (box_integrable S.Lb hf).mono_set (S.dom_sub t)

private theorem bd_box (t : ℝ) : S.bd t (closure (boxQ N S.Lb))ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (closure_mono (S.dom_sub t))) (S.bd_sub t)

private theorem bd_mul_integrable (t : ℝ) {f g : Cfg N → ℝ}
    (hf : Continuous f) (hg : Integrable g (S.bd t)) :
    Integrable (fun Q => f Q * g Q) (S.bd t) := by
  obtain ⟨K, hK, hsub⟩ := box_compact_bound N S.Lb
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hae : ∀ᵐ Q ∂(S.bd t), Q ∈ closure (boxQ N S.Lb) :=
    ae_iff.mpr (S.bd_box t)
  apply (hg.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [hae] with Q hQ
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC Q (hsub hQ)) (norm_nonneg _)

private theorem bd_inner_integrable (t : ℝ) :
    Integrable (fun Q => ⟪S.cE t Q, S.nout t Q⟫) (S.bd t) := by
  letI := S.bd_finite t
  obtain ⟨K, hK, hsub⟩ := box_compact_bound N S.Lb
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (S.cE_smooth t).continuous.continuousOn
  have hae : ∀ᵐ Q ∂(S.bd t), Q ∈ closure (boxQ N S.Lb) :=
    ae_iff.mpr (S.bd_box t)
  have hinner : Continuous (fun p : Cfg N × Cfg N => ⟪p.1, p.2⟫) := by
    fun_prop
  have hm : Measurable (fun Q => ⟪S.cE t Q, S.nout t Q⟫) :=
    hinner.measurable.comp
      ((S.cE_smooth t).continuous.measurable.prodMk (S.nout_meas t))
  apply (integrable_const (μ := S.bd t) C).mono' hm.aestronglyMeasurable
  filter_upwards [hae, S.nout_unit t] with Q hQ hn
  calc
    ‖⟪S.cE t Q, S.nout t Q⟫‖ ≤ ‖S.cE t Q‖ * ‖S.nout t Q‖ :=
      norm_inner_le_norm _ _
    _ ≤ C := by rw [hn, mul_one]; exact hC Q (hsub hQ)

private theorem psi_c1 (t : ℝ) : ContDiff ℝ 1 (S.Psi t) :=
  space_slice (f := S.Psi) S.Psi_smooth t

private theorem u_c1 (t : ℝ) : ContDiff ℝ 1 (S.U t) :=
  space_slice (f := S.U) S.U_smooth t

private theorem phi_smooth :
    ContDiff ℝ 1 (fun p : ℝ × Cfg N => S.Phi p.1 p.2) := by
  unfold Phi
  exact (contDiff_const.mul
    (S.Psi_smooth.log fun p => (S.Psi_pos p.1 p.2).ne')).add S.U_smooth

private theorem phi_c1 (t : ℝ) : ContDiff ℝ 1 (S.Phi t) :=
  space_slice (f := S.Phi) S.phi_smooth t

private theorem phi_per (t : ℝ) : IsBoxPer S.Lb (S.Phi t) := by
  intro m Q
  unfold Phi
  rw [S.Psi_per t m Q, S.U_per t m Q]

private theorem drift_coord_cont (t : ℝ) (i : Fin N × Fin 3) :
    Continuous fun Q => S.cE t Q i :=
  ((cfg_coord i).comp (S.cE_smooth t)).continuous

private theorem mob_grad_coord_cont (t : ℝ) (i : Fin N × Fin 3) :
    Continuous fun Q => mulC (S.Mob t Q) (S.gradPhi t Q) i := by
  have hm : Continuous (S.Mob t) :=
    S.Mob_cont.comp (continuous_const.prodMk continuous_id)
  change Continuous fun Q => ∑ j, S.Mob t Q i j * S.gradPhi t Q j
  refine continuous_finsetSum _ fun j _ => ?_
  have hij : Continuous fun Q => S.Mob t Q i j := by
    exact (continuous_apply j).comp ((continuous_apply i).comp hm)
  exact hij.mul (grad_coord_cont (S.Fi t) (S.phi_c1 t) j)

private theorem entropy_integrable (t : ℝ) :
    Integrable (fun Q => S.Psi t Q *
      ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradPhi t Q)⟫)
      (volume.restrict (S.dom t)) := by
  apply S.dom_integrable t
  exact (S.psi_c1 t).continuous.mul
    (cfg_inner_cont (grad_coord_cont (S.Fi t) (S.phi_c1 t))
      (S.mob_grad_coord_cont t))

private theorem mob_inner_pos (t : ℝ) (Q v : Cfg N) (hQ : Q ∈ S.dom t) (hv : v ≠ 0) :
    0 < ⟪v, mulC (S.Mob t Q) v⟫ := by
  have hv' : (fun i => v i) ≠ (0 : Fin N × Fin 3 → ℝ) := by
    intro he
    apply hv
    ext i
    exact congrFun he i
  have hp := (S.Mob_pos t Q hQ).dotProduct_mulVec_pos hv'
  simpa [cfg_inner, mulC, Matrix.mulVec, dotProduct] using hp

private theorem entropy_point_nonneg (t : ℝ) (Q : Cfg N) :
    0 ≤ S.Psi t Q * ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradPhi t Q)⟫ := by
  refine mul_nonneg (S.Psi_pos t Q).le ?_
  have hp := (S.Mob_psd t Q).dotProduct_mulVec_nonneg (fun i => S.gradPhi t Q i)
  simpa [cfg_inner, mulC, Matrix.mulVec, dotProduct] using hp

theorem entropyProd_nonneg (t : ℝ) : 0 ≤ S.entropyProd t := by
  exact integral_nonneg (S.entropy_point_nonneg t)

theorem entropyProd_eq_zero_iff (t : ℝ) :
    S.entropyProd t = 0 ↔
      ∀ᵐ Q ∂(volume.restrict (S.dom t)), S.gradPhi t Q = 0 := by
  unfold entropyProd
  rw [integral_eq_zero_iff_of_nonneg (S.entropy_point_nonneg t)
    (S.entropy_integrable t)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem (S.dom_meas t)] with Q hQ hmem
    by_contra hn
    exact (mul_pos (S.Psi_pos t Q) (S.mob_inner_pos t Q _ hmem hn)).ne' hQ
  · intro h
    filter_upwards [h] with Q hQ
    simp [hQ]

private theorem psi_phi_deriv (t : ℝ) (Q : Cfg N) :
    deriv (fun s => S.Psi s Q * S.Phi s Q) t =
      deriv (fun s => S.Psi s Q) t * (S.Phi t Q + S.kT) +
        S.Psi t Q * deriv (fun s => S.U s Q) t := by
  have hp := ((time_slice (f := S.Psi) S.Psi_smooth Q).differentiable
    one_ne_zero t).hasDerivAt
  have hu := ((time_slice (f := S.U) S.U_smooth Q).differentiable
    one_ne_zero t).hasDerivAt
  have hd := hp.mul (((hp.log (S.Psi_pos t Q).ne').const_mul S.kT).add hu)
  have hd' : deriv (fun s => S.Psi s Q * S.Phi s Q) t = _ := hd.deriv
  rw [hd']
  have hn := (S.Psi_pos t Q).ne'
  simp only [Pi.add_apply, Phi]
  field_simp
  ring

private theorem flux_integral (t : ℝ) :
    (∫ Q in S.dom t, ⟪S.flux t Q, S.gradPhi t Q⟫) =
      (∫ Q in S.dom t, S.Psi t Q * ⟪S.cE t Q, S.gradPhi t Q⟫) -
        S.entropyProd t := by
  have hi : Integrable (fun Q => S.Psi t Q * ⟪S.cE t Q, S.gradPhi t Q⟫)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t ((S.psi_c1 t).continuous.mul
      (cfg_inner_cont (S.drift_coord_cont t)
        (grad_coord_cont (S.Fi t) (S.phi_c1 t))))
  unfold entropyProd
  rw [← integral_sub hi (S.entropy_integrable t)]
  apply integral_congr_ae
  filter_upwards with Q
  unfold flux
  rw [real_inner_smul_left, inner_sub_left,
    real_inner_comm (mulC (S.Mob t Q) (S.gradPhi t Q)) (S.gradPhi t Q), mul_sub]

/-- Eq. (2.2): at every instant the free energy changes by the thermal stress power minus the entropy
production. -/
theorem thm1_i_freeEnergy (h : S.IsSmoluchowski) (t : ℝ) :
    HasDerivAt S.freeEnergy (S.thermalPower t - S.entropyProd t) t := by
  let η : Cfg N → ℝ := fun Q => S.Phi t Q + S.kT
  have hη : ContDiff ℝ 1 η := (S.phi_c1 t).add contDiff_const
  have hηp : IsBoxPer S.Lb η := by
    intro m Q
    unfold η
    rw [S.phi_per t m Q]
  have hg : gradX (S.Fi t) η = S.gradPhi t := by
    funext Q
    have he : fderiv ℝ η Q = fderiv ℝ (S.Phi t) Q :=
      (((S.phi_c1 t).differentiable one_ne_zero Q).hasFDerivAt.add_const S.kT).fderiv
    unfold gradPhi gradX
    rw [he]
  have hw := h t η hη hηp
  rw [hg, S.flux_integral t] at hw
  have ip : Integrable (fun Q => deriv (fun s => S.Psi s Q) t * η Q)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t ((time_deriv_slice (f := S.Psi) S.Psi_smooth t).mul
      hη.continuous)
  have iu : Integrable (fun Q => S.Psi t Q * deriv (fun s => S.U s Q) t)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t ((S.psi_c1 t).continuous.mul
      (time_deriv_slice (f := S.U) S.U_smooth t))
  have ib := S.bd_mul_integrable t (S.psi_c1 t).continuous (S.vaff_int t)
  have ib' := S.bd_mul_integrable t
    ((S.psi_c1 t).continuous.mul (S.phi_c1 t).continuous) (S.vaff_int t)
  have hb :
      (∫ Q, S.Psi t Q * S.vaff t Q * η Q ∂(S.bd t)) =
        (∫ Q, S.Psi t Q * S.Phi t Q * S.vaff t Q ∂(S.bd t)) +
          S.kT * (∫ Q, S.Psi t Q * S.vaff t Q ∂(S.bd t)) := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_add ib' (ib.const_mul S.kT))
    apply integral_congr_ae
    filter_upwards with Q
    simp only [Pi.mul_apply, η]
    ring
  rw [hb] at hw
  have hd :
      (∫ Q in S.dom t, deriv (fun s => S.Psi s Q * S.Phi s Q) t) =
        (∫ Q in S.dom t, deriv (fun s => S.Psi s Q) t * η Q) +
          ∫ Q in S.dom t, S.Psi t Q * deriv (fun s => S.U s Q) t := by
    rw [← integral_add ip iu]
    apply integral_congr_ae
    filter_upwards with Q
    exact S.psi_phi_deriv t Q
  have hr := S.reynolds (fun s Q => S.Psi s Q * S.Phi s Q)
    (S.Psi_smooth.mul S.phi_smooth) (by
      intro s m Q
      beta_reduce
      rw [S.Psi_per s m Q, S.phi_per s m Q]) t
  rw [hd, hw] at hr
  unfold freeEnergy thermalPower
  convert hr using 1 <;> ring

private theorem power_average (h : S.IsSmoluchowski) {D : ℝ}
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (iD : ∀ T, IntervalIntegrable S.entropyProd volume 0 T)
    (iP : ∀ T, IntervalIntegrable S.thermalPower volume 0 T)
    (hD : HasLongTimeAverage S.entropyProd D) :
    HasLongTimeAverage S.thermalPower D := by
  unfold HasLongTimeAverage at hD ⊢
  have ht := hF.add hD
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun T => ?_)
  have he : (∫ t in (0 : ℝ)..T, (S.thermalPower t - S.entropyProd t)) =
      S.freeEnergy T - S.freeEnergy 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => S.thm1_i_freeEnergy h t) ((iP T).sub (iD T))
  rw [intervalIntegral.integral_sub (iP T) (iD T)] at he
  dsimp only
  rw [← he]
  ring

private theorem entropy_average_nonneg {D : ℝ}
    (hD : HasLongTimeAverage S.entropyProd D) : 0 ≤ D := by
  unfold HasLongTimeAverage at hD
  refine ge_of_tendsto hD ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact mul_nonneg (inv_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg hT (fun t _ => S.entropyProd_nonneg t))

/-- Eq. (2.3): if the free energy does not grow on average, the effective viscosity is the mean
high-frequency viscosity plus the thermal part, which is nonnegative. `muInf t Q` is the viscosity of the
frozen arrangement in Stokes flow, and `Pw` the average of the stress power
`2|E|² V ⟨μ_∞⟩_Ψ + V Σ^th : E`. -/
theorem thm1_i_partition (h : S.IsSmoluchowski) (muInf : ℝ → Cfg N → ℝ) {Minf Pw D : ℝ}
    (hMuInt : ∀ t, IntegrableOn (fun Q => S.Psi t Q * muInf t Q) (S.dom t) volume)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hMinf : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q * muInf t Q) Minf)
    (iMinf : ∀ T, IntervalIntegrable (fun t => ∫ Q in S.dom t, S.Psi t Q * muInf t Q) volume 0 T)
    (hPw : HasLongTimeAverage (fun t => 2 * S.V * frob S.E S.E * (∫ Q in S.dom t, S.Psi t Q * muInf t Q)
      + S.thermalPower t) Pw)
    (iD : ∀ T, IntervalIntegrable S.entropyProd volume 0 T)
    (iP : ∀ T, IntervalIntegrable S.thermalPower volume 0 T)
    (hD : HasLongTimeAverage S.entropyProd D) :
    S.toViscosity Pw = Minf + S.toViscosity D ∧ 0 ≤ S.toViscosity D ∧ Minf ≤ S.toViscosity Pw := by
  let A := 2 * S.V * frob S.E S.E
  have hA : 0 < A := S.denom_pos
  have hP := S.power_average h hF iD iP hD
  have hD0 := S.entropy_average_nonneg hD
  have hsum : HasLongTimeAverage (fun t =>
      A * (∫ Q in S.dom t, S.Psi t Q * muInf t Q) + S.thermalPower t)
      (A * Minf + D) := by
    unfold HasLongTimeAverage at hMinf hP ⊢
    have ht := ((tendsto_const_nhds (x := A)).mul hMinf).add hP
    refine ht.congr' (Eventually.of_forall fun T => ?_)
    dsimp only
    rw [intervalIntegral.integral_add ((iMinf T).const_mul A) (iP T),
      intervalIntegral.integral_const_mul]
    ring
  have he : Pw = A * Minf + D := tendsto_nhds_unique hPw hsum
  have hv : S.toViscosity Pw = Minf + S.toViscosity D := by
    change Pw / A = Minf + D / A
    rw [he]
    field_simp
    <;> ring
  have hn : 0 ≤ S.toViscosity D := div_nonneg hD0 hA.le
  exact ⟨hv, hn, by rw [hv]; exact le_add_of_nonneg_right hn⟩

/-- For a solution that is periodic in time the thermal part vanishes exactly if `∇Φ = 0` everywhere on
the admissible set. -/
theorem thm1_i_zero {Tp D : ℝ} (hTp : 0 < Tp) (hper : ∀ t, S.entropyProd (t + Tp) = S.entropyProd t)
    (hcont : Continuous S.entropyProd) (hD : HasLongTimeAverage S.entropyProd D) :
    D = 0 ↔ ∀ t, ∀ᵐ Q ∂(volume.restrict (S.dom t)), S.gradPhi t Q = 0 := by
  constructor
  · intro hzero
    subst D
    have hz := periodic_average_zero hTp hper hcont S.entropyProd_nonneg hD
    exact fun t => (S.entropyProd_eq_zero_iff t).mp (hz t)
  · intro hg
    exact avg_zero_of_zero hD fun t => (S.entropyProd_eq_zero_iff t).mpr (hg t)

/-- For rigid no-slip spheres the high-frequency viscosity of every arrangement is at least
`μ₀ (1 - φ)⁻¹`: the frozen spheres are force and torque free. -/
theorem thm1_i_highFrequency {n : ℕ} (C : SphereCell n) {μ : ℝ} (hμ : 0 < μ) {E : M3}
    (hE : IsStrainRate E) {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin n → E3} {M : Fin n → M3}
    (hu : C.IsNoSlipField E ut Gt Vel om)
    (hs : C.IsStokesFlow μ (fun x => E + Gt x) (fun _ => 0) M) (ht : ∀ i, axialVec (M i) = 0) :
    μ * (1 - C.phi)⁻¹ ≤ frob (C.hydStress μ E M) E / (2 * frob E E) := by
  have he : C.V * C.meanDissip μ E Gt = C.V * frob (C.hydStress μ E M) E := by
    simpa [ht] using C.energy_identity hE hu hs
  have he' := mul_left_cancel₀ C.V_pos.ne' he
  have hb := C.harmonic_bound hμ hE hu
  rw [he'] at hb
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hE.ne_zero)).mpr
  calc
    μ * (1 - C.phi)⁻¹ * (2 * frob E E) =
        2 * μ * (1 - C.phi)⁻¹ * frob E E := by ring
    _ ≤ _ := hb

private theorem grad_phi_formula (t : ℝ) (Q : Cfg N) (i : Fin N × Fin 3) :
    S.gradPhi t Q i =
      S.kT * ((S.Psi t Q)⁻¹ * gradX (S.Fi t) (S.Psi t) Q i) + S.gradU t Q i := by
  have hp := ((S.psi_c1 t).differentiable one_ne_zero Q).hasFDerivAt
  have hu := ((S.u_c1 t).differentiable one_ne_zero Q).hasFDerivAt
  have hd := (((hp.log (S.Psi_pos t Q).ne').const_smul S.kT).add hu).fderiv
  have hd' : fderiv ℝ (S.Phi t) Q = _ := hd
  change fderiv ℝ (S.Phi t) Q (dirX (S.Fi t) i) =
    S.kT * ((S.Psi t Q)⁻¹ * fderiv ℝ (S.Psi t) Q (dirX (S.Fi t) i)) +
      fderiv ℝ (S.U t) Q (dirX (S.Fi t) i)
  rw [hd']
  simp [smul_eq_mul]

private theorem drift_phi_formula (t : ℝ) (Q : Cfg N) :
    S.Psi t Q * ⟪S.cE t Q, S.gradPhi t Q⟫ =
      S.kT * ⟪S.cE t Q, gradX (S.Fi t) (S.Psi t) Q⟫ +
        S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫ := by
  simp only [cfg_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.grad_phi_formula t Q i]
  have hn := (S.Psi_pos t Q).ne'
  field_simp
  <;> ring

private theorem div_psi_drift (t : ℝ) (Q : Cfg N) :
    divX (S.Fi t) (fun R => S.Psi t R • S.cE t R) Q =
      ⟪S.cE t Q, gradX (S.Fi t) (S.Psi t) Q⟫ +
        S.Psi t Q * divX (S.Fi t) (S.cE t) Q := by
  unfold divX
  rw [cfg_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := ((S.psi_c1 t).differentiable one_ne_zero Q).hasFDerivAt
  have hc := (((cfg_coord i).comp (S.cE_smooth t)).differentiable one_ne_zero Q).hasFDerivAt
  have hd : fderiv ℝ (fun R => S.Psi t R * S.cE t R i) Q =
      S.Psi t Q • fderiv ℝ (fun R => S.cE t R i) Q + S.cE t Q i • fderiv ℝ (S.Psi t) Q :=
    (hp.mul hc).fderiv
  change fderiv ℝ (fun R => S.Psi t R * S.cE t R i) Q (dirX (S.Fi t) i) =
    S.cE t Q i * fderiv ℝ (S.Psi t) Q (dirX (S.Fi t) i) +
      S.Psi t Q * fderiv ℝ (fun R => S.cE t R i) Q (dirX (S.Fi t) i)
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem div_drift_cont (t : ℝ) :
    Continuous (divX (S.Fi t) (S.cE t)) := by
  unfold divX
  refine continuous_finsetSum _ fun i _ => ?_
  exact (((cfg_coord i).comp (S.cE_smooth t)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

private theorem drift_parts (t : ℝ) :
    (∫ Q in S.dom t, ⟪S.cE t Q, gradX (S.Fi t) (S.Psi t) Q⟫) +
      (∫ Q in S.dom t, S.Psi t Q * divX (S.Fi t) (S.cE t) Q) =
        ∫ Q, S.Psi t Q * ⟪S.cE t Q, S.nout t Q⟫ ∂(S.bd t) := by
  have h1 := S.dom_integrable t (cfg_inner_cont (S.drift_coord_cont t)
    (grad_coord_cont (S.Fi t) (S.psi_c1 t)))
  have h2 := S.dom_integrable t ((S.psi_c1 t).continuous.mul (S.div_drift_cont t))
  have hg := S.gauss t (fun Q => S.Psi t Q • S.cE t Q)
    ((S.psi_c1 t).smul (S.cE_smooth t)) (by
      intro m Q
      beta_reduce
      rw [S.Psi_per t m Q, S.cE_per t m Q])
  simp_rw [S.div_psi_drift t, real_inner_smul_left] at hg
  exact (integral_add h1 h2).symm.trans hg

/-- The thermal power after one integration by parts:
`∫ Ψ (∂ₜU + (C:E)·∇U) - k_BT ∫ Ψ ∇·(C:E) + k_BT ∮ Ψ u_sh`, with the normal contact speed
`u_sh = v_aff + (C:E)·n`. -/
theorem thm1_ii_split (t : ℝ) :
    S.thermalPower t =
      (∫ Q in S.dom t, S.Psi t Q * (deriv (fun t' => S.U t' Q) t + ⟪S.cE t Q, S.gradU t Q⟫))
        - S.kT * (∫ Q in S.dom t, S.Psi t Q * divX (S.Fi t) (S.cE t) Q)
        + S.kT * ∫ Q, S.Psi t Q * (S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) ∂(S.bd t) := by
  have iu := S.dom_integrable t ((S.psi_c1 t).continuous.mul
    (time_deriv_slice (f := S.U) S.U_smooth t))
  have ic := S.dom_integrable t ((S.psi_c1 t).continuous.mul
    (cfg_inner_cont (S.drift_coord_cont t)
      (grad_coord_cont (S.Fi t) (S.u_c1 t))))
  have ip := S.dom_integrable t (cfg_inner_cont (S.drift_coord_cont t)
    (grad_coord_cont (S.Fi t) (S.psi_c1 t)))
  have ib := S.bd_mul_integrable t (S.psi_c1 t).continuous (S.vaff_int t)
  have inout := S.bd_mul_integrable t (S.psi_c1 t).continuous (S.bd_inner_integrable t)
  have hvol :
      (∫ Q in S.dom t, S.Psi t Q *
        (deriv (fun s => S.U s Q) t + ⟪S.cE t Q, S.gradU t Q⟫)) =
      (∫ Q in S.dom t, S.Psi t Q * deriv (fun s => S.U s Q) t) +
        ∫ Q in S.dom t, S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫ := by
    simp only [mul_add]
    exact integral_add iu ic
  have hbd :
      (∫ Q, S.Psi t Q * (S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) ∂(S.bd t)) =
      (∫ Q, S.Psi t Q * S.vaff t Q ∂(S.bd t)) +
        ∫ Q, S.Psi t Q * ⟪S.cE t Q, S.nout t Q⟫ ∂(S.bd t) := by
    simp only [mul_add]
    exact integral_add ib inout
  have hphi :
      (∫ Q in S.dom t, S.Psi t Q * ⟪S.cE t Q, S.gradPhi t Q⟫) =
      S.kT * (∫ Q in S.dom t, ⟪S.cE t Q, gradX (S.Fi t) (S.Psi t) Q⟫) +
        ∫ Q in S.dom t, S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫ := by
    simp_rw [S.drift_phi_formula t]
    exact (integral_add (ip.const_mul S.kT) ic).trans (by rw [integral_const_mul]; rfl)
  unfold thermalPower
  rw [hvol, hbd, hphi, ← S.drift_parts t]
  ring

private theorem simple_shear_strain {γ : ℝ}
    (hL : S.L = γ • outer (basisVec 0) (basisVec 1)) :
    2 * frob S.E S.E = γ ^ 2 := by
  have h (i j : Fin 3) : S.E i j = 1 / 2 * (γ * ((basisVec 0 : E3) i * (basisVec 1 : E3) j) +
      γ * ((basisVec 0 : E3) j * (basisVec 1 : E3) i)) := by
    rw [E, hL]; rfl
  simp only [frob, h, Fin.sum_univ_three]
  simp [basisVec]
  ring

/-- Eq. (2.9), simple shear with rate `γ`: the contribution of the contact layer is `(k_BT/(V γ)) Î` with
`Î = ⟨∮ Ψ u_sh/γ⟩`. It vanishes if `u_sh = 0` at contact, as model (a) assumes. For hard particles without
other interactions and without hydrodynamic drift it is the whole thermal part. -/
theorem thm1_ii_contact (h : S.IsSmoluchowski) {γ D Ih : ℝ} (hγ : 0 < γ)
    (hL : S.L = γ • outer (basisVec 0) (basisVec 1))
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hI : HasLongTimeAverage (fun t =>
      ∫ Q, S.Psi t Q * ((S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) / γ) ∂(S.bd t)) Ih)
    (_iI : ∀ T, IntervalIntegrable (fun t =>
      ∫ Q, S.Psi t Q * ((S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) / γ) ∂(S.bd t)) volume 0 T)
    (iD : ∀ T, IntervalIntegrable S.entropyProd volume 0 T)
    (iP : ∀ T, IntervalIntegrable S.thermalPower volume 0 T) :
    ((∀ t Q, S.U t Q = 0) → (∀ t Q, S.cE t Q = 0) → S.toViscosity D = S.kT / (S.V * γ) * Ih) ∧
    ((∀ t, ∀ᵐ Q ∂(S.bd t), S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫ = 0) → Ih = 0) := by
  constructor
  · intro hu hc
    let I : ℝ → ℝ := fun t =>
      ∫ Q, S.Psi t Q * ((S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) / γ) ∂(S.bd t)
    change HasLongTimeAverage I Ih at hI
    have hpower (t : ℝ) : S.thermalPower t = (S.kT * γ) * I t := by
      have hzero : S.thermalPower t =
          S.kT * ∫ Q, S.Psi t Q * S.vaff t Q ∂(S.bd t) := by
        simp [thermalPower, hu, hc]
      have hi : I t = γ⁻¹ * ∫ Q, S.Psi t Q * S.vaff t Q ∂(S.bd t) := by
        unfold I
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with Q
        rw [hc, inner_zero_left, add_zero, div_eq_mul_inv]
        ring
      rw [hzero, hi]
      field_simp
      <;> ring
    have hP := S.power_average h hF iD iP hD
    have hP' : HasLongTimeAverage S.thermalPower (S.kT * γ * Ih) := by
      unfold HasLongTimeAverage at hI ⊢
      refine ((tendsto_const_nhds (x := S.kT * γ)).mul hI).congr'
        (Eventually.of_forall fun T => ?_)
      dsimp only
      simp_rw [hpower]
      rw [intervalIntegral.integral_const_mul]
      ring
    have he : D = S.kT * γ * Ih := tendsto_nhds_unique hP hP'
    have hden : 2 * S.V * frob S.E S.E = S.V * γ ^ 2 := by
      rw [← S.simple_shear_strain hL]
      ring
    unfold toViscosity
    rw [he, hden]
    have hv := S.volume_pos
    field_simp
    <;> ring
  · intro hz
    apply avg_zero_of_zero hI
    intro t
    calc
      _ = ∫ _Q : Cfg N, (0 : ℝ) ∂(S.bd t) := by
        apply integral_congr_ae
        filter_upwards [hz t] with Q hQ
        simp [hQ]
      _ = 0 := integral_zero _ _

end BrownianState

private theorem box_time_deriv (Lb : Fin 3 → ℝ) (f : ℝ → Cfg N → ℝ)
    (hf : ContDiff ℝ 1 (fun p : ℝ × Cfg N => f p.1 p.2)) (t : ℝ) :
    HasDerivAt (fun s => ∫ Q in boxQ N Lb, f s Q)
      (∫ Q in boxQ N Lb, deriv (fun s => f s Q) t) t := by
  obtain ⟨K, hK, hsub⟩ := box_compact_bound N Lb
  let J := Icc (t - 1) (t + 1)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hJK : IsCompact (J ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ :=
    hJK.exists_bound_of_continuousOn (time_deriv_cont (f := f) hf).continuousOn
  let μ := volume.restrict (boxQ N Lb)
  let F' : ℝ → Cfg N → ℝ := fun s Q => deriv (fun r => f r Q) s
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) μ :=
    Eventually.of_forall fun s =>
      (space_slice (f := f) hf s).continuous.aestronglyMeasurable
  have hi : Integrable (f t) μ :=
    box_integrable Lb (space_slice (f := f) hf t).continuous
  have hm' : AEStronglyMeasurable (F' t) μ :=
    (time_deriv_slice (f := f) hf t).aestronglyMeasurable
  have hb : ∀ᵐ Q ∂μ, ∀ s ∈ J, ‖F' s Q‖ ≤ C := by
    filter_upwards [ae_restrict_mem (box_measurable N Lb)] with Q hQ
    intro s hs
    exact hC (s, Q) ⟨hs, hsub (subset_closure hQ)⟩
  have hib : Integrable (fun _Q : Cfg N => C) μ :=
    box_integrable Lb continuous_const
  have hd : ∀ᵐ Q ∂μ, ∀ s ∈ J, HasDerivAt (fun r => f r Q) (F' s Q) s := by
    filter_upwards with Q
    intro s _
    exact ((time_slice (f := f) hf Q).differentiable one_ne_zero s).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := f) (F' := F') (bound := fun _ => C)
    hJ hm hi hm' hb hib hd).2

private def cfg_axis (i : Fin N × Fin 3) : Cfg N :=
  WithLp.toLp 2 fun j => if j = i then 1 else 0

private theorem box_cut (Lb : Fin 3 → ℝ) (i : Fin N × Fin 3) (a : ℝ)
    (f : Cfg N → ℝ) (hf : Continuous f) :
    (∫ Q in boxQ N Lb, f Q) =
      (∫ Q in boxQ N Lb ∩ {Q | Q i < a}, f Q) +
        ∫ Q in boxQ N Lb ∩ {Q | a ≤ Q i}, f Q := by
  let A := boxQ N Lb ∩ {Q | Q i < a}
  let B := boxQ N Lb ∩ {Q | a ≤ Q i}
  have hA : A ⊆ boxQ N Lb := inter_subset_left
  have hB : B ⊆ boxQ N Lb := inter_subset_left
  have hm : MeasurableSet B :=
    (box_measurable N Lb).inter
      (measurableSet_le measurable_const (cfg_coord i).continuous.measurable)
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro Q hQA hQB
    exact (not_lt_of_ge (show a ≤ Q i from hQB.2)) (show Q i < a from hQA.2)
  have hu : A ∪ B = boxQ N Lb := by
    ext Q
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hQ
      rcases lt_or_ge (Q i) a with h | h
      · exact Or.inl ⟨hQ, h⟩
      · exact Or.inr ⟨hQ, h⟩
  have hi := box_integrable Lb hf
  have he := setIntegral_union hdis hm (hi.mono_set hA) (hi.mono_set hB)
  rw [hu] at he
  exact he

private theorem cfg_translate_integral (A : Set (Cfg N)) (hA : MeasurableSet A)
    (f : Cfg N → ℝ) (v : Cfg N) :
    (∫ Q in A, f Q) =
      ∫ Q in (fun R => R + v) ⁻¹' A, f (Q + v) := by
  have hm : Measurable (fun Q : Cfg N => Q + v) :=
    measurable_id.add measurable_const
  rw [← integral_indicator hA, ← integral_indicator (hA.preimage hm)]
  calc
    _ = ∫ Q : Cfg N, A.indicator f (Q + v) :=
      (integral_add_right_eq_self _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with Q
      by_cases h : Q + v ∈ A
      · have h' : Q ∈ (fun R => R + v) ⁻¹' A := h
        rw [indicator_of_mem h, indicator_of_mem h']
      · have h' : Q ∉ (fun R => R + v) ⁻¹' A := h
        rw [indicator_of_notMem h, indicator_of_notMem h']

private theorem box_axis_translate (Lb : Fin 3 → ℝ) (i : Fin N × Fin 3)
    (f : Cfg N → ℝ) (hf : Continuous f) (hp : IsBoxPer Lb f)
    (t : ℝ) (ht : t ∈ Icc 0 (Lb i.2)) :
    (∫ Q in boxQ N Lb, f (Q + t • cfg_axis i)) = ∫ Q in boxQ N Lb, f Q := by
  let L := Lb i.2
  let e := cfg_axis i
  let good : Cfg N → Prop :=
    fun Q => ∀ j, j ≠ i → 0 ≤ Q j ∧ Q j < Lb j.2
  have ht0 : 0 ≤ t := ht.1
  have htL : t ≤ L := ht.2
  have hv (Q : Cfg N) (s : ℝ) : (Q + s • e) i = Q i + s := by
    change Q i + s * (if i = i then (1 : ℝ) else 0) = Q i + s
    simp
  have hv' (Q : Cfg N) (s : ℝ) (j : Fin N × Fin 3) (hj : j ≠ i) :
      (Q + s • e) j = Q j := by
    change Q j + s * (if j = i then (1 : ℝ) else 0) = Q j
    simp [hj]
  have hm (Q : Cfg N) (s : ℝ) :
      Q + s • e ∈ boxQ N Lb ↔
        (0 ≤ Q i + s ∧ Q i + s < L) ∧ good Q := by
    constructor
    · intro h
      constructor
      · have hi := h i
        rw [hv] at hi
        exact hi
      · intro j hj
        have hj' := h j
        rw [hv' Q s j hj] at hj'
        exact hj'
    · rintro ⟨hi, hg⟩ j
      by_cases hj : j = i
      · subst j
        rw [hv]
        exact hi
      · rw [hv' Q s j hj]
        exact hg j hj
  have hm0 (Q : Cfg N) :
      Q ∈ boxQ N Lb ↔ (0 ≤ Q i ∧ Q i < L) ∧ good Q := by
    simpa using hm Q 0
  have pre1 :
      (fun Q => Q + t • e) ⁻¹' (boxQ N Lb ∩ {Q | t ≤ Q i}) =
        boxQ N Lb ∩ {Q | Q i < L - t} := by
    ext Q
    change (Q + t • e ∈ boxQ N Lb ∧ t ≤ (Q + t • e) i) ↔
      (Q ∈ boxQ N Lb ∧ Q i < L - t)
    rw [hm, hm0, hv]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hg⟩, by linarith⟩
    · rintro ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hg⟩, by linarith⟩
  have pre2 :
      (fun Q => Q + (t - L) • e) ⁻¹' (boxQ N Lb ∩ {Q | Q i < t}) =
        boxQ N Lb ∩ {Q | L - t ≤ Q i} := by
    ext Q
    change (Q + (t - L) • e ∈ boxQ N Lb ∧ (Q + (t - L) • e) i < t) ↔
      (Q ∈ boxQ N Lb ∧ L - t ≤ Q i)
    rw [hm, hm0, hv]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hg⟩, by linarith⟩
    · rintro ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hg⟩, by linarith⟩
  have hper (Q : Cfg N) : f (Q + (t - L) • e) = f (Q + t • e) := by
    let m : Fin N × Fin 3 → ℤ := fun j => if j = i then 1 else 0
    have hshift : (WithLp.toLp 2 fun j => (m j : ℝ) * Lb j.2 : Cfg N) = L • e := by
      ext j
      change (m j : ℝ) * Lb j.2 = L * (if j = i then 1 else 0)
      by_cases hj : j = i <;> simp [m, hj, L]
    have he := hp m (Q + (t - L) • e)
    rw [hshift, add_assoc, ← add_smul, sub_add_cancel] at he
    exact he.symm
  have h1 := cfg_translate_integral (boxQ N Lb ∩ {Q | t ≤ Q i})
    ((box_measurable N Lb).inter
      (measurableSet_le measurable_const (cfg_coord i).continuous.measurable))
    f (t • e)
  have h2 := cfg_translate_integral (boxQ N Lb ∩ {Q | Q i < t})
    ((box_measurable N Lb).inter
      (measurableSet_lt (cfg_coord i).continuous.measurable measurable_const))
    f ((t - L) • e)
  rw [pre1] at h1
  rw [pre2] at h2
  simp_rw [hper] at h2
  have hft : Continuous (fun Q => f (Q + t • e)) :=
    hf.comp (continuous_id.add continuous_const)
  change (∫ Q in boxQ N Lb, f (Q + t • e)) = ∫ Q in boxQ N Lb, f Q
  rw [box_cut Lb i (L - t) _ hft, box_cut Lb i t f hf, h1, h2, add_comm]

private theorem box_axis_deriv_zero (Lb : Fin 3 → ℝ) (hLb : ∀ k, 0 < Lb k)
    (f : Cfg N → ℝ) (hf : ContDiff ℝ 1 f) (hp : IsBoxPer Lb f)
    (i : Fin N × Fin 3) :
    (∫ Q in boxQ N Lb, fderiv ℝ f Q (cfg_axis i)) = 0 := by
  let e := cfg_axis i
  let g : ℝ → Cfg N → ℝ := fun s Q => f (Q + s • e)
  have hg : ContDiff ℝ 1 (fun p : ℝ × Cfg N => g p.1 p.2) := by
    unfold g
    exact hf.comp (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  have hd := box_time_deriv Lb g hg 0
  have he (Q : Cfg N) :
      deriv (fun s => g s Q) 0 = fderiv ℝ f Q e := by
    have ha : HasDerivAt (fun s : ℝ => Q + s • e) e 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add Q)
    have hh := ((hf.differentiable one_ne_zero (Q + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
      0 ha).deriv
    have hh' : deriv (fun s : ℝ => f (Q + s • e)) 0 = fderiv ℝ f (Q + (0 : ℝ) • e) e := hh
    simpa [g] using hh'
  simp_rw [he] at hd
  have hconstant : EqOn (fun s => ∫ Q in boxQ N Lb, g s Q)
      (fun _ => ∫ Q in boxQ N Lb, f Q) (Icc 0 (Lb i.2)) := by
    intro s hs
    exact box_axis_translate Lb i f hf.continuous hp s hs
  have hz : HasDerivWithinAt (fun s => ∫ Q in boxQ N Lb, g s Q) 0
      (Icc 0 (Lb i.2)) 0 := by
    apply (hasDerivAt_const (0 : ℝ) (∫ Q in boxQ N Lb, f Q)).hasDerivWithinAt.congr
    · exact hconstant
    · exact hconstant ⟨le_rfl, (hLb i.2).le⟩
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (hLb i.2) 0 ⟨le_rfl, (hLb i.2).le⟩)
    hd.hasDerivWithinAt hz

private theorem cfg_axis_sum (v : Cfg N) :
    (∑ i, v i • cfg_axis i) = v := by
  ext j
  change (EuclideanSpace.proj j : Cfg N →L[ℝ] ℝ) (∑ i, v i • cfg_axis i) = v j
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ i, v i * (if j = i then (1 : ℝ) else 0)) = v j
  simp

private theorem box_direction_deriv_zero (Lb : Fin 3 → ℝ) (hLb : ∀ k, 0 < Lb k)
    (f : Cfg N → ℝ) (hf : ContDiff ℝ 1 f) (hp : IsBoxPer Lb f)
    (v : Cfg N) :
    (∫ Q in boxQ N Lb, fderiv ℝ f Q v) = 0 := by
  have hc (i : Fin N × Fin 3) :
      Continuous fun Q => fderiv ℝ f Q (cfg_axis i) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (i : Fin N × Fin 3) :
      Integrable (fun Q => v i * fderiv ℝ f Q (cfg_axis i))
        (volume.restrict (boxQ N Lb)) :=
    (box_integrable Lb (hc i)).const_mul (v i)
  calc
    _ = ∫ Q in boxQ N Lb, ∑ i, v i * fderiv ℝ f Q (cfg_axis i) := by
      apply integral_congr_ae
      filter_upwards with Q
      have he := congrArg (fderiv ℝ f Q) (cfg_axis_sum v)
      simpa only [map_sum, map_smul, smul_eq_mul] using he.symm
    _ = ∑ i, ∫ Q in boxQ N Lb, v i * fderiv ℝ f Q (cfg_axis i) :=
      integral_finsetSum _ fun i _ => hi i
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, box_axis_deriv_zero Lb hLb f hf hp i, mul_zero]

/-- Reynolds' theorem and the divergence theorem hold for the whole box, so for smooth periodic data soft
particles satisfy all assumptions on the domain. -/
theorem soft_domain_facts {N : ℕ} (Lb : Fin 3 → ℝ) (hLb : ∀ k, 0 < Lb k) (Fi : M3) :
    (∀ w : Cfg N → Cfg N, ContDiff ℝ 1 w → IsBoxPer Lb w → ∫ Q in boxQ N Lb, divX Fi w Q = 0) ∧
    ∀ f : ℝ → Cfg N → ℝ, ContDiff ℝ 1 (fun tQ : ℝ × Cfg N => f tQ.1 tQ.2) →
      ∀ t, HasDerivAt (fun t' => ∫ Q in boxQ N Lb, f t' Q)
        (∫ Q in boxQ N Lb, deriv (fun t' => f t' Q) t) t := by
  constructor
  · intro w hw hp
    have hc (i : Fin N × Fin 3) : ContDiff ℝ 1 (fun Q => w Q i) :=
      (cfg_coord i).comp hw
    have hi (i : Fin N × Fin 3) :
        Integrable (fun Q => fderiv ℝ (fun R => w R i) Q (dirX Fi i))
          (volume.restrict (boxQ N Lb)) :=
      box_integrable Lb (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    unfold divX
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    apply box_direction_deriv_zero Lb hLb (fun Q => w Q i) (hc i)
    intro m Q
    exact congrArg (fun v : Cfg N => v i) (hp m Q)
  · intro f hf t
    exact box_time_deriv Lb f hf t

end SuspensionViscosity
