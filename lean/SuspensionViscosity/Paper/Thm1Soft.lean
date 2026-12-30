-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Thm1Energy
/-!
# Theorem 1 (ii): the ceilings for soft particles
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
namespace BrownianState
variable {N : ℕ} (S : BrownianState N)
private theorem volume_pos : 0 < S.V :=
  mul_pos (mul_pos (S.Lb_pos 0) (S.Lb_pos 1)) (S.Lb_pos 2)
private theorem viscosity_den_pos : 0 < 2 * S.V * frob S.E S.E :=
  mul_pos (mul_pos (by norm_num) S.volume_pos) S.L_strain
private theorem viscosity_mono {a b : ℝ} (hab : a ≤ b) :
    S.toViscosity a ≤ S.toViscosity b :=
  div_le_div_of_nonneg_right hab S.viscosity_den_pos.le
private theorem average_const (a : ℝ) :
    HasLongTimeAverage (fun _ => a) a := by
  unfold HasLongTimeAverage
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp
private theorem average_mono {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasLongTimeAverage f a) (hg : HasLongTimeAverage g b)
    (hfi : ∀ T, IntervalIntegrable f volume 0 T)
    (hgi : ∀ T, IntervalIntegrable g volume 0 T)
    (hfg : ∀ t, f t ≤ g t) : a ≤ b := by
  unfold HasLongTimeAverage at hf hg
  apply le_of_tendsto_of_tendsto hf hg
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hT (hfi T) (hgi T) (fun t _ => hfg t))
    (inv_nonneg.mpr hT)
private theorem average_mul (c : ℝ) {f : ℝ → ℝ} {a : ℝ}
    (hf : HasLongTimeAverage f a) :
    HasLongTimeAverage (fun t => c * f t) (c * a) := by
  unfold HasLongTimeAverage at *
  apply (hf.const_mul c).congr'
  filter_upwards with T
  rw [intervalIntegral.integral_const_mul]
  ring
private theorem average_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasLongTimeAverage f a) (hg : HasLongTimeAverage g b)
    (hfi : ∀ T, IntervalIntegrable f volume 0 T)
    (hgi : ∀ T, IntervalIntegrable g volume 0 T) :
    HasLongTimeAverage (fun t => f t + g t) (a + b) := by
  unfold HasLongTimeAverage at *
  apply (hf.add hg).congr'
  filter_upwards with T
  rw [intervalIntegral.integral_add (hfi T) (hgi T)]
  ring
private theorem average_balance {f p d : ℝ → ℝ} {D : ℝ}
    (hder : ∀ t, HasDerivAt f (p t - d t) t)
    (hf : Tendsto (fun T => T⁻¹ * (f T - f 0)) atTop (𝓝 0))
    (hd : HasLongTimeAverage d D)
    (hp : Continuous p) (hcd : Continuous d) :
    HasLongTimeAverage p D := by
  unfold HasLongTimeAverage at *
  have ha := hf.add hd
  rw [zero_add] at ha
  apply ha.congr'
  filter_upwards with T
  have he : (∫ t in (0 : ℝ)..T, p t - d t) = f T - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hder t) ((hp.sub hcd).intervalIntegrable 0 T)
  rw [← he, intervalIntegral.integral_sub
    (hp.intervalIntegrable 0 T) (hcd.intervalIntegrable 0 T)]
  ring
private theorem cfg_inner (v w : Cfg N) :
    ⟪v, w⟫ = ∑ i, v i * w i := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
private theorem euclid_continuous {ι : Type} [Fintype ι]
    {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ ι}
    (hf : ∀ i, Continuous fun x => f x i) : Continuous f := by
  classical
  let e : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := WithLp.toLp 2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc : Continuous (fun x i => f x i) := continuous_pi hf
  exact e.toContinuousLinearMap.continuous.comp hc
private def cfgProj (i : Fin N × Fin 3) : Cfg N →L[ℝ] ℝ :=
  ({ toFun := fun v : Cfg N => v i
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : Cfg N →ₗ[ℝ] ℝ).toContinuousLinearMap
private theorem cfg_continuous {X : Type*} [TopologicalSpace X] {f : X → Cfg N}
    (hf : ∀ i, Continuous fun x => f x i) : Continuous f := by
  exact euclid_continuous hf
private theorem box_compact (Lb : Fin 3 → ℝ) :
    ∃ K : Set (Cfg N), IsCompact K ∧ boxQ N Lb ⊆ K := by
  let A : Set (Fin N × Fin 3 → ℝ) :=
    Icc 0 (fun i => Lb i.2)
  let e : (Fin N × Fin 3 → ℝ) → Cfg N := WithLp.toLp 2
  have he : Continuous e := by
    apply cfg_continuous
    intro i
    exact continuous_apply i
  have hA : IsCompact A := isCompact_Icc
  refine ⟨e '' A, hA.image he, ?_⟩
  intro Q hQ
  refine ⟨fun i => Q i, ?_, rfl⟩
  exact ⟨fun i => (hQ i).1, fun i => (hQ i).2.le⟩
private theorem dom_integrable (t : ℝ) {f : Cfg N → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (S.dom t)) := by
  obtain ⟨K, hK, hsub⟩ := box_compact (N := N) S.Lb
  exact (hf.continuousOn.integrableOn_compact hK).mono_set
    ((S.dom_sub t).trans hsub)
private theorem integral_continuous (hs : S.IsSoft) (f : ℝ → Cfg N → ℝ)
    (hf : Continuous fun x : ℝ × Cfg N => f x.1 x.2) :
    Continuous fun t => ∫ Q in S.dom t, f t Q := by
  obtain ⟨K, hK, hsub⟩ := box_compact (N := N) S.Lb
  have hd : S.dom = fun _ => boxQ N S.Lb := funext hs.1
  rw [hd]
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (f := fun x : ℝ × Cfg N => f x.1 x.2)
      (show ContinuousOn (fun x : ℝ × Cfg N => f x.1 x.2)
        (Icc (t - 1) (t + 1) ×ˢ K) from hf.continuousOn)
  have hci : Integrable (fun _ : Cfg N => C)
      (volume.restrict (boxQ N S.Lb)) := by
    rw [← hs.1 t]
    exact S.dom_integrable t continuous_const
  have hm : MeasurableSet (boxQ N S.Lb) := by
    rw [← hs.1 t]
    exact S.dom_meas t
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards with s
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show t - 1 < t by linarith)
      (show t < t + 1 by linarith)] with s hs'
    filter_upwards [ae_restrict_mem hm] with Q hQ
    exact hC (s, Q) ⟨hs', hsub hQ⟩
  · exact hci
  · filter_upwards with Q
    exact (hf.comp (continuous_id.prodMk continuous_const)).continuousAt
private theorem smooth_space {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 fun x : ℝ × Cfg N => f x.1 x.2) (t : ℝ) :
    ContDiff ℝ 1 (f t) := by
  have hg : ContDiff ℝ 1 (fun Q : Cfg N => (t, Q)) := by fun_prop
  exact hf.comp hg
private theorem smooth_time {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 fun x : ℝ × Cfg N => f x.1 x.2) (Q : Cfg N) :
    ContDiff ℝ 1 (fun t => f t Q) := by
  have hg : ContDiff ℝ 1 (fun t : ℝ => (t, Q)) := by fun_prop
  exact hf.comp hg
private theorem time_deriv_continuous {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 fun x : ℝ × Cfg N => f x.1 x.2) :
    Continuous fun x : ℝ × Cfg N => deriv (fun s => f s x.2) x.1 := by
  let g : ℝ × Cfg N → ℝ := fun x => f x.1 x.2
  have hg : ContDiff ℝ 1 g := hf
  have he : (fun x : ℝ × Cfg N => deriv (fun s => f s x.2) x.1) =
      fun x => fderiv ℝ g x (1, 0) := by
    funext x
    have hi := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) x.2 x.1)
    have hd := ((hg.differentiable one_ne_zero x).hasFDerivAt.comp x.1 hi).fderiv
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd
  rw [he]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
private theorem Fi_continuous : Continuous S.Fi := by
  have hf : Continuous S.F := by
    have hc : Continuous (fun t i j => S.F t i j) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact continuous_iff_continuousAt.mpr fun t =>
        (S.F_deriv t i j).continuousAt
    exact hc
  have he : S.Fi = fun t => (S.F t).adjugate := by
    funext t
    calc
      S.Fi t = S.Fi t * (S.F t * (S.F t).adjugate) := by
        rw [Matrix.mul_adjugate, S.F_det, one_smul, mul_one]
      _ = (S.F t).adjugate := by
        rw [← mul_assoc, (S.F_inv t).1, one_mul]
  rw [he]
  exact hf.matrix_adjugate
private theorem dir_continuous (i : Fin N × Fin 3) :
    Continuous fun t => dirX (S.Fi t) i := by
  apply cfg_continuous
  intro j
  change Continuous fun t => if j.1 = i.1 then S.Fi t j.2 i.2 else 0
  by_cases he : j.1 = i.1
  · simp only [if_pos he]
    have hc : Continuous (fun t a b => S.Fi t a b) := S.Fi_continuous
    exact (continuous_apply i.2).comp ((continuous_apply j.2).comp hc)
  · simp only [if_neg he]
    exact continuous_const
private theorem grad_continuous {f : ℝ → Cfg N → ℝ}
    (hf : ContDiff ℝ 1 fun x : ℝ × Cfg N => f x.1 x.2) :
    Continuous fun x : ℝ × Cfg N => gradX (S.Fi x.1) (f x.1) x.2 := by
  let g : ℝ × Cfg N → ℝ := fun x => f x.1 x.2
  have hg : ContDiff ℝ 1 g := hf
  apply cfg_continuous
  intro i
  change Continuous fun x : ℝ × Cfg N =>
    fderiv ℝ (f x.1) x.2 (dirX (S.Fi x.1) i)
  have he : (fun x : ℝ × Cfg N =>
      fderiv ℝ (f x.1) x.2 (dirX (S.Fi x.1) i)) =
      fun x => fderiv ℝ g x (0, dirX (S.Fi x.1) i) := by
    funext x
    have hi := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x.2)
    have hd := ((hg.differentiable one_ne_zero x).hasFDerivAt.comp x.2 hi).fderiv
    exact congrArg (fun L : Cfg N →L[ℝ] ℝ => L (dirX (S.Fi x.1) i)) hd
  rw [he]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const.prodMk ((S.dir_continuous i).comp continuous_fst))
private theorem phi_smooth :
    ContDiff ℝ 1 fun x : ℝ × Cfg N => S.Phi x.1 x.2 := by
  unfold Phi
  exact (contDiff_const.mul
    (S.Psi_smooth.log (fun x => (S.Psi_pos x.1 x.2).ne'))).add S.U_smooth
private theorem gradPhi_cont :
    Continuous fun x : ℝ × Cfg N => S.gradPhi x.1 x.2 :=
  S.grad_continuous S.phi_smooth
private theorem gradU_cont :
    Continuous fun x : ℝ × Cfg N => S.gradU x.1 x.2 :=
  S.grad_continuous S.U_smooth
private theorem mulC_cont {v : ℝ → Cfg N → Cfg N}
    (hv : Continuous fun x : ℝ × Cfg N => v x.1 x.2) :
    Continuous fun x : ℝ × Cfg N => mulC (S.Mob x.1 x.2) (v x.1 x.2) := by
  apply cfg_continuous
  intro i
  change Continuous fun x : ℝ × Cfg N =>
    ∑ j, S.Mob x.1 x.2 i j * v x.1 x.2 j
  apply continuous_finsetSum
  intro j _
  have hm : Continuous (fun x : ℝ × Cfg N => fun a b => S.Mob x.1 x.2 a b) :=
    S.Mob_cont
  exact ((continuous_apply j).comp ((continuous_apply i).comp hm)).mul
    ((cfgProj j).continuous.comp hv)
private theorem div_cont (A : M3) {w : Cfg N → Cfg N} (hw : ContDiff ℝ 1 w) :
    Continuous fun Q => divX A w Q := by
  unfold divX
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ 1 (fun Q => w Q i) :=
    (cfgProj i).contDiff.comp hw
  exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const
private theorem slice_cont {X : Type*} [TopologicalSpace X]
    {f : ℝ → Cfg N → X}
    (hf : Continuous fun x : ℝ × Cfg N => f x.1 x.2) (t : ℝ) :
    Continuous (f t) :=
  hf.comp (show Continuous (fun Q : Cfg N => (t, Q)) from
    continuous_const.prodMk continuous_id)
private theorem mob_nonneg (t : ℝ) (Q v : Cfg N) :
    0 ≤ ⟪v, mulC (S.Mob t Q) v⟫ := by
  have hp := (S.Mob_psd t Q).dotProduct_mulVec_nonneg
    (fun i => v i)
  rw [cfg_inner]
  simpa [mulC, Matrix.mulVec, dotProduct] using hp
private theorem mob_symm (t : ℝ) (Q v w : Cfg N) :
    ⟪mulC (S.Mob t Q) v, w⟫ = ⟪v, mulC (S.Mob t Q) w⟫ := by
  have ha : (S.Mob t Q)ᴴ = S.Mob t Q := (S.Mob_psd t Q).isHermitian
  have hs : ∀ i j, S.Mob t Q j i = S.Mob t Q i j := by
    intro i j
    simpa using congrArg (fun A => A i j) ha
  rw [cfg_inner, cfg_inner]
  simp only [mulC, WithLp.ofLp_toLp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  ring
private theorem entropy_cont (hs : S.IsSoft) : Continuous S.entropyProd := by
  unfold entropyProd
  apply S.integral_continuous hs
  exact S.Psi_smooth.continuous.mul
    (S.gradPhi_cont.inner (S.mulC_cont S.gradPhi_cont))
private theorem force_cont (hs : S.IsSoft) : Continuous S.forceSq := by
  unfold forceSq
  apply S.integral_continuous hs
  exact S.Psi_smooth.continuous.mul
    (S.gradU_cont.inner (S.mulC_cont S.gradU_cont))
private theorem entropy_nonneg (t : ℝ) : 0 ≤ S.entropyProd t := by
  unfold entropyProd
  apply integral_nonneg
  intro Q
  exact mul_nonneg (S.Psi_pos t Q).le (S.mob_nonneg t Q _)
private theorem viscosity_nonneg {D : ℝ} (hs : S.IsSoft)
    (hD : HasLongTimeAverage S.entropyProd D) : 0 ≤ S.toViscosity D := by
  have hd : 0 ≤ D := average_mono (average_const 0) hD
    (fun T => continuous_const.intervalIntegrable 0 T)
    (fun T => (S.entropy_cont hs).intervalIntegrable 0 T) S.entropy_nonneg
  exact div_nonneg hd S.viscosity_den_pos.le
private theorem power_soft (hs : S.IsSoft) (t : ℝ) :
    S.thermalPower t =
      (∫ Q in S.dom t, S.Psi t Q * deriv (fun s => S.U s Q) t) +
      ∫ Q in S.dom t, S.Psi t Q * ⟪S.cE t Q, S.gradPhi t Q⟫ := by
  simp [thermalPower, hs.2 t]
private theorem power_cont (hs : S.IsSoft) : Continuous S.thermalPower := by
  rw [show S.thermalPower = _ from funext (S.power_soft hs)]
  apply Continuous.add
  · apply S.integral_continuous hs
    exact S.Psi_smooth.continuous.mul (time_deriv_continuous S.U_smooth)
  · apply S.integral_continuous hs
    exact S.Psi_smooth.continuous.mul (S.cE_cont.inner S.gradPhi_cont)
private theorem power_average (h : S.IsSmoluchowski) (hs : S.IsSoft) {D : ℝ}
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D) :
    HasLongTimeAverage S.thermalPower D :=
  average_balance (S.thm1_i_freeEnergy h) hF hD (S.power_cont hs) (S.entropy_cont hs)
private theorem weighted_upper (t : ℝ) {f : Cfg N → ℝ} {C : ℝ}
    (hf : Continuous f) (hb : ∀ Q, f Q ≤ C) :
    (∫ Q in S.dom t, S.Psi t Q * f Q) ≤ C := by
  have hp := (smooth_space S.Psi_smooth t).continuous
  calc
    _ ≤ ∫ Q in S.dom t, S.Psi t Q * C := by
      apply integral_mono (S.dom_integrable t (hp.mul hf))
        (S.dom_integrable t (hp.mul continuous_const))
      intro Q
      exact mul_le_mul_of_nonneg_left (hb Q) (S.Psi_pos t Q).le
    _ = C := by rw [integral_mul_const, S.mass, one_mul]
private def work (t : ℝ) (Q : Cfg N) : ℝ :=
  deriv (fun s => S.U s Q) t + ⟪S.cE t Q, S.gradU t Q⟫
private theorem work_cont :
    Continuous fun x : ℝ × Cfg N => S.work x.1 x.2 :=
  (time_deriv_continuous S.U_smooth).add (S.cE_cont.inner S.gradU_cont)
private theorem power_split_soft (hs : S.IsSoft) (t : ℝ) :
    S.thermalPower t = (∫ Q in S.dom t, S.Psi t Q * S.work t Q)
      - S.kT * ∫ Q in S.dom t, S.Psi t Q * divX (S.Fi t) (S.cE t) Q := by
  rw [S.thm1_ii_split, hs.2 t]
  simp [work]
/-- Eq. (2.4): the ceiling of order `Pe⁻¹` for soft particles with an arbitrary drift. `CU` and `CH` bound
`|∂ₜU + (C:E)·∇U|/|E|` and `|∇·(C:E)|/|E|`. -/
theorem thm1_ii_soft_general (h : S.IsSmoluchowski) (hs : S.IsSoft) {D CU CH : ℝ}
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hCU : ∀ t Q, |deriv (fun t' => S.U t' Q) t + ⟪S.cE t Q, S.gradU t Q⟫| ≤ CU * normF S.E)
    (hCH : ∀ t Q, |divX (S.Fi t) (S.cE t) Q| ≤ CH * normF S.E) :
    0 ≤ S.toViscosity D ∧ S.toViscosity D ≤ (CU + S.kT * CH) / (2 * S.V * normF S.E) := by
  refine ⟨S.viscosity_nonneg hs hD, ?_⟩
  have hb : ∀ t, S.thermalPower t ≤ (CU + S.kT * CH) * normF S.E := by
    intro t
    rw [S.power_split_soft hs]
    have hu := S.weighted_upper t (slice_cont S.work_cont t)
      (C := CU * normF S.E) (fun Q => (le_abs_self _).trans (hCU t Q))
    have hc := S.weighted_upper t
      (f := fun Q => -divX (S.Fi t) (S.cE t) Q) (C := CH * normF S.E)
      (div_cont (S.Fi t) (S.cE_smooth t)).neg
      (fun Q => (neg_le_abs _).trans (hCH t Q))
    simp only [mul_neg, integral_neg] at hc
    have hm := mul_le_mul_of_nonneg_left hc S.kT_pos.le
    linarith
  have hd := average_mono (S.power_average h hs hF hD)
    (average_const ((CU + S.kT * CH) * normF S.E))
    (fun T => (S.power_cont hs).intervalIntegrable 0 T)
    (fun T => continuous_const.intervalIntegrable 0 T) hb
  apply (S.viscosity_mono hd).trans
  have hn : 0 < normF S.E := Real.sqrt_pos.2 S.L_strain
  have he : frob S.E S.E = normF S.E ^ 2 :=
    (Real.sq_sqrt S.L_strain.le).symm
  unfold toViscosity
  rw [he]
  have hv := S.volume_pos
  exact le_of_eq (by field_simp)
/-- The same ceiling written with the Péclet number `Pe = 6π μ₀ ā³ γ/(k_BT)` of simple shear, where
`|E| = γ/√2`. -/
theorem thm1_ii_peclet_form {C V kT μ ab γ : ℝ} (hV : 0 < V) (hkT : 0 < kT) (hμ : 0 < μ) (hab : 0 < ab)
    (hγ : 0 < γ) :
    normF (symPart (γ • outer (basisVec 0) (basisVec 1))) = γ / Real.sqrt 2 ∧
    C / (2 * V * (γ / Real.sqrt 2)) =
      3 * Real.sqrt 2 * Real.pi * μ * ab ^ 3 * C / (V * kT) * (6 * Real.pi * μ * ab ^ 3 * γ / kT)⁻¹ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · have he :
        frob (symPart (γ • outer (basisVec 0) (basisVec 1)))
          (symPart (γ • outer (basisVec 0) (basisVec 1))) = γ ^ 2 / 2 := by
      norm_num [frob, symPart, outer, basisVec, Function.swap,
        Fin.sum_univ_three]
      <;> ring!
    unfold normF
    rw [he, Real.sqrt_div (sq_nonneg γ), Real.sqrt_sq hγ.le]
  · have hp := Real.pi_pos
    field_simp
    <;> ring
private def mixed (t : ℝ) (Q : Cfg N) : ℝ :=
  ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫
private theorem mixed_cont :
    Continuous fun x : ℝ × Cfg N => S.mixed x.1 x.2 :=
  S.gradPhi_cont.inner (S.mulC_cont S.gradU_cont)
private theorem meanU_integrand_deriv (t : ℝ) (Q : Cfg N) :
    deriv (fun s => S.Psi s Q * S.U s Q) t =
      deriv (fun s => S.Psi s Q) t * S.U t Q +
        S.Psi t Q * deriv (fun s => S.U s Q) t := by
  exact deriv_mul ((smooth_time S.Psi_smooth Q).differentiable one_ne_zero t)
    ((smooth_time S.U_smooth Q).differentiable one_ne_zero t)
private theorem flux_gradU (t : ℝ) (Q : Cfg N) :
    ⟪S.flux t Q, gradX (S.Fi t) (S.U t) Q⟫ =
      S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫ - S.Psi t Q * S.mixed t Q := by
  change ⟪S.Psi t Q • (S.cE t Q - mulC (S.Mob t Q) (S.gradPhi t Q)),
    S.gradU t Q⟫ = _
  rw [real_inner_smul_left, inner_sub_left, S.mob_symm]
  unfold mixed
  ring
/-- The rate of change of the potential energy: `∫ Ψ (∂ₜU + (C:E)·∇U) - ∫ Ψ ∇Φ · M ∇U`, for soft
particles. -/
theorem thm1_ii_meanU (h : S.IsSmoluchowski) (hs : S.IsSoft) (t : ℝ) :
    HasDerivAt S.meanU
      ((∫ Q in S.dom t, S.Psi t Q * (deriv (fun t' => S.U t' Q) t + ⟪S.cE t Q, S.gradU t Q⟫))
        - ∫ Q in S.dom t, S.Psi t Q * ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫) t := by
  have hr := S.reynolds (fun s Q => S.Psi s Q * S.U s Q)
    (S.Psi_smooth.mul S.U_smooth)
    (by
      intro s m Q
      exact congrArg₂ (fun a b : ℝ => a * b) (S.Psi_per s m Q) (S.U_per s m Q)) t
  rw [hs.2 t, integral_zero_measure, sub_zero] at hr
  have hw := h t (S.U t) (smooth_space S.U_smooth t) (S.U_per t)
  rw [hs.2 t, integral_zero_measure, add_zero] at hw
  have hp := (smooth_space S.Psi_smooth t).continuous
  have hu := (smooth_space S.U_smooth t).continuous
  have hdp : Continuous (fun Q => deriv (fun s => S.Psi s Q) t) :=
    slice_cont (f := fun t Q => deriv (fun s => S.Psi s Q) t)
      (time_deriv_continuous S.Psi_smooth) t
  have hdu : Continuous (fun Q => deriv (fun s => S.U s Q) t) :=
    slice_cont (f := fun t Q => deriv (fun s => S.U s Q) t)
      (time_deriv_continuous S.U_smooth) t
  have hcu : Continuous (fun Q => ⟪S.cE t Q, S.gradU t Q⟫) :=
    (S.cE_smooth t).continuous.inner (slice_cont S.gradU_cont t)
  have hi₁ : Integrable (fun Q => deriv (fun s => S.Psi s Q) t * S.U t Q)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hdp.mul hu)
  have hi₂ : Integrable (fun Q => S.Psi t Q * deriv (fun s => S.U s Q) t)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hp.mul hdu)
  have hi₃ : Integrable (fun Q => S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hp.mul hcu)
  have hi₄ : Integrable (fun Q => S.Psi t Q * S.mixed t Q)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hp.mul (slice_cont S.mixed_cont t))
  have he₁ : (fun Q => deriv (fun s => S.Psi s Q * S.U s Q) t) =
      fun Q => deriv (fun s => S.Psi s Q) t * S.U t Q +
        S.Psi t Q * deriv (fun s => S.U s Q) t :=
    funext (S.meanU_integrand_deriv t)
  have he₂ : (fun Q => ⟪S.flux t Q, gradX (S.Fi t) (S.U t) Q⟫) =
      fun Q => S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫ - S.Psi t Q * S.mixed t Q :=
    funext (S.flux_gradU t)
  rw [he₁, integral_add hi₁ hi₂, hw, he₂, integral_sub hi₃ hi₄] at hr
  have he₃ : (fun Q => S.Psi t Q *
      (deriv (fun s => S.U s Q) t + ⟪S.cE t Q, S.gradU t Q⟫)) =
      fun Q => S.Psi t Q * deriv (fun s => S.U s Q) t +
        S.Psi t Q * ⟪S.cE t Q, S.gradU t Q⟫ := by
    funext Q
    exact mul_add _ _ _
  rw [he₃, integral_add hi₂ hi₃]
  unfold mixed at hr
  unfold meanU
  convert hr using 1
  <;> ring
private def correctedPower (t : ℝ) : ℝ :=
  (∫ Q in S.dom t, S.Psi t Q * S.mixed t Q) -
    S.kT * ∫ Q in S.dom t, S.Psi t Q * divX (S.Fi t) (S.cE t) Q
private theorem corrected_deriv (h : S.IsSmoluchowski) (hs : S.IsSoft) (t : ℝ) :
    HasDerivAt (fun s => S.freeEnergy s - S.meanU s)
      (S.correctedPower t - S.entropyProd t) t := by
  have hd := (S.thm1_i_freeEnergy h t).sub (S.thm1_ii_meanU h hs t)
  rw [S.power_split_soft hs] at hd
  unfold correctedPower mixed work at *
  convert hd using 1
  <;> ring
private theorem corrected_average (h : S.IsSmoluchowski) (hs : S.IsSoft) {D : ℝ}
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hU : Tendsto (fun T => T⁻¹ * (S.meanU T - S.meanU 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hc : Continuous S.correctedPower) :
    HasLongTimeAverage S.correctedPower D := by
  apply average_balance (S.corrected_deriv h hs) _ hD hc (S.entropy_cont hs)
  have ht := hF.sub hU
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with T
  ring
private theorem mixed_upper (t : ℝ) (Q : Cfg N) :
    2 * S.mixed t Q ≤
      ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradPhi t Q)⟫ +
      ⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫ := by
  let v := S.gradPhi t Q
  let w := S.gradU t Q
  have hp := S.mob_nonneg t Q (v - w)
  have he : mulC (S.Mob t Q) (v - w) =
      mulC (S.Mob t Q) v - mulC (S.Mob t Q) w := by
    ext i
    simp [mulC, mul_sub, Finset.sum_sub_distrib]
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right] at hp
  have hsym : ⟪w, mulC (S.Mob t Q) v⟫ = ⟪v, mulC (S.Mob t Q) w⟫ := by
    rw [real_inner_comm, S.mob_symm]
  rw [hsym] at hp
  change 2 * ⟪v, mulC (S.Mob t Q) w⟫ ≤
    ⟪v, mulC (S.Mob t Q) v⟫ + ⟪w, mulC (S.Mob t Q) w⟫
  linarith
private theorem corrected_div_zero (hdiv : ∀ t Q, divX (S.Fi t) (S.cE t) Q = 0) :
    S.correctedPower = fun t => ∫ Q in S.dom t, S.Psi t Q * S.mixed t Q := by
  funext t
  simp [correctedPower, hdiv]
private theorem corrected_upper (hdiv : ∀ t Q, divX (S.Fi t) (S.cE t) Q = 0)
    (t : ℝ) : 2 * S.correctedPower t ≤ S.entropyProd t + S.forceSq t := by
  rw [S.corrected_div_zero hdiv]
  have hp := (smooth_space S.Psi_smooth t).continuous
  have hv := slice_cont S.gradPhi_cont t
  have hw := slice_cont S.gradU_cont t
  have hmv := slice_cont (f := fun t Q => mulC (S.Mob t Q) (S.gradPhi t Q))
    (S.mulC_cont S.gradPhi_cont) t
  have hmw := slice_cont (f := fun t Q => mulC (S.Mob t Q) (S.gradU t Q))
    (S.mulC_cont S.gradU_cont) t
  have hi₁ : Integrable (fun Q => S.Psi t Q *
      ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradPhi t Q)⟫)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hp.mul (hv.inner hmv))
  have hi₂ : Integrable (fun Q => S.Psi t Q *
      ⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hp.mul (hw.inner hmw))
  have hi₃ : Integrable (fun Q => S.Psi t Q * S.mixed t Q)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t (hp.mul (slice_cont S.mixed_cont t))
  unfold entropyProd forceSq
  rw [← integral_const_mul, ← integral_add hi₁ hi₂]
  apply integral_mono (hi₃.const_mul 2) (hi₁.add hi₂)
  intro Q
  change 2 * (S.Psi t Q * S.mixed t Q) ≤
    S.Psi t Q * ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradPhi t Q)⟫ +
    S.Psi t Q * ⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫
  have hm := mul_le_mul_of_nonneg_left (S.mixed_upper t Q) (S.Psi_pos t Q).le
  linarith
/-- The ceiling of order `Pe⁻²` for soft particles with divergence-free drift and `U ∈ C¹`:
`Δμ_therm ≤ ⟨∇U · M ∇U⟩_Ψ / (2V|E|²)`. -/
theorem thm1_ii_soft_square (h : S.IsSmoluchowski) (hs : S.IsSoft) {D K : ℝ}
    (hdiv : ∀ t Q, divX (S.Fi t) (S.cE t) Q = 0)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hU : Tendsto (fun T => T⁻¹ * (S.meanU T - S.meanU 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D) (hK : HasLongTimeAverage S.forceSq K) :
    0 ≤ S.toViscosity D ∧ S.toViscosity D ≤ S.toViscosity K := by
  refine ⟨S.viscosity_nonneg hs hD, S.viscosity_mono ?_⟩
  have hc : Continuous S.correctedPower := by
    rw [S.corrected_div_zero hdiv]
    apply S.integral_continuous hs
    exact S.Psi_smooth.continuous.mul S.mixed_cont
  have ha := S.corrected_average h hs hF hU hD hc
  have hd := S.entropy_cont hs
  have hk := S.force_cont hs
  have hb := average_mono (average_mul 2 ha)
    (average_add hD hK (fun T => hd.intervalIntegrable 0 T)
      (fun T => hk.intervalIntegrable 0 T))
    (fun T => (continuous_const.mul hc).intervalIntegrable 0 T)
    (fun T => (hd.add hk).intervalIntegrable 0 T)
    (S.corrected_upper hdiv)
  linarith
private theorem grad_phi_identity (t : ℝ) (Q : Cfg N) :
    S.Psi t Q • S.gradPhi t Q =
      S.kT • gradX (S.Fi t) (S.Psi t) Q + S.Psi t Q • S.gradU t Q := by
  have hp := ((smooth_space S.Psi_smooth t).differentiable one_ne_zero Q).hasFDerivAt
  have hu := ((smooth_space S.U_smooth t).differentiable one_ne_zero Q).hasFDerivAt
  have hn := (S.Psi_pos t Q).ne'
  have hl := (Real.hasDerivAt_log hn).hasFDerivAt.comp Q hp
  have hd := (hl.const_smul S.kT).add hu
  have he : fderiv ℝ (S.Phi t) Q = _ := hd.fderiv
  ext i
  change S.Psi t Q * (fderiv ℝ (S.Phi t) Q (dirX (S.Fi t) i)) =
    S.kT * (fderiv ℝ (S.Psi t) Q (dirX (S.Fi t) i)) +
      S.Psi t Q * (fderiv ℝ (S.U t) Q (dirX (S.Fi t) i))
  rw [he]
  change S.Psi t Q *
    (S.kT * (fderiv ℝ (S.Psi t) Q (dirX (S.Fi t) i) * (S.Psi t Q)⁻¹) +
      fderiv ℝ (S.U t) Q (dirX (S.Fi t) i)) = _
  field_simp
  <;> ring
private theorem div_product (A : M3) {f : Cfg N → ℝ} {w : Cfg N → Cfg N}
    (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w) (Q : Cfg N) :
    divX A (fun R => f R • w R) Q =
      ⟪gradX A f Q, w Q⟫ + f Q * divX A w Q := by
  rw [cfg_inner]
  unfold divX
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ContDiff ℝ 1 (fun R => w R i) :=
    (cfgProj i).contDiff.comp hw
  have hd := ((hf.differentiable one_ne_zero Q).hasFDerivAt.mul
    (hi.differentiable one_ne_zero Q).hasFDerivAt).fderiv
  change fderiv ℝ (fun R => f R * w R i) Q (dirX A i) =
    fderiv ℝ f Q (dirX A i) * w Q i +
      f Q * fderiv ℝ (fun R => w R i) Q (dirX A i)
  refine (congrArg (fun L : Cfg N →L[ℝ] ℝ => L (dirX A i)) hd).trans ?_
  change f Q * fderiv ℝ (fun R => w R i) Q (dirX A i) +
    w Q i * fderiv ℝ f Q (dirX A i) = _
  ring
private theorem grad_periodic (A : M3) {f : Cfg N → ℝ}
    (hf : ContDiff ℝ 1 f) (hp : IsBoxPer S.Lb f) :
    IsBoxPer S.Lb (gradX A f) := by
  intro m Q
  let d : Cfg N := WithLp.toLp 2 fun i => (m i : ℝ) * S.Lb i.2
  have he : (fun R => f (R + d)) = f := funext (hp m)
  have hi := (hasFDerivAt_id (𝕜 := ℝ) Q).add_const d
  have hcomp := ((hf.differentiable one_ne_zero (Q + d)).hasFDerivAt.comp Q hi).fderiv
  have hd : fderiv ℝ f Q = fderiv ℝ f (Q + d) := by
    change fderiv ℝ (fun R => f (R + d)) Q = _ at hcomp
    rw [he] at hcomp
    simpa using hcomp
  change gradX A f (Q + d) = gradX A f Q
  unfold gradX
  rw [hd]
private def mobU (t : ℝ) (Q : Cfg N) : Cfg N :=
  mulC (S.Mob t Q) (S.gradU t Q)
private theorem mobU_per (t : ℝ) : IsBoxPer S.Lb (S.mobU t) := by
  have hg : IsBoxPer S.Lb (S.gradU t) :=
    S.grad_periodic (S.Fi t) (smooth_space S.U_smooth t) (S.U_per t)
  intro m Q
  unfold mobU
  rw [S.Mob_per t m Q, hg m Q]
private def exactDensity (t : ℝ) (Q : Cfg N) : ℝ :=
  ⟪S.gradU t Q, S.mobU t Q⟫ -
    S.kT * divX (S.Fi t) (S.mobU t) Q -
    S.kT * divX (S.Fi t) (S.cE t) Q
private theorem exact_point (t : ℝ) (hmu : ContDiff ℝ 1 (S.mobU t)) (Q : Cfg N) :
    S.Psi t Q * S.exactDensity t Q =
      S.Psi t Q * S.mixed t Q -
        S.kT * divX (S.Fi t) (fun R => S.Psi t R • S.mobU t R) Q -
        S.kT * (S.Psi t Q * divX (S.Fi t) (S.cE t) Q) := by
  have he := congrArg (fun v : Cfg N => ⟪v, S.mobU t Q⟫)
    (S.grad_phi_identity t Q)
  simp only [real_inner_smul_left, inner_add_left] at he
  rw [div_product (S.Fi t) (smooth_space S.Psi_smooth t) hmu]
  unfold exactDensity
  change _ = S.Psi t Q * ⟪S.gradPhi t Q, S.mobU t Q⟫ - _ - _
  rw [he]
  ring
private theorem exact_integral (hs : S.IsSoft)
    (hMU : ∀ t, ContDiff ℝ 1 (S.mobU t)) (t : ℝ) :
    (∫ Q in S.dom t, S.Psi t Q * S.exactDensity t Q) = S.correctedPower t := by
  let w : Cfg N → Cfg N := fun Q => S.Psi t Q • S.mobU t Q
  have hw : ContDiff ℝ 1 w := (smooth_space S.Psi_smooth t).smul (hMU t)
  have hp : IsBoxPer S.Lb w := by
    intro m Q
    unfold w
    rw [S.Psi_per t m Q, S.mobU_per t m Q]
  have hg := S.gauss t w hw hp
  rw [hs.2 t, integral_zero_measure] at hg
  have hi₁ : Integrable (fun Q => S.Psi t Q * S.mixed t Q)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t
      ((smooth_space S.Psi_smooth t).continuous.mul (slice_cont S.mixed_cont t))
  have hi₂ : Integrable (fun Q => S.kT * divX (S.Fi t) w Q)
      (volume.restrict (S.dom t)) :=
    (S.dom_integrable t (div_cont (S.Fi t) hw)).const_mul S.kT
  have hi₃ : Integrable (fun Q => S.kT * (S.Psi t Q * divX (S.Fi t) (S.cE t) Q))
      (volume.restrict (S.dom t)) :=
    (S.dom_integrable t
      ((smooth_space S.Psi_smooth t).continuous.mul
        (div_cont (S.Fi t) (S.cE_smooth t)))).const_mul S.kT
  have hi₁₂ : Integrable
      (fun Q => S.Psi t Q * S.mixed t Q - S.kT * divX (S.Fi t) w Q)
      (volume.restrict (S.dom t)) := hi₁.sub hi₂
  have he : (fun Q => S.Psi t Q * S.exactDensity t Q) =
      fun Q => S.Psi t Q * S.mixed t Q - S.kT * divX (S.Fi t) w Q -
        S.kT * (S.Psi t Q * divX (S.Fi t) (S.cE t) Q) :=
    funext (S.exact_point t (hMU t))
  rw [he, integral_sub hi₁₂ hi₃, integral_sub hi₁ hi₂,
    integral_const_mul, hg, mul_zero, sub_zero, integral_const_mul]
  <;> rfl
/-- Eq. (2.7): the exact identity for `U ∈ C²` and `M ∈ C¹`, with an arbitrary drift, and the ceiling that
does not depend on the density if the drift is divergence free. -/
theorem thm1_ii_exact (h : S.IsSmoluchowski) (hs : S.IsSoft) {D K : ℝ}
    (hMU : ∀ t, ContDiff ℝ 1 fun Q => mulC (S.Mob t Q) (S.gradU t Q))
    (hMUc : Continuous fun tQ : ℝ × Cfg N =>
      divX (S.Fi tQ.1) (fun Q => mulC (S.Mob tQ.1 Q) (S.gradU tQ.1 Q)) tQ.2)
    (hdivc : Continuous fun tQ : ℝ × Cfg N => divX (S.Fi tQ.1) (S.cE tQ.1) tQ.2)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hU : Tendsto (fun T => T⁻¹ * (S.meanU T - S.meanU 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hK : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q *
      (⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫
        - S.kT * divX (S.Fi t) (fun Q' => mulC (S.Mob t Q') (S.gradU t Q')) Q
        - S.kT * divX (S.Fi t) (S.cE t) Q)) K) :
    S.toViscosity D = S.toViscosity K ∧
    ∀ Km : ℝ, (∀ t Q, divX (S.Fi t) (S.cE t) Q = 0) →
      (∀ t Q, ⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫
        - S.kT * divX (S.Fi t) (fun Q' => mulC (S.Mob t Q') (S.gradU t Q')) Q ≤ Km) →
      S.toViscosity D ≤ S.toViscosity Km := by
  have hc : Continuous fun x : ℝ × Cfg N => S.exactDensity x.1 x.2 := by
    exact ((S.gradU_cont.inner (S.mulC_cont S.gradU_cont)).sub
      (continuous_const.mul hMUc)).sub (continuous_const.mul hdivc)
  have he : (fun t => ∫ Q in S.dom t, S.Psi t Q * S.exactDensity t Q) =
      S.correctedPower := funext (S.exact_integral hs hMU)
  have hcc : Continuous S.correctedPower := by
    rw [← he]
    apply S.integral_continuous hs
    exact S.Psi_smooth.continuous.mul hc
  have ha := S.corrected_average h hs hF hU hD hcc
  change HasLongTimeAverage
    (fun t => ∫ Q in S.dom t, S.Psi t Q * S.exactDensity t Q) K at hK
  rw [he] at hK
  have hdk : D = K := tendsto_nhds_unique ha hK
  constructor
  · rw [hdk]
  · intro Km hdiv hb
    apply S.viscosity_mono
    apply average_mono ha (average_const Km)
      (fun T => hcc.intervalIntegrable 0 T)
      (fun T => continuous_const.intervalIntegrable 0 T)
    intro t
    rw [← S.exact_integral hs hMU t]
    apply S.weighted_upper t (slice_cont hc t)
    intro Q
    unfold exactDensity
    rw [hdiv, mul_zero, sub_zero]
    exact hb t Q
private theorem e3_sq (v : E3) :
    ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
private theorem sep_apply (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) (k : Fin 3) :
    S.sep t Q i j m k = ∑ l, S.F t k l * (Q (j, l) - Q (i, l) + (m l : ℝ) * S.Lb l) := rfl
/-- The affine flow moves the separation with the velocity `L r`. -/
private theorem sep_deriv (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) (k : Fin 3) :
    HasDerivAt (fun t' => S.sep t' Q i j m k) (∑ l, S.L k l * S.sep t Q i j m l) t := by
  have hd : HasDerivAt (fun t' => ∑ l, S.F t' k l * (Q (j, l) - Q (i, l) + (m l : ℝ) * S.Lb l))
      (∑ l, (S.L * S.F t) k l * (Q (j, l) - Q (i, l) + (m l : ℝ) * S.Lb l)) t :=
    HasDerivAt.fun_sum fun l _ => (S.F_deriv t k l).mul_const _
  refine hd.congr_deriv ?_
  simp only [sep_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring
/-- The rate of change of the distance, `∂ₜ|r| = r·E r/|r|`. Only the symmetric part of `L` enters. -/
private theorem dist_deriv (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ)
    (h0 : S.sep t Q i j m ≠ 0) :
    HasDerivAt (fun t' => ‖S.sep t' Q i j m‖)
      (quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖) t := by
  have hd := S.sep_deriv t Q i j m
  have hs := (((hd 0).fun_mul (hd 0)).fun_add ((hd 1).fun_mul (hd 1))).fun_add ((hd 2).fun_mul (hd 2))
  have he : ∀ v : E3, ‖v‖ = Real.sqrt (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := fun v => by
    rw [← e3_sq, Real.sqrt_sq (norm_nonneg v)]
  have hn : 0 < ‖S.sep t Q i j m‖ := norm_pos_iff.mpr h0
  have hq : S.sep t Q i j m 0 * S.sep t Q i j m 0 + S.sep t Q i j m 1 * S.sep t Q i j m 1 +
      S.sep t Q i j m 2 * S.sep t Q i j m 2 ≠ 0 := by
    rw [← e3_sq]
    positivity
  have hr := hs.sqrt hq
  rw [← he] at hr
  have hf : (fun t' => ‖S.sep t' Q i j m‖) = fun t' => Real.sqrt
      (S.sep t' Q i j m 0 * S.sep t' Q i j m 0 + S.sep t' Q i j m 1 * S.sep t' Q i j m 1 +
        S.sep t' Q i j m 2 * S.sep t' Q i j m 2) := funext fun t' => he _
  rw [hf]
  refine hr.congr_deriv ?_
  rw [div_eq_div_iff (by positivity) hn.ne']
  simp only [quad, E, symPart, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring
private theorem sep_space (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) (k : Fin 3) :
    HasFDerivAt (fun Q' : Cfg N => S.sep t Q' i j m k)
      (∑ l, S.F t k l • (cfgProj (j, l) - cfgProj (i, l) : Cfg N →L[ℝ] ℝ)) Q := by
  have hd : HasFDerivAt (fun Q' : Cfg N => ∑ l, S.F t k l *
      (cfgProj (j, l) Q' - cfgProj (i, l) Q' + (m l : ℝ) * S.Lb l))
      (∑ l, S.F t k l • (cfgProj (j, l) - cfgProj (i, l) : Cfg N →L[ℝ] ℝ)) Q :=
    HasFDerivAt.fun_sum fun l _ =>
      (((cfgProj (j, l)).hasFDerivAt.sub (cfgProj (i, l)).hasFDerivAt).add_const _).const_mul _
  exact hd
private theorem sep_space_dir (t : ℝ) (i j p : Fin N) (k a : Fin 3) :
    (∑ l, S.F t a l • (cfgProj (j, l) - cfgProj (i, l) : Cfg N →L[ℝ] ℝ)) (dirX (S.Fi t) (p, k)) =
      ((if j = p then 1 else 0) - (if i = p then 1 else 0)) * (if a = k then 1 else 0) := by
  have hm : ∑ l, S.F t a l * S.Fi t l k = if a = k then 1 else 0 := by
    rw [← Matrix.mul_apply, (S.F_inv t).2, Matrix.one_apply]
  have hc : (∑ l, S.F t a l • (cfgProj (j, l) - cfgProj (i, l) : Cfg N →L[ℝ] ℝ)) (dirX (S.Fi t) (p, k)) =
      ∑ l, S.F t a l * ((if j = p then S.Fi t l k else 0) - (if i = p then S.Fi t l k else 0)) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rfl
  rw [hc, ← hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring
private theorem dist_space (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) :
    gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q = WithLp.toLp 2 fun pk =>
      ((if j = pk.1 then 1 else 0) - (if i = pk.1 then 1 else 0)) * (2 * S.sep t Q i j m pk.2) := by
  have hd := S.sep_space t Q i j m
  have hs := (((hd 0).fun_mul (hd 0)).fun_add ((hd 1).fun_mul (hd 1))).fun_add ((hd 2).fun_mul (hd 2))
  have hf : (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) = fun Q' =>
      S.sep t Q' i j m 0 * S.sep t Q' i j m 0 + S.sep t Q' i j m 1 * S.sep t Q' i j m 1 +
        S.sep t Q' i j m 2 * S.sep t Q' i j m 2 := funext fun Q' => e3_sq _
  ext ⟨p, k⟩
  change fderiv ℝ (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q (dirX (S.Fi t) (p, k)) =
    ((if j = p then 1 else 0) - (if i = p then 1 else 0)) * (2 * S.sep t Q i j m k)
  rw [hf, hs.fderiv]
  let D : Fin 3 → ℝ := fun a =>
    (∑ l, S.F t a l • (cfgProj (j, l) - cfgProj (i, l) : Cfg N →L[ℝ] ℝ)) (dirX (S.Fi t) (p, k))
  have hD : ∀ a, D a = ((if j = p then 1 else 0) - (if i = p then 1 else 0)) * (if a = k then 1 else 0) :=
    fun a => S.sep_space_dir t i j p k a
  change (S.sep t Q i j m 0 * D 0 + S.sep t Q i j m 0 * D 0 +
    (S.sep t Q i j m 1 * D 1 + S.sep t Q i j m 1 * D 1)) +
      (S.sep t Q i j m 2 * D 2 + S.sep t Q i j m 2 * D 2) = _
  rw [hD 0, hD 1, hD 2]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp <;> ring
/-- Section 3, Step 2: the normal speed of a contact face `g = |r|² - d² = 0`, `r = r_{ij,m}`, with `g > 0` on the
admissible side. In comoving coordinates the face moves outwards with the speed `∂ₜg/|∇_X g|`. It is the negative of
`v_aff = (L r)·(-r/|r|)/√2`, the speed in the transport theorem of `BrownianState`. -/
theorem thm1_contact_speed (t : ℝ) (Q : Cfg N) {i j : Fin N} (hij : i ≠ j) (m : Fin 3 → ℤ)
    (h0 : S.sep t Q i j m ≠ 0) :
    HasDerivAt (fun t' => ‖S.sep t' Q i j m‖ ^ 2) (2 * ⟪mulV S.L (S.sep t Q i j m), S.sep t Q i j m⟫) t ∧
    ‖gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q‖ = 2 * Real.sqrt 2 * ‖S.sep t Q i j m‖ ∧
    2 * ⟪mulV S.L (S.sep t Q i j m), S.sep t Q i j m⟫ /
        ‖gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q‖ =
      -(⟪mulV S.L (S.sep t Q i j m), -(‖S.sep t Q i j m‖⁻¹ • S.sep t Q i j m)⟫ / Real.sqrt 2) := by
  have hn : 0 < ‖S.sep t Q i j m‖ := norm_pos_iff.mpr h0
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hgrad : ‖gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q‖ =
      2 * Real.sqrt 2 * ‖S.sep t Q i j m‖ := by
    have hsq : ‖gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q‖ ^ 2 =
        (2 * Real.sqrt 2 * ‖S.sep t Q i j m‖) ^ 2 := by
      rw [S.dist_space, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hp : ∀ p : Fin N, ∑ k : Fin 3, ‖((if j = p then (1 : ℝ) else 0) - (if i = p then 1 else 0)) *
          (2 * S.sep t Q i j m k)‖ ^ 2 =
          ((if j = p then 1 else 0) + (if i = p then 1 else 0)) * (4 * ‖S.sep t Q i j m‖ ^ 2) := by
        intro p
        simp only [Real.norm_eq_abs, sq_abs, e3_sq, Fin.sum_univ_three]
        by_cases hj : j = p
        · have hi : ¬ i = p := fun hi => hij (hi.trans hj.symm)
          simp only [if_pos hj, if_neg hi]
          ring
        · by_cases hi : i = p
          · simp only [if_neg hj, if_pos hi]
            ring
          · simp only [if_neg hj, if_neg hi]
            ring
      calc
        _ = ∑ p : Fin N, ((if j = p then (1 : ℝ) else 0) + (if i = p then 1 else 0)) *
            (4 * ‖S.sep t Q i j m‖ ^ 2) := Finset.sum_congr rfl fun p _ => hp p
        _ = 8 * ‖S.sep t Q i j m‖ ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          ring
        _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt two_pos.le]
          ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  refine ⟨?_, hgrad, ?_⟩
  · have hd := S.sep_deriv t Q i j m
    have hs := (((hd 0).fun_mul (hd 0)).fun_add ((hd 1).fun_mul (hd 1))).fun_add ((hd 2).fun_mul (hd 2))
    rw [show (fun t' => ‖S.sep t' Q i j m‖ ^ 2) = fun t' =>
      S.sep t' Q i j m 0 * S.sep t' Q i j m 0 + S.sep t' Q i j m 1 * S.sep t' Q i j m 1 +
        S.sep t' Q i j m 2 * S.sep t' Q i j m 2 from funext fun t' => e3_sq _]
    refine hs.congr_deriv ?_
    simp only [PiLp.inner_apply, Real.inner_apply, mulV, Fin.sum_univ_three]
    ring
  · rw [hgrad, inner_neg_right, real_inner_smul_right]
    field_simp
/-- Two particles at the same point stay together. -/
private theorem sep_zero_always {t : ℝ} {Q : Cfg N} {i j : Fin N} {m : Fin 3 → ℤ}
    (h0 : S.sep t Q i j m = 0) (t' : ℝ) : S.sep t' Q i j m = 0 := by
  have hw : ∀ l, Q (j, l) - Q (i, l) + (m l : ℝ) * S.Lb l = 0 := by
    intro l
    have hk : ∀ k, ∑ p, S.F t k p * (Q (j, p) - Q (i, p) + (m p : ℝ) * S.Lb p) = 0 := by
      intro k
      rw [← sep_apply, h0]
      rfl
    have hi : ∑ k, S.Fi t l k *
        ∑ p, S.F t k p * (Q (j, p) - Q (i, p) + (m p : ℝ) * S.Lb p) = 0 := by
      simp [hk]
    have hm : ∀ p, ∑ k, S.Fi t l k * S.F t k p = if l = p then 1 else 0 := by
      intro p
      rw [← Matrix.mul_apply, (S.F_inv t).1, Matrix.one_apply]
    have hc : ∑ k, S.Fi t l k * ∑ p, S.F t k p * (Q (j, p) - Q (i, p) + (m p : ℝ) * S.Lb p) =
        ∑ p, (∑ k, S.Fi t l k * S.F t k p) * (Q (j, p) - Q (i, p) + (m p : ℝ) * S.Lb p) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hc] at hi
    simpa [hm] using hi
  ext k
  rw [sep_apply]
  simp [hw]
/-- One term of the lattice sum, by the chain rule. -/
private theorem pair_term_deriv {u du : ℝ → ℝ} (hu : ∀ r > 0, HasDerivAt u (du r) r)
    (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) :
    HasDerivAt (fun t' => if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖)
      (if i = j ∧ m = 0 then 0 else
        quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖) t := by
  by_cases he : i = j ∧ m = 0
  · simp only [if_pos he]
    exact hasDerivAt_const t 0
  simp only [if_neg he]
  by_cases h0 : S.sep t Q i j m = 0
  · simp only [S.sep_zero_always h0, norm_zero, div_zero, zero_mul]
    exact hasDerivAt_const t (u 0)
  · have hc := (hu _ (norm_pos_iff.mpr h0)).comp t (S.dist_deriv t Q i j m h0)
    exact hc.congr_deriv (mul_comm _ _)
/-- `∂ₜU = ½ ∑' (r·E r/|r|) u'(|r|)`, if every lattice sum has the sum of the derivatives as its derivative. -/
private theorem pair_rate {u du : ℝ → ℝ} (hu : S.IsPairPotential u du) (t : ℝ) (Q : Cfg N)
    (hT : ∀ i j, HasDerivAt
      (fun t' => ∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖)
      (∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else
        quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖) t) :
    deriv (fun t' => S.U t' Q) t = 1 / 2 * ∑ i, ∑ j, ∑' m : Fin 3 → ℤ,
      if i = j ∧ m = 0 then 0 else
        quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖ := by
  rw [show (fun t' => S.U t' Q) = fun t' => 1 / 2 * ∑ i, ∑ j, ∑' m : Fin 3 → ℤ,
    if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖ from funext fun t' => hu.formula t' Q]
  exact ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hT i j).const_mul (1 / 2)).deriv
private theorem quad_term_bound {nE : ℝ}
    (hnE : ∀ v : E3, |quad S.E v| ≤ nE * ‖v‖ ^ 2)
    (v : E3) (a : ℝ) :
    |quad S.E v / ‖v‖ * a| ≤ nE * |‖v‖ * a| := by
  by_cases hv : ‖v‖ = 0
  · simp [hv]
  have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  rw [abs_mul, abs_div, abs_of_pos hp, abs_mul, abs_of_pos hp]
  calc
    _ ≤ (nE * ‖v‖ ^ 2 / ‖v‖) * |a| :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hnE v) hp.le) (abs_nonneg _)
    _ = _ := by field_simp
private theorem tsum_abs_bound {ι : Type*} {a b : ι → ℝ}
    (hb : Summable b) (hab : ∀ i, |a i| ≤ b i) :
    |∑' i, a i| ≤ ∑' i, b i := by
  have ha : Summable a := Summable.of_norm_bounded hb
    (fun i => by simpa only [Real.norm_eq_abs] using hab i)
  have hu := ha.tsum_le_tsum (fun i => (le_abs_self _).trans (hab i)) hb
  have hl := ha.neg.tsum_le_tsum (fun i => (neg_le_abs _).trans (hab i)) hb
  rw [tsum_neg] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩
private theorem pair_deriv_bound {u du : ℝ → ℝ} {nE : ℝ}
    (hu : S.IsPairPotential u du)
    (hnE : ∀ v : E3, |quad S.E v| ≤ nE * ‖v‖ ^ 2)
    (t : ℝ) (Q : Cfg N)
    (hT : ∀ i j, HasDerivAt
      (fun t' => ∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖)
      (∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else
        quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖) t) :
    |deriv (fun s => S.U s Q) t| ≤ nE * S.virial du t Q := by
  rw [S.pair_rate hu t Q hT, virial, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  rw [mul_left_comm nE]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← tsum_mul_left]
  apply tsum_abs_bound ((hu.summable t Q i j).mul_left nE)
  intro m
  by_cases he : i = j ∧ m = 0
  · simp [he]
  · simp only [if_neg he]
    exact S.quad_term_bound hnE _ _
private theorem power_no_drift (hs : S.IsSoft) (hc : ∀ t Q, S.cE t Q = 0)
    (t : ℝ) :
    S.thermalPower t =
      ∫ Q in S.dom t, S.Psi t Q * deriv (fun s => S.U s Q) t := by
  rw [S.power_soft hs]
  simp [hc]
private theorem power_bound_by_integral (hs : S.IsSoft) (hc : ∀ t Q, S.cE t Q = 0)
    (t : ℝ) {g : Cfg N → ℝ} {c : ℝ}
    (hi : IntegrableOn (fun Q => S.Psi t Q * g Q) (S.dom t) volume)
    (hb : ∀ Q, |deriv (fun s => S.U s Q) t| ≤ c * g Q) :
    |S.thermalPower t| ≤ c * ∫ Q in S.dom t, S.Psi t Q * g Q := by
  have hd : Continuous (fun Q => deriv (fun s => S.U s Q) t) :=
    slice_cont (f := fun t Q => deriv (fun s => S.U s Q) t)
      (time_deriv_continuous S.U_smooth) t
  have hdi : Integrable (fun Q => S.Psi t Q * deriv (fun s => S.U s Q) t)
      (volume.restrict (S.dom t)) :=
    S.dom_integrable t ((smooth_space S.Psi_smooth t).continuous.mul hd)
  rw [S.power_no_drift hs hc, ← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono hdi.abs (hi.const_mul c)
  intro Q
  change |S.Psi t Q * deriv (fun s => S.U s Q) t| ≤ c * (S.Psi t Q * g Q)
  rw [abs_mul, abs_of_pos (S.Psi_pos t Q)]
  calc
    _ ≤ S.Psi t Q * (c * g Q) :=
      mul_le_mul_of_nonneg_left (hb Q) (S.Psi_pos t Q).le
    _ = _ := by ring
private theorem power_average_bound (h : S.IsSmoluchowski) (hs : S.IsSoft)
    {D A c : ℝ} {g : ℝ → ℝ}
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hg : HasLongTimeAverage g A)
    (hi : ∀ T, IntervalIntegrable g volume 0 T)
    (hb : ∀ t, |S.thermalPower t| ≤ c * g t) :
    D ≤ c * A := by
  exact average_mono (S.power_average h hs hF hD) (average_mul c hg)
    (fun T => (S.power_cont hs).intervalIntegrable 0 T)
    (fun T => (hi T).const_mul c)
    (fun t => (le_abs_self _).trans (hb t))
/-- Eq. (2.5): pair potentials without hydrodynamic drift, for every imposed flow. The stress power is at
every instant at most `‖E‖_op` times the mean virial, and on average this bounds the thermal part. The lattice
sum may be differentiated term by term (`hu'`). -/
theorem thm1_ii_virial (h : S.IsSmoluchowski) (hs : S.IsSoft) (hc : ∀ t Q, S.cE t Q = 0)
    {u du : ℝ → ℝ} {nE D Vir : ℝ} (hu : S.IsPairPotential u du) (hu' : S.IsTermwise u)
    (hnE : ∀ v : E3, |quad S.E v| ≤ nE * ‖v‖ ^ 2)
    (hvi : ∀ t, IntegrableOn (fun Q => S.Psi t Q * S.virial du t Q) (S.dom t) volume)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hVir : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q) Vir)
    (iVir : ∀ T, IntervalIntegrable (fun t => ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q) volume 0 T) :
    (∀ t, |S.thermalPower t| ≤ nE * ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q) ∧
    0 ≤ S.toViscosity D ∧ S.toViscosity D ≤ nE / (2 * S.V * frob S.E S.E) * Vir := by
  have hb : ∀ t, |S.thermalPower t| ≤
      nE * ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q := by
    intro t
    refine S.power_bound_by_integral hs hc t (hvi t) fun Q => S.pair_deriv_bound hu hnE t Q fun i j => ?_
    refine (hu' t Q i j).congr_deriv (tsum_congr fun m => ?_)
    exact (S.pair_term_deriv hu.hasDeriv t Q i j m).deriv
  refine ⟨hb, S.viscosity_nonneg hs hD, ?_⟩
  have hd := S.power_average_bound h hs hF hD hVir iVir hb
  apply (S.viscosity_mono hd).trans
  unfold toViscosity
  exact le_of_eq (by ring)
private theorem shear_frob {γ : ℝ}
    (hL : S.L = γ • outer (basisVec 0) (basisVec 1)) :
    2 * frob S.E S.E = γ ^ 2 := by
  unfold E
  rw [hL]
  norm_num [frob, symPart, outer, basisVec, Function.swap,
    Fin.sum_univ_three]
  <;> ring!
private theorem e3_norm_sq (v : E3) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  <;> ring!
private theorem shear_quad {γ : ℝ} (hγ : 0 < γ)
    (hL : S.L = γ • outer (basisVec 0) (basisVec 1)) (v : E3) :
    |quad S.E v| ≤ γ / 2 * ‖v‖ ^ 2 := by
  have he : quad S.E v = γ * (v 0 * v 1) := by
    unfold E
    rw [hL]
    norm_num [quad, symPart, outer, basisVec, Function.swap,
      Fin.sum_univ_three]
    <;> ring!
  rw [he, abs_mul, abs_of_pos hγ, e3_norm_sq]
  have hb : |v 0 * v 1| ≤ ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 2)]
    · nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 2)]
  apply (mul_le_mul_of_nonneg_left hb hγ.le).trans
  exact le_of_eq (by ring)
private theorem sep_continuous (t : ℝ) (i j : Fin N) (m : Fin 3 → ℤ) :
    Continuous fun Q => S.sep t Q i j m := by
  apply euclid_continuous
  intro k
  change Continuous fun Q : Cfg N => ∑ l, S.F t k l *
    (Q (j, l) - Q (i, l) + (m l : ℝ) * S.Lb l)
  apply continuous_finsetSum
  intro l _
  exact continuous_const.mul
    (((cfgProj (j, l)).continuous.sub
      (cfgProj (i, l)).continuous).add continuous_const)
private theorem sep_neg (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) :
    S.sep t Q j i (-m) = -S.sep t Q i j m := by
  ext k
  change (∑ l, S.F t k l * (Q (i, l) - Q (j, l) + ((-m) l : ℝ) * S.Lb l)) =
    -(∑ l, S.F t k l * (Q (j, l) - Q (i, l) + (m l : ℝ) * S.Lb l))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Pi.neg_apply, Int.cast_neg]
  ring
private theorem sep_self_zero (t : ℝ) (Q : Cfg N) (i : Fin N) :
    S.sep t Q i i 0 = 0 := by
  ext k
  simp [sep, mulV]
private theorem sep_shear_component {γ : ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) (k : Fin 3) :
    S.sep t Q i j m k =
      Q (j, k) - Q (i, k) + (m k : ℝ) * S.Lb k +
        (if k = 0 then γ * t *
          (Q (j, 1) - Q (i, 1) + (m 1 : ℝ) * S.Lb 1) else 0) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [sep, mulV, hFt, outer, basisVec,
      Fin.sum_univ_three, Matrix.one_apply] <;> ring!
private theorem e3_component_bound (v : E3) (k : Fin 3) :
    |v k| ≤ ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg v)).mp
  rw [sq_abs, e3_norm_sq]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
private theorem int_shift_unique {r L x : ℝ} {m n : ℤ}
    (hL : 2 * r < L) (hr : 0 < r)
    (hm : |x + (m : ℝ) * L| ≤ r) (hn : |x + (n : ℝ) * L| ≤ r) :
    m = n := by
  obtain ⟨hma, hmb⟩ := abs_le.mp hm
  obtain ⟨hna, hnb⟩ := abs_le.mp hn
  have hLp : 0 < L := by linarith
  rcases lt_trichotomy m n with h | h | h
  · have he : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show m + 1 ≤ n by omega)
    have hh := mul_le_mul_of_nonneg_right he hLp.le
    nlinarith
  · exact h
  · have he : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show n + 1 ≤ m by omega)
    have hh := mul_le_mul_of_nonneg_right he hLp.le
    nlinarith
private theorem image_unique {γ rc : ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrcL : ∀ k, 2 * rc < S.Lb k)
    (t : ℝ) (Q : Cfg N) (i j : Fin N) {m n : Fin 3 → ℤ}
    (hm : ‖S.sep t Q i j m‖ ≤ rc) (hn : ‖S.sep t Q i j n‖ ≤ rc) :
    m = n := by
  have hb : ∀ (a : Fin 3 → ℤ), ‖S.sep t Q i j a‖ ≤ rc →
      ∀ k, |Q (j, k) - Q (i, k) + (a k : ℝ) * S.Lb k +
        (if k = 0 then γ * t *
          (Q (j, 1) - Q (i, 1) + (a 1 : ℝ) * S.Lb 1) else 0)| ≤ rc := by
    intro a ha k
    rw [← S.sep_shear_component hFt]
    exact (e3_component_bound _ k).trans ha
  have he : m 1 = n 1 := by
    apply int_shift_unique (x := Q (j, 1) - Q (i, 1)) (hrcL 1) hrc
    · simpa using hb m hm 1
    · simpa using hb n hn 1
  funext k
  let shift := if k = 0 then γ * t *
    (Q (j, 1) - Q (i, 1) + (n 1 : ℝ) * S.Lb 1) else 0
  apply int_shift_unique (x := Q (j, k) - Q (i, k) + shift) (hrcL k) hrc
  · have hmk := hb m hm k
    rw [he] at hmk
    unfold shift
    rw [add_right_comm]
    exact hmk
  · unfold shift
    rw [add_right_comm]
    exact hb n hn k
private def imageCount (rc t : ℝ) (Q : Cfg N) (i j : Fin N) : ℝ :=
  (Set.ncard {m : Fin 3 → ℤ | ‖S.sep t Q i j m‖ ≤ rc} : ℝ)
open scoped Classical in
private theorem image_count_eq {γ rc : ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrcL : ∀ k, 2 * rc < S.Lb k)
    (t : ℝ) (Q : Cfg N) (i j : Fin N) :
    S.imageCount rc t Q i j =
      if ∃ m, ‖S.sep t Q i j m‖ ≤ rc then 1 else 0 := by
  classical
  unfold imageCount
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have he : {a : Fin 3 → ℤ | ‖S.sep t Q i j a‖ ≤ rc} = {m} := by
      ext a
      simp only [mem_setOf_eq, mem_singleton_iff]
      constructor
      · intro ha
        exact S.image_unique hFt hrc hrcL t Q i j ha hm
      · rintro rfl
        exact hm
    rw [he]
    simp
  · have he : {a : Fin 3 → ℤ | ‖S.sep t Q i j a‖ ≤ rc} = ∅ := by
      ext a
      simp only [mem_setOf_eq, notMem_empty, iff_false]
      exact fun ha => h ⟨a, ha⟩
    rw [he]
    simp
private theorem image_count_symm {γ rc : ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrcL : ∀ k, 2 * rc < S.Lb k)
    (t : ℝ) (Q : Cfg N) (i j : Fin N) :
    S.imageCount rc t Q i j = S.imageCount rc t Q j i := by
  classical
  rw [S.image_count_eq hFt hrc hrcL, S.image_count_eq hFt hrc hrcL]
  have he : (∃ m, ‖S.sep t Q i j m‖ ≤ rc) ↔
      ∃ m, ‖S.sep t Q j i m‖ ≤ rc := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨-m, by simpa [S.sep_neg t Q i j m] using hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨-m, by simpa [S.sep_neg t Q j i m] using hm⟩
  simp only [he]
private theorem image_count_integrable {γ rc : ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrcL : ∀ k, 2 * rc < S.Lb k)
    (t : ℝ) (i j : Fin N) :
    Integrable (fun Q => S.Psi t Q * S.imageCount rc t Q i j)
      (volume.restrict (S.dom t)) := by
  classical
  let A : Set (Cfg N) := {Q | ∃ m, ‖S.sep t Q i j m‖ ≤ rc}
  have hm : MeasurableSet A := by
    have he : A = ⋃ m : Fin 3 → ℤ, {Q | ‖S.sep t Q i j m‖ ≤ rc} := by
      ext Q
      simp [A]
    rw [he]
    apply MeasurableSet.iUnion
    intro m
    exact (isClosed_le (S.sep_continuous t i j m).norm continuous_const).measurableSet
  have he : (fun Q => S.Psi t Q * S.imageCount rc t Q i j) =
      A.indicator (S.Psi t) := by
    funext Q
    rw [S.image_count_eq hFt hrc hrcL]
    by_cases ha : Q ∈ A
    · have ha' : ∃ m, ‖S.sep t Q i j m‖ ≤ rc := ha
      simp [ha, ha']
    · have ha' : ¬∃ m, ‖S.sep t Q i j m‖ ≤ rc := ha
      simp [ha, ha']
  rw [he]
  exact (S.dom_integrable t (smooth_space S.Psi_smooth t).continuous).indicator hm
private theorem pair_count_integrable {γ rc : ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrcL : ∀ k, 2 * rc < S.Lb k) (t : ℝ) :
    IntegrableOn (fun Q => S.Psi t Q * S.pairCount rc t Q) (S.dom t) volume := by
  unfold IntegrableOn pairCount
  simp only [Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact S.image_count_integrable hFt hrc hrcL t i j
private theorem image_virial_bound {γ rc W : ℝ} {du : ℝ → ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrange : ∀ r, rc < r → du r = 0)
    (hrcL : ∀ k, 2 * rc < S.Lb k) (hW : ∀ r > 0, |r * du r| ≤ W)
    (t : ℝ) (Q : Cfg N) (i j : Fin N) :
    (∑' m : Fin 3 → ℤ,
      if i = j ∧ m = 0 then 0 else |‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖|) ≤
      if i = j then 0 else W * S.imageCount rc t Q i j := by
  classical
  let a : (Fin 3 → ℤ) → ℝ := fun m =>
    if i = j ∧ m = 0 then 0 else |‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖|
  have hout : ∀ m, ¬‖S.sep t Q i j m‖ ≤ rc → a m = 0 := by
    intro m hm
    have hd := hrange _ (lt_of_not_ge hm)
    simp [a, hd]
  have hw : 0 ≤ W := (abs_nonneg _).trans (hW 1 zero_lt_one)
  change (∑' m, a m) ≤ _
  by_cases hij : i = j
  · rw [if_pos hij]
    subst j
    have hz : ∀ m, a m = 0 := by
      intro m
      by_cases hm : ‖S.sep t Q i i m‖ ≤ rc
      · have he : m = 0 := S.image_unique hFt hrc hrcL t Q i i hm
          (by rw [S.sep_self_zero, norm_zero]; exact hrc.le)
        simp [a, he]
      · exact hout m hm
    simp [hz]
  · rw [if_neg hij, S.image_count_eq hFt hrc hrcL]
    by_cases hex : ∃ m, ‖S.sep t Q i j m‖ ≤ rc
    · rw [if_pos hex, mul_one]
      obtain ⟨m, hm⟩ := hex
      have hz : ∀ n, n ≠ m → a n = 0 := by
        intro n hn
        apply hout
        intro hn'
        exact hn (S.image_unique hFt hrc hrcL t Q i j hn' hm)
      rw [tsum_eq_single m hz]
      simp only [a, hij, false_and, if_false]
      rcases (norm_nonneg (S.sep t Q i j m)).eq_or_lt with he | hp
      · rw [← he, zero_mul, abs_zero]
        exact hw
      · exact hW _ hp
    · rw [if_neg hex, mul_zero]
      have hz : ∀ m, a m = 0 := fun m => hout m (fun hm => hex ⟨m, hm⟩)
      simp [hz]
private theorem virial_pair_bound {γ rc W : ℝ} {du : ℝ → ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrange : ∀ r, rc < r → du r = 0)
    (hrcL : ∀ k, 2 * rc < S.Lb k) (hW : ∀ r > 0, |r * du r| ≤ W)
    (t : ℝ) (Q : Cfg N) :
    S.virial du t Q ≤ W * S.pairCount rc t Q := by
  classical
  let p : Fin N → Fin N → ℝ := fun i j =>
    if i < j then S.imageCount rc t Q i j else 0
  have hp : (∑ i, ∑ j, p i j) = S.pairCount rc t Q := by
    unfold pairCount
    simp only [Finset.sum_filter, p, imageCount]
  have hpr : (∑ i, ∑ j, p j i) = S.pairCount rc t Q := by
    rw [Finset.sum_comm]
    exact hp
  have hb : ∀ i j,
      (∑' m : Fin 3 → ℤ,
        if i = j ∧ m = 0 then 0 else |‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖|) ≤
        W * (p i j + p j i) := by
    intro i j
    apply (S.image_virial_bound hFt hrc hrange hrcL hW t Q i j).trans
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [p, hij, hij.ne, not_lt_of_ge hij.le]
    · subst j
      simp [p]
    · have he := S.image_count_symm hFt hrc hrcL t Q i j
      simp [p, hij, hij.ne', not_lt_of_ge hij.le, he]
  unfold virial
  calc
    _ ≤ 1 / 2 * ∑ i, ∑ j, W * (p i j + p j i) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = W * S.pairCount rc t Q := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, hp, hpr]
      ring
/-- A pair potential of finite range: near every instant only finitely many images contribute, so the lattice
sum may be differentiated term by term. -/
private theorem range_termwise {γ rc : ℝ} {u du : ℝ → ℝ}
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    (hrc : 0 < rc) (hrange : ∀ r, rc < r → du r = 0) (hu : S.IsPairPotential u du)
    (t : ℝ) (Q : Cfg N) (i j : Fin N) :
    HasDerivAt (fun t' => ∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖)
      (∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else
        quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖) t := by
  classical
  let f : ℝ → (Fin 3 → ℤ) → ℝ := fun t' m => if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖
  let g : (Fin 3 → ℤ) → ℝ := fun m => if i = j ∧ m = 0 then 0 else
    quad S.E (S.sep t Q i j m) / ‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖
  have hcon : ∀ a b, rc < a → a ≤ b → u b = u a := by
    intro a b ha hab
    have hd : ∀ x ∈ Icc a b, HasDerivAt u 0 x := fun x hx => by
      have hx' : rc < x := lt_of_lt_of_le ha hx.1
      simpa [hrange x hx'] using hu.hasDeriv x (hrc.trans hx')
    exact constant_of_has_deriv_right_zero (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  have hfar : ∀ a b, rc < a → rc < b → u a = u b := by
    intro a b ha hb
    rcases le_total a b with hab | hab
    · exact (hcon a b ha hab).symm
    · exact hcon b a hb hab
  let K : Fin 3 → ℝ := fun k => rc + |Q (j, k) - Q (i, k)| + |γ| * (|t| + 1) * rc
  let B : Fin 3 → ℤ := fun k => ⌈K k / S.Lb k⌉
  let s : Finset (Fin 3 → ℤ) := Finset.Icc (fun k => -B k) B
  have hs : ∀ t', |t' - t| < 1 → ∀ m, m ∉ s → rc < ‖S.sep t' Q i j m‖ := by
    intro t' ht' m hm
    by_contra hle
    apply hm
    have hle' : ‖S.sep t' Q i j m‖ ≤ rc := not_lt.mp hle
    have hcomp : ∀ k, |Q (j, k) - Q (i, k) + (m k : ℝ) * S.Lb k +
        (if k = 0 then γ * t' * (Q (j, 1) - Q (i, 1) + (m 1 : ℝ) * S.Lb 1) else 0)| ≤ rc := by
      intro k
      rw [← S.sep_shear_component hFt]
      exact (e3_component_bound _ k).trans hle'
    have h1 : |Q (j, 1) - Q (i, 1) + (m 1 : ℝ) * S.Lb 1| ≤ rc := by simpa using hcomp 1
    have ht : |t'| ≤ |t| + 1 := by
      have := abs_add_le (t' - t) t
      rw [sub_add_cancel] at this
      linarith
    have hx : ∀ k : Fin 3, |(if k = 0 then γ * t' * (Q (j, 1) - Q (i, 1) + (m 1 : ℝ) * S.Lb 1) else 0 : ℝ)| ≤
        |γ| * (|t| + 1) * rc := by
      intro k
      split_ifs
      · rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) h1 (abs_nonneg _) (by positivity)
      · rw [abs_zero]
        positivity
    have hmk : ∀ k, |(m k : ℝ)| ≤ (B k : ℝ) := by
      intro k
      have hL := S.Lb_pos k
      have hb : |(m k : ℝ) * S.Lb k| ≤ K k := by
        have ha := abs_le.mp (hcomp k)
        have hb := abs_le.mp (hx k)
        have hq := abs_le.mp (le_refl |Q (j, k) - Q (i, k)|)
        apply abs_le.mpr
        constructor
        · change -(rc + |Q (j, k) - Q (i, k)| + |γ| * (|t| + 1) * rc) ≤ _
          linarith [ha.1, hb.2, hq.2]
        · change _ ≤ rc + |Q (j, k) - Q (i, k)| + |γ| * (|t| + 1) * rc
          linarith [ha.2, hb.1, hq.1]
      rw [abs_mul, abs_of_pos hL] at hb
      exact ((le_div_iff₀ hL).mpr hb).trans (Int.le_ceil _)
    rw [Finset.mem_Icc]
    constructor
    · intro k
      have := (abs_le.mp (hmk k)).1
      exact_mod_cast this
    · intro k
      have := (abs_le.mp (hmk k)).2
      exact_mod_cast this
  have hsplit : ∀ t', |t' - t| < 1 →
      ∑' m, f t' m = ∑ m ∈ s, f t' m + ∑' m : ((s : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), f t m := by
    intro t' ht'
    rw [← (hu.summable_u t' Q i j).sum_add_tsum_compl (s := s)]
    congr 1
    apply tsum_congr
    rintro ⟨m, hm⟩
    have hm' : m ∉ s := by simpa using hm
    by_cases he : i = j ∧ m = 0
    · simp [f, he]
    · simp only [f, if_neg he]
      exact hfar _ _ (hs t' ht' m hm') (hs t (by simp) m hm')
  have hg : ∑' m, g m = ∑ m ∈ s, g m := by
    apply tsum_eq_sum
    intro m hm
    have hz := hrange _ (hs t (by simp) m hm)
    simp [g, hz]
  have hd : HasDerivAt (fun t' => ∑ m ∈ s, f t' m +
      ∑' m : ((s : Set (Fin 3 → ℤ))ᶜ : Set (Fin 3 → ℤ)), f t m) (∑ m ∈ s, g m) t :=
    (HasDerivAt.fun_sum fun m _ => S.pair_term_deriv hu.hasDeriv t Q i j m).add_const _
  change HasDerivAt (fun t' => ∑' m, f t' m) (∑' m, g m) t
  rw [hg]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds t one_pos] with t' ht'
  exact hsplit t' (by simpa [Real.dist_eq] using ht')
/-- Eq. (2.6): simple shear with rate `γ` and a pair potential of finite range `rc < min(Lx,Ly,Lz)/2` with
`|r u'(r)| ≤ W`: the thermal part is at most `n z W/(4γ)`, with `n = N/V` and the mean coordination
number `z = (2/N) ⟨#pairs⟩`. The last part is the same bound written with the Péclet number. -/
theorem thm1_ii_pair (h : S.IsSmoluchowski) (hs : S.IsSoft) (hN : 0 < N) (hc : ∀ t Q, S.cE t Q = 0)
    {γ : ℝ} (hγ : 0 < γ) (hL : S.L = γ • outer (basisVec 0) (basisVec 1))
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    {u du : ℝ → ℝ} {rc W D Zp : ℝ} (hu : S.IsPairPotential u du) (hrc : 0 < rc)
    (hrange : ∀ r, rc < r → du r = 0) (hrcL : ∀ k, 2 * rc < S.Lb k) (hW : ∀ r > 0, |r * du r| ≤ W)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hZ : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q * S.pairCount rc t Q) Zp)
    (iZ : ∀ T, IntervalIntegrable (fun t => ∫ Q in S.dom t, S.Psi t Q * S.pairCount rc t Q) volume 0 T) :
    0 ≤ S.toViscosity D ∧
    S.toViscosity D ≤ (N / S.V) * (2 / N * Zp) * W / (4 * γ) ∧
    ∀ μ ab : ℝ, 0 < μ → 0 < ab → (N / S.V) * (2 / N * Zp) * W / (4 * γ) =
      3 * Real.pi * μ * (N / S.V) * ab ^ 3 * (2 / N * Zp) * (W / S.kT) /
        (2 * (6 * Real.pi * μ * ab ^ 3 * γ / S.kT)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hv := S.volume_pos
  have hk := S.kT_pos
  refine ⟨S.viscosity_nonneg hs hD, ?_, ?_⟩
  · have hb : ∀ t, |S.thermalPower t| ≤
        (γ / 2 * W) * ∫ Q in S.dom t, S.Psi t Q * S.pairCount rc t Q := by
      intro t
      apply S.power_bound_by_integral hs hc t
        (S.pair_count_integrable hFt hrc hrcL t)
      intro Q
      calc
        _ ≤ γ / 2 * S.virial du t Q :=
          S.pair_deriv_bound hu (S.shear_quad hγ hL) t Q (S.range_termwise hFt hrc hrange hu t Q)
        _ ≤ γ / 2 * (W * S.pairCount rc t Q) :=
          mul_le_mul_of_nonneg_left (S.virial_pair_bound hFt hrc hrange hrcL hW t Q)
            (by positivity)
        _ = _ := by ring
    have hd := S.power_average_bound h hs hF hD hZ iZ hb
    apply (S.viscosity_mono hd).trans
    have he : 2 * S.V * frob S.E S.E = S.V * γ ^ 2 := by
      rw [← S.shear_frob hL]
      ring
    unfold toViscosity
    rw [he]
    exact le_of_eq (by field_simp <;> ring)
  · intro μ ab hμ hab
    have hp := Real.pi_pos
    field_simp
    <;> ring
end BrownianState
end SuspensionViscosity