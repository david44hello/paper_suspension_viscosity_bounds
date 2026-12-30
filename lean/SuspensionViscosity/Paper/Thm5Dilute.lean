-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Thm5Pyth
public import SuspensionViscosity.Paper.Thm5Shell
public import SuspensionViscosity.Paper.Thm5Closed
public import SuspensionViscosity.Proofs.ShellTest
/-!
# Theorem 5 (iii): the inertial viscosity of dilute spheres
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
namespace CouetteFlow
variable {N : ℕ} (F : CouetteFlow N)
end CouetteFlow
private theorem dilute_shell_open (a L : ℝ) : IsOpen (shell a L) := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
private theorem dilute_shell_subset (a L : ℝ) :
    shell a L ⊆ Metric.closedBall (0 : E3) (L * a) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2.le
private theorem dilute_inner (x y : E3) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
private theorem dilute_component_integrable {a L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) (i : Fin 3) :
    IntegrableOn (fun x => w x i) (shell a L) volume := by
  exact ((hw.weak.locInt_u i).integrableOn_isCompact
    (isCompact_closedBall (0 : E3) (L * a))).mono_set (dilute_shell_subset a L)
private theorem dilute_const_integrable {a L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) (v : E3) :
    IntegrableOn (fun x => ⟪v, w x⟫) (shell a L) volume := by
  simp only [dilute_inner]
  exact integrable_finsetSum _ fun i _ => (dilute_component_integrable hw i).const_mul (v i)
-- A compactly supported solenoidal field has zero mean.
private theorem dilute_const_pairing {a L : ℝ} (ha : 0 < a) (hL : 1 < L)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) (v : E3) :
    (∫ x in shell a L, ⟪v, w x⟫) = 0 := by
  have hLa : 0 < L * a := mul_pos (by linarith) ha
  let b : ContDiffBump (0 : E3) := ⟨L * a, L * a + 1, hLa, by linarith⟩
  let p : E3 →L[ℝ] ℝ := innerSL ℝ v
  let φ : E3 → ℝ := fun x => b x * p x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.mul p.contDiff
  have hc : HasCompactSupport φ := by
    exact b.hasCompactSupport.mul_right
  have hs := dilute_shell_open a L
  have he (i : Fin 3) :
      (∫ x in shell a L, v i * w x i) = -∫ x, G x i i * φ x := by
    rw [← hw.weak.parts φ hφ hc i i]
    rw [← integral_indicator hs.measurableSet]
    apply integral_congr_ae
    filter_upwards [hw.zero_off] with x hx
    by_cases hx' : x ∈ shell a L
    · rw [Set.indicator_of_mem hx']
      have hloc : φ =ᶠ[𝓝 x] (fun y => p y) := by
        filter_upwards [hs.mem_nhds hx'] with y hy
        have hb : b y = 1 := b.one_of_mem_closedBall (dilute_shell_subset a L hy)
        simp [φ, hb]
      have hp : p (basisVec i) = v i := by
        change ⟪v, basisVec i⟫ = v i
        simp [dilute_inner, basisVec]
      rw [hloc.fderiv_eq, p.hasFDerivAt.fderiv, hp, mul_comm]
    · rw [Set.indicator_of_notMem hx', hx hx']
      simp
  have hgi (i : Fin 3) : Integrable (fun x => G x i i * φ x) volume := by
    have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
    exact (hw.l2_G i i).integrable_mul hp
  have hz : (∫ x, ∑ i, G x i i * φ x) = 0 := by
    calc
      _ = ∫ _x : E3, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hw.div] with x hx
        rw [← Finset.sum_mul]
        change (G x).trace * φ x = 0
        rw [hx, zero_mul]
      _ = 0 := by simp
  rw [integral_finsetSum _ (fun i _ => hgi i)] at hz
  simp only [dilute_inner]
  rw [integral_finsetSum _ (fun i _ => (dilute_component_integrable hw i).const_mul (v i))]
  simp_rw [he]
  rw [Finset.sum_neg_distrib, hz, neg_zero]
private theorem dilute_dilation {a : ℝ} (ha : 0 < a) :
    (∀ f : E3 → ℝ, (∫ x, f x) = a ^ 3 * ∫ x, f (a • x)) ∧
    (∀ f : E3 → ℝ, MemLp f 2 volume → MemLp (fun x => f (a⁻¹ • x)) 2 volume) ∧
    (∀ p : E3 → Prop, (∀ᵐ x, p x) → ∀ᵐ x, p (a⁻¹ • x)) := by
  let e : E3 ≃ᵐ E3 :=
    { toFun := fun x => a⁻¹ • x
      invFun := fun x => a • x
      left_inv := fun x => smul_inv_smul₀ ha.ne' x
      right_inv := fun x => inv_smul_smul₀ ha.ne' x
      measurable_toFun := by
        change Measurable (fun x : E3 => a⁻¹ • x)
        exact measurable_const_smul a⁻¹
      measurable_invFun := by
        change Measurable (fun x : E3 => a • x)
        exact measurable_const_smul a }
  have hm : Measure.map e volume = ENNReal.ofReal (a ^ 3) • (volume : Measure E3) := by
    change Measure.map (fun x : E3 => a⁻¹ • x) volume = _
    rw [Measure.map_addHaar_smul _ (inv_ne_zero ha.ne')]
    simp [abs_of_pos ha, abs_of_pos (pow_pos ha 3)]
  refine ⟨?_, ?_, ?_⟩
  · intro f
    calc
      _ = ∫ x, f (a • e x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => congrArg f (smul_inv_smul₀ ha.ne' x).symm
      _ = ∫ x, f (a • x) ∂Measure.map e volume :=
        (e.measurableEmbedding.integral_map (fun x => f (a • x))).symm
      _ = _ := by
        rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro f hf
    have hf' : MemLp f 2 (Measure.map e volume) := by
      rw [hm]
      exact hf.smul_measure ENNReal.ofReal_ne_top
    exact hf'.comp_of_map e.measurable.aemeasurable
  · intro p hp
    rw [ae_iff] at hp ⊢
    change volume ((fun x : E3 => a⁻¹ • x) ⁻¹' {x | ¬ p x}) = 0
    rw [Measure.addHaar_preimage_smul volume (inv_ne_zero ha.ne'), hp, mul_zero]
private theorem dilute_shell_scale {a L : ℝ} (ha : 0 < a) (x : E3) :
    a • x ∈ shell a L ↔ x ∈ shell 1 L := by
  change (a < ‖a • x‖ ∧ ‖a • x‖ < L * a) ↔ (1 < ‖x‖ ∧ ‖x‖ < L * 1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_one, mul_comm a]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨lt_of_mul_lt_mul_right (by simpa using h₁ : 1 * a < ‖x‖ * a) ha.le,
      lt_of_mul_lt_mul_right h₂ ha.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa using mul_lt_mul_of_pos_right h₁ ha, mul_lt_mul_of_pos_right h₂ ha⟩
private theorem dilute_uIso_scale {a γ : ℝ} (ha : 0 < a) (x : E3) :
    uIso γ a (a • x) = (γ * a) • uIso 1 1 x := by
  by_cases hx : x = 0
  · simp [hx, uIso]
  have hn := norm_pos_iff.mpr hx
  ext i
  simp [uIso, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  field_simp
  <;> ring
private theorem dilute_uIso_diff (γ a : ℝ) {x : E3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (uIso γ a) x := by
  have hn := norm_pos_iff.mpr hx
  have hid : DifferentiableAt ℝ (fun y : E3 => y) x := differentiableAt_id
  have hd : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x := by
    first
    | exact hid.norm hx
    | exact hid.norm ℝ hx
    | exact differentiableAt_norm ℝ hx
  have hcoord (i : Fin 3) : DifferentiableAt ℝ (fun y : E3 => y i) x := by
    let p : E3 →L[ℝ] ℝ := innerSL ℝ (basisVec i)
    have he : (fun y : E3 => y i) = (fun y => p y) := by
      funext y
      change y i = ⟪basisVec i, y⟫
      simp [dilute_inner, basisVec]
    rw [he]
    exact p.hasFDerivAt.differentiableAt
  have hc (b : ℝ) : DifferentiableAt ℝ (fun _ : E3 => b) x := by fun_prop
  have hv (i : Fin 3) : DifferentiableAt ℝ (fun _ : E3 => basisVec i) x := by fun_prop
  have hxy := (hcoord 0).mul (hcoord 1)
  have h₁ := (hcoord 1).smul (hv 0)
  have h₀ := (hcoord 0).smul (hv 1)
  have hquot {f g : E3 → ℝ} (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
      DifferentiableAt ℝ (fun y => f y / g y) x := by
    have hi : DifferentiableAt ℝ (fun z : ℝ => z⁻¹) (g x) := by
      fun_prop (disch := exact hne)
    simp only [div_eq_mul_inv]
    exact hf.mul (hi.comp x hg)
  have h₅ := hquot ((hc (5 / 2 * a ^ 3)).mul hxy) (hd.pow 5)
    (by exact pow_ne_zero 5 hn.ne')
  have h₇ := hquot ((hc (5 / 2)).mul hxy) (hd.pow 7)
    (by exact pow_ne_zero 7 hn.ne')
  have h₂ := hquot (hc 1) ((hc 2).mul (hd.pow 5))
    (by exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 5 hn.ne'))
  unfold uIso
  exact (hc γ).smul ((h₁.sub (h₅.smul hid)).sub
    ((hc (a ^ 5)).smul ((h₂.smul (h₁.add h₀)).sub (h₇.smul hid))))
private theorem dilute_convect_scale {a γ : ℝ} (ha : 0 < a) {x : E3} (hx : x ≠ 0) :
    convect (uIso γ a) (uIso γ a) (a • x) =
      (γ ^ 2 * a) • convect (uIso 1 1) (uIso 1 1) x := by
  let A : E3 →L[ℝ] E3 := a • ContinuousLinearMap.id ℝ E3
  have hd : DifferentiableAt ℝ (uIso γ a) (A x) :=
    dilute_uIso_diff γ a (smul_ne_zero ha.ne' hx)
  have he : uIso γ a ∘ A = fun y => (γ * a) • uIso 1 1 y :=
    funext fun y => dilute_uIso_scale ha y
  have hc := hd.hasFDerivAt.comp x A.hasFDerivAt
  rw [he] at hc
  have hu := hc.unique ((dilute_uIso_diff 1 1 hx).hasFDerivAt.const_smul (γ * a))
  have hv := DFunLike.congr_fun hu (uIso 1 1 x)
  change fderiv ℝ (uIso γ a) (a • x) (a • uIso 1 1 x) =
    (γ * a) • fderiv ℝ (uIso 1 1) x (uIso 1 1 x) at hv
  unfold convect
  rw [dilute_uIso_scale ha, mul_smul γ a, map_smul, hv, smul_smul]
  rw [← mul_assoc, ← sq]
private theorem dilute_scaled_parts {a : ℝ} (ha : 0 < a)
    (hscale : ∀ f : E3 → ℝ, (∫ x, f x) = a ^ 3 * ∫ x, f (a • x))
    {w : E3 → E3} {G : E3 → M3} (hw : IsWeakGrad w G)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i j : Fin 3) :
    (∫ x, w (a⁻¹ • x) i * fderiv ℝ φ x (basisVec j)) =
      -∫ x, a⁻¹ * G (a⁻¹ • x) i j * φ x := by
  let A : E3 →L[ℝ] E3 := a • ContinuousLinearMap.id ℝ E3
  let ψ : E3 → ℝ := fun x => φ (a • x)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp A.contDiff
  have hcψ : HasCompactSupport ψ := by
    have him : IsCompact ((fun x : E3 => a⁻¹ • x) '' tsupport φ) :=
      IsCompact.image hc (by fun_prop)
    refine him.of_isClosed_subset (isClosed_tsupport ψ) ?_
    refine closure_minimal ?_ him.isClosed
    intro x hx
    exact ⟨a • x, subset_tsupport φ hx, inv_smul_smul₀ ha.ne' x⟩
  have hd (x : E3) : fderiv ℝ ψ x (basisVec j) =
      a * fderiv ℝ φ (a • x) (basisVec j) := by
    have ht := (hφ.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt
    change fderiv ℝ (φ ∘ A) x (basisVec j) = _
    rw [ht.fderiv]
    change fderiv ℝ φ (a • x) (a • basisVec j) = _
    rw [map_smul, smul_eq_mul]
  have he (x : E3) : w x i * fderiv ℝ ψ x (basisVec j) =
      a * (w x i * fderiv ℝ φ (a • x) (basisVec j)) := by
    rw [hd]
    ring
  have hh := hw.parts ψ hψ hcψ i j
  simp_rw [he] at hh
  rw [integral_const_mul] at hh
  simp only [ψ] at hh
  rw [hscale (fun x => w (a⁻¹ • x) i * fderiv ℝ φ x (basisVec j)),
    hscale (fun x => a⁻¹ * G (a⁻¹ • x) i j * φ x)]
  simp only [inv_smul_smul₀ ha.ne', mul_assoc a⁻¹, integral_const_mul]
  rw [← mul_neg, ← mul_neg, ← hh, inv_mul_cancel_left₀ ha.ne']
-- Rescaling the unit shell multiplies the energy by a and the work by ρ γ² a⁴.
private theorem dilute_rescale {a L ρ γ : ℝ} (ha : 0 < a)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell 1 L) w G) :
    ∃ K, IsH10Sigma (shell a L) (fun x => w (a⁻¹ • x)) K ∧
      gradSq K = a * gradSq G ∧
      pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x)
        (fun x => w (a⁻¹ • x)) =
        ρ * γ ^ 2 * a ^ 4 * pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) w := by
  obtain ⟨hscale, hlp, hae⟩ := dilute_dilation ha
  let K : E3 → M3 := fun x => a⁻¹ • G (a⁻¹ • x)
  have hw₂ (i : Fin 3) : MemLp (fun x => w (a⁻¹ • x) i) 2 volume :=
    hlp _ (hw.l2_w i)
  have hK₂ (i j : Fin 3) : MemLp (fun x => K x i j) 2 volume :=
    (hlp _ (hw.l2_G i j)).const_mul a⁻¹
  refine ⟨K, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, hw₂, hK₂, ?_⟩
    · exact fun i => (hw₂ i).locallyIntegrable (by norm_num)
    · exact fun i j => (hK₂ i j).locallyIntegrable (by norm_num)
    · exact fun φ hφ hc i j => dilute_scaled_parts ha hscale hw.weak φ hφ hc i j
    · filter_upwards [hae _ hw.zero_off] with x hx
      intro hn
      apply hx
      intro hy
      apply hn
      simpa only [smul_inv_smul₀ ha.ne'] using
        (dilute_shell_scale (L := L) ha (a⁻¹ • x)).mpr hy
    · filter_upwards [hae (fun x => (G x).trace = 0) hw.div] with x hx
      change (a⁻¹ • G (a⁻¹ • x)).trace = 0
      rw [Matrix.trace_smul, hx, smul_zero]
  · have hk (x : E3) : frob (K (a • x)) (K (a • x)) =
        (a⁻¹) ^ 2 * frob (G x) (G x) := by
      simp only [K, inv_smul_smul₀ ha.ne', frob, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold gradSq
    rw [hscale (fun x => frob (K x) (K x))]
    simp_rw [hk]
    rw [integral_const_mul]
    field_simp
    <;> ring
  · let f : E3 → ℝ := fun x =>
      ⟪ρ • convect (uIso γ a) (uIso γ a) x, w (a⁻¹ • x)⟫
    let g : E3 → ℝ := fun x => ⟪convect (uIso 1 1) (uIso 1 1) x, w x⟫
    have he (x : E3) : (shell a L).indicator f (a • x) =
        (ρ * (γ ^ 2 * a)) * (shell 1 L).indicator g x := by
      by_cases hx : x ∈ shell 1 L
      · have hx₀ : x ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hx.1)
        rw [Set.indicator_of_mem ((dilute_shell_scale ha x).mpr hx),
          Set.indicator_of_mem hx]
        simp only [f, g, inv_smul_smul₀ ha.ne', dilute_convect_scale ha hx₀,
          real_inner_smul_left]
        ring
      · rw [Set.indicator_of_notMem (mt (dilute_shell_scale ha x).mp hx),
          Set.indicator_of_notMem hx, mul_zero]
    change (∫ x in shell a L, f x) = ρ * γ ^ 2 * a ^ 4 * ∫ x in shell 1 L, g x
    rw [← integral_indicator (dilute_shell_open a L).measurableSet,
      ← integral_indicator (dilute_shell_open 1 L).measurableSet,
      hscale ((shell a L).indicator f)]
    simp_rw [he]
    rw [integral_const_mul]
    ring
private theorem dilute_unit_bounded {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, ∀ x ∈ shell 1 L, ‖wShell L x‖ ≤ C := by
  let K := Metric.closedBall (0 : E3) L ∩ {x : E3 | 1 ≤ ‖x‖}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E3) L).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (wShell L) K := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      have h' : 1 ≤ ‖x‖ := hx.2
      norm_num [h] at h'
    exact (wShell_contDiffAt L hx0).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, fun x hx => hC x ?_⟩
  refine ⟨?_, hx.1.le⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa using hx.2.le
-- The equality case identifies the optimizer with a bounded explicit field.
private theorem dilute_optimizer_bounded {ρ γ a μ L : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hμ : 0 < μ) (hL : 1 < L)
    {w : E3 → E3}
    (heq : ∀ v Gv, IsH10Sigma (shell a L) v Gv → 0 < gradSq Gv →
      (pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v ^ 2 /
          (μ * gradSq Gv) =
        4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L ↔
      ∃ r : ℝ, r ≠ 0 ∧ v =ᵐ[volume] fun x => r • w x)) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (shell a L)), ∀ j, ‖w x j‖ ≤ C := by
  classical
  let w₀ : E3 → E3 := fun x => if x ∈ shell 1 L then wShell L x else 0
  obtain ⟨G₀, hG₀⟩ := wShell_mem hL
  change IsH10Sigma (shell 1 L) w₀ G₀ at hG₀
  have hp₀ : pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) w₀ =
      4 * Real.pi / 3 * cInFull L := by
    rw [← wShell_work hL]
    unfold pairing
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (dilute_shell_open 1 L).measurableSet] with x hx
    simp [w₀, hx]
  have hd₀ : gradSq G₀ = 4 * Real.pi / 3 * cInFull L := by
    exact (shell_weak_form (w := w₀) hL hG₀ hG₀).trans hp₀
  obtain ⟨K, hK, hd, hp⟩ := dilute_rescale (ρ := ρ) (γ := γ) ha hG₀
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  have hπ := Real.pi_pos
  have hkpos : 0 < gradSq K := by
    rw [hd, hd₀]
    positivity
  have hmax :
      pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x)
          (fun x => w₀ (a⁻¹ • x)) ^ 2 / (μ * gradSq K) =
        4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L := by
    rw [hp, hp₀, hd, hd₀]
    field_simp
    <;> ring
  obtain ⟨r, hr, hrw⟩ := (heq _ _ hK hkpos).mp hmax
  obtain ⟨C, hC⟩ := dilute_unit_bounded hL
  refine ⟨C / |r|, ?_⟩
  filter_upwards [ae_restrict_of_ae hrw,
    ae_restrict_mem (dilute_shell_open a L).measurableSet] with x hx hx'
  have hax : a⁻¹ • x ∈ shell 1 L := by
    change 1 < ‖a⁻¹ • x‖ ∧ ‖a⁻¹ • x‖ < L * 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div, mul_one]
    exact ⟨(lt_div_iff₀ ha).mpr (by simpa using hx'.1), (div_lt_iff₀ ha).mpr hx'.2⟩
  have hv : wShell L (a⁻¹ • x) = r • w x := by
    simpa [w₀, hax] using hx
  have hb := hC _ hax
  rw [hv, norm_smul, Real.norm_eq_abs] at hb
  intro j
  apply (le_div_iff₀ (abs_pos.mpr hr)).mpr
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (w x) j) (abs_nonneg r)) hb
private theorem dilute_inner_integrable {a L C : ℝ}
    {w f : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G)
    (hb : ∀ᵐ x ∂(volume.restrict (shell a L)), ∀ j, ‖w x j‖ ≤ C)
    (hf : ∀ j, IntegrableOn (fun x => f x j) (shell a L) volume) :
    IntegrableOn (fun x => ⟪f x, w x⟫) (shell a L) volume := by
  simp only [dilute_inner]
  apply integrable_finsetSum
  intro i _
  have hi : Integrable (fun x => f x i) (volume.restrict (shell a L)) := hf i
  refine (hi.norm.mul_const C).mono'
    (hi.aestronglyMeasurable.mul (hw.l2_w i).aestronglyMeasurable.restrict) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
private theorem dilute_translate_integrable {f : E3 → ℝ} {s : Set E3}
    (hs : MeasurableSet s) (hf : IntegrableOn f s volume) (y : E3) :
    IntegrableOn (fun x => f (y + x)) ((fun x => y + x) ⁻¹' s) volume := by
  have hm : MeasurePreserving (fun x => y + x) volume volume :=
    measurePreserving_add_left volume y
  exact (hm.restrict_preimage hs).integrable_comp_of_integrable hf
private theorem dilute_local_translate {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (y : E3) (a L : ℝ) :
    IntegrableOn (fun x => f (y + x)) (shell a L) volume := by
  have hi := hf.integrableOn_isCompact (isCompact_closedBall y (L * a))
  apply (dilute_translate_integrable measurableSet_closedBall hi y).mono_set
  intro x hx
  change y + x ∈ Metric.closedBall y (L * a)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact hx.2.le
private theorem dilute_finite_union (s : Finset ℤ) (U : ℤ → Set E3) (f : E3 → ℝ)
    (h : ∀ i, IntegrableOn f (U i) volume) :
    IntegrableOn f (⋃ i ∈ s, U i) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, mem_union]
      grind
    rw [he]
    exact (h i).union ih
private theorem dilute_floor_range (c : E3) (R : ℝ) (j : Fin 3) (d : ℝ) :
    ∃ s : Finset ℤ, ∀ x ∈ Metric.closedBall (0 : E3) R, ⌊(c + x) j / d⌋ ∈ s := by
  have hc : Continuous (fun x : E3 => (c + x) j / d) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨Finset.Icc ⌊-M⌋ ⌊M⌋, fun x hx => Finset.mem_Icc.mpr ?_⟩
  have hb := hM x hx
  rw [Real.norm_eq_abs] at hb
  exact ⟨Int.floor_mono (abs_le.mp hb).1, Int.floor_mono (abs_le.mp hb).2⟩
private theorem dilute_floor_bounds (x d : ℝ) (hd : 0 < d) :
    0 ≤ x + (↑(-⌊x / d⌋) : ℝ) * d ∧ x + (↑(-⌊x / d⌋) : ℝ) * d < d := by
  push_cast
  constructor
  · linarith [(le_div_iff₀ hd).mp (Int.floor_le (x / d))]
  · linarith [(div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d))]
-- Cover a bounded shell by finitely many translates of the cell.
private theorem dilute_periodic_integrable {Lx H Lz a L : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (c : E3) (hwall : L * a ≤ c 1 ∧ c 1 + L * a ≤ H)
    {f : E3 → ℝ} (hf : IntegrableOn f (slabCell Lx H Lz) volume)
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift Lx Lz m) = f x) :
    IntegrableOn (fun x => f (c + x)) (shell a L) volume := by
  obtain ⟨s, hs⟩ := dilute_floor_range c (L * a) 0 Lx
  obtain ⟨t, ht⟩ := dilute_floor_range c (L * a) 2 Lz
  let A := fun p q : ℤ => slabShift Lx Lz ![-p, -q]
  let U := fun p q : ℤ =>
    (fun x : E3 => (c + A p q) + x) ⁻¹' slabCell Lx H Lz
  have hi (p q : ℤ) : IntegrableOn (fun x => f (c + x)) (U p q) volume := by
    have he : (fun x => f (c + x)) = (fun x => f ((c + A p q) + x)) := by
      funext x
      rw [add_right_comm c (A p q) x]
      exact (hp ![-p, -q] (c + x)).symm
    rw [he]
    exact dilute_translate_integrable (vol_slabCell hLx hH hLz).2.1 hf _
  have hall : IntegrableOn (fun x => f (c + x))
      (⋃ p ∈ s, ⋃ q ∈ t, U p q) volume := by
    apply dilute_finite_union
    intro p
    exact dilute_finite_union t (U p) _ (hi p)
  apply hall.mono_set
  intro x hx
  have hxB := dilute_shell_subset a L hx
  refine mem_iUnion₂.mpr ⟨_, hs x hxB, mem_iUnion₂.mpr ⟨_, ht x hxB, ?_⟩⟩
  let p := ⌊(c + x) 0 / Lx⌋
  let q := ⌊(c + x) 2 / Lz⌋
  change (c + A p q) + x ∈ slabCell Lx H Lz
  rw [add_right_comm c (A p q) x]
  have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
  rw [Real.norm_eq_abs] at h1
  have hy : 0 < (c + x) 1 ∧ (c + x) 1 < H := by
    change 0 < c 1 + x 1 ∧ c 1 + x 1 < H
    have hx1 := abs_le.mp h1
    constructor <;> linarith [hx.2, hwall.1, hwall.2, hx1.1, hx1.2]
  have hx0 := dilute_floor_bounds ((c + x) 0) Lx hLx
  have hx2 := dilute_floor_bounds ((c + x) 2) Lz hLz
  simpa [slabCell, A, p, q, slabShift, basisVec]
    using And.intro hx0 (And.intro hy hx2)
private theorem dilute_rel_integrable {N : ℕ} (F : CouetteFlow N) {t a L : ℝ}
    (hu : IsSlabField F.Lx F.H F.Lz (F.ut t) (F.Gt t))
    (i : Fin N)
    (hwall : L * a ≤ (F.arr t).center i 1 ∧ (F.arr t).center i 1 + L * a ≤ F.H)
    (k : Fin 3) :
    IntegrableOn (fun x => F.relConvect t i x k) (shell a L) volume := by
  let s := slabCell F.Lx F.H F.Lz
  let m := volume.restrict s
  have hcell := vol_slabCell F.Lx_pos F.H_pos F.Lz_pos
  letI : IsFiniteMeasure m := by
    constructor
    change volume.restrict (slabCell F.Lx F.H F.Lz) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hcell.2.2
  have hy : MemLp (fun x : E3 => x 1) 2 m := by
    apply MemLp.of_bound (by fun_prop) F.H
    filter_upwards [ae_restrict_mem hcell.2.1] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.2.1.1]
    exact hx.2.1.2.le
  let v := fun x : E3 => (F.γ * x 1) • basisVec 0 + F.ut t x - F.Vel t i
  let A := fun x : E3 => SlabArrangement.shearGrad F.γ + F.Gt t x
  let f := fun x : E3 => mulV (A x) (v x) k
  have hv (j : Fin 3) : MemLp (fun x => v x j) 2 m := by
    exact (((hy.const_mul F.γ).mul_const (basisVec 0 j)).add
      (hu.l2_w j)).sub (memLp_const (F.Vel t i j))
  have hA (j : Fin 3) : MemLp (fun x => A x k j) 2 m := by
    exact (memLp_const (SlabArrangement.shearGrad F.γ k j)).add (hu.l2_G k j)
  have hf : IntegrableOn f s volume := by
    change Integrable (fun x => ∑ j, A x k j * v x j) m
    exact integrable_finsetSum _ fun j _ => (hA j).integrable_mul (hv j)
  have hp (n : Fin 2 → ℤ) (x : E3) : f (x + slabShift F.Lx F.Lz n) = f x := by
    have hz : slabShift F.Lx F.Lz n 1 = 0 := by
      simp [slabShift, basisVec]
    have he : (x + slabShift F.Lx F.Lz n) 1 = x 1 := by
      change x 1 + slabShift F.Lx F.Lz n 1 = x 1
      rw [hz, add_zero]
    simp only [f, A, v, hu.per_G, hu.per_w, he]
  exact dilute_periodic_integrable F.Lx_pos F.H_pos F.Lz_pos
    ((F.arr t).center i) hwall hf hp
private theorem dilute_pairing_estimate {a L e : ℝ} (ha : 0 < a) (hL : 1 < L)
    {w f g u : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G)
    (d : E3)
    (hf : IntegrableOn (fun x => ⟪f x, w x⟫) (shell a L) volume)
    (hg : IntegrableOn (fun x => ⟪g x, w x⟫) (shell a L) volume)
    (hu : IntegrableOn (fun x => ⟪u x, w x⟫) (shell a L) volume)
    (h₁ : DualNormLe (shell a L) (fun x => u x - g x) e)
    (h₂ : DualNormLe (shell a L) (fun x => f x - d - u x) e) :
    pairing (shell a L) g w - 2 * e * Real.sqrt (gradSq G) ≤
      pairing (shell a L) f w := by
  have h₁' := h₁ w G hw
  have h₂' := h₂ w G hw
  have hd := dilute_const_integrable hw d
  have hz := dilute_const_pairing ha hL hw d
  unfold pairing at h₁' h₂' ⊢
  simp only [inner_sub_left] at h₁' h₂'
  rw [integral_sub hu hg] at h₁'
  have hfd : IntegrableOn (fun x => ⟪f x, w x⟫ - ⟪d, w x⟫) (shell a L) volume :=
    hf.sub hd
  rw [integral_sub hfd hu, integral_sub hf hd, hz] at h₂'
  linarith only [(abs_le.mp h₁').1, (abs_le.mp h₂').1]
private def dilutePower {N : ℕ} (F : CouetteFlow N) (a : ℝ) : ℝ :=
  4 * Real.pi / 3 * a ^ 3 * F.μ * F.γ ^ 2 * F.Rep a ^ 2
private theorem dilutePower_pos {N : ℕ} (F : CouetteFlow N) (hρ : 0 < F.ρf) {a : ℝ} (ha : 0 < a) :
    0 < dilutePower F a := by
  have hγ := F.γ_pos
  have hμ := F.μ_pos
  have hπ := Real.pi_pos
  unfold dilutePower CouetteFlow.Rep
  positivity
private theorem dilute_factor {N : ℕ} (F : CouetteFlow N) (hρ : 0 < F.ρf) {a D c : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hc : 0 < c)
    (he : F.μ * D = dilutePower F a * c) :
    F.ρf * (F.γ ^ 2 * a ^ (7 / 2 : ℝ)) * Real.sqrt D =
      dilutePower F a * Real.sqrt c * Real.sqrt (3 / (4 * Real.pi)) := by
  have hγ := F.γ_pos
  have hμ := F.μ_pos
  have hπ := Real.pi_pos
  have hB := dilutePower_pos F hρ ha
  have hscale : dilutePower F a * (3 / (4 * Real.pi)) =
      F.ρf ^ 2 * F.γ ^ 4 * a ^ 7 / F.μ := by
    unfold dilutePower CouetteFlow.Rep
    field_simp
    <;> ring
  have hD' : D = dilutePower F a * c / F.μ := by
    apply (eq_div_iff hμ.ne').mpr
    rw [mul_comm, he]
  have ha7 : (a ^ (7 / 2 : ℝ)) ^ 2 = a ^ 7 := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hc.le,
    Real.sq_sqrt (show 0 ≤ 3 / (4 * Real.pi) by positivity), ha7]
  rw [hD']
  calc
    _ = (F.ρf ^ 2 * F.γ ^ 4 * a ^ 7 / F.μ) * (dilutePower F a * c) := by ring
    _ = _ := by rw [← hscale]; ring
private theorem dilute_dual_bound {N : ℕ} (F : CouetteFlow N) {t : ℝ}
    {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3}
    (hu : (F.arr t).IsCouetteField F.γ (F.ut t) (F.Gt t) (F.Vel t) (F.om t))
    (hs : (F.arr t).IsStokesReference F.μ F.γ (F.us t) (F.Gs t))
    (ha : ∀ w G W Om, (F.arr t).IsRigTest w G W Om →
      IntegrableOn (fun x => ⟪acc t x, w x⟫) (F.arr t).fluid volume)
    (hns : (F.arr t).IsNavierStokes F.μ F.γ F.ρf F.ρp (F.Gt t) (acc t)
      (-F.grav • basisVec 1) (dV t) (dL t) (F.Fc t) (F.Tc t))
    {W : E3 → E3} {K : E3 → M3}
    (hW : (F.arr t).IsRigTest W K (fun _ => 0) (fun _ => 0)) :
    (∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x, W x⟫) ^ 2 /
      dissip F.μ (F.arr t).fluid K ≤ F.viscIn t := by
  by_cases hz : W =ᵐ[volume] (fun _ => 0)
  · have hi : (∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x, W x⟫) = 0 := by
      calc
        _ = ∫ _x in (F.arr t).fluid, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hz] with x hx
          simp [hx]
        _ = 0 := by simp
    rw [hi, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact dissip_nonneg F.μ_pos.le _ _
  · have hg : (-F.grav • basisVec 1) 0 = 0 ∧ (-F.grav • basisVec 1) 2 = 0 := by
      simp [basisVec]
    have hv := thm5_ii_vanishing_trace F.Lx_pos F.H_pos F.Lz_pos (F.arr t)
      (ρf := F.ρf) (ρp := F.ρp) (dV := dV t) (dL := dL t)
      (Fc := F.Fc t) (Tc := F.Tc t) hg (ha _ _ _ _ hW) hW
    have hd := (thm5_ii_dual F.Lx_pos F.H_pos F.Lz_pos (F.arr t)
      F.μ_pos hu hs ha hns).1
    apply hd.1
    refine ⟨W, K, (fun _ => 0), (fun _ => 0), hW, hz, ?_⟩
    rw [hv, neg_sq]
private theorem dilute_square_bound {n B c z I D : ℝ}
    (hn : 0 < n) (hB : 0 < B) (hc : 0 < c) (hD : 0 ≤ D)
    (hi : n * (B * Real.sqrt c * z) ≤ I)
    (hd : I ^ 2 / (n * (B * c)) ≤ D) :
    n * B * max z 0 ^ 2 ≤ D := by
  rcases le_total z 0 with hz | hz
  · simpa [max_eq_right hz] using hD
  rw [max_eq_left hz]
  apply le_trans _ hd
  apply (le_div_iff₀ (by positivity : 0 < n * (B * c))).mpr
  calc
    _ = (n * (B * Real.sqrt c * z)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hc.le]
      ring
    _ ≤ I ^ 2 := pow_le_pow_left₀ (by positivity) hi 2
set_option maxHeartbeats 800000 in
private theorem dilute_instantaneous {N : ℕ} (hN : 0 < N) (F : CouetteFlow N) (hρ : 0 < F.ρf)
    {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3} {a L η : ℝ}
    (ha : 0 < a) (hL : 1 < L) (hη : 0 ≤ η)
    (hNS : F.SolvesNavierStokes acc dV dL) (hsh : F.HasShells a L)
    (hnear : F.IsNearIsolated acc dV a L η) :
    ∀ᵐ t, (N : ℝ) * dilutePower F a *
      max (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 ≤
        F.viscIn t := by
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  have hB := dilutePower_pos F hρ ha
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨w, G, hw, hG, hweak, _, heq⟩ :=
    thm5_iii_shell_optimum hρ F.γ_pos ha F.μ_pos hL
  obtain ⟨C, hb⟩ := dilute_optimizer_bounded hρ F.γ_pos ha F.μ_pos hL heq
  let g := convect (uIso F.γ a) (uIso F.γ a)
  have hp : F.μ * gradSq G =
      pairing (shell a L) (fun x => F.ρf • g x) w := hweak w G hw
  have hmax := (heq w G hw hG).mpr
    ⟨1, one_ne_zero, Eventually.of_forall fun x => (one_smul ℝ (w x)).symm⟩
  change pairing (shell a L) (fun x => F.ρf • g x) w ^ 2 / (F.μ * gradSq G) =
    dilutePower F a * cInFull L at hmax
  rw [← hp, sq, mul_div_cancel_right₀ _ (mul_pos F.μ_pos hG).ne'] at hmax
  have hP : F.ρf * pairing (shell a L) g w = dilutePower F a * cInFull L := by
    rw [← hmax, hp]
    simp only [pairing, real_inner_smul_left, integral_const_mul]
  have hg : IntegrableOn (fun x => ⟪g x, w x⟫) (shell a L) volume := by
    by_contra h
    have hz : pairing (shell a L) g w = 0 := integral_undef h
    rw [hz, mul_zero] at hP
    exact (mul_pos hB hc).ne hP
  have hfactor := dilute_factor F hρ ha hG hc hmax
  let z := Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η
  filter_upwards [F.field, F.stokes, hNS, hnear] with t hu hs hns hn'
  obtain ⟨hloc, hper, hacc, hnav⟩ := hns
  obtain ⟨hball, hwall, hsep⟩ := hsh t
  obtain ⟨W, K, hW, hK, hsum⟩ := exists_shell_sum F.Lx_pos F.H_pos F.Lz_pos
    (F.arr t) ha hL F.μ_pos hball hwall hsep hw
  have hint (i : Fin N) :
      IntegrableOn (fun x => ⟪acc t ((F.arr t).center i + x), w x⟫) (shell a L) volume := by
    apply dilute_inner_integrable (f := fun x => acc t ((F.arr t).center i + x)) hw hb
    intro j
    exact dilute_local_translate (hloc j) _ a L
  have hterm (i : Fin N) :
      dilutePower F a * Real.sqrt (cInFull L) * z ≤
        F.ρf * pairing (shell a L) (fun x => acc t ((F.arr t).center i + x)) w := by
    have hrel : IntegrableOn (fun x => ⟪F.relConvect t i x, w x⟫) (shell a L) volume :=
      dilute_inner_integrable hw hb (dilute_rel_integrable F hu.1 i (hwall i))
    have herr := dilute_pairing_estimate ha hL hw (dV t i)
      (f := fun x => acc t ((F.arr t).center i + x)) (g := g) (u := F.relConvect t i)
      (hint i) hg hrel (hn' i).1 (hn' i).2
    calc
      _ = dilutePower F a * cInFull L -
          F.ρf * (2 * (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))) * Real.sqrt (gradSq G)) := by
        dsimp [z]
        linear_combination dilutePower F a * (Real.sq_sqrt hc.le) + 2 * η * hfactor
      _ ≤ _ := by
        rw [← hP]
        linarith only [mul_le_mul_of_nonneg_left herr hρ.le]
  have htotal : (N : ℝ) * (dilutePower F a * Real.sqrt (cInFull L) * z) ≤
      ∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x, W x⟫ := by
    rw [integral_const_mul, hsum (acc t) hloc hper hint, Finset.mul_sum]
    calc
      _ = ∑ _i : Fin N, dilutePower F a * Real.sqrt (cInFull L) * z := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hdual := dilute_dual_bound F (acc := acc) (dV := dV) (dL := dL)
    hu hs hacc hnav hW
  rw [hK, hmax] at hdual
  exact dilute_square_bound hn hB hc (dissip_nonneg F.μ_pos.le _ _) htotal hdual
private theorem dilute_average_lower {N : ℕ} (F : CouetteFlow N) {A D : ℝ}
    (hD : HasLongTimeAverage F.viscIn D) (hA : ∀ᵐ t, A ≤ F.viscIn t) :
    A ≤ D := by
  unfold HasLongTimeAverage at hD
  apply ge_of_tendsto hD
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hi : IntervalIntegrable (fun t => F.visc t - F.viscSt t) volume 0 T :=
    (F.int_visc T).sub (F.int_St T)
  have hin : IntegrableOn F.viscIn (Ioc 0 T) volume := by
    refine hi.1.congr ?_
    filter_upwards [ae_restrict_of_ae (thm5_i_orthogonal F)] with t ht
    change F.visc t - F.viscSt t = F.viscIn t
    linarith only [ht.2]
  have hconst : IntervalIntegrable (fun _ : ℝ => A) volume 0 T :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_of_le hT.le]
  calc
    A = T⁻¹ * ∫ _t in Ioc (0 : ℝ) T, A := by
      rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hT.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_ae hconst.1 hin (ae_restrict_of_ae hA)) (inv_nonneg.mpr hT.le)
private theorem dilute_ball_volume (x : E3) {a : ℝ} (ha : 0 < a) :
    vol (Metric.closedBall x a) = 4 * Real.pi / 3 * a ^ 3 := by
  have hπ := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hπ
  have hΓ : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hr : Real.pi ^ ((3 : ℝ) / 2) = Real.sqrt Real.pi ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hπ.le]
    norm_num
  have hq : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) =
      4 * Real.pi / 3 := by
    rw [pow_succ, Real.sq_sqrt hπ.le]
    field_simp
    <;> ring
  rw [vol, EuclideanSpace.volume_closedBall]
  simp (disch := positivity) only [Fintype.card_fin, Nat.cast_ofNat, hΓ, hr, hq,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofReal]
  <;> ring
private theorem dilute_phi {N : ℕ} (F : CouetteFlow N) {a L : ℝ}
    (ha : 0 < a) (hsh : F.HasShells a L) :
    F.phi = (N : ℝ) * (4 * Real.pi / 3 * a ^ 3) / F.V := by
  unfold CouetteFlow.phi SlabArrangement.phi CouetteFlow.V
  have hv (i : Fin N) : vol ((F.arr 0).B i) = 4 * Real.pi / 3 * a ^ 3 := by
    rw [(hsh 0).1 i, dilute_ball_volume _ ha]
  simp [hv]
private theorem dilute_normalize {N : ℕ} (hN : 0 < N) (F : CouetteFlow N) (hρ : 0 < F.ρf) {a L D b : ℝ}
    (ha : 0 < a) (hsh : F.HasShells a L)
    (hD : (N : ℝ) * dilutePower F a * b ≤ D) :
    b ≤ F.toViscosity D / (F.μ * F.phi * F.Rep a ^ 2) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hμ := F.μ_pos
  have hγ := F.γ_pos
  have hπ := Real.pi_pos
  have hV : 0 < F.V := mul_pos (mul_pos F.Lx_pos F.H_pos) F.Lz_pos
  have hR : 0 < F.Rep a := by
    unfold CouetteFlow.Rep
    positivity
  have hφ : 0 < F.phi := by
    rw [dilute_phi F ha hsh]
    positivity
  unfold CouetteFlow.toViscosity
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = (N : ℝ) * dilutePower F a * b := by
      rw [dilute_phi F ha hsh]
      unfold dilutePower
      field_simp
      <;> ring
    _ ≤ _ := hD
/-- The bound for one flow: with an error `η` in both dual norms the normalized inertial viscosity
is at least `(√c_in^full(L) - 2 √(3/(4π)) η)₊²`. -/
theorem thm5_iii_one_flow {N : ℕ} (hN : 0 < N) (F : CouetteFlow N) (hρ : 0 < F.ρf) {acc : ℝ → E3 → E3}
    {dV dL : ℝ → Fin N → E3} {a L η DIn : ℝ} (ha : 0 < a) (hL : 1 < L) (hη : 0 ≤ η)
    (hNS : F.SolvesNavierStokes acc dV dL) (hsh : F.HasShells a L)
    (hnear : F.IsNearIsolated acc dV a L η) (hIn : HasLongTimeAverage F.viscIn DIn) :
    max (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 ≤
      F.toViscosity DIn / (F.μ * F.phi * F.Rep a ^ 2) := by
  apply dilute_normalize hN F hρ ha hsh
  exact dilute_average_lower F hIn (dilute_instantaneous hN F hρ ha hL hη hNS hsh hnear)
private theorem dilute_small_error {c d : ℝ} (hc : 0 < c) (hd : d < c) :
    ∃ η : ℝ, 0 < η ∧
      d ≤ max (Real.sqrt c - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 := by
  let f : ℝ → ℝ := fun η =>
    max (Real.sqrt c - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hf₀ : f 0 = c := by
    simp [f, max_eq_left (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
  have hd₀ : d < f 0 := by rw [hf₀]; exact hd
  have he : ∀ᶠ η in 𝓝 (0 : ℝ), d < f η :=
    (hf.tendsto 0).eventually (Ioi_mem_nhds hd₀)
  have he' : ∀ᶠ η in 𝓝[>] (0 : ℝ), d < f η :=
    he.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hη'⟩ := (hp.and he').exists
  exact ⟨η, hη, hη'.le⟩
/-- Eq. (2.34): along a family of dilute flows, `Re_p → 0` first (index `n`) and distances between
the spheres and to the walls to infinity afterwards (index `k`), the inertial viscosity divided by
`μ₀ φ Re_p²` is in the limit at least `c_in^full(L) > 0`. The hypothesis `hnear` says that both dual
norms have upper limits for `n → ∞` that tend to zero with `k`. -/
theorem thm5_iii_dilute {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ}
    (F : ∀ k n, CouetteFlow (N k n)) (hN : ∀ k n, 0 < N k n) (hρ : ∀ k n, 0 < (F k n).ρf)
    (acc : κ → ν → ℝ → E3 → E3) (dV dL : ∀ k n, ℝ → Fin (N k n) → E3) (a : κ → ν → ℝ)
    (DIn : κ → ν → ℝ) {L : ℝ} (hL : 1 < L) (ha : ∀ k n, 0 < a k n)
    (hNS : ∀ k n, (F k n).SolvesNavierStokes (acc k n) (dV k n) (dL k n))
    (hsh : ∀ k n, (F k n).HasShells (a k n) L)
    (hnear : ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).IsNearIsolated (acc k n) (dV k n) (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n)) :
    0 < cInFull L ∧ ∀ ε > 0, ∀ᶠ k in l, ∀ᶠ n in l',
      cInFull L - ε ≤ (F k n).toViscosity (DIn k n) /
        ((F k n).μ * (F k n).phi * (F k n).Rep (a k n) ^ 2) := by
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  refine ⟨hc, ?_⟩
  intro ε hε
  obtain ⟨η, hη, hbound⟩ := dilute_small_error hc (sub_lt_self (cInFull L) hε)
  filter_upwards [hnear η hη] with k hk
  filter_upwards [hk] with n hn
  exact hbound.trans (thm5_iii_one_flow (hN k n) (F k n) (hρ k n) (ha k n) hL hη.le
    (hNS k n) (hsh k n) hn (hIn k n))
/-- The divergence: if the hypotheses hold for every shell radius `L > 1` (for each `L` from some `k`
on), the normalized inertial viscosity tends to infinity in the ordered limit. No finite coefficient
of `φ Re_p²` survives. -/
theorem thm5_iii_divergence {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ}
    (F : ∀ k n, CouetteFlow (N k n)) (hN : ∀ k n, 0 < N k n) (hρ : ∀ k n, 0 < (F k n).ρf)
    (acc : κ → ν → ℝ → E3 → E3) (dV dL : ∀ k n, ℝ → Fin (N k n) → E3) (a : κ → ν → ℝ)
    (DIn : κ → ν → ℝ) (ha : ∀ k n, 0 < a k n)
    (hNS : ∀ k n, (F k n).SolvesNavierStokes (acc k n) (dV k n) (dL k n))
    (hsh : ∀ L > 1, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).HasShells (a k n) L)
    (hnear : ∀ L > 1, ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l',
      (F k n).IsNearIsolated (acc k n) (dV k n) (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n)) :
    ∀ C : ℝ, ∀ᶠ k in l, ∀ᶠ n in l',
      C ≤ (F k n).toViscosity (DIn k n) /
        ((F k n).μ * (F k n).phi * (F k n).Rep (a k n) ^ 2) := by
  intro C
  obtain ⟨L, hL, hC⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (thm5_iii_unbounded.eventually (eventually_gt_atTop C))).exists
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  obtain ⟨η, hη, hbound⟩ := dilute_small_error hc hC
  filter_upwards [hsh L hL, hnear L hL η hη] with k hk hk'
  filter_upwards [hk, hk'] with n hs hn
  exact hbound.trans (thm5_iii_one_flow (hN k n) (F k n) (hρ k n) (ha k n) hL hη.le
    (hNS k n) hs hn (hIn k n))
end SuspensionViscosity