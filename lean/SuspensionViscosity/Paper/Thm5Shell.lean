-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.ShellSolution
public import SuspensionViscosity.Paper.Thm5Closed

/-!
# Theorem 5 (iii): the exact optimum over all test flows in a shell
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace ENNReal

set_option maxHeartbeats 1500000

private lemma shell_meas (a L : ℝ) : MeasurableSet (shell a L) := by
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

private lemma shell_dilation {a : ℝ} (ha : 0 < a) (L : ℝ) (x : E3) :
    a • x ∈ shell a L ↔ x ∈ shell 1 L := by
  simp only [shell, Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_one]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(mul_lt_mul_iff_right₀ ha).mp (by simpa using h₁),
      (mul_lt_mul_iff_right₀ ha).mp (by simpa [mul_comm] using h₂)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa using mul_lt_mul_of_pos_left h₁ ha,
      by simpa [mul_comm] using mul_lt_mul_of_pos_left h₂ ha⟩

private lemma shell_integral_dilation {a : ℝ} (ha : 0 < a) (f : E3 → ℝ) :
    (∫ x, f (a • x)) = (a ^ 3)⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul]
  simp [finrank_euclideanSpace, abs_inv, abs_pow, abs_of_pos ha, smul_eq_mul]

private lemma shell_integral_substitution {a : ℝ} (ha : 0 < a) (f : E3 → ℝ) :
    (∫ x, f x) = a ^ 3 * ∫ x, f (a • x) := by
  rw [shell_integral_dilation ha f, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'),
    one_mul]

private lemma shell_map_dilation {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      Measure.map (fun x : E3 => b • x) volume = c • (volume : Measure E3) := by
  rw [Measure.map_addHaar_smul] <;> try exact hb.ne'
  refine ⟨_, ?_, rfl⟩
  finiteness

private lemma shell_ae_dilation {b : ℝ} (hb : 0 < b) {P : E3 → Prop}
    (h : ∀ᵐ x ∂volume, P x) : ∀ᵐ x ∂volume, P (b • x) := by
  obtain ⟨c, _, hc⟩ := shell_map_dilation hb
  have hd : Measurable (fun x : E3 => b • x) := by fun_prop
  have ht : ∀ᵐ x ∂Measure.map (fun x : E3 => b • x) volume, P x := by
    rw [hc]
    rw [ae_iff] at h ⊢
    simp [Measure.smul_apply, h]
  exact ae_of_ae_map hd.aemeasurable ht

private lemma shell_memLp_dilation {b : ℝ} (hb : 0 < b) {f : E3 → ℝ}
    (hf : MemLp f 2 volume) :
    MemLp (fun x : E3 => f (b • x)) 2 volume := by
  obtain ⟨c, hc, hm⟩ := shell_map_dilation hb
  have hd : Measurable (fun x : E3 => b • x) := by fun_prop
  have ht : MemLp f 2 (Measure.map (fun x : E3 => b • x) volume) := by
    rw [hm]
    exact hf.smul_measure hc
  exact ht.comp_of_map hd.aemeasurable

private lemma shell_compact_comp (e : E3 ≃ₜ E3) {φ : E3 → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (φ ∘ e) := by
  change IsCompact (tsupport φ) at hc
  change IsCompact (tsupport (φ ∘ e))
  apply (hc.image e.symm.continuous).of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ (hc.image e.symm.continuous).isClosed
  intro x hx
  exact ⟨e x, subset_tsupport φ hx, e.symm_apply_apply x⟩

private lemma shell_h10_smul {S : Set E3} {u : E3 → E3} {G : E3 → M3}
    (hu : IsH10Sigma S u G) (r : ℝ) :
    IsH10Sigma S (fun x => r • u x) (fun x => r • G x) := by
  refine ⟨hu.weak.smul r, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hu.zero_off] with x hx
    intro h
    simp [hx h]
  · intro i
    simpa only [PiLp.smul_apply, smul_eq_mul] using (hu.l2_w i).const_mul r
  · intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul] using (hu.l2_G i j).const_mul r
  · unfold IsSolenoidal
    filter_upwards [hu.div] with x hx
    simp [Matrix.trace_smul, hx]

private lemma shell_h10_dilation {S T : Set E3} {u : E3 → E3} {G : E3 → M3}
    {b : ℝ} (hb : 0 < b) (hST : ∀ x : E3, b • x ∈ S ↔ x ∈ T)
    (hu : IsH10Sigma S u G) :
    IsH10Sigma T (fun x => u (b • x)) (fun x => b • G (b • x)) := by
  have hw : ∀ i, MemLp (fun x : E3 => u (b • x) i) 2 volume :=
    fun i => shell_memLp_dilation hb (hu.l2_w i)
  have hG : ∀ i j, MemLp (fun x : E3 => (b • G (b • x)) i j) 2 volume := by
    intro i j
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      (shell_memLp_dilation hb (hu.l2_G i j)).const_mul b
  refine ⟨⟨fun i => (hw i).locallyIntegrable (by norm_num),
    fun i j => (hG i j).locallyIntegrable (by norm_num), ?_⟩, ?_, hw, hG, ?_⟩
  · intro φ hφ hc i j
    let D : E3 →L[ℝ] E3 := b⁻¹ • ContinuousLinearMap.id ℝ E3
    let ψ : E3 → ℝ := φ ∘ D
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp D.contDiff
    have hψc : HasCompactSupport ψ := by
      let e : E3 ≃ₜ E3 :=
        { toFun := fun x => b⁻¹ • x
          invFun := fun x => b • x
          left_inv := by
            intro x
            simp [smul_smul, hb.ne']
          right_inv := by
            intro x
            simp [smul_smul, hb.ne']
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact shell_compact_comp e hc
    have hd (x : E3) :
        fderiv ℝ ψ (b • x) (basisVec j) =
          b⁻¹ * fderiv ℝ φ x (basisVec j) := by
      have hcomp := ((hφ.differentiable (by simp) (D (b • x))).hasFDerivAt.comp
        (b • x) D.hasFDerivAt).fderiv
      have he := congrArg (fun A : E3 →L[ℝ] ℝ => A (basisVec j)) hcomp
      simpa [ψ, D, smul_smul, hb.ne'] using he
    have hp (x : E3) : ψ (b • x) = φ x := by
      simp [ψ, D, smul_smul, hb.ne']
    calc
      (∫ x, u (b • x) i * fderiv ℝ φ x (basisVec j)) =
          b * ∫ x, u (b • x) i * fderiv ℝ ψ (b • x) (basisVec j) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards with x
            rw [hd]
            field_simp
      _ = b * ((b ^ 3)⁻¹ *
          ∫ x, u x i * fderiv ℝ ψ x (basisVec j)) := by
            rw [shell_integral_dilation hb
              (fun x => u x i * fderiv ℝ ψ x (basisVec j))]
      _ = -(b * ((b ^ 3)⁻¹ * ∫ x, G x i j * ψ x)) := by
            rw [hu.weak.parts ψ hψ hψc i j]
            ring
      _ = -(b * ∫ x, G (b • x) i j * ψ (b • x)) := by
            rw [shell_integral_dilation hb (fun x => G x i j * ψ x)]
      _ = - ∫ x, (b • G (b • x)) i j * φ x := by
            rw [← integral_const_mul]
            congr 1
            apply integral_congr_ae
            filter_upwards with x
            simp only [hp, Matrix.smul_apply, smul_eq_mul]
            ring
  · filter_upwards [shell_ae_dilation hb hu.zero_off] with x hx
    intro h
    exact hx (fun h' => h ((hST x).mp h'))
  · unfold IsSolenoidal
    filter_upwards [shell_ae_dilation hb hu.div] with x hx
    simp [Matrix.trace_smul, hx]

private lemma shell_uIso_dilation {a : ℝ} (ha : 0 < a) (γ : ℝ) (x : E3) :
    uIso γ a (a • x) = (γ * a) • uIso 1 1 x := by
  by_cases hx : x = 0
  · subst x
    simp [uIso]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  ext i
  simp only [uIso, norm_smul, Real.norm_eq_abs, abs_of_pos ha, PiLp.smul_apply,
    PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  <;> ring

private lemma shell_uIso_diff (γ a : ℝ) {x : E3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (uIso γ a) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn' : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x :=
    differentiableAt_id.norm ℝ hx
  have h₀ : DifferentiableAt ℝ (fun y : E3 => y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).differentiableAt
  have h₁ : DifferentiableAt ℝ (fun y : E3 => y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt
  unfold uIso
  fun_prop (disch := first | assumption | positivity)

private lemma shell_convect_dilation {a : ℝ} (ha : 0 < a) (γ : ℝ)
    {x : E3} (hx : x ≠ 0) :
    convect (uIso γ a) (uIso γ a) (a • x) =
      (γ ^ 2 * a) • convect (uIso 1 1) (uIso 1 1) x := by
  let D : E3 →L[ℝ] E3 := a • ContinuousLinearMap.id ℝ E3
  have hax : a • x ≠ 0 := smul_ne_zero ha.ne' hx
  have he : uIso γ a ∘ D = fun y => (γ * a) • uIso 1 1 y := by
    funext y
    exact shell_uIso_dilation ha γ y
  have h₁ : HasFDerivAt (uIso γ a ∘ D)
      ((γ * a) • fderiv ℝ (uIso 1 1) x) x := by
    rw [he]
    exact (shell_uIso_diff 1 1 hx).hasFDerivAt.const_smul (γ * a)
  have h₂ : HasFDerivAt (uIso γ a ∘ D)
      ((fderiv ℝ (uIso γ a) (a • x)).comp D) x :=
    (shell_uIso_diff γ a hax).hasFDerivAt.comp x D.hasFDerivAt
  have hd := congrArg (fun A : E3 →L[ℝ] E3 => A (uIso 1 1 x)) (h₁.unique h₂)
  change (γ * a) • fderiv ℝ (uIso 1 1) x (uIso 1 1 x) =
    fderiv ℝ (uIso γ a) (a • x) (a • uIso 1 1 x) at hd
  unfold convect
  rw [shell_uIso_dilation ha γ x, ← smul_smul, map_smul, ← hd, smul_smul]
  congr 1
  ring

private lemma shell_pairing_dilation {a : ℝ} (ha : 0 < a) (ρ γ L : ℝ)
    (v : E3 → E3) :
    pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v =
      a ^ 3 * ((ρ * (γ ^ 2 * a)) *
        pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1))
          (fun x => v (a • x))) := by
  classical
  unfold pairing
  rw [← integral_indicator (shell_meas a L), ← integral_indicator (shell_meas 1 L)]
  rw [shell_integral_substitution ha
    ((shell a L).indicator
      (fun x => ⟪ρ • convect (uIso γ a) (uIso γ a) x, v x⟫))]
  apply congrArg (fun z : ℝ => a ^ 3 * z)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ shell 1 L
  · have hx' : a • x ∈ shell a L := (shell_dilation ha L x).mpr hx
    have hn : x ≠ 0 := by
      intro hz
      have ht : 1 < ‖x‖ := hx.1
      norm_num [hz] at ht
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    simp only [shell_convect_dilation ha γ hn, real_inner_smul_left]
    ring
  · have hx' : a • x ∉ shell a L := fun h => hx ((shell_dilation ha L x).mp h)
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]

private lemma shell_pairing_smul (S : Set E3) (f u : E3 → E3) (r : ℝ) :
    pairing S f (fun x => r • u x) = r * pairing S f u := by
  unfold pairing
  simp only [inner_smul_right, integral_const_mul]

private lemma shell_scaled_solution {ρ γ a μ L : ℝ}
    (ha : 0 < a) (hμ : 0 < μ) (hL : 1 < L) :
    ∃ w G, IsH10Sigma (shell a L) w G ∧
      (∀ v Gv, IsH10Sigma (shell a L) v Gv →
        μ * ∫ x, frob (G x) (Gv x) =
          pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v) ∧
      pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) w =
        4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L := by
  classical
  let W : E3 → E3 := fun x => if x ∈ shell 1 L then wShell L x else 0
  obtain ⟨H, hH⟩ := wShell_mem hL
  change IsH10Sigma (shell 1 L) W H at hH
  let k := ρ * γ ^ 2 * a ^ 3 / μ
  let w : E3 → E3 := fun x => k • W (a⁻¹ • x)
  let G : E3 → M3 := fun x => k • (a⁻¹ • H (a⁻¹ • x))
  have hinv (x : E3) : a⁻¹ • x ∈ shell 1 L ↔ x ∈ shell a L := by
    simpa [smul_smul, ha.ne'] using (shell_dilation ha L (a⁻¹ • x)).symm
  have hw : IsH10Sigma (shell a L) w G :=
    shell_h10_smul (shell_h10_dilation (inv_pos.mpr ha) hinv hH) k
  refine ⟨w, G, hw, ?_, ?_⟩
  · intro v Gv hv
    have hv' := shell_h10_dilation ha (shell_dilation ha L) hv
    have hweak := shell_weak_form (w := W) hL hH hv'
    rw [shell_pairing_dilation ha ρ γ L v, ← hweak]
    rw [shell_integral_substitution ha (fun x => frob (G x) (Gv x))]
    rw [mul_left_comm μ]
    apply congrArg (fun z : ℝ => a ^ 3 * z)
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hg : G (a • x) = k • (a⁻¹ • H x) := by
      dsimp [G]
      rw [inv_smul_smul₀ ha.ne']
    rw [hg]
    simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [k]
    field_simp
    <;> ring
  · have hw1 : (fun x => w (a • x)) = fun x => k • W x := by
      funext x
      dsimp [w]
      rw [inv_smul_smul₀ ha.ne']
    have hwork :
        pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) W =
          4 * Real.pi / 3 * cInFull L := by
      rw [← wShell_work hL]
      unfold pairing
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (shell_meas 1 L)] with x hx
      simp [W, hx]
    rw [shell_pairing_dilation ha ρ γ L w, hw1, shell_pairing_smul, hwork]
    dsimp [k]
    field_simp
    <;> ring

private lemma shell_frob_nonneg (A : M3) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma shell_frob_eq_zero {A : M3} (h : frob A A = 0) : A = 0 := by
  unfold frob at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j))).mp h
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (A i j))).mp (hi i (Finset.mem_univ i))
  exact mul_self_eq_zero.mp (hj j (Finset.mem_univ j))

private lemma shell_frob_integrable {S : Set E3} {u v : E3 → E3} {G K : E3 → M3}
    (hu : IsH10Sigma S u G) (hv : IsH10Sigma S v K) :
    Integrable (fun x => frob (G x) (K x)) volume := by
  unfold frob
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ =>
      (hu.l2_G i j).integrable_mul (hv.l2_G i j)

private lemma shell_residual_formula {S : Set E3} {u v : E3 → E3} {G K : E3 → M3}
    (hu : IsH10Sigma S u G) (hv : IsH10Sigma S v K) (r : ℝ) :
    Integrable (fun x => frob (K x + (-r) • G x) (K x + (-r) • G x)) volume ∧
      gradSq (fun x => K x + (-r) • G x) =
        gradSq K - 2 * r * (∫ x, frob (G x) (K x)) + r ^ 2 * gradSq G := by
  have hK := shell_frob_integrable hv hv
  have hG := shell_frob_integrable hu hu
  have hGK := shell_frob_integrable hu hv
  have he :
      (fun x => frob (K x + (-r) • G x) (K x + (-r) • G x)) =
        fun x => frob (K x) (K x) - 2 * r * frob (G x) (K x) +
          r ^ 2 * frob (G x) (G x) := by
    funext x
    simp only [frob, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hsub : Integrable
      (fun x => frob (K x) (K x) - 2 * r * frob (G x) (K x)) volume :=
    hK.sub (hGK.const_mul (2 * r))
  constructor
  · rw [he]
    exact hsub.add (hG.const_mul (r ^ 2))
  · unfold gradSq
    rw [he, integral_add hsub (hG.const_mul (r ^ 2)),
      integral_sub hK (hGK.const_mul (2 * r)), integral_const_mul, integral_const_mul]

private lemma shell_gradSq_zero {G : E3 → M3}
    (hi : Integrable (fun x => frob (G x) (G x)) volume)
    (h : gradSq G = 0) : ∀ᵐ x ∂volume, G x = 0 := by
  have hz : (fun x => frob (G x) (G x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => shell_frob_nonneg (G x)) hi).mp h
  filter_upwards [hz] with x hx
  exact shell_frob_eq_zero hx

private lemma shell_integrable_bounded_support {f : E3 → ℝ} {R : ℝ}
    (hf : LocallyIntegrable f volume)
    (hb : ∀ᵐ x ∂volume, f x ≠ 0 → ‖x‖ ≤ R) :
    Integrable f volume := by
  have hi := (hf.integrableOn_isCompact
    (isCompact_closedBall (0 : E3) R)).integrable_indicator measurableSet_closedBall
  apply hi.congr
  filter_upwards [hb] with x hx
  by_cases h : f x = 0
  · simp [Set.indicator, h]
  · rw [Set.indicator_of_mem]
    simpa [Metric.mem_closedBall] using hx h

private lemma shell_translate_deriv {f : E3 → ℝ} {R : ℝ}
    (hf : Integrable f volume)
    (hb : ∀ᵐ x ∂volume, f x ≠ 0 → ‖x‖ ≤ R)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f x * φ (x + s • e))
      (∫ x, f x * fderiv ℝ φ (x + t • e) e) t := by
  let F : ℝ → E3 → ℝ := fun s x => f x * φ (x + s • e)
  let D : ℝ → E3 → ℝ := fun s x => f x * fderiv ℝ φ (x + s • e) e
  have hd : Continuous (fun y => fderiv ℝ φ y e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF (s : ℝ) : AEStronglyMeasurable (F s) volume := by
    have hc : Continuous (fun x : E3 => φ (x + s • e)) :=
      hφ.continuous.comp (continuous_id.add continuous_const)
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hD : AEStronglyMeasurable (D t) volume := by
    have hc : Continuous (fun x : E3 => fderiv ℝ φ (x + t • e) e) :=
      hd.comp (continuous_id.add continuous_const)
    exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hc₁ : Continuous (fun x : E3 => φ (x + t • e)) :=
    hφ.continuous.comp (continuous_id.add continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hc₁.continuousOn
  have hi : Integrable (F t) volume := by
    refine (hf.norm.mul_const C).mono' (hF t) ?_
    filter_upwards [hb] with x hx
    by_cases h : f x = 0
    · simp [F, h]
    · have hx' : x ∈ Metric.closedBall (0 : E3) R := by
        simpa [Metric.mem_closedBall] using hx h
      simpa only [F, norm_mul] using
        mul_le_mul_of_nonneg_left (hC x hx') (norm_nonneg (f x))
  have hc₂ : Continuous (fun z : ℝ × E3 => fderiv ℝ φ (z.2 + z.1 • e) e) :=
    hd.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_closedBall (0 : E3) R)).exists_bound_of_continuousOn hc₂.continuousOn
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t 1, ‖D s x‖ ≤ ‖f x‖ * B := by
    filter_upwards [hb] with x hx
    intro s hs
    by_cases h : f x = 0
    · simp [D, h]
    · have hx' : x ∈ Metric.closedBall (0 : E3) R := by
        simpa [Metric.mem_closedBall] using hx h
      have hs' : s ∈ Metric.closedBall t 1 := Metric.ball_subset_closedBall hs
      have hh := hB (s, x) ⟨hs', hx'⟩
      simpa only [D, norm_mul] using
        mul_le_mul_of_nonneg_left hh (norm_nonneg (f x))
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun z => F z x) (D s x) s := by
    filter_upwards with x
    intro s _
    have hline : HasDerivAt (fun z : ℝ => x + z • e) e s := by
      simpa using (((hasDerivAt_id' s).smul_const e).const_add x)
    have hcomp := (hφ.differentiable (by simp) (x + s • e)).hasFDerivAt.comp_hasDerivAt
      s hline
    exact hcomp.const_mul (f x)
  have hn : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds _ zero_lt_one
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall hF
  first
  | exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun x => ‖f x‖ * B)
      hn hm hi hD hbound (hf.norm.mul_const B) hdiff).2
  | exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun x => ‖f x‖ * B)
      zero_lt_one hm hi hD hbound (hf.norm.mul_const B) hdiff).2

private lemma shell_zero_grad_test {u : E3 → E3} {G : E3 → M3} {R : ℝ}
    (hu : IsWeakGrad u G)
    (hb : ∀ᵐ x ∂volume, u x ≠ 0 → ‖x‖ ≤ R)
    (hz : ∀ᵐ x ∂volume, G x = 0)
    (i : Fin 3) (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, u x i * φ x) = 0 := by
  let e := basisVec 0
  let f : E3 → ℝ := fun x => u x i
  have hb' : ∀ᵐ x ∂volume, f x ≠ 0 → ‖x‖ ≤ R := by
    filter_upwards [hb] with x hx
    intro h
    exact hx (by
      intro he
      exact h (by simp [f, he]))
  have hf : Integrable f volume :=
    shell_integrable_bounded_support (hu.locInt_u i) hb'
  let J : ℝ → ℝ := fun t => ∫ x, f x * φ (x + t • e)
  have hJ (t : ℝ) : HasDerivAt J 0 t := by
    have hder := shell_translate_deriv hf hb' hφ e t
    have hzero : (∫ x, f x * fderiv ℝ φ (x + t • e) e) = 0 := by
      let ψ : E3 → ℝ := fun y => φ (y + t • e)
      have hψ : ContDiff ℝ ∞ ψ :=
        hφ.comp (contDiff_id.add contDiff_const)
      have hψc : HasCompactSupport ψ :=
        shell_compact_comp (Homeomorph.addRight (t • e)) hc
      have hd (x : E3) :
          fderiv ℝ ψ x e = fderiv ℝ φ (x + t • e) e := by
        have hline : HasFDerivAt (fun y : E3 => y + t • e)
            (ContinuousLinearMap.id ℝ E3) x :=
          (hasFDerivAt_id x).add_const _
        have he := ((hφ.differentiable (by simp) (x + t • e)).hasFDerivAt.comp
          x hline).fderiv
        exact congrArg (fun A : E3 →L[ℝ] ℝ => A e) he
      calc
        (∫ x, f x * fderiv ℝ φ (x + t • e) e) =
            ∫ x, u x i * fderiv ℝ ψ x (basisVec 0) := by
              apply integral_congr_ae
              filter_upwards with x
              change u x i * _ = u x i * fderiv ℝ ψ x e
              rw [hd]
        _ = - ∫ x, G x i 0 * ψ x := hu.parts ψ hψ hψc i 0
        _ = 0 := by
              have he : (∫ x, G x i 0 * ψ x) = 0 := by
                rw [← integral_zero (α := E3) (μ := volume) (G := ℝ)]
                apply integral_congr_ae
                filter_upwards [hz] with x hx
                simp [hx]
              rw [he, neg_zero]
    rw [hzero] at hder
    exact hder
  have hconst : ∀ s t : ℝ, J s = J t :=
    is_const_of_deriv_eq_zero (fun t => (hJ t).differentiableAt)
      (fun t => (hJ t).deriv)
  change IsCompact (tsupport φ) at hc
  obtain ⟨A, hA⟩ := hc.isBounded.exists_norm_le
  let t := |A| + |R| + 1
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have he : ‖e‖ = 1 := by simp [e, basisVec]
  have hJt : J t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hb'] with x hx
    by_cases h : f x = 0
    · simp [h]
    · have hp : φ (x + t • e) = 0 := by
        by_contra hn
        have h₁ := hA (x + t • e) (subset_tsupport φ hn)
        have h₂ : ‖t • e‖ ≤ ‖x + t • e‖ + ‖x‖ := by
          simpa using norm_sub_le (x + t • e) x
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, he, mul_one] at h₂
        have h₃ := hx h
        dsimp [t] at h₂
        linarith [le_abs_self A, le_abs_self R]
      simp [hp]
  have hJ0 := (hconst 0 t).trans hJt
  simpa [J, f] using hJ0

private lemma shell_zero_grad_field {u : E3 → E3} {G : E3 → M3} {R : ℝ}
    (hu : IsWeakGrad u G)
    (hb : ∀ᵐ x ∂volume, u x ≠ 0 → ‖x‖ ≤ R)
    (hz : ∀ᵐ x ∂volume, G x = 0) :
    ∀ᵐ x ∂volume, u x = 0 := by
  let K : E3 → M3 := fun x => Matrix.of fun i _ => u x i
  have hk : IsWeakGrad (fun _ => (0 : E3)) K := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa using (locallyIntegrable_const (μ := (volume : Measure E3)) (0 : ℝ))
    · intro i j
      exact hu.locInt_u i
    · intro φ hφ hc i j
      have hh := shell_zero_grad_test hu hb hz i φ hφ hc
      simp [K, hh]
  have hzero : IsWeakGrad (fun _ => (0 : E3)) (fun _ => (0 : M3)) := by
    simpa using hu.smul (0 : ℝ)
  filter_upwards [hk.unique hzero] with x hx
  ext i
  have hi := congrArg (fun A : M3 => A i 0) hx
  simpa [K] using hi

private lemma shell_proportional_grad {S : Set E3} {w v : E3 → E3} {G K : E3 → M3}
    (hw : IsH10Sigma S w G) (hv : IsH10Sigma S v K) {r : ℝ}
    (he : v =ᵐ[volume] fun x => r • w x) :
    K =ᵐ[volume] fun x => r • G x := by
  have hr := hw.weak.smul r
  have hv' : IsWeakGrad v (fun x => r • G x) := by
    refine ⟨hv.weak.locInt_u, hr.locInt_G, ?_⟩
    intro φ hφ hc i j
    rw [← hr.parts φ hφ hc i j]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  exact hv.weak.unique hv'

private lemma shell_gradSq_smul_ae {G K : E3 → M3} {r : ℝ}
    (he : K =ᵐ[volume] fun x => r • G x) :
    gradSq K = r ^ 2 * gradSq G := by
  unfold gradSq
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma shell_pairing_smul_ae {S : Set E3} {f w v : E3 → E3} {r : ℝ}
    (he : v =ᵐ[volume] fun x => r • w x) :
    pairing S f v = r * pairing S f w := by
  rw [← shell_pairing_smul]
  unfold pairing
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [hx]

private lemma shell_quotient {a L μ V : ℝ} {f w : E3 → E3} {G : E3 → M3}
    (hμ : 0 < μ) (hV : 0 < V) (hw : IsH10Sigma (shell a L) w G)
    (hweak : ∀ v K, IsH10Sigma (shell a L) v K →
      μ * ∫ x, frob (G x) (K x) = pairing (shell a L) f v)
    (hwork : pairing (shell a L) f w = V)
    (v : E3 → E3) (K : E3 → M3) (hv : IsH10Sigma (shell a L) v K)
    (hK : 0 < gradSq K) :
    pairing (shell a L) f v ^ 2 / (μ * gradSq K) ≤ V ∧
      (pairing (shell a L) f v ^ 2 / (μ * gradSq K) = V ↔
        ∃ r : ℝ, r ≠ 0 ∧ v =ᵐ[volume] fun x => r • w x) := by
  let p := pairing (shell a L) f v
  let r := p / V
  let R : E3 → M3 := fun x => K x + (-r) • G x
  have hE : μ * gradSq G = V := (hweak w G hw).trans hwork
  have hP : μ * (∫ x, frob (G x) (K x)) = p := hweak v K hv
  have hr : r * V = p := div_mul_cancel₀ p hV.ne'
  obtain ⟨hRi, hR⟩ := shell_residual_formula hw hv r
  have hid : μ * V * gradSq R = V * (μ * gradSq K) - p ^ 2 := by
    dsimp only [R]
    rw [hR]
    linear_combination (r ^ 2 * V) * hE - (2 * r * V) * hP + (r * V - p) * hr
  have hnonneg : 0 ≤ gradSq R :=
    integral_nonneg fun x => shell_frob_nonneg (R x)
  have hden : 0 < μ * gradSq K := mul_pos hμ hK
  change p ^ 2 / (μ * gradSq K) ≤ V ∧
    (p ^ 2 / (μ * gradSq K) = V ↔ _)
  constructor
  · apply (div_le_iff₀ hden).mpr
    exact sub_nonneg.mp (hid ▸ mul_nonneg (mul_pos hμ hV).le hnonneg)
  · constructor
    · intro heq
      have heq' := (div_eq_iff hden.ne').mp heq
      have hp : p ≠ 0 := by
        intro h
        have hh : 0 < V * (μ * gradSq K) := mul_pos hV hden
        rw [← heq', h] at hh
        norm_num at hh
      have hR0 : gradSq R = 0 := by
        have hh : μ * V * gradSq R = 0 := by
          rw [hid, heq', sub_self]
        exact (mul_eq_zero.mp hh).resolve_left (mul_pos hμ hV).ne'
      have hz : ∀ᵐ x ∂volume, R x = 0 := shell_gradSq_zero hRi hR0
      have hu := hv.weak.add (hw.weak.smul (-r))
      have hb : ∀ᵐ x ∂volume, v x + (-r) • w x ≠ 0 → ‖x‖ ≤ L * a := by
        filter_upwards [hv.zero_off, hw.zero_off] with x hx hy
        intro h
        by_contra! hlt
        have hn : x ∉ shell a L := fun hmem => (not_lt_of_ge hlt.le) hmem.2
        exact h (by simp [hx hn, hy hn])
      have hu0 := shell_zero_grad_field hu hb hz
      refine ⟨r, div_ne_zero hp hV.ne', ?_⟩
      filter_upwards [hu0] with x hx
      apply sub_eq_zero.mp
      simpa [sub_eq_add_neg] using hx
    · rintro ⟨s, hs, he⟩
      have hKe := shell_proportional_grad hw hv he
      have hKs := shell_gradSq_smul_ae hKe
      have hps : p = s * V := by
        dsimp only [p]
        rw [shell_pairing_smul_ae (S := shell a L) (f := f) he, hwork]
      have hden' : μ * gradSq K = s ^ 2 * V := by
        rw [hKs, ← hE]
        ring
      rw [hps, hden']
      field_simp

private lemma shell_cInFull_pos {L : ℝ} (hL : 1 < L) : 0 < cInFull L := by
  have h := thm5_iii_channels_pos hL
  unfold cInFull
  linarith

/-- The exact optimum. For the convective force `f = ρ (u⁰·∇)u⁰` of the isolated sphere there is a
flow `w ∈ H¹₀,σ` of the shell that solves the Stokes problem with force `f` weakly, and
`⟨f, v⟩² / (μ ‖∇v‖²)` over all `v ∈ H¹₀,σ`, `v ≠ 0`, has the maximum
`(4π/3) a³ μ γ² Re² c_in^full(L)` with `Re = ρ γ a² / μ`. The maximum is attained exactly at the
nonzero multiples of `w`. -/
theorem thm5_iii_shell_optimum {ρ γ a μ L : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hμ : 0 < μ)
    (hL : 1 < L) :
    ∃ w G, IsH10Sigma (shell a L) w G ∧ 0 < gradSq G ∧
      (∀ v Gv, IsH10Sigma (shell a L) v Gv →
        μ * ∫ x, frob (G x) (Gv x) =
          pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v) ∧
      IsGreatest {q | ∃ v Gv, IsH10Sigma (shell a L) v Gv ∧ 0 < gradSq Gv ∧
          q = pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v ^ 2 /
            (μ * gradSq Gv)}
        (4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L) ∧
      (∀ v Gv, IsH10Sigma (shell a L) v Gv → 0 < gradSq Gv →
        (pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v ^ 2 /
            (μ * gradSq Gv) =
          4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L ↔
        ∃ r : ℝ, r ≠ 0 ∧ v =ᵐ[volume] fun x => r • w x)) := by
  let f : E3 → E3 := fun x => ρ • convect (uIso γ a) (uIso γ a) x
  let V := 4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L
  have hc := shell_cInFull_pos hL
  have hV : 0 < V := by
    dsimp [V]
    positivity
  obtain ⟨w, G, hw, hweak, hwork⟩ :=
    shell_scaled_solution (ρ := ρ) (γ := γ) ha hμ hL
  have hE : μ * gradSq G = V := (hweak w G hw).trans hwork
  have hG : 0 < gradSq G := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hμ.le hn
    rw [hE] at hh
    exact hV.not_ge hh
  have hq := shell_quotient (f := f) hμ hV hw hweak hwork
  refine ⟨w, G, hw, hG, hweak, ?_, ?_⟩
  · constructor
    · refine ⟨w, G, hw, hG, ?_⟩
      exact ((hq w G hw hG).2.mpr
        ⟨1, one_ne_zero, Eventually.of_forall (fun x => (one_smul ℝ (w x)).symm)⟩).symm
    · intro q hq'
      obtain ⟨v, K, hv, hK, rfl⟩ := hq'
      exact (hq v K hv hK).1
  · intro v K hv hK
    exact (hq v K hv hK).2

end SuspensionViscosity
