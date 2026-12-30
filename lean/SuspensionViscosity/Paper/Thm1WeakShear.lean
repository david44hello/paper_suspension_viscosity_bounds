-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
/-!
# Theorem 1 (iii): the variational principle for weak shear

Everything is at one phase `s` of the cell. Rates are divided by the shear rate `γ`: `cH` is `C : Ê`,
`Udot` is `∂ₜU/γ` and `vH` is `v_aff/γ`. The admissible set may have several components that persist and
carry fixed masses.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
namespace PhaseSlice
variable {N : ℕ} {κ : Type*} [Fintype κ] (S : PhaseSlice N κ)
private def weight (k : κ) (Q : Cfg N) : ℝ :=
  S.massC k / S.Zc k * Real.exp (-S.U Q / S.kT)
private lemma compact_dom : IsCompact (closure S.dom) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin 3 => ℝ)
  let b : Fin N × Fin 3 → ℝ := fun i => S.Lb i.2
  have hc : IsCompact (e.symm '' Icc (0 : Fin N × Fin 3 → ℝ) b) :=
    isCompact_Icc.image e.symm.continuous
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro Q hQ
  refine ⟨e Q, ⟨?_, ?_⟩, e.symm_apply_apply Q⟩
  · intro i
    exact (S.dom_sub hQ i).1
  · intro i
    exact (S.dom_sub hQ i).2.le
private lemma dom_ae : ∀ᵐ Q ∂volume.restrict S.dom, Q ∈ closure S.dom := by
  filter_upwards [ae_restrict_mem S.dom_meas] with Q hQ
  exact subset_closure hQ
private lemma bd_ae : ∀ᵐ Q ∂S.bd, Q ∈ closure S.dom := by
  exact ae_iff.mpr S.bd_sub
private lemma cont_dom {u : Cfg N → ℝ} (hu : Continuous u) :
    IntegrableOn u S.dom volume :=
  (hu.locallyIntegrable.integrableOn_isCompact S.compact_dom).mono_set subset_closure
private lemma cont_bd {u : Cfg N → ℝ} (hu : Continuous u) :
    Integrable (fun Q => u Q * S.vH Q) S.bd := by
  obtain ⟨C, hC⟩ := S.compact_dom.exists_bound_of_continuousOn hu.continuousOn
  refine (S.vH_int.norm.const_mul C).mono'
    (hu.aestronglyMeasurable.mul S.vH_int.aestronglyMeasurable) ?_
  filter_upwards [S.bd_ae] with Q hQ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC Q hQ) (norm_nonneg _)
private lemma mixed_meas {E : Type*} [MeasurableSpace E]
    (u : κ → Cfg N → E) (hu : ∀ k, Measurable (u k)) :
    Measurable (fun Q => u (S.comp Q) Q) := by
  intro s hs
  have he : (fun Q => u (S.comp Q) Q) ⁻¹' s =
      ⋃ k, ({Q | S.comp Q = k} ∩ (u k ⁻¹' s)) := by
    ext Q
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k => (S.comp_meas k).inter (hu k hs)
private lemma mixed_int {μ : Measure (Cfg N)} (u : κ → Cfg N → ℝ)
    (hu : ∀ k, Integrable (u k) μ) :
    Integrable (fun Q => u (S.comp Q) Q) μ := by
  classical
  have he : (fun Q => u (S.comp Q) Q) =
      fun Q => ∑ k, {X | S.comp X = k}.indicator (u k) Q := by
    funext Q
    simp [Set.indicator]
  rw [he]
  exact integrable_finsetSum _ fun k _ => (hu k).indicator (S.comp_meas k)
private lemma mixed_dom (u : κ → Cfg N → ℝ) (hu : ∀ k, Continuous (u k)) :
    IntegrableOn (fun Q => u (S.comp Q) Q) S.dom volume :=
  S.mixed_int u fun k => S.cont_dom (hu k)
private lemma mixed_bd (u : κ → Cfg N → ℝ) (hu : ∀ k, Continuous (u k)) :
    Integrable (fun Q => u (S.comp Q) Q * S.vH Q) S.bd :=
  S.mixed_int (fun k Q => u k Q * S.vH Q) fun k => S.cont_bd (hu k)
private lemma split_integral {μ : Measure (Cfg N)} {u : Cfg N → ℝ}
    (hu : Integrable u μ) :
    (∫ Q, u Q ∂μ) = ∑ k, ∫ Q in {Q | S.comp Q = k}, u Q ∂μ := by
  classical
  have he : u = fun Q => ∑ k, {X | S.comp X = k}.indicator u Q := by
    funext Q
    simp [Set.indicator]
  calc
    _ = ∫ Q, ∑ k, {X | S.comp X = k}.indicator u Q ∂μ := by
      exact congrArg (fun v => ∫ Q, v Q ∂μ) he
    _ = _ := by
      rw [integral_finsetSum _ fun k _ => hu.indicator (S.comp_meas k)]
      exact Finset.sum_congr rfl fun k _ => integral_indicator (S.comp_meas k)
private lemma split_dom {u : Cfg N → ℝ} (hu : IntegrableOn u S.dom volume) :
    (∫ Q in S.dom, u Q) = ∑ k, ∫ Q in S.domC k, u Q := by
  rw [S.split_integral hu]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.restrict_restrict (S.comp_meas k), inter_comm]
  rfl
private lemma exp_cont : Continuous (fun Q => Real.exp (-S.U Q / S.kT)) := by
  have hu := S.U_smooth.continuous
  fun_prop
private lemma weight_cont (k : κ) : Continuous (S.weight k) :=
  continuous_const.mul S.exp_cont
lemma Zc_pos (k : κ) : 0 < S.Zc k := by
  have hi : IntegrableOn (fun Q => Real.exp (-S.U Q / S.kT)) (S.domC k) volume :=
    (S.cont_dom S.exp_cont).mono_set inter_subset_left
  unfold Zc
  rw [integral_pos_iff_support_of_nonneg (fun Q => (Real.exp_pos _).le) hi]
  simpa [Function.support, Real.exp_ne_zero, domC] using S.vol_comp k
private lemma PsiEq_pos (Q : Cfg N) : 0 < S.PsiEq Q :=
  mul_pos (div_pos (S.massC_pos _) (S.Zc_pos _)) (Real.exp_pos _)
private lemma PsiEq_meas : Measurable S.PsiEq :=
  S.mixed_meas S.weight fun k => (S.weight_cont k).measurable
private lemma cont_cfg {u : Cfg N → Cfg N}
    (hu : ∀ i, Continuous (fun Q => u Q i)) : Continuous u := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin 3 => ℝ)
  have h : Continuous (fun Q => e (u Q)) := continuous_pi hu
  have h2 := e.symm.continuous.comp h
  have he : (⇑e.symm ∘ fun Q => e (u Q)) = u := funext fun Q => e.symm_apply_apply (u Q)
  rwa [he] at h2
private lemma meas_cfg {u : Cfg N → Cfg N}
    (hu : ∀ i, Measurable (fun Q => u Q i)) : Measurable u := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin 3 => ℝ)
  have h : Measurable (fun Q => e (u Q)) := measurable_pi_iff.mpr hu
  have h2 := e.symm.continuous.measurable.comp h
  have he : (⇑e.symm ∘ fun Q => e (u Q)) = u := funext fun Q => e.symm_apply_apply (u Q)
  rwa [he] at h2
private lemma grad_cont {u : Cfg N → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradX S.Fi u) := by
  apply cont_cfg
  intro i
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const
private lemma mob_continuous {u : Cfg N → Cfg N} (hu : Continuous u) :
    Continuous (fun Q => mulC (S.Mob Q) (u Q)) := by
  have hm := S.Mob_cont
  apply cont_cfg
  intro i
  change Continuous (fun Q => ∑ j, S.Mob Q i j * u Q j)
  fun_prop
private lemma mob_measurable {u : Cfg N → Cfg N} (hu : Measurable u) :
    Measurable (fun Q => mulC (S.Mob Q) (u Q)) := by
  have hm := S.Mob_cont.measurable
  apply meas_cfg
  intro i
  change Measurable (fun Q => ∑ j, S.Mob Q i j * u Q j)
  fun_prop
private lemma eqDot_int (f : κ → Cfg N → ℝ) (hf : S.IsTestFamily f) :
    IntegrableOn (fun Q => S.eqDot Q * f (S.comp Q) Q) S.dom volume := by
  refine S.mixed_dom (fun k Q =>
    -S.weight k Q * (S.Udot Q / S.kT + S.ZdotC k / S.Zc k) * f k Q) ?_
  intro k
  exact ((S.weight_cont k).neg.mul
    ((S.Udot_cont.div_const _).add continuous_const)).mul (hf k).1.continuous
private lemma center_correction (f : κ → Cfg N → ℝ) (hf : S.IsTestFamily f) :
    (∫ Q in S.dom, (S.ZdotC (S.comp Q) / S.Zc (S.comp Q)) *
      (S.PsiEq Q * f (S.comp Q) Q)) =
    -S.kT⁻¹ * (∫ Q in S.dom, S.PsiEq Q * S.meanC f (S.comp Q) * S.Udot Q) -
      ∫ Q, S.PsiEq Q * S.meanC f (S.comp Q) * S.vH Q ∂S.bd := by
  have hi₁ : IntegrableOn (fun Q => (S.ZdotC (S.comp Q) / S.Zc (S.comp Q)) *
      (S.PsiEq Q * f (S.comp Q) Q)) S.dom volume :=
    S.mixed_dom (fun k Q => (S.ZdotC k / S.Zc k) * (S.weight k Q * f k Q))
      fun k => continuous_const.mul ((S.weight_cont k).mul (hf k).1.continuous)
  have hi₂ : IntegrableOn (fun Q => S.PsiEq Q * S.meanC f (S.comp Q) * S.Udot Q)
      S.dom volume :=
    S.mixed_dom (fun k Q => S.weight k Q * S.meanC f k * S.Udot Q)
      fun k => ((S.weight_cont k).mul continuous_const).mul S.Udot_cont
  have hi₃ : Integrable (fun Q => S.PsiEq Q * S.meanC f (S.comp Q) * S.vH Q) S.bd :=
    S.mixed_bd (fun k Q => S.weight k Q * S.meanC f k)
      fun k => (S.weight_cont k).mul continuous_const
  rw [S.split_dom hi₁, S.split_dom hi₂, S.split_integral hi₃,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : MeasurableSet (S.domC k) := S.dom_meas.inter (S.comp_meas k)
  have h₁ : (∫ Q in S.domC k, (S.ZdotC (S.comp Q) / S.Zc (S.comp Q)) *
      (S.PsiEq Q * f (S.comp Q) Q)) =
      (S.ZdotC k / S.Zc k) * ∫ Q in S.domC k, S.PsiEq Q * f k Q := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hk] with Q hQ
    have he : S.comp Q = k := hQ.2
    rw [he]
  have h₂ : (∫ Q in S.domC k, S.PsiEq Q * S.meanC f (S.comp Q) * S.Udot Q) =
      (S.massC k / S.Zc k * S.meanC f k) *
        ∫ Q in S.domC k, Real.exp (-S.U Q / S.kT) * S.Udot Q := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hk] with Q hQ
    have he : S.comp Q = k := hQ.2
    unfold PsiEq
    rw [he]
    ring
  have h₃ : (∫ Q in {Q | S.comp Q = k},
      S.PsiEq Q * S.meanC f (S.comp Q) * S.vH Q ∂S.bd) =
      (S.massC k / S.Zc k * S.meanC f k) *
        ∫ Q in {Q | S.comp Q = k}, Real.exp (-S.U Q / S.kT) * S.vH Q ∂S.bd := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (S.comp_meas k)] with Q hQ
    have he : S.comp Q = k := hQ
    unfold PsiEq
    rw [he]
    ring
  rw [h₁, h₂, h₃]
  unfold meanC ZdotC
  field_simp [(S.massC_pos k).ne', (S.Zc_pos k).ne', S.kT_pos.ne']
  <;> ring
private lemma shear_eq (f : κ → Cfg N → ℝ) (hf : S.IsTestFamily f) :
    S.shearFun f = S.V⁻¹ *
      ((∫ Q in S.dom, S.PsiEq Q * ⟪S.cH Q, S.testGrad f Q⟫) +
       (∫ Q, S.PsiEq Q * f (S.comp Q) Q * S.vH Q ∂S.bd) -
       ∫ Q in S.dom, S.eqDot Q * f (S.comp Q) Q) := by
  have hu : IntegrableOn (fun Q => S.PsiEq Q * f (S.comp Q) Q * S.Udot Q)
      S.dom volume :=
    S.mixed_dom (fun k Q => S.weight k Q * f k Q * S.Udot Q)
      fun k => ((S.weight_cont k).mul (hf k).1.continuous).mul S.Udot_cont
  have hm : IntegrableOn (fun Q => S.PsiEq Q * S.meanC f (S.comp Q) * S.Udot Q)
      S.dom volume :=
    S.mixed_dom (fun k Q => S.weight k Q * S.meanC f k * S.Udot Q)
      fun k => ((S.weight_cont k).mul continuous_const).mul S.Udot_cont
  have hv : Integrable (fun Q => S.PsiEq Q * f (S.comp Q) Q * S.vH Q) S.bd :=
    S.mixed_bd (fun k Q => S.weight k Q * f k Q)
      fun k => (S.weight_cont k).mul (hf k).1.continuous
  have hw : Integrable (fun Q => S.PsiEq Q * S.meanC f (S.comp Q) * S.vH Q) S.bd :=
    S.mixed_bd (fun k Q => S.weight k Q * S.meanC f k)
      fun k => (S.weight_cont k).mul continuous_const
  have hz : IntegrableOn (fun Q => (S.ZdotC (S.comp Q) / S.Zc (S.comp Q)) *
      (S.PsiEq Q * f (S.comp Q) Q)) S.dom volume :=
    S.mixed_dom (fun k Q => (S.ZdotC k / S.Zc k) * (S.weight k Q * f k Q))
      fun k => continuous_const.mul ((S.weight_cont k).mul (hf k).1.continuous)
  have hd : (∫ Q in S.dom, S.eqDot Q * f (S.comp Q) Q) =
      -S.kT⁻¹ * (∫ Q in S.dom, S.PsiEq Q * f (S.comp Q) Q * S.Udot Q) -
      ∫ Q in S.dom, (S.ZdotC (S.comp Q) / S.Zc (S.comp Q)) *
        (S.PsiEq Q * f (S.comp Q) Q) := by
    rw [← integral_const_mul, ← integral_sub (hu.const_mul _) hz]
    apply integral_congr_ae
    filter_upwards with Q
    unfold eqDot
    ring
  have hcu : (∫ Q in S.dom, S.PsiEq Q *
      (f (S.comp Q) Q - S.meanC f (S.comp Q)) * S.Udot Q) =
      (∫ Q in S.dom, S.PsiEq Q * f (S.comp Q) Q * S.Udot Q) -
      ∫ Q in S.dom, S.PsiEq Q * S.meanC f (S.comp Q) * S.Udot Q := by
    rw [← integral_sub hu hm]
    apply integral_congr_ae
    filter_upwards with Q
    ring
  have hcv : (∫ Q, S.PsiEq Q *
      (f (S.comp Q) Q - S.meanC f (S.comp Q)) * S.vH Q ∂S.bd) =
      (∫ Q, S.PsiEq Q * f (S.comp Q) Q * S.vH Q ∂S.bd) -
      ∫ Q, S.PsiEq Q * S.meanC f (S.comp Q) * S.vH Q ∂S.bd := by
    rw [← integral_sub hv hw]
    apply integral_congr_ae
    filter_upwards with Q
    ring
  unfold shearFun
  rw [hcu, hcv, hd, S.center_correction f hf, mul_inv]
  ring
private lemma mulC_smul (A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
    (a : ℝ) (x : Cfg N) : mulC A (a • x) = a • mulC A x := by
  ext i
  simp [mulC, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]
private lemma inner_mulC (A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
    (x y : Cfg N) :
    ⟪x, mulC A y⟫ = ∑ i, x i * ∑ j, A i j * y j := by
  simp [PiLp.inner_apply, Real.inner_apply, mulC, mul_comm]
private lemma mob_symm (Q x y : Cfg N) :
    ⟪x, mulC (S.Mob Q) y⟫ = ⟪y, mulC (S.Mob Q) x⟫ := by
  have hs : (S.Mob Q)ᴴ = S.Mob Q := (S.Mob_psd Q).isHermitian
  have he (i j : Fin N × Fin 3) : S.Mob Q i j = S.Mob Q j i := by
    simpa using congrArg (fun A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ =>
      A j i) hs
  rw [inner_mulC, inner_mulC]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he j i]
  ring
private lemma mob_nonneg (Q x : Cfg N) : 0 ≤ ⟪x, mulC (S.Mob Q) x⟫ := by
  rw [inner_mulC]
  simpa [dotProduct, Matrix.mulVec, star_trivial] using
    (S.Mob_psd Q).dotProduct_mulVec_nonneg (fun i => x i)
private lemma mob_inv_left (Q x : Cfg N) (hQ : Q ∈ S.dom) :
    mulC (S.Mob Q)⁻¹ (mulC (S.Mob Q) x) = x := by
  have hu : IsUnit (S.Mob Q).det :=
    isUnit_iff_ne_zero.mpr (S.Mob_pos Q hQ).det_pos.ne'
  change WithLp.toLp 2 ((S.Mob Q)⁻¹ *ᵥ ((S.Mob Q) *ᵥ (fun i => x i))) = x
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
private lemma mob_inv_right (Q x : Cfg N) (hQ : Q ∈ S.dom) :
    mulC (S.Mob Q) (mulC (S.Mob Q)⁻¹ x) = x := by
  have hu : IsUnit (S.Mob Q).det :=
    isUnit_iff_ne_zero.mpr (S.Mob_pos Q hQ).det_pos.ne'
  change WithLp.toLp 2 ((S.Mob Q) *ᵥ ((S.Mob Q)⁻¹ *ᵥ (fun i => x i))) = x
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
private def form (Q x y : Cfg N) : ℝ :=
  S.PsiEq Q * ⟪x, mulC (S.Mob Q) y⟫
private def pairing (x y : Cfg N → Cfg N) : ℝ :=
  ∫ Q in S.dom, S.form Q (x Q) (y Q)
private def FiniteEnergy (x : Cfg N → Cfg N) : Prop :=
  Measurable x ∧ IntegrableOn (fun Q => S.form Q (x Q) (x Q)) S.dom volume
private lemma form_nonneg (Q x : Cfg N) : 0 ≤ S.form Q x x :=
  mul_nonneg (S.PsiEq_pos Q).le (S.mob_nonneg Q x)
private lemma form_symm (Q x y : Cfg N) : S.form Q x y = S.form Q y x := by
  unfold form
  rw [S.mob_symm Q x y]
private lemma form_sub (Q x y z : Cfg N) :
    S.form Q (x - y) z = S.form Q x z - S.form Q y z := by
  unfold form
  rw [inner_sub_left, mul_sub]
private lemma form_smul (Q x y : Cfg N) (a : ℝ) :
    S.form Q (a • x) y = a * S.form Q x y := by
  unfold form
  rw [real_inner_smul_left]
  ring
private lemma form_shift (Q x y : Cfg N) (a : ℝ) :
    S.form Q (x - a • y) (x - a • y) =
      S.form Q x x - 2 * a * S.form Q x y + a ^ 2 * S.form Q y y := by
  rw [S.form_sub, S.form_smul, S.form_symm Q x (x - a • y),
    S.form_sub, S.form_smul, S.form_symm Q y (x - a • y),
    S.form_sub, S.form_smul, S.form_symm Q y x]
  ring
private lemma form_bound (Q x y : Cfg N) :
    |S.form Q x y| ≤ S.form Q x x + S.form Q y y := by
  have hp := S.form_nonneg Q (x - (1 : ℝ) • y)
  have hm := S.form_nonneg Q (x - (-1 : ℝ) • y)
  rw [S.form_shift] at hp hm
  have hx := S.form_nonneg Q x
  have hy := S.form_nonneg Q y
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma mixed_energy (u : κ → Cfg N → Cfg N) (hu : ∀ k, Continuous (u k)) :
    S.FiniteEnergy (fun Q => u (S.comp Q) Q) := by
  refine ⟨S.mixed_meas u fun k => (hu k).measurable, ?_⟩
  refine S.mixed_dom (fun k Q =>
    S.weight k Q * ⟪u k Q, mulC (S.Mob Q) (u k Q)⟫) ?_
  intro k
  exact (S.weight_cont k).mul ((hu k).inner (S.mob_continuous (hu k)))
private lemma test_energy (f : κ → Cfg N → ℝ) (hf : S.IsTestFamily f) :
    S.FiniteEnergy (S.testGrad f) :=
  S.mixed_energy (fun k => gradX S.Fi (f k)) fun k => S.grad_cont ((hf k).1.of_le (by simp))
private def componentRatio (a : ℝ) (p : Cfg N → ℝ) (k : κ) (Q : Cfg N) : Cfg N :=
  a⁻¹ • gradX S.Fi (fun X => p X * (S.Zc k / S.massC k) * Real.exp (S.U X / S.kT)) Q
private lemma componentRatio_cont (a : ℝ) {p : Cfg N → ℝ}
    (hp : ContDiff ℝ 1 p) (k : κ) : Continuous (S.componentRatio a p k) := by
  have hu := S.U_smooth
  have hc : ContDiff ℝ 1
      (fun X => p X * (S.Zc k / S.massC k) * Real.exp (S.U X / S.kT)) := by
    fun_prop
  exact (S.grad_cont hc).const_smul a⁻¹
private lemma ratio_energy (a : ℝ) {p : Cfg N → ℝ} (hp : ContDiff ℝ 1 p) :
    S.FiniteEnergy (S.ratioGrad a p) :=
  S.mixed_energy (S.componentRatio a p) (S.componentRatio_cont a hp)
private lemma cross_int {x y : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) :
    IntegrableOn (fun Q => S.form Q (x Q) (y Q)) S.dom volume := by
  have hm : Measurable (fun Q => S.form Q (x Q) (y Q)) :=
    S.PsiEq_meas.mul (hx.1.inner (S.mob_measurable hy.1))
  refine (hx.2.add hy.2).mono' hm.aestronglyMeasurable ?_
  filter_upwards with Q
  rw [Real.norm_eq_abs]
  exact S.form_bound Q (x Q) (y Q)
private lemma shift_energy {x y : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) (a : ℝ) : S.FiniteEnergy (x - a • y) := by
  refine ⟨hx.1.sub (measurable_const.smul hy.1), ?_⟩
  have hi := (hx.2.sub ((S.cross_int hx hy).const_mul (2 * a))).add
    (hy.2.const_mul (a ^ 2))
  apply hi.congr
  filter_upwards with Q
  exact (S.form_shift Q (x Q) (y Q) a).symm
private lemma sub_energy {x y : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) : S.FiniteEnergy (x - y) := by
  simpa using S.shift_energy hx hy 1
private lemma scale_energy {x : Cfg N → Cfg N} (hx : S.FiniteEnergy x) (a : ℝ) :
    S.FiniteEnergy (a • x) := by
  refine ⟨measurable_const.smul hx.1, ?_⟩
  apply (hx.2.const_mul (a ^ 2)).congr
  filter_upwards with Q
  change a ^ 2 * S.form Q (x Q) (x Q) = S.form Q (a • x Q) (a • x Q)
  rw [S.form_smul, S.form_symm Q (x Q) (a • x Q), S.form_smul]
  ring
private lemma pairing_nonneg (x : Cfg N → Cfg N) : 0 ≤ S.pairing x x :=
  integral_nonneg fun Q => S.form_nonneg Q (x Q)
private lemma pairing_symm (x y : Cfg N → Cfg N) :
    S.pairing x y = S.pairing y x := by
  apply integral_congr_ae
  filter_upwards with Q
  exact S.form_symm Q (x Q) (y Q)
private lemma pairing_scale (x y : Cfg N → Cfg N) (a : ℝ) :
    S.pairing (a • x) y = a * S.pairing x y := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Q
  exact S.form_smul Q (x Q) (y Q) a
private lemma pairing_scale_sq (x : Cfg N → Cfg N) (a : ℝ) :
    S.pairing (a • x) (a • x) = a ^ 2 * S.pairing x x := by
  rw [S.pairing_scale, S.pairing_symm x (a • x), S.pairing_scale]
  ring
private lemma pairing_sub {x y z : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) (hz : S.FiniteEnergy z) :
    S.pairing (x - y) z = S.pairing x z - S.pairing y z := by
  unfold pairing
  rw [← integral_sub (S.cross_int hx hz) (S.cross_int hy hz)]
  apply integral_congr_ae
  filter_upwards with Q
  exact S.form_sub Q (x Q) (y Q) (z Q)
private lemma pairing_shift {x y : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) (a : ℝ) :
    S.pairing (x - a • y) (x - a • y) =
      S.pairing x x - 2 * a * S.pairing x y + a ^ 2 * S.pairing y y := by
  unfold pairing
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub hx.2 ((S.cross_int hx hy).const_mul (2 * a)),
    ← integral_add (show Integrable (fun Q => S.form Q (x Q) (x Q) - 2 * a * S.form Q (x Q) (y Q))
      (volume.restrict S.dom) from hx.2.sub ((S.cross_int hx hy).const_mul (2 * a)))
      (hy.2.const_mul (a ^ 2))]
  apply integral_congr_ae
  filter_upwards with Q
  exact S.form_shift Q (x Q) (y Q) a
private lemma pairing_diff {x y : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) :
    S.pairing (x - y) (x - y) =
      S.pairing x x - 2 * S.pairing x y + S.pairing y y := by
  simpa using S.pairing_shift hx hy 1
private lemma scalar_cs {x y z : ℝ} (hy : 0 ≤ y)
    (h : ∀ a : ℝ, 0 ≤ x - 2 * a * z + a ^ 2 * y) : z ^ 2 ≤ x * y := by
  rcases hy.eq_or_lt with he | he
  · subst y
    by_cases hz : z = 0
    · simp [hz]
    · have hh := h ((x + 1) / (2 * z))
      have hid : 2 * ((x + 1) / (2 * z)) * z = x + 1 := by
        field_simp
      rw [hid] at hh
      linarith
  · have hh := mul_nonneg (h (z / y)) he.le
    have hid : (x - 2 * (z / y) * z + (z / y) ^ 2 * y) * y =
        x * y - z ^ 2 := by
      field_simp
      <;> ring
    rw [hid] at hh
    linarith
private lemma pairing_cs {x y : Cfg N → Cfg N} (hx : S.FiniteEnergy x)
    (hy : S.FiniteEnergy y) :
    S.pairing x y ^ 2 ≤ S.pairing x x * S.pairing y y := by
  apply scalar_cs (S.pairing_nonneg y)
  intro a
  rw [← S.pairing_shift hx hy a]
  exact S.pairing_nonneg _
private lemma pairing_tendsto {x : ℕ → Cfg N → Cfg N} {g y : Cfg N → Cfg N}
    (hx : ∀ n, S.FiniteEnergy (x n)) (hg : S.FiniteEnergy g)
    (hy : S.FiniteEnergy y)
    (hl : Tendsto (fun n => S.pairing (x n - g) (x n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => S.pairing (x n) y) atTop (𝓝 (S.pairing g y)) := by
  have hzero : Tendsto (fun n => S.pairing (x n - g) (x n - g) * S.pairing y y)
      atTop (𝓝 0) := by
    simpa using hl.mul_const (S.pairing y y)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hzero.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  have hc := S.pairing_cs (S.sub_energy (hx n) hg) hy
  rw [S.pairing_sub (hx n) hg hy] at hc
  rw [Real.dist_eq]
  have hs := lt_of_le_of_lt hc hn
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
private lemma energy_tendsto {x : ℕ → Cfg N → Cfg N} {g : Cfg N → Cfg N}
    (hx : ∀ n, S.FiniteEnergy (x n)) (hg : S.FiniteEnergy g)
    (hl : Tendsto (fun n => S.pairing (x n - g) (x n - g)) atTop (𝓝 0)) :
    Tendsto (fun n => S.pairing (x n) (x n)) atTop (𝓝 (S.pairing g g)) := by
  have hc := S.pairing_tendsto hx hg hg hl
  have ht := (hl.add (hc.const_mul 2)).sub_const (S.pairing g g)
  have he : (fun n => S.pairing (x n - g) (x n - g) +
      2 * S.pairing (x n) g - S.pairing g g) =
      (fun n => S.pairing (x n) (x n)) := by
    funext n
    rw [S.pairing_diff (hx n) hg]
    ring
  have he' : 0 + 2 * S.pairing g g - S.pairing g g = S.pairing g g := by ring
  rw [he, he'] at ht
  exact ht
private lemma weighted_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : ℕ → X → ℝ} {B L : ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hv : ∀ n, Integrable (v n) μ)
    (hb : Tendsto (fun n => ∫ x, |v n x| ∂μ) atTop (𝓝 B))
    (hl : Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 L))
    (he : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |u n x - v n x| ≤ ε * |v n x|) :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 L) := by
  have hz : Tendsto (fun n => (∫ x, u n x ∂μ) - ∫ x, v n x ∂μ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hB : 0 < |B| + 1 := by positivity
    have hδ : 0 < ε / (|B| + 1) := div_pos hε hB
    have hlt : B < |B| + 1 := by linarith [le_abs_self B]
    filter_upwards [he _ hδ, hb.eventually (gt_mem_nhds hlt)] with n hn hn'
    rw [Real.dist_eq, sub_zero, ← integral_sub (hu n) (hv n)]
    calc
      _ ≤ ∫ x, |u n x - v n x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ε / (|B| + 1) * |v n x| ∂μ :=
        integral_mono_ae ((hu n).sub (hv n)).abs ((hv n).abs.const_mul _) hn
      _ = ε / (|B| + 1) * ∫ x, |v n x| ∂μ := integral_const_mul _ _
      _ < ε / (|B| + 1) * (|B| + 1) := mul_lt_mul_of_pos_left hn' hδ
      _ = ε := div_mul_cancel₀ _ hB.ne'
  simpa only [sub_add_cancel, zero_add] using hz.add hl
private lemma density_limit {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ}
    (h : S.WeakShearFamily gd Psi dtPsi)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |Psi n Q / S.PsiEq Q - 1| ≤ ε)
    {μ : Measure (Cfg N)} (hμ : ∀ᵐ Q ∂μ, Q ∈ closure S.dom)
    (u : Cfg N → ℝ) (hu : ∀ n, Integrable (fun Q => Psi n Q * u Q) μ)
    (hv : Integrable (fun Q => S.PsiEq Q * u Q) μ) :
    Tendsto (fun n => ∫ Q, Psi n Q * u Q ∂μ) atTop
      (𝓝 (∫ Q, S.PsiEq Q * u Q ∂μ)) := by
  refine weighted_limit (v := fun _ Q => S.PsiEq Q * u Q)
    (B := ∫ Q, |S.PsiEq Q * u Q| ∂μ) hu (fun _ => hv)
    tendsto_const_nhds tendsto_const_nhds ?_
  intro ε hε
  filter_upwards [ha ε hε] with n hn
  filter_upwards [hμ] with Q hQ
  have he : Psi n Q * u Q - S.PsiEq Q * u Q =
      (Psi n Q / S.PsiEq Q - 1) * (S.PsiEq Q * u Q) := by
    field_simp [(S.PsiEq_pos Q).ne']
    <;> ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hn Q hQ) (abs_nonneg _)
private lemma inverse_uniform {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ}
    (h : S.WeakShearFamily gd Psi dtPsi)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |Psi n Q / S.PsiEq Q - 1| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |S.PsiEq Q / Psi n Q - 1| ≤ ε := by
  intro ε hε
  filter_upwards [ha (min (1 / 2) (ε / 2)) (by positivity)] with n hn
  intro Q hQ
  let r := Psi n Q / S.PsiEq Q
  have hr : 0 < r := div_pos (h.pos n Q) (S.PsiEq_pos Q)
  have h₁ : |r - 1| ≤ 1 / 2 := (hn Q hQ).trans (min_le_left _ _)
  have h₂ : |r - 1| ≤ ε / 2 := (hn Q hQ).trans (min_le_right _ _)
  have h₃ : 1 / 2 ≤ r := by linarith [(abs_le.mp h₁).1]
  have he : S.PsiEq Q / Psi n Q - 1 = -(r - 1) / r := by
    dsimp [r]
    field_simp [(h.pos n Q).ne', (S.PsiEq_pos Q).ne']
    <;> ring
  rw [he, abs_div, abs_neg, abs_of_pos hr, div_le_iff₀ hr]
  nlinarith
private lemma gradient_identity {a : ℝ} (ha : 0 < a) {p : Cfg N → ℝ}
    (hp : ContDiff ℝ 1 p) (hp' : ∀ Q, 0 < p Q) (Q : Cfg N) :
    gradX S.Fi (fun X => S.kT * Real.log (p X) + S.U X) Q =
      (a * (S.PsiEq Q / p Q)) • (S.kT • S.ratioGrad a p Q) := by
  let c := S.Zc (S.comp Q) / S.massC (S.comp Q)
  have hpu := (hp.differentiable (by simp) Q).hasFDerivAt
  have hu := (S.U_smooth.differentiable (by simp) Q).hasFDerivAt
  have hlog := ((hpu.log (hp' Q).ne').const_smul S.kT).add hu
  have hr := (hpu.const_smul c).mul ((hu.const_smul S.kT⁻¹).exp)
  have he₁ : (fun X => S.kT * Real.log (p X) + S.U X) =
      (S.kT • fun x => Real.log (p x)) + S.U := by
    funext X
    simp
  have he₂ : (fun X => p X * (S.Zc (S.comp Q) / S.massC (S.comp Q)) *
      Real.exp (S.U X / S.kT)) =
      (c • p) * fun x => Real.exp ((S.kT⁻¹ • S.U) x) := by
    funext X
    simp [c, div_eq_inv_mul, mul_comm]
  ext i
  simp only [ratioGrad, gradX, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
  rw [he₁, he₂, hlog.fderiv, hr.fderiv]
  simp [
    smul_eq_mul, PsiEq, c, neg_div, Real.exp_neg, div_eq_inv_mul]
  field_simp [ha.ne', (hp' Q).ne', S.kT_pos.ne', (S.massC_pos _).ne',
    (S.Zc_pos _).ne', Real.exp_ne_zero]
  <;> ring
private def scaledRatio (a : ℝ) (p : Cfg N → ℝ) : Cfg N → Cfg N :=
  S.kT • S.ratioGrad a p
private lemma scaled_energy (a : ℝ) {p : Cfg N → ℝ} (hp : ContDiff ℝ 1 p) :
    S.FiniteEnergy (S.scaledRatio a p) :=
  S.scale_energy (S.ratio_energy a hp) S.kT
private lemma scaled_convergence {gd : ℕ → ℝ} {Psi : ℕ → Cfg N → ℝ}
    {gh : Cfg N → Cfg N}
    (hb : Tendsto (fun n => S.pairing (S.ratioGrad (gd n) (Psi n) - gh)
      (S.ratioGrad (gd n) (Psi n) - gh)) atTop (𝓝 0)) :
    Tendsto (fun n => S.pairing (S.scaledRatio (gd n) (Psi n) - S.kT • gh)
      (S.scaledRatio (gd n) (Psi n) - S.kT • gh)) atTop (𝓝 0) := by
  have ht := hb.const_mul (S.kT ^ 2)
  simpa only [scaledRatio, ← smul_sub, S.pairing_scale_sq, mul_zero] using ht
private lemma weak_scaled {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ}
    (h : S.WeakShearFamily gd Psi dtPsi)
    (f : κ → Cfg N → ℝ) (hf : S.IsTestFamily f) (n : ℕ) :
    S.pairing (S.scaledRatio (gd n) (Psi n)) (S.testGrad f) =
      (∫ Q in S.dom, Psi n Q * ⟪S.cH Q, S.testGrad f Q⟫) +
      (∫ Q, Psi n Q * (f (S.comp Q) Q * S.vH Q) ∂S.bd) -
      (∫ Q in S.dom, S.eqDot Q * f (S.comp Q) Q) -
      (gd n)⁻¹ * ∫ Q in S.dom, f (S.comp Q) Q * (dtPsi n Q - gd n * S.eqDot Q) := by
  let t := S.testGrad f
  let r := S.scaledRatio (gd n) (Psi n)
  have hi : IntegrableOn (fun Q => Psi n Q * ⟪S.cH Q, t Q⟫) S.dom volume :=
    S.mixed_dom (fun k Q => Psi n Q * ⟪S.cH Q, gradX S.Fi (f k) Q⟫)
      fun k => (h.smooth n).continuous.mul (S.cH_cont.inner (S.grad_cont ((hf k).1.of_le (by simp))))
  have hj : IntegrableOn (fun Q => S.form Q (r Q) (t Q)) S.dom volume :=
    S.cross_int (S.scaled_energy _ (h.smooth n)) (S.test_energy f hf)
  have hd : IntegrableOn (fun Q => dtPsi n Q * f (S.comp Q) Q) S.dom volume :=
    S.mixed_dom (fun k Q => dtPsi n Q * f k Q)
      fun k => (h.dt_cont n).mul (hf k).1.continuous
  have hflux : (∫ Q in S.dom, ⟪Psi n Q • (gd n • S.cH Q - mulC (S.Mob Q)
      (gradX S.Fi (fun X => S.kT * Real.log (Psi n X) + S.U X) Q)), t Q⟫) =
      gd n * ((∫ Q in S.dom, Psi n Q * ⟪S.cH Q, t Q⟫) - S.pairing r t) := by
    unfold pairing
    rw [← integral_sub hi hj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with Q
    rw [S.gradient_identity (h.gd_pos n) (h.smooth n) (h.pos n) Q]
    change ⟪Psi n Q • (gd n • S.cH Q -
      mulC (S.Mob Q) ((gd n * (S.PsiEq Q / Psi n Q)) • r Q)), t Q⟫ = _
    rw [mulC_smul, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (t Q) (mulC (S.Mob Q) (r Q))]
    unfold form
    rw [S.mob_symm Q (t Q) (r Q)]
    field_simp [(h.pos n Q).ne']
    <;> ring
  have hbd : (∫ Q, Psi n Q * (gd n * S.vH Q) * f (S.comp Q) Q ∂S.bd) =
      gd n * ∫ Q, Psi n Q * (f (S.comp Q) Q * S.vH Q) ∂S.bd := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with Q
    ring
  have hdt : (∫ Q in S.dom, f (S.comp Q) Q * (dtPsi n Q - gd n * S.eqDot Q)) =
      (∫ Q in S.dom, dtPsi n Q * f (S.comp Q) Q) -
      gd n * ∫ Q in S.dom, S.eqDot Q * f (S.comp Q) Q := by
    rw [← integral_const_mul, ← integral_sub hd ((S.eqDot_int f hf).const_mul _)]
    apply integral_congr_ae
    filter_upwards with Q
    ring
  have hw := h.weak n f hf
  change (∫ Q in S.dom, dtPsi n Q * f (S.comp Q) Q) =
    (∫ Q in S.dom, ⟪Psi n Q • (gd n • S.cH Q - mulC (S.Mob Q)
      (gradX S.Fi (fun X => S.kT * Real.log (Psi n X) + S.U X) Q)), t Q⟫)
      + _ at hw
  rw [hflux, hbd] at hw
  rw [hdt, hw]
  change S.pairing r t = (∫ Q in S.dom, Psi n Q * ⟪S.cH Q, t Q⟫) + _ - _ - _
  field_simp [(h.gd_pos n).ne']
  <;> ring
private lemma limit_equation {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ}
    (h : S.WeakShearFamily gd Psi dtPsi)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |Psi n Q / S.PsiEq Q - 1| ≤ ε)
    {gh : Cfg N → Cfg N} (hg : S.FiniteEnergy gh)
    (hb : Tendsto (fun n => S.pairing (S.ratioGrad (gd n) (Psi n) - gh)
      (S.ratioGrad (gd n) (Psi n) - gh)) atTop (𝓝 0))
    (hc : ∀ f, S.IsTestFamily f → Tendsto (fun n => (gd n)⁻¹ *
      ∫ Q in S.dom, f (S.comp Q) Q * (dtPsi n Q - gd n * S.eqDot Q)) atTop (𝓝 0)) :
    ∀ f, S.IsTestFamily f →
      S.V⁻¹ * S.pairing (S.kT • gh) (S.testGrad f) = S.shearFun f := by
  intro f hf
  have h₁ : Tendsto (fun n => ∫ Q in S.dom, Psi n Q * ⟪S.cH Q, S.testGrad f Q⟫)
      atTop (𝓝 (∫ Q in S.dom, S.PsiEq Q * ⟪S.cH Q, S.testGrad f Q⟫)) := by
    refine S.density_limit h ha S.dom_ae (fun Q => ⟪S.cH Q, S.testGrad f Q⟫) ?_ ?_
    · intro n
      exact S.mixed_dom (fun k Q => Psi n Q * ⟪S.cH Q, gradX S.Fi (f k) Q⟫)
        fun k => (h.smooth n).continuous.mul (S.cH_cont.inner (S.grad_cont ((hf k).1.of_le (by simp))))
    · exact S.mixed_dom (fun k Q => S.weight k Q * ⟪S.cH Q, gradX S.Fi (f k) Q⟫)
        fun k => (S.weight_cont k).mul (S.cH_cont.inner (S.grad_cont ((hf k).1.of_le (by simp))))
  have h₂ : Tendsto (fun n => ∫ Q, Psi n Q * (f (S.comp Q) Q * S.vH Q) ∂S.bd)
      atTop (𝓝 (∫ Q, S.PsiEq Q * (f (S.comp Q) Q * S.vH Q) ∂S.bd)) := by
    refine S.density_limit h ha S.bd_ae (fun Q => f (S.comp Q) Q * S.vH Q) ?_ ?_
    · intro n
      simpa only [mul_assoc] using
        S.mixed_bd (fun k Q => Psi n Q * f k Q)
          (fun k => (h.smooth n).continuous.mul (hf k).1.continuous)
    · simpa only [mul_assoc, weight, PsiEq] using
        S.mixed_bd (fun k Q => S.weight k Q * f k Q)
          (fun k => (S.weight_cont k).mul (hf k).1.continuous)
  have hp := S.pairing_tendsto
    (fun n => S.scaled_energy (gd n) (h.smooth n))
    (S.scale_energy hg S.kT) (S.test_energy f hf) (S.scaled_convergence hb)
  have hr := ((h₁.add h₂).sub_const
    (∫ Q in S.dom, S.eqDot Q * f (S.comp Q) Q)).sub (hc f hf)
  have he := tendsto_nhds_unique hp
    (hr.congr' (Eventually.of_forall fun n => (S.weak_scaled h f hf n).symm))
  rw [S.shear_eq f hf, he, sub_zero]
  simp only [mul_assoc]
private lemma production_scaled {a : ℝ} (ha : 0 < a) {p : Cfg N → ℝ}
    (hp : ContDiff ℝ 1 p) (hp' : ∀ Q, 0 < p Q) :
    S.production p / a ^ 2 =
      ∫ Q in S.dom, (S.PsiEq Q / p Q) *
        S.form Q (S.scaledRatio a p Q) (S.scaledRatio a p Q) := by
  unfold production
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with Q
  rw [S.gradient_identity ha hp hp' Q, mulC_smul,
    real_inner_smul_left, real_inner_smul_right]
  unfold form scaledRatio
  simp only [Pi.smul_apply]
  field_simp [ha.ne', (hp' Q).ne']
  <;> ring
private lemma production_integrable (a : ℝ) {p : Cfg N → ℝ}
    (hp : ContDiff ℝ 1 p) (hp' : ∀ Q, 0 < p Q) :
    IntegrableOn (fun Q => (S.PsiEq Q / p Q) *
      S.form Q (S.scaledRatio a p Q) (S.scaledRatio a p Q)) S.dom volume := by
  let u : κ → Cfg N → Cfg N := fun k Q => S.kT • S.componentRatio a p k Q
  have hu (k : κ) : Continuous (u k) :=
    (S.componentRatio_cont a hp k).const_smul S.kT
  refine S.mixed_dom (fun k Q => (S.weight k Q / p Q) *
    (S.weight k Q * ⟪u k Q, mulC (S.Mob Q) (u k Q)⟫)) ?_
  intro k
  exact ((S.weight_cont k).div hp.continuous (fun Q => (hp' Q).ne')).mul
    ((S.weight_cont k).mul ((hu k).inner (S.mob_continuous (hu k))))
private lemma production_limit {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ}
    (h : S.WeakShearFamily gd Psi dtPsi)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |Psi n Q / S.PsiEq Q - 1| ≤ ε)
    {gh : Cfg N → Cfg N} (hg : S.FiniteEnergy gh)
    (hb : Tendsto (fun n => S.pairing (S.ratioGrad (gd n) (Psi n) - gh)
      (S.ratioGrad (gd n) (Psi n) - gh)) atTop (𝓝 0)) :
    Tendsto (fun n => S.production (Psi n) / (gd n) ^ 2) atTop
      (𝓝 (S.pairing (S.kT • gh) (S.kT • gh))) := by
  let r := fun n => S.scaledRatio (gd n) (Psi n)
  let v := fun n Q => S.form Q (r n Q) (r n Q)
  let u := fun n Q => (S.PsiEq Q / Psi n Q) * v n Q
  have hv (n : ℕ) : IntegrableOn (v n) S.dom volume :=
    (S.scaled_energy (gd n) (h.smooth n)).2
  have hu (n : ℕ) : IntegrableOn (u n) S.dom volume :=
    S.production_integrable (gd n) (h.smooth n) (h.pos n)
  have hl : Tendsto (fun n => ∫ Q in S.dom, v n Q) atTop
      (𝓝 (S.pairing (S.kT • gh) (S.kT • gh))) :=
    S.energy_tendsto (fun n => S.scaled_energy (gd n) (h.smooth n))
      (S.scale_energy hg S.kT) (S.scaled_convergence hb)
  have habs : Tendsto (fun n => ∫ Q in S.dom, |v n Q|) atTop
      (𝓝 (S.pairing (S.kT • gh) (S.kT • gh))) := by
    apply hl.congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards with Q
    exact (abs_of_nonneg (S.form_nonneg Q (r n Q))).symm
  have he : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ Q ∂volume.restrict S.dom,
      |u n Q - v n Q| ≤ ε * |v n Q| := by
    intro ε hε
    filter_upwards [S.inverse_uniform h ha ε hε] with n hn
    filter_upwards [S.dom_ae] with Q hQ
    change |S.PsiEq Q / Psi n Q * v n Q - v n Q| ≤ _
    rw [← sub_one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hn Q hQ) (abs_nonneg _)
  have ht := weighted_limit hu hv habs hl he
  apply ht.congr'
  filter_upwards with n
  exact (S.production_scaled (h.gd_pos n) (h.smooth n) (h.pos n)).symm
private def primalSet : Set ℝ :=
  insert 0 {q | ∃ f, S.IsTestFamily f ∧ 0 < S.energyM f ∧
    q = S.shearFun f ^ 2 / (2 * S.e2 * S.energyM f)}
private lemma denominator_pos : 0 < 2 * S.V * S.e2 :=
  mul_pos (mul_pos (by norm_num) S.V_pos) S.e2_pos
private lemma energy_eq (f : κ → Cfg N → ℝ) :
    S.energyM f = S.V⁻¹ * S.pairing (S.testGrad f) (S.testGrad f) := rfl
private lemma quotient_eq (f : κ → Cfg N → ℝ) :
    S.shearFun f ^ 2 / (2 * S.e2 * S.energyM f) =
      (S.V * S.shearFun f) ^ 2 /
        S.pairing (S.testGrad f) (S.testGrad f) / (2 * S.V * S.e2) := by
  rw [S.energy_eq]
  by_cases he : S.pairing (S.testGrad f) (S.testGrad f) = 0
  · simp [he]
  · field_simp [S.V_pos.ne', S.e2_pos.ne', he]
    <;> ring
private lemma primal_upper {D : ℝ} (hD : 0 ≤ D)
    (hcs : ∀ f, S.IsTestFamily f →
      (S.V * S.shearFun f) ^ 2 ≤ D * S.pairing (S.testGrad f) (S.testGrad f)) :
    D / (2 * S.V * S.e2) ∈ upperBounds S.primalSet := by
  intro q hq
  rcases hq with hq | hq
  · subst q
    exact div_nonneg hD S.denominator_pos.le
  · obtain ⟨f, hf, he, rfl⟩ := hq
    have ht : 0 < S.pairing (S.testGrad f) (S.testGrad f) := by
      rw [S.energy_eq] at he
      exact pos_of_mul_pos_right he (inv_nonneg.mpr S.V_pos.le)
    rw [S.quotient_eq]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ ht).mpr (hcs f hf))
      S.denominator_pos.le
private lemma test_bound {g : Cfg N → Cfg N} (hg : S.FiniteEnergy g)
    (heq : ∀ f, S.IsTestFamily f →
      S.V⁻¹ * S.pairing g (S.testGrad f) = S.shearFun f)
    {R : ℝ} (hR : R ∈ upperBounds S.primalSet)
    (f : κ → Cfg N → ℝ) (hf : S.IsTestFamily f) (a : ℝ) :
    2 * a * S.pairing g (S.testGrad f) -
      a ^ 2 * S.pairing (S.testGrad f) (S.testGrad f) ≤ R * (2 * S.V * S.e2) := by
  let t := S.testGrad f
  have hR₀ : 0 ≤ R := hR (show (0 : ℝ) ∈ S.primalSet from Set.mem_insert _ _)
  have he : S.V * S.shearFun f = S.pairing g t := by
    rw [← heq f hf, ← mul_assoc, mul_inv_cancel₀ S.V_pos.ne', one_mul]
  have ht : 0 ≤ S.pairing t t := S.pairing_nonneg _
  rcases ht.eq_or_lt with hz | hp
  · have hc := S.pairing_cs hg (S.test_energy f hf)
    change S.pairing g t ^ 2 ≤ S.pairing g g * S.pairing t t at hc
    rw [← hz, mul_zero] at hc
    have hzero : S.pairing g t = 0 := by nlinarith [sq_nonneg (S.pairing g t)]
    change 2 * a * S.pairing g t - a ^ 2 * S.pairing t t ≤ _
    rw [hzero, ← hz]
    simpa using mul_nonneg hR₀ S.denominator_pos.le
  · have hE : 0 < S.energyM f := mul_pos (inv_pos.mpr S.V_pos) hp
    have hq : S.shearFun f ^ 2 / (2 * S.e2 * S.energyM f) ≤ R :=
      hR (Set.mem_insert_of_mem _ ⟨f, hf, hE, rfl⟩)
    rw [S.quotient_eq, he] at hq
    have hq' := (div_le_iff₀ S.denominator_pos).mp hq
    have hq'' := (div_le_iff₀ hp).mp hq'
    change 2 * a * S.pairing g t - a ^ 2 * S.pairing t t ≤ _
    apply le_of_mul_le_mul_right _ hp
    nlinarith [sq_nonneg (S.pairing g t - a * S.pairing t t)]
private lemma primal_principle {gh : Cfg N → Cfg N} (hg : S.FiniteEnergy gh)
    (heq : ∀ f, S.IsTestFamily f →
      S.V⁻¹ * S.pairing (S.kT • gh) (S.testGrad f) = S.shearFun f)
    (hdense : ∀ ε > 0, ∃ f, S.IsTestFamily f ∧
      S.pairing (S.testGrad f - gh) (S.testGrad f - gh) ≤ ε) :
    IsLUB S.primalSet (S.pairing (S.kT • gh) (S.kT • gh) / (2 * S.V * S.e2)) := by
  let g := S.kT • gh
  have hg' : S.FiniteEnergy g := S.scale_energy hg S.kT
  refine ⟨S.primal_upper (S.pairing_nonneg g) ?_, ?_⟩
  · intro f hf
    rw [← heq f hf, ← mul_assoc, mul_inv_cancel₀ S.V_pos.ne', one_mul]
    exact S.pairing_cs hg' (S.test_energy f hf)
  · intro R hR
    change S.pairing g g / (2 * S.V * S.e2) ≤ R
    apply (div_le_iff₀ S.denominator_pos).mpr
    by_contra! hlt
    let δ := S.pairing g g - R * (2 * S.V * S.e2)
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hk : 0 < S.kT ^ 2 := sq_pos_of_pos S.kT_pos
    obtain ⟨f, hf, happ⟩ := hdense (δ / (2 * S.kT ^ 2)) (by positivity)
    let t := S.testGrad f
    have hsmall : S.pairing (g - S.kT • t) (g - S.kT • t) ≤ δ / 2 := by
      have h₁ := mul_le_mul_of_nonneg_left happ hk.le
      have h₂ : S.kT ^ 2 * (δ / (2 * S.kT ^ 2)) = δ / 2 := by
        field_simp [S.kT_pos.ne']
      rw [h₂] at h₁
      have ht := S.test_energy f hf
      have he : S.pairing (g - S.kT • t) (g - S.kT • t) =
          S.kT ^ 2 * S.pairing (t - gh) (t - gh) := by
        dsimp only [g]
        rw [← smul_sub, S.pairing_scale_sq, S.pairing_diff hg ht,
          S.pairing_diff ht hg, S.pairing_symm gh t]
        ring
      rw [he]
      exact h₁
    have hb := S.test_bound hg' heq hR f hf S.kT
    rw [S.pairing_shift hg' (S.test_energy f hf)] at hsmall
    dsimp only [δ, t] at hsmall
    linarith
private def dualSet : Set ℝ :=
  {I | ∃ q : Cfg N → Cfg N, Measurable q ∧
    IntegrableOn (fun Q => S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫) S.dom volume ∧
    (∀ f, S.IsTestFamily f →
      (S.V)⁻¹ * ∫ Q in S.dom, S.PsiEq Q * ⟪q Q, S.testGrad f Q⟫ = S.shearFun f) ∧
    I = (2 * S.V * S.e2)⁻¹ * ∫ Q in S.dom,
      S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫}
private lemma dual_form (Q x : Cfg N) (hQ : Q ∈ S.dom) :
    S.form Q (mulC (S.Mob Q)⁻¹ x) (mulC (S.Mob Q)⁻¹ x) =
      S.PsiEq Q * ⟪x, mulC (S.Mob Q)⁻¹ x⟫ := by
  unfold form
  rw [S.mob_inv_right _ _ hQ, real_inner_comm]
private lemma dual_cross (Q x y : Cfg N) (hQ : Q ∈ S.dom) :
    S.form Q (mulC (S.Mob Q)⁻¹ x) y = S.PsiEq Q * ⟪x, y⟫ := by
  unfold form
  rw [S.mob_symm, S.mob_inv_right _ _ hQ, real_inner_comm]
private lemma dual_cs (q : Cfg N → Cfg N)
    (hi : IntegrableOn (fun Q => S.PsiEq Q *
      ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫) S.dom volume)
    {t : Cfg N → Cfg N} (ht : S.FiniteEnergy t) :
    (∫ Q in S.dom, S.PsiEq Q * ⟪q Q, t Q⟫) ^ 2 ≤
      (∫ Q in S.dom, S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫) *
        S.pairing t t := by
  let d := fun Q => S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫
  let z := fun Q => S.PsiEq Q * ⟪q Q, t Q⟫
  have hd : 0 ≤ ∫ Q in S.dom, d Q := by
    apply setIntegral_nonneg S.dom_meas
    intro Q hQ
    have hn := S.form_nonneg Q (mulC (S.Mob Q)⁻¹ (q Q))
    rw [S.dual_form _ _ hQ] at hn
    exact hn
  by_cases hz : IntegrableOn z S.dom volume
  · apply scalar_cs (S.pairing_nonneg t)
    intro a
    change 0 ≤ (∫ Q in S.dom, d Q) - 2 * a * (∫ Q in S.dom, z Q) +
      a ^ 2 * ∫ Q in S.dom, S.form Q (t Q) (t Q)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub hi (hz.const_mul (2 * a)),
      ← integral_add (show Integrable (fun Q => d Q - 2 * a * z Q) (volume.restrict S.dom) from
        hi.sub (hz.const_mul (2 * a))) (ht.2.const_mul (a ^ 2))]
    apply setIntegral_nonneg S.dom_meas
    intro Q hQ
    have hn := S.form_nonneg Q (mulC (S.Mob Q)⁻¹ (q Q) - a • t Q)
    rw [S.form_shift, S.dual_form _ _ hQ, S.dual_cross _ _ _ hQ] at hn
    exact hn
  · change (∫ Q in S.dom, z Q) ^ 2 ≤ (∫ Q in S.dom, d Q) * S.pairing t t
    rw [integral_undef hz]
    simpa using mul_nonneg hd (S.pairing_nonneg t)
private lemma dual_principle {g : Cfg N → Cfg N} (hg : S.FiniteEnergy g)
    (heq : ∀ f, S.IsTestFamily f →
      S.V⁻¹ * S.pairing g (S.testGrad f) = S.shearFun f)
    (hp : IsLUB S.primalSet (S.pairing g g / (2 * S.V * S.e2))) :
    IsLeast S.dualSet (S.pairing g g / (2 * S.V * S.e2)) := by
  constructor
  · let q := fun Q => mulC (S.Mob Q) (g Q)
    have he (Q : Cfg N) (hQ : Q ∈ S.dom) :
        S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫ = S.form Q (g Q) (g Q) := by
      dsimp only [q, form]
      rw [S.mob_inv_left _ _ hQ, real_inner_comm]
    refine ⟨q, S.mob_measurable hg.1, ?_, ?_, ?_⟩
    · apply hg.2.congr
      filter_upwards [ae_restrict_mem S.dom_meas] with Q hQ
      exact (he Q hQ).symm
    · intro f hf
      rw [← heq f hf]
      congr 1
      apply integral_congr_ae
      filter_upwards with Q
      dsimp only [q, form]
      rw [real_inner_comm, S.mob_symm Q (S.testGrad f Q) (g Q)]
    · rw [div_eq_inv_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem S.dom_meas] with Q hQ
      exact (he Q hQ).symm
  · intro I hI
    obtain ⟨q, hq, hi, hc, rfl⟩ := hI
    rw [← div_eq_inv_mul]
    apply hp.2
    apply S.primal_upper
    · apply setIntegral_nonneg S.dom_meas
      intro Q hQ
      beta_reduce
      rw [← S.dual_form _ _ hQ]
      exact S.form_nonneg _ _
    · intro f hf
      rw [← hc f hf, ← mul_assoc, mul_inv_cancel₀ S.V_pos.ne', one_mul]
      exact S.dual_cs q hi (S.test_energy f hf)
private lemma normalized_limits {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ}
    (h : S.WeakShearFamily gd Psi dtPsi) {D : ℝ}
    (hp : Tendsto (fun n => S.production (Psi n) / (gd n) ^ 2) atTop (𝓝 D))
    (hd : Tendsto (fun n => (gd n)⁻¹ ^ 2 *
      ((S.power (gd n) (Psi n) - S.production (Psi n)) - gd n * S.reversible)) atTop (𝓝 0)) :
    Tendsto (fun n => (S.power (gd n) (Psi n) - gd n * S.reversible) /
      (2 * S.V * (gd n ^ 2 * S.e2))) atTop (𝓝 (D / (2 * S.V * S.e2))) ∧
    Tendsto (fun n => S.production (Psi n) / (2 * S.V * (gd n ^ 2 * S.e2)))
      atTop (𝓝 (D / (2 * S.V * S.e2))) := by
  constructor
  · have ht := (hp.add hd).div_const (2 * S.V * S.e2)
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards with n
    field_simp [(h.gd_pos n).ne', S.V_pos.ne', S.e2_pos.ne']
    <;> ring
  · apply (hp.div_const (2 * S.V * S.e2)).congr'
    filter_upwards with n
    field_simp [(h.gd_pos n).ne', S.V_pos.ne', S.e2_pos.ne']
    <;> ring
/-- Eq. (2.10). Let `L_sh` be bounded in the norm `‖·‖_M`, and let the densities satisfy the hypotheses
(a) uniform convergence of `Ψ/Ψ_eq` to 1, (b) convergence of `∇(Ψ/Ψ_eq)/γ` in the weighted `L²` space to a
limit of gradients, (c) `γ⁻¹ ∫ ψ ∂ₜ(Ψ - Ψ_eq) → 0` for every test function, (d) `γ⁻² d(ℱ - ℱ_eq)/dt → 0`, where
`dℱ/dt` is the stress power minus the entropy production and `dℱ_eq/dt` the reversible power. Then the
excess of the stress power over the reversible power, divided by `2V|E|²`, converges, and its limit is the
supremum of the primal quotient over test functions and the minimum of the dual problem over fields. -/
theorem thm1_iii_principle {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ} (h : S.WeakShearFamily gd Psi dtPsi)
    {CL : ℝ} (hL : ∀ f, S.IsTestFamily f → S.shearFun f ^ 2 ≤ CL * S.energyM f)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |Psi n Q / S.PsiEq Q - 1| ≤ ε)
    (hb : ∃ gh : Cfg N → Cfg N, Measurable gh ∧
      IntegrableOn (fun Q => S.PsiEq Q * ⟪gh Q, mulC (S.Mob Q) (gh Q)⟫) S.dom volume ∧
      Tendsto (fun n => ∫ Q in S.dom, S.PsiEq Q * ⟪S.ratioGrad (gd n) (Psi n) Q - gh Q,
        mulC (S.Mob Q) (S.ratioGrad (gd n) (Psi n) Q - gh Q)⟫) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ f, S.IsTestFamily f ∧ ∫ Q in S.dom, S.PsiEq Q * ⟪S.testGrad f Q - gh Q,
        mulC (S.Mob Q) (S.testGrad f Q - gh Q)⟫ ≤ ε)
    (hc : ∀ f, S.IsTestFamily f → Tendsto (fun n => (gd n)⁻¹ *
      ∫ Q in S.dom, f (S.comp Q) Q * (dtPsi n Q - gd n * S.eqDot Q)) atTop (𝓝 0))
    (hd : Tendsto (fun n => (gd n)⁻¹ ^ 2 *
      ((S.power (gd n) (Psi n) - S.production (Psi n)) - gd n * S.reversible)) atTop (𝓝 0)) :
    ∃ val : ℝ,
      Tendsto (fun n => (S.power (gd n) (Psi n) - gd n * S.reversible) /
        (2 * S.V * (gd n ^ 2 * S.e2))) atTop (𝓝 val) ∧
      Tendsto (fun n => S.production (Psi n) / (2 * S.V * (gd n ^ 2 * S.e2))) atTop (𝓝 val) ∧
      IsLUB (insert 0 {q | ∃ f, S.IsTestFamily f ∧ 0 < S.energyM f ∧
        q = S.shearFun f ^ 2 / (2 * S.e2 * S.energyM f)}) val ∧
      IsLeast {I | ∃ q : Cfg N → Cfg N, Measurable q ∧
        IntegrableOn (fun Q => S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫) S.dom volume ∧
        (∀ f, S.IsTestFamily f →
          (S.V)⁻¹ * ∫ Q in S.dom, S.PsiEq Q * ⟪q Q, S.testGrad f Q⟫ = S.shearFun f) ∧
        I = (2 * S.V * S.e2)⁻¹ * ∫ Q in S.dom, S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫} val := by
  obtain ⟨gh, hgm, hgi, hconv, hdense⟩ := hb
  have hg : S.FiniteEnergy gh := ⟨hgm, hgi⟩
  have hb' : Tendsto (fun n => S.pairing (S.ratioGrad (gd n) (Psi n) - gh)
      (S.ratioGrad (gd n) (Psi n) - gh)) atTop (𝓝 0) := hconv
  have heq := S.limit_equation h ha hg hb' hc
  have hprod := S.production_limit h ha hg hb'
  have hlim := S.normalized_limits h hprod hd
  have hprimal := S.primal_principle hg heq hdense
  have hdual := S.dual_principle (S.scale_energy hg S.kT) heq hprimal
  exact ⟨S.pairing (S.kT • gh) (S.kT • gh) / (2 * S.V * S.e2),
    hlim.1, hlim.2, hprimal, hdual⟩
end PhaseSlice
/-- The reversible stress has no mean over a period: `∫₀¹ ∑ m_α Z_α'/Z_α ds = 0`, if the shift of the cell after
one period permutes the components, `Z_{π α}(1) = Z_α(0)`, and keeps their masses. -/
theorem thm1_iii_reversible_mean {κ : Type*} [Fintype κ] (Z dZ : κ → ℝ → ℝ) (m : κ → ℝ)
    (perm : Equiv.Perm κ) (hZ : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, 0 < Z k s)
    (hd : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Z k) (dZ k s) (Icc 0 1) s)
    (hc : ∀ k, ContinuousOn (dZ k) (Icc 0 1)) (hper : ∀ k, Z (perm k) 1 = Z k 0)
    (hm : ∀ k, m (perm k) = m k) :
    ∫ s in (0 : ℝ)..1, ∑ k, m k * (dZ k s / Z k s) = 0 := by
  have hcont (k : κ) : ContinuousOn (fun s => dZ k s / Z k s) (Icc 0 1) :=
    (hc k).div (fun s hs => (hd k s hs).continuousWithinAt) fun s hs => (hZ k s hs).ne'
  have hint (k : κ) : IntervalIntegrable (fun s => m k * (dZ k s / Z k s)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hcont k)
  have hone (k : κ) : ∫ s in (0 : ℝ)..1, m k * (dZ k s / Z k s) =
      m k * (Real.log (Z k 1) - Real.log (Z k 0)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun s => Real.log (Z k s)) ?_ (fun s hs => ?_) ?_
    · exact ContinuousOn.log (fun s hs => (hd k s hs).continuousWithinAt) fun s hs => (hZ k s hs).ne'
    · have h1 := (hd k s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      exact h1.log (hZ k s (Ioo_subset_Icc_self hs)).ne'
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hcont k
  rw [intervalIntegral.integral_finsetSum fun k _ => hint k]
  simp only [hone, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, ← Equiv.sum_comp perm fun k => m k * Real.log (Z k 1)]
  exact Finset.sum_congr rfl fun k _ => by rw [hper, hm]
/-- The period average: under uniform integrability in the phase the limit `γ → 0` of the averaged excess is
the average of the limits. -/
theorem thm1_iii_period_average {X : ℕ → ℝ → ℝ} {val : ℝ → ℝ}
    (hlim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), Tendsto (fun n => X n s) atTop (𝓝 (val s)))
    (hmeas : ∀ n, AEStronglyMeasurable (X n) (volume.restrict (Icc (0 : ℝ) 1)))
    (hui : UnifIntegrable X 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (hbd : ∃ C, ∀ n, eLpNorm (X n) 1 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal C) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..1, X n s) atTop (𝓝 (∫ s in (0 : ℝ)..1, val s)) := by
  obtain ⟨C, hC⟩ := hbd
  have hmemX (n : ℕ) : MemLp (X n) 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr ((hC n).trans_lt ENNReal.ofReal_lt_top)
  have hvm : AEStronglyMeasurable val (volume.restrict (Icc (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hval : MemLp val 1 (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr
      (lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas val hvm hlim) ?_)
    refine lt_of_le_of_lt (liminf_le_of_frequently_le'
      (Frequently.of_forall hC)) ENNReal.ofReal_lt_top
  have h1 := tendsto_Lp_finite_of_tendsto_ae (le_refl (1 : ENNReal)) ENNReal.one_ne_top hmeas hval hui hlim
  have h2 := tendsto_integral_of_L1' val
    (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (hmemX n)) h1
  simpa only [intervalIntegral.integral_of_le (zero_le_one' ℝ), ← integral_Icc_eq_integral_Ioc] using h2
end SuspensionViscosity