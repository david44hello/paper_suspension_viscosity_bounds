-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.WeakGrad

/-!
# Two facts about weak derivatives

A locally integrable function whose weak derivatives vanish is constant almost everywhere. The weak
derivative of a function has mean zero over a set on which all translates have the same integral.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Convolution

/-- A vector is the sum of its coordinates times the coordinate vectors. -/
theorem sum_smul_basisVec (v : E3) : ∑ j, v j • basisVec j = v := by
  ext i
  fin_cases i <;> simp [basisVec, Fin.sum_univ_three]

/-- A smooth test function that is reflected and shifted. -/
theorem fderiv_reflect {ρ : E3 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x₀ x v : E3) :
    fderiv ℝ (fun t => ρ (x₀ - t)) x v = - fderiv ℝ ρ (x₀ - x) v := by
  have h1 : HasFDerivAt (fun t : E3 => x₀ - t) (-(ContinuousLinearMap.id ℝ E3)) x := by
    simpa using (hasFDerivAt_id x).const_sub x₀
  have h2 : HasFDerivAt ρ (fderiv ℝ ρ (x₀ - x)) (x₀ - x) :=
    (hρ.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fun t => ρ (x₀ - t))
      ((fderiv ℝ ρ (x₀ - x)).comp (-(ContinuousLinearMap.id ℝ E3))) x := h2.comp x h1
  rw [h3.fderiv]
  simp

theorem hasCompactSupport_reflect {ρ : E3 → ℝ} (hc : HasCompactSupport ρ) (x₀ : E3) :
    HasCompactSupport (fun t => ρ (x₀ - t)) :=
  hc.comp_homeomorph (Homeomorph.subLeft x₀)

/-- A locally integrable function whose weak derivatives vanish is constant almost everywhere. -/
theorem ae_const_of_weak_deriv_zero {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j,
      ∫ x, f x * fderiv ℝ φ x (basisVec j) = 0) : ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  have hall (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : E3) :
      ∫ x, f x * fderiv ℝ φ x v = 0 := by
    have hv : ∀ x, f x * fderiv ℝ φ x v = ∑ j, v j * (f x * fderiv ℝ φ x (basisVec j)) := by
      intro x
      conv_lhs => rw [← sum_smul_basisVec v]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hv]
    rw [integral_finsetSum _ fun j _ => (integrable_mul_test hf (continuous_dirDeriv hφ _)
      (hasCompactSupport_dirDeriv hc _)).const_mul _]
    simp [integral_const_mul, h φ hφ hc]
  have hconst (ρ : E3 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x y : E3) :
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
        (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y := by
    have hd (x₀ : E3) := hc.hasFDerivAt_convolution_left (μ := (volume : Measure E3))
      (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.of_le (by simp)) hf x₀
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x₀ => (hd x₀).differentiableAt) (fun x₀ => ?_) x y
    rw [(hd x₀).fderiv]
    ext v
    have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3
        (fderiv ℝ ρ (x₀ - t))) (f t)) volume := by
      exact (((hc.fderiv ℝ).convolutionExists_left
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3)
        (hρ.continuous_fderiv (by simp)) hf) x₀).integrable_swap
    rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hint]
    have h2 := hall (fun t => ρ (x₀ - t)) (hρ.comp (contDiff_const.sub contDiff_id))
      (hasCompactSupport_reflect hc x₀) v
    simp only [fderiv_reflect hρ, mul_neg, integral_neg, neg_eq_zero] at h2
    simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine Eq.trans ?_ h2
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    { rIn := 1 / (n + 1), rOut := 2 / (n + 1), rIn_pos := by positivity
      rIn_lt_rOut := by gcongr; norm_num }
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure E3)) (φ := φ) (l := atTop) (K := 2)
    (by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa [φ, div_eq_mul_inv] using this)
    (Eventually.of_forall fun n => by simp only [φ]; ring_nf; exact le_rfl) hf
  obtain ⟨x₁, hx₁⟩ := hlim.exists
  refine ⟨f x₁, ?_⟩
  filter_upwards [hlim] with x hx
  refine tendsto_nhds_unique hx (hx₁.congr fun n => ?_)
  exact hconst _ (φ n).contDiff_normed (φ n).hasCompactSupport_normed x₁ x

/-- All translates of `f` have the same integral over `D`, and the same integral of `|f|`. -/
structure TransInv (D : Set E3) (f : E3 → ℝ) : Prop where
  int : ∀ z, IntegrableOn (fun x => f (x + z)) D volume
  eq : ∀ z, ∫ x in D, f (x + z) = ∫ x in D, f x
  eq_abs : ∀ z, ∫ x in D, |f (x + z)| = ∫ x in D, |f x|

theorem TransInv.integral_integral {D : Set E3} {f ρ : E3 → ℝ} (h : TransInv D f)
    (hf : LocallyIntegrable f volume) (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    ∫ y in D, ∫ z, f (y + z) * ρ z = (∫ z, ρ z) * ∫ x in D, f x := by
  have hm : AEStronglyMeasurable (Function.uncurry fun y z => f (y + z) * ρ z)
      ((volume.restrict D).prod volume) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_add (volume.restrict D) (volume : Measure E3))
    · exact (hρ.comp continuous_snd).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun y z => f (y + z) * ρ z)
      ((volume.restrict D).prod volume) := by
    rw [integrable_prod_iff' hm]
    refine ⟨Eventually.of_forall fun z => by
      simpa only [Function.uncurry] using (h.int z).mul_const (ρ z), ?_⟩
    have he : (fun z => ∫ y in D, ‖Function.uncurry (fun y z => f (y + z) * ρ z) (y, z)‖) =
        fun z => (∫ x in D, |f x|) * |ρ z| := by
      funext z
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      rw [integral_mul_const, h.eq_abs z]
    rw [he]
    exact ((hρ.integrable_of_hasCompactSupport hc).abs).const_mul _
  rw [integral_integral_swap hint]
  simp only [integral_mul_const, h.eq]
  rw [integral_const_mul, mul_comm]

/-- The weak derivative of a function has mean zero over a set on which all translates have the same
integral. -/
theorem integral_weak_deriv_eq_zero {D : Set E3} {f g : E3 → ℝ} (j : Fin 3)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hp : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (basisVec j) = - ∫ x, g x * φ x)
    (tf : TransInv D f) (tg : TransInv D g) : ∫ x in D, g x = 0 := by
  let B : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  let ρ : E3 → ℝ := B.normed volume
  have hρ : ContDiff ℝ ∞ ρ := B.contDiff_normed
  have hc : HasCompactSupport ρ := B.hasCompactSupport_normed
  have h1 : ∫ z, ρ z = 1 := B.integral_normed
  have hdc := hasCompactSupport_dirDeriv hc (basisVec j)
  have hd := continuous_dirDeriv hρ (basisVec j)
  have h2 : ∫ z, fderiv ℝ ρ z (basisVec j) = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
      (f := fun _ : E3 => (1 : ℝ)) (g := ρ) (v := basisVec j) (by simp)
      (by simpa using hd.integrable_of_hasCompactSupport hdc)
      (by simpa using hρ.continuous.integrable_of_hasCompactSupport hc)
      (fun x _ => differentiableAt_const _) (fun x _ => hρ.differentiable (by simp) x)
    simpa using this
  have hy (y : E3) : ∫ z, g (y + z) * ρ z = - ∫ z, f (y + z) * fderiv ℝ ρ z (basisVec j) := by
    have hφ : ContDiff ℝ ∞ (fun x => ρ (x - y)) := hρ.comp (contDiff_id.sub contDiff_const)
    have hφc : HasCompactSupport (fun x => ρ (x - y)) := hc.comp_homeomorph (Homeomorph.subRight y)
    have h3 := hp _ hφ hφc
    have hder (x : E3) : fderiv ℝ (fun x => ρ (x - y)) x (basisVec j) =
        fderiv ℝ ρ (x - y) (basisVec j) := by
      rw [fderiv_comp_sub]
    simp only [hder] at h3
    have e1 := integral_add_left_eq_self (μ := (volume : Measure E3))
      (fun x => f x * fderiv ℝ ρ (x - y) (basisVec j)) y
    have e2 := integral_add_left_eq_self (μ := (volume : Measure E3)) (fun x => g x * ρ (x - y)) y
    simp only [add_sub_cancel_left] at e1 e2
    rw [e1, e2, h3, neg_neg]
  have h4 := tg.integral_integral hg hρ.continuous hc
  have h5 := tf.integral_integral hf hd hdc
  simp only [hy, integral_neg, h5, h1, h2] at h4
  linarith

end SuspensionViscosity
