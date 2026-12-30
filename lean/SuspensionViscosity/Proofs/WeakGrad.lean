-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Weak gradients on the whole space
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- The product of a locally integrable function with a continuous function of compact support is
integrable. -/
theorem integrable_mul_test {f φ : E3 → ℝ} (hf : LocallyIntegrable f volume) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun x => f x * φ x) volume := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hφ hc

theorem continuous_dirDeriv {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E3) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_dirDeriv {φ : E3 → ℝ} (hc : HasCompactSupport φ) (v : E3) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  hc.fderiv_apply ℝ v

/-- The matrix `A` as a continuous linear map. -/
def mulVL (A : M3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := mulV A
      map_add' := fun x y => by
        ext i; simp [mulV, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext i; simp only [mulV, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

@[simp] theorem mulVL_apply (A : M3) (x : E3) : mulVL A x = mulV A x := rfl

theorem mulV_basisVec (A : M3) (i j : Fin 3) : mulV A (basisVec j) i = A i j := by
  simp [mulV, basisVec]

theorem IsWeakGrad.add {u v : E3 → E3} {G H : E3 → M3} (hu : IsWeakGrad u G)
    (hv : IsWeakGrad v H) : IsWeakGrad (fun x => u x + v x) (fun x => G x + H x) := by
  refine ⟨fun i => (hu.locInt_u i).add (hv.locInt_u i),
    fun i j => (hu.locInt_G i j).add (hv.locInt_G i j), fun φ hφ hc i j => ?_⟩
  have h1 := hu.parts φ hφ hc i j
  have h2 := hv.parts φ hφ hc i j
  have hd := continuous_dirDeriv hφ (basisVec j)
  have hdc := hasCompactSupport_dirDeriv hc (basisVec j)
  simp only [PiLp.add_apply, Matrix.add_apply, add_mul]
  rw [integral_add (integrable_mul_test (hu.locInt_u i) hd hdc)
      (integrable_mul_test (hv.locInt_u i) hd hdc),
    integral_add (integrable_mul_test (hu.locInt_G i j) hφ.continuous hc)
      (integrable_mul_test (hv.locInt_G i j) hφ.continuous hc), h1, h2]
  ring

theorem IsWeakGrad.smul {u : E3 → E3} {G : E3 → M3} (r : ℝ) (hu : IsWeakGrad u G) :
    IsWeakGrad (fun x => r • u x) (fun x => r • G x) := by
  refine ⟨fun i => (hu.locInt_u i).smul r, fun i j => (hu.locInt_G i j).smul r,
    fun φ hφ hc i j => ?_⟩
  have h1 := hu.parts φ hφ hc i j
  simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, h1]
  ring

/-- A continuously differentiable field has its classical gradient as weak gradient. -/
theorem isWeakGrad_of_contDiff {u : E3 → E3} (hu : ContDiff ℝ 1 u) :
    IsWeakGrad u (fun x => Matrix.of fun i j => fderiv ℝ u x (basisVec j) i) := by
  have hui (i : Fin 3) : ContDiff ℝ 1 (fun x => u x i) := (contDiff_euclidean.mp hu) i
  have hder (i j : Fin 3) (x : E3) :
      fderiv ℝ (fun y => u y i) x (basisVec j) = fderiv ℝ u x (basisVec j) i := by
    have h1 : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable (by simp) x).hasFDerivAt
    have h2 := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp x h1
    have h3 : HasFDerivAt (fun y => u y i)
        ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (fderiv ℝ u x)) x := h2
    rw [h3.fderiv]
    rfl
  have hcG (i j : Fin 3) : Continuous (fun x => fderiv ℝ u x (basisVec j) i) := by
    simp only [← hder]
    exact ((hui i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨fun i => (hui i).continuous.locallyIntegrable,
    fun i j => (hcG i j).locallyIntegrable, fun φ hφ hc i j => ?_⟩
  have hd := continuous_dirDeriv hφ (basisVec j)
  have hdc := hasCompactSupport_dirDeriv hc (basisVec j)
  simp only [Matrix.of_apply, ← hder]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simp only [hder]
    exact integrable_mul_test (hcG i j).locallyIntegrable hφ.continuous hc
  · exact integrable_mul_test (hui i).continuous.locallyIntegrable hd hdc
  · exact integrable_mul_test (hui i).continuous.locallyIntegrable hφ.continuous hc
  · exact fun x _ => (hui i).differentiable (by simp) x
  · exact fun x _ => hφ.differentiable (by simp) x

/-- An affine field has the constant gradient `A`. -/
theorem isWeakGrad_affine (W : E3) (A : M3) : IsWeakGrad (fun x => W + mulV A x) (fun _ => A) := by
  have hd (x : E3) : HasFDerivAt (fun x => W + mulV A x) (mulVL A) x := by
    simpa using (mulVL A).hasFDerivAt.const_add W
  have hc : ContDiff ℝ 1 (fun x => W + mulV A x) :=
    contDiff_const.add (mulVL A).contDiff
  have h := isWeakGrad_of_contDiff hc
  have he : (fun x => Matrix.of fun i j => fderiv ℝ (fun x => W + mulV A x) x (basisVec j) i)
      = fun _ => A := by
    funext x
    ext i j
    rw [Matrix.of_apply, (hd x).fderiv, mulVL_apply, mulV_basisVec]
  rwa [he] at h

/-- The weak gradient is unique almost everywhere. -/
theorem IsWeakGrad.unique {u : E3 → E3} {G H : E3 → M3} (hG : IsWeakGrad u G)
    (hH : IsWeakGrad u H) : G =ᵐ[volume] H := by
  have h (i j : Fin 3) : ∀ᵐ x, G x i j = H x i j := by
    refine ae_eq_of_integral_contDiff_smul_eq (hG.locInt_G i j) (hH.locInt_G i j) ?_
    intro φ hφ hc
    have h1 := hG.parts φ hφ hc i j
    have h2 := hH.parts φ hφ hc i j
    simp only [smul_eq_mul, mul_comm (φ _)]
    linarith
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  ext i j
  exact hx i j

/-- On an open set where the field is affine, the weak gradient is the matrix of the affine map. -/
theorem IsWeakGrad.eq_of_affine_on {u : E3 → E3} {G : E3 → M3} (hG : IsWeakGrad u G)
    {S : Set E3} (hS : IsOpen S) (W : E3) (A : M3)
    (h : ∀ᵐ x ∂(volume.restrict S), u x = W + mulV A x) :
    ∀ᵐ x ∂(volume.restrict S), G x = A := by
  rw [ae_restrict_iff' hS.measurableSet] at h ⊢
  have hA := isWeakGrad_affine W A
  have hij (i j : Fin 3) : ∀ᵐ x, x ∈ S → G x i j - A i j = 0 := by
    refine hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hG.locInt_G i j).sub (hA.locInt_G i j)).locallyIntegrableOn S) ?_
    intro φ hφ hc hsupp
    have h1 := hG.parts φ hφ hc i j
    have h2 := hA.parts φ hφ hc i j
    have h3 : ∫ x, u x i * fderiv ℝ φ x (basisVec j) =
        ∫ x, (W + mulV A x) i * fderiv ℝ φ x (basisVec j) := by
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      by_cases hxS : x ∈ S
      · rw [hx hxS]
      · have : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun hh => hxS (hsupp hh)
        simp [this]
    have i1 := integrable_mul_test (hG.locInt_G i j) hφ.continuous hc
    have i2 := integrable_mul_test (hA.locInt_G i j) hφ.continuous hc
    have h4 : ∫ x, φ x • (G x i j - A i j) = (∫ x, G x i j * φ x) - ∫ x, A i j * φ x := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [h4]
    linarith
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hij i)] with x hx hxS
  ext i j
  linarith [hx i j hxS]

/-- A Lipschitz field has its almost everywhere classical gradient as weak gradient. -/
theorem isWeakGrad_of_lipschitz {u : E3 → E3} {K : NNReal} (hu : LipschitzWith K u) :
    IsWeakGrad u (fun x => Matrix.of fun i j => lineDeriv ℝ (fun y => u y i) x (basisVec j)) := by
  have hui (i : Fin 3) : LipschitzWith K (fun x => u x i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine le_trans ?_ (hu.dist_le_mul x y)
    rw [dist_eq_norm, dist_eq_norm, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le _ i
  refine ⟨fun i => (hui i).continuous.locallyIntegrable, fun i j => ?_, fun φ hφ hc i j => ?_⟩
  · refine (locallyIntegrable_const (K * ‖basisVec j‖ : ℝ)).mono
      (measurable_lineDeriv (hui i).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine le_trans (norm_lineDeriv_le_of_lipschitz ℝ (hui i)) ?_
    exact le_abs_self _
  · obtain ⟨C, hC⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
    have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure E3)) (hui i) hC hc
      (basisVec j)
    simp only [Matrix.of_apply]
    rw [h, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hdx : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    simp only [hdx.lineDeriv_eq_fderiv, map_neg]
    ring

end SuspensionViscosity
