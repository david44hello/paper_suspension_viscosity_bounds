-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.Moll

/-!
# Smooth cutoff functions with bounds that depend only on the distance

For a set `K` and `d > 0` there is a smooth function that is one on `K`, zero at the distance `d/3`, with first
and second derivatives of the size `1/d` and `1/d²`.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Convolution

/-- The convolution of a kernel with a function. -/
private def cv (s f : E3 → ℝ) (x : E3) : ℝ := ∫ y, f y * s (x - y)

private theorem cv_eq (s f : E3 → ℝ) : cv s f = s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

private theorem cv_contDiff {s f : E3 → ℝ} (hs : ContDiff ℝ ∞ s) (hc : HasCompactSupport s)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (cv s f) := by
  rw [cv_eq]
  exact hc.contDiff_convolution_left _ hs hf

private theorem cv_fderiv {s f : E3 → ℝ} (hs : ContDiff ℝ ∞ s) (hc : HasCompactSupport s)
    (hf : LocallyIntegrable f volume) (x v : E3) :
    fderiv ℝ (cv s f) x v = cv (fun z => fderiv ℝ s z v) f x := by
  rw [cv_eq]
  exact fderiv_convolution_apply hs hc hf x v

private theorem cv_bound {s : E3 → ℝ} (hs : Continuous s) (hc : HasCompactSupport s) (A : Set E3) (x : E3) :
    |cv s (A.indicator fun _ => 1) x| ≤ ∫ y, |s y| := by
  have hi : Integrable (fun y => |s (x - y)|) volume :=
    ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
      (hs.integrable_of_hasCompactSupport hc)).abs
  have h := norm_integral_le_of_norm_le (f := fun y => A.indicator (fun _ => (1 : ℝ)) y * s (x - y)) hi
    (Eventually.of_forall fun y => by
      by_cases hy : y ∈ A
      · simp [hy]
      · simp [hy])
  rw [integral_sub_left_eq_self (fun y => |s y|) volume x] at h
  exact h

private theorem deriv_far {s : E3 → ℝ} (h : ∀ w, 1 < ‖w‖ → s w = 0) (v : E3) :
    ∀ w, 1 < ‖w‖ → fderiv ℝ s w v = 0 := by
  intro w hw
  have he : s =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with z hz
    exact h z hz
  rw [he.fderiv_eq]
  simp

private theorem dir_contDiff {s : E3 → ℝ} (hs : ContDiff ℝ ∞ s) (v : E3) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ s z v) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Smooth cutoff functions with uniform bounds on the first two derivatives. -/
theorem exists_cutoff :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (K : Set E3) (d : ℝ), 0 < d →
      ∃ (χ : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (H : E3 → M3),
        ContDiff ℝ 1 χ ∧
        (∀ j, ContDiff ℝ 1 (g j)) ∧
        (∀ x k, fderiv ℝ χ x (basisVec k) = g k x) ∧
        (∀ x j k, fderiv ℝ (g j) x (basisVec k) = H x j k) ∧
        (∀ x i j, H x i j = H x j i) ∧
        (∀ x, |χ x| ≤ M) ∧
        (∀ x i, |g i x| ≤ M / d) ∧
        (∀ x i j, |H x i j| ≤ M / d ^ 2) ∧
        (∀ x ∈ K, χ x = 1 ∧ ∀ i, g i x = 0) ∧
        (∀ x, (∀ y ∈ K, d / 3 ≤ dist x y) →
          χ x = 0 ∧ (∀ i, g i x = 0) ∧ H x = 0) := by
  let B : ContDiffBump (0 : E3) := bumpAt 1 one_pos
  let r : E3 → ℝ := B.normed volume
  let r1 : Fin 3 → E3 → ℝ := fun j z => fderiv ℝ r z (basisVec j)
  let r2 : Fin 3 → Fin 3 → E3 → ℝ := fun j k z => fderiv ℝ (r1 j) z (basisVec k)
  have hr : ContDiff ℝ ∞ r := B.contDiff_normed
  have hrc : HasCompactSupport r := B.hasCompactSupport_normed
  have hr1 (j) : ContDiff ℝ ∞ (r1 j) := dir_contDiff hr _
  have hr1c (j) : HasCompactSupport (r1 j) := hasCompactSupport_dirDeriv hrc _
  have hr2 (j k) : ContDiff ℝ ∞ (r2 j k) := dir_contDiff (hr1 j) _
  have hr2c (j k) : HasCompactSupport (r2 j k) := hasCompactSupport_dirDeriv (hr1c j) _
  have hn (z) : 0 ≤ r z := B.nonneg_normed z
  have hone : ∫ z, r z = 1 := B.integral_normed
  have hsupp {z : E3} (hz : r z ≠ 0) : ‖z‖ < 1 := by
    have h : z ∈ Function.support (B.normed volume) := hz
    rw [ContDiffBump.support_normed_eq] at h
    simpa [B, bumpAt] using h
  have hfar : ∀ w, 1 < ‖w‖ → r w = 0 := fun w hw => by
    by_contra h
    exact absurd (hsupp h) (not_lt.mpr hw.le)
  have hsymm (j k z) : r2 j k z = r2 k j z := by
    have hd : DifferentiableAt ℝ (fderiv ℝ r) z :=
      ((hr.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) z
    have he (a b : Fin 3) : r2 a b z = fderiv ℝ (fderiv ℝ r) z (basisVec b) (basisVec a) := by
      have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec a) z)).fderiv
      have h' : fderiv ℝ (r1 a) z = _ := h
      simp only [r2, h']
      simp
    rw [he, he]
    exact (hr.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  let S1 : ℝ := ∑ j, ∫ z, |r1 j z|
  let S2 : ℝ := ∑ j, ∑ k, ∫ z, |r2 j k z|
  have hI1 (j) : 0 ≤ ∫ z, |r1 j z| := integral_nonneg fun _ => abs_nonneg _
  have hI2 (j k) : 0 ≤ ∫ z, |r2 j k z| := integral_nonneg fun _ => abs_nonneg _
  have hS1 (j) : ∫ z, |r1 j z| ≤ S1 := Finset.single_le_sum (fun i _ => hI1 i) (Finset.mem_univ j)
  have hS2 (j k) : ∫ z, |r2 j k z| ≤ S2 :=
    (Finset.single_le_sum (fun i _ => hI2 j i) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, ∫ z, |r2 j k z|)
        (fun i _ => Finset.sum_nonneg fun k _ => hI2 i k) (Finset.mem_univ j))
  have hS1' : 0 ≤ S1 := Finset.sum_nonneg fun i _ => hI1 i
  have hS2' : 0 ≤ S2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hI2 i k
  refine ⟨1 + 6 * S1 + 36 * S2, by linarith, fun K d hd => ?_⟩
  let e : ℝ := 6 / d
  have he : 0 < e := by positivity
  let A : Set E3 := Metric.thickening 1 {z | e⁻¹ • z ∈ K}
  let f : E3 → ℝ := A.indicator fun _ => 1
  have hA : MeasurableSet A := Metric.isOpen_thickening.measurableSet
  have hf : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hA
  have hF := cv_contDiff hr hrc hf
  have hF1 (j) := cv_contDiff (hr1 j) (hr1c j) hf
  have hscale {F : E3 → ℝ} (x v : E3) :
      fderiv ℝ (fun x => F (e • x)) x v = e * fderiv ℝ F (e • x) v := by
    have h := congrArg (fun T : E3 →L[ℝ] ℝ => T v) (fderiv_comp_smul (𝕜 := ℝ) (f := F) (x := x) e)
    simpa using h
  have hle (z : E3) : cv r f z ≤ 1 := by
    refine (le_abs_self _).trans ((cv_bound hr.continuous hrc A z).trans (le_of_eq ?_))
    rw [← hone]
    exact integral_congr_ae (Eventually.of_forall fun z => abs_of_nonneg (hn z))
  have hin (x) (hx : x ∈ K) : cv r f (e • x) = 1 := by
    rw [← hone, ← integral_sub_left_eq_self r volume (e • x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases h : r (e • x - y) = 0
    · simp [h]
    · have hy : y ∈ A := Metric.mem_thickening_iff.mpr ⟨e • x, by simpa [smul_smul, he.ne'] using hx, by
        rw [dist_comm, dist_eq_norm]
        exact hsupp h⟩
      simp [f, hy]
  have hout (x) (hx : ∀ y ∈ K, d / 3 ≤ dist x y) {s : E3 → ℝ} (hs : ∀ w, 1 < ‖w‖ → s w = 0) :
      cv s f (e • x) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ A
    · obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
      have h1 := hx _ hz
      have h2 : dist x (e⁻¹ • z) = e⁻¹ * dist (e • x) z := by
        have : x = e⁻¹ • (e • x) := by simp [smul_smul, he.ne']
        conv_lhs => rw [this]
        rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr he).le]
      have h3 : e * (d / 3) = 2 := by simp only [e]; field_simp; norm_num
      have h4 : 2 ≤ dist (e • x) z := by
        rw [h2] at h1
        have := mul_le_mul_of_nonneg_left h1 he.le
        rwa [h3, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul] at this
      have h5 := dist_triangle (e • x) y z
      have h6 : 1 < ‖e • x - y‖ := by rw [← dist_eq_norm]; linarith
      simp [hs _ h6]
    · simp [f, hy]
  have hb (s : E3 → ℝ) (hs : Continuous s) (hc : HasCompactSupport s) (x : E3) := cv_bound hs hc A (e • x)
  have hsm : ContDiff ℝ ∞ fun x : E3 => e • x := contDiff_const_smul e
  refine ⟨fun x => cv r f (e • x), fun j x => e * cv (r1 j) f (e • x),
    fun x => Matrix.of fun j k => e * (e * cv (r2 j k) f (e • x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hF.comp hsm).of_le (by simp)
  · exact fun j => (contDiff_const.mul ((hF1 j).comp hsm)).of_le (by simp)
  · intro x k
    rw [hscale, cv_fderiv hr hrc hf]
  · intro x j k
    have h : DifferentiableAt ℝ (fun x => cv (r1 j) f (e • x)) x :=
      ((hF1 j).comp hsm).differentiable (by simp) x
    rw [fderiv_const_mul h]
    change e * fderiv ℝ (fun x => cv (r1 j) f (e • x)) x (basisVec k) = _
    rw [hscale, cv_fderiv (hr1 j) (hr1c j) hf]
    rfl
  · intro x i j
    simp only [Matrix.of_apply]
    rw [show r2 i j = r2 j i from funext fun z => hsymm i j z]
  · intro x
    refine (hb r hr.continuous hrc x).trans ?_
    simp only [abs_of_nonneg (hn _), hone]
    linarith
  · intro x i
    rw [abs_mul, abs_of_pos he, show (1 + 6 * S1 + 36 * S2) / d = 6 / d * ((1 + 6 * S1 + 36 * S2) / 6) by ring]
    refine mul_le_mul_of_nonneg_left ?_ he.le
    linarith [hb (r1 i) (hr1 i).continuous (hr1c i) x, hS1 i]
  · intro x i j
    simp only [Matrix.of_apply]
    rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos he he),
      show (1 + 6 * S1 + 36 * S2) / d ^ 2 = 6 / d * (6 / d) * ((1 + 6 * S1 + 36 * S2) / 36) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos he he).le
    linarith [hb (r2 i j) (hr2 i j).continuous (hr2c i j) x, hS2 i j]
  · intro x hx
    refine ⟨hin x hx, fun i => ?_⟩
    have hmax : IsLocalMax (cv r f) (e • x) := Eventually.of_forall fun z => by rw [hin x hx]; exact hle z
    have h := cv_fderiv hr hrc hf (e • x) (basisVec i)
    rw [hmax.fderiv_eq_zero] at h
    have h' : cv (r1 i) f (e • x) = 0 := by simpa using h.symm
    change e * cv (r1 i) f (e • x) = 0
    rw [h', mul_zero]
  · intro x hx
    have h1 (i) := deriv_far hfar (basisVec i)
    refine ⟨hout x hx hfar, fun i => mul_eq_zero_of_right e (hout x hx (h1 i)), ?_⟩
    ext i j
    simp only [Matrix.of_apply, Matrix.zero_apply]
    rw [hout x hx (deriv_far (h1 i) (basisVec j)), mul_zero, mul_zero]

end SuspensionViscosity
