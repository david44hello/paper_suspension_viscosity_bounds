-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.WeakGrad
public import SuspensionViscosity.Proofs.BallGauss

/-!
# The flow around an isolated sphere, cut off by a vector potential
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

set_option maxHeartbeats 800000

private def H (x : E3) : ℝ := x 0 * x 1

private def D (x : E3) : E3 :=
  x 1 • basisVec 0 + x 0 • basisVec 1

private def T : M3 := Matrix.of fun i j => D (basisVec j) i

private def sqR (x : E3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

private lemma sqR_eq (x : E3) : sqR x = ‖x‖ ^ 2 := by
  simp [sqR, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs,
    sq_abs, add_assoc]

private lemma H_neg (x : E3) : H (-x) = H x := by
  simp [H]

private lemma D_neg (x : E3) : D (-x) = -D x := by
  ext i
  fin_cases i <;> simp [D, basisVec]

private lemma D_coord (x : E3) : D x 0 = x 1 ∧ D x 1 = x 0 ∧ D x 2 = 0 := by
  simp [D, basisVec]

private lemma T_eq : T = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, D, basisVec]

private lemma T_symm (i j : Fin 3) : T i j = T j i := by
  fin_cases i <;> fin_cases j <;>
    norm_num [T, D, basisVec]

private lemma D_cross (x : E3) :
    (-(1 / 2 : ℝ)) • D x =
      cross3 (-(1 / 2 : ℝ) • basisVec 2) x - x 1 • basisVec 0 := by
  ext i
  fin_cases i <;>
    norm_num [D, cross3, basisVec] <;> ring

private def rotMat (om : E3) : M3 :=
  Matrix.of fun i j => cross3 om (basisVec j) i

private lemma rotMat_apply (om x : E3) : mulV (rotMat om) x = cross3 om x := by
  ext i
  fin_cases i <;>
    simp [rotMat, mulV, cross3, basisVec,
      Fin.sum_univ_succ] <;> ring

private lemma rotMat_sym (om : E3) : symPart (rotMat om) = 0 := by
  ext i j
  change (1 / 2 : ℝ) * (cross3 om (basisVec j) i + cross3 om (basisVec i) j) = 0
  fin_cases i <;> fin_cases j <;> simp [cross3, basisVec]

private lemma cross_radial (om x : E3) :
    ∑ i, x i * cross3 om x i = 0 := by
  simp [Fin.sum_univ_succ, cross3]
  ring

private def insideMat : M3 := (-(1 / 2 : ℝ)) • T

private lemma insideMat_apply (x : E3) :
    mulV insideMat x = (-(1 / 2 : ℝ)) • D x := by
  obtain ⟨h0, h1, h2⟩ := D_coord x
  ext i
  change ∑ j, (-(1 / 2 : ℝ)) * T i j * x j = (-(1 / 2 : ℝ)) * D x i
  rw [T_eq, Fin.sum_univ_three]
  fin_cases i <;> simp [h0, h1, h2]

private lemma insideMat_trace : insideMat.trace = 0 := by
  norm_num [insideMat, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, T, D,
    basisVec]

-- The radial derivative divided by the radius.
private def rd (f : ℝ → ℝ) (r : ℝ) : ℝ := deriv f r / r

private def outerCut (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (16 * r - 4) ^ 2

private def innerCut (q r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r / q - 2)

private def raw (q r : ℝ) : ℝ :=
  q ^ 5 / (4 * r ^ 5) - 5 * q ^ 3 / (12 * r ^ 3)

private def profile (q r : ℝ) : ℝ :=
  innerCut q r * outerCut r * raw q r

private lemma outerCut_one {r : ℝ} (hr : r ≤ 1 / 4) : outerCut r = 1 := by
  rw [outerCut, Real.smoothTransition.zero_of_nonpos (by linarith : 16 * r - 4 ≤ 0)]
  norm_num

private lemma outerCut_zero {r : ℝ} (hr : 5 / 16 ≤ r) : outerCut r = 0 := by
  rw [outerCut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 16 * r - 4)]
  norm_num

private lemma innerCut_one {q r : ℝ} (hq : 0 < q) (hr : 3 * q / 4 ≤ r) :
    innerCut q r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : 3 ≤ 4 * r / q := (le_div_iff₀ hq).2 (by linarith)
  linarith

private lemma innerCut_zero {q r : ℝ} (hq : 0 < q) (hr : r ≤ q / 2) :
    innerCut q r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 4 * r / q ≤ 2 := (div_le_iff₀ hq).2 (by linarith)
  linarith

private lemma profile_zero_large (q : ℝ) {r : ℝ} (hr : 5 / 16 ≤ r) :
    profile q r = 0 := by
  simp [profile, outerCut_zero hr]

private lemma profile_zero_small {q r : ℝ} (hq : 0 < q) (hr : r ≤ q / 2) :
    profile q r = 0 := by
  simp [profile, innerCut_zero hq hr]

private lemma profile_raw {q r : ℝ} (hq : 0 < q) (hr : q ≤ r) (hR : r ≤ 1 / 4) :
    profile q r = raw q r := by
  simp [profile, innerCut_one hq (show 3 * q / 4 ≤ r by linarith), outerCut_one hR]

private lemma rd_zero_near {f : ℝ → ℝ} {r : ℝ}
    (h : ∀ᶠ t in 𝓝 r, f t = 0) : rd f r = 0 := by
  have he : f =ᶠ[𝓝 r] fun _ => (0 : ℝ) := h
  rw [rd, he.deriv_eq]
  simp

private lemma rd_zero_large {f : ℝ → ℝ} {b : ℝ}
    (h : ∀ r, b < r → f r = 0) (r : ℝ) (hr : b < r) : rd f r = 0 := by
  apply rd_zero_near
  filter_upwards [lt_mem_nhds hr] with t ht
  exact h t ht

private lemma profile_rd_raw {q r : ℝ} (hq : 0 < q) (hr : q ≤ r) (hR : r ≤ 1 / 4) :
    rd (profile q) r = -(5 * q ^ 5) / (4 * r ^ 7) + 5 * q ^ 3 / (4 * r ^ 5) := by
  have hr0 : 0 < r := hq.trans_le hr
  have hs : Real.smoothTransition (16 * r - 4) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsd : HasDerivAt (fun t => Real.smoothTransition (16 * t - 4))
      (deriv (fun t => Real.smoothTransition (16 * t - 4)) r) r := by
    refine DifferentiableAt.hasDerivAt ?_
    have h : ContDiff ℝ 1 fun t : ℝ => Real.smoothTransition (16 * t - 4) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact h.differentiable one_ne_zero r
  have ho : HasDerivAt outerCut 0 r := by
    have h := ((hsd.fun_pow 2).const_sub 1)
    refine h.congr_deriv ?_
    rw [hs]
    simp
  have hp5 : HasDerivAt (fun t : ℝ => q ^ 5 / (4 * t ^ 5)) (-(5 * q ^ 5) / (4 * r ^ 6)) r := by
    have h := (hasDerivAt_const r (q ^ 5)).fun_div ((hasDerivAt_pow 5 r).const_mul 4) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    norm_num
    ring
  have hp3 : HasDerivAt (fun t : ℝ => 5 * q ^ 3 / (12 * t ^ 3)) (-(5 * q ^ 3) / (4 * r ^ 4)) r := by
    have h := (hasDerivAt_const r (5 * q ^ 3)).fun_div ((hasDerivAt_pow 3 r).const_mul 12) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    norm_num
    ring
  have hd := ho.fun_mul (hp5.fun_sub hp3)
  have he : profile q =ᶠ[𝓝 r] fun t => outerCut t * (q ^ 5 / (4 * t ^ 5) - 5 * q ^ 3 / (12 * t ^ 3)) := by
    filter_upwards [lt_mem_nhds (show 3 * q / 4 < r by linarith)] with t ht
    simp only [profile, innerCut_one hq ht.le, one_mul, raw]
  rw [rd, he.deriv_eq, hd.deriv, outerCut_one hR]
  field_simp
  ring

private structure RadialSmooth (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  flat : ∀ᶠ r in 𝓝 (0 : ℝ), f r = 0

private lemma cut_smooth {q : ℝ} (hq : 0 < q) {h : ℝ → ℝ} (hh : ∀ r, 0 < r → ContDiffAt ℝ ∞ h r) :
    RadialSmooth (fun r => innerCut q r * outerCut r * h r) := by
  have hz {r : ℝ} (hr : r < q / 2) : ∀ᶠ t in 𝓝 r, innerCut q t * outerCut t * h t = 0 := by
    filter_upwards [gt_mem_nhds hr] with t ht
    rw [innerCut_zero hq (le_of_lt ht), zero_mul, zero_mul]
  refine ⟨contDiff_iff_contDiffAt.mpr fun r => ?_, hz (by linarith)⟩
  by_cases hr : r < q / 2
  · exact contDiffAt_const.congr_of_eventuallyEq (hz hr)
  · have hr0 : 0 < r := by linarith [not_lt.mp hr]
    have h1 : ContDiff ℝ ∞ (innerCut q) :=
      Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const q).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ outerCut :=
      contDiff_const.sub ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).pow 2)
    exact (h1.contDiffAt.mul h2.contDiffAt).mul (hh r hr0)

private lemma profile_smooth {q : ℝ} (hq : 0 < q) : RadialSmooth (profile q) := by
  refine cut_smooth hq (h := raw q) fun r hr => ?_
  have h5 : ContDiffAt ℝ ∞ (fun t : ℝ => q ^ 5 / (4 * t ^ 5)) r :=
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 5)) (by simp [hr.ne'])
  have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => 5 * q ^ 3 / (12 * t ^ 3)) r :=
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 3)) (by simp [hr.ne'])
  exact h5.sub h3

private lemma RadialSmooth.rd_smooth {f : ℝ → ℝ} (hf : RadialSmooth f) :
    RadialSmooth (rd f) := by
  have hz : ∀ᶠ r in 𝓝 (0 : ℝ), rd f r = 0 := by
    filter_upwards [hf.flat.eventually_nhds] with r hr
    exact rd_zero_near hr
  refine ⟨contDiff_iff_contDiffAt.mpr fun r => ?_, hz⟩
  by_cases hr : r = 0
  · subst hr
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf.smooth).2
    exact hd.contDiffAt.div contDiffAt_id hr

private lemma RadialSmooth.radial {f : ℝ → ℝ} (hf : RadialSmooth f) :
    ContDiff ℝ ∞ (fun x : E3 => f ‖x‖) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have h : ∀ᶠ y : E3 in 𝓝 0, f ‖y‖ = 0 := by
      have hc : Tendsto (fun y : E3 => ‖y‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm (E := E3)).tendsto 0
      exact hc.eventually hf.flat
    exact contDiffAt_const.congr_of_eventuallyEq h
  · exact hf.smooth.contDiffAt.comp x (contDiffAt_norm ℝ hx)

private lemma RadialSmooth.line {f : ℝ → ℝ} (hf : RadialSmooth f) (x : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => f ‖x + t • basisVec j‖) (rd f ‖x‖ * x j) 0 := by
  by_cases hx : x = 0
  · subst hx
    have h : ∀ᶠ t : ℝ in 𝓝 0, f ‖(0 : E3) + t • basisVec j‖ = 0 := by
      have hc : Tendsto (fun t : ℝ => ‖(0 : E3) + t • basisVec j‖) (𝓝 0) (𝓝 0) := by
        have h1 : Continuous fun t : ℝ => ‖(0 : E3) + t • basisVec j‖ := by fun_prop
        simpa using h1.tendsto 0
      exact hc.eventually hf.flat
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    simpa using h0.congr_of_eventuallyEq h
  · have h1 := hasDerivAt_norm_line hx (basisVec j)
    have h2 : HasDerivAt f (deriv f ‖x‖) ‖x + (0 : ℝ) • basisVec j‖ := by
      rw [zero_smul, add_zero]
      exact (hf.smooth.differentiable (by simp) _).hasDerivAt
    refine (h2.comp (0 : ℝ) h1).congr_deriv ?_
    have h3 : ⟪x, basisVec j⟫ = x j := by simp [basisVec, EuclideanSpace.inner_single_right]
    rw [h3, rd]
    ring

-- Coefficients of the velocity and its gradient.
private def ca (f : ℝ → ℝ) (x : E3) : ℝ :=
  3 * f ‖x‖ + sqR x * rd f ‖x‖

private def cb (f : ℝ → ℝ) (x : E3) : ℝ :=
  -2 * rd f ‖x‖

private def ca₁ (f : ℝ → ℝ) (x : E3) : ℝ :=
  5 * rd f ‖x‖ + sqR x * rd (rd f) ‖x‖

private def cb₁ (f : ℝ → ℝ) (x : E3) : ℝ :=
  -2 * rd (rd f) ‖x‖

private def velocity (f : ℝ → ℝ) (x : E3) : E3 :=
  ca f x • D x + (cb f x * H x) • x

private def gradient (f : ℝ → ℝ) (x : E3) : M3 :=
  Matrix.of fun i j =>
    ca₁ f x * x j * D x i + ca f x * T i j +
    cb₁ f x * x j * H x * x i + cb f x * D x j * x i +
    cb f x * H x * basisVec j i

private lemma velocity_odd (f : ℝ → ℝ) (x : E3) :
    velocity f (-x) = -velocity f x := by
  have hs : sqR (-x) = sqR x := by simp [sqR_eq]
  simp only [velocity, ca, cb, hs, H_neg, D_neg, norm_neg, smul_neg, neg_add]

private lemma gradient_trace (f : ℝ → ℝ) (x : E3) : (gradient f x).trace = 0 := by
  simp [gradient, Matrix.trace, Matrix.diag, Fin.sum_univ_succ, ca₁, cb₁, cb, ca,
    H, T, D, sqR, basisVec]
  ring

private lemma ca_raw {q : ℝ} (hq : 0 < q) (x : E3)
    (hx : q ≤ ‖x‖) (hX : ‖x‖ ≤ 1 / 4) :
    ca (profile q) x = -(q ^ 5) / (2 * ‖x‖ ^ 5) := by
  have hr : 0 < ‖x‖ := lt_of_lt_of_le hq hx
  rw [ca, sqR_eq, profile_raw hq hx hX, profile_rd_raw hq hx hX, raw]
  field_simp
  ring

private lemma cb_raw {q : ℝ} (hq : 0 < q) (x : E3)
    (hx : q ≤ ‖x‖) (hX : ‖x‖ ≤ 1 / 4) :
    cb (profile q) x =
      5 * q ^ 5 / (2 * ‖x‖ ^ 7) - 5 * q ^ 3 / (2 * ‖x‖ ^ 5) := by
  rw [cb, profile_rd_raw hq hx hX]
  ring

private lemma velocity_zero (q : ℝ) (x : E3) (hx : 1 / 3 ≤ ‖x‖) :
    velocity (profile q) x = 0 := by
  have h : 5 / 16 < ‖x‖ := by linarith
  have hd := rd_zero_large (f := profile q) (b := 5 / 16)
    (fun _ ht => profile_zero_large q ht.le) ‖x‖ h
  simp [velocity, ca, cb, hd, profile_zero_large q h.le]

private lemma gradient_zero (q : ℝ) (x : E3) (hx : 1 / 3 ≤ ‖x‖) :
    gradient (profile q) x = 0 := by
  have h : 5 / 16 < ‖x‖ := by linarith
  have h₀ : ∀ r, 5 / 16 < r → profile q r = 0 :=
    fun _ ht => profile_zero_large q ht.le
  have h₁ := rd_zero_large h₀
  have h₂ := rd_zero_large h₁
  ext i j
  simp [gradient, ca, cb, ca₁, cb₁, h₀ _ h, h₁ _ h, h₂ _ h]

-- The scalar part of the stress is chosen to cancel the tangential force.
private def beta (f : ℝ → ℝ) (x : E3) : ℝ :=
  3 * rd f ‖x‖ + sqR x * rd (rd f) ‖x‖

private def kap (f : ℝ → ℝ) (x : E3) : ℝ :=
  -4 * rd (rd f) ‖x‖

private def nu (f : ℝ → ℝ) (x : E3) : ℝ :=
  -25 * rd f ‖x‖ - 12 * sqR x * rd (rd f) ‖x‖ -
    sqR x ^ 2 * rd (rd (rd f)) ‖x‖

private def stress (f : ℝ → ℝ) (x : E3) : M3 :=
  Matrix.of fun i j =>
    2 * ca f x * T i j +
    beta f x * (D x i * x j + x i * D x j) +
    kap f x * H x * x i * x j +
    nu f x * H x * basisVec j i

private def forceCoeff (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -63 * rd (rd f) r - 18 * r ^ 2 * rd (rd (rd f)) r -
    r ^ 4 * rd (rd (rd (rd f))) r

private lemma stress_eq (f : ℝ → ℝ) (x : E3) (i j : Fin 3) :
    stress f x i j =
      gradient f x i j + gradient f x j i +
        (nu f x - 2 * cb f x) * H x * basisVec j i := by
  have he : basisVec i j = basisVec j i := by
    simp [basisVec, eq_comm]
  simp only [stress, gradient, Matrix.of_apply, beta, kap, ca₁, cb₁, cb,
    T_symm j i, he]
  ring

private lemma stress_pair (f : ℝ → ℝ) (x : E3) (G : M3) (hG : G.trace = 0) :
    frob (stress f x) G = 2 * frob (symPart (gradient f x)) (symPart G) := by
  have ht : G 0 0 + G 1 1 + G 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, add_assoc] using hG
  simp only [frob, Fin.sum_univ_succ, stress_eq, symPart, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  norm_num [basisVec]
  linear_combination (nu f x - 2 * cb f x) * H x * ht

private lemma stress_zero (q : ℝ) (x : E3) (hx : 1 / 3 ≤ ‖x‖) :
    stress (profile q) x = 0 := by
  have h : 5 / 16 < ‖x‖ := by linarith
  have h₀ : ∀ r, 5 / 16 < r → profile q r = 0 :=
    fun _ ht => profile_zero_large q ht.le
  have h₁ := rd_zero_large h₀
  have h₂ := rd_zero_large h₁
  have h₃ := rd_zero_large h₂
  ext i j
  simp [stress, ca, beta, kap, nu, h₀ _ h, h₁ _ h, h₂ _ h, h₃ _ h]

private lemma force_zero_large (q : ℝ) (r : ℝ) (hr : 1 / 3 ≤ r) :
    forceCoeff (profile q) r = 0 := by
  have h : 5 / 16 < r := by linarith
  have h₀ : ∀ t, 5 / 16 < t → profile q t = 0 :=
    fun _ ht => profile_zero_large q ht.le
  have h₁ := rd_zero_large h₀
  have h₂ := rd_zero_large h₁
  have h₃ := rd_zero_large h₂
  have h₄ := rd_zero_large h₃
  simp [forceCoeff, h₂ _ h, h₃ _ h, h₄ _ h]

private lemma rd_power {f : ℝ → ℝ} {r A B : ℝ} {m n : ℕ} (hr : r ≠ 0)
    (h : ∀ᶠ t in 𝓝 r, f t = A / t ^ m + B / t ^ n) :
    rd f r = -(m * A) / r ^ (m + 2) + -(n * B) / r ^ (n + 2) := by
  have hp (C : ℝ) (k : ℕ) : HasDerivAt (fun t : ℝ => C / t ^ k) (-(k * C) / r ^ (k + 1)) r := by
    have h1 := (hasDerivAt_const r C).fun_div (hasDerivAt_pow k r) (pow_ne_zero k hr)
    refine h1.congr_deriv ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have he : f =ᶠ[𝓝 r] fun t => A / t ^ m + B / t ^ n := h
  rw [rd, he.deriv_eq, ((hp A m).fun_add (hp B n)).deriv, add_div, div_div, div_div, ← pow_succ, ← pow_succ]

private lemma rd_power_near {f : ℝ → ℝ} {r A B : ℝ} {m n : ℕ} (hr : r ≠ 0)
    (h : ∀ᶠ t in 𝓝 r, f t = A / t ^ m + B / t ^ n) :
    ∀ᶠ t in 𝓝 r, rd f t = -(m * A) / t ^ (m + 2) + -(n * B) / t ^ (n + 2) := by
  filter_upwards [h.eventually_nhds, isOpen_ne.mem_nhds hr] with t ht ht0
  exact rd_power ht0 ht

private lemma force_zero_middle {q r : ℝ} (hq : 0 < q)
    (hr : q ≤ r) (hR : r < 1 / 4) :
    forceCoeff (profile q) r = 0 := by
  have hr0 : r ≠ 0 := (hq.trans_le hr).ne'
  have h0 : ∀ᶠ t in 𝓝 r, profile q t = (q ^ 5 / 4) / t ^ 5 + (-(5 * q ^ 3 / 12)) / t ^ 3 := by
    filter_upwards [lt_mem_nhds (show 3 * q / 4 < r by linarith), gt_mem_nhds hR] with t ht ht'
    rw [profile, innerCut_one hq ht.le, outerCut_one ht'.le, raw]
    field_simp
    ring
  have h2 := rd_power_near hr0 (rd_power_near hr0 h0)
  have h3 := rd_power_near hr0 h2
  have h4 := rd_power_near hr0 h3
  rw [forceCoeff, h2.self_of_nhds, h3.self_of_nhds, h4.self_of_nhds]
  push_cast
  field_simp
  ring

private lemma force_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ q r : ℝ, 0 < q → q < 1 / 4 →
      1 / 4 ≤ r → r ≤ 1 / 3 → |forceCoeff (profile q) r| ≤ C * q ^ 3 := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  let g5 : ℝ → ℝ := fun r => innerCut (1 / 4) r * outerCut r * (1 / (4 * r ^ 5))
  let g3 : ℝ → ℝ := fun r => innerCut (1 / 4) r * outerCut r * (-5 / (12 * r ^ 3))
  have hg5 : RadialSmooth g5 := cut_smooth h4 fun r hr =>
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 5)) (by simp [hr.ne'])
  have hg3 : RadialSmooth g3 := cut_smooth h4 fun r hr =>
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 3)) (by simp [hr.ne'])
  have hlin {f u v : ℝ → ℝ} {A B r : ℝ} (hu : RadialSmooth u) (hv : RadialSmooth v)
      (h : ∀ᶠ t in 𝓝 r, f t = A * u t + B * v t) : ∀ᶠ t in 𝓝 r, rd f t = A * rd u t + B * rd v t := by
    filter_upwards [h.eventually_nhds] with t ht
    have he : f =ᶠ[𝓝 t] fun t => A * u t + B * v t := ht
    have hd := ((hu.smooth.differentiable (by simp) t).hasDerivAt.const_mul A).fun_add
      ((hv.smooth.differentiable (by simp) t).hasDerivAt.const_mul B)
    rw [rd, he.deriv_eq, hd.deriv, rd, rd]
    ring
  have hcont {f : ℝ → ℝ} (hf : RadialSmooth f) : Continuous (forceCoeff f) := by
    have c2 := hf.rd_smooth.rd_smooth.smooth.continuous
    have c3 := hf.rd_smooth.rd_smooth.rd_smooth.smooth.continuous
    have c4 := hf.rd_smooth.rd_smooth.rd_smooth.rd_smooth.smooth.continuous
    unfold forceCoeff
    fun_prop
  obtain ⟨M5, hM5⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 4 : ℝ) (1 / 3))
    (hcont hg5).continuousOn
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 4 : ℝ) (1 / 3))
    (hcont hg3).continuousOn
  refine ⟨|M5| + |M3| + 1, by positivity, fun q r hq hq4 hr hr3 => ?_⟩
  have h0 : ∀ᶠ t in 𝓝 r, profile q t = q ^ 5 * g5 t + q ^ 3 * g3 t := by
    filter_upwards [lt_mem_nhds (show 3 / 16 < r by linarith)] with t ht
    have ht0 : 0 < t := by linarith
    simp only [profile, g5, g3, raw]
    rw [innerCut_one hq (by linarith), innerCut_one h4 (by linarith)]
    ring
  have h2 := hlin hg5.rd_smooth hg3.rd_smooth (hlin hg5 hg3 h0)
  have h3 := hlin hg5.rd_smooth.rd_smooth hg3.rd_smooth.rd_smooth h2
  have h4' := hlin hg5.rd_smooth.rd_smooth.rd_smooth hg3.rd_smooth.rd_smooth.rd_smooth h3
  have he : forceCoeff (profile q) r = q ^ 5 * forceCoeff g5 r + q ^ 3 * forceCoeff g3 r := by
    rw [forceCoeff, h2.self_of_nhds, h3.self_of_nhds, h4'.self_of_nhds, forceCoeff, forceCoeff]
    ring
  have b5 : |forceCoeff g5 r| ≤ |M5| := (hM5 r ⟨hr, hr3⟩).trans (le_abs_self _)
  have b3 : |forceCoeff g3 r| ≤ |M3| := (hM3 r ⟨hr, hr3⟩).trans (le_abs_self _)
  have hq5 : q ^ 5 ≤ q ^ 3 := pow_le_pow_of_le_one hq.le (by linarith) (by norm_num)
  have hq3 : 0 < q ^ 3 := by positivity
  rw [he]
  calc
    |q ^ 5 * forceCoeff g5 r + q ^ 3 * forceCoeff g3 r| ≤ |q ^ 5 * forceCoeff g5 r| + |q ^ 3 * forceCoeff g3 r| :=
      abs_add_le _ _
    _ = q ^ 5 * |forceCoeff g5 r| + q ^ 3 * |forceCoeff g3 r| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q ^ 5), abs_of_pos hq3]
    _ ≤ q ^ 3 * |M5| + q ^ 3 * |M3| := by gcongr
    _ ≤ (|M5| + |M3| + 1) * q ^ 3 := by nlinarith

private lemma force_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q r : ℝ, 0 < q → q < 1 / 4 →
      q ≤ r → r ≤ 1 / 3 → |forceCoeff (profile q) r| ≤ C * q ^ 3 := by
  obtain ⟨C, hC, h⟩ := force_uniform
  refine ⟨C, hC, ?_⟩
  intro q r hq hQ hr hR
  by_cases ht : r < 1 / 4
  · rw [force_zero_middle hq hr ht, abs_zero]
    positivity
  · exact h q r hq hQ (le_of_not_gt ht) hR

private lemma velocity_smooth_aux {F G : E3 → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x : E3 => (3 * F x + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * G x) •
      (x 1 • basisVec 0 + x 0 • basisVec 1) + (-2 * G x * (x 0 * x 1)) • x) := by
  fun_prop

private lemma velocity_smooth {f : ℝ → ℝ} (hf : RadialSmooth f) : ContDiff ℝ ∞ (velocity f) :=
  velocity_smooth_aux hf.radial hf.rd_smooth.radial

private lemma stress_smooth_aux {F₀ F₁ F₂ F₃ : E3 → ℝ} (h₀ : ContDiff ℝ ∞ F₀) (h₁ : ContDiff ℝ ∞ F₁)
    (h₂ : ContDiff ℝ ∞ F₂) (h₃ : ContDiff ℝ ∞ F₃) (t d e₀ e₁ f₀ f₁ : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x : E3 =>
      2 * (3 * F₀ x + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * F₁ x) * t +
      (3 * F₁ x + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * F₂ x) *
        ((x 1 * e₀ + x 0 * e₁) * x j + x i * (x 1 * f₀ + x 0 * f₁)) +
      -4 * F₂ x * (x 0 * x 1) * x i * x j +
      (-25 * F₁ x - 12 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * F₂ x - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 * F₃ x) *
        (x 0 * x 1) * d) := by
  fun_prop

private lemma stress_smooth {f : ℝ → ℝ} (hf : RadialSmooth f) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => stress f x i j) :=
  stress_smooth_aux hf.radial hf.rd_smooth.radial hf.rd_smooth.rd_smooth.radial
    hf.rd_smooth.rd_smooth.rd_smooth.radial (T i j) (basisVec j i) (basisVec 0 i) (basisVec 1 i)
    (basisVec 0 j) (basisVec 1 j) i j

-- Derivatives along the coordinate lines.
private lemma coord_line (x : E3) (j k : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • basisVec j) k) (basisVec j k) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec j k)).const_add (x k)
  simpa using h

private lemma sqR_line (x : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => sqR (x + t • basisVec j)) (2 * x j) 0 := by
  have h := (((coord_line x j 0).fun_pow 2).fun_add ((coord_line x j 1).fun_pow 2)).fun_add
    ((coord_line x j 2).fun_pow 2)
  refine h.congr_deriv ?_
  fin_cases j <;> simp [basisVec]

private lemma D_line (x : E3) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => D (x + t • basisVec j) i) (T i j) 0 := by
  exact ((coord_line x j 1).mul_const (basisVec 0 i)).fun_add ((coord_line x j 0).mul_const (basisVec 1 i))

private lemma H_line (x : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => H (x + t • basisVec j)) (D x j) 0 := by
  have h := (coord_line x j 0).fun_mul (coord_line x j 1)
  refine h.congr_deriv ?_
  fin_cases j <;> simp [D, basisVec]

private lemma velocity_line {f : ℝ → ℝ} (hf : RadialSmooth f) (x : E3) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => velocity f (x + t • basisVec j) i) (gradient f x i j) 0 := by
  have a : HasDerivAt (fun t : ℝ => ca f (x + t • basisVec j)) (ca₁ f x * x j) 0 := by
    refine (((hf.line x j).const_mul 3).fun_add ((sqR_line x j).fun_mul (hf.rd_smooth.line x j))).congr_deriv ?_
    simp only [zero_smul, add_zero, ca₁]
    ring
  have b : HasDerivAt (fun t : ℝ => cb f (x + t • basisVec j)) (cb₁ f x * x j) 0 := by
    refine ((hf.rd_smooth.line x j).const_mul (-2)).congr_deriv ?_
    simp only [cb₁]
    ring
  have h := (a.fun_mul (D_line x i j)).fun_add ((b.fun_mul (H_line x j)).fun_mul (coord_line x j i))
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, gradient, Matrix.of_apply]
  ring

private lemma stress_line {f : ℝ → ℝ} (hf : RadialSmooth f) (x : E3) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => stress f (x + t • basisVec j) i j)
      (2 * (ca₁ f x * x j) * T i j +
        ((5 * rd (rd f) ‖x‖ + sqR x * rd (rd (rd f)) ‖x‖) * x j * (D x i * x j + x i * D x j) +
          beta f x * (T i j * x j + D x i * basisVec j j + (basisVec j i * D x j + x i * T j j))) +
        (((-4 * rd (rd (rd f)) ‖x‖ * x j * H x + kap f x * D x j) * x i + kap f x * H x * basisVec j i) * x j +
          kap f x * H x * x i * basisVec j j) +
        ((-49 * rd (rd f) ‖x‖ - 16 * sqR x * rd (rd (rd f)) ‖x‖ - sqR x ^ 2 * rd (rd (rd (rd f))) ‖x‖) * x j * H x +
          nu f x * D x j) * basisVec j i) 0 := by
  have s := sqR_line x j
  have r1 := hf.rd_smooth.line x j
  have r2 := hf.rd_smooth.rd_smooth.line x j
  have r3 := hf.rd_smooth.rd_smooth.rd_smooth.line x j
  have a : HasDerivAt (fun t : ℝ => ca f (x + t • basisVec j)) (ca₁ f x * x j) 0 := by
    refine (((hf.line x j).const_mul 3).fun_add (s.fun_mul r1)).congr_deriv ?_
    simp only [zero_smul, add_zero, ca₁]
    ring
  have b : HasDerivAt (fun t : ℝ => beta f (x + t • basisVec j))
      ((5 * rd (rd f) ‖x‖ + sqR x * rd (rd (rd f)) ‖x‖) * x j) 0 := by
    refine ((r1.const_mul 3).fun_add (s.fun_mul r2)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have k : HasDerivAt (fun t : ℝ => kap f (x + t • basisVec j)) (-4 * rd (rd (rd f)) ‖x‖ * x j) 0 := by
    refine (r2.const_mul (-4)).congr_deriv ?_
    ring
  have n : HasDerivAt (fun t : ℝ => nu f (x + t • basisVec j))
      ((-49 * rd (rd f) ‖x‖ - 16 * sqR x * rd (rd (rd f)) ‖x‖ - sqR x ^ 2 * rd (rd (rd (rd f))) ‖x‖) * x j) 0 := by
    refine (((r1.const_mul (-25)).fun_sub ((s.const_mul 12).fun_mul r2)).fun_sub
      ((s.fun_pow 2).fun_mul r3)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have ci := coord_line x j i
  have cj := coord_line x j j
  have h := (((a.const_mul 2).mul_const (T i j)).fun_add
    (b.fun_mul (((D_line x i j).fun_mul cj).fun_add (ci.fun_mul (D_line x j j))))).fun_add
      (((k.fun_mul (H_line x j)).fun_mul ci).fun_mul cj)
  have h' := h.fun_add ((n.fun_mul (H_line x j)).mul_const (basisVec j i))
  refine h'.congr_deriv ?_
  simp only [zero_smul, add_zero]

private lemma stress_div_sum (f : ℝ → ℝ) (x : E3) (i : Fin 3) :
    ∑ j, (2 * (ca₁ f x * x j) * T i j +
        ((5 * rd (rd f) ‖x‖ + sqR x * rd (rd (rd f)) ‖x‖) * x j * (D x i * x j + x i * D x j) +
          beta f x * (T i j * x j + D x i * basisVec j j + (basisVec j i * D x j + x i * T j j))) +
        (((-4 * rd (rd (rd f)) ‖x‖ * x j * H x + kap f x * D x j) * x i + kap f x * H x * basisVec j i) * x j +
          kap f x * H x * x i * basisVec j j) +
        ((-49 * rd (rd f) ‖x‖ - 16 * sqR x * rd (rd (rd f)) ‖x‖ - sqR x ^ 2 * rd (rd (rd (rd f))) ‖x‖) * x j * H x +
          nu f x * D x j) * basisVec j i) = forceCoeff f ‖x‖ * H x * x i := by
  have hF : forceCoeff f ‖x‖ = -63 * rd (rd f) ‖x‖ - 18 * sqR x * rd (rd (rd f)) ‖x‖ -
      sqR x ^ 2 * rd (rd (rd (rd f))) ‖x‖ := by
    rw [sqR_eq, forceCoeff]
    ring
  obtain ⟨h0, h1, h2⟩ := D_coord x
  rw [hF, T_eq, Fin.sum_univ_three]
  fin_cases i <;> simp [h0, h1, h2, basisVec, ca₁, beta, kap, nu, H, sqR] <;> ring

-- Scaling back to the physical coordinates.
private def scaled (l : ℝ) (x : E3) : E3 := l⁻¹ • x

private def outside (a l : ℝ) (x : E3) : E3 :=
  l • velocity (profile (a / l)) (scaled l x)

private def disturbance (a l : ℝ) (x : E3) : E3 :=
  if ‖x‖ ≤ a then mulV insideMat x else outside a l x

private def disturbanceGrad (a l : ℝ) (x : E3) : M3 :=
  if ‖x‖ ≤ a then insideMat else gradient (profile (a / l)) (scaled l x)

private def testStress (a l : ℝ) (x : E3) : M3 :=
  stress (profile (a / l)) (scaled l x)

private lemma scaled_norm {l : ℝ} (hl : 0 < l) (x : E3) :
    ‖scaled l x‖ = ‖x‖ / l := by
  rw [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
  ring

private lemma scaled_D (l : ℝ) (x : E3) :
    D (scaled l x) = l⁻¹ • D x := by
  ext i
  simp [D, scaled]
  ring

private lemma scaled_H (l : ℝ) (x : E3) :
    H (scaled l x) = l⁻¹ ^ 2 * H x := by
  simp [H, scaled]
  ring

private lemma outside_iso {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (x : E3) (hx : a ≤ ‖x‖) (hX : ‖x‖ ≤ l / 4) :
    outside a l x = uIso 1 a x - x 1 • basisVec 0 := by
  have hq : 0 < a / l := div_pos ha hl
  have hy : a / l ≤ ‖scaled l x‖ := by
    rw [scaled_norm hl]
    exact div_le_div_of_nonneg_right hx hl.le
  have hY : ‖scaled l x‖ ≤ 1 / 4 := by
    rw [scaled_norm hl]
    exact (div_le_iff₀ hl).2 (by linarith)
  have hr : 0 < ‖x‖ := ha.trans_le hx
  rw [outside, velocity, ca_raw hq _ hy hY, cb_raw hq _ hy hY,
    scaled_norm hl, scaled_D, scaled_H]
  ext i
  simp [uIso, scaled, D, H]
  field_simp
  ring

private lemma outside_boundary {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l)
    (x : E3) (hx : ‖x‖ = a) : outside a l x = mulV insideMat x := by
  have hl : 0 < l := by linarith
  rw [outside_iso ha hl x hx.ge (by linarith), insideMat_apply]
  ext i
  simp [uIso, D, hx]
  field_simp
  ring

private lemma outside_zero {a l : ℝ} (hl : 0 < l) (x : E3) (hx : l / 3 ≤ ‖x‖) :
    outside a l x = 0 := by
  have hy : 1 / 3 ≤ ‖scaled l x‖ := by
    rw [scaled_norm hl]
    exact (le_div_iff₀ hl).2 (by linarith)
  rw [outside, velocity_zero _ _ hy, smul_zero]

private lemma testStress_zero {a l : ℝ} (hl : 0 < l) (x : E3)
    (hx : l / 3 ≤ ‖x‖) : testStress a l x = 0 := by
  apply stress_zero
  rw [scaled_norm hl]
  exact (le_div_iff₀ hl).2 (by linarith)

private lemma disturbance_odd (a l : ℝ) (x : E3) :
    disturbance a l (-x) = -disturbance a l x := by
  have hs : scaled l (-x) = -scaled l x := by simp [scaled]
  simp only [disturbance, norm_neg]
  split
  · rw [insideMat_apply, insideMat_apply, D_neg, smul_neg]
  · rw [outside, outside, hs, velocity_odd, smul_neg]

private lemma disturbance_zero {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l)
    (x : E3) (hx : l / 3 ≤ ‖x‖) : disturbance a l x = 0 := by
  have hl : 0 < l := by linarith
  rw [disturbance, if_neg (by linarith : ¬ ‖x‖ ≤ a)]
  exact outside_zero hl x hx

private lemma disturbance_inside {a l : ℝ} (x : E3) (hx : ‖x‖ ≤ a) :
    disturbance a l x =
      cross3 (-(1 / 2 : ℝ) • basisVec 2) x - x 1 • basisVec 0 := by
  rw [disturbance, if_pos hx, insideMat_apply, D_cross]

private lemma disturbance_iso {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l)
    (x : E3) (hx : a ≤ ‖x‖) (hX : ‖x‖ ≤ l / 4) :
    disturbance a l x = uIso 1 a x - x 1 • basisVec 0 := by
  have hl : 0 < l := by linarith
  rw [← outside_iso ha hl x hx hX, disturbance]
  split
  · next h => exact (outside_boundary ha hal x (le_antisymm h hx)).symm
  · rfl

private lemma disturbance_solenoidal (a l : ℝ) :
    IsSolenoidal (disturbanceGrad a l) := by
  apply ae_of_all
  intro x
  rw [disturbanceGrad]
  split
  · exact insideMat_trace
  · exact gradient_trace _ _

private lemma disturbanceGrad_zero {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l)
    (x : E3) (hx : l / 3 ≤ ‖x‖) : disturbanceGrad a l x = 0 := by
  have hl : 0 < l := by linarith
  rw [disturbanceGrad, if_neg (by linarith : ¬ ‖x‖ ≤ a)]
  apply gradient_zero
  rw [scaled_norm hl]
  exact (le_div_iff₀ hl).2 (by linarith)

private lemma outside_smooth {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    ContDiff ℝ ∞ (outside a l) := by
  exact ((velocity_smooth (profile_smooth (div_pos ha hl))).comp (contDiff_const_smul l⁻¹)).const_smul l

private lemma testStress_smooth {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (i j : Fin 3) : ContDiff ℝ ∞ (fun x => testStress a l x i j) := by
  exact (stress_smooth (profile_smooth (div_pos ha hl)) i j).comp (contDiff_const_smul l⁻¹)

private lemma testStress_compact {a l : ℝ} (hl : 0 < l) (i j : Fin 3) :
    HasCompactSupport (fun x => testStress a l x i j) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E3) (l / 3))
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have hz : testStress a l x = 0 := testStress_zero hl x h.le
  exact hx (by simp [hz])

private lemma glue_lipschitz {f g h : E3 → E3} {a : ℝ} {K L : NNReal} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (h1 : ∀ x, ‖x‖ ≤ a → h x = f x) (h2 : ∀ x, a ≤ ‖x‖ → h x = g x) :
    LipschitzWith (max K L) h := by
  have key (x y : E3) (hx : ‖x‖ ≤ a) (hy : a ≤ ‖y‖) : dist (h x) (h y) ≤ (max K L : NNReal) * dist x y := by
    have hc : ContinuousOn (fun t : ℝ => ‖x + t • (y - x)‖) (Icc 0 1) := by fun_prop
    have hiv := intermediate_value_Icc zero_le_one hc
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := hiv (show a ∈ Icc _ _ by simpa using ⟨hx, hy⟩)
    have hza : ‖x + t • (y - x)‖ = a := ht
    have d1 : dist x (x + t • (y - x)) = t * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show x - (x + t • (y - x)) = t • (x - y) by module, norm_smul,
        Real.norm_of_nonneg ht0]
    have d2 : dist (x + t • (y - x)) y = (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, show x + t • (y - x) - y = (1 - t) • (x - y) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    have e1 := hf.dist_le_mul x (x + t • (y - x))
    have e2 := hg.dist_le_mul (x + t • (y - x)) y
    rw [← h1 _ hx, ← h1 _ hza.le, d1] at e1
    rw [← h2 _ hy, ← h2 _ hza.ge, d2] at e2
    have hK : (K : ℝ) ≤ (max K L : NNReal) := by exact_mod_cast le_max_left K L
    have hL : (L : ℝ) ≤ (max K L : NNReal) := by exact_mod_cast le_max_right K L
    have hd : 0 ≤ dist x y := dist_nonneg
    calc
      dist (h x) (h y) ≤ dist (h x) (h (x + t • (y - x))) + dist (h (x + t • (y - x))) (h y) :=
        dist_triangle _ _ _
      _ ≤ K * (t * dist x y) + L * ((1 - t) * dist x y) := add_le_add e1 e2
      _ ≤ (max K L : NNReal) * (t * dist x y) + (max K L : NNReal) * ((1 - t) * dist x y) :=
        add_le_add (mul_le_mul_of_nonneg_right hK (by positivity))
          (mul_le_mul_of_nonneg_right hL (mul_nonneg (by linarith) hd))
      _ = _ := by ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_total ‖x‖ a with hx | hx <;> rcases le_total ‖y‖ a with hy | hy
  · rw [h1 x hx, h1 y hy]
    exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K L) dist_nonneg)
  · exact key x y hx hy
  · rw [dist_comm, dist_comm x y]
    exact key y x hy hx
  · rw [h2 x hx, h2 y hy]
    exact (hg.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K L) dist_nonneg)

private lemma disturbance_lipschitz {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l) :
    ∃ K, LipschitzWith K (disturbance a l) := by
  have hl : 0 < l := by linarith
  have hc : HasCompactSupport (outside a l) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (l / 3)) ?_
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (outside_zero hl x h.le)
  obtain ⟨L, hL⟩ := ((outside_smooth ha hl).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
    hc one_ne_zero
  refine ⟨_, glue_lipschitz (mulVL insideMat).lipschitz hL (h := disturbance a l) (a := a) ?_ ?_⟩
  · intro x hx
    rw [disturbance, if_pos hx]
    rfl
  · intro x hx
    rw [disturbance]
    split
    · next h => exact (outside_boundary ha hal x (le_antisymm h hx)).symm
    · rfl

private lemma scaled_line {G : E3 → ℝ} {d : ℝ} (l : ℝ) (x : E3) (j : Fin 3)
    (h : HasDerivAt (fun t : ℝ => G (scaled l x + t • basisVec j)) d 0) :
    HasDerivAt (fun t : ℝ => G (scaled l (x + t • basisVec j))) (d * l⁻¹) 0 := by
  have h' : HasDerivAt (fun t : ℝ => G (scaled l x + t • basisVec j)) d ((0 : ℝ) * l⁻¹) := by rwa [zero_mul]
  have h2 : HasDerivAt (fun t : ℝ => t * l⁻¹) l⁻¹ 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).mul_const l⁻¹
  have h3 := HasDerivAt.comp (0 : ℝ) h' h2
  have he : (fun t : ℝ => G (scaled l (x + t • basisVec j))) =
      (fun t : ℝ => G (scaled l x + t • basisVec j)) ∘ fun t => t * l⁻¹ := by
    funext t
    simp only [Function.comp_def, scaled]
    congr 1
    module
  rw [he]
  exact h3

private lemma outside_derivative {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (x : E3) (i j : Fin 3) :
    lineDeriv ℝ (fun y => outside a l y i) x (basisVec j) =
      gradient (profile (a / l)) (scaled l x) i j := by
  have h := (scaled_line (G := fun y => velocity (profile (a / l)) y i) l x j
    (velocity_line (profile_smooth (div_pos ha hl)) (scaled l x) i j)).const_mul l
  have h' : HasDerivAt (fun t : ℝ => outside a l (x + t • basisVec j) i) _ 0 := h
  rw [lineDeriv, h'.deriv]
  field_simp

private lemma inside_derivative (A : M3) (x : E3) (i j : Fin 3) :
    lineDeriv ℝ (fun y => mulV A y i) x (basisVec j) = A i j := by
  have h : HasDerivAt (fun t : ℝ => mulV A x i + t * A i j) (A i j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (A i j)).const_add (mulV A x i)
  have he : (fun t : ℝ => mulV A (x + t • basisVec j) i) = fun t => mulV A x i + t * A i j := by
    funext t
    rw [← mulV_basisVec A i j, ← mulVL_apply, map_add, map_smul]
    rfl
  rw [lineDeriv, he, h.deriv]

private lemma disturbance_weak {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l) :
    IsWeakGrad (disturbance a l) (disturbanceGrad a l) := by
  have hl : 0 < l := by linarith
  obtain ⟨K, hK⟩ := disturbance_lipschitz ha hal
  have hw := isWeakGrad_of_lipschitz hK
  have he : ∀ᵐ x, ∀ i j, lineDeriv ℝ (fun y => disturbance a l y i) x (basisVec j) =
      disturbanceGrad a l x i j := by
    filter_upwards [ae_norm_ne a] with x hx i j
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 : (fun y => disturbance a l y i) =ᶠ[𝓝 x] fun y => mulV insideMat y i := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
        rw [disturbance, if_pos (le_of_lt hy)]
      rw [h1.lineDeriv_eq, inside_derivative, disturbanceGrad, if_pos h.le]
    · have h1 : (fun y => disturbance a l y i) =ᶠ[𝓝 x] fun y => outside a l y i := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
        rw [disturbance, if_neg (not_le.mpr hy)]
      rw [h1.lineDeriv_eq, outside_derivative ha hl, disturbanceGrad, if_neg (not_le.mpr h)]
  refine ⟨hw.locInt_u, fun i j => ?_, fun φ hφ hc i j => ?_⟩
  · refine (hw.locInt_G i j).congr ?_
    filter_upwards [he] with x hx
    exact hx i j
  · rw [hw.parts φ hφ hc i j]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    exact congrArg (· * φ x) (hx i j)

private lemma disturbance_memLp {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l)
    (i j : Fin 3) : MemLp (fun x => disturbanceGrad a l x i j) 2 volume := by
  have hl : 0 < l := by linarith
  let g : E3 → ℝ := fun x => gradient (profile (a / l)) (scaled l x) i j
  have hf := profile_smooth (div_pos ha hl)
  have hg : Continuous g := by
    have h1 : g = fun x => lineDeriv ℝ (fun y => outside a l y i) x (basisVec j) := by
      funext x
      exact (outside_derivative ha hl x i j).symm
    have hs : ContDiff ℝ ∞ fun y => outside a l y i := (contDiff_euclidean.mp (outside_smooth ha hl)) i
    have h2 : g = fun x => fderiv ℝ (fun y => outside a l y i) x (basisVec j) := by
      rw [h1]
      funext x
      exact (hs.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [h2]
    exact continuous_dirDeriv hs _
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (l / 3)) ?_
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    refine hx ?_
    have hz : gradient (profile (a / l)) (scaled l x) = 0 := by
      refine gradient_zero _ _ ?_
      rw [scaled_norm hl]
      exact (le_div_iff₀ hl).2 (by linarith)
    simp [g, hz]
  have h1 : MemLp ((Metric.closedBall (0 : E3) a).indicator fun _ => insideMat i j) 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _ (Or.inr measure_closedBall_lt_top.ne)
  have h2 : MemLp ((Metric.closedBall (0 : E3) a)ᶜ.indicator g) 2 volume :=
    (hg.memLp_of_hasCompactSupport hc).indicator measurableSet_closedBall.compl.nullMeasurableSet
  refine (memLp_congr_ae ?_).mp (h1.add h2)
  refine Eventually.of_forall fun x => ?_
  by_cases hx : ‖x‖ ≤ a
  · have hm : x ∈ Metric.closedBall (0 : E3) a := by simpa using hx
    simp [disturbanceGrad, hx]
  · simp [disturbanceGrad, hx, g]

-- The divergence has only a radial component.
private lemma testStress_div {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (x : E3) (i : Fin 3) :
    (∑ j, fderiv ℝ (fun y => testStress a l y i j) x (basisVec j)) =
      forceCoeff (profile (a / l)) ‖scaled l x‖ / l *
        H (scaled l x) * scaled l x i := by
  have hf := profile_smooth (div_pos ha hl)
  have hd (j : Fin 3) := scaled_line (G := fun y => stress (profile (a / l)) y i j) l x j
    (stress_line hf (scaled l x) i j)
  have he (j : Fin 3) : fderiv ℝ (fun y => testStress a l y i j) x (basisVec j) = _ :=
    ((testStress_smooth ha hl i j).differentiable (by simp) x).lineDeriv_eq_fderiv.symm.trans (hd j).deriv
  rw [Finset.sum_congr rfl fun j _ => he j, ← Finset.sum_mul, stress_div_sum]
  ring

private def forcePair (a l : ℝ) (w : E3 → E3) (x : E3) : ℝ :=
  forceCoeff (profile (a / l)) ‖scaled l x‖ / l * H (scaled l x) *
    ∑ i, scaled l x i * w x i

private lemma forcePair_rotation (a l : ℝ) (w : E3 → E3) (om x : E3)
    (hw : w x = cross3 om x) : forcePair a l w x = 0 := by
  have hs : (∑ i, scaled l x i * w x i) = 0 := by
    rw [hw]
    simp only [scaled, PiLp.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, cross_radial, mul_zero]
  rw [forcePair, hs, mul_zero]

private lemma forcePair_zero {a l : ℝ} (hl : 0 < l) (w : E3 → E3)
    (x : E3) (hx : l / 3 ≤ ‖x‖) : forcePair a l w x = 0 := by
  have hy : 1 / 3 ≤ ‖scaled l x‖ := by
    rw [scaled_norm hl]
    exact (le_div_iff₀ hl).2 (by linarith)
  simp [forcePair, force_zero_large _ _ hy]

private lemma forcePair_bound {C a l : ℝ} (hC : 0 < C)
    (hc : ∀ q r : ℝ, 0 < q → q < 1 / 4 → q ≤ r → r ≤ 1 / 3 →
      |forceCoeff (profile q) r| ≤ C * q ^ 3)
    (ha : 0 < a) (hal : 4 * a < l) (w : E3 → E3) (x : E3)
    (hx : a ≤ ‖x‖) (hX : ‖x‖ ≤ l / 3) :
    |forcePair a l w x| ≤ C * a ^ 3 / l ^ 4 * ‖w x‖ := by
  have hl : 0 < l := by linarith
  have hy : ‖scaled l x‖ = ‖x‖ / l := scaled_norm hl x
  have h1 : a / l ≤ ‖scaled l x‖ := by rw [hy]; gcongr
  have h2 : ‖scaled l x‖ ≤ 1 / 3 := by
    rw [hy, div_le_iff₀ hl]
    linarith
  have h3 : a / l < 1 / 4 := by
    rw [div_lt_iff₀ hl]
    linarith
  have hF := hc (a / l) ‖scaled l x‖ (div_pos ha hl) h3 h1 h2
  have hco (i : Fin 3) : |scaled l x i| ≤ ‖scaled l x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (scaled l x) i
  have hH : |H (scaled l x)| ≤ 1 := by
    rw [H, abs_mul]
    have := mul_le_mul ((hco 0).trans h2) ((hco 1).trans h2) (abs_nonneg _) (by norm_num)
    linarith
  have hS : |∑ i, scaled l x i * w x i| ≤ ‖w x‖ := by
    have h4 := abs_real_inner_le_norm (scaled l x) (w x)
    have h5 : ⟪scaled l x, w x⟫ = ∑ i, scaled l x i * w x i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [h5] at h4
    refine h4.trans ?_
    nlinarith [norm_nonneg (w x)]
  have hF' : |forceCoeff (profile (a / l)) ‖scaled l x‖ / l| ≤ C * a ^ 3 / l ^ 4 := by
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    refine hF.trans (le_of_eq ?_)
    field_simp
  rw [forcePair, abs_mul, abs_mul]
  have hp : 0 ≤ C * a ^ 3 / l ^ 4 := by positivity
  have h6 := mul_le_mul hF' hH (abs_nonneg _) hp
  rw [mul_one] at h6
  exact mul_le_mul h6 hS (abs_nonneg _) hp

private lemma grad_rotation_ball {a : ℝ} {w : E3 → E3} {Gw : E3 → M3}
    (om : E3) (hw : IsWeakGrad w Gw)
    (hrot : ∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 a)), w x = cross3 om x) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball 0 a)), symPart (Gw x) = 0 := by
  have hrot' : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 a)), w x = cross3 om x :=
    hrot.filter_mono (ae_mono (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
  have hG := hw.eq_of_affine_on Metric.isOpen_ball (0 : E3) (rotMat om)
    (by
      filter_upwards [hrot'] with x hx
      rw [zero_add, rotMat_apply, hx])
  filter_upwards [hG] with x hx
  rw [hx, rotMat_sym]

private lemma stress_pair_inside (f : ℝ → ℝ) (x : E3) (G : M3)
    (hG : G.trace = 0) (hs : symPart G = 0) :
    frob (stress f x) G = 0 := by
  rw [stress_pair f x G hG, hs]
  simp [frob]

private lemma stress_pair_outside {a l : ℝ} (x : E3) (hx : a < ‖x‖)
    (G : M3) (hG : G.trace = 0) :
    frob (testStress a l x) G =
      2 * frob (symPart (disturbanceGrad a l x)) (symPart G) := by
  rw [testStress, disturbanceGrad, if_neg (not_le.mpr hx)]
  exact stress_pair _ _ _ hG

private lemma stress_pair_ae {a l : ℝ} {w : E3 → E3} {Gw : E3 → M3}
    (om : E3) (hw : IsWeakGrad w Gw) (hdiv : IsSolenoidal Gw)
    (hrot : ∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 a)), w x = cross3 om x) :
    ∀ᵐ x ∂volume, frob (testStress a l x) (Gw x) =
      2 * frob (symPart (disturbanceGrad a l x)) (symPart (Gw x)) := by
  have h1 := (ae_restrict_iff' measurableSet_ball).mp (grad_rotation_ball om hw hrot)
  filter_upwards [h1, hdiv, ae_norm_ne a] with x hx hd hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hs := hx (by simpa using h)
    rw [testStress, stress_pair_inside _ _ _ hd hs, hs]
    simp [frob]
  · exact stress_pair_outside x h _ hd

private lemma forcePair_eq {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (w : E3 → E3) (x : E3) :
    forcePair a l w x =
      ∑ i, ∑ j, w x i * fderiv ℝ (fun y => testStress a l y i j) x (basisVec j) := by
  simp only [← Finset.mul_sum, testStress_div ha hl]
  rw [forcePair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma stress_integral_parts {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    {w : E3 → E3} {Gw : E3 → M3} (hw : IsWeakGrad w Gw) :
    (∫ x, frob (testStress a l x) (Gw x)) = -∫ x, forcePair a l w x := by
  have hs (i j : Fin 3) := testStress_smooth ha hl (a := a) i j
  have hc (i j : Fin 3) := testStress_compact (a := a) hl i j
  have i1 (i j : Fin 3) : Integrable (fun x => Gw x i j * testStress a l x i j) volume :=
    integrable_mul_test (hw.locInt_G i j) (hs i j).continuous (hc i j)
  have i2 (i j : Fin 3) : Integrable
      (fun x => w x i * fderiv ℝ (fun y => testStress a l y i j) x (basisVec j)) volume :=
    integrable_mul_test (hw.locInt_u i) (continuous_dirDeriv (hs i j) _) (hasCompactSupport_dirDeriv (hc i j) _)
  have hp (i j : Fin 3) := hw.parts _ (hs i j) (hc i j) i j
  have e1 : (∫ x, frob (testStress a l x) (Gw x)) = ∑ i, ∑ j, ∫ x, Gw x i j * testStress a l x i j := by
    simp only [frob]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (i1 i j).congr (Eventually.of_forall fun x => mul_comm _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (i1 i j).congr (Eventually.of_forall fun x => mul_comm _ _)]
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e2 : (∫ x, forcePair a l w x) =
      ∑ i, ∑ j, ∫ x, w x i * fderiv ℝ (fun y => testStress a l y i j) x (basisVec j) := by
    simp only [forcePair_eq ha hl]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => i2 i j
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp i j, neg_neg]

private lemma forcePair_integrable {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    {w : E3 → E3} {Gw : E3 → M3} (hw : IsWeakGrad w Gw) :
    Integrable (forcePair a l w) volume := by
  rw [show forcePair a l w = _ from funext fun x => forcePair_eq ha hl w x]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_mul_test (hw.locInt_u i) (continuous_dirDeriv (testStress_smooth ha hl i j) _)
      (hasCompactSupport_dirDeriv (testStress_compact hl i j) _)

private lemma norm_integrable_ball {w : E3 → E3} {Gw : E3 → M3}
    (hw : IsWeakGrad w Gw) (r : ℝ) :
    IntegrableOn (fun x => ‖w x‖) (Metric.ball 0 r) volume := by
  have hi (i : Fin 3) : IntegrableOn (fun x => w x i) (Metric.ball 0 r) volume :=
    ((hw.locInt_u i).integrableOn_isCompact (isCompact_closedBall (0 : E3) r)).mono_set Metric.ball_subset_closedBall
  have hm : AEStronglyMeasurable w (volume.restrict (Metric.ball 0 r)) := by
    have h1 : AEStronglyMeasurable (fun x => fun i => w x i) (volume.restrict (Metric.ball 0 r)) :=
      (aemeasurable_pi_iff.mpr fun i => (hi i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_aestronglyMeasurable h1
  have hs : Integrable (fun x => ∑ i, |w x i|) (volume.restrict (Metric.ball 0 r)) :=
    integrable_finsetSum _ fun i _ => (hi i).abs
  refine hs.mono' hm.norm (Eventually.of_forall fun x => ?_)
  rw [norm_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

private lemma stress_integral_local {a l : ℝ} (ha : 0 < a) (hal : 4 * a < l)
    {w : E3 → E3} {Gw : E3 → M3} (om : E3)
    (hw : IsWeakGrad w Gw) (hdiv : IsSolenoidal Gw)
    (hrot : ∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 a)), w x = cross3 om x) :
    (∫ x in Metric.ball (0 : E3) (l / 3),
      2 * frob (symPart (disturbanceGrad a l x)) (symPart (Gw x))) =
      -∫ x in Metric.ball (0 : E3) (l / 3), forcePair a l w x := by
  have hl : 0 < l := by linarith
  have he :
      (∫ x in Metric.ball (0 : E3) (l / 3),
        2 * frob (symPart (disturbanceGrad a l x)) (symPart (Gw x))) =
      ∫ x, frob (testStress a l x) (Gw x) := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [stress_pair_ae (l := l) om hw hdiv hrot] with x hx
    by_cases h : x ∈ Metric.ball (0 : E3) (l / 3)
    · rw [Set.indicator_of_mem h]
      exact hx.symm
    · rw [Set.indicator_of_notMem h]
      have h' : l / 3 ≤ ‖x‖ := by
        simpa [Metric.mem_ball, not_lt] using h
      rw [testStress_zero hl x h']
      simp [frob]
  have hf : (∫ x, forcePair a l w x) =
      ∫ x in Metric.ball (0 : E3) (l / 3), forcePair a l w x := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases h : x ∈ Metric.ball (0 : E3) (l / 3)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      apply forcePair_zero hl
      simpa [Metric.mem_ball, not_lt] using h
  rw [he, stress_integral_parts ha hl hw, hf]

private lemma disturbance_estimate {C a l : ℝ} (hC : 0 < C)
    (hc : ∀ q r : ℝ, 0 < q → q < 1 / 4 → q ≤ r → r ≤ 1 / 3 →
      |forceCoeff (profile q) r| ≤ C * q ^ 3)
    (ha : 0 < a) (hal : 4 * a < l)
    (w : E3 → E3) (Gw : E3 → M3) (om : E3)
    (hw : IsWeakGrad w Gw) (hdiv : IsSolenoidal Gw)
    (hrot : ∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 a)), w x = cross3 om x) :
    |∫ x in Metric.ball (0 : E3) (l / 3),
      2 * frob (symPart (disturbanceGrad a l x)) (symPart (Gw x))| ≤
      C * a ^ 3 / l ^ 4 * ∫ x in Metric.ball (0 : E3) (l / 3), ‖w x‖ := by
  have hl : 0 < l := by linarith
  have hnonneg : 0 ≤ C * a ^ 3 / l ^ 4 := by positivity
  have hrot' : ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : E3) a →
      w x = cross3 om x :=
    (ae_restrict_iff' measurableSet_closedBall).mp hrot
  have hb : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) (l / 3))),
      |forcePair a l w x| ≤ C * a ^ 3 / l ^ 4 * ‖w x‖ := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [hrot'] with x hx
    intro hball
    have hX : ‖x‖ < l / 3 := by simpa [Metric.mem_ball] using hball
    by_cases h : ‖x‖ ≤ a
    · have hr := hx (by simpa [Metric.mem_closedBall] using h)
      rw [forcePair_rotation a l w om x hr, abs_zero]
      exact mul_nonneg hnonneg (norm_nonneg _)
    · exact forcePair_bound hC hc ha hal w x (le_of_not_ge h) hX.le
  rw [stress_integral_local ha hal om hw hdiv hrot, abs_neg]
  calc
    |∫ x in Metric.ball (0 : E3) (l / 3), forcePair a l w x| ≤
        ∫ x in Metric.ball (0 : E3) (l / 3), |forcePair a l w x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in Metric.ball (0 : E3) (l / 3),
        C * a ^ 3 / l ^ 4 * ‖w x‖ :=
      integral_mono_ae (forcePair_integrable ha hl hw).integrableOn.abs
        ((norm_integrable_ball hw (l / 3)).const_mul _) hb
    _ = C * a ^ 3 / l ^ 4 * ∫ x in Metric.ball (0 : E3) (l / 3), ‖w x‖ := by
      rw [integral_const_mul]

/-- The disturbance flow of an isolated sphere of radius `a` in the shear flow
`y e_x`, cut off between the radii `l/4` and `l/3` without losing the incompressibility. Its strain
is nearly orthogonal to all solenoidal fields that rotate rigidly with the sphere: only the region
of the cutoff contributes. -/
theorem mid_cut : ∃ C : ℝ, 0 < C ∧ ∀ a l : ℝ, 0 < a → 4 * a < l → ∃ (z : E3 → E3) (Z : E3 → M3),
    IsWeakGrad z Z ∧ IsSolenoidal Z ∧ (∃ K, LipschitzWith K z) ∧ (∀ i j, MemLp (fun x => Z x i j) 2 volume) ∧
    (∀ x, z (-x) = -z x) ∧ (∀ x, l / 3 ≤ ‖x‖ → z x = 0) ∧
    (∀ x, ‖x‖ ≤ a → z x = cross3 (-(1 / 2 : ℝ) • basisVec 2) x - x 1 • basisVec 0) ∧
    (∀ x, a ≤ ‖x‖ → ‖x‖ ≤ l / 4 → z x = uIso 1 a x - x 1 • basisVec 0) ∧
    ∀ (w : E3 → E3) (Gw : E3 → M3) (om : E3), IsWeakGrad w Gw → IsSolenoidal Gw →
      (∀ i, MemLp (fun x => w x i) 2 (volume.restrict (Metric.ball 0 (l / 3)))) →
      (∀ i j, MemLp (fun x => Gw x i j) 2 (volume.restrict (Metric.ball 0 (l / 3)))) →
      (∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 a)), w x = cross3 om x) →
      |∫ x in Metric.ball (0 : E3) (l / 3), 2 * frob (symPart (Z x)) (symPart (Gw x))| ≤
        C * a ^ 3 / l ^ 4 * ∫ x in Metric.ball (0 : E3) (l / 3), ‖w x‖ := by
  obtain ⟨C, hC, hc⟩ := force_bound
  refine ⟨C, hC, ?_⟩
  intro a l ha hal
  refine ⟨disturbance a l, disturbanceGrad a l, disturbance_weak ha hal,
    disturbance_solenoidal a l, disturbance_lipschitz ha hal, disturbance_memLp ha hal,
    disturbance_odd a l, disturbance_zero ha hal, disturbance_inside,
    disturbance_iso ha hal, ?_⟩
  intro w Gw om hw hdiv _ _ hrot
  exact disturbance_estimate hC hc ha hal w Gw om hw hdiv hrot

end SuspensionViscosity
