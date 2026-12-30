-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
/-!
# Theorems 1 (i), 3 (i), 4 (i): averages over the orientation of the strain rate

The quadratic form `E ↦ E : C E` of an effective viscosity tensor lives on the five-dimensional space of
traceless symmetric matrices. The published input is the trace bound of Milton and Kohn (1988) for its
eigenvalues. What follows from it is proved here.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix
private lemma ori_sum_three (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc] <;> rfl
private lemma ori_frob_add (F A B : M3) :
    frob F (A + B) = frob F A + frob F B := by
  simp [frob, mul_add, Finset.sum_add_distrib]
private lemma ori_frob_smul (F A : M3) (s : ℝ) :
    frob F (s • A) = s * frob F A := by
  simp [frob, Finset.mul_sum, mul_left_comm]
private lemma ori_frob_sum (F : M3) (s : Finset (Fin 5)) (A : Fin 5 → M3) :
    frob F (∑ k ∈ s, A k) = ∑ k ∈ s, frob F (A k) := by
  induction s using Finset.induction_on with
  | empty => simp [frob]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ori_frob_add, ih]
private lemma ori_parseval {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (hC : PrincipalViscosities C mu) (A : M3) (hA : A ∈ TracelessSym) :
    ∑ k, frob A (hC.B k) ^ 2 = frob A A := by
  calc
    _ = frob A (∑ k, frob A (hC.B k) • hC.B k) := by
      rw [ori_frob_sum]
      simp only [ori_frob_smul, pow_two]
    _ = frob A A := by rw [← hC.complete A hA]
private lemma ori_frob_trace (A B : M3) :
    frob A B = (Aᵀ * B).trace := by
  simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
private lemma ori_frob_rot (R A B : M3) (hR : Rᵀ * R = 1) :
    frob (R * A * Rᵀ) (R * B * Rᵀ) = frob A B := by
  rw [ori_frob_trace, ori_frob_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul]
  calc
    _ = (R * (Aᵀ * (Rᵀ * R) * B * Rᵀ)).trace := by
      simp only [mul_assoc]
    _ = ((Aᵀ * (Rᵀ * R) * B * Rᵀ) * R).trace :=
      Matrix.trace_mul_comm _ _
    _ = (Aᵀ * B).trace := by
      rw [hR, mul_one, mul_assoc, hR, mul_one]
private lemma ori_rot_mem (R A : M3) (hR : Rᵀ * R = 1)
    (hA : A ∈ TracelessSym) : R * A * Rᵀ ∈ TracelessSym := by
  obtain ⟨hs, ht⟩ := hA
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      hs, mul_assoc]
  · calc
      _ = (A * Rᵀ * R).trace := by
        rw [mul_assoc R A Rᵀ, Matrix.trace_mul_comm]
      _ = 0 := by rw [mul_assoc, hR, mul_one, ht]
private lemma ori_frob_bound (A B : M3) :
    |frob A B| ≤ frob A A + frob B B := by
  unfold frob
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg (A i j + B i j), sq_nonneg (A i j - B i j),
      sq_nonneg (A i j), sq_nonneg (B i j)]
-- The half turns isolate one off-diagonal coefficient.
set_option maxHeartbeats 6000000 in
private lemma ori_scalar (b : M3 → M3 → ℝ)
    (hadd : ∀ A B F, b (A + B) F = b A F + b B F)
    (hsmul : ∀ (s : ℝ) A F, b (s • A) F = s * b A F)
    (hcomm : ∀ A F, b A F = b F A)
    (hrot : ∀ Q : M3, Qᵀ * Q = 1 → Q.det = 1 →
      ∀ A F, b (Q * A * Qᵀ) (Q * F * Qᵀ) = b A F) :
    ∃ c : ℝ, ∀ A ∈ TracelessSym, ∀ F : M3, Fᵀ = F → b A F = c * frob F A := by
  let X : M3 := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  let Y : M3 := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  let Z : M3 := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  let D : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  let T : M3 := !![0, 0, 0; 0, 1, 0; 0, 0, -1]
  let Jx : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let Jy : M3 := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  let Jz : M3 := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]
  let c := b X X / 2
  let good : M3 → Prop := fun A => ∀ F : M3, Fᵀ = F → b A F = c * frob F A
  have hX : good X := by
    intro F hF
    have h10 : F 1 0 = F 0 1 := congrArg (fun M : M3 => M 0 1) hF
    have proj :
        F + Jz * F * Jzᵀ + (-1 : ℝ) • (Jx * F * Jxᵀ) +
          (-1 : ℝ) • (Jy * F * Jyᵀ) = (2 * frob F X) • X := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, ori_sum_three]
      fin_cases i <;> fin_cases j <;>
        norm_num [Jx, Jy, Jz, X, frob, ori_sum_three, h10] <;>
        ring
    have action (Q : M3) (s : ℝ) (ho : Qᵀ * Q = 1) (hd : Q.det = 1)
        (hq : Q * X * Qᵀ = s • X) :
        s * b (Q * F * Qᵀ) X = b F X := by
      have h := hrot Q ho hd X F
      rw [hq, hsmul, hcomm X (Q * F * Qᵀ), hcomm X F] at h
      exact h
    have hx : (-1 : ℝ) * b (Jx * F * Jxᵀ) X = b F X := by
      apply action Jx (-1)
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Jx, Matrix.mul_apply, Matrix.one_apply, ori_sum_three]
      · norm_num [Jx, Matrix.det_fin_three]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Jx, X, Matrix.mul_apply, ori_sum_three]
    have hy : (-1 : ℝ) * b (Jy * F * Jyᵀ) X = b F X := by
      apply action Jy (-1)
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Jy, Matrix.mul_apply, Matrix.one_apply, ori_sum_three]
      · norm_num [Jy, Matrix.det_fin_three]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Jy, X, Matrix.mul_apply, ori_sum_three]
    have hz : (1 : ℝ) * b (Jz * F * Jzᵀ) X = b F X := by
      apply action Jz 1
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Jz, Matrix.mul_apply, Matrix.one_apply, ori_sum_three]
      · norm_num [Jz, Matrix.det_fin_three]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Jz, X, Matrix.mul_apply, ori_sum_three]
    have key := congrArg (fun M => b M X) proj
    simp only [hadd, hsmul] at key
    rw [one_mul] at hz
    rw [hx, hy, hz] at key
    rw [hcomm X F]
    change b F X = b X X / 2 * frob F X
    linear_combination key / 4
  -- Transport the coefficient to the other four basis matrices.
  have move (Q A B : M3) (ha : good A) (ho : Qᵀ * Q = 1)
      (ho' : Q * Qᵀ = 1) (hd : Q.det = 1) (he : Q * A * Qᵀ = B) :
      good B := by
    intro F hF
    have hs : (Qᵀ * F * Q)ᵀ = Qᵀ * F * Q := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hF, mul_assoc]
    have back : Q * (Qᵀ * F * Q) * Qᵀ = F := by
      calc
        _ = (Q * Qᵀ) * F * (Q * Qᵀ) := by simp only [mul_assoc]
        _ = F := by rw [ho', one_mul, mul_one]
    calc
      b B F = b (Q * A * Qᵀ) (Q * (Qᵀ * F * Q) * Qᵀ) := by
        rw [he, back]
      _ = b A (Qᵀ * F * Q) := hrot Q ho hd A (Qᵀ * F * Q)
      _ = c * frob (Qᵀ * F * Q) A := ha _ hs
      _ = c * frob F B := by
        rw [← ori_frob_rot Q (Qᵀ * F * Q) A ho, back, he]
  let P : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  have hp : Pᵀ * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Matrix.one_apply, ori_sum_three]
  have hp' : P * Pᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Matrix.one_apply, ori_sum_three]
  have hpd : P.det = 1 := by norm_num [P, Matrix.det_fin_three]
  have hY : good Y := by
    apply move P X Y hX hp hp' hpd
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, X, Y, Matrix.mul_apply, ori_sum_three]
  have hZ : good Z := by
    apply move P Y Z hY hp hp' hpd
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Y, Z, Matrix.mul_apply, ori_sum_three]
  let a := Real.sqrt (1 / 2 : ℝ)
  have ha : a * a = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  let H : M3 := !![a, a, 0; -a, a, 0; 0, 0, 1]
  have hD : good D := by
    apply move H X D hX
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [H, Matrix.mul_apply, Matrix.one_apply, ori_sum_three, ha] <;>
        nlinarith only [ha]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [H, Matrix.mul_apply, Matrix.one_apply, ori_sum_three, ha] <;>
        nlinarith only [ha]
    · norm_num [H, Matrix.det_fin_three, ha] <;> nlinarith only [ha]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [H, X, D, Matrix.mul_apply, ori_sum_three, ha] <;>
        nlinarith only [ha]
  have hT : good T := by
    apply move P D T hD hp hp' hpd
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, D, T, Matrix.mul_apply, ori_sum_three]
  refine ⟨c, ?_⟩
  intro A hA F hF
  obtain ⟨hs, ht⟩ := hA
  have h10 : A 1 0 = A 0 1 := congrArg (fun M : M3 => M 0 1) hs
  have h20 : A 2 0 = A 0 2 := congrArg (fun M : M3 => M 0 2) hs
  have h21 : A 2 1 = A 1 2 := congrArg (fun M : M3 => M 1 2) hs
  have ht' : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, ori_sum_three] using ht
  have h11 : A 1 1 = -A 0 0 - A 2 2 := by linarith
  have rep :
      A = A 0 1 • X + A 1 2 • Y + A 0 2 • Z + A 0 0 • D + (-A 2 2) • T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, Y, Z, D, T, h10, h20, h21, h11] <;> ring
  rw [rep]
  simp only [hadd, hsmul, ori_frob_add, ori_frob_smul,
    hX F hF, hY F hF, hZ F hF, hD F hF, hT F hF]
  ring
private def oriMoment (E A B R : M3) : ℝ :=
  frob (R * E * Rᵀ) A * frob (R * E * Rᵀ) B
private lemma ori_moment_cont (E A B : M3) :
    Continuous (oriMoment E A B) := by
  have cf (D : M3) : Continuous (fun U : M3 => frob U D) := by
    change Continuous (fun U : Fin 3 → Fin 3 → ℝ => ∑ i, ∑ j, U i j * D i j)
    fun_prop
  have ht : Continuous (fun R : M3 => Rᵀ) := by
    change Continuous (fun R : Fin 3 → Fin 3 → ℝ => fun i j => R j i)
    fun_prop
  have cg : Continuous (fun R : M3 => R * E * Rᵀ) :=
    (continuous_id.mul continuous_const).mul ht
  exact ((cf A).comp cg).mul ((cf B).comp cg)
private lemma ori_moment_integrable {nu : Measure M3} (hnu : IsRotationInvariant nu)
    (E A B : M3) : Integrable (oriMoment E A B) nu := by
  letI : IsProbabilityMeasure nu := hnu.prob
  refine (integrable_const ((frob E E + frob A A) * (frob E E + frob B B))).mono'
    (ori_moment_cont E A B).aestronglyMeasurable ?_
  filter_upwards [hnu.orth] with R hR
  have bound (D : M3) :
      |frob (R * E * Rᵀ) D| ≤ frob E E + frob D D := by
    simpa only [ori_frob_rot R E E hR] using ori_frob_bound (R * E * Rᵀ) D
  rw [Real.norm_eq_abs, oriMoment, abs_mul]
  exact mul_le_mul (bound A) (bound B) (abs_nonneg _) ((abs_nonneg _).trans (bound A))
-- Average the products of two coordinates of the rotated strain.
private lemma ori_moment_scalar {nu : Measure M3} (hnu : IsRotationInvariant nu)
    (E : M3) :
    ∃ c : ℝ, ∀ A ∈ TracelessSym, ∀ F : M3, Fᵀ = F →
      (∫ R, oriMoment E A F R ∂nu) = c * frob F A := by
  apply ori_scalar (fun A F => ∫ R, oriMoment E A F R ∂nu)
  · intro A B F
    rw [← integral_add (ori_moment_integrable hnu E A F)
      (ori_moment_integrable hnu E B F)]
    apply integral_congr_ae
    filter_upwards with R
    simp only [oriMoment, ori_frob_add, add_mul]
  · intro s A F
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with R
    simp only [oriMoment, ori_frob_smul, mul_assoc]
  · intro A F
    apply integral_congr_ae
    filter_upwards with R
    exact mul_comm _ _
  · intro Q ho hd A F
    have hq : Continuous (fun R : M3 => Q * R) := continuous_const.mul continuous_id
    calc
      _ = ∫ R, oriMoment E (Q * A * Qᵀ) (Q * F * Qᵀ) R
          ∂(Measure.map (fun R => Q * R) nu) := by
        rw [hnu.inv Q ho hd]
      _ = ∫ R, oriMoment E (Q * A * Qᵀ) (Q * F * Qᵀ) (Q * R) ∂nu :=
        integral_map hq.measurable.aemeasurable
          (ori_moment_cont E (Q * A * Qᵀ) (Q * F * Qᵀ)).aestronglyMeasurable
      _ = ∫ R, oriMoment E A F R ∂nu := by
        apply integral_congr_ae
        filter_upwards with R
        have hr : Q * R * E * (Q * R)ᵀ = Q * (R * E * Rᵀ) * Qᵀ := by
          simp only [Matrix.transpose_mul, mul_assoc]
        unfold oriMoment
        rw [hr, ori_frob_rot Q _ A ho, ori_frob_rot Q _ F ho]
private lemma ori_moment_basis {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (hC : PrincipalViscosities C mu) {nu : Measure M3} (hnu : IsRotationInvariant nu)
    (E : M3) (hE : E ∈ TracelessSym) (k : Fin 5) :
    (∫ R, oriMoment E (hC.B k) (hC.B k) R ∂nu) = frob E E / 5 := by
  letI : IsProbabilityMeasure nu := hnu.prob
  obtain ⟨c, hc⟩ := ori_moment_scalar hnu E
  have hconst (i : Fin 5) :
      (∫ R, oriMoment E (hC.B i) (hC.B i) R ∂nu) = c := by
    have hm : (hC.B i)ᵀ = hC.B i ∧ (hC.B i).trace = 0 := hC.mem i
    rw [hc (hC.B i) (hC.mem i) (hC.B i) hm.1, hC.orth, if_pos rfl, mul_one]
  have hsum : frob E E = 5 * c := by
    calc
      _ = ∫ _ : M3, frob E E ∂nu := by simp
      _ = ∫ R, ∑ i, oriMoment E (hC.B i) (hC.B i) R ∂nu := by
        apply integral_congr_ae
        filter_upwards [hnu.orth] with R hR
        simp only [oriMoment, ← pow_two]
        rw [ori_parseval hC (R * E * Rᵀ) (ori_rot_mem R E hR hE),
          ori_frob_rot R E E hR]
      _ = ∑ i, ∫ R, oriMoment E (hC.B i) (hC.B i) R ∂nu := by
        exact integral_finsetSum _ (fun i _ =>
          ori_moment_integrable hnu E (hC.B i) (hC.B i))
      _ = 5 * c := by simp [hconst, nsmul_eq_mul]
  rw [hconst, hsum]
  ring
private lemma ori_integrated_form {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (hC : PrincipalViscosities C mu) {nu : Measure M3} (hnu : IsRotationInvariant nu)
    (E : M3) (hE : E ∈ TracelessSym) :
    Integrable (fun R => C (R * E * Rᵀ)) nu ∧
    (∫ R, C (R * E * Rᵀ) ∂nu) = 2 * ((∑ k, mu k) * (frob E E / 5)) := by
  let g : Fin 5 → M3 → ℝ := fun k R =>
    mu k * oriMoment E (hC.B k) (hC.B k) R
  have hg (k : Fin 5) : Integrable (g k) nu :=
    (ori_moment_integrable hnu E (hC.B k) (hC.B k)).const_mul (mu k)
  have heq : (fun R => C (R * E * Rᵀ)) =ᵐ[nu] (fun R => 2 * ∑ k, g k R) := by
    filter_upwards [hnu.orth] with R hR
    rw [hC.form _ (ori_rot_mem R E hR hE)]
    simp only [g, oriMoment, pow_two]
  constructor
  · have hi : Integrable (fun R => ∑ k, g k R) nu :=
      integrable_finsetSum _ (fun k _ => hg k)
    exact (hi.const_mul 2).congr heq.symm
  · rw [integral_congr_ae heq, integral_const_mul,
      integral_finsetSum _ (fun k _ => hg k)]
    simp only [g, integral_const_mul, ori_moment_basis hC hnu E hE]
    rw [← Finset.sum_mul]
/-- The average of the viscosity over rotated strain rates is the mean of the five principal
viscosities. -/
theorem orientation_average {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu)
    {nu : Measure M3} (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu = (∑ k, mu k) / 5 := by
  have hem : E ∈ TracelessSym := ⟨hE.symm, hE.trace_zero⟩
  have hp := hE.ne_zero
  rw [integral_div, (ori_integrated_form hC hnu E hem).2]
  field_simp <;> ring
/-- The step from the trace bound to the average, by the inequality between the arithmetic and the
harmonic mean: if `∑ (mu k - m)⁻¹ ≤ 5/(h - m)` with `mu k > m` and `h > m`, the mean of the `mu k` is at
least `h`. -/
theorem mean_ge_of_trace_bound {mu : Fin 5 → ℝ} {m h : ℝ} (hmu : ∀ k, m < mu k) (hh : m < h)
    (htrace : ∑ k, (mu k - m)⁻¹ ≤ 5 / (h - m)) : h ≤ (∑ k, mu k) / 5 := by
  have hd : 0 < h - m := sub_pos.mpr hh
  have hi (k : Fin 5) :
      2 * (h - m) ≤ mu k - m + (h - m) ^ 2 * (mu k - m)⁻¹ := by
    have hp : 0 < mu k - m := sub_pos.mpr (hmu k)
    apply (mul_le_mul_iff_of_pos_right hp).mp
    rw [add_mul, mul_assoc ((h - m) ^ 2), inv_mul_cancel₀ hp.ne', mul_one]
    nlinarith only [sq_nonneg (mu k - m - (h - m))]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun k _ => hi k)
  norm_num [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    nsmul_eq_mul] at hs
  have hu : (h - m) ^ 2 * (∑ k, (mu k - m)⁻¹) ≤ 5 * (h - m) := by
    calc
      _ ≤ (h - m) ^ 2 * (5 / (h - m)) :=
        mul_le_mul_of_nonneg_left htrace (sq_nonneg _)
      _ = 5 * (h - m) := by field_simp <;> ring
  linarith
private lemma ori_isotropic {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (hC : PrincipalViscosities C mu) {E : M3} (hE : IsStrainRate E)
    {L : ℝ} (hb : L ≤ (∑ k, mu k) / 5) (mi : ℝ) (hm : ∀ k, mu k = mi) :
    L ≤ C E / (2 * frob E E) := by
  have hem : E ∈ TracelessSym := ⟨hE.symm, hE.trace_zero⟩
  have hp := hE.ne_zero
  have hs : (∑ k, mu k) = 5 * mi := by simp [hm, nsmul_eq_mul]
  refine hb.trans (le_of_eq ?_)
  rw [hs, hC.form E hem]
  simp only [hm, ← Finset.mul_sum, ori_parseval hC E hem]
  field_simp <;> ring
private lemma ori_increase {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x < x * (1 + y) := by
  nlinarith [mul_pos hx hy]
private lemma ori_muHSm_gt {μ φ lam : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) (hne : lam ≠ 1) :
    min μ (lam * μ) < muHSm μ φ lam := by
  have hp : 0 < 1 - φ := sub_pos.mpr h1
  unfold muHSm
  split
  next h =>
    have ha : 0 < lam - 1 := sub_pos.mpr (lt_of_le_of_ne h (Ne.symm hne))
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    apply ori_increase hμ
    positivity
  next h =>
    have ha : 0 < 1 - lam := sub_pos.mpr (lt_of_not_ge h)
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    apply ori_increase (mul_pos hl hμ)
    positivity
private lemma ori_muHS_gt {μ φ : ℝ} (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) :
    μ < muHS μ φ := by
  have hp : 0 < 1 - φ := sub_pos.mpr h1
  unfold muHS
  apply ori_increase hμ
  positivity
/-- Theorem 3 (i), emulsions of two different viscosities: by the trace bound, the average over the
orientations is at least `μ_HS⁻(φ, lam)`, and so is an isotropic effective viscosity. For equal
viscosities the bound is the common viscosity, for bubbles it is zero. -/
theorem thm3_i_orientation {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) {μ φ lam : ℝ}
    (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam) (hne : lam ≠ 1)
    (hMK : MiltonKohnBound mu (min μ (lam * μ)) (muHSm μ φ lam)) {nu : Measure M3}
    (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    muHSm μ φ lam ≤ ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu ∧
    (∀ mi, (∀ k, mu k = mi) → muHSm μ φ lam ≤ C E / (2 * frob E E)) := by
  have hb := mean_ge_of_trace_bound hMK.1 (ori_muHSm_gt hμ h0 h1 hl hne) hMK.2
  constructor
  · rw [orientation_average hC hnu hE]
    exact hb
  · exact ori_isotropic hC hE hb
/-- Theorems 1 (i) and 4 (i), rigid spheres: the same with `μ_HS(φ) = μ₀ (1 + 5φ/(2(1-φ)))`. The last part
is for contacts without friction: their stress power `T` is at least that of the free arrangement at
every orientation, so its average obeys the same bound. -/
theorem thm4_i_orientation {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) {μ φ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hMK : MiltonKohnBound mu μ (muHS μ φ)) {nu : Measure M3}
    (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    muHS μ φ ≤ ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu ∧
    (∀ mi, (∀ k, mu k = mi) → muHS μ φ ≤ C E / (2 * frob E E)) ∧
    (∀ T : M3 → ℝ, Integrable T nu → (∀ᵐ R ∂nu, C (R * E * Rᵀ) ≤ T R) →
      muHS μ φ ≤ ∫ R, T R / (2 * frob E E) ∂nu) := by
  have hb := mean_ge_of_trace_bound hMK.1 (ori_muHS_gt hμ h0 h1) hMK.2
  have hav : muHS μ φ ≤ ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu := by
    rw [orientation_average hC hnu hE]
    exact hb
  refine ⟨hav, ori_isotropic hC hE hb, ?_⟩
  intro T hT hle
  have hem : E ∈ TracelessSym := ⟨hE.symm, hE.trace_zero⟩
  have hi := (ori_integrated_form hC hnu E hem).1
  have hp : 0 < 2 * frob E E := mul_pos (by norm_num) hE.ne_zero
  refine hav.trans ?_
  rw [integral_div, integral_div]
  exact div_le_div_of_nonneg_right (integral_mono_ae hi hT hle) hp.le
private lemma ori_frob_comm (A B : M3) : frob A B = frob B A := by
  simp only [frob, mul_comm]
/-- The bilinear form that belongs to `C`, defined for all matrices. -/
private def oriForm {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) (A F : M3) : ℝ :=
  ∑ k, mu k * (frob A (hC.B k) * frob F (hC.B k))
/-- The symmetric traceless part. -/
private def oriProj (A : M3) : M3 := symPart A - ((symPart A).trace / 3) • (1 : M3)
private lemma ori_proj_mem (A : M3) : oriProj A ∈ TracelessSym := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [oriProj, symPart, Matrix.one_apply] <;> ring
  · simp [oriProj, symPart, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply] <;> ring
private lemma ori_proj_frob (A B : M3) (hB : B ∈ TracelessSym) : frob (oriProj A) B = frob A B := by
  obtain ⟨hs, ht⟩ := hB
  have h10 : B 1 0 = B 0 1 := congrArg (fun M : M3 => M 0 1) hs
  have h20 : B 2 0 = B 0 2 := congrArg (fun M : M3 => M 0 2) hs
  have h21 : B 2 1 = B 1 2 := congrArg (fun M : M3 => M 1 2) hs
  have h22 : B 2 2 = -B 0 0 - B 1 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
    linarith
  simp [oriProj, symPart, frob, Matrix.trace, Fin.sum_univ_three, Matrix.one_apply, h10, h20, h21, h22]
  <;> ring
private lemma ori_proj_rot (Q A : M3) (hQ : Qᵀ * Q = 1) : oriProj (Q * A * Qᵀ) = Q * oriProj A * Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hs : symPart (Q * A * Qᵀ) = Q * symPart A * Qᵀ := by
    simp only [symPart, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, mul_assoc]
  have ht : (Q * symPart A * Qᵀ).trace = (symPart A).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hQ, one_mul]
  unfold oriProj
  rw [hs, ht, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hQ']
private lemma ori_form_polar {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) (A F : M3) :
    oriForm hC A F = (C (oriProj A + oriProj F) - C (oriProj A) - C (oriProj F)) / 4 := by
  have hA := ori_proj_mem A
  have hF := ori_proj_mem F
  have hl (k : Fin 5) : frob (oriProj A + oriProj F) (hC.B k) = frob A (hC.B k) + frob F (hC.B k) := by
    rw [ori_frob_comm, ori_frob_add, ori_frob_comm, ori_frob_comm (hC.B k), ori_proj_frob _ _ (hC.mem k),
      ori_proj_frob _ _ (hC.mem k)]
  rw [hC.form _ (TracelessSym.add_mem hA hF), hC.form _ hA, hC.form _ hF]
  simp only [hl, ori_proj_frob _ _ (hC.mem _), oriForm, Fin.sum_univ_five]
  ring
private lemma ori_form_self {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) {E : M3}
    (hE : E ∈ TracelessSym) : C E = 2 * oriForm hC E E := by
  rw [hC.form E hE]
  simp only [oriForm, sq]
/-- An ensemble of viscosity tensors `T om` whose mean form does not change under rotations of the strain rate:
the mean of `E : T E` is `2|E|²` times the mean of the five principal viscosities. -/
theorem ensemble_average {Om : Type*} [MeasurableSpace Om] {P : Measure Om} [IsProbabilityMeasure P]
    {T : Om → M3 → ℝ} {mu : Om → Fin 5 → ℝ} (hT : ∀ om, PrincipalViscosities (T om) (mu om))
    (hi : ∀ A ∈ TracelessSym, Integrable (fun om => T om A) P)
    (hinv : ∀ Q : M3, Qᵀ * Q = 1 → Q.det = 1 → ∀ A ∈ TracelessSym,
      ∫ om, T om (Q * A * Qᵀ) ∂P = ∫ om, T om A ∂P) :
    Integrable (fun om => (∑ k, mu om k) / 5) P ∧ ∀ E ∈ TracelessSym,
      ∫ om, T om E ∂P = 2 * frob E E * ∫ om, (∑ k, mu om k) / 5 ∂P := by
  have hint (A F : M3) : Integrable (fun om => oriForm (hT om) A F) P := by
    simp only [ori_form_polar]
    exact (((hi _ (TracelessSym.add_mem (ori_proj_mem A) (ori_proj_mem F))).sub
      (hi _ (ori_proj_mem A))).sub (hi _ (ori_proj_mem F))).div_const 4
  have hval (A F : M3) : ∫ om, oriForm (hT om) A F ∂P =
      ((∫ om, T om (oriProj A + oriProj F) ∂P) - (∫ om, T om (oriProj A) ∂P) -
        ∫ om, T om (oriProj F) ∂P) / 4 := by
    simp only [ori_form_polar]
    have h12 : Integrable (fun om => T om (oriProj A + oriProj F) - T om (oriProj A)) P :=
      (hi _ (TracelessSym.add_mem (ori_proj_mem A) (ori_proj_mem F))).sub (hi _ (ori_proj_mem A))
    rw [integral_div, integral_sub h12 (hi _ (ori_proj_mem F)),
      integral_sub (hi _ (TracelessSym.add_mem (ori_proj_mem A) (ori_proj_mem F))) (hi _ (ori_proj_mem A))]
  obtain ⟨c, hc⟩ := ori_scalar (fun A F => ∫ om, oriForm (hT om) A F ∂P)
    (by
      intro A B F
      rw [← integral_add (hint A F) (hint B F)]
      refine integral_congr_ae (ae_of_all _ fun om => ?_)
      simp only [oriForm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ori_frob_comm (A + B), ori_frob_add, ori_frob_comm _ A, ori_frob_comm _ B]
      ring)
    (by
      intro s A F
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun om => ?_)
      simp only [oriForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ori_frob_comm (s • A), ori_frob_smul, ori_frob_comm _ A]
      ring)
    (by
      intro A F
      refine integral_congr_ae (ae_of_all _ fun om => ?_)
      simp only [oriForm]
      exact Finset.sum_congr rfl fun k _ => by ring)
    (by
      intro Q hQ hd A F
      have hadd : Q * oriProj A * Qᵀ + Q * oriProj F * Qᵀ = Q * (oriProj A + oriProj F) * Qᵀ := by
        rw [Matrix.mul_add, Matrix.add_mul]
      simp only [hval, ori_proj_rot Q _ hQ, hadd]
      rw [hinv Q hQ hd _ (TracelessSym.add_mem (ori_proj_mem A) (ori_proj_mem F)),
        hinv Q hQ hd _ (ori_proj_mem A), hinv Q hQ hd _ (ori_proj_mem F)])
  obtain ⟨om₀⟩ : Nonempty Om := P.nonempty_of_neZero
  let B := (hT om₀).B
  have hB (k : Fin 5) : B k ∈ TracelessSym := (hT om₀).mem k
  have htr (om : Om) : ∑ k, oriForm (hT om) (B k) (B k) = ∑ j, mu om j := by
    simp only [oriForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := ori_parseval (hT om₀) ((hT om).B j) ((hT om).mem j)
    rw [(hT om).orth, if_pos rfl] at hp
    rw [← Finset.mul_sum]
    have he : ∑ k, frob (B k) ((hT om).B j) * frob (B k) ((hT om).B j) = 1 := by
      rw [← hp]
      exact Finset.sum_congr rfl fun k _ => by rw [ori_frob_comm, sq]
    rw [he, mul_one]
  have hsumint : Integrable (fun om => ∑ j, mu om j) P := by
    simp only [← htr]
    exact integrable_finsetSum _ fun k _ => hint (B k) (B k)
  have h5 : ∫ om, ∑ j, mu om j ∂P = 5 * c := by
    simp only [← htr]
    rw [integral_finsetSum _ fun k _ => hint (B k) (B k)]
    have hk (k : Fin 5) : ∫ om, oriForm (hT om) (B k) (B k) ∂P = c := by
      have h := hc (B k) (hB k) (B k) (hB k).1
      rw [(hT om₀).orth, if_pos rfl, mul_one] at h
      exact h
    simp [hk]
  refine ⟨hsumint.div_const 5, fun E hE => ?_⟩
  have h1 : ∫ om, T om E ∂P = 2 * ∫ om, oriForm (hT om) E E ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun om => ori_form_self (hT om) hE)
  have h2 := hc E hE E hE.1
  rw [h1, h2, integral_div, h5]
  ring
/-- The bound of Hashin and Shtrikman for the mean viscosity of such an ensemble of rigid suspensions. The
published input is the trace bound of Milton and Kohn for every member. -/
theorem ensemble_floor {Om : Type*} [MeasurableSpace Om] {P : Measure Om} [IsProbabilityMeasure P]
    {T : Om → M3 → ℝ} {mu : Om → Fin 5 → ℝ} (hT : ∀ om, PrincipalViscosities (T om) (mu om))
    (hi : ∀ A ∈ TracelessSym, Integrable (fun om => T om A) P)
    (hinv : ∀ Q : M3, Qᵀ * Q = 1 → Q.det = 1 → ∀ A ∈ TracelessSym,
      ∫ om, T om (Q * A * Qᵀ) ∂P = ∫ om, T om A ∂P)
    {m h : ℝ} (hMK : ∀ om, MiltonKohnBound (mu om) m h) {E : M3} (hE : E ∈ TracelessSym) :
    2 * frob E E * h ≤ ∫ om, T om E ∂P := by
  obtain ⟨hint, hav⟩ := ensemble_average hT hi hinv
  have hpt (om : Om) : h ≤ (∑ k, mu om k) / 5 := by
    rcases lt_or_ge m h with hh | hh
    · exact mean_ge_of_trace_bound (hMK om).1 hh (hMK om).2
    · have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
        fun k _ => hh.trans ((hMK om).1 k).le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      push_cast at hs
      linarith
  have hm : h ≤ ∫ om, (∑ k, mu om k) / 5 ∂P := by
    have := integral_mono (integrable_const h) hint hpt
    simpa using this
  have hp : 0 ≤ frob E E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [hav E hE]
  exact mul_le_mul_of_nonneg_left hm (by positivity)
end SuspensionViscosity