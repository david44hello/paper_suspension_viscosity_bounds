-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Thm4Flow
/-!
# Theorem 4 (iii): the partition with rolling couples
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
section Rolling
variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι)
private theorem rolling_inner_coords (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  change (∑ i : Fin 3, ⟪x i, y i⟫) = _
  simp [Fin.sum_univ_succ, Real.inner_apply] <;> ring
private theorem rolling_cross (r f w : E3) :
    ⟪cross3 r f, w⟫ = ⟪f, cross3 w r⟫ := by
  simp [rolling_inner_coords, cross3] <;> ring
private theorem rolling_dyad (f d : E3) (E : M3) :
    frob (outer f d) E = ⟪f, mulV E d⟫ := by
  simp [rolling_inner_coords, frob, outer, mulV, Fin.sum_univ_succ] <;> ring
private def rollingPairing (E : M3) : M3 →ₗ[ℝ] ℝ where
  toFun A := frob A E
  map_add' A B := by
    simp [frob, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp [frob, Finset.mul_sum, mul_assoc]
private theorem rollingPairing_apply (E A : M3) :
    rollingPairing E A = frob A E := rfl
private theorem rolling_stress (A E : M3) (f : ι → E3) :
    frob (A + R.contactStress f) E =
      frob A E + (R.V)⁻¹ * ∑ e, ⟪f e, mulV E (R.len e • R.nor e)⟫ := by
  change rollingPairing E
    (A + (R.V)⁻¹ • ∑ e, outer (f e) (R.len e • R.nor e)) = _
  rw [map_add, map_smul, map_sum, smul_eq_mul]
  simp only [rollingPairing_apply, rolling_dyad]
private theorem rolling_branch (E : M3) (e : ι) :
    mulV E (R.len e • R.nor e) =
      mulV E (R.c (R.tgt e)) + mulV E (latticeVec R.b (R.m e)) -
        mulV E (R.c (R.src e)) := by
  have hlen : 0 < R.len e := by
    unfold RoughCell.len
    exact mul_pos (add_pos one_pos R.del_pos) (add_pos (R.a_pos _) (R.a_pos _))
  rw [RoughCell.nor, smul_smul, mul_inv_cancel₀ hlen.ne', one_smul]
  simp only [← mulVL_apply, map_sub, map_add]
private theorem rolling_ite_inner (p : Prop) [Decidable p] (x y : E3) :
    ⟪(if p then x else 0), y⟫ = if p then ⟪x, y⟫ else 0 := by
  by_cases hp : p <;> simp [hp]
-- Sum the signed contributions at the two ends of every contact.
private theorem rolling_force_sum (f : ι → E3) (v : Fin N → E3) :
    (∑ i, ⟪R.contactForce f i, v i⟫) =
      ∑ e, (⟪f e, v (R.src e)⟫ - ⟪f e, v (R.tgt e)⟫) := by
  simp only [RoughCell.contactForce, sum_inner, inner_sub_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Finset.sum_sub_distrib]
  simp [rolling_ite_inner]
private theorem rolling_torque_sum (f : ι → E3) (om : Fin N → E3) :
    (∑ i, ⟪R.contactTorque f i, om i⟫) =
      ∑ e, (⟪f e, cross3 (om (R.src e)) (R.ac (R.src e) • R.nor e)⟫ +
        ⟪f e, cross3 (om (R.tgt e)) (R.ac (R.tgt e) • R.nor e)⟫) := by
  simp only [RoughCell.contactTorque, sum_inner, inner_add_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Finset.sum_add_distrib]
  simp [rolling_ite_inner, rolling_cross]
private theorem rolling_balance (f roll : ι → E3) (F W om : Fin N → E3)
    (M : Fin N → M3)
    (hf : ∀ i, F i + R.contactForce f i = 0)
    (ht : ∀ i, axialVec (M i) + R.contactTorque f i + R.contactForce roll i = 0) :
    (∑ i, (⟪F i, W i⟫ + ⟪axialVec (M i), om i⟫)) =
      -(∑ i, ⟪R.contactForce f i, W i⟫) -
        (∑ i, ⟪R.contactTorque f i, om i⟫) -
        ∑ i, ⟪R.contactForce roll i, om i⟫ := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hF := congrArg (fun x : E3 => ⟪x, W i⟫) (hf i)
  have hT := congrArg (fun x : E3 => ⟪x, om i⟫) (ht i)
  simp only [inner_add_left, inner_zero_left] at hF hT
  linarith only [hF, hT]
-- Combine the contact stress with the work of the balanced forces and torques.
private theorem rolling_work (E : M3) (Vel om F : Fin N → E3) (M : Fin N → M3)
    (f roll : ι → E3)
    (hf : ∀ i, F i + R.contactForce f i = 0)
    (ht : ∀ i, axialVec (M i) + R.contactTorque f i + R.contactForce roll i = 0) :
    (∑ i, (⟪F i, Vel i - mulV E (R.c i)⟫ + ⟪axialVec (M i), om i⟫)) +
      (∑ e, ⟪f e, mulV E (R.len e • R.nor e)⟫) =
        (∑ e, ⟪f e, R.relVel E Vel om e⟫) +
          ∑ e, ⟪roll e, om (R.tgt e) - om (R.src e)⟫ := by
  rw [rolling_balance R f roll F (fun i => Vel i - mulV E (R.c i)) om M hf ht,
    rolling_force_sum R f, rolling_torque_sum R f, rolling_force_sum R roll]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  simp only [rolling_branch R, RoughCell.relVel, inner_sub_right, inner_add_right]
  ring
private theorem rolling_slip (v n t : E3) (a : ℝ)
    (ht : ⟪t, n⟫ = 0) (hn : a * ⟪v, n⟫ = 0) :
    ⟪-a • n + t, v⟫ = ⟪t, v - ⟪v, n⟫ • n⟫ := by
  have hnormal : ⟪-a • n, v⟫ = 0 := by
    rw [real_inner_comm, inner_smul_right, neg_mul, hn, neg_zero]
  rw [inner_add_left, hnormal, inner_sub_right, inner_smul_right, ht]
  ring
private theorem rolling_cancel (roll : ι → E3) :
    (∑ i, ∑ e, ((if R.src e = i then roll e else 0) -
      (if R.tgt e = i then roll e else 0))) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro e _
  simp [Finset.sum_sub_distrib]
/-- With rolling couples the stress power contains the additional term `V⁻¹ ∑ M_e · (ω_j - ω_i)`. It is
nonnegative for a passive law, the couples drop out of the total torque on the spheres, and the antisymmetric
parts of the contact stress and of the hydrodynamic stress cancel as before. -/
theorem thm4_iii_rolling {μ mup : ℝ} (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) (hmup : 0 ≤ mup)
    {ut : E3 → E3} {Gt : E3 → M3} {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft roll : ι → E3}
    (h : R.IsRollingSolution μ mup E ut Gt Vel om F M fn ft roll) :
    frob (R.totalStress μ E M fn ft) E =
      R.meanDissip μ E Gt + (R.V)⁻¹ * (∑ e, mup * fn e * ‖R.relT E Vel om e‖) +
        (R.V)⁻¹ * ∑ e, ⟪roll e, om (R.tgt e) - om (R.src e)⟫ ∧
    ((∀ e, 0 ≤ ⟪roll e, om (R.tgt e) - om (R.src e)⟫) →
      R.meanDissip μ E Gt ≤ frob (R.totalStress μ E M fn ft) E) ∧
    (∑ i, ∑ e, ((if R.src e = i then roll e else 0) - (if R.tgt e = i then roll e else 0))) = 0 ∧
    asymPart (R.contactStress (fun e => -(fn e) • R.nor e + ft e)) = -asymPart (R.hydStress μ E M) := by
  let f : ι → E3 := fun e => -(fn e) • R.nor e + ft e
  have hs : ∀ e, ⟪f e, R.relVel E Vel om e⟫ =
      mup * fn e * ‖R.relT E Vel om e‖ := by
    intro e
    exact (rolling_slip (R.relVel E Vel om e) (R.nor e) (ft e) (fn e)
      (h.ft_perp e) (h.complementary e)).trans (h.sliding e)
  have hwork := rolling_work R E Vel om F M f roll h.force_balance h.torque_balance
  simp only [hs] at hwork
  have henergy := SphereCell.energy_identity R.toSphereCell hE h.field h.stokes
  have hv : 0 < R.V := SphereCell.V_pos R.toSphereCell
  have hpow : frob (R.totalStress μ E M fn ft) E =
      R.meanDissip μ E Gt + (R.V)⁻¹ * (∑ e, mup * fn e * ‖R.relT E Vel om e‖) +
        (R.V)⁻¹ * ∑ e, ⟪roll e, om (R.tgt e) - om (R.src e)⟫ := by
    change frob (R.hydStress μ E M + R.contactStress f) E = _
    rw [rolling_stress R]
    apply mul_left_cancel₀ hv.ne'
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    linarith only [henergy, hwork]
  have hasym : asymPart (R.contactStress f) = -asymPart (R.hydStress μ E M) := by
    apply R.asymPart_contactStress hE f
    have h1 : ∑ i, (axialVec (M i) + R.contactTorque f i +
        ∑ e, ((if R.src e = i then roll e else 0) - (if R.tgt e = i then roll e else 0))) = 0 :=
      Finset.sum_eq_zero fun i _ => h.torque_balance i
    rwa [Finset.sum_add_distrib, rolling_cancel R roll, add_zero] at h1
  refine ⟨hpow, ?_, rolling_cancel R roll, hasym⟩
  intro hp
  rw [hpow]
  have hfr : 0 ≤ ∑ e, mup * fn e * ‖R.relT E Vel om e‖ := by
    exact Finset.sum_nonneg fun e _ =>
      mul_nonneg (mul_nonneg hmup (h.fn_nonneg e)) (norm_nonneg _)
  have hroll : 0 ≤ ∑ e, ⟪roll e, om (R.tgt e) - om (R.src e)⟫ := by
    exact Finset.sum_nonneg fun e _ => hp e
  have hi : 0 ≤ (R.V)⁻¹ := inv_nonneg.mpr hv.le
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hi hfr))
    (le_add_of_nonneg_right (mul_nonneg hi hroll))
end Rolling
end SuspensionViscosity