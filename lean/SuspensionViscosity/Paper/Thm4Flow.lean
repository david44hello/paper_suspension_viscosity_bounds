-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Fields
/-!
# Theorem 4 (i) and (iii): flows with contacts
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
section Flow
variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι) {μ mup : ℝ} {E : M3}
  {ut : E3 → E3} {Gt : E3 → M3} {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft : ι → E3}
private lemma dot_coords (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]
private lemma cross_pair (x y z : E3) :
    ⟪cross3 x y, z⟫ = ⟪y, cross3 z x⟫ := by
  simp [dot_coords, cross3] <;> ring
private lemma cross_sub_left (x y z : E3) :
    cross3 (x - y) z = cross3 x z - cross3 y z := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
private lemma mv_add_right (A : M3) (x y : E3) :
    mulV A (x + y) = mulV A x + mulV A y := by
  ext i
  simp [mulV, mul_add, Finset.sum_add_distrib]
private lemma mv_sub_right (A : M3) (x y : E3) :
    mulV A (x - y) = mulV A x - mulV A y := by
  ext i
  simp [mulV, mul_sub, Finset.sum_sub_distrib]
private lemma frob_add_left' (A B C : M3) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]
private lemma frob_smul_left' (r : ℝ) (A B : M3) :
    frob (r • A) B = r * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]
private lemma frob_sum_left' {α : Type*} [Fintype α] (A : α → M3) (B : M3) :
    frob (∑ i, A i) B = ∑ i, frob (A i) B := by
  let L : M3 →+ ℝ :=
    { toFun := fun X => frob X B
      map_zero' := by simp [frob]
      map_add' := fun X Y => frob_add_left' X Y B }
  exact map_sum L A Finset.univ
private lemma frob_outer' (x y : E3) (A : M3) :
    frob (outer x y) A = ⟪x, mulV A y⟫ := by
  simp [frob, outer, mulV, dot_coords, Fin.sum_univ_three] <;> ring
private lemma frob_self_nonneg' (A : M3) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)
private lemma frob_self_zero' (A : M3) (h : frob A A = 0) : A = 0 := by
  ext i j
  have hi : ∑ k, A i k * A i k ≤ frob A A := by
    unfold frob
    exact Finset.single_le_sum
      (f := fun l => ∑ k, A l k * A l k)
      (fun l _ => Finset.sum_nonneg fun k _ => mul_self_nonneg (A l k))
      (Finset.mem_univ i)
  have hj : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (f := fun k => A i k * A i k)
      (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  change A i j = 0
  nlinarith
private lemma sym_sub' (A B : M3) :
    symPart (A - B) = symPart A - symPart B := by
  ext i j
  simp [symPart] <;> ring
private lemma inner_if_zero (p : Prop) [Decidable p] (x y : E3) :
    ⟪if p then x else 0, y⟫ = if p then ⟪x, y⟫ else 0 := by
  split <;> simp
private lemma contact_work (f : ι → E3) (W O : Fin N → E3) :
    (∑ i, (⟪R.contactForce f i, W i⟫ + ⟪R.contactTorque f i, O i⟫)) =
      ∑ e, ((⟪f e, W (R.src e)⟫ - ⟪f e, W (R.tgt e)⟫) +
        (⟪f e, cross3 (O (R.src e)) (R.ac (R.src e) • R.nor e)⟫ +
         ⟪f e, cross3 (O (R.tgt e)) (R.ac (R.tgt e) • R.nor e)⟫)) := by
  simp only [RoughCell.contactForce, RoughCell.contactTorque, sum_inner,
    inner_sub_left, inner_add_left, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, inner_if_zero, cross_pair]
private lemma balanced_work
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft)
    (W O : Fin N → E3) :
    (∑ i, (⟪F i, W i⟫ + ⟪axialVec (M i), O i⟫)) =
      -∑ i, (⟪R.contactForce (fun e => -(fn e) • R.nor e + ft e) i, W i⟫ +
        ⟪R.contactTorque (fun e => -(fn e) • R.nor e + ft e) i, O i⟫) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_neg_of_add_eq_zero_left (h.force_balance i),
    eq_neg_of_add_eq_zero_left (h.torque_balance i),
    inner_neg_left, inner_neg_left, neg_add]
private lemma lever_eq (e : ι) :
    R.len e • R.nor e =
      R.c (R.tgt e) + latticeVec R.b (R.m e) - R.c (R.src e) := by
  have hp : 0 < R.len e := by
    unfold RoughCell.len
    exact mul_pos (by linarith [R.del_pos])
      (add_pos (R.a_pos _) (R.a_pos _))
  rw [RoughCell.nor, smul_inv_smul₀ hp.ne']
private lemma normal_dot (E : M3) (V O : Fin N → E3) (e : ι) :
    ⟪R.nor e, R.relVel E V O e⟫ = R.relN E V O e := by
  unfold RoughCell.relN
  exact real_inner_comm _ _
private lemma sliding_work
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) (e : ι) :
    ⟪-(fn e) • R.nor e + ft e, R.relVel E Vel om e⟫ =
      mup * fn e * ‖R.relT E Vel om e‖ := by
  have ht := h.sliding e
  rw [RoughCell.relT, inner_sub_right, real_inner_smul_right, h.ft_perp,
    mul_zero, sub_zero] at ht
  rw [inner_add_left, real_inner_smul_left, normal_dot, neg_mul,
    h.complementary, neg_zero, zero_add]
  exact ht
private lemma particle_power
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    (∑ i, (⟪F i, Vel i - mulV E (R.c i)⟫ + ⟪axialVec (M i), om i⟫)) =
      (∑ e, mup * fn e * ‖R.relT E Vel om e‖) -
      R.V * frob (R.contactStress (fun e => -(fn e) • R.nor e + ft e)) E := by
  rw [balanced_work R h (fun i => Vel i - mulV E (R.c i)) om,
    contact_work, RoughCell.contactStress, frob_smul_left', frob_sum_left',
    ← mul_assoc, mul_inv_cancel₀ R.V_pos.ne', one_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [frob_outer', lever_eq, mv_sub_right, mv_add_right, ← sliding_work R h e]
  simp only [RoughCell.relVel, inner_sub_right, inner_add_right]
  ring
/-- Eq. (2.30): the stress power is the viscous dissipation plus the dissipation by friction. -/
theorem thm4_iii_partition (hμ : 0 < μ) (hE : IsStrainRate E) (hmup : 0 ≤ mup)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    frob (R.totalStress μ E M fn ft) E =
      R.meanDissip μ E Gt + (R.V)⁻¹ * ∑ e, mup * fn e * ‖R.relT E Vel om e‖ ∧
    0 ≤ R.meanDissip μ E Gt ∧ 0 ≤ (R.V)⁻¹ * ∑ e, mup * fn e * ‖R.relT E Vel om e‖ := by
  refine ⟨?_, ?_, ?_⟩
  · have he := R.toSphereCell.energy_identity hE h.field h.stokes
    rw [particle_power R h] at he
    rw [RoughCell.totalStress, frob_add_left']
    apply mul_left_cancel₀ R.V_pos.ne'
    rw [mul_add, mul_add, ← mul_assoc R.V R.V⁻¹,
      mul_inv_cancel₀ R.V_pos.ne', one_mul]
    linarith
  · exact mul_nonneg (inv_nonneg.mpr R.V_pos.le)
      (dissip_nonneg hμ.le _ _)
  · exact mul_nonneg (inv_nonneg.mpr R.V_pos.le)
      (Finset.sum_nonneg fun e _ =>
        mul_nonneg (mul_nonneg hmup (h.fn_nonneg e)) (norm_nonneg _))
private def spinMatrix (w : E3) : M3 :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]
private lemma spin_mul (w x : E3) :
    mulV (spinMatrix w) x = cross3 w x := by
  ext i
  fin_cases i <;> simp [spinMatrix, mulV, cross3, Fin.sum_univ_three] <;> ring
private lemma spin_pair (A : M3) (w : E3) :
    frob A (spinMatrix w) = ⟪axialVec A, w⟫ := by
  simp [frob, spinMatrix, axialVec, dot_coords, Fin.sum_univ_three] <;> ring
private lemma spin_neg (w : E3) :
    spinMatrix (-w) = -spinMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinMatrix]
private lemma asym_spin (A : M3) :
    asymPart A = (1 / 2 : ℝ) • spinMatrix (axialVec A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [asymPart, spinMatrix, axialVec] <;> ring
private lemma axial_add (A B : M3) :
    axialVec (A + B) = axialVec A + axialVec B := by
  ext i
  fin_cases i <;> simp [axialVec] <;> ring
private lemma axial_smul (r : ℝ) (A : M3) :
    axialVec (r • A) = r • axialVec A := by
  ext i
  fin_cases i <;> simp [axialVec] <;> ring
private lemma axial_sum {α : Type*} [Fintype α] (A : α → M3) :
    axialVec (∑ i, A i) = ∑ i, axialVec (A i) := by
  let L : M3 →+ E3 :=
    { toFun := axialVec
      map_zero' := by
        ext i
        fin_cases i <;> simp [axialVec]
      map_add' := axial_add }
  exact map_sum L A Finset.univ
private lemma axial_symm (hE : IsStrainRate E) : axialVec E = 0 := by
  have hs (i j : Fin 3) : E j i = E i j :=
    congrArg (fun A : M3 => A i j) hE.symm
  ext i
  fin_cases i <;> simp [axialVec, hs 1 2, hs 2 0, hs 0 1]
private lemma hyd_axial (hE : IsStrainRate E) (μ : ℝ) (M : Fin N → M3) :
    axialVec (R.hydStress μ E M) = R.V⁻¹ • ∑ i, axialVec (M i) := by
  rw [SphereCell.hydStress, axial_add, axial_smul, axial_smul, axial_sum,
    axial_symm hE, smul_zero, zero_add]
private lemma contact_torque_sum (f : ι → E3) :
    (∑ i, R.contactTorque f i) =
      ∑ e, axialVec (outer (f e) (R.len e • R.nor e)) := by
  unfold RoughCell.contactTorque
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ext i
  fin_cases i <;>
    simp [axialVec, outer, cross3, RoughCell.len, RoughCell.ac] <;> ring
private lemma contact_axial (hE : IsStrainRate E)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    axialVec (R.contactStress (fun e => -(fn e) • R.nor e + ft e)) =
      -axialVec (R.hydStress μ E M) := by
  rw [hyd_axial R hE, RoughCell.contactStress, axial_smul, axial_sum,
    ← contact_torque_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (h.torque_balance i))
/-- If the total torque of the contacts and the total hydrodynamic torque cancel, so do the antisymmetric parts
of the two stresses. -/
theorem RoughCell.asymPart_contactStress (hE : IsStrainRate E) (f : ι → E3)
    (hT : ∑ i, (axialVec (M i) + R.contactTorque f i) = 0) :
    asymPart (R.contactStress f) = -asymPart (R.hydStress μ E M) := by
  have h : axialVec (R.contactStress f) = -axialVec (R.hydStress μ E M) := by
    rw [hyd_axial R hE, RoughCell.contactStress, axial_smul, axial_sum, ← contact_torque_sum, ← smul_neg]
    congr 1
    rw [Finset.sum_add_distrib] at hT
    exact eq_neg_of_add_eq_zero_right hT
  rw [asym_spin, asym_spin, h, spin_neg, smul_neg]

/-- The antisymmetric parts of the contact stress and of the hydrodynamic stress cancel, and the
latter is `-(2V)⁻¹ ε_{klm} T_m` with the total hydrodynamic torque `T`. -/
theorem thm4_iii_asymmetry (hE : IsStrainRate E)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    asymPart (R.contactStress (fun e => -(fn e) • R.nor e + ft e)) =
      -asymPart (R.hydStress μ E M) ∧
    (∀ x : E3, mulV (asymPart (R.hydStress μ E M)) x =
      (2 * R.V)⁻¹ • cross3 (∑ i, axialVec (M i)) x) := by
  constructor
  · rw [asym_spin, asym_spin, contact_axial R hE h, spin_neg, smul_neg]
  · intro x
    rw [asym_spin, hyd_axial R hE]
    ext i
    fin_cases i <;>
      simp [spinMatrix, mulV, cross3, Fin.sum_univ_three, mul_inv_rev] <;> ring
private lemma asym_norm_sq (A : M3) :
    normF (asymPart A) ^ 2 = ‖axialVec A‖ ^ 2 / 2 := by
  unfold normF
  rw [Real.sq_sqrt (frob_self_nonneg' _), ← real_inner_self_eq_norm_sq, dot_coords]
  simp [axialVec, asymPart, frob, Fin.sum_univ_three] <;> ring
private lemma rigid_test (S : SphereCell N) {G : E3 → M3}
    (hs : S.IsStokesFlow μ G F M)
    {w : E3 → E3} {Gw : E3 → M3} {W O : Fin N → E3}
    (hw : IsH1Per S.b w Gw) (hd : IsSolenoidal Gw) (hr : S.IsRigidOn w W O) :
    -dissipB μ S.fluid G Gw =
      ∑ i, (⟪F i, W i⟫ + ⟪axialVec (M i), O i⟫) := by
  have ha : S.IsAffineOn w W (fun i => spinMatrix (O i)) := by
    intro i
    simpa only [spin_mul] using hr i
  simpa only [spin_pair] using hs w Gw W (fun i => spinMatrix (O i)) hw hd ha
private lemma fluid_le_cell (S : SphereCell N) : S.fluid ⊆ cell S.b :=
  fun _ hx => hx.1
private lemma l2_fluid (S : SphereCell N) {w : E3 → E3} {G : E3 → M3}
    (hw : IsH1Per S.b w G) :
    ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S.fluid) := by
  intro i j
  exact (hw.l2_G i j).mono_measure
    (Measure.restrict_mono (fluid_le_cell S) le_rfl)
private lemma l2_full (S : SphereCell N) {w : E3 → E3} {G : E3 → M3}
    (hw : IsH1Per S.b w G) (E : M3) :
    ∀ i j, MemLp (fun x => (E + G x) i j) 2 (volume.restrict S.fluid) := by
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cell_lt_top⟩
  intro i j
  have hc : MemLp (fun _ : E3 => E i j) 2 (volume.restrict (cell S.b)) :=
    memLp_const _
  exact (hc.add (hw.l2_G i j)).mono_measure
    (Measure.restrict_mono (fluid_le_cell S) le_rfl)
private def rotationTrials (μ : ℝ) (q : E3) : Set ℝ :=
  {D | ∃ (w : E3 → E3) (G : E3 → M3), IsH1Per R.b w G ∧ IsSolenoidal G ∧
    R.IsRigidOn w (fun _ => 0) (fun _ => q) ∧ D = dissip μ R.fluid G}
private lemma trial_bddBelow (hμ : 0 < μ) (q : E3) :
    BddBelow (rotationTrials R μ q) := by
  refine ⟨0, ?_⟩
  rintro d ⟨w, G, _, _, _, rfl⟩
  exact dissip_nonneg hμ.le _ _
private lemma unit_direction (T : E3) :
    ∃ q : E3, ‖q‖ = 1 ∧ ⟪T, q⟫ = ‖T‖ := by
  by_cases hT : T = 0
  · refine ⟨basisVec 0, ?_, ?_⟩
    · simp [basisVec]
    · simp [hT]
  · have hp := norm_pos_iff.mpr hT
    refine ⟨‖T‖⁻¹ • T, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
private lemma torque_direction (hμ : 0 < μ)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft)
    (q : E3) (hne : (rotationTrials R μ q).Nonempty) :
    ⟪∑ i, axialVec (M i), q⟫ ^ 2 ≤
      dissip μ R.fluid (fun x => E + Gt x) * R.rotResistance μ q := by
  let d := dissip μ R.fluid (fun x => E + Gt x)
  have hd : 0 ≤ d := dissip_nonneg hμ.le _ _
  have ht : ∀ r ∈ rotationTrials R μ q,
      ⟪∑ i, axialVec (M i), q⟫ ^ 2 ≤ d * r := by
    rintro r ⟨w, G, hw, hdiv, hr, rfl⟩
    have he := rigid_test R.toSphereCell h.stokes hw hdiv hr
    simp only [inner_zero_right, zero_add, ← sum_inner] at he
    rw [← he, neg_sq]
    exact dissipB_sq_le hμ (l2_full R.toSphereCell h.field.h1 E)
      (l2_fluid R.toSphereCell hw)
  change ⟪∑ i, axialVec (M i), q⟫ ^ 2 ≤ d * sInf (rotationTrials R μ q)
  rcases hd.eq_or_lt with hz | hp
  · obtain ⟨r, hr⟩ := hne
    have hh := ht r hr
    rw [← hz, zero_mul] at hh ⊢
    exact hh
  · apply (div_le_iff₀' hp).mp
    refine le_csInf hne fun r hr => ?_
    exact (div_le_iff₀' hp).mpr (ht r hr)
/-- The roughness guarantees the shells with `θ_i = (1 + δ_r)⁻¹`. -/
theorem thm4_iii_roughness : R.ShellsDisjoint (fun _ => (1 + R.del)⁻¹) := by
  intro i j m hm
  rw [div_inv_eq_mul, div_inv_eq_mul]
  calc
    R.a i * (1 + R.del) + R.a j * (1 + R.del) =
        (1 + R.del) * (R.a i + R.a j) := by ring
    _ ≤ _ := R.sep i j m hm
private def shellCap (μ t : ℝ) : ℝ :=
  3 * μ * R.phi / (1 - t ^ 3) * (2 * R.V)
private def shellField (c q : E3) (a t : ℝ) (x : E3) : E3 :=
  (if dist x c ≤ a then (1 : ℝ)
   else if dist x c < a / t then
     ((a / dist x c) ^ 3 - t ^ 3) / (1 - t ^ 3)
   else 0) • cross3 q (x - c)
private def lineMatrix (w : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => lineDeriv ℝ (fun y => w y i) x (basisVec j)
private lemma shellField_inner (c q x : E3) (a t : ℝ) (hx : dist x c ≤ a) :
    shellField c q a t x = cross3 q (x - c) := by
  simp [shellField, hx]
private lemma shellField_outer (c q x : E3) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) (hx : a / t ≤ dist x c) :
    shellField c q a t x = 0 := by
  have hl : a < a / t := by
    rw [lt_div_iff₀ ht]
    nlinarith
  simp [shellField, not_le.mpr (hl.trans_le hx), not_lt.mpr hx]
private lemma cube_gap {t : ℝ} (ht : t < 1) : 0 < 1 - t ^ 3 := by
  have hp : 0 < t ^ 2 + t + 1 := by
    nlinarith [sq_nonneg (t + 1 / 2)]
  nlinarith [mul_pos (sub_pos.mpr ht) hp]
private lemma cross_norm_sq' (q z : E3) :
    ‖cross3 q z‖ ^ 2 = ‖q‖ ^ 2 * ‖z‖ ^ 2 - ⟪q, z⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [dot_coords]
  simp [cross3] <;> ring
private lemma cross_norm_le (q z : E3) (hq : ‖q‖ = 1) :
    ‖cross3 q z‖ ≤ ‖z‖ := by
  have he := cross_norm_sq' q z
  rw [hq] at he
  nlinarith [sq_nonneg (⟪q, z⟫), norm_nonneg z]
private lemma coord_norm_le (x : E3) (i : Fin 3) : ‖x i‖ ≤ ‖x‖ := by
  have he := (real_inner_self_eq_norm_sq x).symm.trans (dot_coords x x)
  rw [Real.norm_eq_abs]
  have hi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [he]
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [sq_abs (x i), norm_nonneg x]
private def shellWeight (a t d : ℝ) : ℝ :=
  max 0 (((a / max a d) ^ 3 - t ^ 3) / (1 - t ^ 3))
private lemma shell_weight_eq (c q x : E3) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    shellField c q a t x = shellWeight a t (dist x c) • cross3 q (x - c) := by
  have hg := cube_gap ht'
  unfold shellField shellWeight
  by_cases hx : dist x c ≤ a
  · rw [if_pos hx, max_eq_left hx, div_self ha.ne', one_pow,
      div_self hg.ne', max_eq_right zero_le_one]
  · have hd := lt_of_not_ge hx
    have hp := ha.trans hd
    rw [if_neg hx, max_eq_right hd.le]
    by_cases hy : dist x c < a / t
    · have hh : t < a / dist x c := by
        rw [lt_div_iff₀ hp]
        simpa [mul_comm] using (lt_div_iff₀ ht).mp hy
      have hh' : t ^ 3 < (a / dist x c) ^ 3 :=
        pow_lt_pow_left₀ hh ht.le (by decide)
      rw [if_pos hy, max_eq_right (div_nonneg (sub_nonneg.mpr hh'.le) hg.le)]
    · have hh : a / dist x c ≤ t := by
        rw [div_le_iff₀ hp]
        simpa [mul_comm] using (div_le_iff₀ ht).mp (le_of_not_gt hy)
      have hh' := pow_le_pow_left₀ (div_nonneg ha.le hp.le) hh 3
      rw [if_neg hy, max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hh') hg.le)]
private lemma shell_weight_order {a t d e : ℝ}
    (ha : 0 < a) (ht' : t < 1) (hd : 0 ≤ d) (hde : d ≤ e) :
    shellWeight a t e ≤ 1 ∧ shellWeight a t e ≤ shellWeight a t d ∧
    (shellWeight a t d - shellWeight a t e) * d ≤
      3 / (1 - t ^ 3) * (e - d) := by
  let D := max a d
  let E' := max a e
  let u := a / D
  let v := a / E'
  have hg := cube_gap ht'
  have hD : 0 < D := ha.trans_le (le_max_left _ _)
  have hE' : 0 < E' := ha.trans_le (le_max_left _ _)
  have hDE : D ≤ E' := max_le_max le_rfl hde
  have hv : 0 ≤ v := div_nonneg ha.le hE'.le
  have hvu : v ≤ u := div_le_div_of_nonneg_left ha.le hD hDE
  have hu : u ≤ 1 := (div_le_one hD).mpr (le_max_left _ _)
  have hv1 := hvu.trans hu
  have hu0 := hv.trans hvu
  have hdiff : E' - D ≤ e - d := by
    unfold E' D
    rcases le_total a d with h | h
    · rw [max_eq_right h, max_eq_right (h.trans hde)]
    · rw [max_eq_left h]
      rcases le_total a e with h' | h'
      · rw [max_eq_right h']
        linarith
      · rw [max_eq_left h']
        linarith
  have hud : u * D = a := div_mul_cancel₀ _ hD.ne'
  have hve : v * E' = a := div_mul_cancel₀ _ hE'.ne'
  have hfirst : (u - v) * d ≤ e - d := by
    calc
      _ ≤ (u - v) * D :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hvu)
      _ = v * (E' - D) := by rw [sub_mul, hud, mul_sub, hve]
      _ ≤ 1 * (E' - D) :=
        mul_le_mul_of_nonneg_right hv1 (sub_nonneg.mpr hDE)
      _ ≤ _ := by simpa using hdiff
  have hsecond : u ^ 2 + u * v + v ^ 2 ≤ 3 := by
    nlinarith [mul_le_mul hu hu hu0 zero_le_one,
      mul_le_mul hu hv1 hv zero_le_one, mul_le_mul hv1 hv1 hv zero_le_one]
  have hcube : (u ^ 3 - v ^ 3) * d ≤ 3 * (e - d) := by
    calc
      _ = (u ^ 2 + u * v + v ^ 2) * ((u - v) * d) := by ring
      _ ≤ _ := mul_le_mul hsecond hfirst
        (mul_nonneg (sub_nonneg.mpr hvu) hd) (by norm_num)
  let X := (u ^ 3 - t ^ 3) / (1 - t ^ 3)
  let Y := (v ^ 3 - t ^ 3) / (1 - t ^ 3)
  have hYX : Y ≤ X := by
    unfold Y X
    apply div_le_div_of_nonneg_right _ hg.le
    linarith [pow_le_pow_left₀ hv hvu 3]
  have hY : Y ≤ 1 := by
    apply (div_le_one hg).mpr
    have hh := pow_le_pow_left₀ hv hv1 3
    norm_num at hh
    linarith
  have hmax : max 0 X - max 0 Y ≤ X - Y := by
    rcases le_total X 0 with hx | hx
    · rw [max_eq_left hx]
      linarith [le_max_left (0 : ℝ) Y]
    · rw [max_eq_right hx]
      linarith [le_max_right (0 : ℝ) Y]
  change max 0 Y ≤ 1 ∧ max 0 Y ≤ max 0 X ∧
    (max 0 X - max 0 Y) * d ≤ _
  refine ⟨max_le zero_le_one hY, max_le_max le_rfl hYX, ?_⟩
  calc
    _ ≤ (X - Y) * d := mul_le_mul_of_nonneg_right hmax hd
    _ = ((u ^ 3 - v ^ 3) * d) / (1 - t ^ 3) := by
      unfold X Y
      ring
    _ ≤ (3 * (e - d)) / (1 - t ^ 3) :=
      div_le_div_of_nonneg_right hcube hg.le
    _ = _ := by ring
private lemma shell_dist_le (c q x y : E3) (hq : ‖q‖ = 1)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1)
    (hxy : dist x c ≤ dist y c) :
    dist (shellField c q a t x) (shellField c q a t y) ≤
      (3 / (1 - t ^ 3) + 1) * dist x y := by
  let u := shellWeight a t (dist x c)
  let v := shellWeight a t (dist y c)
  obtain ⟨hv, hvu, hb⟩ := shell_weight_order ha ht' dist_nonneg hxy
  have hv0 : 0 ≤ v := le_max_left _ _
  have hsub :
      shellField c q a t x - shellField c q a t y =
        (u - v) • cross3 q (x - c) + v • cross3 q (x - y) := by
    rw [shell_weight_eq c q x ha ht ht', shell_weight_eq c q y ha ht ht']
    have he : cross3 q (x - y) = cross3 q (x - c) - cross3 q (y - c) := by
      ext i
      fin_cases i <;> simp [cross3] <;> ring
    rw [he, sub_smul, smul_sub]
    unfold u v
    abel
  have hx : ‖cross3 q (x - c)‖ ≤ dist x c := by
    rw [dist_eq_norm]
    exact cross_norm_le q _ hq
  have hy : ‖cross3 q (x - y)‖ ≤ dist x y := by
    rw [dist_eq_norm]
    exact cross_norm_le q _ hq
  have htri : dist y c - dist x c ≤ dist x y := by
    have hh := dist_triangle y x c
    rw [dist_comm y x] at hh
    linarith
  rw [dist_eq_norm, hsub]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hvu),
    Real.norm_of_nonneg hv0, add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hvu)).trans
      (hb.trans (mul_le_mul_of_nonneg_left htri
        (div_nonneg (by norm_num) (cube_gap ht').le)))
  · exact mul_le_mul hv hy (norm_nonneg _) zero_le_one
private lemma shell_lipschitz (c q : E3) (hq : ‖q‖ = 1)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    ∃ K : NNReal, LipschitzWith K (shellField c q a t) ∧
      ∀ x i, ‖shellField c q a t x i‖ ≤ (K : ℝ) := by
  have hg := cube_gap ht'
  let K : NNReal := ⟨3 / (1 - t ^ 3) + 1 + a / t, by positivity⟩
  have hK : 3 / (1 - t ^ 3) + 1 ≤ (K : ℝ) :=
    le_add_of_nonneg_right (div_nonneg ha.le ht.le)
  have hK' : a / t ≤ (K : ℝ) := le_add_of_nonneg_left (by positivity)
  refine ⟨K, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right hK dist_nonneg)
    rcases le_total (dist x c) (dist y c) with h | h
    · exact shell_dist_le c q x y hq ha ht ht' h
    · rw [dist_comm, dist_comm x y]
      exact shell_dist_le c q y x hq ha ht ht' h
  · intro x i
    apply (coord_norm_le _ i).trans
    by_cases hx : a / t ≤ dist x c
    · rw [shellField_outer c q x ha ht ht' hx, norm_zero]
      exact K.coe_nonneg
    have hw := (shell_weight_order (t := t) ha ht'
      (dist_nonneg : 0 ≤ dist x c) le_rfl).1
    rw [shell_weight_eq c q x ha ht ht', norm_smul,
      Real.norm_of_nonneg (show 0 ≤ shellWeight a t (dist x c) from le_max_left _ _)]
    calc
      _ ≤ 1 * ‖x - c‖ :=
        mul_le_mul hw (cross_norm_le q _ hq) (norm_nonneg _) zero_le_one
      _ ≤ (K : ℝ) := by
        rw [one_mul, ← dist_eq_norm]
        exact (le_of_not_ge hx).trans hK'
private lemma lineMatrix_bound {w : E3 → E3} {K : NNReal}
    (hw : LipschitzWith K w) (x : E3) (i j : Fin 3) :
    ‖lineMatrix w x i j‖ ≤ (K : ℝ) := by
  let f := fun s : ℝ => w (x + s • basisVec j) i
  change ‖deriv f 0‖ ≤ (K : ℝ)
  by_cases hd : DifferentiableAt ℝ f 0
  · apply le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).norm
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [slope_def_field, norm_div, sub_zero]
    apply (div_le_iff₀ (norm_pos_iff.mpr hs')).mpr
    have hh := hw.dist_le_mul (x + s • basisVec j) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      show ‖basisVec j‖ = 1 by simp [basisVec], mul_one] at hh
    simpa [f] using
      (coord_norm_le (w (x + s • basisVec j) - w x) i).trans hh
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg
private def shellSlope (a t d : ℝ) : ℝ :=
  if a < d ∧ d < a / t then -3 * a ^ 3 / ((1 - t ^ 3) * d ^ 5) else 0
private lemma spin_along (q x c : E3) (i j : Fin 3) (s : ℝ) :
    cross3 q (x + s • basisVec j - c) i =
      cross3 q (x - c) i + s * spinMatrix q i j := by
  fin_cases i <;> fin_cases j <;>
    simp [cross3, spinMatrix, basisVec] <;> ring
private lemma radial_line_matrix (w : E3 → E3) (p : E3 → ℝ)
    (q c x : E3) (b : ℝ)
    (he : ∀ᶠ y in 𝓝 x, w y = p y • cross3 q (y - c))
    (hd : ∀ j, HasDerivAt (fun s : ℝ => p (x + s • basisVec j))
      (b * (x - c) j) 0) :
    lineMatrix w x = p x • spinMatrix q + b • outer (cross3 q (x - c)) (x - c) := by
  ext i j
  have hl : HasDerivAt (fun s : ℝ => cross3 q (x + s • basisVec j - c) i)
      (spinMatrix q i j) 0 := by
    simp only [spin_along]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (spinMatrix q i j)).const_add
      (cross3 q (x - c) i))
  have ht : Tendsto (fun s : ℝ => x + s • basisVec j) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x + s • basisVec j) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have hh : (fun s : ℝ => w (x + s • basisVec j) i) =ᶠ[𝓝 0]
      (fun s : ℝ => p (x + s • basisVec j) *
        cross3 q (x + s • basisVec j - c) i) := by
    filter_upwards [ht.eventually he] with s hs
    rw [hs]
    rfl
  change deriv (fun s : ℝ => w (x + s • basisVec j) i) 0 = _
  rw [hh.deriv_eq]
  change deriv ((fun s : ℝ => p (x + s • basisVec j)) *
    (fun s : ℝ => cross3 q (x + s • basisVec j - c) i)) 0 = _
  rw [((hd j).mul hl).deriv]
  simp only [zero_smul, add_zero, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, outer, Matrix.of_apply]
  ring
private lemma dist_along_deriv (x c : E3) (j : Fin 3) (hx : 0 < dist x c) :
    HasDerivAt (fun s : ℝ => dist (x + s • basisVec j) c)
      ((x - c) j / dist x c) 0 := by
  have he : (fun s : ℝ => ‖x + s • basisVec j - c‖ ^ 2) =
      (fun s : ℝ => ‖x - c‖ ^ 2 + 2 * (x - c) j * s + s ^ 2) := by
    funext s
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [dot_coords]
    fin_cases j <;> simp [basisVec] <;> ring
  have hd : HasDerivAt (fun s : ℝ => ‖x + s • basisVec j - c‖ ^ 2)
      (2 * (x - c) j) 0 := by
    rw [he]
    have hh := (((hasDerivAt_id' (0 : ℝ)).const_mul
      (2 * (x - c) j)).const_add (‖x - c‖ ^ 2)).add
      ((hasDerivAt_id' (0 : ℝ)).pow 2)
    simp at hh
    exact hh
  rw [dist_eq_norm] at hx
  have hs := hd.sqrt (by simpa using (pow_ne_zero 2 hx.ne'))
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at hs
  simp only [dist_eq_norm]
  convert hs using 1
  field_simp
  <;> ring
private lemma shell_gradient_ae (c q : E3) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    ∀ᵐ x : E3, ∃ g : ℝ, lineMatrix (shellField c q a t) x =
      g • spinMatrix q +
        shellSlope a t (dist x c) • outer (cross3 q (x - c)) (x - c) := by
  have hs (r : ℝ) : ∀ᵐ x : E3, dist x c ≠ r := by
    rw [ae_iff]
    simpa only [ne_eq, not_not, Metric.sphere] using
      Measure.addHaar_sphere (volume : Measure E3) c r
  filter_upwards [hs a, hs (a / t)] with x hxa hxt
  have hc : Continuous (fun y : E3 => dist y c) := by fun_prop
  rcases hxa.lt_or_gt with hi | hi
  · refine ⟨1, ?_⟩
    rw [shellSlope, if_neg (fun h => (not_lt.mpr hi.le) h.1)]
    apply radial_line_matrix _ (fun _ => 1) q c x 0
    · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hi)] with y hy
      rw [shellField_inner c q y a t (le_of_lt hy), one_smul]
    · intro j
      simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  rcases hxt.lt_or_gt with ho | ho
  · let p := fun y : E3 => ((a / dist y c) ^ 3 - t ^ 3) / (1 - t ^ 3)
    refine ⟨p x, ?_⟩
    rw [shellSlope, if_pos ⟨hi, ho⟩]
    apply radial_line_matrix _ p q c x _
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hi),
        hc.continuousAt.eventually (Iio_mem_nhds ho)] with y hy hy'
      change a < dist y c at hy
      change dist y c < a / t at hy'
      simp only [shellField, if_neg (not_le.mpr hy), if_pos hy', p]
    · intro j
      have hp := ha.trans hi
      have hg := cube_gap ht'
      have hd := dist_along_deriv x c j hp
      have hh := (((((hasDerivAt_const (0 : ℝ) a).div hd
        (by simpa using hp.ne')).pow 3).sub_const (t ^ 3)).div_const (1 - t ^ 3))
      simp only [Pi.div_apply, zero_smul, add_zero] at hh
      unfold p
      convert hh using 1
      norm_num <;> field_simp <;> ring
  · refine ⟨0, ?_⟩
    rw [shellSlope, if_neg (fun h => (not_lt.mpr ho.le) h.2)]
    apply radial_line_matrix _ (fun _ => 0) q c x 0
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds ho)] with y hy
      rw [shellField_outer c q y ha ht ht' (le_of_lt hy), zero_smul]
    · intro j
      simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
private lemma shell_matrix_algebra (q z v : E3) (g b : ℝ) :
    let A := g • spinMatrix q + b • outer v z
    A.trace = b * ⟪v, z⟫ ∧
    2 * frob (symPart A) (symPart A) =
      b ^ 2 * (‖v‖ ^ 2 * ‖z‖ ^ 2 + ⟪v, z⟫ ^ 2) := by
  dsimp only
  constructor
  · have htr (A : M3) : A.trace = A 0 0 + A 1 1 + A 2 2 := by
      simp [Matrix.trace, Fin.sum_univ_three]
    rw [htr]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      outer, Matrix.of_apply, dot_coords]
    simp [spinMatrix] <;> ring
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [dot_coords, frob, Fin.sum_univ_three, symPart,
      Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, outer, Matrix.of_apply]
    simp [spinMatrix] <;> ring
private lemma shell_density (c q : E3) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    IsSolenoidal (lineMatrix (shellField c q a t)) ∧
    ∀ᵐ x : E3,
      2 * μ * frob (symPart (lineMatrix (shellField c q a t) x))
        (symPart (lineMatrix (shellField c q a t) x)) =
      μ * shellSlope a t (dist x c) ^ 2 * ‖cross3 q (x - c)‖ ^ 2 * dist x c ^ 2 := by
  have hp (z : E3) : ⟪cross3 q z, z⟫ = 0 := by
    rw [dot_coords]
    simp [cross3] <;> ring
  constructor
  · filter_upwards [shell_gradient_ae c q ha ht ht'] with x hx
    obtain ⟨g, hg⟩ := hx
    rw [hg, (shell_matrix_algebra q (x - c) (cross3 q (x - c)) g
      (shellSlope a t (dist x c))).1, hp, mul_zero]
  · filter_upwards [shell_gradient_ae c q ha ht ht'] with x hx
    obtain ⟨g, hg⟩ := hx
    have he := (shell_matrix_algebra q (x - c) (cross3 q (x - c)) g
      (shellSlope a t (dist x c))).2
    rw [hp, ← dist_eq_norm] at he
    rw [hg]
    linear_combination μ * he
private def shellPower (μ a t : ℝ) (q x : E3) : ℝ :=
  μ * shellSlope a t ‖x‖ ^ 2 * ‖cross3 q x‖ ^ 2 * ‖x‖ ^ 2
private def shellRadial (μ a t d : ℝ) : ℝ :=
  2 * μ * shellSlope a t d ^ 2 * d ^ 4
private lemma shell_rotate (μ a t : ℝ) (q v : E3) (h : ‖q‖ = ‖v‖) :
    (∫ x, shellPower μ a t q x) = ∫ x, shellPower μ a t v x := by
  obtain ⟨e, he⟩ : ∃ e : E3 ≃ₗᵢ[ℝ] E3, e q = v :=
    ⟨_, Submodule.reflection_sub h⟩
  calc
    _ = ∫ x, shellPower μ a t v (e x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← he]
      simp only [shellPower, cross_norm_sq', e.norm_map, e.inner_map_map]
    _ = _ := e.measurePreserving.integral_comp
      e.toHomeomorph.measurableEmbedding (shellPower μ a t v)
private lemma shell_angular_sum (μ a t : ℝ) (x : E3) :
    shellPower μ a t (basisVec 0) x + shellPower μ a t (basisVec 1) x +
      shellPower μ a t (basisVec 2) x = shellRadial μ a t ‖x‖ := by
  have hb (i : Fin 3) : ‖basisVec i‖ = 1 := by simp [basisVec]
  have hi (i : Fin 3) : ⟪basisVec i, x⟫ = x i := by
    fin_cases i <;> simp [dot_coords, basisVec]
  have he := (real_inner_self_eq_norm_sq x).symm.trans (dot_coords x x)
  simp only [shellPower, shellRadial, cross_norm_sq', hb, hi, one_pow, one_mul]
  rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]
  simp only [he]
  ring
private lemma shell_unit_volume :
    volume.real (Metric.ball (0 : E3) 1) = 4 / 3 * Real.pi := by
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  have hΓ : Real.Gamma (3 / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Real.Gamma_one_half_eq]
    ring
  have h3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt hp.le]
  change (volume (Metric.ball (0 : E3) 1)).toReal = _
  rw [EuclideanSpace.volume_ball]
  simp (disch := positivity) only [Fintype.card_fin, Nat.cast_ofNat, hΓ, h3,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
    one_pow, one_mul, mul_one]
  field_simp
  <;> ring
private lemma shell_inverse_fourth {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 4)⁻¹) = (-1 / 3) / b ^ 3 - (-1 / 3) / a ^ 3 := by
  have hp (y : ℝ) (hy : y ∈ Set.uIcc a b) : 0 < y := by
    rw [Set.uIcc_of_le hab] at hy
    exact ha.trans_le hy.1
  have hd : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun z : ℝ => (-1 / 3) / z ^ 3) ((y ^ 4)⁻¹) y := by
    intro y hy
    have hy' := hp y hy
    have hc : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y := by
      have hh := (hasDerivAt_id' y).pow 3
      norm_num at hh
      exact hh
    have hh := (hasDerivAt_const y (-1 / 3 : ℝ)).div hc
      (pow_ne_zero 3 hy'.ne')
    convert hh using 1
    field_simp
    <;> ring
  have hi : IntervalIntegrable (fun y : ℝ => (y ^ 4)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.pow 4).inv₀ (fun y hy => pow_ne_zero 4 (hp y hy).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
private lemma shell_one_dim (μ : ℝ) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * shellRadial μ a t y) =
      6 * μ * a ^ 3 / (1 - t ^ 3) := by
  have hg := cube_gap ht'
  have hab : a < a / t := by
    rw [lt_div_iff₀ ht]
    nlinarith
  let C := 18 * μ * a ^ 6 / (1 - t ^ 3) ^ 2
  have he : (fun y : ℝ => y ^ 2 * shellRadial μ a t y) =
      (Set.Ioo a (a / t)).indicator (fun y => C * (y ^ 4)⁻¹) := by
    funext y
    by_cases hy : y ∈ Set.Ioo a (a / t)
    · have hp := ha.trans hy.1
      rw [Set.indicator_of_mem hy]
      simp only [shellRadial, shellSlope,
        if_pos (show a < y ∧ y < a / t from hy), C]
      field_simp
      <;> ring
    · have hn : ¬(a < y ∧ y < a / t) := hy
      rw [Set.indicator_of_notMem hy]
      simp [shellRadial, shellSlope, hn]
  have hsub : Set.Ioo a (a / t) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hy => ha.trans hy.1
  have hne : ∀ᵐ y : ℝ, y ≠ a / t := by
    rw [ae_iff]
    simp
  have hset : Set.Ioo a (a / t) =ᵐ[volume] Set.Ioc a (a / t) := by
    filter_upwards [hne] with y hy
    change (a < y ∧ y < a / t) ↔ (a < y ∧ y ≤ a / t)
    rw [le_iff_lt_or_eq, or_iff_left hy]
  rw [he, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right hsub, Measure.restrict_congr_set hset,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const_mul,
    shell_inverse_fourth ha hab.le]
  unfold C
  field_simp
  <;> ring
private lemma shell_radial_total (μ : ℝ) {a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    (∫ x : E3, shellRadial μ a t ‖x‖) =
      3 * (8 * Real.pi * μ * a ^ 3 / (1 - t ^ 3)) := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [integral_fun_norm_addHaar (volume : Measure E3) (shellRadial μ a t),
    hdim, shell_unit_volume]
  simp only [show (3 : ℕ) - 1 = 2 by decide, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, shell_one_dim μ ha ht ht']
  ring
private lemma shell_origin_integral (hμ : 0 < μ) (q : E3) (hq : ‖q‖ = 1)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) :
    (∫ x, shellPower μ a t q x) ≤
      8 * Real.pi * μ * a ^ 3 / (1 - t ^ 3) := by
  by_cases hz : (∫ x, shellPower μ a t q x) = 0
  · rw [hz]
    have hg := cube_gap ht'
    positivity
  have he (i : Fin 3) :
      (∫ x, shellPower μ a t q x) = ∫ x, shellPower μ a t (basisVec i) x :=
    shell_rotate μ a t q (basisVec i) (by simp [hq, basisVec])
  have hi (i : Fin 3) : Integrable (shellPower μ a t (basisVec i)) := by
    by_contra hn
    exact hz ((he i).trans (integral_undef hn))
  have hi01 : Integrable (fun x =>
      shellPower μ a t (basisVec 0) x + shellPower μ a t (basisVec 1) x) :=
    (hi 0).add (hi 1)
  have hs := shell_radial_total μ ha ht ht'
  simp only [← shell_angular_sum] at hs
  rw [integral_add hi01 (hi 2), integral_add (hi 0) (hi 1),
    ← he 0, ← he 1, ← he 2] at hs
  linarith
private lemma shell_radial_integral (hμ : 0 < μ) (c q : E3) (hq : ‖q‖ = 1)
    {a t r : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) (hr : a / t < r) :
    (∫ x in Metric.closedBall c r,
      μ * shellSlope a t (dist x c) ^ 2 * ‖cross3 q (x - c)‖ ^ 2 * dist x c ^ 2) ≤
      8 * Real.pi * μ * a ^ 3 / (1 - t ^ 3) := by
  calc
    _ = ∫ x : E3, shellPower μ a t q (x + -c) := by
      rw [← integral_indicator measurableSet_closedBall]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ Metric.closedBall c r
      · rw [Set.indicator_of_mem hx]
        simp only [shellPower, dist_eq_norm, sub_eq_add_neg]
      · have hx' : r < dist x c :=
          lt_of_not_ge fun h => hx (Metric.mem_closedBall.mpr h)
        have hn : ¬(a < dist x c ∧ dist x c < a / t) :=
          fun h => (not_lt.mpr (hr.trans hx').le) h.2
        rw [Set.indicator_of_notMem hx, ← sub_eq_add_neg]
        simp [shellPower, ← dist_eq_norm, shellSlope, hn]
    _ = ∫ x, shellPower μ a t q x :=
      (measurePreserving_add_right (volume : Measure E3) (-c)).integral_comp
        (Homeomorph.addRight (-c)).measurableEmbedding (shellPower μ a t q)
    _ ≤ _ := shell_origin_integral hμ q hq ha ht ht'
-- The local estimates only involve a single sphere in Euclidean space.
private lemma shellField_estimates (hμ : 0 < μ) (c q : E3) (hq : ‖q‖ = 1)
    {a t r : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) (hr : a / t < r) :
    ∃ K : NNReal,
      LipschitzWith K (shellField c q a t) ∧
      IsSolenoidal (lineMatrix (shellField c q a t)) ∧
      (∀ x i, ‖shellField c q a t x i‖ ≤ (K : ℝ)) ∧
      (∀ x i j, ‖lineMatrix (shellField c q a t) x i j‖ ≤ (K : ℝ)) ∧
      dissip μ (Metric.closedBall c r) (lineMatrix (shellField c q a t)) ≤
        8 * Real.pi * μ * a ^ 3 / (1 - t ^ 3) := by
  obtain ⟨K, hK, hb⟩ := shell_lipschitz c q hq ha ht ht'
  obtain ⟨hdiv, he⟩ := shell_density (μ := μ) c q ha ht ht'
  refine ⟨K, hK, hdiv, hb, lineMatrix_bound hK, ?_⟩
  apply le_trans _ (shell_radial_integral hμ c q hq ha ht ht' hr)
  exact le_of_eq (integral_congr_ae (ae_restrict_of_ae he))
private lemma lattice_add' (b : Module.Basis (Fin 3) ℝ E3) (m n : Fin 3 → ℤ) :
    latticeVec b (m + n) = latticeVec b m + latticeVec b n := by
  simp [latticeVec, add_smul, Finset.sum_add_distrib]
private lemma lattice_sub' (b : Module.Basis (Fin 3) ℝ E3) (m n : Fin 3 → ℤ) :
    latticeVec b (m - n) = latticeVec b m - latticeVec b n := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]
private lemma lattice_zero' (b : Module.Basis (Fin 3) ℝ E3) :
    latticeVec b 0 = 0 := by
  simp [latticeVec]
private def copyCenter (S : SphereCell N) (p : Fin N × (Fin 3 → ℤ)) : E3 :=
  S.c p.1 + latticeVec S.b p.2
private lemma copy_unique (S : SphereCell N) {x : E3}
    {p q : Fin N × (Fin 3 → ℤ)}
    (hp : dist x (copyCenter S p) ≤ S.a p.1)
    (hq : dist x (copyCenter S q) ≤ S.a q.1) : p = q := by
  by_contra hne
  have hd : p.1 ≠ q.1 ∨ q.2 - p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 (sub_eq_zero.mp h.2).symm)
  have hs := S.disjoint p.1 q.1 (q.2 - p.2) hd
  have he :
      S.c q.1 + latticeVec S.b (q.2 - p.2) - S.c p.1 =
        copyCenter S q - copyCenter S p := by
    rw [lattice_sub']
    unfold copyCenter
    abel
  rw [he, ← dist_eq_norm] at hs
  have ht := dist_triangle (copyCenter S q) x (copyCenter S p)
  rw [dist_comm (copyCenter S q) x] at ht
  linarith
private lemma glue_lipschitz {α : Type*} (f : α → E3 → E3) (K : NNReal)
    (hl : ∀ p, LipschitzWith K (f p))
    (hu : ∀ x p q, f p x ≠ 0 → f q x ≠ 0 → p = q) :
    ∃ w : E3 → E3, LipschitzWith (K + K) w ∧
      (∀ x, w x ≠ 0 → ∃ p, f p x ≠ 0) ∧
      (∀ p x, f p x ≠ 0 → w x = f p x) := by
  classical
  let w := fun x => if h : ∃ p, f p x ≠ 0 then f h.choose x else 0
  have hc (x : E3) (hx : w x ≠ 0) : ∃ p, f p x ≠ 0 := by
    by_contra h
    exact hx (by simp [w, h])
  have he (p : α) (x : E3) (hp : f p x ≠ 0) : w x = f p x := by
    have h : ∃ p, f p x ≠ 0 := ⟨p, hp⟩
    simp only [w, dif_pos h]
    rw [hu x h.choose p h.choose_spec hp]
  have hdist (x y : E3) :
      dist (w x) (w y) ≤ (K : ℝ) * dist x y ∨
      dist (w x) 0 ≤ (K : ℝ) * dist x y := by
    by_cases hx : w x = 0
    · right
      rw [hx, dist_self]
      exact mul_nonneg K.coe_nonneg dist_nonneg
    obtain ⟨p, hp⟩ := hc x hx
    have hlp := (hl p).dist_le_mul x y
    by_cases hy : f p y = 0
    · right
      rw [he p x hp]
      rwa [hy] at hlp
    · left
      rw [he p x hp, he p y hy]
      exact hlp
  refine ⟨w, LipschitzWith.of_dist_le_mul ?_, hc, he⟩
  intro x y
  have hn : 0 ≤ (K : ℝ) * dist x y := mul_nonneg K.coe_nonneg dist_nonneg
  rw [NNReal.coe_add, add_mul]
  rcases hdist x y with h | hx
  · linarith
  rcases hdist y x with h | hy
  · rw [dist_comm (w y) (w x), dist_comm y x] at h
    linarith
  · rw [dist_comm (w y) 0, dist_comm y x] at hy
    exact (dist_triangle (w x) 0 (w y)).trans (add_le_add hx hy)
private lemma lineMatrix_local {u v : E3 → E3} {x : E3}
    (h : u =ᶠ[𝓝 x] v) : lineMatrix u x = lineMatrix v x := by
  ext i j
  change lineDeriv ℝ (fun y => u y i) x (basisVec j) =
    lineDeriv ℝ (fun y => v y i) x (basisVec j)
  unfold lineDeriv
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous (fun t : ℝ => x + t • basisVec j) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • basisVec j) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto (0 : ℝ)
  filter_upwards [ht.eventually h] with t he
  exact congrArg (fun z : E3 => z i) he
private lemma lineMatrix_per {b : Module.Basis (Fin 3) ℝ E3} {w : E3 → E3}
    (hw : IsPer b w) : IsPer b (lineMatrix w) := by
  intro m x
  ext i j
  change lineDeriv ℝ (fun y => w y i) (x + latticeVec b m) (basisVec j) =
    lineDeriv ℝ (fun y => w y i) x (basisVec j)
  unfold lineDeriv
  have he : (fun t : ℝ => w (x + latticeVec b m + t • basisVec j) i) =
      (fun t : ℝ => w (x + t • basisVec j) i) := by
    funext t
    rw [add_right_comm, hw]
  rw [he]
private lemma lineMatrix_zero (x : E3) :
    lineMatrix (fun _ => 0) x = 0 := by
  ext i j
  simp [lineMatrix, lineDeriv]
private lemma bounded_l2 {f : E3 → ℝ} {S : Set E3} {C : ℝ}
    (hs : volume S < ⊤) (hf : LocallyIntegrable f volume)
    (hb : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 2 (volume.restrict S) := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
  exact MemLp.of_bound hf.aestronglyMeasurable.restrict C
    (ae_of_all _ hb)
private lemma periodize_shells (S : SphereCell N) (hμ : 0 < μ)
    (u : Fin N → E3 → E3) (r : Fin N → ℝ) (K : Fin N → NNReal)
    (hr : ∀ i, r i < S.a i)
    (hsupp : ∀ i x, r i ≤ dist x (S.c i) → u i x = 0)
    (hl : ∀ i, LipschitzWith (K i) (u i))
    (hdiv : ∀ i, IsSolenoidal (lineMatrix (u i)))
    (hu : ∀ i x k, ‖u i x k‖ ≤ (K i : ℝ))
    (hg : ∀ i x k l, ‖lineMatrix (u i) x k l‖ ≤ (K i : ℝ))
    (A : Set E3) (hA : A ⊆ cell S.b) :
    ∃ w G, IsH1Per S.b w G ∧ IsSolenoidal G ∧
      (∀ i x, x ∈ S.ball i → w x = u i x) ∧
      dissip μ A G ≤ ∑ i, dissip μ (S.ball i) (lineMatrix (u i)) := by
  classical
  let P := Fin N × (Fin 3 → ℤ)
  let f : P → E3 → E3 := fun p x => u p.1 (x - latticeVec S.b p.2)
  let L : NNReal := ∑ i, K i
  have hK (i : Fin N) : K i ≤ L :=
    Finset.single_le_sum (f := K) (fun j _ => bot_le) (Finset.mem_univ i)
  have hKr (i : Fin N) : (K i : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hK i
  have hdist (p : P) (x : E3) :
      dist (x - latticeVec S.b p.2) (S.c p.1) = dist x (copyCenter S p) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    unfold copyCenter
    abel
  have hin (p : P) (x : E3) (hp : f p x ≠ 0) :
      dist x (copyCenter S p) < r p.1 := by
    by_contra! hh
    apply hp
    exact hsupp p.1 _ (by rwa [hdist])
  have hinside (p : P) (x : E3) (hp : f p x ≠ 0) :
      dist x (copyCenter S p) ≤ S.a p.1 :=
    ((hin p x hp).trans (hr p.1)).le
  have hf (p : P) : LipschitzWith L (f p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := (hl p.1).dist_le_mul (x - latticeVec S.b p.2)
      (y - latticeVec S.b p.2)
    rw [dist_sub_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hKr p.1) dist_nonneg)
  obtain ⟨w, hw, hc, he⟩ := glue_lipschitz f L hf
    (fun x p q hp hq => copy_unique S (hinside p x hp) (hinside q x hq))
  have hshift (m : Fin 3 → ℤ) (x : E3) (hx : w x ≠ 0) :
      w (x + latticeVec S.b m) = w x := by
    obtain ⟨p, hp⟩ := hc x hx
    let q : P := (p.1, p.2 + m)
    have hq : f q (x + latticeVec S.b m) = f p x := by
      simp only [f, q, lattice_add']
      congr 1
      abel
    rw [he q _ (by rwa [hq]), hq, he p x hp]
  have hper : IsPer S.b w := by
    intro m x
    by_cases hx : w x = 0
    · by_cases hy : w (x + latticeVec S.b m) = 0
      · exact hy.trans hx.symm
      · have hh := hshift (-m) (x + latticeVec S.b m) hy
        have hn : latticeVec S.b (-m) = -latticeVec S.b m := by
          simpa [lattice_zero'] using lattice_sub' S.b 0 m
        rw [hn, add_neg_cancel_right] at hh
        exact hh.symm
    · exact hshift m x hx
  have hnear (x : E3) :
      ∀ᶠ y in 𝓝 x, ∀ p : P, f p y ≠ 0 →
        dist x (copyCenter S p) ≤ S.a p.1 := by
    have hall : ∀ᶠ y in 𝓝 x, ∀ i, dist y x < S.a i - r i := by
      rw [Filter.eventually_all]
      intro i
      exact Metric.ball_mem_nhds x (sub_pos.mpr (hr i))
    filter_upwards [hall] with y hy
    intro p hp
    have ht := dist_triangle x y (copyCenter S p)
    rw [dist_comm x y] at ht
    linarith [hy p.1, hin p y hp]
  have hlocal (i : Fin N) (x : E3) (hx : x ∈ S.ball i) :
      w =ᶠ[𝓝 x] u i := by
    let p : P := (i, 0)
    have hp : dist x (copyCenter S p) ≤ S.a p.1 := by
      simpa [p, copyCenter, lattice_zero', SphereCell.ball, Metric.mem_closedBall]
        using hx
    filter_upwards [hnear x] with y hy
    have hval : f p y = u i y := by simp [f, p, lattice_zero']
    rw [← hval]
    by_cases hz : w y = 0
    · by_cases hpy : f p y = 0
      · exact hz.trans hpy.symm
      · exact he p y hpy
    obtain ⟨q, hq⟩ := hc y hz
    have eq := copy_unique S (hy q hq) hp
    rw [he q y hq, eq]
  have hout (x : E3) (hx : x ∉ S.solid) :
      w =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hnear x] with y hy
    by_contra hh
    obtain ⟨p, hp⟩ := hc y hh
    apply hx
    exact Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr
      ⟨p.2, Metric.mem_closedBall.mpr (hy p hp)⟩⟩
  let G := lineMatrix w
  have hG : IsPer S.b G := lineMatrix_per hper
  have hwk : IsWeakGrad w G := isWeakGrad_of_lipschitz hw
  have hglocal (i : Fin N) (x : E3) (hx : x ∈ S.ball i) :
      G x = lineMatrix (u i) x := lineMatrix_local (hlocal i x hx)
  have hgout (x : E3) (hx : x ∉ S.solid) : G x = 0 :=
    (lineMatrix_local (hout x hx)).trans (lineMatrix_zero x)
  have hreduce (x : E3) :
      (w x = 0 ∧ G x = 0) ∨
      ∃ i y, w x = u i y ∧ G x = lineMatrix (u i) y := by
    by_cases hx : x ∈ S.solid
    · right
      simp only [SphereCell.solid, Set.mem_iUnion, Metric.mem_closedBall] at hx
      obtain ⟨i, m, hh⟩ := hx
      let y := x - latticeVec S.b m
      have hy : y ∈ S.ball i := by
        apply Metric.mem_closedBall.mpr
        exact (hdist (i, m) x).le.trans hh
      have heq : y + latticeVec S.b m = x := sub_add_cancel _ _
      refine ⟨i, y, ?_, ?_⟩
      · calc
          w x = w (y + latticeVec S.b m) := congrArg w heq.symm
          _ = w y := hper m y
          _ = u i y := (hlocal i y hy).eq_of_nhds
      · calc
          G x = G (y + latticeVec S.b m) := congrArg G heq.symm
          _ = G y := hG m y
          _ = lineMatrix (u i) y := hglocal i y hy
    · exact Or.inl ⟨(hout x hx).eq_of_nhds, hgout x hx⟩
  have hbu (x : E3) (k : Fin 3) : ‖w x k‖ ≤ (L : ℝ) := by
    rcases hreduce x with ⟨hz, _⟩ | ⟨i, y, hh, _⟩
    · simp [hz]
    · rw [hh]
      exact (hu i y k).trans (hKr i)
  have hbg (x : E3) (k l : Fin 3) : ‖G x k l‖ ≤ (L : ℝ) := by
    rcases hreduce x with ⟨_, hz⟩ | ⟨i, y, _, hh⟩
    · simp [hz]
    · rw [hh]
      exact (hg i y k l).trans (hKr i)
  have hH : IsH1Per S.b w G :=
    { weak := hwk
      per_u := hper
      per_G := hG
      l2_u := fun i => bounded_l2 volume_cell_lt_top (hwk.locInt_u i)
        (fun x => hbu x i)
      l2_G := fun i j => bounded_l2 volume_cell_lt_top (hwk.locInt_G i j)
        (fun x => hbg x i j) }
  have hsol : IsSolenoidal G := by
    have hs : ∀ᵐ x ∂(volume.restrict S.solid), (G x).trace = 0 := by
      apply S.ae_solid_of_ae_ball (p := fun x => (G x).trace = 0)
      · intro m x
        rw [hG]
      · intro i
        filter_upwards [ae_restrict_mem (measurableSet_closedBall :
          MeasurableSet (S.ball i)), ae_restrict_of_ae (hdiv i)] with x hx hd
        rw [hglocal i x hx]
        exact hd
    filter_upwards [(ae_restrict_iff' S.measurableSet_solid).mp hs] with x hx
    by_cases hm : x ∈ S.solid
    · exact hx hm
    · rw [hgout x hm]
      simp
  refine ⟨w, G, hH, hsol, fun i x hx => (hlocal i x hx).eq_of_nhds, ?_⟩
  let d : E3 → ℝ := fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))
  have hdp : IsPer S.b d := by
    intro m x
    simp only [d, hG m x]
  have hdi {B : Set E3} (hb : volume B < ⊤) : IntegrableOn d B volume := by
    have h2 : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict B) :=
      fun i j => bounded_l2 hb (hwk.locInt_G i j) (fun x => hbg x i j)
    exact (integrableOn_frob_symPart h2 h2).const_mul (2 * μ)
  have hball (i : Fin N) : IntegrableOn d (S.ball i) volume :=
    hdi (isCompact_closedBall (S.c i) (S.a i)).measure_lt_top
  have hdn (x : E3) : 0 ≤ d x :=
    mul_nonneg (by positivity) (frob_self_nonneg' _)
  calc
    dissip μ A G ≤ ∫ x in cell S.b, d x := by
      exact setIntegral_mono_set (hdi volume_cell_lt_top)
        (ae_of_all _ hdn) (ae_of_all _ fun _ hx => hA hx)
    _ = ∫ x in cell S.b ∩ S.solid, d x := by
      rw [← setIntegral_indicator S.measurableSet_solid]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ S.solid
      · simp [hx]
      · simp [hx, d, hgout x hx, symPart, frob]
    _ = ∑ i, ∫ x in S.ball i, d x := S.setIntegral_solid hdp hball
    _ = ∑ i, dissip μ (S.ball i) (lineMatrix (u i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_closedBall :
        MeasurableSet (S.ball i))] with x hx
      simp only [d, hglocal i x hx]
private lemma cap_sum (μ t : ℝ) :
    (∑ i, 8 * Real.pi * μ * R.a i ^ 3 / (1 - t ^ 3)) = shellCap R μ t := by
  calc
    _ = (6 * μ / (1 - t ^ 3)) * ∑ i, 4 / 3 * Real.pi * R.a i ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = shellCap R μ t := by
      unfold shellCap SphereCell.phi
      have hv := inv_mul_cancel₀ R.V_pos.ne'
      calc
        _ = (6 * μ / (1 - t ^ 3)) *
            (∑ i, 4 / 3 * Real.pi * R.a i ^ 3) * (R.V⁻¹ * R.V) := by
              rw [hv, mul_one]
        _ = _ := by ring
private lemma shell_trial (hμ : 0 < μ) (th : Fin N → ℝ) (thmax : ℝ)
    (h0 : ∀ i, 0 < th i) (hth : ∀ i, th i ≤ thmax)
    (hd : R.ShellsDisjoint th) (q : E3) (hq : ‖q‖ = 1)
    {s : ℝ} (hs : 0 < s) (hs1 : thmax + s < 1) :
    ∃ D ∈ rotationTrials R μ q, D ≤ shellCap R μ (thmax + s) := by
  let t := thmax + s
  let b := fun i => R.a i / (th i + s / 2)
  have hmid (i : Fin N) : 0 < th i + s / 2 := by linarith [h0 i]
  have ht (i : Fin N) : 0 < t := by
    unfold t
    linarith [h0 i, hth i]
  have hsmall (i : Fin N) : b i < R.a i / th i := by
    exact div_lt_div_of_pos_left (R.a_pos i) (h0 i) (by linarith)
  have hlarge (i : Fin N) : R.a i / t < b i := by
    apply div_lt_div_of_pos_left (R.a_pos i) (hmid i)
    unfold t
    linarith [hth i]
  let S : SphereCell N :=
    { b := R.b
      c := R.c
      a := b
      a_pos := fun i => div_pos (R.a_pos i) (hmid i)
      disjoint := fun i j m hm =>
        (add_lt_add (hsmall i) (hsmall j)).trans_le (hd i j m hm) }
  let u := fun i => shellField (R.c i) q (R.a i) t
  have hl (i : Fin N) :
      ∃ K : NNReal, LipschitzWith K (u i) ∧
        IsSolenoidal (lineMatrix (u i)) ∧
        (∀ x k, ‖u i x k‖ ≤ (K : ℝ)) ∧
        (∀ x k l, ‖lineMatrix (u i) x k l‖ ≤ (K : ℝ)) ∧
        dissip μ (S.ball i) (lineMatrix (u i)) ≤
          8 * Real.pi * μ * R.a i ^ 3 / (1 - t ^ 3) :=
    shellField_estimates hμ (R.c i) q hq (R.a_pos i) (ht i) hs1 (hlarge i)
  choose K hK using hl
  obtain ⟨w, G, hw, hdiv, he, henergy⟩ :=
    periodize_shells S hμ u (fun i => R.a i / t) K hlarge
      (fun i x hx => shellField_outer (R.c i) q x (R.a_pos i) (ht i) hs1 hx)
      (fun i => (hK i).1)
      (fun i => (hK i).2.1)
      (fun i => (hK i).2.2.1)
      (fun i => (hK i).2.2.2.1)
      R.fluid (fluid_le_cell R.toSphereCell)
  have hr : R.IsRigidOn w (fun _ => 0) (fun _ => q) := by
    intro i
    filter_upwards [ae_restrict_mem (measurableSet_closedBall :
      MeasurableSet (R.ball i))] with x hx
    have hx' := Metric.mem_closedBall.mp hx
    have hai : R.a i < R.a i / t := by
      rw [lt_div_iff₀ (ht i)]
      have hp := R.a_pos i
      have ht1 : t < 1 := hs1
      nlinarith
    have hxb : x ∈ S.ball i :=
      Metric.mem_closedBall.mpr (hx'.trans (hai.trans (hlarge i)).le)
    rw [he i x hxb, zero_add]
    exact shellField_inner _ _ _ _ _ hx'
  refine ⟨dissip μ R.fluid G, ⟨w, G, hw, hdiv, hr, rfl⟩, ?_⟩
  apply henergy.trans
  rw [← cap_sum]
  exact Finset.sum_le_sum fun i _ => (hK i).2.2.2.2
private lemma resistance_bound (hμ : 0 < μ) (th : Fin N → ℝ) (thmax : ℝ)
    (h0 : ∀ i, 0 < th i) (hth : ∀ i, th i ≤ thmax)
    (h1 : thmax < 1) (hd : R.ShellsDisjoint th)
    (q : E3) (hq : ‖q‖ = 1) :
    (rotationTrials R μ q).Nonempty ∧ R.rotResistance μ q ≤ shellCap R μ thmax := by
  constructor
  · obtain ⟨D, hD, _⟩ :=
      shell_trial R hμ th thmax h0 hth hd q hq
        (s := (1 - thmax) / 2) (by linarith) (by linarith)
    exact ⟨D, hD⟩
  · have hc : ContinuousAt (fun s : ℝ => shellCap R μ (thmax + s)) 0 := by
      have hn : 1 - (thmax + 0) ^ 3 ≠ 0 := by
        simpa using (cube_gap h1).ne'
      unfold shellCap
      fun_prop (disch := assumption)
    have ht : Tendsto (fun s : ℝ => shellCap R μ (thmax + s))
        (𝓝[>] 0) (𝓝 (shellCap R μ thmax)) := by
      simpa only [add_zero] using
        (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr h1))] with s hs hs'
    change 0 < s at hs
    change s < 1 - thmax at hs'
    obtain ⟨D, hD, hu⟩ := shell_trial R hμ th thmax h0 hth hd q hq hs (by linarith)
    exact (csInf_le (trial_bddBelow R hμ q) hD).trans hu
private lemma rough_resistance_data (hμ : 0 < μ) :
    (∀ q : E3, ‖q‖ = 1 → (rotationTrials R μ q).Nonempty) ∧
    BddAbove {D | ∃ q : E3, ‖q‖ = 1 ∧ D = R.rotResistance μ q} := by
  let t := (1 + R.del)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith [R.del_pos])
  have ht1 : t < 1 := by
    unfold t
    exact inv_lt_one_of_one_lt₀ (by linarith [R.del_pos])
  have hb := resistance_bound R hμ (fun _ => t) t (fun _ => ht)
    (fun _ => le_rfl) ht1 (thm4_iii_roughness R)
  refine ⟨fun q hq => (hb q hq).1, shellCap R μ t, ?_⟩
  rintro D ⟨q, hq, rfl⟩
  exact (hb q hq).2
/-- Eq. (2.31), first inequality: the antisymmetric stress is bounded by the rotational resistance of
the arrangement. -/
theorem thm4_iii_torque (hμ : 0 < μ) (hE : IsStrainRate E) (hmup : 0 ≤ mup)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    normF (asymPart (R.contactStress (fun e => -(fn e) • R.nor e + ft e))) ^ 2 ≤
      R.rotResistanceMax μ / (2 * R.V) * R.meanDissip μ E Gt := by
  obtain ⟨hne, hb⟩ := rough_resistance_data R hμ
  obtain ⟨q, hq, hT⟩ := unit_direction (∑ i, axialVec (M i))
  have hd := torque_direction R hμ h q (hne q hq)
  rw [hT] at hd
  have hsup : R.rotResistance μ q ≤ R.rotResistanceMax μ :=
    le_csSup hb ⟨q, hq, rfl⟩
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hsup (dissip_nonneg hμ.le _ _))
  rw [asym_norm_sq, contact_axial R hE h, norm_neg, hyd_axial R hE,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr R.V_pos.le), mul_pow]
  calc
    _ ≤ R.V⁻¹ ^ 2 *
        (dissip μ R.fluid (fun x => E + Gt x) * R.rotResistanceMax μ) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)) (by norm_num)
    _ = _ := by
      unfold SphereCell.meanDissip
      rw [div_eq_mul_inv (R.rotResistanceMax μ), mul_inv_rev]
      ring
/-- Eq. (2.31), second inequality: disjoint shells around the spheres bound the rotational
resistance. -/
theorem thm4_iii_shells (hμ : 0 < μ) (th : Fin N → ℝ) (thmax : ℝ) (h0 : ∀ i, 0 < th i)
    (hth : ∀ i, th i ≤ thmax) (h1 : thmax < 1) (hd : R.ShellsDisjoint th) :
    R.rotResistanceMax μ / (2 * R.V) ≤ 3 * μ * R.phi / (1 - thmax ^ 3) := by
  apply (div_le_iff₀ (mul_pos (by norm_num) R.V_pos)).mpr
  change R.rotResistanceMax μ ≤ shellCap R μ thmax
  unfold RoughCell.rotResistanceMax
  apply csSup_le
  · obtain ⟨q, hq, _⟩ := unit_direction 0
    exact ⟨R.rotResistance μ q, q, hq, rfl⟩
  · rintro D ⟨q, hq, rfl⟩
    exact (resistance_bound R hμ th thmax h0 hth h1 hd q hq).2
private lemma h1_difference {b : Module.Basis (Fin 3) ℝ E3}
    {u v : E3 → E3} {G H : E3 → M3}
    (hu : IsH1Per b u G) (hv : IsH1Per b v H) :
    IsH1Per b (fun x => v x - u x) (fun x => H x - G x) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hv.add (hu.smul (-1))
private lemma div_difference {G H : E3 → M3}
    (hu : IsSolenoidal G) (hv : IsSolenoidal H) :
    IsSolenoidal (fun x => H x - G x) := by
  filter_upwards [hu, hv] with x hx hy
  rw [Matrix.trace_sub, hx, hy, sub_zero]
private lemma rigid_difference (S : SphereCell N)
    {vt : E3 → E3} {Gv : E3 → M3} {V O : Fin N → E3}
    (hu : S.IsNoSlipField E ut Gt Vel om) (hv : S.IsNoSlipField E vt Gv V O) :
    S.IsRigidOn (fun x => vt x - ut x)
      (fun i => V i - Vel i) (fun i => O i - om i) := by
  intro i
  filter_upwards [hu.rigid i, hv.rigid i] with x hx hy
  calc
    vt x - ut x = (mulV E x + vt x) - (mulV E x + ut x) := by abel
    _ = _ := by rw [hx, hy, cross_sub_left]; abel
private lemma relative_difference (E : M3) (V O V' O' : Fin N → E3) (e : ι) :
    (V' (R.src e) - V (R.src e) - (V' (R.tgt e) - V (R.tgt e))) +
      (cross3 (O' (R.src e) - O (R.src e)) (R.ac (R.src e) • R.nor e) +
       cross3 (O' (R.tgt e) - O (R.tgt e)) (R.ac (R.tgt e) • R.nor e)) =
      R.relVel E V O e - R.relVel E V' O' e := by
  simp only [RoughCell.relVel, cross_sub_left]
  abel
private lemma signorini_test
    (h : R.IsCoupledSolution μ 0 E ut Gt Vel om F M fn ft)
    {vt : E3 → E3} {Gv : E3 → M3} {V O : Fin N → E3}
    (hv : R.IsNoSlipField E vt Gv V O)
    (hn : ∀ e, 0 ≤ R.relN E V O e) :
    0 ≤ dissipB μ R.fluid (fun x => E + Gt x) (fun x => Gv x - Gt x) := by
  have hft (e : ι) : ft e = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using h.coulomb e) (norm_nonneg _)
  have ht := rigid_test R.toSphereCell h.stokes
    (h1_difference h.field.h1 hv.h1) (div_difference h.field.div hv.div)
    (rigid_difference R.toSphereCell h.field hv)
  rw [balanced_work R h, contact_work, neg_inj] at ht
  rw [ht]
  refine Finset.sum_nonneg fun e _ => ?_
  rw [hft e, add_zero, ← inner_sub_right, ← inner_add_right, ← inner_add_right,
    relative_difference, real_inner_smul_left, inner_sub_right,
    normal_dot, normal_dot]
  nlinarith [h.complementary e, mul_nonneg (h.fn_nonneg e) (hn e)]
private lemma free_test
    {uf : E3 → E3} {Gf : E3 → M3} {Vf omf : Fin N → E3} {Mf : Fin N → M3}
    (hf : R.IsFreeSolution μ E uf Gf Vf omf Mf)
    (hv : R.IsNoSlipField E ut Gt Vel om) :
    0 ≤ dissipB μ R.fluid (fun x => E + Gf x) (fun x => Gt x - Gf x) := by
  have ht := rigid_test R.toSphereCell hf.stokes
    (h1_difference hf.field.h1 hv.h1) (div_difference hf.field.div hv.div)
    (rigid_difference R.toSphereCell hf.field hv)
  simp only [hf.torque_free, inner_zero_left, add_zero, Finset.sum_const_zero] at ht
  linarith
private lemma shift_into_cell (b : Module.Basis (Fin 3) ℝ E3) (x : E3) :
    ∃ m : Fin 3 → ℤ, x + latticeVec b m ∈ cell b := by
  let m := fun i => -⌊b.repr x i⌋
  refine ⟨m, ?_⟩
  change ∀ i, b.repr (x + latticeVec b m) i ∈ Set.Ico (0 : ℝ) 1
  intro i
  have he : b.repr (x + latticeVec b m) i =
      b.repr x i - (⌊b.repr x i⌋ : ℝ) := by
    simp [latticeVec, m, Finsupp.single_apply, mul_ite, sub_eq_add_neg]
  rw [he]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (b.repr x i)]⟩
private lemma ae_of_periodic_cell {b : Module.Basis (Fin 3) ℝ E3} {p : E3 → Prop}
    (hp : ∀ m x, p (x + latticeVec b m) ↔ p x)
    (hc : ∀ᵐ x ∂(volume.restrict (cell b)), p x) :
    ∀ᵐ x ∂volume, p x := by
  have h' := (ae_restrict_iff' measurableSet_cell).mp hc
  have hall : ∀ᵐ x ∂volume, ∀ m : Fin 3 → ℤ,
      x + latticeVec b m ∈ cell b → p (x + latticeVec b m) := by
    rw [ae_all_iff]
    intro m
    exact (measurePreserving_add_right (volume : Measure E3)
      (latticeVec b m)).quasiMeasurePreserving.ae h'
  filter_upwards [hall] with x hx
  obtain ⟨m, hm⟩ := shift_into_cell b x
  exact (hp m x).mp (hx m hm)
private lemma strain_zero_of_dissip (S : SphereCell N) (hμ : 0 < μ)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH1Per S.b w G)
    (hd : dissip μ S.fluid G = 0) :
    ∀ᵐ x ∂(volume.restrict S.fluid), symPart (G x) = 0 := by
  have hi : IntegrableOn
      (fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))) S.fluid volume :=
    (integrableOn_frob_symPart (l2_fluid S hw) (l2_fluid S hw)).const_mul (2 * μ)
  have hn : ∀ᵐ x ∂(volume.restrict S.fluid),
      0 ≤ 2 * μ * frob (symPart (G x)) (symPart (G x)) :=
    ae_of_all _ fun x => mul_nonneg (by positivity) (frob_self_nonneg' _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hd
  filter_upwards [hz] with x hx
  apply frob_self_zero'
  exact (mul_eq_zero.mp hx).resolve_left (by positivity)
private lemma mean_fixes_constant (S : SphereCell N)
    {vt : E3 → E3} {Gv : E3 → M3} {V O : Fin N → E3}
    (hu : S.IsNoSlipField E ut Gt Vel om) (hv : S.IsNoSlipField E vt Gv V O)
    {W : E3} (hw : (fun x => vt x - ut x) =ᵐ[volume] fun _ => W) :
    W = 0 := by
  have hfin : volume S.fluid < ⊤ :=
    lt_of_le_of_lt (measure_mono (fluid_le_cell S)) volume_cell_lt_top
  letI : IsFiniteMeasure (volume.restrict S.fluid) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hp : 0 < vol S.fluid := by
    rw [S.vol_fluid]
    exact mul_pos S.V_pos (sub_pos.mpr S.phi_lt_one)
  ext i
  have hiu : IntegrableOn (fun x => ut x i) S.fluid volume :=
    ((hu.h1.l2_u i).mono_measure
      (Measure.restrict_mono (fluid_le_cell S) le_rfl)).integrable (by norm_num)
  have hiv : IntegrableOn (fun x => vt x i) S.fluid volume :=
    ((hv.h1.l2_u i).mono_measure
      (Measure.restrict_mono (fluid_le_cell S) le_rfl)).integrable (by norm_num)
  have he : (∫ x in S.fluid, (vt x i - ut x i)) = ∫ _ in S.fluid, W i := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hw] with x hx
    exact congrArg (fun z : E3 => z i) hx
  rw [integral_sub hiv hiu, hv.mean i, hu.mean i, sub_zero,
    setIntegral_const, smul_eq_mul] at he
  change 0 = vol S.fluid * W i at he
  change W i = 0
  exact (mul_eq_zero.mp he.symm).resolve_left hp.ne'
private lemma equal_of_difference_zero (S : SphereCell N) (hμ : 0 < μ)
    {vt : E3 → E3} {Gv : E3 → M3} {V O : Fin N → E3}
    (hu : S.IsNoSlipField E ut Gt Vel om) (hv : S.IsNoSlipField E vt Gv V O)
    (hd : dissip μ S.fluid (fun x => Gv x - Gt x) = 0) :
    vt =ᵐ[volume] ut := by
  have hw := h1_difference hu.h1 hv.h1
  have hf := strain_zero_of_dissip S hμ hw hd
  have hsu := SphereCell.IsNoSlipField.strain_zero S hu
  have hsv := SphereCell.IsNoSlipField.strain_zero S hv
  have hc : ∀ᵐ x ∂(volume.restrict (cell S.b)), symPart (Gv x - Gt x) = 0 := by
    rw [ae_restrict_iff' measurableSet_cell]
    filter_upwards [(ae_restrict_iff' S.measurableSet_fluid).mp hf,
      (ae_restrict_iff' S.measurableSet_solid).mp hsu,
      (ae_restrict_iff' S.measurableSet_solid).mp hsv] with x hfx hux hvx
    intro hx
    by_cases hs : x ∈ S.solid
    · have he : Gv x - Gt x = (E + Gv x) - (E + Gt x) := by abel
      rw [he, sym_sub', hux hs, hvx hs, sub_zero]
    · exact hfx ⟨hx, hs⟩
  have hp : ∀ᵐ x ∂volume, symPart (Gv x - Gt x) = 0 := by
    apply ae_of_periodic_cell (b := S.b)
      (p := fun x => symPart (Gv x - Gt x) = 0) _ hc
    intro m x
    rw [hv.h1.per_G m x, hu.h1.per_G m x]
  obtain ⟨_, W, hW⟩ := hw.const_of_strain_zero hp
  have hz := mean_fixes_constant S hu hv hW
  filter_upwards [hW] with x hx
  exact sub_eq_zero.mp (hx.trans hz)
private lemma dissipation_comparison (S : SphereCell N) (hμ : 0 < μ)
    {vt : E3 → E3} {Gv : E3 → M3} {V O : Fin N → E3}
    (hu : S.IsNoSlipField E ut Gt Vel om) (hv : S.IsNoSlipField E vt Gv V O)
    (hb : 0 ≤ dissipB μ S.fluid (fun x => E + Gt x) (fun x => Gv x - Gt x)) :
    S.meanDissip μ E Gt ≤ S.meanDissip μ E Gv ∧
    (S.meanDissip μ E Gv = S.meanDissip μ E Gt → vt =ᵐ[volume] ut) := by
  have hw := h1_difference hu.h1 hv.h1
  have he := dissip_add (μ := μ) (l2_full S hu.h1 E) (l2_fluid S hw)
  have hg : (fun x => E + Gt x + (Gv x - Gt x)) = (fun x => E + Gv x) := by
    funext x
    abel
  rw [hg] at he
  have hn := dissip_nonneg hμ.le S.fluid (fun x => Gv x - Gt x)
  constructor
  · unfold SphereCell.meanDissip
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr S.V_pos.le)
    linarith
  · intro heq
    unfold SphereCell.meanDissip at heq
    have hd := mul_left_cancel₀ (inv_ne_zero S.V_pos.ne') heq
    apply equal_of_difference_zero S hμ hu hv
    linarith
private lemma free_power (hE : IsStrainRate E)
    {uf : E3 → E3} {Gf : E3 → M3} {Vf omf : Fin N → E3} {Mf : Fin N → M3}
    (hf : R.IsFreeSolution μ E uf Gf Vf omf Mf) :
    R.meanDissip μ E Gf = frob (R.hydStress μ E Mf) E := by
  have he := R.toSphereCell.energy_identity hE hf.field hf.stokes
  simp only [hf.torque_free, inner_zero_left, add_zero, Finset.sum_const_zero,
    sub_zero] at he
  exact mul_left_cancel₀ R.V_pos.ne' he
/-- Part (i), Eq. (2.24): without friction the flow has the least dissipation among all flows that do
not push touching spheres into each other, it is the only one, and contacts never lower the
viscosity of a given arrangement. The last part is the harmonic floor. -/
theorem thm4_i_signorini (hμ : 0 < μ) (hE : IsStrainRate E)
    (h : R.IsCoupledSolution μ 0 E ut Gt Vel om F M fn ft) :
    IsLeast {D | ∃ vt Gv, R.IsSignoriniField E vt Gv ∧ D = R.meanDissip μ E Gv}
      (frob (R.totalStress μ E M fn ft) E) ∧
    (∀ vt Gv, R.IsSignoriniField E vt Gv →
      R.meanDissip μ E Gv = frob (R.totalStress μ E M fn ft) E → vt =ᵐ[volume] ut) ∧
    (∀ (uf : E3 → E3) (Gf : E3 → M3) (Vf omf : Fin N → E3) (Mf : Fin N → M3),
      R.IsFreeSolution μ E uf Gf Vf omf Mf →
        frob (R.hydStress μ E Mf) E ≤ frob (R.totalStress μ E M fn ft) E ∧
        2 * μ * (1 - R.phi)⁻¹ * frob E E ≤ frob (R.hydStress μ E Mf) E) ∧
    2 * μ * (1 - R.phi)⁻¹ * frob E E ≤ frob (R.totalStress μ E M fn ft) E := by
  have hp : frob (R.totalStress μ E M fn ft) E = R.meanDissip μ E Gt := by
    simpa using (thm4_iii_partition R hμ hE le_rfl h).1
  have hmin (vt : E3 → E3) (Gv : E3 → M3) (hv : R.IsSignoriniField E vt Gv) :
      R.meanDissip μ E Gt ≤ R.meanDissip μ E Gv ∧
      (R.meanDissip μ E Gv = R.meanDissip μ E Gt → vt =ᵐ[volume] ut) := by
    obtain ⟨V, O, hv', hn⟩ := hv
    exact dissipation_comparison R.toSphereCell hμ h.field hv'
      (signorini_test R h hv' hn)
  rw [hp]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨ut, Gt, ⟨Vel, om, h.field, h.open_nonneg⟩, rfl⟩
  · rintro D ⟨vt, Gv, hv, rfl⟩
    exact (hmin vt Gv hv).1
  · intro vt Gv hv
    exact (hmin vt Gv hv).2
  · intro uf Gf Vf omf Mf hf
    rw [← free_power R hE hf]
    exact ⟨(dissipation_comparison R.toSphereCell hμ hf.field h.field (free_test R hf h.field)).1,
      R.toSphereCell.harmonic_bound hμ hE hf.field⟩
  · exact R.toSphereCell.harmonic_bound hμ hE h.field

/-- The free flow has the least dissipation among all flows that move rigidly with the spheres. -/
theorem RoughCell.free_least (hμ : 0 < μ) {uf : E3 → E3} {Gf : E3 → M3} {Vf omf : Fin N → E3} {Mf : Fin N → M3}
    (hf : R.IsFreeSolution μ E uf Gf Vf omf Mf) {vt : E3 → E3} {Gv : E3 → M3} {V O : Fin N → E3}
    (hv : R.IsNoSlipField E vt Gv V O) : R.meanDissip μ E Gf ≤ R.meanDissip μ E Gv :=
  (dissipation_comparison R.toSphereCell hμ hf.field hv (free_test R hf hv)).1
end Flow
end SuspensionViscosity