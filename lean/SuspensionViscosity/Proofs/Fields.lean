-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.SphereGeom
public import SuspensionViscosity.Proofs.Dissip

/-!
# No-slip fields around periodic spheres
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace SphereCell

variable {N : ℕ} (S : SphereCell N)

private def spin (w : E3) : M3 :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]

private theorem mulV_spin (w x : E3) : mulV (spin w) x = cross3 w x := by
  ext i
  fin_cases i <;> simp [mulV, spin, cross3, Fin.sum_univ_succ] <;> ring

private theorem symPart_spin (w : E3) : symPart (spin w) = 0 := by
  ext i j
  change (1 / 2 : ℝ) * (spin w i j + spin w j i) = 0
  fin_cases i <;> fin_cases j <;> simp [spin] <;> ring

private theorem frob_spin (A : M3) (w : E3) :
    frob A (spin w) = ⟪axialVec A, w⟫ := by
  simp [frob, spin, axialVec, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_succ] <;> ring

private theorem mulV_sub_left (A B : M3) (x : E3) :
    mulV (A - B) x = mulV A x - mulV B x := by
  ext i
  change (∑ j, (A i j - B i j) * x j) =
    (∑ j, A i j * x j) - ∑ j, B i j * x j
  simp only [sub_mul, Finset.sum_sub_distrib]

private theorem mulV_sub_right (A : M3) (x y : E3) :
    mulV A (x - y) = mulV A x - mulV A y := by
  ext i
  change (∑ j, A i j * (x j - y j)) =
    (∑ j, A i j * x j) - ∑ j, A i j * y j
  simp only [mul_sub, Finset.sum_sub_distrib]

private theorem affine_ut {E : M3} {ut : E3 → E3} {Gt : E3 → M3}
    {Vel om : Fin N → E3} (h : S.IsNoSlipField E ut Gt Vel om) :
    S.IsAffineOn ut (fun i => Vel i - mulV E (S.c i))
      (fun i => spin (om i) - E) := by
  intro i
  filter_upwards [h.rigid i] with x hx
  change mulV E x + ut x = Vel i + cross3 (om i) (x - S.c i) at hx
  change ut x = Vel i - mulV E (S.c i) + mulV (spin (om i) - E) (x - S.c i)
  calc
    ut x = (mulV E x + ut x) - mulV E x := by abel
    _ = _ := by
      rw [hx, ← mulV_spin, mulV_sub_left, mulV_sub_right E]
      abel

private theorem restrict_ball_eq (i : Fin N) :
    volume.restrict (S.ball i) =
      volume.restrict (Metric.ball (S.c i) (S.a i)) := by
  apply Measure.restrict_congr_set
  have hs : ∀ᵐ x ∂(volume : Measure E3), x ∉ Metric.sphere (S.c i) (S.a i) := by
    rw [ae_iff]
    simp only [not_not, Set.setOf_mem_eq]
    apply Measure.addHaar_sphere
  filter_upwards [hs] with x hx
  change x ∈ Metric.closedBall (S.c i) (S.a i) ↔
    x ∈ Metric.ball (S.c i) (S.a i)
  rw [Metric.mem_closedBall, Metric.mem_ball]
  have hne : dist x (S.c i) ≠ S.a i :=
    fun he => hx (Metric.mem_sphere.mpr he)
  exact ⟨fun hle => lt_of_le_of_ne hle hne, le_of_lt⟩

/-- The strain of the flow `E x + ũ` vanishes on the spheres. -/
theorem IsNoSlipField.strain_zero {E : M3} {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin N → E3}
    (h : S.IsNoSlipField E ut Gt Vel om) :
    ∀ᵐ x ∂(volume.restrict S.solid), symPart (E + Gt x) = 0 := by
  apply S.ae_solid_of_ae_ball
  · intro m x
    rw [h.h1.per_G m x]
  intro i
  rw [S.restrict_ball_eq i]
  let A := spin (om i) - E
  let W := Vel i - mulV E (S.c i) - mulV A (S.c i)
  have ha : ∀ᵐ x ∂(volume.restrict (Metric.ball (S.c i) (S.a i))),
      ut x = W + mulV A x := by
    rw [← S.restrict_ball_eq i]
    filter_upwards [S.affine_ut h i] with x hx
    change ut x = Vel i - mulV E (S.c i) + mulV A (x - S.c i) at hx
    rw [hx, mulV_sub_right]
    dsimp only [W]
    abel
  have hg := h.h1.weak.eq_of_affine_on
    (S := Metric.ball (S.c i) (S.a i)) Metric.isOpen_ball W A ha
  filter_upwards [hg] with x hx
  have hA : E + A = spin (om i) := by
    dsimp only [A]
    abel
  rw [hx, hA, symPart_spin]

private theorem symPart_eq_self {E : M3} (hE : IsStrainRate E) :
    symPart E = E := by
  unfold symPart
  rw [hE.symm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem symPart_add (A B : M3) :
    symPart (A + B) = symPart A + symPart B := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

private theorem frob_add_right (A B C : M3) :
    frob A (B + C) = frob A B + frob A C := by
  simp [frob, mul_add, Finset.sum_add_distrib]

private theorem frob_sub_right (A B C : M3) :
    frob A (B - C) = frob A B - frob A C := by
  simp [frob, mul_sub, Finset.sum_sub_distrib]

private def contract (E : M3) : M3 →ₗ[ℝ] ℝ where
  toFun A := frob A E
  map_add' A B := by
    simp [frob, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp [frob, Finset.mul_sum, mul_assoc]

private theorem fluid_l2 {E : M3} {ut : E3 → E3} {Gt : E3 → M3}
    {Vel om : Fin N → E3} (h : S.IsNoSlipField E ut Gt Vel om) :
    (∀ i j, MemLp (fun _ : E3 => E i j) 2 (volume.restrict S.fluid)) ∧
    (∀ i j, MemLp (fun x => Gt x i j) 2 (volume.restrict S.fluid)) ∧
    (∀ i j, MemLp (fun x => (E + Gt x) i j) 2 (volume.restrict S.fluid)) := by
  have hsub : S.fluid ⊆ cell S.b := fun _ hx => hx.1
  letI : IsFiniteMeasure (volume.restrict S.fluid) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) volume_cell_lt_top
  have he (i j : Fin 3) :
      MemLp (fun _ : E3 => E i j) 2 (volume.restrict S.fluid) :=
    memLp_const _
  have hg (i j : Fin 3) :
      MemLp (fun x => Gt x i j) 2 (volume.restrict S.fluid) :=
    (h.h1.l2_G i j).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact ⟨he, hg, fun i j => (he i j).add (hg i j)⟩

private theorem integral_fluid_eq_cell (f : E3 → ℝ)
    (hz : ∀ᵐ x ∂(volume.restrict S.solid), f x = 0) :
    (∫ x in S.fluid, f x) = ∫ x in cell S.b, f x := by
  have hzero : ∀ᵐ x ∂(volume : Measure E3), x ∈ S.solid → f x = 0 :=
    (ae_restrict_iff' S.measurableSet_solid).mp hz
  change (∫ x in cell S.b ∩ S.solidᶜ, f x) = _
  rw [inter_comm, ← Measure.restrict_restrict S.measurableSet_solid.compl,
    ← integral_indicator S.measurableSet_solid.compl]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hzero] with x hx
  by_cases hm : x ∈ S.solid
  · simp [Set.indicator, hm, hx hm]
  · simp [Set.indicator, hm]

private theorem mean_sum {ν : Measure E3} [IsFiniteMeasure ν] (c : ℝ)
    (f : Fin 3 → E3 → ℝ) (a : Fin 3 → ℝ)
    (h : ∀ i, Integrable (f i) ν ∧ (∫ x, f i x ∂ν) = c * a i) :
    Integrable (fun x => ∑ i, f i x) ν ∧
      (∫ x, ∑ i, f i x ∂ν) = c * ∑ i, a i := by
  suffices aux : ∀ s : Finset (Fin 3),
      Integrable (fun x => ∑ i ∈ s, f i x) ν ∧
        (∫ x, ∑ i ∈ s, f i x ∂ν) = c * ∑ i ∈ s, a i from
    aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero]
    exact ⟨integrable_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, mul_add]
    refine ⟨(h i).1.add ih.1, ?_⟩
    rw [integral_add (h i).1 ih.1, (h i).2, ih.2]

-- The periodic gradient contributes zero to the cell average.
private theorem cell_pairing {E : M3} (hE : IsStrainRate E)
    {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin N → E3}
    (h : S.IsNoSlipField E ut Gt Vel om) :
    (∫ x in cell S.b, frob (symPart (E + Gt x)) E) = S.V * frob E E := by
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact volume_cell_lt_top
  have hg (i j : Fin 3) :
      Integrable (fun x => Gt x i j) (volume.restrict (cell S.b)) :=
    (h.h1.l2_G i j).integrable (by norm_num)
  have hu (i j : Fin 3) :
      Integrable (fun x => E i j + Gt x i j) (volume.restrict (cell S.b)) :=
    (integrable_const _).add (hg i j)
  have ha (i j : Fin 3) :
      (∫ x in cell S.b, E i j + Gt x i j) = S.V * E i j := by
    rw [integral_add (integrable_const (E i j)) (hg i j),
      h.h1.integral_grad_eq_zero i j, add_zero, setIntegral_const, smul_eq_mul] <;>
      rfl
  have hs (i j : Fin 3) :
      Integrable (fun x => symPart (E + Gt x) i j) (volume.restrict (cell S.b)) := by
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    exact ((hu i j).add (hu j i)).const_mul _
  have hm (i j : Fin 3) :
      (∫ x in cell S.b, symPart (E + Gt x) i j) = S.V * symPart E i j := by
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    rw [integral_const_mul, integral_add (hu i j) (hu j i), ha i j, ha j i]
    ring
  refine (mean_sum (ν := volume.restrict (cell S.b)) S.V
    (fun i x => ∑ j, symPart (E + Gt x) i j * E i j)
    (fun i => ∑ j, E i j * E i j) ?_).2
  intro i
  refine mean_sum S.V (fun j x => symPart (E + Gt x) i j * E i j)
    (fun j => E i j * E i j) ?_
  intro j
  refine ⟨(hs i j).mul_const _, ?_⟩
  rw [integral_mul_const, hm i j, symPart_eq_self hE, mul_assoc]

private theorem dissipB_mean (μ : ℝ) {E : M3} (hE : IsStrainRate E)
    {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin N → E3}
    (h : S.IsNoSlipField E ut Gt Vel om) :
    dissipB μ S.fluid (fun x => E + Gt x) (fun _ => E) =
      S.V * (2 * μ * frob E E) := by
  have hz : ∀ᵐ x ∂(volume.restrict S.solid),
      frob (symPart (E + Gt x)) E = 0 := by
    filter_upwards [IsNoSlipField.strain_zero S h] with x hx
    simp [hx, frob]
  change (∫ x in S.fluid, 2 * μ * frob (symPart (E + Gt x)) (symPart E)) =
    S.V * (2 * μ * frob E E)
  rw [symPart_eq_self hE, integral_const_mul,
    S.integral_fluid_eq_cell (fun x => frob (symPart (E + Gt x)) E) hz,
    S.cell_pairing hE h]
  ring

/-- The harmonic bound of Keller, Rubenfeld and Molyneux: every no-slip flow with mean strain rate
`E` dissipates at least `2μ (1 - φ)⁻¹ |E|²` per volume. -/
theorem harmonic_bound {μ : ℝ} (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) {ut : E3 → E3}
    {Gt : E3 → M3} {Vel om : Fin N → E3} (h : S.IsNoSlipField E ut Gt Vel om) :
    2 * μ * (1 - S.phi)⁻¹ * frob E E ≤ S.meanDissip μ E Gt := by
  obtain ⟨he, _, hu⟩ := S.fluid_l2 h
  have hcs := dissipB_sq_le (G := fun x => E + Gt x) (H := fun _ => E)
    (S := S.fluid) hμ hu he
  have hc : dissip μ S.fluid (fun _ => E) =
      S.V * (1 - S.phi) * (2 * μ * frob E E) := by
    rw [← S.vol_fluid]
    change (∫ _x in S.fluid, 2 * μ * frob (symPart E) (symPart E)) =
      vol S.fluid * (2 * μ * frob E E)
    rw [symPart_eq_self hE, setIntegral_const, smul_eq_mul] <;> rfl
  rw [S.dissipB_mean μ hE h, hc] at hcs
  have hp : 0 < S.V * (2 * μ * frob E E) :=
    mul_pos S.V_pos (mul_pos (mul_pos (by norm_num) hμ) hE.ne_zero)
  have hφ : 0 < 1 - S.phi := sub_pos.mpr S.phi_lt_one
  have hr : 2 * μ * (1 - S.phi)⁻¹ * frob E E =
      (2 * μ * frob E E) / (1 - S.phi) := by
    rw [div_eq_mul_inv]
    ring
  rw [hr, meanDissip, mul_comm S.V⁻¹, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hφ S.V_pos).mpr
  apply (mul_le_mul_iff_left₀ hp).mp
  linear_combination hcs

private theorem dissip_split (μ : ℝ) {E : M3}
    {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin N → E3}
    (h : S.IsNoSlipField E ut Gt Vel om) :
    dissip μ S.fluid (fun x => E + Gt x) =
      dissipB μ S.fluid (fun x => E + Gt x) (fun _ => E) +
      dissipB μ S.fluid (fun x => E + Gt x) Gt := by
  obtain ⟨he, hg, hu⟩ := S.fluid_l2 h
  have hi : Integrable (fun x => frob (symPart (E + Gt x)) (symPart E))
      (volume.restrict S.fluid) :=
    integrableOn_frob_symPart (G := fun x => E + Gt x) (H := fun _ => E)
      (S := S.fluid) hu he
  have hj : Integrable (fun x => frob (symPart (E + Gt x)) (symPart (Gt x)))
      (volume.restrict S.fluid) :=
    integrableOn_frob_symPart (G := fun x => E + Gt x) (H := Gt)
      (S := S.fluid) hu hg
  unfold dissip dissipB
  rw [← integral_add (hi.const_mul (2 * μ)) (hj.const_mul (2 * μ))]
  apply integral_congr_ae
  filter_upwards with x
  rw [symPart_add, frob_add_right, mul_add]

private theorem stress_pairing (μ : ℝ) (E : M3) (M : Fin N → M3) :
    S.V * frob (S.hydStress μ E M) E =
      S.V * (2 * μ * frob E E) + ∑ i, frob (M i) E := by
  change S.V * (contract E) ((2 * μ) • E + S.V⁻¹ • ∑ i, M i) = _
  rw [map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul,
    mul_add, ← mul_assoc S.V S.V⁻¹, mul_inv_cancel₀ S.V_pos.ne', one_mul] <;>
    rfl

/-- The energy identity of a no-slip Stokes flow: test the weak equation with `ũ` itself. -/
theorem energy_identity {μ : ℝ} {E : M3} (hE : IsStrainRate E) {ut : E3 → E3} {Gt : E3 → M3}
    {Vel om F : Fin N → E3} {M : Fin N → M3} (h : S.IsNoSlipField E ut Gt Vel om)
    (hs : S.IsStokesFlow μ (fun x => E + Gt x) F M) :
    S.V * S.meanDissip μ E Gt = S.V * frob (S.hydStress μ E M) E
      - ∑ i, (⟪F i, Vel i - mulV E (S.c i)⟫ + ⟪axialVec (M i), om i⟫) := by
  have ht : -dissipB μ S.fluid (fun x => E + Gt x) Gt =
      (∑ i, (⟪F i, Vel i - mulV E (S.c i)⟫ + ⟪axialVec (M i), om i⟫)) -
        ∑ i, frob (M i) E := by
    rw [hs ut Gt (fun i => Vel i - mulV E (S.c i)) (fun i => spin (om i) - E)
      h.h1 h.div (S.affine_ut h), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frob_sub_right, frob_spin]
    ring
  rw [meanDissip, ← mul_assoc, mul_inv_cancel₀ S.V_pos.ne', one_mul,
    S.dissip_split μ h, S.dissipB_mean μ hE h, S.stress_pairing μ E M]
  linarith only [ht]

end SphereCell

end SuspensionViscosity
