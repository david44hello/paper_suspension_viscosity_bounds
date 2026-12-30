-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Periodic
public import SuspensionViscosity.Proofs.Dissip
public import SuspensionViscosity.Paper.Orientation
/-!
# Corollary 6 to Theorem 5: particles in a sheared periodic cell

The flow is `u = L x + ũ` with `L = γ e_x ⊗ e_y`, and `ũ` is periodic under the lattice of the cell at that
instant. There is no body force. The traction on a body enters through its force and its first moment.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
namespace BodyCell
variable {N : ℕ} (S : BodyCell N)
end BodyCell
namespace ContactSet
variable {N : ℕ} {S : BodyCell N} {ι : Type*} [Fintype ι] (K : ContactSet S ι)
end ContactSet
namespace ShearedCellFlow
variable {N : ℕ} {ι : Type*} [Fintype ι] (F : ShearedCellFlow N ι)
private theorem cross_sub_left (u v w : E3) :
    cross3 (u - v) w = cross3 u w - cross3 v w := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
private theorem cross_zero_left (v : E3) : cross3 0 v = 0 := by
  ext i
  fin_cases i <;> simp [cross3]
private theorem sum_coord {α : Type*} [Fintype α] (v : α → E3) (j : Fin 3) :
    (∑ i, v i) j = ∑ i, v i j := by
  let p : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  exact map_sum p v Finset.univ
private theorem dot_coords (u v : E3) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three] <;> ring
private def rotation (w : E3) : M3 :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]
private theorem rotation_mul (w x : E3) :
    mulV (rotation w) x = cross3 w x := by
  ext i
  fin_cases i <;> simp [rotation, mulV, cross3, Fin.sum_univ_three] <;> ring
private theorem rotation_frob (M : M3) (w : E3) :
    frob M (rotation w) = ⟪axialVec M, w⟫ := by
  rw [dot_coords]
  simp [frob, rotation, axialVec, Fin.sum_univ_three]
  <;> ring
private theorem mulV_sub_vec (A : M3) (x y : E3) :
    mulV A (x - y) = mulV A x - mulV A y := by
  ext i
  simp [mulV, mul_sub, Finset.sum_sub_distrib]
private theorem mulV_sub_mat (A B : M3) (x : E3) :
    mulV (A - B) x = mulV A x - mulV B x := by
  ext i
  simp [mulV, sub_mul, Finset.sum_sub_distrib]
private theorem L_matrix :
    F.L = !![0, F.γ, 0; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, outer, basisVec]
private theorem shear_dot (x y : E3) :
    ⟪mulV F.L x, y⟫ = F.γ * (y 0 * x 1) := by
  rw [dot_coords, F.L_matrix]
  simp [mulV, Fin.sum_univ_three]
  <;> ring
private theorem dot_shear (x y : E3) :
    ⟪y, mulV F.L x⟫ = F.γ * (y 0 * x 1) := by
  rw [real_inner_comm, F.shear_dot]
private theorem shear_moment (M : M3) (w : E3) :
    frob M (rotation w - F.L) = ⟪axialVec M, w⟫ - F.γ * M 0 1 := by
  rw [← rotation_frob, F.L_matrix]
  simp [frob, Fin.sum_univ_three]
  <;> ring
private theorem symPart_entry (A : M3) (i j : Fin 3) :
    symPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  rfl
private theorem shear_frob (A : M3) :
    frob (symPart A) (symPart F.L) = F.γ * symPart A 0 1 := by
  simp only [frob, Fin.sum_univ_three, symPart_entry]
  rw [F.L_matrix]
  simp <;> ring
private theorem V_pos : 0 < F.V₀ := by
  rw [← F.vol_cell 0]
  exact vol_cell_pos
private theorem affine_shear {S : BodyCell N} {A : M3}
    {u : E3 → E3} {G : E3 → M3} {V w : Fin N → E3}
    (h : S.IsShearField A u G V w) :
    S.IsAffineOn u (fun i => V i - mulV A (S.center i))
      (fun i => rotation (w i) - A) := by
  intro i
  filter_upwards [h.2.2 i] with x hx
  rw [mulV_sub_mat, rotation_mul, mulV_sub_vec]
  calc
    u x = (mulV A x + u x) - mulV A x := by abel
    _ = _ := by rw [hx]; abel
private theorem affine_rigid {S : BodyCell N}
    {u : E3 → E3} {G : E3 → M3} {V w : Fin N → E3}
    (h : S.IsRigTest u G V w) :
    S.IsAffineOn u V (fun i => rotation (w i)) := by
  intro i
  filter_upwards [h.2.2 i] with x hx
  rw [rotation_mul]
  exact hx
private theorem difference_rigid {S : BodyCell N} {A : M3}
    {u v : E3 → E3} {G H : E3 → M3} {V W w z : Fin N → E3}
    (hu : S.IsShearField A u G V w) (hv : S.IsShearField A v H W z) :
    S.IsRigTest (fun x => u x - v x) (fun x => G x - H x)
      (fun i => V i - W i) (fun i => w i - z i) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neg_one_smul, sub_eq_add_neg] using hu.1.add (hv.1.smul (-1))
  · filter_upwards [hu.2.1, hv.2.1] with x hx hy
    simp [Matrix.trace_sub, hx, hy]
  · intro i
    filter_upwards [hu.2.2 i, hv.2.2 i] with x hx hy
    rw [cross_sub_left]
    calc
      u x - v x = (mulV A x + u x) - (mulV A x + v x) := by abel
      _ = _ := by rw [hx, hy]; abel
private theorem constant_rigid (S : BodyCell N) (c : E3) :
    S.IsRigTest (fun _ => c) (fun _ => 0) (fun _ => c) (fun _ => 0) := by
  refine ⟨isH1Per_const c, ?_, ?_⟩
  · simp [IsSolenoidal]
  · intro i
    filter_upwards with x
    simp [cross_zero_left]
private theorem fluid_grad_l2 {S : BodyCell N}
    {u : E3 → E3} {G : E3 → M3} (hu : IsH1Per S.b u G) :
    ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S.fluid) := by
  intro i j
  exact (hu.l2_G i j).mono_measure
    (Measure.restrict_mono (show S.fluid ⊆ cell S.b from fun _ hx => hx.1) le_rfl)
private theorem fluid_u_l2 {S : BodyCell N}
    {u : E3 → E3} {G : E3 → M3} (hu : IsH1Per S.b u G) :
    ∀ i, MemLp (fun x => u x i) 2 (volume.restrict S.fluid) := by
  intro i
  exact (hu.l2_u i).mono_measure
    (Measure.restrict_mono (show S.fluid ⊆ cell S.b from fun _ hx => hx.1) le_rfl)
private theorem fluid_const_l2 (S : BodyCell N) (A : M3) :
    ∀ i j, MemLp (fun _ : E3 => A i j) 2 (volume.restrict S.fluid) := by
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cell_lt_top⟩
  intro i j
  have h : MemLp (fun _ : E3 => A i j) 2 (volume.restrict (cell S.b)) :=
    memLp_const _
  exact h.mono_measure
    (Measure.restrict_mono (show S.fluid ⊆ cell S.b from fun _ hx => hx.1) le_rfl)
private theorem fluid_full_l2 {S : BodyCell N}
    {u : E3 → E3} {G : E3 → M3} (hu : IsH1Per S.b u G) (A : M3) :
    ∀ i j, MemLp (fun x => (A + G x) i j) 2 (volume.restrict S.fluid) := by
  intro i j
  exact (fluid_const_l2 S A i j).add (fluid_grad_l2 hu i j)
private theorem int_dissipB {S : Set E3} {G H : E3 → M3} (μ : ℝ)
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S)) :
    Integrable (fun x => 2 * μ * frob (symPart (G x)) (symPart (H x)))
      (volume.restrict S) := by
  have h := integrableOn_frob_symPart hG hH
  unfold IntegrableOn at h
  exact h.const_mul _
private theorem dissipB_add_left {S : Set E3} {G H J : E3 → M3} (μ : ℝ)
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S))
    (hJ : ∀ i j, MemLp (fun x => J x i j) 2 (volume.restrict S)) :
    dissipB μ S (fun x => G x + H x) J =
      dissipB μ S G J + dissipB μ S H J := by
  unfold dissipB
  rw [← integral_add (int_dissipB μ hG hJ) (int_dissipB μ hH hJ)]
  apply integral_congr_ae
  filter_upwards with x
  simp [frob, symPart, Fin.sum_univ_three]
  <;> ring
private theorem dissipB_add_right {S : Set E3} {G H J : E3 → M3} (μ : ℝ)
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S))
    (hJ : ∀ i j, MemLp (fun x => J x i j) 2 (volume.restrict S)) :
    dissipB μ S G (fun x => H x + J x) =
      dissipB μ S G H + dissipB μ S G J := by
  unfold dissipB
  rw [← integral_add (int_dissipB μ hG hH) (int_dissipB μ hG hJ)]
  apply integral_congr_ae
  filter_upwards with x
  simp [frob, symPart, Fin.sum_univ_three]
  <;> ring
private theorem dissipB_L (S : Set E3) (G : E3 → M3) :
    dissipB F.μ S G (fun _ => F.L) =
      F.γ * (∫ x in S, 2 * F.μ * symPart (G x) 0 1) := by
  unfold dissipB
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [F.shear_frob]
  ring
private theorem split_gradient (A : M3) (G H : E3 → M3) :
    (fun x => A + H x + (G x - H x)) = (fun x => A + G x) := by
  funext x
  abel
private theorem force_pair {S : BodyCell N} (K : ContactSet S ι) (W : Fin N → E3) :
    ∑ i, ⟪K.force i, W i⟫ =
      ∑ e, (⟪K.f e, W (K.src e)⟫ - ⟪K.f e, W (K.tgt e)⟫) := by
  have hite (p : Prop) [Decidable p] (u v : E3) :
      ⟪if p then u else 0, v⟫ = if p then ⟪u, v⟫ else 0 := by
    split <;> simp
  simp only [ContactSet.force, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [inner_sub_left, hite, Finset.sum_sub_distrib]
/-- Internal forces and couples: the total collision torque is `∑ ℓ_e × f_e`, so the stress of Irving and
Kirkwood plus half the torque is the symmetric collision stress. -/
theorem cor5_collision_stress {S : BodyCell N} (K : ContactSet S ι) :
    ∑ i, K.torque i = ∑ e, cross3 (K.branch e) (K.f e) ∧
    K.stressIK + 1 / (2 * S.V) * ∑ i, K.torque i 2 =
      (S.V)⁻¹ * ∑ e, (K.f e 0 * K.branch e 1 + K.f e 1 * K.branch e 0) / 2 := by
  have ht : ∑ i, K.torque i = ∑ e, cross3 (K.branch e) (K.f e) := by
    unfold ContactSet.torque
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb : K.branch e = K.ri e - K.rj e := (K.compatible e).symm
    rw [hb, cross_sub_left]
    simp [Finset.sum_sub_distrib]
    <;> abel
  refine ⟨ht, ?_⟩
  have hz := congrArg (fun v : E3 => v 2) ht
  simp only [sum_coord] at hz
  rw [hz, ContactSet.stressIK, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hv : S.V ≠ 0 := (show 0 < S.V from vol_cell_pos).ne'
  simp [cross3]
  <;> field_simp
  <;> ring
private theorem contact_power (t : ℝ) :
    (∑ i, (⟪(F.contacts t).force i, F.Vt t i⟫ +
      ⟪(F.contacts t).torque i, F.om t i⟫)) =
    -(F.contacts t).workRate F.L (F.Vel t) (F.om t) +
      F.V₀ * (F.contacts t).stressIK * F.γ := by
  let K := F.contacts t
  have shift :
      (∑ e, ⟪K.f e, mulV F.L (latticeVec (F.geo t).b (K.m e))⟫) -
        (∑ i, ⟪K.force i, mulV F.L ((F.geo t).center i)⟫) =
      F.V₀ * K.stressIK * F.γ := by
    rw [force_pair, ContactSet.stressIK, F.vol_cell t, ← mul_assoc,
      mul_inv_cancel₀ F.V_pos.ne', one_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F.dot_shear, ContactSet.branch, PiLp.add_apply, PiLp.sub_apply]
    ring
  have hsum :
      (∑ i, (⟪K.force i, F.Vt t i⟫ + ⟪K.torque i, F.om t i⟫)) =
      (∑ i, (⟪K.force i, F.Vel t i⟫ + ⟪K.torque i, F.om t i⟫)) -
        ∑ i, ⟪K.force i, mulV F.L ((F.geo t).center i)⟫ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Vt, inner_sub_right]
    ring
  change (∑ i, (⟪K.force i, F.Vt t i⟫ + ⟪K.torque i, F.om t i⟫)) =
    -K.workRate F.L (F.Vel t) (F.om t) + F.V₀ * K.stressIK * F.γ
  rw [hsum, ContactSet.workRate, ← shift]
  ring
private theorem body_power (t : ℝ)
    (hn : ∀ i, (F.ρp i * vol ((F.geo t).B i)) •
      (F.dVt t i + mulV F.L (F.Vt t i)) = F.Fh t i + (F.contacts t).force i)
    (he : ∀ i, F.dL t i = axialVec (F.Mh t i) + (F.contacts t).torque i) :
    (∑ i, (⟪F.Fh t i, F.Vt t i⟫ +
      frob (F.Mh t i) (rotation (F.om t i) - F.L))) =
    (∑ i, (F.ρp i * vol ((F.geo t).B i) * ⟪F.dVt t i, F.Vt t i⟫ +
      ⟪F.dL t i, F.om t i⟫)) +
    F.γ * (∑ i, F.ρp i * vol ((F.geo t).B i) * (F.Vt t i 0 * F.Vt t i 1)) -
    (∑ i, (⟪(F.contacts t).force i, F.Vt t i⟫ +
      ⟪(F.contacts t).torque i, F.om t i⟫)) -
    F.γ / 2 * (∑ i, (F.Mh t i 0 1 + F.Mh t i 1 0)) +
    F.γ / 2 * (∑ i, F.dL t i 2) -
    F.γ / 2 * (∑ i, (F.contacts t).torque i 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : F.Fh t i = (F.ρp i * vol ((F.geo t).B i)) •
      (F.dVt t i + mulV F.L (F.Vt t i)) - (F.contacts t).force i :=
    eq_sub_of_add_eq (hn i).symm
  have haz : axialVec (F.Mh t i) 2 = F.Mh t i 1 0 - F.Mh t i 0 1 := by
    simp [axialVec]
  rw [hf, he i, F.shear_moment]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
    F.shear_dot, PiLp.add_apply, haz]
  ring
private theorem fluid_power (t : ℝ)
    (hu : IsH1Per (F.geo t).b (F.ut t) (F.Gt t))
    (hd : ∀ w G, IsH1Per (F.geo t).b w G →
      IntegrableOn (fun x => ⟪F.dut t x, w x⟫) (F.geo t).fluid volume) :
    (∫ x in (F.geo t).fluid,
      F.ρf * ⟪F.dut t x + mulV F.L (F.ut t x), F.ut t x⟫) =
    (∫ x in (F.geo t).fluid, F.ρf * ⟪F.dut t x, F.ut t x⟫) +
    F.γ * (∫ x in (F.geo t).fluid, F.ρf * (F.ut t x 0 * F.ut t x 1)) := by
  have hu' := fluid_u_l2 (S := F.geo t) hu
  have ha : Integrable (fun x => F.ρf * ⟪F.dut t x, F.ut t x⟫)
      (volume.restrict (F.geo t).fluid) :=
    Integrable.const_mul (hd _ _ hu) _
  have hb : Integrable (fun x => F.γ * (F.ρf * (F.ut t x 0 * F.ut t x 1)))
      (volume.restrict (F.geo t).fluid) :=
    (((hu' 0).integrable_mul (hu' 1)).const_mul _).const_mul _
  rw [← integral_const_mul, ← integral_add ha hb]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_add_left, F.shear_dot]
  ring
private theorem visc_power (t : ℝ)
    (hu : IsH1Per (F.geo t).b (F.ut t) (F.Gt t)) :
    -dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gt t x) (F.Gt t) =
      -F.visc t + F.γ *
        (∫ x in (F.geo t).fluid, 2 * F.μ * symPart (F.L + F.Gt t x) 0 1) := by
  have h := dissipB_add_right F.μ (fluid_full_l2 (S := F.geo t) hu F.L)
    (fluid_const_l2 (F.geo t) F.L) (fluid_grad_l2 (S := F.geo t) hu)
  rw [F.dissipB_L] at h
  change F.visc t = _ at h
  linarith only [h]
private theorem stress_scale (v x m k τ r : ℝ) (hv : v ≠ 0) :
    v * (v⁻¹ * x + 1 / (2 * v) * m + (k + 1 / (2 * v) * τ) - v⁻¹ * r) =
      x + m / 2 + (v * k + τ / 2) - r := by
  field_simp
  <;> ring
/-- The balance of power at almost every instant. -/
theorem cor5_power : ∀ᵐ t,
    ((∫ x in (F.geo t).fluid, F.ρf * ⟪F.dut t x, F.ut t x⟫) +
      ∑ i, (F.ρp i * vol ((F.geo t).B i) * ⟪F.dVt t i, F.Vt t i⟫ + ⟪F.dL t i, F.om t i⟫)) =
    F.V₀ * F.stressTot t * F.γ - F.γ / 2 * (∑ i, F.dL t i 2) - F.visc t
      - (F.contacts t).workRate F.L (F.Vel t) (F.om t) := by
  filter_upwards [F.field, F.dut_int, F.momentum, F.newton, F.euler]
    with t hf hd hm hn he
  change (F.geo t).IsShearField F.L (F.ut t) (F.Gt t) (F.Vel t) (F.om t) at hf
  change (F.geo t).IsFlow F.μ F.ρf (fun x => F.L + F.Gt t x)
    (fun x => F.dut t x + mulV F.L (F.ut t x)) (F.Fh t) (F.Mh t) at hm
  change ∀ i, (F.ρp i * vol ((F.geo t).B i)) •
    (F.dVt t i + mulV F.L (F.Vt t i)) = F.Fh t i + (F.contacts t).force i at hn
  have h := hm (F.ut t) (F.Gt t) (F.Vt t)
    (fun i => rotation (F.om t i) - F.L) hf.1 hf.2.1 (affine_shear hf)
  rw [F.visc_power t hf.1, F.fluid_power t hf.1 hd, F.body_power t hn he,
    F.contact_power t] at h
  rw [stressTot, stress_scale _ _ _ _ _ _ F.V_pos.ne']
  linear_combination -h
private theorem interval_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, f t) = ∫ t in (0 : ℝ)..T, g t := by
  unfold intervalIntegral
  exact congrArg₂ (· - ·) (integral_congr_ae (ae_restrict_of_ae h))
    (integral_congr_ae (ae_restrict_of_ae h))
/-- The integrated balance of energy on every interval. -/
theorem cor5_energy (hs : F.HasStorage) (T : ℝ) :
    (F.kinetic T + F.Ucoll T + F.γ / 2 * F.spin T) - (F.kinetic 0 + F.Ucoll 0 + F.γ / 2 * F.spin 0) =
      ∫ t in (0 : ℝ)..T, (F.V₀ * F.stressTot t * F.γ - F.visc t - F.Ddiss t) := by
  have hp : IntervalIntegrable (fun t => F.V₀ * F.stressTot t * F.γ) volume 0 T :=
    ((hs.int_stress T).const_mul _).mul_const _
  have ha : IntervalIntegrable (fun t => F.γ / 2 * ∑ i, F.dL t i 2) volume 0 T :=
    (hs.int_dL T).const_mul _
  have hk := (hs.transport T).trans (interval_congr F.cor5_power T)
  have hc := hs.collisions T
  rw [intervalIntegral.integral_sub ((hp.sub ha).sub (hs.int_visc T)) (hs.int_coll T),
    intervalIntegral.integral_sub (hp.sub ha) (hs.int_visc T),
    intervalIntegral.integral_sub hp ha,
    intervalIntegral.integral_const_mul] at hk
  rw [intervalIntegral.integral_sub (hs.int_coll T) (hs.int_diss T)] at hc
  rw [intervalIntegral.integral_sub (hp.sub (hs.int_visc T)) (hs.int_diss T),
    intervalIntegral.integral_sub hp (hs.int_visc T)]
  linear_combination hk + hc + F.γ / 2 * hs.angular T
/-- Orthogonality of the Stokes flow and the difference, at almost every instant. -/
theorem cor5_orthogonal : ∀ᵐ t,
    dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gs t x) (fun x => F.Gt t x - F.Gs t x) = 0 ∧
      F.visc t = F.viscSt t + F.viscIn t := by
  filter_upwards [F.field, F.stokes] with t hf hs
  obtain ⟨⟨Vs, oms, hst⟩, hz⟩ := hs
  have hd := difference_rigid hf hst
  have ho : dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gs t x)
      (fun x => F.Gt t x - F.Gs t x) = 0 :=
    hz _ _ _ _ hd
  refine ⟨ho, ?_⟩
  have h := dissip_add (μ := F.μ)
    (fluid_full_l2 (S := F.geo t) hst.1 F.L)
    (fluid_grad_l2 (S := F.geo t) hd.1)
  rw [split_gradient, ho, mul_zero, add_zero] at h
  exact h
private theorem bounded_increment {f : ℝ → ℝ} {C : ℝ}
    (hb : ∀ t, |f t| ≤ C) :
    Tendsto (fun T : ℝ => T⁻¹ * (f T - f 0)) atTop (𝓝 0) := by
  have hz : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun T : ℝ => T⁻¹ * (-(2 * C))) atTop (𝓝 0) := by
    simpa using hz.mul_const (-(2 * C))
  have hu : Tendsto (fun T : ℝ => T⁻¹ * (2 * C)) atTop (𝓝 0) := by
    simpa using hz.mul_const (2 * C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
    linarith [(abs_le.mp (hb T)).1, (abs_le.mp (hb 0)).2]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
    linarith [(abs_le.mp (hb T)).2, (abs_le.mp (hb 0)).1]
private theorem average_nonneg {f : ℝ → ℝ} {m : ℝ}
    (hm : HasLongTimeAverage f m) (hf : ∀ᵐ t, 0 ≤ f t) : 0 ≤ m := by
  unfold HasLongTimeAverage at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_of_le hT.le]
  exact mul_nonneg (inv_nonneg.mpr hT.le)
    (integral_nonneg_of_ae (ae_restrict_of_ae hf))
private theorem average_lower_bound {f : ℝ → ℝ} {m a : ℝ}
    (hm : HasLongTimeAverage f m)
    (hi : ∀ T, IntervalIntegrable f volume 0 T)
    (hf : ∀ᵐ t, a ≤ f t) : a ≤ m := by
  unfold HasLongTimeAverage at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hc : IntervalIntegrable (fun _ : ℝ => a) volume 0 T :=
    intervalIntegrable_const
  have hle : (∫ _ in (0 : ℝ)..T, a) ≤ ∫ t in (0 : ℝ)..T, f t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_mono_ae hc.1 (hi T).1 (ae_restrict_of_ae hf)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  rw [inv_mul_eq_div, le_div_iff₀ hT, mul_comm]
  exact hle
private theorem average_collisions (hs : F.HasStorage) {C DC : ℝ}
    (hbU : ∀ t, |F.Ucoll t| ≤ C) (hC : HasLongTimeAverage F.Ddiss DC) :
    HasLongTimeAverage (fun t => (F.contacts t).workRate F.L (F.Vel t) (F.om t)) DC := by
  unfold HasLongTimeAverage at hC ⊢
  have h := (bounded_increment hbU).add hC
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with T
  rw [hs.collisions T, intervalIntegral.integral_sub (hs.int_coll T) (hs.int_diss T)]
  ring
private theorem integral_viscIn (hs : F.HasStorage) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, F.viscIn t) =
      (∫ t in (0 : ℝ)..T, F.visc t) - ∫ t in (0 : ℝ)..T, F.viscSt t := by
  rw [← intervalIntegral.integral_sub (hs.int_visc T) (hs.int_St T)]
  apply interval_congr
  filter_upwards [F.cor5_orthogonal] with t ht
  exact eq_sub_of_add_eq' ht.2.symm
private theorem average_balance (hs : F.HasStorage) {C P DSt DIn DC : ℝ}
    (hbK : ∀ t, |F.kinetic t| ≤ C) (hbU : ∀ t, |F.Ucoll t| ≤ C)
    (hbS : ∀ t, |F.spin t| ≤ C)
    (hP : HasLongTimeAverage F.stressTot P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC) :
    F.V₀ * P * F.γ - DSt - DIn - DC = 0 := by
  unfold HasLongTimeAverage at hP hSt hIn hC
  have hr := ((((hP.const_mul F.V₀).mul_const F.γ).sub hSt).sub hIn).sub hC
  have hl := ((bounded_increment hbK).add (bounded_increment hbU)).add
    ((bounded_increment hbS).const_mul (F.γ / 2))
  simp only [zero_add, mul_zero, add_zero] at hl
  apply tendsto_nhds_unique hr
  apply hl.congr'
  filter_upwards with T
  have hp : IntervalIntegrable (fun t => F.V₀ * F.stressTot t * F.γ) volume 0 T :=
    ((hs.int_stress T).const_mul _).mul_const _
  have he := F.cor5_energy hs T
  rw [intervalIntegral.integral_sub (hp.sub (hs.int_visc T)) (hs.int_diss T),
    intervalIntegral.integral_sub hp (hs.int_visc T),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at he
  rw [F.integral_viscIn hs T]
  linear_combination T⁻¹ * he
private theorem solid_measurable (S : BodyCell N) : MeasurableSet S.solid := by
  unfold BodyCell.solid
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m => ?_
  exact ((S.compact i).image (continuous_id.add continuous_const)).measurableSet
private theorem lattice_sub (b : Module.Basis (Fin 3) ℝ E3)
    (m n : Fin 3 → ℤ) :
    latticeVec b (m - n) = latticeVec b m - latticeVec b n := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]
private theorem translate_into_cell (b : Module.Basis (Fin 3) ℝ E3) (x : E3) :
    ∃ m : Fin 3 → ℤ, x + latticeVec b m ∈ cell b := by
  let m : Fin 3 → ℤ := fun i => -⌊b.repr x i⌋
  refine ⟨m, ?_⟩
  change ∀ i, b.repr (x + latticeVec b m) i ∈ Ico (0 : ℝ) 1
  intro i
  have h : b.repr (x + latticeVec b m) i = b.repr x i + (m i : ℝ) := by
    fin_cases i <;> simp [latticeVec, Fin.sum_univ_three, Finsupp.single_apply]
  rw [h]
  simp only [m, Int.cast_neg, mem_Ico]
  constructor <;> linarith [Int.floor_le (b.repr x i), Int.lt_floor_add_one (b.repr x i)]
private theorem fluid_volume_le (S : BodyCell N) :
    vol S.fluid ≤ S.V * (1 - S.phi) := by
  let A : Fin N → (Fin 3 → ℤ) → Set E3 := fun i m =>
    cell S.b ∩ ((fun x => x + latticeVec S.b m) '' S.B i)
  have hA (i : Fin N) (m : Fin 3 → ℤ) : MeasurableSet (A i m) := by
    exact measurableSet_cell.inter
      ((S.compact i).image (continuous_id.add continuous_const)).measurableSet
  have hd (i j : Fin N) (m n : Fin 3 → ℤ) (h : i ≠ j ∨ m ≠ n) :
      Disjoint (A i m) (A j n) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, y, hy, rfl⟩ ⟨_, z, hz, heq⟩
    have hne : i ≠ j ∨ n - m ≠ 0 := by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_ne_zero.mpr (Ne.symm h))
    apply Set.disjoint_left.mp (S.disjoint i j (n - m) hne) hy
    refine ⟨z, hz, ?_⟩
    rw [lattice_sub]
    calc
      z + (latticeVec S.b n - latticeVec S.b m) =
          (z + latticeVec S.b n) - latticeVec S.b m := by abel
      _ = y := by
        change z + latticeVec S.b n = y + latticeVec S.b m at heq
        rw [heq, add_sub_cancel_right]
  have hb (i : Fin N) : volume (S.B i) ≤ volume (⋃ m, A i m) := by
    rw [measure_iUnion (fun m n h => hd i i m n (Or.inr h)) (hA i)]
    calc
      volume (S.B i) ≤ volume (⋃ m, (fun x => x + latticeVec S.b m) ⁻¹' A i m) := by
        apply measure_mono
        intro x hx
        obtain ⟨m, hm⟩ := translate_into_cell S.b x
        exact mem_iUnion.mpr ⟨m, hm, x, hx, rfl⟩
      _ ≤ ∑' m, volume ((fun x => x + latticeVec S.b m) ⁻¹' A i m) :=
        measure_iUnion_le _
      _ = ∑' m, volume (A i m) := by
        apply tsum_congr
        intro m
        exact (measurePreserving_add_right (volume : Measure E3)
          (latticeVec S.b m)).measure_preimage (hA i m).nullMeasurableSet
  have hdis : Pairwise (fun i j => Disjoint (⋃ m, A i m) (⋃ n, A j n)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hd i j m n (Or.inl hij)) hm hn
  have hsum : (∑ i, volume (S.B i)) ≤ volume (cell S.b ∩ S.solid) := by
    calc
      (∑ i, volume (S.B i)) ≤ ∑ i, volume (⋃ m, A i m) :=
        Finset.sum_le_sum fun i _ => hb i
      _ = volume (⋃ i, ⋃ m, A i m) := by
        rw [measure_iUnion hdis (fun i => MeasurableSet.iUnion (hA i)),
          tsum_fintype]
      _ ≤ volume (cell S.b ∩ S.solid) := by
        apply measure_mono
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hi
        exact ⟨hm.1, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨m, hm.2⟩⟩⟩
  have htot : (∑ i, volume (S.B i)) + volume S.fluid ≤ volume (cell S.b) := by
    exact (add_le_add_left hsum _).trans_eq
      (measure_inter_add_diff (cell S.b) (solid_measurable S))
  have hfin : volume (cell S.b) ≠ ⊤ := volume_cell_lt_top.ne
  have h1 : (∑ i, volume (S.B i)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_trans le_self_add htot)
  have h2 : volume S.fluid ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_trans le_add_self htot)
  have hr := ENNReal.toReal_mono hfin htot
  rw [ENNReal.toReal_add h1 h2,
    ENNReal.toReal_sum (fun i _ => (S.compact i).measure_lt_top.ne)] at hr
  have hv : 0 < S.V := vol_cell_pos
  change (∑ i, vol (S.B i)) + vol S.fluid ≤ S.V at hr
  unfold BodyCell.phi
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hv.ne']
  linarith
private theorem strain_zero_solid {S : BodyCell N} {A : M3}
    {u : E3 → E3} {G : E3 → M3} {V w : Fin N → E3}
    (h : S.IsShearField A u G V w) :
    ∀ᵐ x, x ∈ S.solid → symPart (A + G x) 0 1 = 0 := by
  have hbody (i : Fin N) :
      ∀ᵐ x, x ∈ S.B i → symPart (A + G x) 0 1 = 0 := by
    have ha : ∀ᵐ x ∂volume.restrict (interior (S.B i)),
        u x = (V i - mulV A (S.center i) -
          mulV (rotation (w i) - A) (S.center i)) +
          mulV (rotation (w i) - A) x := by
      have h' := (affine_shear h i).filter_mono
        (ae_mono (Measure.restrict_mono interior_subset le_rfl))
      filter_upwards [h'] with x hx
      rw [hx, mulV_sub_vec]
      abel
    have hg := h.1.weak.eq_of_affine_on isOpen_interior
      (V i - mulV A (S.center i) - mulV (rotation (w i) - A) (S.center i))
      (rotation (w i) - A) ha
    rw [ae_restrict_iff' isOpen_interior.measurableSet] at hg
    have hn : ∀ᵐ x : E3, x ∉ frontier (S.B i) := by
      rw [ae_iff]
      simpa using S.bdry_null i
    filter_upwards [hg, hn] with x hx hnx
    intro hxB
    have hxi : x ∈ interior (S.B i) := by
      by_contra hi
      exact hnx ⟨subset_closure hxB, hi⟩
    rw [hx hxi, show A + (rotation (w i) - A) = rotation (w i) by abel,
      symPart_entry]
    simp [rotation]
  have hall : ∀ᵐ x, ∀ (i : Fin N) (m : Fin 3 → ℤ),
      x ∈ (fun y => y + latticeVec S.b m) '' S.B i →
        symPart (A + G x) 0 1 = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ?_
    have ht := (measurePreserving_add_right (volume : Measure E3)
      (-latticeVec S.b m)).quasiMeasurePreserving.ae (hbody i)
    filter_upwards [ht] with x hx
    rintro ⟨y, hy, rfl⟩
    rw [h.1.per_G m y]
    simpa using hx (by simpa using hy)
  filter_upwards [hall] with x hx
  intro hxS
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxS
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  exact hx i m hm
private theorem integral_constant_set (S : Set E3) (a : ℝ) :
    (∫ _ in S, a) = vol S * a := by
  rw [setIntegral_const, smul_eq_mul]
  <;> rfl
private theorem mean_shear_strain {S : BodyCell N}
    {u : E3 → E3} {G : E3 → M3} {V w : Fin N → E3}
    (h : S.IsShearField F.L u G V w) :
    (∫ x in S.fluid, 2 * F.μ * symPart (F.L + G x) 0 1) =
      S.V * (F.μ * F.γ) := by
  let e : E3 → ℝ := fun x => 2 * F.μ * symPart (F.L + G x) 0 1
  have he : (∫ x in S.fluid, e x) = ∫ x in cell S.b, e x := by
    change (∫ x in cell S.b ∩ S.solidᶜ, e x) = _
    rw [Set.inter_comm, ← Measure.restrict_restrict (solid_measurable S).compl,
      ← integral_indicator (solid_measurable S).compl]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (strain_zero_solid h)] with x hx
    by_cases hs : x ∈ S.solid
    · simp [hs, e, hx hs]
    · simp [hs]
  have he' : e = fun x => F.μ * F.γ + F.μ * (G x 0 1 + G x 1 0) := by
    funext x
    dsimp [e]
    rw [F.L_matrix]
    simp [symPart]
    <;> ring
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cell_lt_top⟩
  have h01 := (h.1.l2_G 0 1).integrable (by norm_num)
  have h10 := (h.1.l2_G 1 0).integrable (by norm_num)
  have hsum : Integrable (fun x => F.μ * (G x 0 1 + G x 1 0))
      (volume.restrict (cell S.b)) :=
    (h01.add h10).const_mul F.μ
  change (∫ x in S.fluid, e x) = _
  rw [he, he']
  change (∫ x in cell S.b, F.μ * F.γ + F.μ * (G x 0 1 + G x 1 0)) = _
  rw [integral_add (integrable_const (F.μ * F.γ)) hsum,
    integral_constant_set, integral_const_mul F.μ (fun x => G x 0 1 + G x 1 0),
    integral_add h01 h10, h.1.integral_grad_eq_zero 0 1,
    h.1.integral_grad_eq_zero 1 0]
  simp [BodyCell.V]
private theorem dissip_L (S : Set E3) :
    dissip F.μ S (fun _ => F.L) = (F.γ ^ 2 * F.μ) * vol S := by
  change dissipB F.μ S (fun _ => F.L) (fun _ => F.L) = _
  rw [F.dissipB_L, integral_constant_set, symPart_entry, F.L_matrix]
  simp <;> ring
private theorem harmonic_bound {S : BodyCell N}
    {u : E3 → E3} {G : E3 → M3} {V w : Fin N → E3}
    (h : S.IsShearField F.L u G V w) :
    F.μ * (1 - S.phi)⁻¹ * (F.γ ^ 2 * S.V) ≤
      dissip F.μ S.fluid (fun x => F.L + G x) := by
  let D := dissip F.μ S.fluid (fun x => F.L + G x)
  let c := F.γ ^ 2 * F.μ
  have hD : 0 ≤ D := dissip_nonneg F.μ_pos.le _ _
  have hv : 0 < S.V := vol_cell_pos
  have hc : 0 < c := mul_pos (pow_pos F.γ_pos _) F.μ_pos
  have hcs := dissipB_sq_le F.μ_pos
    (fluid_full_l2 (S := S) h.1 F.L) (fluid_const_l2 S F.L)
  rw [F.dissipB_L, F.mean_shear_strain h, F.dissip_L] at hcs
  have hcs' : (c * S.V) ^ 2 ≤ D * (c * vol S.fluid) := by
    dsimp [D, c]
    convert hcs using 1 <;> ring
  have hb : c * S.V ≤ D * (1 - S.phi) := by
    apply le_of_mul_le_mul_right _ (mul_pos hc hv)
    calc
      c * S.V * (c * S.V) = (c * S.V) ^ 2 := by ring
      _ ≤ D * (c * vol S.fluid) := hcs'
      _ ≤ D * (c * (S.V * (1 - S.phi))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (fluid_volume_le S) hc.le) hD
      _ = D * (1 - S.phi) * (c * S.V) := by ring
  have hp : 0 < 1 - S.phi := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hD hn))
      (lt_of_lt_of_le (mul_pos hc hv) hb)
  calc
    F.μ * (1 - S.phi)⁻¹ * (F.γ ^ 2 * S.V) = c * S.V / (1 - S.phi) := by
      dsimp [c]
      rw [div_eq_mul_inv]
      ring
    _ ≤ D := (div_le_iff₀ hp).mpr hb
private theorem phi_const (t : ℝ) : (F.geo t).phi = (F.geo 0).phi := by
  unfold BodyCell.phi
  rw [F.vol_cell t, F.vol_cell 0]
  congr 1
  exact Finset.sum_congr rfl fun i _ => F.vol_const t i
private theorem average_harmonic (hs : F.HasStorage) {DSt : ℝ}
    (hSt : HasLongTimeAverage F.viscSt DSt) :
    F.μ * (1 - (F.geo 0).phi)⁻¹ * (F.γ ^ 2 * F.V₀) ≤ DSt := by
  apply average_lower_bound hSt hs.int_St
  filter_upwards [F.stokes] with t ht
  obtain ⟨Vs, oms, h⟩ := ht.1
  have hb := F.harmonic_bound h
  rw [F.phi_const t, F.vol_cell t] at hb
  exact hb
/-- Eq. (2.32) in the periodic cell: if the stored energies and the angular momentum stay bounded, the mean
shear stress divided by the shear rate is the mean Stokes viscosity plus the inertial and the collision
part, both nonnegative, and it is at least `μ₀ (1 - φ)⁻¹`. -/
theorem cor5_pythagoras (hs : F.HasStorage) {C P DSt DIn DC : ℝ}
    (hbK : ∀ t, |F.kinetic t| ≤ C) (hbU : ∀ t, |F.Ucoll t| ≤ C) (hbS : ∀ t, |F.spin t| ≤ C)
    (hP : HasLongTimeAverage F.stressTot P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC) :
    P / F.γ = DSt / (F.γ ^ 2 * F.V₀) + DIn / (F.γ ^ 2 * F.V₀) + DC / (F.γ ^ 2 * F.V₀) ∧
    0 ≤ DIn / (F.γ ^ 2 * F.V₀) ∧ 0 ≤ DC / (F.γ ^ 2 * F.V₀) ∧
    HasLongTimeAverage (fun t => (F.contacts t).workRate F.L (F.Vel t) (F.om t)) DC ∧
    DSt / (F.γ ^ 2 * F.V₀) ≤ P / F.γ ∧ F.μ * (1 - (F.geo 0).phi)⁻¹ ≤ P / F.γ := by
  have hden : 0 < F.γ ^ 2 * F.V₀ := mul_pos (pow_pos F.γ_pos _) F.V_pos
  have hb := F.average_balance hs hbK hbU hbS hP hSt hIn hC
  have heq : P / F.γ = DSt / (F.γ ^ 2 * F.V₀) +
      DIn / (F.γ ^ 2 * F.V₀) + DC / (F.γ ^ 2 * F.V₀) := by
    rw [← add_div, ← add_div, div_eq_div_iff F.γ_pos.ne' hden.ne']
    linear_combination F.γ * hb
  have hi : 0 ≤ DIn / (F.γ ^ 2 * F.V₀) := by
    apply div_nonneg _ hden.le
    apply average_nonneg hIn
    filter_upwards with t
    exact dissip_nonneg F.μ_pos.le _ _
  have hc : 0 ≤ DC / (F.γ ^ 2 * F.V₀) :=
    div_nonneg (average_nonneg hC F.passive) hden.le
  have hle : DSt / (F.γ ^ 2 * F.V₀) ≤ P / F.γ := by
    rw [heq]
    linarith
  refine ⟨heq, hi, hc, F.average_collisions hs hbU hC, hle, ?_⟩
  exact le_trans ((le_div_iff₀ hden).mpr (F.average_harmonic hs hSt)) hle
private theorem shear_strain_sq : 2 * frob (symPart F.L) (symPart F.L) = F.γ ^ 2 := by
  norm_num [L, frob, symPart, outer, basisVec, Function.swap, Fin.sum_univ_three]
  <;> ring!
private theorem isotropic_form {T : M3 → ℝ} {mu : Fin 5 → ℝ} {m : ℝ} (hT : PrincipalViscosities T mu)
    (hm : ∀ k, mu k = m) {E : M3} (hE : E ∈ TracelessSym) : T E = m * (2 * frob E E) := by
  have hp : frob E E = ∑ k, frob E (hT.B k) ^ 2 := by
    calc
      frob E E = frob E (∑ k, frob E (hT.B k) • hT.B k) := congrArg (frob E) (hT.complete E hE)
      _ = ∑ k, frob E (hT.B k) ^ 2 := by
        simp only [sq, frob, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_five,
          Fin.sum_univ_three]
        ring
  rw [hT.form E hE, hp]
  simp only [hm, ← Finset.mul_sum]
  ring
/-- Corollary 6, the bound of Hashin and Shtrikman: if at almost every instant the effective Stokes tensor `T` of
the frozen arrangement is isotropic, so that its five principal viscosities are equal, and obeys the published trace
bound of Milton and Kohn, then the effective viscosity is at least `μ_HS(φ)`. -/
theorem cor5_hashin_shtrikman (hs : F.HasStorage) {C P DSt DIn DC : ℝ}
    (hbK : ∀ t, |F.kinetic t| ≤ C) (hbU : ∀ t, |F.Ucoll t| ≤ C) (hbS : ∀ t, |F.spin t| ≤ C)
    (hP : HasLongTimeAverage F.stressTot P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC)
    (hiso : ∀ᵐ t, ∃ (T : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities T mu) ∧
      (∀ k l, mu k = mu l) ∧ F.viscSt t = F.V₀ * T (symPart F.L) ∧
      MiltonKohnBound mu F.μ (muHS F.μ (F.geo 0).phi)) :
    muHS F.μ (F.geo 0).phi ≤ P / F.γ := by
  have hden : 0 < F.γ ^ 2 * F.V₀ := mul_pos (pow_pos F.γ_pos _) F.V_pos
  have hmem : symPart F.L ∈ TracelessSym := by
    constructor
    · ext k l
      simp only [symPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply]
      rw [add_comm]
    · norm_num [L, symPart, outer, basisVec, Function.swap, Matrix.trace, Fin.sum_univ_three]
  have hpt : ∀ᵐ t, muHS F.μ (F.geo 0).phi * (F.γ ^ 2 * F.V₀) ≤ F.viscSt t := by
    filter_upwards [hiso] with t ht
    obtain ⟨T, mu, ⟨hT⟩, hall, hv, hlow, htr⟩ := ht
    have hm : ∀ k, mu k = mu 0 := fun k => hall k 0
    have hle : muHS F.μ (F.geo 0).phi ≤ mu 0 := by
      rcases le_or_gt (muHS F.μ (F.geo 0).phi) F.μ with h | h
      · exact h.trans (hlow 0).le
      · have h1 : 0 < mu 0 - F.μ := sub_pos.mpr (hlow 0)
        have h2 : 0 < muHS F.μ (F.geo 0).phi - F.μ := sub_pos.mpr h
        simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
        rw [← div_eq_mul_inv, div_le_div_iff₀ h1 h2] at htr
        push_cast at htr
        linarith
    rw [hv, isotropic_form hT hm hmem, F.shear_strain_sq]
    calc
      _ ≤ mu 0 * (F.γ ^ 2 * F.V₀) := mul_le_mul_of_nonneg_right hle hden.le
      _ = _ := by ring
  have hav := average_lower_bound hSt hs.int_St hpt
  exact ((le_div_iff₀ hden).mpr hav).trans (F.cor5_pythagoras hs hbK hbU hbS hP hSt hIn hC).2.2.2.2.1
private theorem rigid_body_pair (t : ℝ)
    (hn : ∀ i, (F.ρp i * vol ((F.geo t).B i)) •
      (F.dVt t i + mulV F.L (F.Vt t i)) = F.Fh t i + (F.contacts t).force i)
    (he : ∀ i, F.dL t i = axialVec (F.Mh t i) + (F.contacts t).torque i)
    (W Om : Fin N → E3) :
    (∑ i, (⟪(F.ρp i * vol ((F.geo t).B i)) •
      (F.dVt t i + mulV F.L (F.Vt t i)) - (F.contacts t).force i, W i⟫ +
      ⟪F.dL t i - (F.contacts t).torque i, Om i⟫)) =
    ∑ i, (⟪F.Fh t i, W i⟫ + frob (F.Mh t i) (rotation (Om i))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hn i, he i, add_sub_cancel_right, add_sub_cancel_right, rotation_frob]
private theorem difference_pair (t : ℝ)
    (hs : IsH1Per (F.geo t).b (F.us t) (F.Gs t))
    (hd : IsH1Per (F.geo t).b (fun x => F.ut t x - F.us t x)
      (fun x => F.Gt t x - F.Gs t x))
    {w : E3 → E3} {G : E3 → M3}
    (hw : IsH1Per (F.geo t).b w G)
    (hz : dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gs t x) G = 0) :
    dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gt t x) G =
      dissipB F.μ (F.geo t).fluid (fun x => F.Gt t x - F.Gs t x) G := by
  have h := dissipB_add_left F.μ (fluid_full_l2 (S := F.geo t) hs F.L)
    (fluid_grad_l2 (S := F.geo t) hd) (fluid_grad_l2 (S := F.geo t) hw)
  rw [split_gradient, hz, zero_add] at h
  exact h
/-- Eq. (2.33) in the periodic cell, at almost every instant: the dissipation of the difference is the largest
value of `F_in(w)²/∫2μ|e(w)|²` over test fields modulo constant translations, on which `F_in` vanishes. -/
theorem cor5_dual : ∀ᵐ t,
    let Fin' := fun (w : E3 → E3) (W Om : Fin N → E3) =>
      -(∫ x in (F.geo t).fluid, F.ρf * ⟪F.dut t x + mulV F.L (F.ut t x), w x⟫)
        - ∑ i, (⟪(F.ρp i * vol ((F.geo t).B i)) • (F.dVt t i + mulV F.L (F.Vt t i))
            - (F.contacts t).force i, W i⟫ + ⟪F.dL t i - (F.contacts t).torque i, Om i⟫)
    (∀ c : E3, Fin' (fun _ => c) (fun _ => c) (fun _ => 0) = 0) ∧
    (∀ w G W Om, (F.geo t).IsRigTest w G W Om →
      Fin' w W Om ^ 2 ≤ F.viscIn t * dissip F.μ (F.geo t).fluid G) ∧
    (F.viscIn t ≠ 0 → IsGreatest {q | ∃ w G W Om, (F.geo t).IsRigTest w G W Om ∧
      0 < dissip F.μ (F.geo t).fluid G ∧ q = Fin' w W Om ^ 2 / dissip F.μ (F.geo t).fluid G}
        (F.viscIn t)) := by
  filter_upwards [F.field, F.stokes, F.momentum, F.newton, F.euler]
    with t hf hs hm hn he
  intro Fin'
  obtain ⟨⟨Vs, oms, hst⟩, hz⟩ := hs
  have hd := difference_rigid hf hst
  change (F.geo t).IsFlow F.μ F.ρf (fun x => F.L + F.Gt t x)
    (fun x => F.dut t x + mulV F.L (F.ut t x)) (F.Fh t) (F.Mh t) at hm
  change ∀ i, (F.ρp i * vol ((F.geo t).B i)) •
    (F.dVt t i + mulV F.L (F.Vt t i)) = F.Fh t i + (F.contacts t).force i at hn
  have hrep : ∀ w G W Om, (F.geo t).IsRigTest w G W Om →
      Fin' w W Om =
        dissipB F.μ (F.geo t).fluid (fun x => F.Gt t x - F.Gs t x) G := by
    intro w G W Om hw
    have h := hm w G W (fun i => rotation (Om i)) hw.1 hw.2.1 (affine_rigid hw)
    have hz' : dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gs t x) G = 0 :=
      hz w G W Om hw
    rw [F.difference_pair t hst.1 hd.1 hw.1 hz'] at h
    dsimp only [Fin']
    rw [F.rigid_body_pair t hn he W Om]
    linarith only [h]
  have hbound : ∀ w G W Om, (F.geo t).IsRigTest w G W Om →
      Fin' w W Om ^ 2 ≤ F.viscIn t * dissip F.μ (F.geo t).fluid G := by
    intro w G W Om hw
    rw [hrep w G W Om hw]
    exact dissipB_sq_le F.μ_pos (fluid_grad_l2 (S := F.geo t) hd.1)
      (fluid_grad_l2 (S := F.geo t) hw.1)
  refine ⟨?_, hbound, ?_⟩
  · intro c
    rw [hrep _ _ _ _ (constant_rigid (F.geo t) c)]
    simp [dissipB, symPart, frob]
  · intro hne
    have hpos : 0 < F.viscIn t :=
      lt_of_le_of_ne (dissip_nonneg F.μ_pos.le _ _) (Ne.symm hne)
    refine ⟨?_, ?_⟩
    · refine ⟨_, _, _, _, hd, hpos, ?_⟩
      rw [hrep _ _ _ _ hd]
      change F.viscIn t = F.viscIn t ^ 2 / F.viscIn t
      field_simp
      <;> ring
    · rintro q ⟨w, G, W, Om, hw, hg, rfl⟩
      exact (div_le_iff₀ hg).mpr (hbound w G W Om hw)
end ShearedCellFlow
/-- Corollary 6, the bound of Hashin and Shtrikman under a rotation-invariant distribution of the periodic geometry.
`F om` are the flows of an ensemble with the probability `Pr`, with the same shear rate, viscosity, cell volume and
volume fraction. At almost every instant the effective Stokes tensors `T om` of the frozen arrangements obey the
published trace bound of Milton and Kohn, and their mean does not change if the strain rate is rotated, as for a
distribution of the geometry that is invariant under rotations. The mean over the ensemble and the average over time
of the Stokes dissipation may be exchanged (`hSt'`). Then the mean effective viscosity is at least `μ_HS(φ)`. -/
theorem cor5_hashin_shtrikman_invariant {Om : Type*} [MeasurableSpace Om] {Pr : Measure Om}
    [IsProbabilityMeasure Pr] {N : ℕ} {ι : Type*} [Fintype ι] (F : Om → ShearedCellFlow N ι) {γ μ V φ : ℝ}
    (hγ : ∀ om, (F om).γ = γ) (_hμ : ∀ om, (F om).μ = μ) (hV : ∀ om, (F om).V₀ = V)
    (_hφ : ∀ om, ((F om).geo 0).phi = φ) (hs : ∀ om, (F om).HasStorage) {C P DSt DIn DC : Om → ℝ}
    (hbK : ∀ om t, |(F om).kinetic t| ≤ C om) (hbU : ∀ om t, |(F om).Ucoll t| ≤ C om)
    (hbS : ∀ om t, |(F om).spin t| ≤ C om) (hP : ∀ om, HasLongTimeAverage (F om).stressTot (P om))
    (hSt : ∀ om, HasLongTimeAverage (F om).viscSt (DSt om))
    (hIn : ∀ om, HasLongTimeAverage (F om).viscIn (DIn om))
    (hC : ∀ om, HasLongTimeAverage (F om).Ddiss (DC om)) (iP : Integrable P Pr) (iSt : Integrable DSt Pr)
    (hSt' : HasLongTimeAverage (fun t => ∫ om, (F om).viscSt t ∂Pr) (∫ om, DSt om ∂Pr))
    (iSt' : ∀ T, IntervalIntegrable (fun t => ∫ om, (F om).viscSt t ∂Pr) volume 0 T)
    (hinv : ∀ᵐ t, ∃ (T : Om → M3 → ℝ) (mu : Om → Fin 5 → ℝ),
      (∀ om, Nonempty (PrincipalViscosities (T om) (mu om)) ∧ MiltonKohnBound (mu om) μ (muHS μ φ) ∧
        (F om).viscSt t = V * T om (symPart (F om).L)) ∧
      (∀ A ∈ TracelessSym, Integrable (fun om => T om A) Pr) ∧
      ∀ Q : M3, Qᵀ * Q = 1 → Q.det = 1 → ∀ A ∈ TracelessSym,
        ∫ om, T om (Q * A * Qᵀ) ∂Pr = ∫ om, T om A ∂Pr) :
    muHS μ φ ≤ ∫ om, P om / γ ∂Pr := by
  obtain ⟨om₀⟩ : Nonempty Om := Pr.nonempty_of_neZero
  have hγp : 0 < γ := hγ om₀ ▸ (F om₀).γ_pos
  have hVp : 0 < V := hV om₀ ▸ (F om₀).V_pos
  have hden : 0 < γ ^ 2 * V := by positivity
  let E : M3 := symPart (F om₀).L
  have hE (om : Om) : symPart (F om).L = E := by
    simp only [E, ShearedCellFlow.L, hγ]
  have hEsq : 2 * frob E E = γ ^ 2 := by
    rw [← hγ om₀]
    exact (F om₀).shear_strain_sq
  have hmem : E ∈ TracelessSym := by
    constructor
    · ext k l
      simp only [E, symPart, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply]
      rw [add_comm]
    · norm_num [E, ShearedCellFlow.L, symPart, outer, basisVec, Function.swap, Matrix.trace, Fin.sum_univ_three]
  have hpt : ∀ᵐ t, muHS μ φ * (γ ^ 2 * V) ≤ ∫ om, (F om).viscSt t ∂Pr := by
    filter_upwards [hinv] with t ht
    obtain ⟨T, mu, hT, hi, hr⟩ := ht
    have h := ensemble_floor (fun om => (hT om).1.some) hi hr (fun om => (hT om).2.1) hmem
    have he : ∫ om, (F om).viscSt t ∂Pr = V * ∫ om, T om E ∂Pr := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun om => ?_)
      change (F om).viscSt t = V * T om E
      rw [(hT om).2.2, hE]
    rw [he]
    rw [hEsq] at h
    calc
      _ = V * (γ ^ 2 * muHS μ φ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hVp.le
  have hav := ShearedCellFlow.average_lower_bound hSt' iSt' hpt
  have hle (om : Om) : DSt om / (γ ^ 2 * V) ≤ P om / γ := by
    have h := ((F om).cor5_pythagoras (hs om) (hbK om) (hbU om) (hbS om) (hP om) (hSt om) (hIn om) (hC om)).2.2.2.2.1
    rwa [hγ, hV] at h
  calc
    muHS μ φ ≤ (∫ om, DSt om ∂Pr) / (γ ^ 2 * V) := (le_div_iff₀ hden).mpr hav
    _ = ∫ om, DSt om / (γ ^ 2 * V) ∂Pr := (integral_div _ _).symm
    _ ≤ _ := integral_mono (iSt.div_const _) (iP.div_const _) hle
end SuspensionViscosity