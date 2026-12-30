-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.Thm2Lens
public import SuspensionViscosity.Paper.Thm2LensForce
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Fields
public import SuspensionViscosity.Proofs.BallGauss
public import SuspensionViscosity.Proofs.RadialApprox

/-!
# The work of the stress field of one gap on an admissible flow
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Network

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Network N ι)

abbrev UnitSphere := Metric.sphere (0 : E3) 1

abbrev sphereMeasure : Measure UnitSphere :=
  (volume : Measure E3).toSphere

def spherePoint (c : E3) (a : ℝ) (ν : UnitSphere) : E3 :=
  c + a • (ν : E3)

def capLoad (c : E3) (a : ℝ) (D : Set E3) (T : E3 → M3)
    (ν : UnitSphere) : E3 :=
  mulV (D.indicator T (spherePoint c a ν)) (ν : E3)

def surfaceWork (a : ℝ) (t v : UnitSphere → E3) : ℝ :=
  a ^ 2 * ∫ ν, ⟪t ν, v ν⟫ ∂sphereMeasure

def boundaryValue (E : M3) (c : E3) (a : ℝ) (v : E3 → E3)
    (ν : UnitSphere) : E3 :=
  mulV E (spherePoint c a ν) + v (ν : E3)

lemma inner_coordinates (u v : E3) :
    ⟪u, v⟫ = ∑ k, u k * v k := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]

lemma cross_inner (t w r : E3) :
    ⟪t, cross3 w r⟫ = ⟪cross3 r t, w⟫ := by
  rw [inner_coordinates, inner_coordinates]
  simp [cross3, Fin.sum_univ_succ]
  <;> ring

lemma cross_zero_right (r : E3) : cross3 r 0 = 0 := by
  ext k
  fin_cases k <;> simp [cross3]

lemma mulV_zero_matrix (v : E3) : mulV 0 v = 0 := by
  ext k
  simp [mulV]

lemma mulV_add_vector (A : M3) (u v : E3) :
    mulV A (u + v) = mulV A u + mulV A v := by
  ext k
  simp [mulV, mul_add, Finset.sum_add_distrib]

lemma frob_sym_right (A B : M3) (hA : Aᵀ = A) :
    frob A (symPart B) = frob A B := by
  have ht : (∑ i, ∑ j, A i j * B j i) = frob A B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : A j i = A i j := by
      exact congrArg (fun M : M3 => M i j) hA
    rw [hij]
  calc
    frob A (symPart B) =
        (1 / 2 : ℝ) * (frob A B + ∑ i, ∑ j, A i j * B j i) := by
      simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = frob A B := by rw [ht]; ring

lemma ci_eq (e : ι) : (K.gap e).ci = K.c (K.src e) := by
  change K.c (K.src e) + (K.a (K.src e) + (K.gap e).h / 2) • K.dir e -
    ((K.gap e).h / 2 + K.a (K.src e)) • K.dir e = _
  rw [add_comm ((K.gap e).h / 2), add_sub_cancel_right]

lemma cj_eq (e : ι) :
    (K.gap e).cj = K.c (K.tgt e) + latticeVec K.b (K.m e) := by
  have hs : K.a (K.src e) + (K.gap e).h / 2 +
      ((K.gap e).h / 2 + K.a (K.tgt e)) = ‖K.branch e‖ := by
    change K.a (K.src e) +
      (‖K.branch e‖ - (K.a (K.src e) + K.a (K.tgt e))) / 2 +
      ((‖K.branch e‖ - (K.a (K.src e) + K.a (K.tgt e))) / 2 +
        K.a (K.tgt e)) = _
    ring
  change K.c (K.src e) + (K.a (K.src e) + (K.gap e).h / 2) • K.dir e +
    ((K.gap e).h / 2 + K.a (K.tgt e)) • K.dir e = _
  rw [add_assoc, ← add_smul, hs, dir, smul_inv_smul₀ (K.branch_pos e).ne']
  unfold branch
  abel

lemma base_value (e : ι) (E : M3) (tr : Fin N → E3 → E3)
    (Vel om : Fin N → E3) (ν : UnitSphere) :
    boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e)) ν =
      Vel (K.src e) + cross3 (om (K.src e)) ((K.gap e).ai • (ν : E3)) +
        K.slipVel E tr Vel om (K.src e) (ν : E3) := by
  unfold boundaryValue spherePoint SphereCell.slipVel
  rw [K.ci_eq]
  change mulV E (K.c (K.src e) + K.a (K.src e) • (ν : E3)) +
      tr (K.src e) (ν : E3) =
    Vel (K.src e) + cross3 (om (K.src e)) (K.a (K.src e) • (ν : E3)) +
      (mulV E (K.c (K.src e) + K.a (K.src e) • (ν : E3)) +
        tr (K.src e) (ν : E3) - Vel (K.src e) -
          cross3 (om (K.src e)) (K.a (K.src e) • (ν : E3)))
  abel

lemma image_value (e : ι) (E : M3) (tr : Fin N → E3 → E3)
    (Vel om : Fin N → E3) (ν : UnitSphere) :
    boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)) ν =
      (Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e))) +
        cross3 (om (K.tgt e)) ((K.gap e).aj • (ν : E3)) +
          K.slipVel E tr Vel om (K.tgt e) (ν : E3) := by
  unfold boundaryValue spherePoint SphereCell.slipVel
  rw [K.cj_eq]
  have hp : K.c (K.tgt e) + latticeVec K.b (K.m e) +
      (K.gap e).aj • (ν : E3) =
      (K.c (K.tgt e) + K.a (K.tgt e) • (ν : E3)) +
        latticeVec K.b (K.m e) := by
    change K.c (K.tgt e) + latticeVec K.b (K.m e) +
      K.a (K.tgt e) • (ν : E3) = _
    abel
  rw [hp, mulV_add_vector]
  change mulV E (K.c (K.tgt e) + K.a (K.tgt e) • (ν : E3)) +
      mulV E (latticeVec K.b (K.m e)) + tr (K.tgt e) (ν : E3) =
    (Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e))) +
      cross3 (om (K.tgt e)) (K.a (K.tgt e) • (ν : E3)) +
      (mulV E (K.c (K.tgt e) + K.a (K.tgt e) • (ν : E3)) +
        tr (K.tgt e) (ν : E3) - Vel (K.tgt e) -
          cross3 (om (K.tgt e)) (K.a (K.tgt e) • (ν : E3)))
  abel

lemma sphere_eval (c : E3) (a : ℝ) (ha : 0 < a) (D : Set E3)
    (T : E3 → M3) (F : E3 → E3 → E3 → ℝ)
    (hF : ∀ r ν, F r ν 0 = 0) :
    sphereInt c a (D.indicator fun x =>
      F (x - c) (a⁻¹ • (x - c)) (mulV (T x) (a⁻¹ • (x - c)))) =
      a ^ 2 * ∫ ν : UnitSphere,
        F (a • (ν : E3)) (ν : E3) (capLoad c a D T ν) ∂sphereMeasure := by
  unfold sphereInt
  congr 1
  apply integral_congr_ae
  filter_upwards with ν
  have hn : a⁻¹ • (c + a • (ν : E3) - c) = (ν : E3) := by
    rw [add_sub_cancel_left, inv_smul_smul₀ ha.ne']
  by_cases hx : c + a • (ν : E3) ∈ D
  · simp only [capLoad, spherePoint, Set.indicator_of_mem hx, hn,
      add_sub_cancel_left, inv_smul_smul₀ ha.ne']
  · simp only [capLoad, spherePoint, Set.indicator_of_notMem hx,
      mulV_zero_matrix, hF]

lemma sphere_slip_work (c : E3) (a : ℝ) (ha : 0 < a) (D : Set E3)
    (T : E3 → M3) (s : E3 → E3) :
    sphereInt c a (D.indicator fun x =>
      ⟪mulV (T x) (a⁻¹ • (x - c)), s (a⁻¹ • (x - c))⟫) =
      surfaceWork a (capLoad c a D T) (fun ν => s (ν : E3)) := by
  exact sphere_eval c a ha D T (fun _ ν t => ⟪t, s ν⟫)
    (by intro r ν; simp)

lemma sphere_force (c : E3) (a : ℝ) (ha : 0 < a) (D : Set E3)
    (T : E3 → M3) (k : Fin 3) :
    sphereInt c a (D.indicator fun x =>
      mulV (T x) (a⁻¹ • (x - c)) k) =
      a ^ 2 * ∫ ν, capLoad c a D T ν k ∂sphereMeasure := by
  exact sphere_eval c a ha D T (fun _ _ t => t k)
    (by intro r ν; simp)

lemma sphere_torque (c : E3) (a : ℝ) (ha : 0 < a) (D : Set E3)
    (T : E3 → M3) (k : Fin 3) :
    sphereInt c a (D.indicator fun x =>
      cross3 (x - c) (mulV (T x) (a⁻¹ • (x - c))) k) =
      a ^ 2 * ∫ ν : UnitSphere,
        cross3 (a • (ν : E3)) (capLoad c a D T ν) k ∂sphereMeasure := by
  exact sphere_eval c a ha D T (fun r _ t => cross3 r t k)
    (by intro r ν; simp [cross_zero_right])

def SurfaceRegular (a : ℝ) (t : UnitSphere → E3) : Prop :=
  (∀ k, Integrable (fun ν => t ν k) sphereMeasure) ∧
  (∀ k, Integrable (fun ν : UnitSphere =>
    cross3 (a • (ν : E3)) (t ν) k) sphereMeasure)

lemma integrate_dot_constant (a : ℝ) (t : UnitSphere → E3)
    (ht : ∀ k, Integrable (fun ν => t ν k) sphereMeasure)
    (w : E3) :
    Integrable (fun ν => ⟪t ν, w⟫) sphereMeasure ∧
    surfaceWork a t (fun _ => w) =
      ∑ k, (a ^ 2 * ∫ ν, t ν k ∂sphereMeasure) * w k := by
  have hi : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun ν => t ν k * w k) sphereMeasure := by
    intro k _
    exact (ht k).mul_const _
  constructor
  · simp only [inner_coordinates]
    exact integrable_finsetSum _ hi
  · unfold surfaceWork
    simp only [inner_coordinates]
    rw [integral_finsetSum _ hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const]
    ring

lemma surface_rigid_work (a : ℝ) (t v s : UnitSphere → E3)
    (V w n : E3) (F : ℝ)
    (ht : SurfaceRegular a t)
    (hv : Integrable (fun ν => ⟪t ν, v ν⟫) sphereMeasure)
    (hval : ∀ ν : UnitSphere, v ν = V + cross3 w (a • (ν : E3)) + s ν)
    (hf : ∀ k, a ^ 2 * (∫ ν, t ν k ∂sphereMeasure) = F * n k)
    (hm : ∀ k, a ^ 2 * (∫ ν : UnitSphere,
        cross3 (a • (ν : E3)) (t ν) k ∂sphereMeasure) = 0) :
    surfaceWork a t v = F * ⟪n, V⟫ + surfaceWork a t s := by
  let m : UnitSphere → E3 := fun ν => cross3 (a • (ν : E3)) (t ν)
  have hV := integrate_dot_constant a t ht.1 V
  have hw := integrate_dot_constant a m ht.2 w
  have htrans : surfaceWork a t (fun _ => V) = F * ⟪n, V⟫ := by
    rw [hV.2, inner_coordinates, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf]
    ring
  have hrot : surfaceWork a m (fun _ => w) = 0 := by
    rw [hw.2]
    apply Finset.sum_eq_zero
    intro k _
    change (a ^ 2 * ∫ ν : UnitSphere,
      cross3 (a • (ν : E3)) (t ν) k ∂sphereMeasure) * w k = 0
    rw [hm, zero_mul]
  have hpoint : (fun ν => ⟪t ν, s ν⟫) =
      (fun ν => ⟪t ν, v ν⟫ - (⟪t ν, V⟫ + ⟪m ν, w⟫)) := by
    funext ν
    rw [hval, inner_add_right, inner_add_right, cross_inner]
    dsimp [m]
    ring
  have hs : surfaceWork a t s =
      surfaceWork a t v -
        (surfaceWork a t (fun _ => V) + surfaceWork a m (fun _ => w)) := by
    unfold surfaceWork
    have hi : Integrable (fun ν => ⟪t ν, V⟫ + ⟪m ν, w⟫) sphereMeasure :=
      hV.1.add hw.1
    rw [hpoint, integral_sub hv hi, integral_add hV.1 hw.1]
    ring
  rw [htrans, hrot] at hs
  linarith

lemma first_cap_work (e : ι) (q : (K.gap e).Profile)
    (E : M3) (tr : Fin N → E3 → E3) (Vel om : Fin N → E3)
    (ht : SurfaceRegular (K.gap e).ai
      (capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress))
    (hv : Integrable (fun ν =>
      ⟪capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress ν,
        boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e)) ν⟫)
      sphereMeasure) :
    surfaceWork (K.gap e).ai
      (capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress)
      (boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e))) =
      -q.force * ⟪K.dir e, Vel (K.src e)⟫ +
      sphereInt (K.gap e).ci (K.gap e).ai ((K.gap e).capi.indicator fun x =>
        ⟪mulV (q.stress x) ((K.gap e).ai⁻¹ • (x - (K.gap e).ci)),
          K.slipVel E tr Vel om (K.src e) ((K.gap e).ai⁻¹ • (x - (K.gap e).ci))⟫) := by
  rw [sphere_slip_work _ _ (K.gap e).ai_pos]
  refine surface_rigid_work _ _ _ _ _ (om (K.src e)) _ _ ht hv
    (K.base_value e E tr Vel om) ?_ ?_
  · intro k
    rw [← sphere_force _ _ (K.gap e).ai_pos]
    exact (thm2_i_force q k).1
  · intro k
    rw [← sphere_torque _ _ (K.gap e).ai_pos]
    exact (thm2_i_torque q k).1

lemma second_cap_work (e : ι) (q : (K.gap e).Profile)
    (E : M3) (tr : Fin N → E3 → E3) (Vel om : Fin N → E3)
    (ht : SurfaceRegular (K.gap e).aj
      (capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress))
    (hv : Integrable (fun ν =>
      ⟪capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress ν,
        boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)) ν⟫)
      sphereMeasure) :
    surfaceWork (K.gap e).aj
      (capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress)
      (boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e))) =
      q.force * ⟪K.dir e, Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e))⟫ +
      sphereInt (K.gap e).cj (K.gap e).aj ((K.gap e).capj.indicator fun x =>
        ⟪mulV (q.stress x) ((K.gap e).aj⁻¹ • (x - (K.gap e).cj)),
          K.slipVel E tr Vel om (K.tgt e) ((K.gap e).aj⁻¹ • (x - (K.gap e).cj))⟫) := by
  rw [sphere_slip_work _ _ (K.gap e).aj_pos]
  refine surface_rigid_work _ _ _ _ _ (om (K.tgt e)) _ _ ht hv
    (K.image_value e E tr Vel om) ?_ ?_
  · intro k
    rw [← sphere_force _ _ (K.gap e).aj_pos]
    exact (thm2_i_force q k).2
  · intro k
    rw [← sphere_torque _ _ (K.gap e).aj_pos]
    exact (thm2_i_torque q k).2

-- A smooth stress supported near the chosen gap.
structure LensTest (e : ι) (T : E3 → M3) : Prop where
  smooth : ∀ k j, ContDiff ℝ ∞ (fun x => T x k j)
  compact : ∀ k j, HasCompactSupport (fun x => T x k j)
  div : ∀ x ∈ K.solidᶜ, ∀ k,
    ∑ j, fderiv ℝ (fun y => T y k j) x (basisVec j) = 0
  outside : ∀ x ∈ K.solidᶜ, x ∉ (K.gap e).lens → T x = 0
  other : ∀ (i : Fin N) (m : Fin 3 → ℤ),
    ¬ (i = K.src e ∧ m = 0) → ¬ (i = K.tgt e ∧ m = K.m e) →
    ∀ ν : UnitSphere, T (K.c i + latticeVec K.b m + K.a i • (ν : E3)) = 0

def testLoad (c : E3) (a : ℝ) (T : E3 → M3) (ν : UnitSphere) : E3 :=
  mulV (T (spherePoint c a ν)) (ν : E3)

def testEntry (u : E3 → E3) (G T : E3 → M3) (k j : Fin 3) (x : E3) : ℝ :=
  u x k * fderiv ℝ (fun y => T y k j) x (basisVec j) + G x k j * T x k j

lemma sum_two_sites (e : ι)
    (F : Fin N → (Fin 3 → ℤ) → ℝ)
    (hoff : ∀ i m, ¬ (i = K.src e ∧ m = 0) →
      ¬ (i = K.tgt e ∧ m = K.m e) → F i m = 0) :
    (∑ i, ∑' m, F i m) = F (K.src e) 0 + F (K.tgt e) (K.m e) := by
  classical
  have hne : ¬ (K.src e = K.tgt e ∧ (0 : Fin 3 → ℤ) = K.m e) := by
    rintro ⟨he, hm⟩
    rcases K.proper e with h | h
    · exact h he
    · exact h hm.symm
  let A := F (K.src e) 0
  let B := F (K.tgt e) (K.m e)
  have hpoint (i : Fin N) (m : Fin 3 → ℤ) :
      F i m =
        (if (0 : Fin 3 → ℤ) = m then (if K.src e = i then A else 0) else 0) +
        (if K.m e = m then (if K.tgt e = i then B else 0) else 0) := by
    by_cases h₁ : i = K.src e ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := h₁
      by_cases hm : K.m e = 0
      · have hi : K.tgt e ≠ K.src e :=
          fun hi => hne ⟨hi.symm, hm.symm⟩
        simp [hm, hi, A]
      · simp [hm, A]
    · by_cases h₂ : i = K.tgt e ∧ m = K.m e
      · obtain ⟨rfl, rfl⟩ := h₂
        by_cases hm : (0 : Fin 3 → ℤ) = K.m e
        · have hi : K.src e ≠ K.tgt e := fun hi => hne ⟨hi, hm⟩
          simp [hm, hi, B]
        · simp [hm, B]
      · rw [hoff i m h₁ h₂]
        by_cases hm : (0 : Fin 3 → ℤ) = m
        · have hi : K.src e ≠ i := fun hi => h₁ ⟨hi.symm, hm.symm⟩
          by_cases hm' : K.m e = m
          · have hi' : K.tgt e ≠ i := fun hi' => h₂ ⟨hi'.symm, hm'.symm⟩
            simp [hi, hi']
          · simp [hi, hm']
        · by_cases hm' : K.m e = m
          · have hi' : K.tgt e ≠ i := fun hi' => h₂ ⟨hi'.symm, hm'.symm⟩
            simp [hm, hi']
          · simp [hm, hm']
  have hsum (i : Fin N) :
      (∑' m, F i m) =
        (if K.src e = i then A else 0) + (if K.tgt e = i then B else 0) := by
    rw [tsum_eq_sum (s := {0, K.m e})]
    · calc
        _ = ∑ m ∈ ({0, K.m e} : Finset (Fin 3 → ℤ)),
            ((if (0 : Fin 3 → ℤ) = m then (if K.src e = i then A else 0) else 0) +
            (if K.m e = m then (if K.tgt e = i then B else 0) else 0)) :=
              Finset.sum_congr rfl fun m _ => hpoint i m
        _ = _ := by simp [Finset.sum_add_distrib]
    · intro m hm
      have hm' : m ≠ 0 ∧ m ≠ K.m e := by simpa using hm
      exact hoff i m (fun h => hm'.1 h.2) (fun h => hm'.2 h.2)
  simp_rw [hsum]
  simp [Finset.sum_add_distrib, A, B]

lemma periodic_green_entry (e : ι) {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr)
    (T : E3 → M3) (hT : K.LensTest e T) (k j : Fin 3) :
    (∫ x in K.solidᶜ, testEntry ut Gt T k j x) =
      -((K.gap e).ai ^ 2 * (∫ ν : UnitSphere,
          T (spherePoint (K.gap e).ci (K.gap e).ai ν) k j * (ν : E3) j *
            tr (K.src e) (ν : E3) k ∂sphereMeasure) +
        (K.gap e).aj ^ 2 * (∫ ν : UnitSphere,
          T (spherePoint (K.gap e).cj (K.gap e).aj ν) k j * (ν : E3) j *
            tr (K.tgt e) (ν : E3) k ∂sphereMeasure)) := by
  let F : Fin N → (Fin 3 → ℤ) → ℝ := fun i m =>
    K.a i ^ 2 * unitInt (fun ν =>
      T (K.c i + latticeVec K.b m + K.a i • ν) k j * ν j * tr i ν k)
  have hoff : ∀ i m, ¬ (i = K.src e ∧ m = 0) →
      ¬ (i = K.tgt e ∧ m = K.m e) → F i m = 0 := by
    intro i m hi hj
    unfold F unitInt
    have hz : (fun ν : UnitSphere =>
        T (K.c i + latticeVec K.b m + K.a i • (ν : E3)) k j *
          (ν : E3) j * tr i (ν : E3) k) = fun _ => (0 : ℝ) := by
      funext ν
      rw [hT.other i m hi hj ν]
      simp
    rw [hz, integral_zero, mul_zero]
  have hg := h.green (fun x => T x k j) (hT.smooth k j) (hT.compact k j) k j
  change (∫ x in K.solidᶜ, testEntry ut Gt T k j x) =
    -(∑ i, ∑' m, F i m) at hg
  rw [K.sum_two_sites e F hoff] at hg
  rw [K.ci_eq, K.cj_eq]
  have hzero : latticeVec K.b 0 = 0 := by simp [latticeVec]
  simpa only [F, unitInt, spherePoint, sphereMeasure, hzero, add_zero,
    Network.gap] using hg

lemma lattice_sub (m n : Fin 3 → ℤ) :
    latticeVec K.b (m - n) = latticeVec K.b m - latticeVec K.b n := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]

lemma continuous_mulV_entry (E : M3) (k : Fin 3) :
    Continuous (fun x : E3 => mulV E x k) := by
  change Continuous (fun x : E3 => ∑ j, E k j * x j)
  fun_prop

lemma compact_product {μ : Measure E3} (f g : E3 → ℝ)
    (hf : ∀ C : Set E3, IsCompact C → IntegrableOn f C μ)
    (hg : Continuous g) (C : Set E3) (hc : IsCompact C)
    (hz : ∀ x ∉ C, g x = 0) :
    Integrable (fun x => f x * g x) μ := by
  have hi : Integrable (C.indicator f) μ :=
    (integrable_indicator_iff hc.measurableSet).2 (hf C hc)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have he : (fun x => f x * g x) = (fun x => C.indicator f x * g x) := by
    funext x
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx]
    · rw [hz x hx, mul_zero, mul_zero]
  rw [he]
  refine (hi.norm.mul_const M).mono'
    (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  by_cases hx : x ∈ C
  · exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
  · simp [Set.indicator_of_notMem hx]

lemma entry_products {μ : Measure E3} (u G φ : E3 → ℝ)
    (hu : ∀ C : Set E3, IsCompact C → IntegrableOn u C μ)
    (hG : ∀ C : Set E3, IsCompact C → IntegrableOn G C μ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 3) :
    Integrable (fun x => u x * fderiv ℝ φ x (basisVec j)) μ ∧
    Integrable (fun x => G x * φ x) μ := by
  have hC : IsCompact (tsupport φ) := hc
  have hz (x : E3) (hx : x ∉ tsupport φ) :
      φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have hx' : x ∈ (tsupport φ)ᶜ := hx
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx'] with y hy
    by_contra hne
    exact hy (subset_closure (show y ∈ Function.support φ from hne))
  constructor
  · refine compact_product u _ hu
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      _ hC ?_
    intro x hx
    rw [(hz x hx).fderiv_eq]
    simp
  · exact compact_product G φ hG hφ.continuous _ hC
      (fun x hx => (hz x hx).eq_of_nhds)

def imageBall (i : Fin N) (m : Fin 3 → ℤ) : Set E3 :=
  Metric.closedBall (K.c i + latticeVec K.b m) (K.a i)

lemma imageBall_disjoint (i j : Fin N) (m n : Fin 3 → ℤ)
    (hne : i ≠ j ∨ m ≠ n) :
    Disjoint (K.imageBall i m) (K.imageBall j n) := by
  have hd := K.disjoint i j (n - m)
    (hne.imp_right fun h => sub_ne_zero.mpr h.symm)
  rw [K.lattice_sub] at hd
  apply Set.disjoint_left.mpr
  intro x hi hj
  change x ∈ Metric.closedBall _ _ at hi hj
  rw [Metric.mem_closedBall, dist_eq_norm] at hi hj
  have he : K.c j + (latticeVec K.b n - latticeVec K.b m) - K.c i =
      (x - (K.c i + latticeVec K.b m)) -
        (x - (K.c j + latticeVec K.b n)) := by abel
  rw [he] at hd
  exact (not_le_of_gt hd) ((norm_sub_le _ _).trans (add_le_add hi hj))

lemma integral_disjoint_union {α : Type} [Countable α]
    (D : α → Set E3) (hm : ∀ i, MeasurableSet (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (f : E3 → ℝ) (hf : Integrable f volume) :
    (∫ x in ⋃ i, D i, f x) = ∑' i, ∫ x in D i, f x := by
  apply integral_iUnion
  all_goals first | exact hm | exact hd | exact hf.integrableOn

lemma integral_all_balls (f : E3 → ℝ) (hf : Integrable f volume) :
    (∫ x in K.solid, f x) =
      ∑ i, ∑' m : Fin 3 → ℤ, ∫ x in K.imageBall i m, f x := by
  have hm (i : Fin N) (m : Fin 3 → ℤ) : MeasurableSet (K.imageBall i m) :=
    measurableSet_closedBall
  have hd : Pairwise fun i j =>
      Disjoint (⋃ m, K.imageBall i m) (⋃ n, K.imageBall j n) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (K.imageBall_disjoint i j m n (.inl hij)) hm' hn'
  change (∫ x in ⋃ i, ⋃ m, K.imageBall i m, f x) = _
  rw [integral_disjoint_union _ (fun i => MeasurableSet.iUnion (hm i)) hd f hf,
    tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_disjoint_union _ (hm i)
    (fun m n hmn => K.imageBall_disjoint i i m n (.inr hmn)) f hf

lemma partial_on_ball (c : E3) (a : ℝ) (ha : 0 < a)
    (f : E3 → ℝ) (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    (∫ x in Metric.closedBall c a, fderiv ℝ f x (basisVec j)) =
      a ^ 2 * ∫ ν : UnitSphere,
        f (spherePoint c a ν) * (ν : E3) j ∂sphereMeasure :=
  ball_gauss (hf.of_le (by simp)) j c ha

lemma line_derivative_entry (f : E3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (x v : E3) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  exact ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)

lemma mulV_basis_derivative (E : M3) (x : E3) (k j : Fin 3) :
    HasDerivAt (fun t : ℝ => mulV E (x + t • basisVec j) k) (E k j) 0 := by
  have he : (fun t : ℝ => mulV E (x + t • basisVec j) k) =
      fun t => mulV E x k + t * E k j := by
    funext t
    rw [mulV_add_vector]
    simp [mulV, basisVec, mul_ite,
      eq_comm, mul_comm]
  rw [he]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (E k j)).const_add
    (mulV E x k))

-- Integration by parts on one ball.
lemma affine_ball_entry (c : E3) (a : ℝ) (ha : 0 < a)
    (E : M3) (T : E3 → M3) (k j : Fin 3)
    (ht : ContDiff ℝ ∞ (fun x => T x k j)) :
    (∫ x in Metric.closedBall c a,
      testEntry (mulV E) (fun _ => E) T k j x) =
      a ^ 2 * ∫ ν : UnitSphere,
        T (spherePoint c a ν) k j * (ν : E3) j *
          mulV E (spherePoint c a ν) k ∂sphereMeasure := by
  let f : E3 → ℝ := fun x => mulV E x k * T x k j
  have hm : ContDiff ℝ ∞ (fun x => mulV E x k) := by
    change ContDiff ℝ ∞ (fun x : E3 => ∑ l, E k l * x l)
    fun_prop
  have hf : ContDiff ℝ ∞ f := hm.mul ht
  have he (x : E3) : testEntry (mulV E) (fun _ => E) T k j x =
      fderiv ℝ f x (basisVec j) := by
    have hd := (line_derivative_entry f hf x (basisVec j)).unique
      ((mulV_basis_derivative E x k j).mul
        (line_derivative_entry _ ht x (basisVec j)))
    rw [hd]
    simp only [testEntry, zero_smul, add_zero]
    ring
  simp_rw [he]
  rw [partial_on_ball c a ha f hf j]
  congr 1
  apply integral_congr_ae
  filter_upwards with ν
  unfold f
  ring

-- The affine part of Green's formula on the exterior of the balls.
lemma affine_green_entry (e : ι) (E : M3) (T : E3 → M3)
    (hT : K.LensTest e T) (k j : Fin 3) :
    (∫ x in K.solidᶜ, testEntry (mulV E) (fun _ => E) T k j x) =
      -((K.gap e).ai ^ 2 * (∫ ν : UnitSphere,
          T (spherePoint (K.gap e).ci (K.gap e).ai ν) k j * (ν : E3) j *
            mulV E (spherePoint (K.gap e).ci (K.gap e).ai ν) k ∂sphereMeasure) +
        (K.gap e).aj ^ 2 * (∫ ν : UnitSphere,
          T (spherePoint (K.gap e).cj (K.gap e).aj ν) k j * (ν : E3) j *
            mulV E (spherePoint (K.gap e).cj (K.gap e).aj ν) k ∂sphereMeasure)) := by
  let f := testEntry (mulV E) (fun _ => E) T k j
  obtain ⟨hu, hg⟩ := entry_products (μ := volume)
    (fun x => mulV E x k) (fun _ => E k j) (fun x => T x k j)
    (fun C hc => (continuous_mulV_entry E k).continuousOn.integrableOn_compact hc)
    (fun C hc => continuous_const.continuousOn.integrableOn_compact hc)
    (hT.smooth k j) (hT.compact k j) j
  have hf : Integrable f volume := hu.add hg
  have hz : (∫ x, f x) = 0 := by
    have hw := (isWeakGrad_affine 0 E).parts (fun x => T x k j)
      (hT.smooth k j) (hT.compact k j) k j
    simp only [zero_add] at hw
    unfold f testEntry
    rw [integral_add hu hg, hw, neg_add_cancel]
  let F : Fin N → (Fin 3 → ℤ) → ℝ := fun i m =>
    ∫ x in K.imageBall i m, f x
  have hball (i : Fin N) (m : Fin 3 → ℤ) :
      F i m = K.a i ^ 2 * ∫ ν : UnitSphere,
        T (spherePoint (K.c i + latticeVec K.b m) (K.a i) ν) k j *
          (ν : E3) j *
            mulV E (spherePoint (K.c i + latticeVec K.b m) (K.a i) ν) k
              ∂sphereMeasure :=
    affine_ball_entry _ _ (K.a_pos i) E T k j (hT.smooth k j)
  have hoff : ∀ i m, ¬ (i = K.src e ∧ m = 0) →
      ¬ (i = K.tgt e ∧ m = K.m e) → F i m = 0 := by
    intro i m hi hj
    rw [hball]
    have he : (fun ν : UnitSphere =>
        T (spherePoint (K.c i + latticeVec K.b m) (K.a i) ν) k j *
          (ν : E3) j *
            mulV E (spherePoint (K.c i + latticeVec K.b m) (K.a i) ν) k) =
        fun _ => (0 : ℝ) := by
      funext ν
      unfold spherePoint
      rw [hT.other i m hi hj ν]
      simp
    rw [he, integral_zero, mul_zero]
  have hs : (∫ x in K.solid, f x) = ∑ i, ∑' m, F i m :=
    K.integral_all_balls f hf
  rw [K.sum_two_sites e F hoff, hball, hball] at hs
  have hc := integral_add_compl K.measurableSet_solid hf
  rw [hz] at hc
  have he : (∫ x in K.solidᶜ, f x) = -(∫ x in K.solid, f x) := by
    linarith
  rw [hs] at he
  rw [K.ci_eq, K.cj_eq]
  have hzero : latticeVec K.b 0 = 0 := by simp [latticeVec]
  simpa only [f, hzero, add_zero, Network.gap] using he

lemma test_sum_pointwise (e : ι) (T : E3 → M3) (hT : K.LensTest e T)
    (u : E3 → E3) (G : E3 → M3) (x : E3) (hx : x ∈ K.solidᶜ) :
    (∑ k, ∑ j, testEntry u G T k j x) =
      (K.gap e).lens.indicator (fun y => frob (T y) (G y)) x := by
  have heq : (∑ k, ∑ j, testEntry u G T k j x) = frob (T x) (G x) := by
    unfold testEntry frob
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hT.div x hx k, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [heq]
  by_cases hl : x ∈ (K.gap e).lens
  · rw [Set.indicator_of_mem hl]
  · rw [Set.indicator_of_notMem hl, hT.outside x hx hl]
    simp [frob]

lemma smooth_volume_sum (hd : K.LensesDisjoint) (e : ι)
    (q : (K.gap e).Profile) (T : E3 → M3) (hT : K.LensTest e T)
    (u : E3 → E3) (G : E3 → M3)
    (hi : ∀ k j, IntegrableOn (testEntry u G T k j) K.solidᶜ volume) :
    (∑ k, ∑ j, ∫ x in K.solidᶜ, testEntry u G T k j x) =
      ∫ x in (K.gap e).lens, frob (T x) (G x) := by
  have hm := (thm2_i_regular q).2.2.1
  have hs : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => ∑ j, testEntry u G T k j x)
        (volume.restrict K.solidᶜ) := by
    intro k _
    exact integrable_finsetSum _ (fun j _ => hi k j)
  calc
    _ = ∑ k, ∫ x in K.solidᶜ, ∑ j, testEntry u G T k j x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (integral_finsetSum _ (fun j _ => hi k j)).symm
    _ = ∫ x in K.solidᶜ, ∑ k, ∑ j, testEntry u G T k j x :=
      (integral_finsetSum _ hs).symm
    _ = ∫ x in K.solidᶜ,
        (K.gap e).lens.indicator (fun y => frob (T y) (G y)) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem K.measurableSet_solid.compl] with x hx
      exact K.test_sum_pointwise e T hT u G x hx
    _ = _ := by
      rw [integral_indicator hm, Measure.restrict_restrict hm,
        Set.inter_eq_self_of_subset_left (hd.1 e)]

def SurfaceProducts (c : E3) (a : ℝ) (T : E3 → M3)
    (v : UnitSphere → E3) : Prop :=
  ∀ k j, Integrable (fun ν : UnitSphere =>
    T (spherePoint c a ν) k j * (ν : E3) j * v ν k) sphereMeasure

lemma smooth_surface_sum (c : E3) (a : ℝ) (T : E3 → M3)
    (v : UnitSphere → E3) (hi : SurfaceProducts c a T v) :
    (∑ k, ∑ j, a ^ 2 * ∫ ν : UnitSphere,
      T (spherePoint c a ν) k j * (ν : E3) j * v ν k ∂sphereMeasure) =
      surfaceWork a (testLoad c a T) v := by
  have hs : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun ν : UnitSphere =>
        ∑ j, T (spherePoint c a ν) k j * (ν : E3) j * v ν k)
          sphereMeasure := by
    intro k _
    exact integrable_finsetSum _ (fun j _ => hi k j)
  have hp (ν : UnitSphere) : ⟪testLoad c a T ν, v ν⟫ =
      ∑ k, ∑ j, T (spherePoint c a ν) k j * (ν : E3) j * v ν k := by
    rw [inner_coordinates]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∑ j, T (spherePoint c a ν) k j * (ν : E3) j) * v ν k = _
    rw [Finset.sum_mul]
  unfold surfaceWork
  simp_rw [hp]
  rw [integral_finsetSum _ hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi k j), Finset.mul_sum]

lemma surface_sum_add (c : E3) (a : ℝ) (T : E3 → M3)
    (v w : UnitSphere → E3) (hv : SurfaceProducts c a T v)
    (hw : SurfaceProducts c a T w) :
    surfaceWork a (testLoad c a T) (fun ν => v ν + w ν) =
      surfaceWork a (testLoad c a T) v + surfaceWork a (testLoad c a T) w := by
  have hi (u : UnitSphere → E3) (hu : SurfaceProducts c a T u) :
      Integrable (fun ν => ⟪testLoad c a T ν, u ν⟫) sphereMeasure := by
    have hp : (fun ν => ⟪testLoad c a T ν, u ν⟫) =
        (fun ν : UnitSphere =>
          ∑ k, ∑ j, T (spherePoint c a ν) k j * (ν : E3) j * u ν k) := by
      funext ν
      rw [inner_coordinates]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (∑ j, T (spherePoint c a ν) k j * (ν : E3) j) * u ν k = _
      rw [Finset.sum_mul]
    rw [hp]
    exact integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun j _ => hu k j))
  unfold surfaceWork
  simp_rw [inner_add_right]
  rw [integral_add (hi v hv) (hi w hw), mul_add]

lemma sphere_mul_integrable (f g : UnitSphere → ℝ)
    (hf : Continuous f) (hg : Integrable g sphereMeasure) :
    Integrable (fun ν => f ν * g ν) sphereMeasure := by
  obtain ⟨M, hM⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul M).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with ν
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM ν (Set.mem_univ ν)) (norm_nonneg _)

lemma sphere_affine_integrable (E : M3) (c : E3) (a : ℝ) (k : Fin 3) :
    Integrable (fun ν => mulV E (spherePoint c a ν) k) sphereMeasure := by
  have hp : Continuous (spherePoint c a) := by
    unfold spherePoint
    fun_prop
  have h := (continuous_mulV_entry E k).comp hp
  exact h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

lemma sphere_trace_integrable {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr)
    (i : Fin N) (k : Fin 3) :
    Integrable (fun ν : UnitSphere => tr i (ν : E3) k) sphereMeasure := by
  exact (h.l2_tr i k).integrable (by norm_num)

lemma sphere_products_of_integrable (c : E3) (a : ℝ)
    (T : E3 → M3) (hT : ∀ k j, Continuous (fun x => T x k j))
    (v : UnitSphere → E3)
    (hv : ∀ k, Integrable (fun ν => v ν k) sphereMeasure) :
    SurfaceProducts c a T v := by
  intro k j
  have hp : Continuous (spherePoint c a) := by
    unfold spherePoint
    fun_prop
  have hn : Continuous (fun ν : UnitSphere => (ν : E3) j) := by fun_prop
  exact sphere_mul_integrable _ _ (((hT k j).comp hp).mul hn) (hv k)

def ExteriorLoc (f : E3 → ℝ) : Prop :=
  ∀ C : Set E3, IsCompact C → IntegrableOn f C (volume.restrict K.solidᶜ)

lemma continuous_exterior (f : E3 → ℝ) (hf : Continuous f) :
    K.ExteriorLoc f := by
  intro C hc
  rw [IntegrableOn, Measure.restrict_restrict hc.measurableSet]
  exact (hf.continuousOn.integrableOn_compact hc).mono_set Set.inter_subset_left

lemma translated_fluid (x : E3) (hx : x ∈ K.solidᶜ)
    (m : Fin 3 → ℤ) (hc : x + latticeVec K.b m ∈ cell K.b) :
    x + latticeVec K.b m ∈ K.fluid := by
  refine ⟨hc, ?_⟩
  intro hs
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
  apply hx
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n - m, ?_⟩⟩
  rw [Metric.mem_closedBall, dist_eq_norm, K.lattice_sub]
  rw [Metric.mem_closedBall, dist_eq_norm] at hn
  rwa [show x - (K.c i + (latticeVec K.b n - latticeVec K.b m)) =
    x + latticeVec K.b m - (K.c i + latticeVec K.b n) by abel]

lemma finite_fluid_cover (C : Set E3) (hc : IsCompact C) :
    ∃ s : Finset (Fin 3 → ℤ), C ∩ K.solidᶜ ⊆
      ⋃ m ∈ s, (fun x => x + latticeVec K.b m) ⁻¹' K.fluid := by
  classical
  have hb (i : Fin 3) : ∃ B : ℝ, ∀ x ∈ C, ‖K.b.coord i x‖ ≤ B :=
    hc.exists_bound_of_continuousOn
      (K.b.coord i).continuous_of_finiteDimensional.continuousOn
  choose B hB using hb
  let l : Fin 3 → ℤ := fun i => -⌊B i⌋
  let u : Fin 3 → ℤ := fun i => -⌊-B i⌋
  refine ⟨(Set.finite_Icc l u).toFinset, ?_⟩
  rintro x ⟨hx, hsolid⟩
  let m : Fin 3 → ℤ := fun i => -⌊K.b.repr x i⌋
  have hbound (i : Fin 3) : -B i ≤ K.b.repr x i ∧ K.b.repr x i ≤ B i := by
    have hi := hB i x hx
    rw [Real.norm_eq_abs] at hi
    exact abs_le.mp hi
  have hm : m ∈ (Set.finite_Icc l u).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun i => neg_le_neg (Int.floor_mono (hbound i).2),
      fun i => neg_le_neg (Int.floor_mono (hbound i).1)⟩
  refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, ?_⟩⟩
  apply K.translated_fluid x hsolid m
  rw [cell, ZSpan.mem_fundamentalDomain]
  intro i
  have he : K.b.repr (x + latticeVec K.b m) i =
      K.b.repr x i - (⌊K.b.repr x i⌋ : ℝ) := by
    have hcoord (j : Fin 3) :
        K.b.coord i (K.b j) = if j = i then 1 else 0 := by
      change K.b.repr (K.b j) i = _
      simp [Finsupp.single_apply, eq_comm]
    change K.b.coord i (x + latticeVec K.b m) = _
    rw [map_add, latticeVec, map_sum]
    simp only [map_smul, hcoord, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change K.b.repr x i + ((-⌊K.b.repr x i⌋ : ℤ) : ℝ) = _
    rw [Int.cast_neg, sub_eq_add_neg]
  rw [he]
  exact ⟨sub_nonneg.mpr (Int.floor_le _),
    sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one (K.b.repr x i)])⟩

lemma periodic_exterior (f : E3 → ℝ) (hp : IsPer K.b f)
    (hf : MemLp f 2 (volume.restrict K.fluid)) :
    K.ExteriorLoc f := by
  classical
  letI : IsFiniteMeasure (volume.restrict K.fluid) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (show K.fluid ⊆ cell K.b from
      Set.diff_subset)) volume_cell_lt_top
  have hi : IntegrableOn f K.fluid volume := hf.integrable (by norm_num)
  let D : (Fin 3 → ℤ) → Set E3 := fun m =>
    (fun x => x + latticeVec K.b m) ⁻¹' K.fluid
  have ht (m : Fin 3 → ℤ) : IntegrableOn f (D m) volume := by
    have hm : MeasurePreserving (fun x => x + latticeVec K.b m) volume volume :=
      measurePreserving_add_right volume _
    have hi' : MemLp (K.fluid.indicator f) 1 volume :=
      memLp_one_iff_integrable.mpr
        ((integrable_indicator_iff K.measurableSet_fluid).2 hi)
    have hcomp := memLp_one_iff_integrable.mp (hi'.comp_measurePreserving hm)
    have he : K.fluid.indicator f ∘ (fun x => x + latticeVec K.b m) =
        (D m).indicator f := by
      funext x
      by_cases hx : x + latticeVec K.b m ∈ K.fluid
      · have hx' : x ∈ D m := hx
        simp only [Function.comp_apply, Set.indicator_of_mem hx,
          Set.indicator_of_mem hx', hp m x]
      · have hx' : x ∉ D m := hx
        simp only [Function.comp_apply, Set.indicator_of_notMem hx,
          Set.indicator_of_notMem hx']
    rw [he] at hcomp
    exact (integrable_indicator_iff
      (K.measurableSet_fluid.preimage hm.measurable)).1 hcomp
  have hu (s : Finset (Fin 3 → ℤ)) :
      IntegrableOn f (⋃ m ∈ s, D m) volume := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (ht m).union ih
  intro C hc
  obtain ⟨s, hs⟩ := K.finite_fluid_cover C hc
  rw [IntegrableOn, Measure.restrict_restrict hc.measurableSet]
  exact (hu s).mono_set hs

lemma field_exterior {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr) :
    (∀ k, K.ExteriorLoc (fun x => ut x k)) ∧
    (∀ k j, K.ExteriorLoc (fun x => Gt x k j)) := by
  constructor
  · intro k
    exact K.periodic_exterior _ (fun m x =>
      congrArg (fun v : E3 => v k) (h.per_u m x)) (h.l2_u k)
  · intro k j
    exact K.periodic_exterior _ (fun m x =>
      congrArg (fun A : M3 => A k j) (h.per_G m x)) (h.l2_G k j)

lemma volume_products (hd : K.LensesDisjoint) (e : ι)
    (u : E3 → E3) (G T : E3 → M3) (hT : K.LensTest e T)
    (hu : ∀ k, K.ExteriorLoc (fun x => u x k))
    (hG : ∀ k j, K.ExteriorLoc (fun x => G x k j)) :
    (∀ k j, IntegrableOn (testEntry u G T k j) K.solidᶜ volume) ∧
    IntegrableOn (fun x => frob (T x) (G x)) (K.gap e).lens volume := by
  have hi (k j : Fin 3) := entry_products (μ := volume.restrict K.solidᶜ)
    (fun x => u x k) (fun x => G x k j) (fun x => T x k j)
    (hu k) (hG k j) (hT.smooth k j) (hT.compact k j) j
  constructor
  · intro k j
    exact (hi k j).1.add (hi k j).2
  · have hj (k j : Fin 3) :
        IntegrableOn (fun x => T x k j * G x k j) K.solidᶜ volume := by
      simpa only [IntegrableOn, mul_comm] using (hi k j).2
    unfold frob
    exact integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun j _ => (hj k j).mono_set (hd.1 e)))

-- Local integrability follows by covering compact sets with translated cells.
lemma test_integrability (hd : K.LensesDisjoint) (e : ι)
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    (h : K.IsFluidField ut Gt tr) (E : M3)
    (T : E3 → M3) (hT : K.LensTest e T) :
    (∀ k j, IntegrableOn (testEntry ut Gt T k j) K.solidᶜ volume) ∧
    (∀ k j, IntegrableOn (testEntry (mulV E) (fun _ => E) T k j) K.solidᶜ volume) ∧
    IntegrableOn (fun x => frob (T x) E) (K.gap e).lens volume ∧
    IntegrableOn (fun x => frob (T x) (Gt x)) (K.gap e).lens volume ∧
    SurfaceProducts (K.gap e).ci (K.gap e).ai T
      (fun ν => tr (K.src e) (ν : E3)) ∧
    SurfaceProducts (K.gap e).cj (K.gap e).aj T
      (fun ν => tr (K.tgt e) (ν : E3)) ∧
    SurfaceProducts (K.gap e).ci (K.gap e).ai T
      (fun ν => mulV E (spherePoint (K.gap e).ci (K.gap e).ai ν)) ∧
    SurfaceProducts (K.gap e).cj (K.gap e).aj T
      (fun ν => mulV E (spherePoint (K.gap e).cj (K.gap e).aj ν)) := by
  obtain ⟨hu, hg⟩ := K.field_exterior h
  obtain ⟨ht, hgt⟩ := K.volume_products hd e ut Gt T hT hu hg
  obtain ⟨ha, he⟩ := K.volume_products hd e (mulV E) (fun _ => E) T hT
    (fun k => K.continuous_exterior _ (continuous_mulV_entry E k))
    (fun _ _ => K.continuous_exterior _ continuous_const)
  have hc (k j : Fin 3) := (hT.smooth k j).continuous
  refine ⟨ht, ha, he, hgt, ?_, ?_, ?_, ?_⟩
  · exact sphere_products_of_integrable _ _ T hc _
      (K.sphere_trace_integrable h (K.src e))
  · exact sphere_products_of_integrable _ _ T hc _
      (K.sphere_trace_integrable h (K.tgt e))
  · exact sphere_products_of_integrable _ _ T hc _
      (sphere_affine_integrable E _ _)
  · exact sphere_products_of_integrable _ _ T hc _
      (sphere_affine_integrable E _ _)

lemma frob_add_right (A B C : M3) :
    frob A (B + C) = frob A B + frob A C := by
  simp [frob, mul_add, Finset.sum_add_distrib]

lemma smooth_green (hd : K.LensesDisjoint) (e : ι)
    (q : (K.gap e).Profile)
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    (h : K.IsFluidField ut Gt tr) (E : M3)
    (T : E3 → M3) (hT : K.LensTest e T) :
    (∫ x in (K.gap e).lens, frob (T x) (E + Gt x)) =
      -(surfaceWork (K.gap e).ai (testLoad (K.gap e).ci (K.gap e).ai T)
          (boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e))) +
        surfaceWork (K.gap e).aj (testLoad (K.gap e).cj (K.gap e).aj T)
          (boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)))) := by
  obtain ⟨hu, ha, hE, hG, hui, huj, hai, haj⟩ :=
    K.test_integrability hd e h E T hT
  have hp :
      (∫ x in (K.gap e).lens, frob (T x) (Gt x)) =
      -(surfaceWork (K.gap e).ai (testLoad (K.gap e).ci (K.gap e).ai T)
          (fun ν => tr (K.src e) (ν : E3)) +
        surfaceWork (K.gap e).aj (testLoad (K.gap e).cj (K.gap e).aj T)
          (fun ν => tr (K.tgt e) (ν : E3))) := by
    rw [← K.smooth_volume_sum hd e q T hT ut Gt hu]
    simp_rw [K.periodic_green_entry e h T hT]
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [smooth_surface_sum _ _ _ _ hui, smooth_surface_sum _ _ _ _ huj]
  have he :
      (∫ x in (K.gap e).lens, frob (T x) E) =
      -(surfaceWork (K.gap e).ai (testLoad (K.gap e).ci (K.gap e).ai T)
          (fun ν => mulV E (spherePoint (K.gap e).ci (K.gap e).ai ν)) +
        surfaceWork (K.gap e).aj (testLoad (K.gap e).cj (K.gap e).aj T)
          (fun ν => mulV E (spherePoint (K.gap e).cj (K.gap e).aj ν))) := by
    rw [← K.smooth_volume_sum hd e q T hT (mulV E) (fun _ => E) ha]
    simp_rw [K.affine_green_entry e E T hT]
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [smooth_surface_sum _ _ _ _ hai, smooth_surface_sum _ _ _ _ haj]
  simp_rw [frob_add_right]
  rw [integral_add hE hG, he, hp]
  unfold boundaryValue
  rw [surface_sum_add _ _ _ _ _ hai hui, surface_sum_add _ _ _ _ _ haj huj]
  ring

structure WorkApproximation (e : ι) (q : (K.gap e).Profile)
    (E : M3) (Gt : E3 → M3) (tr : Fin N → E3 → E3)
    (T : ℕ → E3 → M3) : Prop where
  tests : ∀ n, K.LensTest e (T n)
  volume_limit :
    Tendsto (fun n => ∫ x in (K.gap e).lens, frob (T n x) (E + Gt x))
      atTop (𝓝 (∫ x in (K.gap e).lens, frob (q.stress x) (E + Gt x)))
  first_limit :
    Tendsto (fun n => surfaceWork (K.gap e).ai
      (testLoad (K.gap e).ci (K.gap e).ai (T n))
      (boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e)))) atTop
      (𝓝 (surfaceWork (K.gap e).ai
        (capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress)
        (boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e)))))
  second_limit :
    Tendsto (fun n => surfaceWork (K.gap e).aj
      (testLoad (K.gap e).cj (K.gap e).aj (T n))
      (boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)))) atTop
      (𝓝 (surfaceWork (K.gap e).aj
        (capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress)
        (boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)))))

def WorkLimit {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → α → ℝ) (f : α → ℝ) : Prop :=
  (∀ n, Integrable (F n) μ) ∧ Integrable f μ ∧
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))

lemma workLimit_add {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F G : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : WorkLimit μ F f) (hG : WorkLimit μ G g) :
    WorkLimit μ (fun n x => F n x + G n x) (fun x => f x + g x) := by
  refine ⟨fun n => (hF.1 n).add (hG.1 n), hF.2.1.add hG.2.1, ?_⟩
  rw [integral_add hF.2.1 hG.2.1]
  exact (hF.2.2.add hG.2.2).congr' (Eventually.of_forall fun n =>
    (integral_add (hF.1 n) (hG.1 n)).symm)

lemma workLimit_sum {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : Fin 3 → ℕ → α → ℝ} {f : Fin 3 → α → ℝ}
    (h : ∀ k, WorkLimit μ (F k) (f k)) :
    WorkLimit μ (fun n x => ∑ k, F k n x) (fun x => ∑ k, f k x) := by
  simpa [Fin.sum_univ_succ] using
    workLimit_add (h 0) (workLimit_add (h 1) (h 2))

lemma weighted_work_limit {α : Type} [MeasurableSpace α]
    {μ : Measure α} (F : ℕ → α → ℝ) (f w : α → ℝ) (C : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n x, ‖F n x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hw : Integrable w μ) :
    WorkLimit μ (fun n x => F n x * w x) (fun x => f x * w x) := by
  have hi : Integrable (fun x => C * ‖w x‖) μ := hw.norm.const_mul C
  have hmeas (n : ℕ) :
      AEStronglyMeasurable (fun x => F n x * w x) μ :=
    (hm n).mul hw.aestronglyMeasurable
  have hbound (n : ℕ) (x : α) : ‖F n x * w x‖ ≤ C * ‖w x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x * w x) atTop (𝓝 (f x * w x)) := by
    filter_upwards [hl] with x hx
    exact hx.mul tendsto_const_nhds
  refine ⟨fun n => hi.mono' (hmeas n) (Eventually.of_forall (hbound n)), ?_, ?_⟩
  · refine hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hmeas hlim) ?_
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun n => hbound n x)
  · exact tendsto_integral_of_dominated_convergence _ hmeas hi
      (fun n => Eventually.of_forall (hbound n)) hlim

lemma lens_bounded (g : Gap) :
    g.lens ⊆ Metric.closedBall g.p (g.R + (g.h + g.ai + g.aj)) := by
  rintro x ⟨hr, hi, hj⟩
  have hz : |g.z x| ≤ g.h + g.ai + g.aj := by
    unfold Gap.zi at hi
    unfold Gap.zj at hj
    exact abs_le.mpr
      ⟨by linarith [g.h_pos, g.aj_pos, Real.sqrt_nonneg (g.ai ^ 2 - g.r x ^ 2)],
       by linarith [g.h_pos, g.ai_pos, Real.sqrt_nonneg (g.aj ^ 2 - g.r x ^ 2)]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖x - g.p‖ = ‖g.rad x + g.z x • g.n‖ := by rw [Gap.rad, sub_add_cancel]
    _ ≤ ‖g.rad x‖ + ‖g.z x • g.n‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, g.n_unit, mul_one]
      exact add_le_add hr.le hz

lemma lens_integrable_of_exterior (hd : K.LensesDisjoint) (e : ι)
    (f : E3 → ℝ) (hf : K.ExteriorLoc f) :
    IntegrableOn f (K.gap e).lens volume := by
  have hi := hf _ (isCompact_closedBall (K.gap e).p
    ((K.gap e).R + ((K.gap e).h + (K.gap e).ai + (K.gap e).aj)))
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall] at hi
  exact IntegrableOn.mono_set hi
    (Set.subset_inter (lens_bounded _) (hd.1 e))

def CapConvergence (c : E3) (a : ℝ) (D : Set E3) (S : E3 → M3)
    (T : ℕ → E3 → M3) : Prop :=
  ∀ ν : UnitSphere, ∀ k j,
    Tendsto (fun n => T n (spherePoint c a ν) k j) atTop
      (𝓝 (D.indicator S (spherePoint c a ν) k j))

structure StressSequence (e : ι) (q : (K.gap e).Profile)
    (T : ℕ → E3 → M3) : Prop where
  smooth : ∀ n k j, Continuous (fun x => T n x k j)
  tests : K.LensesDisjoint → ∀ n, K.LensTest e (T n)
  bound : ∃ C : ℝ, ∀ n x k j, ‖T n x k j‖ ≤ C
  inside : ∀ x ∈ (K.gap e).lens, ∀ k j,
    Tendsto (fun n => T n x k j) atTop (𝓝 (q.stress x k j))
  first : CapConvergence (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress T
  second : CapConvergence (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress T

lemma rad_orthogonal (g : Gap) (x : E3) :
    ⟪g.rad x, g.n⟫ = 0 := by
  rw [Gap.rad, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, g.n_unit]
  simp [Gap.z]

lemma height_smooth (g : Gap) : ContDiff ℝ ∞ g.z := by
  unfold Gap.z
  exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

lemma radial_smooth (g : Gap) : ContDiff ℝ ∞ g.rad := by
  have hz := height_smooth g
  unfold Gap.rad
  fun_prop

lemma radius_sq_smooth (g : Gap) :
    ContDiff ℝ ∞ (fun x => g.r x ^ 2) := by
  have hr := radial_smooth g
  exact (contDiff_norm_sq ℝ).comp hr

lemma sectionStress_smooth {z : E3 → ℝ} {r : E3 → E3} {v : E3 → Fin 6 → ℝ} (g : Gap)
    (hz : ContDiff ℝ ∞ z) (hr : ∀ i, ContDiff ℝ ∞ fun x => r x i) (hv : ∀ i, ContDiff ℝ ∞ fun x => v x i)
    (k j : Fin 3) :
    ContDiff ℝ ∞ (fun x => -v x 0 * (1 : M3) k j + (z x * v x 1 - v x 2) * (r x k * g.n j + g.n k * r x j) +
      (v x 5 - z x * z x * v x 3 + 2 * z x * v x 4) * (g.n k * g.n j)) :=
  (((hv 0).neg.mul contDiff_const).add (((hz.mul (hv 1)).sub (hv 2)).mul
    (((hr k).mul contDiff_const).add (contDiff_const.mul (hr j))))).add
    ((((hv 5).sub ((hz.mul hz).mul (hv 3))).add ((contDiff_const.mul hz).mul (hv 4))).mul contDiff_const)

def Tube (g : Gap) (x : E3) : Prop :=
  g.r x < g.R ∧ 0 < g.h / 2 + g.ai + g.z x ∧
    0 < g.h / 2 + g.aj + -g.z x

def BetweenCaps (g : Gap) (x : E3) : Prop :=
  g.r x < g.R ∧ -g.zi (g.r x) ≤ g.z x ∧ g.z x ≤ g.zj (g.r x)

lemma lens_between {g : Gap} {x : E3} (hx : x ∈ g.lens) :
    BetweenCaps g x :=
  ⟨hx.1, hx.2.1.le, hx.2.2.le⟩

lemma capi_between {g : Gap} (q : g.Profile) {x : E3}
    (hx : x ∈ g.capi) : BetweenCaps g x := by
  have hi := q.inside (g.r x) ⟨norm_nonneg _, hx.1.le⟩
  exact ⟨hx.1, hx.2.ge, hx.2.le.trans (hi.1.trans hi.2).le⟩

lemma capj_between {g : Gap} (q : g.Profile) {x : E3}
    (hx : x ∈ g.capj) : BetweenCaps g x := by
  have hi := q.inside (g.r x) ⟨norm_nonneg _, hx.1.le⟩
  exact ⟨hx.1, (hi.1.trans hi.2).le.trans hx.2.ge, hx.2.le⟩

lemma axial_distance (g : Gap) (x : E3) (t : ℝ) :
    ‖x - (g.p + t • g.n)‖ ^ 2 =
      g.r x ^ 2 + (g.z x - t) ^ 2 := by
  have he : x - (g.p + t • g.n) =
      g.rad x + (g.z x - t) • g.n := by
    rw [Gap.rad, sub_smul]
    abel
  rw [he, norm_add_sq_real, real_inner_smul_right,
    rad_orthogonal, norm_smul, Real.norm_eq_abs, g.n_unit, mul_one, sq_abs]
  unfold Gap.r
  ring

lemma sphere_side (r t a d : ℝ) (hr : 0 ≤ r) (hra : r < a)
    (ht : 0 < t) (hd : d ^ 2 = r ^ 2 + t ^ 2) :
    (a < d → Real.sqrt (a ^ 2 - r ^ 2) < t) ∧
    (d = a → Real.sqrt (a ^ 2 - r ^ 2) = t) := by
  have ha : 0 < a := hr.trans_lt hra
  have hs : 0 ≤ a ^ 2 - r ^ 2 := by nlinarith
  constructor
  · intro h
    by_contra! hle
    have hsq := pow_le_pow_left₀ ht.le hle 2
    rw [Real.sq_sqrt hs] at hsq
    nlinarith
  · intro h
    subst d
    rw [show a ^ 2 - r ^ 2 = t ^ 2 by linarith, Real.sqrt_sq ht.le]

lemma tube_locations (g : Gap) (x : E3) (hx : Tube g x) :
    (x ∈ g.lens ∨ x ∈ Metric.closedBall g.ci g.ai ∨
      x ∈ Metric.closedBall g.cj g.aj) ∧
    (‖x - g.ci‖ = g.ai → x ∈ g.capi) ∧
    (‖x - g.cj‖ = g.aj → x ∈ g.capj) := by
  have hr : 0 ≤ g.r x := norm_nonneg _
  have hi : ‖x - g.ci‖ ^ 2 =
      g.r x ^ 2 + (g.h / 2 + g.ai + g.z x) ^ 2 := by
    rw [Gap.ci, sub_eq_add_neg g.p, ← neg_smul, axial_distance]
    ring
  have hj : ‖x - g.cj‖ ^ 2 =
      g.r x ^ 2 + (g.h / 2 + g.aj + -g.z x) ^ 2 := by
    rw [Gap.cj, axial_distance]
    ring
  have hsi := sphere_side _ _ _ _ hr (hx.1.trans g.R_lt_ai) hx.2.1 hi
  have hsj := sphere_side _ _ _ _ hr (hx.1.trans g.R_lt_aj) hx.2.2 hj
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : x ∈ Metric.closedBall g.ci g.ai
    · exact Or.inr (Or.inl h)
    by_cases h' : x ∈ Metric.closedBall g.cj g.aj
    · exact Or.inr (Or.inr h')
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h h'
    refine Or.inl ⟨hx.1, ?_, ?_⟩
    · unfold Gap.zi
      linarith [hsi.1 h]
    · unfold Gap.zj
      linarith [hsj.1 h']
  · intro h
    refine ⟨hx.1, ?_⟩
    unfold Gap.zi
    linarith [hsi.2 h]
  · intro h
    refine ⟨hx.1, ?_⟩
    unfold Gap.zj
    linarith [hsj.2 h]

lemma tube_sites (e : ι) (x : E3) (hx : Tube (K.gap e) x) :
    x ∈ (K.gap e).lens ∨ x ∈ K.imageBall (K.src e) 0 ∨
      x ∈ K.imageBall (K.tgt e) (K.m e) := by
  have h := (tube_locations _ _ hx).1
  rw [K.ci_eq, K.cj_eq] at h
  have hz : latticeVec K.b 0 = 0 := by simp [latticeVec]
  simpa only [imageBall, hz, add_zero, Network.gap] using h

lemma imageBall_solid (i : Fin N) (m : Fin 3 → ℤ) :
    K.imageBall i m ⊆ K.solid := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, hx⟩⟩

lemma exterior_tube (e : ι) (x : E3) (hx : x ∈ K.solidᶜ)
    (ht : Tube (K.gap e) x) : x ∈ (K.gap e).lens := by
  rcases K.tube_sites e x ht with h | h | h
  · exact h
  · exact (hx (K.imageBall_solid _ _ h)).elim
  · exact (hx (K.imageBall_solid _ _ h)).elim

lemma other_not_tube (hd : K.LensesDisjoint) (e : ι)
    (i : Fin N) (m : Fin 3 → ℤ)
    (hi : ¬ (i = K.src e ∧ m = 0))
    (hj : ¬ (i = K.tgt e ∧ m = K.m e)) (ν : UnitSphere) :
    ¬ Tube (K.gap e) (K.c i + latticeVec K.b m + K.a i • (ν : E3)) := by
  let x := K.c i + latticeVec K.b m + K.a i • (ν : E3)
  have hn : ‖(ν : E3)‖ = 1 := by
    simpa [Metric.mem_sphere] using ν.property
  have hx : x ∈ K.imageBall i m := by
    rw [imageBall, Metric.mem_closedBall, dist_eq_norm]
    simp [x, norm_smul, hn, abs_of_pos (K.a_pos i)]
  intro ht
  rcases K.tube_sites e x ht with h | h | h
  · exact hd.1 e h (K.imageBall_solid i m hx)
  · have hne : i ≠ K.src e ∨ m ≠ 0 := by tauto
    exact Set.disjoint_left.mp (K.imageBall_disjoint _ _ _ _ hne) hx h
  · have hne : i ≠ K.tgt e ∨ m ≠ K.m e := by tauto
    exact Set.disjoint_left.mp (K.imageBall_disjoint _ _ _ _ hne) hx h

def cutArg (g : Gap) (a z : ℝ) : ℝ :=
  2 * (g.h / 2 + a + z) / Real.sqrt (a ^ 2 - g.R ^ 2) - 1

def heightCut (g : Gap) (x : E3) : ℝ :=
  Real.smoothTransition (cutArg g g.ai (g.z x)) *
    Real.smoothTransition (cutArg g g.aj (-g.z x))

lemma cutArg_smooth (g : Gap) (a : ℝ) :
    ContDiff ℝ ∞ (cutArg g a) := by
  unfold cutArg
  simp only [div_eq_mul_inv]
  fun_prop

lemma heightCut_smooth (g : Gap) : ContDiff ℝ ∞ (heightCut g) := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff
  exact (ht.comp ((cutArg_smooth g g.ai).comp (height_smooth g))).mul
    (ht.comp ((cutArg_smooth g g.aj).comp (height_smooth g).neg))

lemma heightCut_bound (g : Gap) (x : E3) : ‖heightCut g x‖ ≤ 1 := by
  have h (t : ℝ) : ‖Real.smoothTransition t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by apply Real.smoothTransition.nonneg)]
    apply Real.smoothTransition.le_one
  rw [heightCut, norm_mul]
  simpa only [one_mul] using mul_le_mul (h (cutArg g g.ai (g.z x)))
    (h (cutArg g g.aj (-g.z x))) (norm_nonneg _) zero_le_one

lemma cutArg_high (g : Gap) (a r z : ℝ) (ha : g.R < a)
    (hr : 0 ≤ r) (hr' : r < g.R)
    (hz : Real.sqrt (a ^ 2 - r ^ 2) ≤ g.h / 2 + a + z) :
    1 < cutArg g a z := by
  have hpos : 0 < a ^ 2 - g.R ^ 2 := by nlinarith [g.R_pos]
  have hs : Real.sqrt (a ^ 2 - g.R ^ 2) < Real.sqrt (a ^ 2 - r ^ 2) :=
    Real.sqrt_lt_sqrt hpos.le (by nlinarith)
  unfold cutArg
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (Real.sqrt_pos.2 hpos)]
  linarith

lemma heightCut_one {g : Gap} {x : E3} (hx : BetweenCaps g x) :
    heightCut g =ᶠ[𝓝 x] fun _ => 1 := by
  have hi : 1 < cutArg g g.ai (g.z x) := by
    apply cutArg_high g _ (g.r x) _ g.R_lt_ai (norm_nonneg _) hx.1
    have h := hx.2.1
    unfold Gap.zi at h
    linarith
  have hj : 1 < cutArg g g.aj (-g.z x) := by
    apply cutArg_high g _ (g.r x) _ g.R_lt_aj (norm_nonneg _) hx.1
    have h := hx.2.2
    unfold Gap.zj at h
    linarith
  have hci := ((cutArg_smooth g g.ai).comp (height_smooth g)).continuous
  have hcj := ((cutArg_smooth g g.aj).comp (height_smooth g).neg).continuous
  filter_upwards [(hci.tendsto x).eventually (Ioi_mem_nhds hi),
    (hcj.tendsto x).eventually (Ioi_mem_nhds hj)] with y hy hy'
  have hyi : 1 < cutArg g g.ai (g.z y) := hy
  have hyj : 1 < cutArg g g.aj (-g.z y) := hy'
  rw [heightCut, Real.smoothTransition.one_of_one_le hyi.le,
    Real.smoothTransition.one_of_one_le hyj.le, one_mul]

lemma cutArg_low (g : Gap) (a z : ℝ) (hz : g.h / 2 + a + z ≤ 0) :
    cutArg g a z < 0 := by
  unfold cutArg
  have h := div_nonpos_of_nonpos_of_nonneg
    (show 2 * (g.h / 2 + a + z) ≤ 0 by linarith)
    (Real.sqrt_nonneg (a ^ 2 - g.R ^ 2))
  linarith

lemma heightCut_zero {g : Gap} {x : E3}
    (hx : g.h / 2 + g.ai + g.z x ≤ 0 ∨
      g.h / 2 + g.aj + -g.z x ≤ 0) :
    heightCut g =ᶠ[𝓝 x] fun _ => 0 := by
  rcases hx with h | h
  · have hc := ((cutArg_smooth g g.ai).comp (height_smooth g)).continuous
    filter_upwards [(hc.tendsto x).eventually
      (Iio_mem_nhds (cutArg_low g g.ai (g.z x) h))] with y hy
    have hy' : cutArg g g.ai (g.z y) < 0 := hy
    rw [heightCut, Real.smoothTransition.zero_of_nonpos hy'.le, zero_mul]
  · have hc := ((cutArg_smooth g g.aj).comp (height_smooth g).neg).continuous
    filter_upwards [(hc.tendsto x).eventually
      (Iio_mem_nhds (cutArg_low g g.aj (-g.z x) h))] with y hy
    have hy' : cutArg g g.aj (-g.z y) < 0 := hy
    rw [heightCut, Real.smoothTransition.zero_of_nonpos hy'.le, mul_zero]

-- The six radial coefficients use the squared radius as variable.
abbrev Coeff := Fin 6 → ℝ

def sectionStress (g : Gap) (r : E3) (z : ℝ) (v : Coeff) : M3 :=
  (-v 0) • (1 : M3) +
    (z * v 1 - v 2) • (outer r g.n + outer g.n r) +
    (v 5 - z * z * v 3 + 2 * z * v 4) • outer g.n g.n

def referenceCoeff {g : Gap} (q : g.Profile) (r : ℝ) : Coeff :=
  let b := if r = 0 then q.ddP 0 else q.dP r / r
  ![q.P r, b, q.zm r * b, q.lap r / 2,
    (q.zm r * q.lap r + q.dzm r * q.dP r) / 2,
    -(q.zm r ^ 2) * q.lap r / 2 - q.zm r * q.dzm r * q.dP r]

lemma section_reference {g : Gap} (q : g.Profile) (x : E3) :
    sectionStress g (g.rad x) (g.z x) (referenceCoeff q (g.r x)) =
      q.stress x := by
  by_cases h : g.r x = 0
  · have hr : g.rad x = 0 := norm_eq_zero.mp h
    ext k j
    simp [sectionStress, referenceCoeff, Gap.Profile.stress,
      Gap.Profile.szz, Gap.Profile.zeta, h, hr, outer, q.dP_zero]
    <;> ring
  · ext k j
    simp [sectionStress, referenceCoeff, Gap.Profile.stress,
      Gap.Profile.szz, Gap.Profile.zeta, h]
    <;> ring

structure RadialTest (g : Gap) (u : ℝ → Coeff) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (fun s => u s i)
  pressure : ∀ s, deriv (fun t => u t 0) s = u s 1 / 2
  first : ∀ s, u s 3 = u s 1 + s * deriv (fun t => u t 1) s
  second : ∀ s, u s 4 = u s 2 + s * deriv (fun t => u t 2) s
  off : ∀ s, g.R ^ 2 ≤ s → u =ᶠ[𝓝 s] fun _ => 0

def rawStress (g : Gap) (u : ℝ → Coeff) (x : E3) : M3 :=
  sectionStress g (g.rad x) (g.z x) (u (g.r x ^ 2))

def trialStress (g : Gap) (u : ℝ → Coeff) (x : E3) : M3 :=
  heightCut g x • rawStress g u x

lemma rawStress_smooth {g : Gap} {u : ℝ → Coeff}
    (hu : RadialTest g u) (k j : Fin 3) :
    ContDiff ℝ ∞ (fun x => rawStress g u x k j) := by
  have hz := height_smooth g
  have hr := radial_smooth g
  have hv (i : Fin 6) : ContDiff ℝ ∞ (fun x => u (g.r x ^ 2) i) :=
    (hu.smooth i).comp (radius_sq_smooth g)
  exact sectionStress_smooth g hz (fun i => (contDiff_euclidean.mp hr) i) hv k j

lemma trialStress_smooth {g : Gap} {u : ℝ → Coeff}
    (hu : RadialTest g u) (k j : Fin 3) :
    ContDiff ℝ ∞ (fun x => trialStress g u x k j) := by
  exact (heightCut_smooth g).mul (rawStress_smooth hu k j)

lemma height_line (g : Gap) (x : E3) (j : Fin 3) (t : ℝ) :
    g.z (x + t • basisVec j) = g.z x + t * g.n j := by
  have hb : ⟪basisVec j, g.n⟫ = g.n j := by
    simp [inner_coordinates, basisVec]
  unfold Gap.z
  rw [show x + t • basisVec j - g.p = x - g.p + t • basisVec j by abel,
    inner_add_left, real_inner_smul_left, hb]

lemma radial_line (g : Gap) (x : E3) (j : Fin 3) (t : ℝ) :
    g.rad (x + t • basisVec j) =
      g.rad x + t • (basisVec j - g.n j • g.n) := by
  rw [Gap.rad, height_line, Gap.rad, add_smul, mul_smul, smul_sub]
  abel

lemma radius_sq_line (g : Gap) (x : E3) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => g.r (x + t • basisVec j) ^ 2)
      (2 * g.rad x j) 0 := by
  let v := basisVec j - g.n j • g.n
  have hv : ⟪g.rad x, v⟫ = g.rad x j := by
    unfold v
    rw [inner_sub_right, real_inner_smul_right, rad_orthogonal, mul_zero,
      sub_zero]
    simp [inner_coordinates, basisVec]
  have he : (fun t : ℝ => g.r (x + t • basisVec j) ^ 2) =
      fun t => ‖g.rad x‖ ^ 2 + t * t * ‖v‖ ^ 2 + 2 * (t * g.rad x j) := by
    funext t
    rw [Gap.r, radial_line]
    change ‖g.rad x + t • v‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_right, hv, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [he]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using (((ht.fun_mul ht).mul_const (‖v‖ ^ 2)).const_add
    (‖g.rad x‖ ^ 2)).fun_add ((ht.mul_const (g.rad x j)).const_mul 2)

lemma radial_line_entry (g : Gap) (x : E3) (j k : Fin 3) :
    HasDerivAt (fun t : ℝ => g.rad (x + t • basisVec j) k)
      ((1 : M3) k j - g.n j * g.n k) 0 := by
  have he : (fun t : ℝ => g.rad (x + t • basisVec j) k) =
      fun t => g.rad x k + t * ((1 : M3) k j - g.n j * g.n k) := by
    funext t
    rw [radial_line]
    simp [basisVec, Matrix.one_apply, eq_comm]
  rw [he]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const
    ((1 : M3) k j - g.n j * g.n k)).const_add (g.rad x k))

lemma rawStress_div {g : Gap} {u : ℝ → Coeff}
    (hu : RadialTest g u) (x : E3) (k : Fin 3) :
    ∑ j, fderiv ℝ (fun y => rawStress g u y k j) x (basisVec j) = 0 := by
  let r := g.rad x
  let s := g.r x ^ 2
  let z := g.z x
  let v := u s
  let d : Coeff := fun i => deriv (fun t => u t i) s
  let F := z * v 1 - v 2
  let A := 2 * (z * d 1 - d 2)
  let H := -2 * z * v 3 + 2 * v 4
  let B := 2 * (d 5 - z * z * d 3 + 2 * z * d 4)
  have hp : d 0 = v 1 / 2 := hu.pressure s
  have hentry (j : Fin 3) :
      fderiv ℝ (fun y => rawStress g u y k j) x (basisVec j) =
        (F * g.n j - v 1 * r j) * (1 : M3) k j +
        (v 1 * r k + (H - 2 * F) * g.n k) * (g.n j * g.n j) +
        (A * r k + (v 1 + B) * g.n k) * (r j * g.n j) +
        (A * g.n k) * (r j * r j) + F * g.n k := by
    have hz : HasDerivAt (fun t : ℝ => g.z (x + t • basisVec j)) (g.n j) 0 := by
      simp_rw [height_line]
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (g.n j)).const_add
        (g.z x))
    have hc (i : Fin 6) : HasDerivAt
        (fun t : ℝ => u (g.r (x + t • basisVec j) ^ 2) i)
        (d i * (2 * g.rad x j)) 0 := by
      have hi : HasDerivAt (fun t => u t i) (d i) s :=
        ((hu.smooth i).differentiable (by simp) s).hasDerivAt
      have h0 : g.r (x + (0 : ℝ) • basisVec j) ^ 2 = s := by simp [s]
      rw [← h0] at hi
      exact hi.comp 0 (radius_sq_line g x j)
    have hF := (hz.fun_mul (hc 1)).fun_sub (hc 2)
    have hG := ((hc 5).fun_sub ((hz.fun_mul hz).fun_mul (hc 3))).fun_add
      ((hz.const_mul 2).fun_mul (hc 4))
    have hr := ((radial_line_entry g x j k).mul_const (g.n j)).fun_add
      ((radial_line_entry g x j j).const_mul (g.n k))
    have he := (((hc 0).fun_neg.mul_const ((1 : M3) k j)).fun_add
      (hF.fun_mul hr)).fun_add (hG.mul_const (g.n k * g.n j))
    have hf := line_derivative_entry _ (rawStress_smooth hu k j) x (basisVec j)
    have hh := hf.unique he
    rw [hh]
    have hjj : (1 : M3) j j = 1 := by simp
    simp only [zero_smul, add_zero, hp, hjj]
    dsimp only [F, A, H, B, r, z, v, s]
    ring
  have hn : (∑ j, g.n j * g.n j) = 1 := by
    rw [← inner_coordinates, real_inner_self_eq_norm_sq, g.n_unit, one_pow]
  have hr : (∑ j, r j * r j) = s := by
    rw [← inner_coordinates, real_inner_self_eq_norm_sq]
    rfl
  have hrn : (∑ j, r j * g.n j) = 0 := by
    rw [← inner_coordinates]
    exact rad_orthogonal g x
  have hδ : (∑ j, (F * g.n j - v 1 * r j) * (1 : M3) k j) =
      F * g.n k - v 1 * r k := by
    simp [Matrix.one_apply]
  have hL : v 3 = v 1 + s * d 1 := hu.first s
  have hM : v 4 = v 2 + s * d 2 := hu.second s
  simp_rw [hentry]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hδ, hn, hr, hrn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [F, A, H, hL, hM]
  norm_num <;> ring

lemma trialStress_off {g : Gap} {u : ℝ → Coeff}
    (hu : RadialTest g u) {x : E3} (hx : ¬ Tube g x) :
    trialStress g u =ᶠ[𝓝 x] fun _ => 0 := by
  by_cases hr : g.r x < g.R
  · have hz : g.h / 2 + g.ai + g.z x ≤ 0 ∨
        g.h / 2 + g.aj + -g.z x ≤ 0 := by
      by_contra! h
      exact hx ⟨hr, h.1, h.2⟩
    filter_upwards [heightCut_zero hz] with y hy
    simp [trialStress, hy]
  · have hs : g.R ^ 2 ≤ g.r x ^ 2 :=
      pow_le_pow_left₀ g.R_pos.le (le_of_not_gt hr) 2
    filter_upwards [((radius_sq_smooth g).continuous.tendsto x).eventually
      (hu.off _ hs)] with y hy
    have hy' : u (g.r y ^ 2) = 0 := hy
    simp [trialStress, rawStress, hy', sectionStress]

lemma tube_bounded {g : Gap} {x : E3} (hx : Tube g x) :
    |g.z x| ≤ g.h + g.ai + g.aj ∧
    x ∈ Metric.closedBall g.p (g.R + (g.h + g.ai + g.aj)) := by
  have hz : |g.z x| ≤ g.h + g.ai + g.aj :=
    abs_le.mpr ⟨by linarith [hx.2.1, g.h_pos, g.aj_pos],
      by linarith [hx.2.2, g.h_pos, g.ai_pos]⟩
  refine ⟨hz, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖x - g.p‖ = ‖g.rad x + g.z x • g.n‖ := by rw [Gap.rad, sub_add_cancel]
    _ ≤ ‖g.rad x‖ + ‖g.z x • g.n‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, g.n_unit, mul_one]
      exact add_le_add hx.1.le hz

lemma trialStress_compact {g : Gap} {u : ℝ → Coeff}
    (hu : RadialTest g u) (k j : Fin 3) :
    HasCompactSupport (fun x => trialStress g u x k j) := by
  let C := Metric.closedBall g.p (g.R + (g.h + g.ai + g.aj))
  have hc : IsCompact C := isCompact_closedBall _ _
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro x hx
  by_contra h
  have ht : ¬ Tube g x := fun ht => h (tube_bounded ht).2
  have hz := (trialStress_off hu ht).eq_of_nhds
  exact hx (by simp [hz])

lemma trial_is_test (hd : K.LensesDisjoint) (e : ι) {u : ℝ → Coeff}
    (hu : RadialTest (K.gap e) u) :
    K.LensTest e (trialStress (K.gap e) u) := by
  refine ⟨trialStress_smooth hu, trialStress_compact hu, ?_, ?_, ?_⟩
  · intro x hx k
    by_cases ht : Tube (K.gap e) x
    · have hl := K.exterior_tube e x hx ht
      have he (j : Fin 3) :
          (fun y => trialStress (K.gap e) u y k j) =ᶠ[𝓝 x]
            fun y => rawStress (K.gap e) u y k j := by
        filter_upwards [heightCut_one (lens_between hl)] with y hy
        simp [trialStress, hy]
      calc
        _ = ∑ j, fderiv ℝ (fun y => rawStress (K.gap e) u y k j)
            x (basisVec j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(he j).fderiv_eq]
        _ = 0 := rawStress_div hu x k
    · apply Finset.sum_eq_zero
      intro j _
      have he : (fun y => trialStress (K.gap e) u y k j) =ᶠ[𝓝 x]
          fun _ => (0 : ℝ) := by
        filter_upwards [trialStress_off hu ht] with y hy
        simp [hy]
      rw [he.fderiv_eq]
      simp
  · intro x hx hl
    exact (trialStress_off hu (fun ht => hl (K.exterior_tube e x hx ht))).eq_of_nhds
  · intro i m hi hj ν
    exact (trialStress_off hu (K.other_not_tube hd e i m hi hj ν)).eq_of_nhds

lemma section_bound (g : Gap) (C : ℝ) :
    ∃ M : ℝ, ∀ (r : E3) (z : ℝ) (v : Coeff),
      ‖r‖ ≤ g.R → |z| ≤ g.h + g.ai + g.aj → ‖v‖ ≤ C →
      ∀ k j, ‖sectionStress g r z v k j‖ ≤ M := by
  let D : Set (E3 × ℝ × Coeff) :=
    Metric.closedBall 0 g.R ×ˢ
      Metric.closedBall 0 (g.h + g.ai + g.aj) ×ˢ Metric.closedBall 0 C
  have hD : IsCompact D :=
    (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hb (k j : Fin 3) : ∃ B : ℝ, ∀ y ∈ D,
      ‖sectionStress g y.1 y.2.1 y.2.2 k j‖ ≤ B := by
    have hc : Continuous (fun y : E3 × ℝ × Coeff =>
        sectionStress g y.1 y.2.1 y.2.2 k j) := by
      simp only [sectionStress, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, outer, Matrix.of_apply]
      fun_prop
    exact hD.exists_bound_of_continuousOn hc.continuousOn
  choose B hB using hb
  obtain ⟨M, hM⟩ :=
    (Set.finite_range (fun ij : Fin 3 × Fin 3 => B ij.1 ij.2)).bddAbove
  refine ⟨M, ?_⟩
  intro r z v hr hz hv k j
  have hy : (r, z, v) ∈ D := by
    simp only [D, Set.mem_prod, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]
    exact ⟨hr, hz, hv⟩
  exact (hB k j _ hy).trans (hM ⟨(k, j), rfl⟩)

lemma trial_bound {g : Gap} {U : ℕ → ℝ → Coeff}
    (hu : ∀ n, RadialTest g (U n)) (C : ℝ)
    (hb : ∀ n s, s ∈ Icc 0 (g.R ^ 2) → ‖U n s‖ ≤ C) :
    ∃ M : ℝ, ∀ n x k j, ‖trialStress g (U n) x k j‖ ≤ M := by
  obtain ⟨M, hM⟩ := section_bound g C
  refine ⟨max M 0, ?_⟩
  intro n x k j
  by_cases ht : Tube g x
  · have hs : g.r x ^ 2 ≤ g.R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht.1.le 2
    have hr : ‖rawStress g (U n) x k j‖ ≤ M :=
      hM _ _ _ ht.1.le (tube_bounded ht).1
        (hb n _ ⟨sq_nonneg _, hs⟩) k j
    rw [trialStress, Matrix.smul_apply, smul_eq_mul, norm_mul]
    calc
      _ ≤ 1 * ‖rawStress g (U n) x k j‖ :=
        mul_le_mul_of_nonneg_right (heightCut_bound _ _) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hr.trans (le_max_left _ _)
  · rw [(trialStress_off (hu n) ht).eq_of_nhds]
    simp

lemma trial_limit {g : Gap} (q : g.Profile) (U : ℕ → ℝ → Coeff)
    (hl : ∀ r ∈ Ico 0 g.R,
      Tendsto (fun n => U n (r ^ 2)) atTop (𝓝 (referenceCoeff q r)))
    {x : E3} (hx : BetweenCaps g x) (k j : Fin 3) :
    Tendsto (fun n => trialStress g (U n) x k j) atTop
      (𝓝 (q.stress x k j)) := by
  have hc : Continuous (fun v : Coeff =>
      sectionStress g (g.rad x) (g.z x) v k j) := by
    simp only [sectionStress, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h := (hc.tendsto _).comp (hl (g.r x) ⟨norm_nonneg _, hx.1⟩)
  have hz := (heightCut_one hx).eq_of_nhds
  simpa only [trialStress, hz, one_smul, rawStress, Function.comp_def,
    section_reference] using h

lemma trial_cap_limit {g : Gap} (q : g.Profile) (U : ℕ → ℝ → Coeff)
    (hu : ∀ n, RadialTest g (U n))
    (hl : ∀ r ∈ Ico 0 g.R,
      Tendsto (fun n => U n (r ^ 2)) atTop (𝓝 (referenceCoeff q r)))
    (c : E3) (a : ℝ) (ha : 0 < a) (D : Set E3)
    (hD : ∀ x ∈ D, BetweenCaps g x)
    (hs : ∀ x, Tube g x → ‖x - c‖ = a → x ∈ D) :
    CapConvergence c a D q.stress (fun n => trialStress g (U n)) := by
  intro ν k j
  by_cases hx : spherePoint c a ν ∈ D
  · rw [Set.indicator_of_mem hx]
    exact trial_limit q U hl (hD _ hx) k j
  · rw [Set.indicator_of_notMem hx]
    have hn : ‖(ν : E3)‖ = 1 := by
      simpa [Metric.mem_sphere] using ν.property
    have he : ‖spherePoint c a ν - c‖ = a := by
      simp [spherePoint, norm_smul, hn, abs_of_pos ha]
    have ht : ¬ Tube g (spherePoint c a ν) := fun h => hx (hs _ h he)
    have hz (n : ℕ) : trialStress g (U n) (spherePoint c a ν) = 0 :=
      (trialStress_off (hu n) ht).eq_of_nhds
    simp only [hz]
    exact tendsto_const_nhds

-- Approximate the two shear coefficients and their weighted derivatives.
lemma radial_approximation {g : Gap} (q : g.Profile) :
    ∃ U : ℕ → ℝ → Coeff, (∀ n, RadialTest g (U n)) ∧
      (∃ C : ℝ, ∀ n s, s ∈ Icc 0 (g.R ^ 2) → ‖U n s‖ ≤ C) ∧
      ∀ r ∈ Ico 0 g.R,
        Tendsto (fun n => U n (r ^ 2)) atTop (𝓝 (referenceCoeff q r)) := by
  obtain ⟨U, h1, h2, h3, h4, h5, h6, h7⟩ := q.approx
  refine ⟨U, fun n => ⟨h1 n, h2 n, h3 n, h4 n, h5 n⟩, h6, fun r hr => ?_⟩
  have h := h7 r hr
  simp only [q.mul_slope] at h
  exact h

-- Shrinking the radial support also gives convergence at the rim.
lemma smooth_stress_sequence (e : ι) (q : (K.gap e).Profile) :
    ∃ T : ℕ → E3 → M3, K.StressSequence e q T := by
  obtain ⟨U, hu, ⟨C, hb⟩, hl⟩ := radial_approximation q
  refine ⟨fun n => trialStress (K.gap e) (U n),
    fun n k j => (trialStress_smooth (hu n) k j).continuous,
    fun hd n => K.trial_is_test hd e (hu n), trial_bound hu C hb,
    fun x hx => trial_limit q U hl (lens_between hx), ?_, ?_⟩
  · exact trial_cap_limit q U hu hl _ _ (K.gap e).ai_pos _
      (fun _ hx => capi_between q hx)
      (fun x hx => (tube_locations _ x hx).2.1)
  · exact trial_cap_limit q U hu hl _ _ (K.gap e).aj_pos _
      (fun _ hx => capj_between q hx)
      (fun x hx => (tube_locations _ x hx).2.2)

lemma load_work_limit (c : E3) (a : ℝ) (D : Set E3)
    (S : E3 → M3) (T : ℕ → E3 → M3)
    (hc : ∀ n k j, Continuous (fun x => T n x k j))
    (hb : ∃ C : ℝ, ∀ n x k j, ‖T n x k j‖ ≤ C)
    (hl : CapConvergence c a D S T) (k : Fin 3)
    (w : UnitSphere → ℝ) (hw : Integrable w sphereMeasure) :
    WorkLimit sphereMeasure (fun n ν => testLoad c a (T n) ν k * w ν)
      (fun ν => capLoad c a D S ν k * w ν) := by
  obtain ⟨C, hC⟩ := hb
  have hp : Continuous (spherePoint c a) := by
    unfold spherePoint
    fun_prop
  have hw' (j : Fin 3) :
      Integrable (fun ν : UnitSphere => (ν : E3) j * w ν) sphereMeasure :=
    sphere_mul_integrable _ _ (by fun_prop) hw
  have h (j : Fin 3) := weighted_work_limit
    (fun n ν => T n (spherePoint c a ν) k j)
    (fun ν => D.indicator S (spherePoint c a ν) k j)
    (fun ν : UnitSphere => (ν : E3) j * w ν) C
    (fun n => ((hc n k j).comp hp).aestronglyMeasurable)
    (fun n ν => hC n _ k j)
    (Eventually.of_forall fun ν => hl ν k j) (hw' j)
  change WorkLimit sphereMeasure
    (fun n ν => (∑ j, T n (spherePoint c a ν) k j * (ν : E3) j) * w ν)
    (fun ν => (∑ j, D.indicator S (spherePoint c a ν) k j * (ν : E3) j) * w ν)
  simp only [Finset.sum_mul, mul_assoc]
  exact workLimit_sum h

lemma cap_regular_of_limit (c : E3) (a : ℝ) (D : Set E3)
    (S : E3 → M3) (T : ℕ → E3 → M3)
    (hc : ∀ n k j, Continuous (fun x => T n x k j))
    (hb : ∃ C : ℝ, ∀ n x k j, ‖T n x k j‖ ≤ C)
    (hl : CapConvergence c a D S T) :
    SurfaceRegular a (capLoad c a D S) := by
  have ht (k : Fin 3) :
      Integrable (fun ν => capLoad c a D S ν k) sphereMeasure := by
    have h := load_work_limit c a D S T hc hb hl k
      (fun _ => 1) (integrable_const 1)
    simpa only [mul_one] using h.2.1
  have hp (i j : Fin 3) : Integrable (fun ν : UnitSphere =>
      (a • (ν : E3)) i * capLoad c a D S ν j) sphereMeasure :=
    sphere_mul_integrable _ _ (by fun_prop) (ht j)
  refine ⟨ht, ?_⟩
  intro k
  fin_cases k
  · exact (hp 1 2).sub (hp 2 1)
  · exact (hp 2 0).sub (hp 0 2)
  · exact (hp 0 1).sub (hp 1 0)

lemma boundary_integrable {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr)
    (E : M3) (c : E3) (a : ℝ) (i : Fin N) (k : Fin 3) :
    Integrable (fun ν => boundaryValue E c a (tr i) ν k) sphereMeasure := by
  exact (sphere_affine_integrable E c a k).add (K.sphere_trace_integrable h i k)

lemma cap_work_limit (c : E3) (a : ℝ) (D : Set E3)
    (S : E3 → M3) (T : ℕ → E3 → M3)
    (hc : ∀ n k j, Continuous (fun x => T n x k j))
    (hb : ∃ C : ℝ, ∀ n x k j, ‖T n x k j‖ ≤ C)
    (hl : CapConvergence c a D S T) (v : UnitSphere → E3)
    (hv : ∀ k, Integrable (fun ν => v ν k) sphereMeasure) :
    Integrable (fun ν => ⟪capLoad c a D S ν, v ν⟫) sphereMeasure ∧
    Tendsto (fun n => surfaceWork a (testLoad c a (T n)) v)
      atTop (𝓝 (surfaceWork a (capLoad c a D S) v)) := by
  have h (k : Fin 3) :=
    load_work_limit c a D S T hc hb hl k (fun ν => v ν k) (hv k)
  have hs := workLimit_sum h
  unfold surfaceWork
  simp only [inner_coordinates]
  exact ⟨hs.2.1, tendsto_const_nhds.mul hs.2.2⟩

lemma volume_work_limit (hd : K.LensesDisjoint) (e : ι)
    (q : (K.gap e).Profile) {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr)
    (E : M3) (T : ℕ → E3 → M3) (ht : K.StressSequence e q T) :
    Tendsto (fun n => ∫ x in (K.gap e).lens, frob (T n x) (E + Gt x))
      atTop (𝓝 (∫ x in (K.gap e).lens, frob (q.stress x) (E + Gt x))) := by
  obtain ⟨C, hC⟩ := ht.bound
  have hG := (K.field_exterior h).2
  have hw (k j : Fin 3) :
      IntegrableOn (fun x => (E + Gt x) k j) (K.gap e).lens volume := by
    have he := K.lens_integrable_of_exterior hd e (fun _ => E k j)
      (K.continuous_exterior _ continuous_const)
    exact he.add (K.lens_integrable_of_exterior hd e _ (hG k j))
  have hl (k j : Fin 3) : ∀ᵐ x ∂(volume.restrict (K.gap e).lens),
      Tendsto (fun n => T n x k j) atTop (𝓝 (q.stress x k j)) := by
    filter_upwards [ae_restrict_mem (thm2_i_regular q).2.2.1] with x hx
    exact ht.inside x hx k j
  have hentry (k j : Fin 3) := weighted_work_limit
    (fun n x => T n x k j) (fun x => q.stress x k j)
    (fun x => (E + Gt x) k j) C
    (fun n => (ht.smooth n k j).aestronglyMeasurable)
    (fun n x => hC n x k j) (hl k j) (hw k j)
  exact (workLimit_sum (fun k => workLimit_sum (hentry k))).2.2

-- Shrink the transverse support before smoothing to stay inside the lens.
lemma stress_approximation (hd : K.LensesDisjoint) (e : ι)
    (q : (K.gap e).Profile) {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr) (E : M3) :
    ∃ T : ℕ → E3 → M3, K.WorkApproximation e q E Gt tr T := by
  obtain ⟨T, ht⟩ := K.smooth_stress_sequence e q
  refine ⟨T, ht.tests hd, K.volume_work_limit hd e q h E T ht, ?_, ?_⟩
  · exact (cap_work_limit _ _ _ _ T ht.smooth ht.bound ht.first _
      (K.boundary_integrable h E _ _ (K.src e))).2
  · exact (cap_work_limit _ _ _ _ T ht.smooth ht.bound ht.second _
      (K.boundary_integrable h E _ _ (K.tgt e))).2

lemma cap_integrability (e : ι) (q : (K.gap e).Profile)
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    (h : K.IsFluidField ut Gt tr) (E : M3) :
    SurfaceRegular (K.gap e).ai
      (capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress) ∧
    SurfaceRegular (K.gap e).aj
      (capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress) ∧
    Integrable (fun ν =>
      ⟪capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress ν,
        boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e)) ν⟫)
      sphereMeasure ∧
    Integrable (fun ν =>
      ⟪capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress ν,
        boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)) ν⟫)
      sphereMeasure := by
  obtain ⟨T, ht⟩ := K.smooth_stress_sequence e q
  refine ⟨cap_regular_of_limit _ _ _ _ T ht.smooth ht.bound ht.first,
    cap_regular_of_limit _ _ _ _ T ht.smooth ht.bound ht.second, ?_, ?_⟩
  · exact (cap_work_limit _ _ _ _ T ht.smooth ht.bound ht.first _
      (K.boundary_integrable h E _ _ (K.src e))).1
  · exact (cap_work_limit _ _ _ _ T ht.smooth ht.bound ht.second _
      (K.boundary_integrable h E _ _ (K.tgt e))).1

lemma stress_green (hd : K.LensesDisjoint) (e : ι)
    (q : (K.gap e).Profile) {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} (h : K.IsFluidField ut Gt tr) (E : M3) :
    (∫ x in (K.gap e).lens, frob (q.stress x) (E + Gt x)) =
      -(surfaceWork (K.gap e).ai
          (capLoad (K.gap e).ci (K.gap e).ai (K.gap e).capi q.stress)
          (boundaryValue E (K.gap e).ci (K.gap e).ai (tr (K.src e))) +
        surfaceWork (K.gap e).aj
          (capLoad (K.gap e).cj (K.gap e).aj (K.gap e).capj q.stress)
          (boundaryValue E (K.gap e).cj (K.gap e).aj (tr (K.tgt e)))) := by
  obtain ⟨T, hT⟩ := K.stress_approximation hd e q h E
  have hb := (hT.first_limit.add hT.second_limit).neg
  apply tendsto_nhds_unique hT.volume_limit
  exact hb.congr' (Eventually.of_forall fun n =>
    (K.smooth_green hd e q h E (T n) (hT.tests n)).symm)

/-- Work of the stress field of one lens on an admissible flow: by exact equilibrium it is the axial
force times the rate at which the centers separate, corrected by the slip on the two caps. -/
theorem lens_work (hd : K.LensesDisjoint) (e : ι) (q : (K.gap e).Profile) {sl : Fin N → ℝ} {E : M3}
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsSlipField sl E ut Gt tr Vel om) :
    (∫ x in (K.gap e).lens, frob (q.stress x) (symPart (E + Gt x)))
      + sphereInt (K.gap e).ci (K.gap e).ai ((K.gap e).capi.indicator fun x =>
          ⟪mulV (q.stress x) ((K.gap e).ai⁻¹ • (x - (K.gap e).ci)),
            K.slipVel E tr Vel om (K.src e) ((K.gap e).ai⁻¹ • (x - (K.gap e).ci))⟫)
      + sphereInt (K.gap e).cj (K.gap e).aj ((K.gap e).capj.indicator fun x =>
          ⟪mulV (q.stress x) ((K.gap e).aj⁻¹ • (x - (K.gap e).cj)),
            K.slipVel E tr Vel om (K.tgt e) ((K.gap e).aj⁻¹ • (x - (K.gap e).cj))⟫)
      = -q.force * ⟪K.dir e, Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e)) - Vel (K.src e)⟫ := by
  obtain ⟨hti, htj, hvi, hvj⟩ := K.cap_integrability e q h.field E
  have hi := K.first_cap_work e q E tr Vel om hti hvi
  have hj := K.second_cap_work e q E tr Vel om htj hvj
  have hg := K.stress_green hd e q h.field E
  have hs (x : E3) : frob (q.stress x) (symPart (E + Gt x)) =
      frob (q.stress x) (E + Gt x) :=
    frob_sym_right _ _ ((thm2_i_regular q).1 x)
  simp_rw [hs]
  rw [hg, hi, hj, inner_sub_right]
  ring

end Network

end SuspensionViscosity
