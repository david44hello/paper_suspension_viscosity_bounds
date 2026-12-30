-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Theorem 4 (ii): the bounds over the Coulomb cone
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

section Cone

variable {ι : Type*} [Fintype ι] (K : ContactNetwork ι)

private lemma sum3 (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma dot3 (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  first
  | change (∑ i : Fin 3, y i * x i) = _
  | change (∑ i : Fin 3, x i * y i) = _
  rw [sum3]
  ring

private lemma norm3 (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot3]
  ring

private lemma trace3 (M : M3) :
    M.trace = M 0 0 + M 1 1 + M 2 2 := by
  simp [Matrix.trace, sum3]

private def vec3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

private lemma le_of_square {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra! hab
  have hp := mul_pos (sub_pos.mpr hab) (show 0 < a + b by linarith)
  linarith

private lemma eq_of_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b :=
  le_antisymm (le_of_square hb h.le) (le_of_square ha h.ge)

private lemma norm_vec3 (x y z r : ℝ) (hr : 0 ≤ r)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = r ^ 2) :
    ‖vec3 x y z‖ = r := by
  apply eq_of_square (norm_nonneg _) hr
  rw [norm3]
  exact h

private def wt (e : ι) : ℝ := K.V⁻¹ * (K.len e * K.fn e)

private def tang (e : ι) : E3 := (K.fn e)⁻¹ • K.ft e

private def arm (e : ι) : E3 := K.n e - tang K e

private def comp (n u : E3) (i j : Fin 3) : ℝ :=
  (n i * u j + n j * u i) / 2

private lemma wt_nonneg (e : ι) : 0 ≤ wt K e :=
  mul_nonneg (inv_nonneg.mpr K.V_pos.le)
    (mul_nonneg (K.len_pos e).le (K.fn_nonneg e))

private lemma tang_scale (e : ι) : K.fn e • tang K e = K.ft e := by
  rcases (K.fn_nonneg e).eq_or_lt with he | he
  · have hc := K.coulomb e
    rw [← he, mul_zero] at hc
    have hz : K.ft e = 0 := norm_le_zero_iff.mp hc
    rw [← he, zero_smul, hz]
  · rw [tang, smul_smul, mul_inv_cancel₀ he.ne', one_smul]

private lemma tang_perp (e : ι) : ⟪tang K e, K.n e⟫ = 0 := by
  rw [tang, real_inner_smul_left, K.ft_perp, mul_zero]

private lemma tang_bound (e : ι) : ‖tang K e‖ ≤ K.mup := by
  rcases (K.fn_nonneg e).eq_or_lt with he | he
  · simpa [tang, ← he] using K.mup_nonneg
  · have hc := mul_le_mul_of_nonneg_left (K.coulomb e) (inv_nonneg.mpr he.le)
    rw [mul_left_comm, inv_mul_cancel₀ he.ne', mul_one] at hc
    rw [tang, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr he.le)]
    exact hc

private lemma normal_arm (e : ι) : ⟪K.n e, arm K e⟫ = 1 := by
  have ht : ⟪K.n e, tang K e⟫ = 0 := by
    rw [real_inner_comm, tang_perp]
  rw [arm, inner_sub_right, ht, real_inner_self_eq_norm_sq, K.n_unit]
  norm_num

private lemma arm_sq (e : ι) : ‖arm K e‖ ^ 2 ≤ 1 + K.mup ^ 2 := by
  have ht : ⟪K.n e, tang K e⟫ = 0 := by
    rw [real_inner_comm, tang_perp]
  have hc := pow_le_pow_left₀ (norm_nonneg _) (tang_bound K e) 2
  rw [← real_inner_self_eq_norm_sq]
  simp only [arm, inner_sub_left, inner_sub_right, ht, tang_perp,
    real_inner_self_eq_norm_sq, K.n_unit]
  linarith

private lemma arm_bound (e : ι) : ‖arm K e‖ ≤ Real.sqrt (1 + K.mup ^ 2) := by
  apply le_of_square (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact arm_sq K e

private lemma force_coord (e : ι) (i : Fin 3) :
    K.force e i = -K.fn e * arm K e i := by
  have ht : K.fn e * tang K e i = K.ft e i := by
    simpa using congrArg (fun v : E3 => v i) (tang_scale K e)
  simp [ContactNetwork.force, arm]
  linarith only [ht]

private lemma aEntry (i j : Fin 3) :
    K.A i j = ∑ e, wt K e * comp (K.n e) (arm K e) i j := by
  have hr : K.roll j i = -K.roll i j := by
    simpa using congrArg (fun M : M3 => M i j) K.roll_asymm
  simp only [ContactNetwork.A, symPart, ContactNetwork.stress,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.sum_apply, outer, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
    force_coord, hr]
  rw [add_add_add_comm, add_neg_cancel, add_zero]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold wt comp
  ring

private lemma anEntry (i j : Fin 3) :
    K.An i j = ∑ e, wt K e * (K.n e i * K.n e j) := by
  simp only [ContactNetwork.An, Matrix.smul_apply, Matrix.sum_apply, outer,
    Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold wt
  ring

private lemma aSymm (i j : Fin 3) : K.A i j = K.A j i := by
  rw [aEntry, aEntry]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [comp, add_comm]

private lemma shear_A : K.shear = -K.A 0 1 := by
  simp [ContactNetwork.shear, ContactNetwork.A]

private lemma mass : 3 * K.pressure = ∑ e, wt K e := by
  unfold ContactNetwork.pressure
  rw [show 3 * (K.A.trace / 3) = K.A.trace by ring, trace3]
  simp only [aEntry, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hu := normal_arm K e
  rw [dot3] at hu
  unfold comp
  linear_combination wt K e * hu

private lemma zero_weights (hz : ∑ e, wt K e = 0) (e : ι) : wt K e = 0 := by
  apply le_antisymm _ (wt_nonneg K e)
  have h := Finset.single_le_sum (f := wt K)
    (fun i _ => wt_nonneg K i) (Finset.mem_univ e)
  exact h.trans hz.le

/-- The contact pressure is nonnegative, and `A = 0` if it vanishes. -/
theorem thm4_ii_pressure : 0 ≤ K.pressure ∧ (K.pressure = 0 → K.A = 0) := by
  have hm := mass K
  have hn : 0 ≤ ∑ e, wt K e := Finset.sum_nonneg fun e _ => wt_nonneg K e
  constructor
  · linarith
  · intro hp
    have hz : ∑ e, wt K e = 0 := by linarith
    apply Matrix.ext
    intro i j
    simp [aEntry, zero_weights K hz]

private lemma quad_sum (v : E3) :
    quad K.A v = ∑ e, wt K e * (⟪v, K.n e⟫ * ⟪v, arm K e⟫) := by
  simp only [quad, sum3, aEntry, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [comp, dot3]
  ring

private lemma reflection_bound (e : ι) (v : E3) :
    |2 * ⟪v, K.n e⟫ * ⟪v, arm K e⟫ - ‖v‖ ^ 2| ≤
      Real.sqrt (1 + K.mup ^ 2) * ‖v‖ ^ 2 := by
  have hc : ⟪K.n e, v⟫ = ⟪v, K.n e⟫ := real_inner_comm _ _
  let w : E3 := (2 * ⟪v, K.n e⟫) • v - (‖v‖ ^ 2) • K.n e
  have hw : ‖w‖ = ‖v‖ ^ 2 := by
    apply eq_of_square (norm_nonneg _) (sq_nonneg _)
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hc]
    simp only [real_inner_self_eq_norm_sq, K.n_unit]
    ring
  have heq :
      2 * ⟪v, K.n e⟫ * ⟪v, arm K e⟫ - ‖v‖ ^ 2 = ⟪w, arm K e⟫ := by
    simp only [w, inner_sub_left, real_inner_smul_left, normal_arm]
    ring
  rw [heq]
  calc
    _ ≤ ‖w‖ * ‖arm K e‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * Real.sqrt (1 + K.mup ^ 2) :=
      mul_le_mul_of_nonneg_left (arm_bound K e) (norm_nonneg _)
    _ = _ := by rw [hw, mul_comm]

private lemma quad_bounds (v : E3) :
    (1 - Real.sqrt (1 + K.mup ^ 2)) / 2 * (3 * K.pressure) * ‖v‖ ^ 2 ≤ quad K.A v ∧
    quad K.A v ≤ (1 + Real.sqrt (1 + K.mup ^ 2)) / 2 * (3 * K.pressure) * ‖v‖ ^ 2 := by
  rw [mass, quad_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun e _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (abs_le.mp (reflection_bound K e v)).1 (wt_nonneg K e)
    linarith only [h]
  · refine Finset.sum_le_sum fun e _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (abs_le.mp (reflection_bound K e v)).2 (wt_nonneg K e)
    linarith only [h]

private lemma quad_sub (A B : M3) (v : E3) :
    quad (A - B) v = quad A v - quad B v := by
  simp only [quad, sum3, Matrix.sub_apply]
  ring

private lemma quad_identity (c : ℝ) (v : E3) :
    quad (c • (1 : M3)) v = c * ‖v‖ ^ 2 := by
  rw [norm3]
  simp [quad, sum3, Matrix.one_apply]
  <;> ring

private lemma psd_of_quad (M : M3) (hs : ∀ i j, M i j = M j i)
    (hq : ∀ v : E3, 0 ≤ quad M v) : M.PosSemidef := by
  try rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    apply Matrix.ext
    intro i j
    simpa using hs j i
  · intro x
    have hx := hq (WithLp.toLp 2 x)
    simp [quad, sum3, Matrix.mulVec, dotProduct] at hx ⊢
    <;> linarith only [hx]

/-- Eq. (2.25): the two spectral bounds. -/
theorem thm4_ii_spectral :
    (K.A - ((1 - Real.sqrt (1 + K.mup ^ 2)) / 2 * (3 * K.pressure)) • (1 : M3)).PosSemidef ∧
    (((1 + Real.sqrt (1 + K.mup ^ 2)) / 2 * (3 * K.pressure)) • (1 : M3) - K.A).PosSemidef := by
  constructor
  · apply psd_of_quad
    · intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [aSymm K i j]
      simp [eq_comm]
    · intro v
      rw [quad_sub, quad_identity]
      exact sub_nonneg.mpr (quad_bounds K v).1
  · apply psd_of_quad
    · intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [aSymm K i j]
      simp [eq_comm]
    · intro v
      rw [quad_sub, quad_identity]
      exact sub_nonneg.mpr (quad_bounds K v).2

private lemma weighted_sq (f : ι → ℝ) :
    (∑ e, wt K e * f e) ^ 2 ≤ (∑ e, wt K e) * ∑ e, wt K e * f e ^ 2 := by
  have hs (e : ι) : Real.sqrt (wt K e) ^ 2 = wt K e :=
    Real.sq_sqrt (wt_nonneg K e)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun e => Real.sqrt (wt K e)) (fun e => Real.sqrt (wt K e) * f e)
  simpa only [← mul_assoc, ← sq, mul_pow, hs] using h

private lemma weighted_pair (f g : ι → ℝ) :
    (∑ e, wt K e * f e) ^ 2 + (∑ e, wt K e * g e) ^ 2 ≤
      (∑ e, wt K e) * ∑ e, wt K e * (f e ^ 2 + g e ^ 2) := by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (weighted_sq K f) (weighted_sq K g)

private lemma weighted_upper (f : ι → ℝ) (c : ℝ) (h : ∀ e, f e ≤ c) :
    (∑ e, wt K e) * ∑ e, wt K e * f e ≤ c * (3 * K.pressure) ^ 2 := by
  have hw : 0 ≤ ∑ e, wt K e := Finset.sum_nonneg fun e _ => wt_nonneg K e
  calc
    _ ≤ (∑ e, wt K e) * ∑ e, wt K e * c := by
      apply mul_le_mul_of_nonneg_left _ hw
      exact Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (h e) (wt_nonneg K e)
    _ = _ := by rw [← Finset.sum_mul, mass]; ring

set_option maxHeartbeats 800000 in
private lemma comp_sq (n u : E3) :
    (∑ i, ∑ j, comp n u i j ^ 2) =
      (‖n‖ ^ 2 * ‖u‖ ^ 2 + ⟪n, u⟫ ^ 2) / 2 := by
  simp only [sum3, comp, norm3, dot3]
  ring

private lemma frob_bound_sq :
    frob K.A K.A ≤ (1 + K.mup ^ 2 / 2) * (3 * K.pressure) ^ 2 := by
  let f : ι → ℝ := fun e => ∑ i, ∑ j, comp (K.n e) (arm K e) i j ^ 2
  have hf (e : ι) : f e ≤ 1 + K.mup ^ 2 / 2 := by
    unfold f
    rw [comp_sq, normal_arm, K.n_unit]
    linarith only [arm_sq K e]
  calc
    frob K.A K.A = ∑ i, ∑ j, (K.A i j) ^ 2 := by simp [frob, sq]
    _ ≤ ∑ i, ∑ j, (∑ e, wt K e) *
          ∑ e, wt K e * comp (K.n e) (arm K e) i j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [aEntry]
      exact weighted_sq K (fun e => comp (K.n e) (arm K e) i j)
    _ = (∑ e, wt K e) * ∑ e, wt K e * f e := by
      simp only [f, sum3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    _ ≤ _ := weighted_upper K f _ hf

private lemma dev_neg_sq (M : M3) :
    frob (devPart (-M)) (devPart (-M)) = frob M M - M.trace ^ 2 / 3 := by
  simp [frob, devPart, trace3, sum3, Matrix.one_apply]
  <;> ring

private lemma dev_stress_sq :
    frob (devPart (symPart K.stress)) (devPart (symPart K.stress)) =
      frob K.A K.A - (3 * K.pressure) ^ 2 / 3 := by
  have ht : K.A.trace = 3 * K.pressure := by
    unfold ContactNetwork.pressure
    ring
  have ha : symPart K.stress = -K.A := by simp [ContactNetwork.A]
  rw [ha, dev_neg_sq, ht]

private lemma sqrt_bound {x c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hx : x ≤ c * p ^ 2) : Real.sqrt x ≤ Real.sqrt c * p := by
  calc
    _ ≤ Real.sqrt (c * p ^ 2) := Real.sqrt_le_sqrt hx
    _ = _ := by rw [Real.sqrt_mul hc, Real.sqrt_sq hp]

/-- Eq. (2.26): the two bounds in the Frobenius norm. -/
theorem thm4_ii_frobenius :
    normF K.A ≤ Real.sqrt (1 + K.mup ^ 2 / 2) * (3 * K.pressure) ∧
    normF (devPart (symPart K.stress)) ≤ Real.sqrt (2 / 3 + K.mup ^ 2 / 2) * (3 * K.pressure) := by
  have hp := (thm4_ii_pressure K).1
  have hp' : 0 ≤ 3 * K.pressure := by positivity
  constructor
  · exact sqrt_bound (by positivity) hp' (frob_bound_sq K)
  · unfold normF
    apply sqrt_bound (by positivity) hp'
    rw [dev_stress_sq]
    linarith only [frob_bound_sq K]

private lemma planar_bound (e : ι) :
    (K.n e 0 * arm K e 1 + K.n e 1 * arm K e 0) ^ 2 +
      (K.n e 1 * arm K e 1 - K.n e 0 * arm K e 0) ^ 2 ≤ 1 + K.mup ^ 2 := by
  have hn : K.n e 0 ^ 2 + K.n e 1 ^ 2 ≤ 1 := by
    have h := norm3 (K.n e)
    rw [K.n_unit] at h
    linarith only [h, sq_nonneg (K.n e 2)]
  have hu : arm K e 0 ^ 2 + arm K e 1 ^ 2 ≤ 1 + K.mup ^ 2 := by
    have h := arm_sq K e
    rw [norm3] at h
    linarith only [h, sq_nonneg (arm K e 2)]
  calc
    _ = (K.n e 0 ^ 2 + K.n e 1 ^ 2) *
        (arm K e 0 ^ 2 + arm K e 1 ^ 2) := by ring
    _ ≤ 1 * (1 + K.mup ^ 2) :=
      mul_le_mul hn hu (by positivity) (by norm_num)
    _ = _ := one_mul _

/-- Eq. (2.27): the bound for the shear stress and the first normal stress difference. -/
theorem thm4_ii_disk :
    Real.sqrt (K.shear ^ 2 + K.N1 ^ 2 / 4) ≤ 3 / 2 * Real.sqrt (1 + K.mup ^ 2) * K.pressure := by
  let f : ι → ℝ := fun e => K.n e 0 * arm K e 1 + K.n e 1 * arm K e 0
  let g : ι → ℝ := fun e => K.n e 1 * arm K e 1 - K.n e 0 * arm K e 0
  have hf : -2 * K.shear = ∑ e, wt K e * f e := by
    rw [shear_A, aEntry, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold f comp
    ring
  have hg : K.N1 = ∑ e, wt K e * g e := by
    rw [ContactNetwork.N1, aEntry, aEntry, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold g comp
    ring
  have hb := (weighted_pair K f g).trans
    (weighted_upper K (fun e => f e ^ 2 + g e ^ 2) (1 + K.mup ^ 2)
      (fun e => planar_bound K e))
  rw [← hf, ← hg] at hb
  have hp := (thm4_ii_pressure K).1
  apply le_of_square (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hb]

private def simpleNet (m : ℝ) (hm : 0 ≤ m) (n t : ι → E3)
    (hn : ∀ e, ‖n e‖ = 1) (ht : ∀ e, ‖t e‖ = m)
    (hp : ∀ e, ⟪t e, n e⟫ = 0) : ContactNetwork ι where
  V := 1
  V_pos := by norm_num
  mup := m
  mup_nonneg := hm
  len := fun _ => 1
  len_pos := fun _ => by norm_num
  n := n
  n_unit := hn
  fn := fun _ => 1
  fn_nonneg := fun _ => by norm_num
  ft := t
  ft_perp := hp
  coulomb := by intro e; rw [ht, mul_one]
  roll := 0
  roll_asymm := by simp

private lemma eigen_coords (m : ℝ) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      x ^ 2 + m * x * y = (1 + Real.sqrt (1 + m ^ 2)) / 2 := by
  let c := 1 + Real.sqrt (1 + m ^ 2)
  let r := Real.sqrt (c ^ 2 + m ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hr : 0 < r := by unfold r; positivity
  have hc2 : c ^ 2 = 2 * c + m ^ 2 := by
    unfold c
    linarith only [Real.sq_sqrt (show 0 ≤ 1 + m ^ 2 by positivity)]
  have hr2 : r ^ 2 = c ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨c / r, m / r, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
  · change (c / r) ^ 2 + m * (c / r) * (m / r) = c / 2
    calc
      _ = (c ^ 2 + m ^ 2 * c) / r ^ 2 := by ring
      _ = c / 2 := by
        apply (div_eq_iff (by positivity : r ^ 2 ≠ 0)).mpr
        rw [hr2]
        linear_combination (-c / 2) * hc2

set_option maxHeartbeats 1000000 in
/-- The bounds (2.25) to (2.27) are attained, for every friction coefficient, by one contact with
`|f^t| = μ_p f^n`. -/
theorem thm4_ii_sharp (mup : ℝ) (h : 0 ≤ mup) :
    (∃ K : ContactNetwork (Fin 1), K.mup = mup ∧ 0 < K.pressure ∧
      ‖K.ft 0‖ = mup * K.fn 0 ∧
      IsMinEigenvalue K.A ((1 - Real.sqrt (1 + mup ^ 2)) / 2 * (3 * K.pressure)) ∧
      (∃ v : E3, ‖v‖ = 1 ∧ quad K.A v = (1 + Real.sqrt (1 + mup ^ 2)) / 2 * (3 * K.pressure)) ∧
      normF K.A = Real.sqrt (1 + mup ^ 2 / 2) * (3 * K.pressure) ∧
      normF (devPart (symPart K.stress)) = Real.sqrt (2 / 3 + mup ^ 2 / 2) * (3 * K.pressure) ∧
      Real.sqrt (K.shear ^ 2 + K.N1 ^ 2 / 4) = 3 / 2 * Real.sqrt (1 + mup ^ 2) * K.pressure) := by
  have hn : ‖vec3 1 0 0‖ = 1 := norm_vec3 _ _ _ _ (by norm_num) (by norm_num)
  have ht : ‖vec3 0 mup 0‖ = mup := norm_vec3 _ _ _ _ h (by ring)
  have ho : ⟪vec3 0 mup 0, vec3 1 0 0⟫ = 0 := by
    simp [dot3, vec3]
  let L : ContactNetwork (Fin 1) := simpleNet mup h
    (fun _ => vec3 1 0 0) (fun _ => vec3 0 mup 0)
    (fun _ => hn) (fun _ => ht) (fun _ => ho)
  have hw (e : Fin 1) : wt L e = 1 := by simp [wt, L, simpleNet]
  have hu (e : Fin 1) : arm L e = vec3 1 0 0 - vec3 0 mup 0 := by
    simp [arm, tang, L, simpleNet]
  have hnormal (e : Fin 1) : L.n e = vec3 1 0 0 := rfl
  have hm : 3 * L.pressure = 1 := by
    rw [mass]
    simp [hw, Fin.sum_univ_succ]
  have ha (i j : Fin 3) :
      L.A i j = comp (vec3 1 0 0) (vec3 1 0 0 - vec3 0 mup 0) i j := by
    rw [aEntry]
    simp [hw, hu, hnormal, Fin.sum_univ_succ]
  have hq (x y : ℝ) : quad L.A (vec3 x y 0) = x ^ 2 - mup * x * y := by
    simp [quad, sum3, ha, comp, vec3]
    <;> ring
  have hF : frob L.A L.A = 1 + mup ^ 2 / 2 := by
    simp [frob, sum3, ha, comp, vec3]
    <;> ring
  have hs : L.shear = mup / 2 := by
    rw [shear_A, ha]
    simp [comp, vec3]
    <;> ring
  have hd : L.N1 = -1 := by
    rw [ContactNetwork.N1, ha, ha]
    norm_num [comp, vec3]
  obtain ⟨x, y, hxy, heig⟩ := eigen_coords mup
  refine ⟨L, rfl, by linarith only [hm], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖vec3 0 mup 0‖ = mup * 1
    rw [ht, mul_one]
  · constructor
    · refine ⟨vec3 y x 0, norm_vec3 _ _ _ _ (by norm_num) ?_, ?_⟩
      · linarith only [hxy]
      · rw [hm, hq]
        linarith only [hxy, heig]
    · rintro z ⟨v, hv, rfl⟩
      have hb := (quad_bounds L v).1
      rw [hv, one_pow, mul_one] at hb
      exact hb
  · refine ⟨vec3 x (-y) 0, norm_vec3 _ _ _ _ (by norm_num) ?_, ?_⟩
    · linarith only [hxy]
    · rw [hq, hm]
      linarith only [heig]
  · rw [normF, hF, hm, mul_one]
  · rw [normF, dev_stress_sq, hF, hm, mul_one]
    congr 1
    ring
  · have hp : L.pressure = 1 / 3 := by linarith only [hm]
    rw [hs, hd, hp]
    rw [show (mup / 2) ^ 2 + (-1 : ℝ) ^ 2 / 4 =
      (1 + mup ^ 2) * (1 / 2 : ℝ) ^ 2 by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring

/-- Eq. (2.28): a negative eigenvalue of the contact stress certifies friction. -/
theorem thm4_ii_certificate (lam : ℝ) (hlam : IsMinEigenvalue K.A lam) (hP : 0 < K.pressure)
    (hneg : lam < 0) :
    2 * Real.sqrt (-lam / (3 * K.pressure) * (1 + -lam / (3 * K.pressure))) ≤ K.mup ∧
    0 < 2 * Real.sqrt (-lam / (3 * K.pressure) * (1 + -lam / (3 * K.pressure))) := by
  obtain ⟨v, hv, he⟩ := hlam.1
  have hl := (quad_bounds K v).1
  rw [hv, one_pow, mul_one, ← he] at hl
  let x := -lam / (3 * K.pressure)
  have hx : 0 < x := div_pos (neg_pos.mpr hneg) (by positivity)
  have hx' : x ≤ (Real.sqrt (1 + K.mup ^ 2) - 1) / 2 := by
    unfold x
    apply (div_le_iff₀ (by positivity : 0 < 3 * K.pressure)).mpr
    linarith only [hl]
  have h1 : 2 * x + 1 ≤ Real.sqrt (1 + K.mup ^ 2) := by linarith
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * x + 1) h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  change 2 * Real.sqrt (x * (1 + x)) ≤ K.mup ∧ 0 < 2 * Real.sqrt (x * (1 + x))
  constructor
  · apply le_of_square K.mup_nonneg
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [h2]
  · positivity

private lemma shear_sum :
    2 * (K.shear + K.An 0 1) =
      ∑ e, wt K e * (tang K e 0 * K.n e 1 + tang K e 1 * K.n e 0) := by
  rw [shear_A, aEntry, anEntry, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [comp, arm]
  <;> ring

private lemma fabric_one (e : ι) :
    (tang K e 0 * K.n e 1 + tang K e 1 * K.n e 0) ^ 2 +
      (K.mup * (2 * (K.n e 0 * K.n e 1))) ^ 2 ≤
        K.mup ^ 2 * (K.n e 0 ^ 2 + K.n e 1 ^ 2) := by
  let n := K.n e
  let t := tang K e
  let b := vec3 (n 1) (n 0) 0
  let d := 2 * (n 0 * n 1)
  let r := b - d • n
  have hn : ‖n‖ = 1 := K.n_unit e
  have ht : ⟪t, n⟫ = 0 := tang_perp K e
  have hb : ‖b‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by
    simp [norm3, b, vec3]
    <;> ring
  have hbn : ⟪b, n⟫ = d := by
    simp [dot3, b, vec3, d]
    <;> ring
  have hnb : ⟪n, b⟫ = d := by rw [real_inner_comm, hbn]
  have hr : ‖r‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 - d ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hbn, hnb]
    simp only [real_inner_self_eq_norm_sq, hn, hb]
    ring
  have htr : ⟪t, r⟫ = t 0 * n 1 + t 1 * n 0 := by
    rw [show r = b - d • n from rfl, inner_sub_right, real_inner_smul_right, ht]
    simp [dot3, b, vec3]
  have hcs := (abs_real_inner_le_norm t r).trans
    (mul_le_mul_of_nonneg_right (tang_bound K e) (norm_nonneg r))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, htr, mul_pow, hr] at hsq
  change (t 0 * n 1 + t 1 * n 0) ^ 2 + (K.mup * d) ^ 2 ≤
    K.mup ^ 2 * (n 0 ^ 2 + n 1 ^ 2)
  linarith only [hsq]

/-- Eq. (2.29): the bound for the shear stress if the part of the normal forces is known. -/
theorem thm4_ii_fabric :
    4 * (K.shear + K.An 0 1) ^ 2 ≤
      K.mup ^ 2 * (3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2) := by
  let f : ι → ℝ := fun e => tang K e 0 * K.n e 1 + tang K e 1 * K.n e 0
  let g : ι → ℝ := fun e => K.mup * (2 * (K.n e 0 * K.n e 1))
  have hf : 2 * (K.shear + K.An 0 1) = ∑ e, wt K e * f e := shear_sum K
  have hg : 2 * K.mup * K.An 0 1 = ∑ e, wt K e * g e := by
    rw [anEntry, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold g
    ring
  have hb : (∑ e, wt K e * (f e ^ 2 + g e ^ 2)) ≤
      K.mup ^ 2 * (K.An 0 0 + K.An 1 1) := by
    rw [anEntry, anEntry, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have h := mul_le_mul_of_nonneg_left (fabric_one K e) (wt_nonneg K e)
    unfold f g
    linarith only [h]
  have hw : 0 ≤ ∑ e, wt K e := Finset.sum_nonneg fun e _ => wt_nonneg K e
  have hc := (weighted_pair K f g).trans (mul_le_mul_of_nonneg_left hb hw)
  rw [← hf, ← hg, ← mass] at hc
  linarith only [hc]

/-- The friction certificate that follows from (2.29). -/
theorem thm4_ii_fabric_certificate
    (hden : 0 < 3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2) :
    2 * |K.shear + K.An 0 1| /
      Real.sqrt (3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2) ≤ K.mup := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 hden)).mpr
  apply le_of_square (mul_nonneg K.mup_nonneg (Real.sqrt_nonneg _))
  rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hden.le]
  linarith only [thm4_ii_fabric K]

/-- For an isotropic normal part, `A^n = Π^c I`, the shear stress is at most `√(3/2) μ_p Π^c`. -/
theorem thm4_ii_isotropic (hiso : K.An = K.pressure • (1 : M3)) :
    |K.shear| ≤ Real.sqrt (3 / 2) * K.mup * K.pressure := by
  have h00 : K.An 0 0 = K.pressure := by rw [hiso]; simp
  have h11 : K.An 1 1 = K.pressure := by rw [hiso]; simp
  have h01 : K.An 0 1 = 0 := by rw [hiso]; simp [Matrix.one_apply]
  have hb := thm4_ii_fabric K
  rw [h00, h11, h01] at hb
  have hp := (thm4_ii_pressure K).1
  have hm := K.mup_nonneg
  apply le_of_square (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  linarith only [hb]

private def fourNormals (a b : ℝ) : Fin 4 → E3 :=
  ![vec3 a 0 b, vec3 (-a) 0 b, vec3 0 a b, vec3 0 (-a) b]

private def fourTangents (m : ℝ) : Fin 4 → E3 :=
  ![vec3 0 m 0, vec3 0 (-m) 0, vec3 m 0 0, vec3 (-m) 0 0]

private lemma four_unit (a b : ℝ) (ha : a ^ 2 = 2 / 3) (hb : b ^ 2 = 1 / 3)
    (e : Fin 4) : ‖fourNormals a b e‖ = 1 := by
  apply eq_of_square (norm_nonneg _) (by norm_num)
  rw [norm3]
  fin_cases e <;> norm_num [fourNormals, vec3] <;> linarith only [ha, hb]

private lemma four_tangent_norm (m : ℝ) (hm : 0 ≤ m) (e : Fin 4) :
    ‖fourTangents m e‖ = m := by
  apply eq_of_square (norm_nonneg _) hm
  rw [norm3]
  fin_cases e <;> norm_num [fourTangents, vec3] <;> ring

private lemma four_perp (a b m : ℝ) (e : Fin 4) :
    ⟪fourTangents m e, fourNormals a b e⟫ = 0 := by
  rw [dot3]
  fin_cases e <;> norm_num [fourTangents, fourNormals, vec3]

private lemma four_sum (a b : ℝ) :
    ∑ e, fourNormals a b e = vec3 0 0 (4 * b) := by
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_succ, fourNormals, vec3] <;> ring

private lemma four_an (a b : ℝ) (ha : a ^ 2 = 2 / 3) (hb : b ^ 2 = 1 / 3)
    (i j : Fin 3) :
    (∑ e, fourNormals a b e i * fourNormals a b e j) =
      ((4 / 3 : ℝ) • (1 : M3)) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, fourNormals, vec3, Matrix.one_apply] <;>
    linarith only [ha, hb]

private lemma four_shear (a b m : ℝ) :
    (∑ e, (fourTangents m e 0 * fourNormals a b e 1 +
      fourTangents m e 1 * fourNormals a b e 0)) = 4 * a * m := by
  simp [Fin.sum_univ_succ, fourNormals, fourTangents, vec3]
  <;> ring

set_option maxHeartbeats 1000000 in
/-- The isotropic bound is attained by four contacts of equal weight with the normals
`(±√(2/3), 0, 1/√3)`, `(0, ±√(2/3), 1/√3)` and `|f^t| = μ_p f^n`. The normals add up to
`(0, 0, 4/√3)`, so this network is not in equilibrium. -/
theorem thm4_ii_isotropic_sharp (mup : ℝ) (h : 0 ≤ mup) :
    ∃ K : ContactNetwork (Fin 4), K.mup = mup ∧
      (∀ e, K.len e * K.fn e = K.len 0 * K.fn 0) ∧ 0 < K.fn 0 ∧
      K.n 0 = WithLp.toLp 2 ![Real.sqrt (2 / 3), 0, 1 / Real.sqrt 3] ∧
      K.n 1 = WithLp.toLp 2 ![-Real.sqrt (2 / 3), 0, 1 / Real.sqrt 3] ∧
      K.n 2 = WithLp.toLp 2 ![0, Real.sqrt (2 / 3), 1 / Real.sqrt 3] ∧
      K.n 3 = WithLp.toLp 2 ![0, -Real.sqrt (2 / 3), 1 / Real.sqrt 3] ∧
      ∑ e, K.n e = WithLp.toLp 2 ![0, 0, 4 / Real.sqrt 3] ∧
      (∀ e, ‖K.ft e‖ = mup * K.fn e) ∧
      K.An = K.pressure • (1 : M3) ∧ 0 < K.pressure ∧
      |K.shear| = Real.sqrt (3 / 2) * mup * K.pressure := by
  let a := Real.sqrt (2 / 3)
  let b := 1 / Real.sqrt 3
  have ha : a ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = 1 / 3 := by
    unfold b
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  let L := simpleNet mup h (fourNormals a b) (fourTangents mup)
    (four_unit a b ha hb) (four_tangent_norm mup h) (four_perp a b mup)
  have hw (e : Fin 4) : wt L e = 1 := by simp [wt, L, simpleNet]
  have hn (e : Fin 4) : L.n e = fourNormals a b e := rfl
  have ht (e : Fin 4) : tang L e = fourTangents mup e := by
    simp [tang, L, simpleNet]
  have hm : 3 * L.pressure = 4 := by
    rw [mass]
    norm_num [hw, Fin.sum_univ_succ]
  have hp : L.pressure = 4 / 3 := by linarith only [hm]
  have hAn : L.An = L.pressure • (1 : M3) := by
    apply Matrix.ext
    intro i j
    rw [anEntry, hp]
    simp only [hw, hn, one_mul]
    exact four_an a b ha hb i j
  have h01 : L.An 0 1 = 0 := by rw [hAn]; simp [Matrix.one_apply]
  have hs : L.shear = 2 * a * mup := by
    have hs' := shear_sum L
    simp only [hw, hn, ht, one_mul, h01, add_zero] at hs'
    rw [four_shear] at hs'
    linarith only [hs']
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt (3 / 2) = 3 / 2 * a := by
    apply eq_of_square (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_pow, ha]
    norm_num
  refine ⟨L, rfl, fun _ => rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, hAn, ?_, ?_⟩
  · change (0 : ℝ) < 1
    norm_num
  · change (∑ e, fourNormals a b e) = vec3 0 0 (4 / Real.sqrt 3)
    rw [four_sum]
    have he : 4 * b = 4 / Real.sqrt 3 := by unfold b; ring
    rw [he]
  · intro e
    change ‖fourTangents mup e‖ = mup * 1
    rw [four_tangent_norm mup h, mul_one]
  · linarith only [hp]
  · rw [hs, abs_of_nonneg (by positivity : 0 ≤ 2 * a * mup), hsqrt, hp]
    ring

private lemma fixed_an (v : E3) (hv : ∀ e, K.n e = v) (i j : Fin 3) :
    K.An i j = 3 * K.pressure * (v i * v j) := by
  rw [anEntry, mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hv]

private lemma fabric_zero
    (hz : 3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2 = 0) :
    K.shear + K.An 0 1 = 0 := by
  have h := thm4_ii_fabric K
  rw [hz, mul_zero] at h
  have hs : (K.shear + K.An 0 1) ^ 2 = 0 :=
    le_antisymm (by linarith only [h]) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hs

/-- The two degenerate families: for normals along `e_z`, and for normals along one fixed diagonal
of the shear plane, both sides of (2.29) vanish. -/
theorem thm4_ii_degenerate :
    ((∀ e, K.n e = basisVec 2) →
      K.An 0 0 = 0 ∧ K.An 1 1 = 0 ∧ K.An 0 1 = 0 ∧ K.shear + K.An 0 1 = 0) ∧
    (∀ s : ℝ, (s = 1 ∨ s = -1) →
      (∀ e, K.n e = (1 / Real.sqrt 2) • (basisVec 0 + s • basisVec 1)) →
      K.An 0 0 = 3 / 2 * K.pressure ∧ K.An 1 1 = 3 / 2 * K.pressure ∧
      |K.An 0 1| = 3 / 2 * K.pressure ∧ K.shear + K.An 0 1 = 0 ∧
      3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2 = 0) := by
  constructor
  · intro hn
    have h00 : K.An 0 0 = 0 := by
      rw [fixed_an K _ hn]
      simp [basisVec]
    have h11 : K.An 1 1 = 0 := by
      rw [fixed_an K _ hn]
      simp [basisVec]
    have h01 : K.An 0 1 = 0 := by
      rw [fixed_an K _ hn]
      simp [basisVec]
    refine ⟨h00, h11, h01, fabric_zero K ?_⟩
    rw [h00, h11, h01]
    ring
  · intro s hs hn
    let r := 1 / Real.sqrt 2
    let v : E3 := r • (basisVec 0 + s • basisVec 1)
    have hv : ∀ e, K.n e = v := hn
    have hr : r ^ 2 = 1 / 2 := by
      unfold r
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hv0 : v 0 = r := by
      simp [v, basisVec]
    have hv1 : v 1 = r * s := by
      simp [v, basisVec]
    have h00 : K.An 0 0 = 3 / 2 * K.pressure := by
      rw [fixed_an K v hv, hv0, ← sq, hr]
      ring
    have h11 : K.An 1 1 = 3 / 2 * K.pressure := by
      rw [fixed_an K v hv, hv1, ← sq, mul_pow, hr, hs2]
      ring
    have h01 : K.An 0 1 = s * (3 / 2 * K.pressure) := by
      rw [fixed_an K v hv, hv0, hv1, ← mul_assoc r r s, ← sq, hr]
      ring
    have hp := (thm4_ii_pressure K).1
    have hab : |K.An 0 1| = 3 / 2 * K.pressure := by
      rw [h01, abs_mul, hsa, one_mul, abs_of_nonneg (by positivity)]
    have hz : 3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2 = 0 := by
      rw [h00, h11, h01, mul_pow, hs2]
      ring
    exact ⟨h00, h11, hab, fabric_zero K hz, hz⟩

end Cone

end SuspensionViscosity
