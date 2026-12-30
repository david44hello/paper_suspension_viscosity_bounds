-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Proofs.SlabIneq
/-!
# Odd fields around a sphere on the midplane
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
/-- Divergence-free fields that vanish on the walls, are odd about `c` and rotate rigidly on the ball. -/
structure MidField (l a : ℝ) (c : E3) (w : E3 → E3) (G : E3 → M3) (om : E3) : Prop where
  slab : IsSlabField l l l w G
  div : IsSolenoidal G
  odd : ∀ᵐ r, w (c - r) = -w (c + r)
  rot : ∀ᵐ x ∂(volume.restrict (Metric.closedBall c a)), w x = cross3 om (x - c)
/-- The strain energy `∫ sym G : sym K` in one cell. -/
def midE (l : ℝ) (G K : E3 → M3) : ℝ := ∫ x in slabCell l l l, frob (symPart (G x)) (symPart (K x))
variable {l a : ℝ} {c : E3}
private def mirror (c x : E3) : E3 := c + c - x
private theorem mirror_mirror (c x : E3) : mirror c (mirror c x) = x := by
  unfold mirror
  abel
private theorem mirror_sub (c x : E3) : mirror c x - c = -(x - c) := by
  unfold mirror
  abel
private theorem mirror_ball (c x : E3) (a : ℝ) :
    mirror c x ∈ Metric.closedBall c a ↔ x ∈ Metric.closedBall c a := by
  simp only [Metric.mem_closedBall, dist_eq_norm, mirror_sub, norm_neg]
open MeasureTheory.Measure in
private theorem sub_mp (z : E3) :
    MeasurePreserving (fun x : E3 => z - x) volume volume := by
  first
  | exact measurePreserving_sub_left volume z
  | exact measurePreserving_sub_left z
  | simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure E3) z).comp
        (measurePreserving_neg (volume : Measure E3))
  | refine ⟨by fun_prop, ?_⟩
    simp only [sub_eq_add_neg]
    change Measure.map ((fun y : E3 => z + y) ∘ (fun x : E3 => -x)) volume = volume
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_neg_eq_self,
      map_add_left_eq_self]
private theorem preimage_volume {p : E3 → E3} (hp : MeasurePreserving p volume volume)
    {D : Set E3} (hD : MeasurableSet D) : volume (p ⁻¹' D) = volume D := by
  rw [← Measure.map_apply hp.measurable hD, hp.map_eq]
private theorem restrict_mp {p : E3 → E3} (hp : MeasurePreserving p volume volume)
    {D : Set E3} (hD : MeasurableSet D) :
    MeasurePreserving p (volume.restrict (p ⁻¹' D)) (volume.restrict D) := by
  refine ⟨hp.measurable, ?_⟩
  ext1 s hs
  rw [Measure.map_apply hp.measurable hs, Measure.restrict_apply (hp.measurable hs),
    Measure.restrict_apply hs]
  exact preimage_volume hp (hs.inter hD)
private theorem mirror_mp (c : E3) :
    MeasurePreserving (mirror c) volume volume :=
  sub_mp (c + c)
private theorem mirror_ball_mp (c : E3) (a : ℝ) :
    MeasurePreserving (mirror c) (volume.restrict (Metric.closedBall c a))
      (volume.restrict (Metric.closedBall c a)) := by
  have he : mirror c ⁻¹' Metric.closedBall c a = Metric.closedBall c a := by
    ext x
    exact mirror_ball c x a
  have h := restrict_mp (mirror_mp c)
    (show MeasurableSet (Metric.closedBall c a) from Metric.isClosed_closedBall.measurableSet)
  rw [he] at h
  exact h
private theorem integrable_transport {p : E3 → E3} {μ ν : Measure E3}
    (hp : MeasurePreserving p μ ν) {f : E3 → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => f (p x)) μ := by
  exact memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hp)
private theorem integral_transport {p : E3 → E3} {μ ν : Measure E3}
    (hp : MeasurePreserving p μ ν) {f : E3 → ℝ} (hf : Integrable f ν) :
    (∫ x, f (p x) ∂μ) = ∫ x, f x ∂ν := by
  have hm : AEStronglyMeasurable f (Measure.map p μ) := by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
/-- The center of mass of the sphere is its center. -/
theorem IsMidplane.center_eq {S : SlabArrangement l l l 1} (h : IsMidplane S a c) (ha : 0 < a) :
    S.center 0 = c := by
  have hp : MeasurePreserving (mirror c) (volume.restrict (S.B 0))
      (volume.restrict (S.B 0)) := by
    rw [h.2]
    exact mirror_ball_mp c a
  have hv : 0 < vol (S.B 0) := by
    apply ENNReal.toReal_pos
    · exact (lt_of_lt_of_le (S.vol_pos 0) (measure_mono interior_subset)).ne'
    · exact (S.compact 0).measure_lt_top.ne
  ext k
  change (vol (S.B 0))⁻¹ * (∫ x in S.B 0, x k) = c k
  have hi : Integrable (fun x : E3 => x k) (volume.restrict (S.B 0)) := by
    have hcont : Continuous (fun x : E3 => x k) := by fun_prop
    exact hcont.continuousOn.integrableOn_compact (S.compact 0)
  have hj : Integrable (fun _ : E3 => c k) (volume.restrict (S.B 0)) := by
    have hcont : Continuous (fun _ : E3 => c k) := continuous_const
    exact hcont.continuousOn.integrableOn_compact (S.compact 0)
  have hz : (∫ x in S.B 0, x k - c k) = 0 := by
    have he := integral_transport hp (hi.sub hj)
    have hr : (fun x : E3 => mirror c x k - c k) =
        (fun x : E3 => -(x k - c k)) := by
      funext x
      simp only [mirror, PiLp.sub_apply, PiLp.add_apply]
      ring
    change (∫ x in S.B 0, mirror c x k - c k) = ∫ x in S.B 0, x k - c k at he
    rw [hr, integral_neg] at he
    linarith
  rw [integral_sub hi hj, setIntegral_const, smul_eq_mul] at hz
  have he : (∫ x in S.B 0, x k) = vol (S.B 0) * c k := sub_eq_zero.mp hz
  rw [he, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
private theorem norm_sq_three (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, add_assoc]
private def spin (u : E3) : M3 :=
  !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]
private theorem spin_mul (u x : E3) : mulV (spin u) x = cross3 u x := by
  ext i
  fin_cases i <;> simp [mulV, spin, cross3, Fin.sum_univ_succ] <;> ring
private theorem spin_frob (u : E3) : frob (spin u) (spin u) = 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_three]
  simp [frob, spin, Fin.sum_univ_succ]
  ring
private theorem cross3_neg_right (u x : E3) : cross3 u (-x) = -cross3 u x := by
  simp only [← spin_mul, ← mulVL_apply, map_neg]
private theorem basisVec_coord (i j : Fin 3) :
    basisVec j i = if j = i then 1 else 0 := by
  let A : M3 := Matrix.of fun _ k => if k = i then 1 else 0
  have h := mulV_basisVec A 0 j
  simpa [mulV, A, ite_mul] using h
private theorem shift_zero (l : ℝ) (m : Fin 2 → ℤ) :
    slabShift l l m 0 = (m 0 : ℝ) * l := by
  simp [slabShift, basisVec_coord]
private theorem shift_one (l : ℝ) (m : Fin 2 → ℤ) :
    slabShift l l m 1 = 0 := by
  simp [slabShift, basisVec_coord]
private theorem shift_two (l : ℝ) (m : Fin 2 → ℤ) :
    slabShift l l m 2 = (m 1 : ℝ) * l := by
  simp [slabShift, basisVec_coord]
private theorem shift_sub (l : ℝ) (m n : Fin 2 → ℤ) :
    slabShift l l (m - n) = slabShift l l m - slabShift l l n := by
  simp only [slabShift, Pi.sub_apply, Int.cast_sub, sub_mul, sub_smul]
  abel
private def turn (l : ℝ) (c : E3) (m : Fin 2 → ℤ) (x : E3) : E3 :=
  mirror c x + slabShift l l m
private theorem turn_twice (l : ℝ) (c : E3) (m : Fin 2 → ℤ) (x : E3) :
    turn l c m (turn l c m x) = x := by
  unfold turn mirror
  abel
private theorem turn_mp (l : ℝ) (c : E3) (m : Fin 2 → ℤ) :
    MeasurePreserving (turn l c m) volume volume := by
  have he : turn l c m = fun x => (c + c + slabShift l l m) - x := by
    funext x
    unfold turn mirror
    abel
  rw [he]
  exact sub_mp _
private def shiftSeparated (l : ℝ) (D : Set E3) : Prop :=
  ∀ (x : E3) (m n : Fin 2 → ℤ),
    x + slabShift l l m ∈ D → x + slabShift l l n ∈ D → m = n
private theorem int_eq_of_close {m n : ℤ} (hl : 0 < l)
    (h₁ : (m : ℝ) * l - (n : ℝ) * l < l)
    (h₂ : (n : ℝ) * l - (m : ℝ) * l < l) : m = n := by
  have step (i j : ℤ) (hij : i < j) : (i : ℝ) * l + l ≤ (j : ℝ) * l := by
    have h' : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show i + 1 ≤ j by omega)
    nlinarith
  rcases lt_trichotomy m n with h | h | h
  · linarith [step m n h]
  · exact h
  · linarith [step n m h]
private theorem cell_separated (hl : 0 < l) : shiftSeparated l (slabCell l l l) := by
  intro x m n hm hn
  simp only [slabCell, mem_setOf_eq, PiLp.add_apply, shift_zero, shift_one, shift_two] at hm hn
  funext i
  fin_cases i
  · change m 0 = n 0
    apply int_eq_of_close hl <;> linarith [hm.1.1, hm.1.2, hn.1.1, hn.1.2]
  · change m 1 = n 1
    apply int_eq_of_close hl <;>
      linarith [hm.2.2.1, hm.2.2.2, hn.2.2.1, hn.2.2.2]
private theorem shift_to_interval (hl : 0 < l) (r : ℝ) :
    ∃ n : ℤ, 0 ≤ r + (n : ℝ) * l ∧ r + (n : ℝ) * l < l := by
  refine ⟨-⌊r / l⌋, ?_⟩
  have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (r / l))
  have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (r / l))
  rw [Int.cast_neg]
  constructor <;> linarith
private theorem turn_to_cell (hl : 0 < l) (hc : c 1 = l / 2) (x : E3)
    (hx : 0 < x 1 ∧ x 1 < l) : ∃ m, turn l c m x ∈ slabCell l l l := by
  obtain ⟨i, hi⟩ := shift_to_interval hl (mirror c x 0)
  obtain ⟨j, hj⟩ := shift_to_interval hl (mirror c x 2)
  have hy : 0 < mirror c x 1 ∧ mirror c x 1 < l := by
    simp only [mirror, PiLp.sub_apply, PiLp.add_apply, hc]
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨![i, j], ?_⟩
  simp only [turn, slabCell, mem_setOf_eq, PiLp.add_apply, shift_zero, shift_one,
    shift_two, add_zero]
  exact ⟨hi, hy, hj⟩
-- Match two sets by disjoint pieces of reflected translates.
private theorem turn_transport {D A : Set E3}
    (hD : MeasurableSet D) (hA : MeasurableSet A)
    (sD : shiftSeparated l D) (sA : shiftSeparated l A)
    (eD : ∀ x ∈ D, ∃ m, turn l c m x ∈ A)
    (eA : ∀ x ∈ A, ∃ m, turn l c m x ∈ D) :
    ∃ p : E3 → E3, MeasurePreserving p (volume.restrict D) (volume.restrict A) ∧
      ∀ x, ∃ m, p x = turn l c m x := by
  classical
  let k : E3 → Fin 2 → ℤ := fun x =>
    if hx : x ∈ D then Classical.choose (eD x hx) else 0
  let p : E3 → E3 := fun x => turn l c (k x) x
  have hk (x : E3) (hx : x ∈ D) : p x ∈ A := by
    simp only [p, k, dif_pos hx]
    exact Classical.choose_spec (eD x hx)
  have ht (m : Fin 2 → ℤ) : Measurable (turn l c m) :=
    (turn_mp l c m).measurable
  have hpre (s : Set E3) :
      p ⁻¹' s ∩ D = ⋃ m : Fin 2 → ℤ, turn l c m ⁻¹' (s ∩ A) ∩ D := by
    ext x
    constructor
    · rintro ⟨hs, hx⟩
      exact mem_iUnion.mpr ⟨k x, ⟨hs, hk x hx⟩, hx⟩
    · intro hx
      obtain ⟨m, hm, hd⟩ := mem_iUnion.mp hx
      have he : k x = m := sA (mirror c x) (k x) m (hk x hd) hm.2
      exact ⟨by simpa only [mem_preimage, p, he] using hm.1, hd⟩
  have hp : Measurable p := by
    intro s hs
    have he : p ⁻¹' s = (p ⁻¹' s ∩ D) ∪ (turn l c 0 ⁻¹' s ∩ Dᶜ) := by
      ext x
      by_cases hx : x ∈ D
      · simp [hx]
      · simp [hx, p, k]
    rw [he, hpre]
    exact (MeasurableSet.iUnion fun m => ((ht m) (hs.inter hA)).inter hD).union
      (((ht 0) hs).inter hD.compl)
  refine ⟨p, ⟨hp, ?_⟩, fun x => ⟨k x, rfl⟩⟩
  ext1 s hs
  rw [Measure.map_apply hp hs, Measure.restrict_apply (hp hs), Measure.restrict_apply hs,
    hpre]
  have he : s ∩ A = ⋃ m : Fin 2 → ℤ, (s ∩ A) ∩ turn l c m ⁻¹' D := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := eA x hx.2
      exact mem_iUnion.mpr ⟨m, hx, hm⟩
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact hm.1
  calc
    _ = ∑' m : Fin 2 → ℤ, volume (turn l c m ⁻¹' (s ∩ A) ∩ D) := by
      apply measure_iUnion
      · intro i j hij
        exact disjoint_left.mpr fun x hi hj =>
          hij (sA (mirror c x) i j hi.1.2 hj.1.2)
      · exact fun m => ((ht m) (hs.inter hA)).inter hD
    _ = ∑' m : Fin 2 → ℤ, volume ((s ∩ A) ∩ turn l c m ⁻¹' D) := by
      apply tsum_congr
      intro m
      have he' : turn l c m ⁻¹' (s ∩ A) ∩ D =
          turn l c m ⁻¹' ((s ∩ A) ∩ turn l c m ⁻¹' D) := by
        ext x
        simp only [mem_inter_iff, mem_preimage, turn_twice]
      rw [he']
      exact preimage_volume (turn_mp l c m) ((hs.inter hA).inter ((ht m) hD))
    _ = volume (s ∩ A) := by
      conv_rhs => rw [he]
      symm
      apply measure_iUnion
      · intro i j hij
        exact disjoint_left.mpr fun x hi hj =>
          hij (sD (mirror c x) i j hi.2 hj.2)
      · exact fun m => (hs.inter hA).inter ((ht m) hD)
private theorem turn_cell_mp (hl : 0 < l) (hc : c 1 = l / 2) :
    ∃ p : E3 → E3,
      MeasurePreserving p (volume.restrict (slabCell l l l))
        (volume.restrict (slabCell l l l)) ∧
      ∀ x, ∃ m, p x = turn l c m x := by
  have hm := (vol_slabCell hl hl hl).2.1
  have he : ∀ x ∈ slabCell l l l, ∃ m, turn l c m x ∈ slabCell l l l :=
    fun x hx => turn_to_cell hl hc x hx.2.1
  exact turn_transport hm hm (cell_separated hl) (cell_separated hl) he he
private theorem turn_into_cell {D : Set E3} (hl : 0 < l) (hc : c 1 = l / 2)
    (hD : MeasurableSet D) (sD : shiftSeparated l D)
    (hi : ∀ x ∈ D, 0 < x 1 ∧ x 1 < l) :
    ∃ (A : Set E3) (p : E3 → E3), A ⊆ slabCell l l l ∧
      MeasurePreserving p (volume.restrict D) (volume.restrict A) ∧
      ∀ x, ∃ m, p x = turn l c m x := by
  let A := slabCell l l l ∩ ⋃ m : Fin 2 → ℤ, turn l c m ⁻¹' D
  have hA : MeasurableSet A :=
    (vol_slabCell hl hl hl).2.1.inter
      (MeasurableSet.iUnion fun m => (turn_mp l c m).measurable hD)
  have sA : shiftSeparated l A := by
    intro x m n hm hn
    exact cell_separated hl x m n hm.1 hn.1
  have eD : ∀ x ∈ D, ∃ m, turn l c m x ∈ A := by
    intro x hx
    obtain ⟨m, hm⟩ := turn_to_cell hl hc x (hi x hx)
    refine ⟨m, hm, mem_iUnion.mpr ⟨m, ?_⟩⟩
    simpa only [mem_preimage, turn_twice] using hx
  have eA : ∀ x ∈ A, ∃ m, turn l c m x ∈ D := by
    intro x hx
    exact mem_iUnion.mp hx.2
  obtain ⟨p, hp, ht⟩ := turn_transport hD hA sD sA eD eA
  exact ⟨A, p, fun _ hx => hx.1, hp, ht⟩
-- A cube of side a fits inside the open ball.
private theorem inner_cube (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2) :
    ∃ D : Set E3, MeasurableSet D ∧ vol D = a ^ 3 ∧ D ⊆ Metric.ball c a ∧
      shiftSeparated l D ∧ ∀ x ∈ D, 0 < x 1 ∧ x 1 < l := by
  let v : E3 := WithLp.toLp 2 fun _ => a / 2
  let z := c + v
  let D := (fun x : E3 => z - x) ⁻¹' slabCell a a a
  have hm := (vol_slabCell ha ha ha).2.1
  have hD : MeasurableSet D := (sub_mp z).measurable hm
  have hv : vol D = a ^ 3 := by
    unfold vol D
    rw [preimage_volume (sub_mp z) hm]
    change vol (slabCell a a a) = a ^ 3
    rw [(vol_slabCell ha ha ha).1]
    ring
  have hb (r : ℝ) (hr : 0 ≤ r ∧ r < a) : (a / 2 - r) ^ 2 ≤ (a / 2) ^ 2 := by
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2.le)]
  have hsub : D ⊆ Metric.ball c a := by
    intro x hx
    let y := z - x
    have hy : y ∈ slabCell a a a := hx
    have he : x - c = v - y := by
      unfold y z
      abel
    rw [Metric.mem_ball, dist_eq_norm, he]
    have hs : ‖v - y‖ ^ 2 < a ^ 2 := by
      rw [norm_sq_three]
      change (a / 2 - y 0) ^ 2 + (a / 2 - y 1) ^ 2 + (a / 2 - y 2) ^ 2 < a ^ 2
      nlinarith [hb (y 0) hy.1, hb (y 1) ⟨hy.2.1.1.le, hy.2.1.2⟩, hb (y 2) hy.2.2]
    nlinarith [norm_nonneg (v - y)]
  have hs : shiftSeparated l D := by
    intro x m n hm' hn'
    change z - (x + slabShift l l m) ∈ slabCell a a a at hm'
    change z - (x + slabShift l l n) ∈ slabCell a a a at hn'
    simp only [slabCell, mem_setOf_eq, PiLp.sub_apply, PiLp.add_apply, shift_zero,
      shift_one, shift_two] at hm' hn'
    funext i
    fin_cases i
    · change m 0 = n 0
      apply int_eq_of_close (show 0 < l by linarith) <;>
        linarith [hm'.1.1, hm'.1.2, hn'.1.1, hn'.1.2]
    · change m 1 = n 1
      apply int_eq_of_close (show 0 < l by linarith) <;>
        linarith [hm'.2.2.1, hm'.2.2.2, hn'.2.2.1, hn'.2.2.2]
  refine ⟨D, hD, hv, hsub, hs, ?_⟩
  intro x hx
  have hy : 0 < (z - x) 1 ∧ (z - x) 1 < a := hx.2.1
  change 0 < c 1 + a / 2 - x 1 ∧ c 1 + a / 2 - x 1 < a at hy
  constructor <;> linarith [hy.1, hy.2]
private theorem frob_self_integrable {G : E3 → M3} {D : Set E3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict D)) :
    IntegrableOn (fun x => frob (G x) (G x)) D volume := by
  unfold IntegrableOn frob
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact (hG i j).integrable_mul (hG i j)
private theorem frob_self_nonneg (A : M3) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
/-- The energy controls the angular velocity on the ball. -/
theorem MidField.om_bound {w : E3 → E3} {G : E3 → M3} {om : E3} (h : MidField l a c w G om) (ha : 0 < a)
    (hl : 4 * a < l) (hc : c 1 = l / 2) : a ^ 3 * ‖om‖ ^ 2 ≤ midE l G G := by
  have hl' : 0 < l := by linarith
  have hr : ∀ᵐ x ∂(volume.restrict (Metric.ball c a)), w x = cross3 om (x - c) :=
    h.rot.filter_mono (ae_mono (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
  have hg : ∀ᵐ x ∂(volume.restrict (Metric.ball c a)), G x = spin om := by
    apply h.slab.weak.eq_of_affine_on Metric.isOpen_ball (-mulV (spin om) c) (spin om)
    filter_upwards [hr] with x hx
    rw [hx]
    simp only [← spin_mul, ← mulVL_apply, map_sub]
    abel
  obtain ⟨D, hD, hv, hd, hs, hi⟩ := inner_cube ha hl hc
  obtain ⟨A, p, hA, hp, ht⟩ := turn_into_cell hl' hc hD hs hi
  let f := fun x => frob (G x) (G x)
  have hf : IntegrableOn f (slabCell l l l) volume :=
    frob_self_integrable h.slab.l2_G
  have hfA : IntegrableOn f A volume := hf.mono_set hA
  have he : (∫ x in A, f x) = a ^ 3 * (2 * ‖om‖ ^ 2) := by
    rw [← integral_transport hp hfA]
    have hgD : ∀ᵐ x ∂(volume.restrict D), G x = spin om :=
      hg.filter_mono (ae_mono (Measure.restrict_mono hd le_rfl))
    have hgR : ∀ᵐ x ∂(volume.restrict D), G (mirror c x) = spin om := by
      have hb : mirror c ⁻¹' Metric.ball c a = Metric.ball c a := by
        ext x
        simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, mirror_sub, norm_neg]
      have hmp := restrict_mp (mirror_mp c)
        (show MeasurableSet (Metric.ball c a) from Metric.isOpen_ball.measurableSet)
      rw [hb] at hmp
      exact (hmp.quasiMeasurePreserving.ae hg).filter_mono
        (ae_mono (Measure.restrict_mono hd le_rfl))
    calc
      _ = ∫ _x in D, 2 * ‖om‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hgR] with x hx
        obtain ⟨m, hm⟩ := ht x
        simp only [f, hm, turn, h.slab.per_G, hx, spin_frob]
      _ = a ^ 3 * (2 * ‖om‖ ^ 2) := by
        rw [setIntegral_const, smul_eq_mul]
        change vol D * (2 * ‖om‖ ^ 2) = _
        rw [hv]
  have hle : (∫ x in A, f x) ≤ ∫ x in slabCell l l l, f x := by
    apply setIntegral_mono_set hf
    · exact Eventually.of_forall fun x => frob_self_nonneg (G x)
    · exact Eventually.of_forall fun x hx => hA hx
  have hk : (∫ x in slabCell l l l, f x) = 2 * midE l G G :=
    slab_korn hl' hl' hl' h.slab h.div
  rw [he, hk] at hle
  linarith
private theorem locInt_reflect {f : E3 → ℝ} (hf : LocallyIntegrable f volume) (z : E3) :
    LocallyIntegrable (fun x => f (z - x)) volume := by
  intro x
  let K := Metric.closedBall (z - x) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have ht : Continuous (fun y : E3 => z - y) := by fun_prop
  refine ⟨(fun y : E3 => z - y) ⁻¹' K, ?_, ?_⟩
  · exact ht.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos)
  · exact integrable_transport (restrict_mp (sub_mp z) hK.measurableSet)
      (hf.integrableOn_isCompact hK)
private theorem weak_reflect {w : E3 → E3} {G : E3 → M3}
    (hw : IsWeakGrad w G) (z : E3) :
    IsWeakGrad (fun x => w (z - x)) (fun x => -G (z - x)) := by
  refine ⟨fun i => locInt_reflect (hw.locInt_u i) z,
    fun i j => ?_, ?_⟩
  · exact (locInt_reflect (hw.locInt_G i j) z).neg
  · intro φ hφ hφc i j
    have hψ : ContDiff ℝ ∞ (fun x : E3 => φ (z - x)) :=
      hφ.comp (by fun_prop)
    have hψc := hasCompactSupport_reflect hφc z
    have he := hw.parts (fun x => φ (z - x)) hψ hψc i j
    have h₁ := integral_transport (sub_mp z)
      (integrable_mul_test (hw.locInt_u i) (continuous_dirDeriv hψ (basisVec j))
        (hasCompactSupport_dirDeriv hψc (basisVec j)))
    have h₂ := integral_transport (sub_mp z)
      (integrable_mul_test (hw.locInt_G i j) hψ.continuous hψc)
    rw [← h₁, ← h₂] at he
    simp only [fderiv_reflect hφ, sub_sub_cancel, mul_neg, integral_neg] at he
    simp only [Matrix.neg_apply, neg_mul, integral_neg, neg_neg]
    exact neg_injective he
private theorem mirror_l2 (hl : 0 < l) (hc : c 1 = l / 2) {f : E3 → ℝ}
    (hf : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (h₂ : MemLp f 2 (volume.restrict (slabCell l l l))) :
    MemLp (fun x => f (mirror c x)) 2 (volume.restrict (slabCell l l l)) := by
  obtain ⟨p, hp, ht⟩ := turn_cell_mp hl hc
  have he : (fun x => f (mirror c x)) = f ∘ p := by
    funext x
    obtain ⟨m, hm⟩ := ht x
    simp only [Function.comp_apply, hm, turn, hf]
  rw [he]
  exact h₂.comp_measurePreserving hp
private theorem mirror_periodic {X : Type*} {f : E3 → X}
    (hf : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (c : E3) (m : Fin 2 → ℤ) (x : E3) :
    f (mirror c (x + slabShift l l m)) = f (mirror c x) := by
  have he : mirror c (x + slabShift l l m) + slabShift l l m = mirror c x := by
    unfold mirror
    abel
  exact (hf m (mirror c (x + slabShift l l m))).symm.trans (congrArg f he)
private theorem slab_reflect (hl : 0 < l) (hc : c 1 = l / 2)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField l l l w G) :
    IsSlabField l l l (fun x => w (mirror c x)) (fun x => -G (mirror c x)) := by
  refine ⟨weak_reflect hw.weak (c + c), mirror_periodic hw.per_w c,
    ?_, ?_, ?_, ?_⟩
  · intro m x
    rw [mirror_periodic hw.per_G c m x]
  · filter_upwards [(mirror_mp c).quasiMeasurePreserving.ae hw.zero_off] with x hx
    intro h
    apply hx
    simp only [mirror, PiLp.sub_apply, PiLp.add_apply, hc]
    rcases h with h | h
    · right
      linarith
    · left
      linarith
  · intro i
    exact mirror_l2 hl hc (f := fun x => w x i)
      (fun m x => by rw [hw.per_w]) (hw.l2_w i)
  · intro i j
    exact (mirror_l2 hl hc (f := fun x => G x i j)
      (fun m x => by rw [hw.per_G]) (hw.l2_G i j)).neg
private theorem turn_solid {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (m : Fin 2 → ℤ) (x : E3) (hx : x ∈ S.solid) : turn l c m x ∈ S.solid := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hi
  obtain ⟨y, hy, rfl⟩ := hn
  have he : i = 0 := Subsingleton.elim _ _
  subst i
  refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨m - n, mirror c y, ?_, ?_⟩⟩
  · rw [hS.2] at hy ⊢
    exact (mirror_ball c y a).mpr hy
  · change mirror c y + slabShift l l (m - n) =
      turn l c m (y + slabShift l l n)
    rw [shift_sub]
    unfold turn mirror
    abel
private theorem turn_fluid_mp {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (hl : 0 < l) :
    ∃ p : E3 → E3, MeasurePreserving p (volume.restrict S.fluid)
      (volume.restrict S.fluid) ∧ ∀ x, ∃ m, p x = turn l c m x := by
  have hm := S.measurableSet_fluid hl hl hl
  have hs : shiftSeparated l S.fluid := by
    intro x m n hx hy
    exact cell_separated hl x m n hx.1 hy.1
  have he : ∀ x ∈ S.fluid, ∃ m, turn l c m x ∈ S.fluid := by
    intro x hx
    obtain ⟨m, hm'⟩ := turn_to_cell hl hS.1 x hx.1.2.1
    refine ⟨m, hm', ?_⟩
    intro h
    have h' := turn_solid hS m _ h
    rw [turn_twice] at h'
    exact hx.2 h'
  exact turn_transport hm hm hs hs he he
private theorem integral_average {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (hl : 0 < l) {f g : E3 → ℝ}
    (hf : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (hi : IntegrableOn f S.fluid volume)
    (he : ∀ᵐ x, g x = (1 / 2 : ℝ) * (f x + f (mirror c x))) :
    (∫ x in S.fluid, g x) = ∫ x in S.fluid, f x := by
  obtain ⟨p, hp, ht⟩ := turn_fluid_mp hS hl
  have hcomp : Integrable (fun x => f (p x)) (volume.restrict S.fluid) :=
    integrable_transport hp hi
  have htr := integral_transport hp hi
  calc
    _ = ∫ x in S.fluid, (1 / 2 : ℝ) * (f x + f (p x)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he] with x hx
      obtain ⟨m, hm⟩ := ht x
      rw [hx, hm]
      simp only [turn, hf]
    _ = ∫ x in S.fluid, f x := by
      rw [integral_const_mul, integral_add hi hcomp, htr]
      ring
private def oddVelocity (c : E3) (w : E3 → E3) (x : E3) : E3 :=
  (1 / 2 : ℝ) • (w x + (-1 : ℝ) • w (mirror c x))
private def oddGradient (c : E3) (G : E3 → M3) (x : E3) : M3 :=
  (1 / 2 : ℝ) • (G x + (-1 : ℝ) • -G (mirror c x))
private theorem odd_midField {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (ha : 0 < a) (hl : 0 < l) {w : E3 → E3} {G : E3 → M3} {W Om : Fin 1 → E3}
    (ht : S.IsRigTest w G W Om) :
    MidField l a c (oddVelocity c w) (oddGradient c G) (Om 0) := by
  obtain ⟨hw, hd, hr⟩ := ht
  have href := slab_reflect hl hS.1 hw
  refine ⟨(hw.add (href.smul (-1))).smul (1 / 2), ?_, ?_, ?_⟩
  · unfold IsSolenoidal at hd ⊢
    filter_upwards [hd, (mirror_mp c).quasiMeasurePreserving.ae hd] with x hx hy
    simp [oddGradient, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg, hx, hy]
  · apply Eventually.of_forall
    intro r
    have h₁ : mirror c (c - r) = c + r := by
      unfold mirror
      abel
    have h₂ : mirror c (c + r) = c - r := by
      unfold mirror
      abel
    ext i
    simp only [oddVelocity, h₁, h₂, PiLp.smul_apply, PiLp.add_apply,
      PiLp.neg_apply, smul_eq_mul]
    ring
  · have hr' := hr 0
    rw [hS.2, hS.center_eq ha] at hr'
    filter_upwards [hr', (mirror_ball_mp c a).quasiMeasurePreserving.ae hr'] with x hx hy
    rw [mirror_sub, cross3_neg_right] at hy
    ext i
    simp only [oddVelocity, hx, hy, PiLp.smul_apply, PiLp.add_apply,
      PiLp.neg_apply, smul_eq_mul]
    ring
private theorem frob_average (A B C : M3) :
    frob (symPart A) (symPart ((1 / 2 : ℝ) • (B + (-1 : ℝ) • -C))) =
      (1 / 2 : ℝ) * (frob (symPart A) (symPart B) + frob (symPart A) (symPart C)) := by
  simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.transpose_apply, smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem even_mirror {X : Type*} {f : E3 → X}
    (h : ∀ᵐ r, f (c - r) = f (c + r)) :
    ∀ᵐ x, f x = f (mirror c x) := by
  filter_upwards [(sub_mp c).quasiMeasurePreserving.ae h] with x hx
  have h₁ : c - (c - x) = x := by abel
  have h₂ : c + (c - x) = mirror c x := by
    unfold mirror
    abel
  rw [h₁, h₂] at hx
  exact hx
private theorem odd_mirror {f : E3 → E3}
    (h : ∀ᵐ r, f (c - r) = -f (c + r)) :
    ∀ᵐ x, f x = -f (mirror c x) := by
  filter_upwards [(sub_mp c).quasiMeasurePreserving.ae h] with x hx
  have h₁ : c - (c - x) = x := by abel
  have h₂ : c + (c - x) = mirror c x := by
    unfold mirror
    abel
  rw [h₁, h₂] at hx
  exact hx
/-- For an even velocity gradient and an odd force it is enough to test with odd fields. -/
theorem midField_reduction {S : SlabArrangement l l l 1} (hS : IsMidplane S a c) (ha : 0 < a)
    (hl : 4 * a < l) {μ : ℝ} {GU : E3 → M3} {F : E3 → E3}
    (hGp : ∀ (m : Fin 2 → ℤ) x, GU (x + slabShift l l m) = GU x)
    (hFp : ∀ (m : Fin 2 → ℤ) x, F (x + slabShift l l m) = F x)
    (hG2 : ∀ i j, MemLp (fun x => GU x i j) 2 (volume.restrict (slabCell l l l)))
    (hGe : ∀ᵐ r, GU (c - r) = GU (c + r)) (hFo : ∀ᵐ r, F (c - r) = -F (c + r))
    (hF : ∀ w G, IsSlabField l l l w G → IntegrableOn (fun x => ⟪F x, w x⟫) S.fluid volume)
    (h : ∀ w G om, MidField l a c w G om → dissipB μ S.fluid GU G = ∫ x in S.fluid, ⟪F x, w x⟫) :
    ∀ w G W Om, S.IsRigTest w G W Om → dissipB μ S.fluid GU G = ∫ x in S.fluid, ⟪F x, w x⟫ := by
  intro w G W Om ht
  have hl' : 0 < l := by linarith
  have hw := ht.1
  have hm := odd_midField hS ha hl' ht
  have htest := h _ _ _ hm
  have hleft : dissipB μ S.fluid GU (oddGradient c G) = dissipB μ S.fluid GU G := by
    unfold dissipB
    apply integral_average hS hl'
    · intro m x
      rw [hGp, hw.per_G]
    · have hi : Integrable (fun x => frob (symPart (GU x)) (symPart (G x)))
          (volume.restrict S.fluid) :=
        (integrableOn_frob_symPart hG2 hw.l2_G).mono_set (fun _ hx => hx.1)
      exact hi.const_mul _
    · filter_upwards [even_mirror hGe] with x hx
      simp only [oddGradient, frob_average, ← hx]
      ring
  have hright : (∫ x in S.fluid, ⟪F x, oddVelocity c w x⟫) =
      ∫ x in S.fluid, ⟪F x, w x⟫ := by
    apply integral_average hS hl'
    · intro m x
      rw [hFp, hw.per_w]
    · exact hF w G hw
    · filter_upwards [odd_mirror hFo] with x hx
      simp only [oddVelocity, hx, inner_smul_right, inner_add_right, inner_neg_left]
      ring
  rw [hleft, hright] at htest
  exact htest
end SuspensionViscosity