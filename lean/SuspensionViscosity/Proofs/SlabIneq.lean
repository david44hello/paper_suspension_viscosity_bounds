-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.WeakCalc
public import SuspensionViscosity.Proofs.SlabFields

/-!
# Inequalities of Korn, Poincaré and Sobolev in the Couette cell
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

private theorem vec_sq (v : E3) : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq v

private theorem coord_le (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have h : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← vec_sq] at h
  nlinarith [sq_abs (v i), abs_nonneg (v i), norm_nonneg v]

private theorem frob_sq (A : M3) : frob A A = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frob, sq]

private theorem frob_nonneg_aux (A : M3) : 0 ≤ frob A A := by
  rw [frob_sq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem entry_sq_le (A : M3) (i j : Fin 3) : A i j ^ 2 ≤ frob A A := by
  rw [frob_sq]
  calc
    _ ≤ ∑ k, A i k ^ 2 :=
      Finset.single_le_sum (f := fun k => A i k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    _ ≤ _ :=
      Finset.single_le_sum (f := fun l => ∑ k, A l k ^ 2)
        (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)

private theorem int_frob {μ : Measure E3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 μ) :
    Integrable (fun x => frob (G x) (G x)) μ := by
  simp only [frob_sq]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (hG i j).integrable_sq

private theorem int_row {μ : Measure E3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 μ) (i : Fin 3) :
    (∑ j, ∫ x, G x i j ^ 2 ∂μ) ≤ ∫ x, frob (G x) (G x) ∂μ := by
  rw [← integral_finsetSum _ (fun j _ => (hG i j).integrable_sq)]
  apply integral_mono _ (int_frob hG)
  · intro x
    simp only [frob_sq]
    exact Finset.single_le_sum (f := fun k => ∑ j, G x k j ^ 2)
      (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · apply integrable_finsetSum
    intro j _
    exact (hG i j).integrable_sq

private theorem int_vec_sq {μ : Measure E3} {w : E3 → E3}
    (hw : ∀ i, MemLp (fun x => w x i) 2 μ) :
    Integrable (fun x => ‖w x‖ ^ 2) μ := by
  simp only [vec_sq]
  apply integrable_finsetSum
  intro i _
  exact (hw i).integrable_sq

private theorem vec_six_le (v : E3) : ‖v‖ ^ 6 ≤ 27 * ∑ i, |v i| ^ 6 := by
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 3)) (fun j => v j ^ 2) Finset.univ_nonempty
  have hs : ‖v‖ ^ 2 ≤ 3 * v i ^ 2 := by
    rw [vec_sq]
    calc
      _ ≤ ∑ _j : Fin 3, v i ^ 2 := Finset.sum_le_sum hm
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have ht : |v i| ^ 6 ≤ ∑ j, |v j| ^ 6 :=
    Finset.single_le_sum (f := fun j => |v j| ^ 6)
      (fun j _ => by positivity) hi
  calc
    ‖v‖ ^ 6 = (‖v‖ ^ 2) ^ 3 := by ring
    _ ≤ (3 * v i ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hs _
    _ = 27 * |v i| ^ 6 := by
      rw [show |v i| ^ 6 = (|v i| ^ 2) ^ 3 by ring, sq_abs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by norm_num)

private theorem vec_six_bound {μ : Measure E3} {w : E3 → E3} {B : ℝ}
    (hw : ∀ i, MemLp (fun x => w x i) 2 μ)
    (h : ∀ i, Integrable (fun x => |w x i| ^ 6) μ ∧
      (∫ x, |w x i| ^ 6 ∂μ) ≤ B) :
    Integrable (fun x => ‖w x‖ ^ 6) μ ∧ (∫ x, ‖w x‖ ^ 6 ∂μ) ≤ 81 * B := by
  have hi : Integrable (fun x => ∑ i, |w x i| ^ 6) μ := by
    apply integrable_finsetSum
    intro i _
    exact (h i).1
  have hm : AEStronglyMeasurable (fun x => ‖w x‖ ^ 6) μ := by
    have hs := (int_vec_sq hw).aestronglyMeasurable
    have he : (fun x => ‖w x‖ ^ 6) =
        (fun x => ‖w x‖ ^ 2 * ‖w x‖ ^ 2 * ‖w x‖ ^ 2) := by
      funext x
      ring
    rw [he]
    exact (hs.mul hs).mul hs
  have hwi : Integrable (fun x => ‖w x‖ ^ 6) μ := by
    apply (hi.const_mul 27).mono' hm
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖w x‖ ^ 6)]
    exact vec_six_le (w x)
  refine ⟨hwi, ?_⟩
  calc
    _ ≤ ∫ x, 27 * ∑ i, |w x i| ^ 6 ∂μ :=
      integral_mono hwi (hi.const_mul 27) (fun x => vec_six_le (w x))
    _ = 27 * ∑ i, ∫ x, |w x i| ^ 6 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (h i).1)]
    _ ≤ 27 * ∑ _i : Fin 3, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).2) (by norm_num)
    _ = 81 * B := by
      simp [Finset.sum_const, nsmul_eq_mul]
      <;> ring

private def band (Lx Lz : ℝ) : Set E3 :=
  {x | (0 ≤ x 0 ∧ x 0 < Lx) ∧ (0 ≤ x 2 ∧ x 2 < Lz)}

private def SlabPer (Lx Lz : ℝ) (f : E3 → ℝ) : Prop :=
  ∀ (m : Fin 2 → ℤ) x, f (x + slabShift Lx Lz m) = f x

private def OffSlab (H : ℝ) (f : E3 → ℝ) : Prop :=
  ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → f x = 0

private theorem measurable_band (Lx Lz : ℝ) : MeasurableSet (band Lx Lz) := by
  have h0 : Continuous (fun x : E3 => x 0) := by fun_prop
  have h2 : Continuous (fun x : E3 => x 2) := by fun_prop
  exact ((measurableSet_le measurable_const h0.measurable).inter
    (measurableSet_lt h0.measurable measurable_const)).inter
      ((measurableSet_le measurable_const h2.measurable).inter
        (measurableSet_lt h2.measurable measurable_const))

private theorem shift_zero (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 0 = (m 0 : ℝ) * Lx := by
  simp [slabShift, basisVec]

private theorem shift_one (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 1 = 0 := by
  simp [slabShift, basisVec]

private theorem shift_two (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 2 = (m 1 : ℝ) * Lz := by
  simp [slabShift, basisVec]

private theorem shift_neg (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz (-m) = -slabShift Lx Lz m := by
  simp [slabShift, neg_add, add_comm]

private theorem cell_in_ball {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) :
    slabCell Lx H Lz ⊆ Metric.closedBall (0 : E3) (Lx + H + Lz) := by
  intro x hx
  obtain ⟨⟨hx0, hx0'⟩, ⟨hx1, hx1'⟩, ⟨hx2, hx2'⟩⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have he := vec_sq x
  rw [Fin.sum_univ_three] at he
  have h0 := pow_le_pow_left₀ hx0 hx0'.le 2
  have h1 := pow_le_pow_left₀ hx1.le hx1'.le 2
  have h2 := pow_le_pow_left₀ hx2 hx2'.le 2
  nlinarith [mul_pos hLx hH, mul_pos hLx hLz, mul_pos hH hLz, norm_nonneg x]

private theorem ae_ne_wall (c : ℝ) : ∀ᵐ x : E3, x 1 ≠ c := by
  have h : ∀ᵐ x : E3, ∀ᵐ t : ℝ, (x + t • basisVec 1) 1 ≠ c := by
    filter_upwards with x
    have ht : ∀ᵐ t : ℝ, t ≠ c - x 1 := by
      simp [ae_iff]
    filter_upwards [ht] with t ht
    simp [basisVec]
    intro he
    apply ht
    linarith
  have hm : MeasurableSet {p : E3 × ℝ | (p.1 + p.2 • basisVec 1) 1 ≠ c} := by
    have hc : Continuous (fun p : E3 × ℝ => (p.1 + p.2 • basisVec 1) 1) := by
      fun_prop
    exact (measurableSet_eq_fun hc.measurable measurable_const).compl
  have h' : ∀ᵐ t : ℝ, ∀ᵐ x : E3, (x + t • basisVec 1) 1 ≠ c :=
    (Measure.ae_ae_comm (p := fun (x : E3) (t : ℝ) =>
      (x + t • basisVec 1) 1 ≠ c) hm).mp h
  obtain ⟨t, ht⟩ := h'.exists
  have hp := (measurePreserving_add_right (volume : Measure E3)
    (-(t • basisVec 1))).quasiMeasurePreserving
  filter_upwards [hp.ae ht] with x hx
  simpa using hx

private theorem grad_off {Lx H Lz : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) :
    ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → G x = 0 := by
  let U : Set E3 := {x | x 1 < 0 ∨ H < x 1}
  have hc : Continuous (fun x : E3 => x 1) := by fun_prop
  have hu : IsOpen U :=
    (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)
  have ha : ∀ᵐ x ∂(volume.restrict U), w x = (0 : E3) + mulV 0 x := by
    filter_upwards [ae_restrict_of_ae hw.zero_off, ae_restrict_mem hu.measurableSet]
      with x hx hxu
    have hz : w x = 0 := hx (hxu.imp le_of_lt le_of_lt)
    rw [hz, zero_add]
    ext i
    simp [mulV]
  have hg := hw.weak.eq_of_affine_on hu 0 0 ha
  have hg' := (ae_restrict_iff' hu.measurableSet).mp hg
  filter_upwards [hg', ae_ne_wall 0, ae_ne_wall H] with x hx h0 hH
  intro h
  apply hx
  rcases h with h | h
  · exact Or.inl (lt_of_le_of_ne h h0)
  · exact Or.inr (lt_of_le_of_ne h (Ne.symm hH))

private theorem band_indicator {Lx H Lz : ℝ} {f : E3 → ℝ} (ho : OffSlab H f) :
    (band Lx Lz).indicator f =ᵐ[volume] (slabCell Lx H Lz).indicator f := by
  classical
  filter_upwards [ho] with x hx
  by_cases h : 0 < x 1 ∧ x 1 < H
  · have he : x ∈ band Lx Lz ↔ x ∈ slabCell Lx H Lz := by
      simp [band, slabCell, h.1, h.2]
    simp only [Set.indicator, he]
  · have hz : f x = 0 := by
      apply hx
      by_cases ht : 0 < x 1
      · exact Or.inr (le_of_not_gt fun hu => h ⟨ht, hu⟩)
      · exact Or.inl (le_of_not_gt ht)
    simp [Set.indicator, hz]

private theorem band_integrable {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {f : E3 → ℝ} (ho : OffSlab H f)
    (hi : IntegrableOn f (slabCell Lx H Lz) volume) :
    IntegrableOn f (band Lx Lz) volume := by
  apply (integrable_indicator_iff (measurable_band Lx Lz)).mp
  have h := (integrable_indicator_iff (vol_slabCell hLx hH hLz).2.1).mpr hi
  exact h.congr (band_indicator ho).symm

private theorem band_integral {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {f : E3 → ℝ} (ho : OffSlab H f) :
    (∫ x in band Lx Lz, f x) = ∫ x in slabCell Lx H Lz, f x := by
  rw [← integral_indicator (measurable_band Lx Lz),
    ← integral_indicator (vol_slabCell hLx hH hLz).2.1]
  exact integral_congr_ae (band_indicator ho)

private def shiftWindow (n : ℕ) : Finset (Fin 2 → ℤ) :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem neg_mem_window {n : ℕ} {m : Fin 2 → ℤ} (hm : m ∈ shiftWindow n) :
    -m ∈ shiftWindow n := by
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hm
  apply Finset.mem_Icc.mpr
  constructor
  · intro i
    exact neg_le_neg (hb i)
  · intro i
    simpa using neg_le_neg (ha i)

private theorem put_coord {a L : ℝ} {n : ℕ} (hL : 0 < L)
    (ha : |a| ≤ (n : ℝ) * L) :
    ∃ k : ℤ, (-(n : ℤ) ≤ k ∧ k ≤ (n : ℤ)) ∧
      (0 ≤ a + (k : ℝ) * L ∧ a + (k : ℝ) * L < L) ∧
      ∀ j : ℤ, (0 ≤ a + (j : ℝ) * L ∧ a + (j : ℝ) * L < L) → j = k := by
  have hu : a / L ≤ (n : ℝ) := (div_le_iff₀ hL).mpr ((le_abs_self a).trans ha)
  have hl : -(n : ℝ) ≤ a / L := by
    apply (le_div_iff₀ hL).mpr
    have ht := (neg_le_abs a).trans ha
    linarith
  let k := ⌊a / L⌋
  have hk : (k : ℝ) ≤ a / L := Int.floor_le _
  have hk' : a / L < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hku : k ≤ (n : ℤ) := by
    exact_mod_cast hk.trans hu
  have hkl : -(n : ℤ) ≤ k := by
    apply Int.le_floor.mpr
    simpa using hl
  refine ⟨-k, ⟨neg_le_neg hku, by simpa using neg_le_neg hkl⟩, ?_, ?_⟩
  · have h1 := (le_div_iff₀ hL).mp hk
    have h2 := (div_lt_iff₀ hL).mp hk'
    push_cast
    constructor <;> linarith
  · intro j hj
    have hj' : ⌊a / L⌋ = -j := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hL).mpr
        push_cast
        linarith [hj.1]
      · apply (div_lt_iff₀ hL).mpr
        push_cast
        linarith [hj.2]
    change k = -j at hj'
    omega

private theorem put_band {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    {n : ℕ} (x : E3) (hx : |x 0| ≤ (n : ℝ) * Lx)
    (hz : |x 2| ≤ (n : ℝ) * Lz) :
    ∃ m ∈ shiftWindow n, x + slabShift Lx Lz m ∈ band Lx Lz ∧
      ∀ k, x + slabShift Lx Lz k ∈ band Lx Lz → k = m := by
  obtain ⟨a, ha, ha', hau⟩ := put_coord hLx hx
  obtain ⟨b, hb, hb', hbu⟩ := put_coord hLz hz
  refine ⟨![a, b], ?_, ?_, ?_⟩
  · apply Finset.mem_Icc.mpr
    constructor
    · intro i
      fin_cases i
      · exact ha.1
      · exact hb.1
    · intro i
      fin_cases i
      · exact ha.2
      · exact hb.2
  · simp only [band, Set.mem_setOf_eq, PiLp.add_apply, shift_zero, shift_two]
    exact ⟨ha', hb'⟩
  · intro k hk
    simp only [band, Set.mem_setOf_eq, PiLp.add_apply, shift_zero, shift_two] at hk
    funext i
    fin_cases i
    · exact hau _ hk.1
    · exact hbu _ hk.2

private theorem band_translate_bounds {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    (z : E3) :
    ∃ n : ℕ, ∀ x ∈ band Lx Lz, ∀ t : E3, (t = z ∨ t = -z) →
      |(x + t) 0| ≤ (n : ℝ) * Lx ∧ |(x + t) 2| ≤ (n : ℝ) * Lz := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((Lx + |z 0|) / Lx) ((Lz + |z 2|) / Lz))
  have hx := (div_lt_iff₀ hLx).mp ((le_max_left _ _).trans_lt hn)
  have hz := (div_lt_iff₀ hLz).mp ((le_max_right _ _).trans_lt hn)
  refine ⟨n, ?_⟩
  intro x hxb t ht
  obtain ⟨⟨h0, h0'⟩, ⟨h2, h2'⟩⟩ := hxb
  have ht0 : |t 0| = |z 0| := by
    rcases ht with rfl | rfl <;> simp
  have ht2 : |t 2| = |z 2| := by
    rcases ht with rfl | rfl <;> simp
  constructor
  · rw [PiLp.add_apply]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg h0, ht0]
    linarith
  · rw [PiLp.add_apply]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg h2, ht2]
    linarith

private theorem integrable_translate {f : E3 → ℝ} (hf : Integrable f volume)
    (a : E3) : Integrable (fun x => f (x + a)) volume := by
  have hp := measurePreserving_add_right (volume : Measure E3) a
  have he : Measure.map (fun x : E3 => x + a) volume = volume := hp.map_eq
  have hi : Integrable f (Measure.map (fun x : E3 => x + a) volume) := by
    rw [he]
    exact hf
  exact (integrable_map_measure hi.aestronglyMeasurable hp.measurable.aemeasurable).mp hi

private theorem band_translate {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    {f : E3 → ℝ} (hp : SlabPer Lx Lz f) (hi : IntegrableOn f (band Lx Lz) volume)
    (z : E3) :
    IntegrableOn (fun x => f (x + z)) (band Lx Lz) volume ∧
      (∫ x in band Lx Lz, f (x + z)) = ∫ x in band Lx Lz, f x := by
  classical
  let D := band Lx Lz
  have hD : MeasurableSet D := measurable_band Lx Lz
  obtain ⟨n, hn⟩ := band_translate_bounds hLx hLz z
  let a := fun m => z + slabShift Lx Lz m
  let F := D.indicator f
  let P := fun m => (fun y : E3 => y - a m) ⁻¹' D
  let q := fun m => (P m).indicator F
  have hF : Integrable F volume := (integrable_indicator_iff hD).mpr hi
  have hq : ∀ m, Integrable (q m) volume := by
    intro m
    have hm : MeasurableSet (P m) :=
      hD.preimage (measurable_id.sub measurable_const)
    exact hF.indicator hm
  have hqt : ∀ m, Integrable (fun x => q m (x + a m)) volume := by
    intro m
    exact integrable_translate (hq m) (a m)
  have he : D.indicator (fun x => f (x + z)) =
      fun x => ∑ m ∈ shiftWindow n, q m (x + a m) := by
    funext x
    by_cases hx : x ∈ D
    · obtain ⟨hu, hv⟩ := hn x hx z (Or.inl rfl)
      obtain ⟨m, hm, hm', hmu⟩ := put_band hLx hLz (x + z) hu hv
      rw [Finset.sum_eq_single_of_mem m hm]
      · have hxm : x + a m ∈ D := by
          simpa [a, add_assoc] using hm'
        have hpm : x + a m ∈ P m := by simp [P, hx]
        simp only [q, F, Set.indicator_of_mem hpm, Set.indicator_of_mem hxm,
          Set.indicator_of_mem hx]
        change f (x + z) = f (x + (z + slabShift Lx Lz m))
        rw [← add_assoc, hp m]
      · intro k _ hk
        have hk' : x + a k ∉ D := by
          intro h
          apply hk
          apply hmu
          simpa [a, add_assoc] using h
        simp [q, F, Set.indicator, hk']
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro m _
      have hpm : x + a m ∉ P m := by simp [P, hx]
      exact Set.indicator_of_notMem hpm _
  have he' : (fun y => ∑ m ∈ shiftWindow n, q m y) = F := by
    funext y
    by_cases hy : y ∈ D
    · obtain ⟨hu, hv⟩ := hn y hy (-z) (Or.inr rfl)
      obtain ⟨m, hm, hm', hmu⟩ := put_band hLx hLz (y + -z) hu hv
      rw [Finset.sum_eq_single_of_mem (-m) (neg_mem_window hm)]
      · have hpm : y ∈ P (-m) := by
          change y - (z + slabShift Lx Lz (-m)) ∈ D
          rw [shift_neg]
          convert hm' using 1
          abel
        exact Set.indicator_of_mem hpm _
      · intro k _ hk
        have hpk : y ∉ P k := by
          intro h
          have h' : y + -z + slabShift Lx Lz (-k) ∈ D := by
            rw [shift_neg]
            change y - (z + slabShift Lx Lz k) ∈ D at h
            convert h using 1
            abel
          have heq := hmu (-k) h'
          apply hk
          simpa using congrArg Neg.neg heq
        exact Set.indicator_of_notMem hpk _
    · have hFy : F y = 0 := Set.indicator_of_notMem hy _
      rw [hFy]
      apply Finset.sum_eq_zero
      intro m _
      simp [q, Set.indicator, hFy]
  constructor
  · apply (integrable_indicator_iff hD).mp
    rw [he]
    apply integrable_finsetSum
    intro m _
    exact hqt m
  · rw [← integral_indicator hD, ← integral_indicator hD, he]
    change (∫ x, ∑ m ∈ shiftWindow n, q m (x + a m)) = ∫ x, F x
    rw [integral_finsetSum _ (fun m _ => hqt m)]
    calc
      _ = ∑ m ∈ shiftWindow n, ∫ x, q m x := by
        apply Finset.sum_congr rfl
        intro m _
        exact integral_add_right_eq_self (q m) (a m)
      _ = ∫ x, ∑ m ∈ shiftWindow n, q m x := by
        rw [integral_finsetSum _ (fun m _ => hq m)]
      _ = ∫ x, F x := by rw [he']

private theorem band_transInv {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    {f : E3 → ℝ} (hp : SlabPer Lx Lz f) (hi : IntegrableOn f (band Lx Lz) volume) :
    TransInv (band Lx Lz) f := by
  refine ⟨fun z => (band_translate hLx hLz hp hi z).1,
    fun z => (band_translate hLx hLz hp hi z).2, ?_⟩
  intro z
  have ha : SlabPer Lx Lz (fun x => |f x|) := by
    intro m x
    exact congrArg (fun t : ℝ => |t|) (hp m x)
  exact (band_translate hLx hLz ha hi.abs z).2

private theorem slab_mean {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {f g : E3 → ℝ} {j : Fin 3} (hd : IsWeakD j f g)
    (pf : SlabPer Lx Lz f) (pg : SlabPer Lx Lz g)
    (of' : OffSlab H f) (og : OffSlab H g) :
    ∫ x in slabCell Lx H Lz, g x = 0 := by
  have hk := isCompact_closedBall (0 : E3) (Lx + H + Lz)
  have hs := cell_in_ball hLx hH hLz
  have hf := (hd.locInt_f.integrableOn_isCompact hk).mono_set hs
  have hg := (hd.locInt_g.integrableOn_isCompact hk).mono_set hs
  rw [← band_integral hLx hH hLz og]
  exact integral_weak_deriv_eq_zero j hd.locInt_f hd.locInt_g hd.parts
    (band_transInv hLx hLz pf (band_integrable hLx hH hLz of' hf))
    (band_transInv hLx hLz pg (band_integrable hLx hH hLz og hg))

private theorem local_sq_bound {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {f : E3 → ℝ} (hp : SlabPer Lx Lz f) (ho : OffSlab H f)
    (hf : LocallyIntegrable f volume)
    (hi : MemLp f 2 (volume.restrict (slabCell Lx H Lz)))
    {K : Set E3} (hK : IsCompact K) {n : ℕ}
    (hb : ∀ x ∈ K, |x 0| ≤ (n : ℝ) * Lx ∧ |x 2| ≤ (n : ℝ) * Lz) :
    MemLp f 2 (volume.restrict K) ∧
      (∫ x in K, f x ^ 2) ≤ ((shiftWindow n).card : ℝ) *
        ∫ x in slabCell Lx H Lz, f x ^ 2 := by
  classical
  let F := (band Lx Lz).indicator (fun x => f x ^ 2)
  have hos : OffSlab H (fun x => f x ^ 2) := by
    filter_upwards [ho] with x hx
    intro h
    simp [hx h]
  have hF : Integrable F volume :=
    (integrable_indicator_iff (measurable_band Lx Lz)).mpr
      (band_integrable hLx hH hLz hos hi.integrable_sq)
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    simp only [F, Set.indicator]
    split <;> positivity
  let A := fun x => ∑ m ∈ shiftWindow n, F (x + slabShift Lx Lz m)
  have hm : ∀ m, Integrable (fun x => F (x + slabShift Lx Lz m)) volume := by
    intro m
    exact integrable_translate hF (slabShift Lx Lz m)
  have hA : Integrable A volume := by
    apply integrable_finsetSum
    intro m _
    exact hm m
  have hle : ∀ x, K.indicator (fun y => f y ^ 2) x ≤ A x := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨hu, hv⟩ := hb x hx
      obtain ⟨m, hmem, hxm, _⟩ := put_band hLx hLz x hu hv
      rw [Set.indicator_of_mem hx]
      calc
        _ = F (x + slabShift Lx Lz m) := by
          simp [F, Set.indicator_of_mem hxm, hp m x]
        _ ≤ A x := Finset.single_le_sum
          (f := fun k => F (x + slabShift Lx Lz k)) (fun k _ => hF0 _) hmem
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun m _ => hF0 _
  have hmeas := (hf.integrableOn_isCompact hK).aestronglyMeasurable
  have hsqmeas : AEStronglyMeasurable (fun x => f x ^ 2) (volume.restrict K) := by
    simp only [sq]
    exact hmeas.mul hmeas
  have hsq : IntegrableOn (fun x => f x ^ 2) K volume := by
    apply hA.integrableOn.mono' hsqmeas
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [Set.indicator_of_mem hx] using hle x
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq, ?_⟩
  calc
    _ = ∫ x, K.indicator (fun y => f y ^ 2) x := (integral_indicator hK.measurableSet).symm
    _ ≤ ∫ x, A x :=
      integral_mono ((integrable_indicator_iff hK.measurableSet).mpr hsq) hA hle
    _ = ∑ _m ∈ shiftWindow n, ∫ x, F x := by
      unfold A
      rw [integral_finsetSum _ (fun m _ => hm m)]
      apply Finset.sum_congr rfl
      intro m _
      exact integral_add_right_eq_self F (slabShift Lx Lz m)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      unfold F
      rw [integral_indicator (measurable_band Lx Lz), band_integral hLx hH hLz hos]

private theorem slab_l2loc {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {f : E3 → ℝ} (hp : SlabPer Lx Lz f) (ho : OffSlab H f)
    (hf : LocallyIntegrable f volume)
    (hi : MemLp f 2 (volume.restrict (slabCell Lx H Lz))) : L2loc f := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (R / Lx) (R / Lz))
  have hx := (div_lt_iff₀ hLx).mp ((le_max_left _ _).trans_lt hn)
  have hz := (div_lt_iff₀ hLz).mp ((le_max_right _ _).trans_lt hn)
  apply (local_sq_bound hLx hH hLz hp ho hf hi hK (n := n) ?_).1
  intro x hxK
  have hr := hR hxK
  rw [Metric.mem_closedBall, dist_zero_right] at hr
  exact ⟨(coord_le x 0).trans (hr.trans hx.le), (coord_le x 2).trans (hr.trans hz.le)⟩

private theorem w_per {Lx H Lz : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i : Fin 3) :
    SlabPer Lx Lz (fun x => w x i) := by
  intro m x
  exact congrArg (fun v : E3 => v i) (hw.per_w m x)

private theorem G_per {Lx H Lz : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i j : Fin 3) :
    SlabPer Lx Lz (fun x => G x i j) := by
  intro m x
  exact congrArg (fun A : M3 => A i j) (hw.per_G m x)

private theorem w_off {Lx H Lz : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i : Fin 3) :
    OffSlab H (fun x => w x i) := by
  filter_upwards [hw.zero_off] with x hx
  intro h
  simp [hx h]

private theorem G_off {Lx H Lz : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i j : Fin 3) :
    OffSlab H (fun x => G x i j) := by
  filter_upwards [grad_off hw] with x hx
  intro h
  simp [hx h]

private theorem w_local {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i : Fin 3) :
    L2loc (fun x => w x i) :=
  slab_l2loc hLx hH hLz (w_per hw i) (w_off hw i)
    (hw.weak.locInt_u i) (hw.l2_w i)

private theorem G_local {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i j : Fin 3) :
    L2loc (fun x => G x i j) :=
  slab_l2loc hLx hH hLz (G_per hw i j) (G_off hw i j)
    (hw.weak.locInt_G i j) (hw.l2_G i j)

private theorem deriv_per {Lx Lz : ℝ} {f : E3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : SlabPer Lx Lz f) (v : E3) :
    SlabPer Lx Lz (fun x => fderiv ℝ f x v) := by
  intro m x
  let a := slabShift Lx Lz m
  have hd := ((hf.differentiable (by simp)) (x + a)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const a)
  have he : f ∘ (fun y => y + a) = f := funext (hp m)
  change HasFDerivAt (f ∘ (fun y => y + a))
    ((fderiv ℝ f (x + a)).comp (ContinuousLinearMap.id ℝ E3)) x at hd
  rw [he] at hd
  change fderiv ℝ f (x + a) v = fderiv ℝ f x v
  rw [hd.fderiv]
  rfl

private theorem mixed_mean {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i j : Fin 3)
    {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hp : SlabPer Lx Lz f) :
    (∫ x in slabCell Lx H Lz, G x i j * f x) =
      -(∫ x in slabCell Lx H Lz, w x i * fderiv ℝ f x (basisVec j)) := by
  have hd := (hw.weak.weakD i j).mul_smooth hf
  have hdp := deriv_per hf hp (basisVec j)
  have hmean : (∫ x in slabCell Lx H Lz,
      G x i j * f x + w x i * fderiv ℝ f x (basisVec j)) = 0 := by
    apply slab_mean hLx hH hLz hd
    · intro m x
      simp only [hw.per_w m x, hp m x]
    · intro m x
      have he : fderiv ℝ f (x + slabShift Lx Lz m) (basisVec j) =
          fderiv ℝ f x (basisVec j) := hdp m x
      simp only [hw.per_G m x, hw.per_w m x, hp m x, he]
    · filter_upwards [hw.zero_off] with x hx
      intro h
      simp [hx h]
    · filter_upwards [hw.zero_off, grad_off hw] with x hx hg
      intro h
      simp [hx h, hg h]
  have hk := isCompact_closedBall (0 : E3) (Lx + H + Lz)
  have hs := cell_in_ball hLx hH hLz
  have hi₁ : IntegrableOn (fun x => G x i j * f x) (slabCell Lx H Lz) volume := by
    have h := (hw.weak.locInt_G i j).mul_continuous hf.continuous
    exact (h.integrableOn_isCompact hk).mono_set hs
  have hi₂ : IntegrableOn (fun x => w x i * fderiv ℝ f x (basisVec j))
      (slabCell Lx H Lz) volume := by
    have h := (hw.weak.locInt_u i).mul_continuous (continuous_dirDeriv hf (basisVec j))
    exact (h.integrableOn_isCompact hk).mono_set hs
  rw [integral_add hi₁ hi₂] at hmean
  exact eq_neg_of_add_eq_zero_left hmean

private theorem mixed_moll {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in slabCell Lx H Lz, G x i j * moll ε (fun y => G y j i) x) =
      ∫ x in slabCell Lx H Lz, G x i i * moll ε (fun y => G y j j) x := by
  have hc := moll_contDiff hε (hw.weak.locInt_u j)
  have hc₁ := moll_contDiff hε (hw.weak.locInt_G j i)
  have hc₂ := moll_contDiff hε (hw.weak.locInt_G j j)
  have hp : ∀ k, SlabPer Lx Lz (moll ε (fun y => G y j k)) := by
    intro k m x
    exact moll_shift ε (G_per hw j k m) x
  rw [mixed_mean hLx hH hLz hw i j hc₁ (hp i),
    mixed_mean hLx hH hLz hw i i hc₂ (hp j)]
  have he : ∀ k, moll ε (fun y => G y j k) =
      fun y => fderiv ℝ (moll ε (fun t => w t j)) y (basisVec k) := by
    intro k
    funext y
    exact (moll_fderiv hε (hw.weak.weakD j k) y).symm
  rw [he i, he j]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_dirDeriv_comm hc x (basisVec i) (basisVec j)]

private theorem moll_pair_limit {K S : Set E3} (hK : IsCompact K) (hs : S ⊆ K)
    {f g : E3 → ℝ} (hf : MemLp f 2 (volume.restrict S)) (hg : L2loc g)
    (hgl : LocallyIntegrable g volume) :
    Tendsto (fun ε => ∫ x in S, f x * moll ε g x) (𝓝[>] 0)
      (𝓝 (∫ x in S, f x * g x)) := by
  let μ := volume.restrict S
  have hμ : μ ≤ volume.restrict K := Measure.restrict_mono hs le_rfl
  have hg' : MemLp g 2 μ := (hg K hK).mono_measure hμ
  have hm : ∀ ε, MemLp (moll ε g) 2 μ := by
    intro ε
    by_cases hε : 0 < ε
    · have hc := (moll_contDiff hε hgl).continuous
      have hi : IntegrableOn (fun x => moll ε g x ^ 2) K volume :=
        (hc.pow 2).continuousOn.integrableOn_compact hK
      exact ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi).mono_measure hμ
    · have he : moll ε g = g := by
        funext x
        simp [moll, hε]
      rw [he]
      exact hg'
  have hd : ∀ ε, MemLp (fun x => moll ε g x - g x) 2 μ :=
    fun ε => (hm ε).sub hg'
  let d := fun ε => (hd ε).toLp (fun x => moll ε g x - g x)
  have ht : Tendsto (fun ε => eLpNorm (fun x => moll ε g x - g x) 2 μ)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ENNReal))) (moll_tendsto_on hg hK)
    · intro ε
      exact bot_le
    · intro ε
      exact eLpNorm_mono_measure _ hμ
  have hdt : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [d, Lp.norm_toLp]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hit : Tendsto (fun ε => ⟪hf.toLp f, d ε⟫) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := hf.toLp f)).inner (𝕜 := ℝ) hdt
  have he : ∀ ε, ⟪hf.toLp f, d ε⟫ =
      (∫ x in S, f x * moll ε g x) - ∫ x in S, f x * g x := by
    intro ε
    have hfm : Integrable (fun x => f x * moll ε g x) (volume.restrict S) :=
      hf.integrable_mul (hm ε)
    have hfg : Integrable (fun x => f x * g x) (volume.restrict S) :=
      hf.integrable_mul hg'
    rw [L2.inner_def, ← integral_sub hfm hfg]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, (hd ε).coeFn_toLp] with x hx hx'
    change ⟪(hf.toLp f) x, ((hd ε).toLp (fun y => moll ε g y - g y)) x⟫ =
      f x * moll ε g x - f x * g x
    rw [hx, hx']
    simp [Real.inner_apply]
    <;> ring
  have hsub : Tendsto (fun ε => (∫ x in S, f x * moll ε g x) -
      ∫ x in S, f x * g x) (𝓝[>] 0) (𝓝 0) := by
    exact hit.congr he
  simpa using hsub.add_const (∫ x in S, f x * g x)

private theorem mixed_integral {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i j : Fin 3) :
    (∫ x in slabCell Lx H Lz, G x i j * G x j i) =
      ∫ x in slabCell Lx H Lz, G x i i * G x j j := by
  have hk := isCompact_closedBall (0 : E3) (Lx + H + Lz)
  have hs := cell_in_ball hLx hH hLz
  have h₁ := moll_pair_limit hk hs (hw.l2_G i j)
    (G_local hLx hH hLz hw j i) (hw.weak.locInt_G j i)
  have h₂ := moll_pair_limit hk hs (hw.l2_G i i)
    (G_local hLx hH hLz hw j j) (hw.weak.locInt_G j j)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (mixed_moll hLx hH hLz hw i j (ε := ε) hε).symm

private theorem sym_frob_identity (A : M3) :
    2 * frob (symPart A) (symPart A) =
      frob A A + ∑ i, ∑ j, A i j * A j i := by
  have hs : (∑ i, ∑ j, A j i * A j i) = frob A A := by
    unfold frob
    rw [Finset.sum_comm]
  calc
    _ = (1 / 2 : ℝ) * frob A A + (1 / 2 : ℝ) * (∑ i, ∑ j, A j i * A j i) +
        ∑ i, ∑ j, A i j * A j i := by
      simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hs]; ring

/-- Korn's identity: for divergence-free fields that vanish on the walls the squared norm of the gradient
is twice that of the strain. -/
theorem slab_korn {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (hd : IsSolenoidal G) :
    ∫ x in slabCell Lx H Lz, frob (G x) (G x) =
      2 * ∫ x in slabCell Lx H Lz, frob (symPart (G x)) (symPart (G x)) := by
  let S := slabCell Lx H Lz
  have h₁ : ∀ i j, IntegrableOn (fun x => G x i j * G x j i) S volume :=
    fun i j => (hw.l2_G i j).integrable_mul (hw.l2_G j i)
  have h₂ : ∀ i j, IntegrableOn (fun x => G x i i * G x j j) S volume :=
    fun i j => (hw.l2_G i i).integrable_mul (hw.l2_G j j)
  have h₃ : ∀ i, IntegrableOn (fun x => ∑ j, G x i j * G x j i) S volume := by
    intro i
    apply integrable_finsetSum
    intro j _
    exact h₁ i j
  have h₄ : ∀ i, IntegrableOn (fun x => ∑ j, G x i i * G x j j) S volume := by
    intro i
    apply integrable_finsetSum
    intro j _
    exact h₂ i j
  have hcross : IntegrableOn (fun x => ∑ i, ∑ j, G x i j * G x j i) S volume := by
    apply integrable_finsetSum
    intro i _
    exact h₃ i
  have hz : (∫ x in S, ∑ i, ∑ j, G x i j * G x j i) = 0 := by
    calc
      _ = ∫ x in S, ∑ i, ∑ j, G x i i * G x j j := by
        rw [integral_finsetSum _ (fun i _ => h₃ i),
          integral_finsetSum _ (fun i _ => h₄ i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => h₁ i j),
          integral_finsetSum _ (fun j _ => h₂ i j)]
        exact Finset.sum_congr rfl fun j _ => mixed_integral hLx hH hLz hw i j
      _ = ∫ _x in S, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hd] with x hx
        have ht : ∑ j, G x j j = 0 := by
          simpa [Matrix.trace] using hx
        simp only [← Finset.mul_sum, ht, mul_zero, Finset.sum_const_zero]
      _ = 0 := by simp
  rw [← integral_const_mul]
  calc
    _ = (∫ x in S, frob (G x) (G x)) +
        ∫ x in S, ∑ i, ∑ j, G x i j * G x j i := by rw [hz, add_zero]
    _ = ∫ x in S, frob (G x) (G x) + ∑ i, ∑ j, G x i j * G x j i := by
      rw [integral_add (int_frob hw.l2_G) hcross]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      exact (sym_frob_identity (G x)).symm

private def verticalCoord : E3 →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

private theorem vertical_deriv (x : E3) :
    fderiv ℝ (fun y : E3 => y 1) x (basisVec 1) = 1 := by
  change fderiv ℝ verticalCoord x (basisVec 1) = 1
  rw [verticalCoord.hasFDerivAt.fderiv]
  simp [verticalCoord, basisVec]

private theorem poincare_component {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H)
    (hLz : 0 < Lz) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) (i : Fin 3) :
    (∫ x in slabCell Lx H Lz, w x i ^ 2) ≤
      4 * H ^ 2 * ∫ x in slabCell Lx H Lz, G x i 1 ^ 2 := by
  let S := slabCell Lx H Lz
  let d := fun x => (G x i 1 * w x i + w x i * G x i 1) * x 1 + w x i * w x i
  have hw' := w_local hLx hH hLz hw i
  have hg' := G_local hLx hH hLz hw i 1
  have hww := (hw.weak.weakD i 1).mul (hw.weak.weakD i 1) hw' hg' hw' hg'
  have hc : ContDiff ℝ ∞ (fun x : E3 => x 1) := verticalCoord.contDiff
  have hd : IsWeakD 1 (fun x => w x i * w x i * x 1) d := by
    have h := hww.mul_smooth hc
    simp only [vertical_deriv, mul_one] at h
    exact h
  have hz : (∫ x in S, d x) = 0 := by
    apply slab_mean hLx hH hLz hd
    · intro m x
      simp only [hw.per_w, PiLp.add_apply, shift_one, add_zero]
    · intro m x
      simp only [d, hw.per_w, hw.per_G, PiLp.add_apply, shift_one, add_zero]
    · filter_upwards [hw.zero_off] with x hx
      intro h
      simp [hx h]
    · filter_upwards [hw.zero_off] with x hx
      intro h
      simp [d, hx h]
  have hi : IntegrableOn d S volume :=
    (hd.locInt_g.integrableOn_isCompact
      (isCompact_closedBall (0 : E3) (Lx + H + Lz))).mono_set (cell_in_ball hLx hH hLz)
  have hg : IntegrableOn (fun x => G x i 1 ^ 2) S volume :=
    (hw.l2_G i 1).integrable_sq
  have hm : ∀ᵐ x ∂(volume.restrict S),
      w x i ^ 2 ≤ 2 * d x + 4 * H ^ 2 * G x i 1 ^ 2 := by
    filter_upwards [ae_restrict_mem (vol_slabCell hLx hH hLz).2.1] with x hx
    have hx1 : 0 < x 1 ∧ x 1 < H := hx.2.1
    have hb := pow_le_pow_left₀ hx1.1.le hx1.2.le 2
    have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg (G x i 1))
    unfold d
    nlinarith [sq_nonneg (w x i + 2 * x 1 * G x i 1)]
  calc
    _ ≤ ∫ x in S, 2 * d x + 4 * H ^ 2 * G x i 1 ^ 2 :=
      integral_mono_ae (hw.l2_w i).integrable_sq
        ((hi.const_mul 2).add (hg.const_mul (4 * H ^ 2))) hm
    _ = _ := by
      rw [integral_add (hi.const_mul 2) (hg.const_mul (4 * H ^ 2)),
        integral_const_mul, integral_const_mul, hz, mul_zero, zero_add]

/-- Poincaré's inequality in the direction across the slab. -/
theorem slab_poincare {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) {w : E3 → E3}
    {G : E3 → M3} (hw : IsSlabField Lx H Lz w G) :
    ∫ x in slabCell Lx H Lz, ‖w x‖ ^ 2 ≤ 4 * H ^ 2 * ∫ x in slabCell Lx H Lz, frob (G x) (G x) := by
  let S := slabCell Lx H Lz
  have hi : IntegrableOn (fun x => ∑ i, G x i 1 ^ 2) S volume := by
    apply integrable_finsetSum
    intro i _
    exact (hw.l2_G i 1).integrable_sq
  have hle : ∀ x, (∑ i, G x i 1 ^ 2) ≤ frob (G x) (G x) := by
    intro x
    rw [frob_sq]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (f := fun j => G x i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ 1)
  calc
    _ = ∑ i, ∫ x in S, w x i ^ 2 := by
      simp only [vec_sq]
      rw [integral_finsetSum _ (fun i _ => (hw.l2_w i).integrable_sq)]
    _ ≤ ∑ i, 4 * H ^ 2 * ∫ x in S, G x i 1 ^ 2 :=
      Finset.sum_le_sum fun i _ => poincare_component hLx hH hLz hw i
    _ = 4 * H ^ 2 * ∫ x in S, ∑ i, G x i 1 ^ 2 := by
      rw [← Finset.mul_sum, integral_finsetSum _ (fun i _ => (hw.l2_G i 1).integrable_sq)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono hi (int_frob hw.l2_G) hle)
      (by positivity)

private theorem unit_cutoff :
    ∃ (η : E3 → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ η ∧
      (∀ x, ‖x‖ ≤ 3 → η x = 1) ∧
      (∀ x, 4 ≤ ‖x‖ → η x = 0) ∧
      (∀ x, |η x| ≤ 1) ∧
      (∀ x j, ‖x‖ ≤ 4 → |fderiv ℝ η x (basisVec j)| ≤ B) := by
  let b : ContDiffBump (0 : E3) := ⟨3, 4, by norm_num, by norm_num⟩
  have hc : ContDiff ℝ ∞ (fun x => b x) := b.contDiff
  let F := fun x => ∑ j, |fderiv ℝ (fun y => b y) x (basisVec j)|
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro j _
    exact (continuous_dirDeriv hc (basisVec j)).abs
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) 4).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨fun x => b x, |C| + 1, by positivity, hc, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx
  · intro x hx
    apply b.zero_of_le_dist
    simpa [dist_zero_right] using hx
  · intro x
    have hn : 0 ≤ b x := b.nonneg
    rw [abs_of_nonneg hn]
    apply b.le_one
  · intro x j hx
    have hx' : x ∈ Metric.closedBall (0 : E3) 4 := by
      simpa [Metric.mem_closedBall] using hx
    calc
      _ ≤ F x := Finset.single_le_sum
        (f := fun k => |fderiv ℝ (fun y => b y) x (basisVec k)|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ‖F x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ C := hC x hx'
      _ ≤ |C| + 1 := by linarith [le_abs_self C]

private theorem scaled_cutoff {η : E3 → ℝ} {B : ℝ} (hc : ContDiff ℝ ∞ η)
    (h₁ : ∀ x, ‖x‖ ≤ 3 → η x = 1) (h₀ : ∀ x, 4 ≤ ‖x‖ → η x = 0)
    (ha : ∀ x, |η x| ≤ 1)
    (hb : ∀ x j, ‖x‖ ≤ 4 → |fderiv ℝ η x (basisVec j)| ≤ B)
    {l : ℝ} (hl : 0 < l) :
    ∃ θ : E3 → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x ∈ slabCell l l l, θ x = 1) ∧
      (∀ x, 4 * l ≤ ‖x‖ → θ x = 0) ∧
      (∀ x, |θ x| ≤ 1) ∧
      (∀ x j, ‖x‖ ≤ 4 * l → |fderiv ℝ θ x (basisVec j)| ≤ B / l) ∧
      (∀ x j, 4 * l < ‖x‖ → fderiv ℝ θ x (basisVec j) = 0) := by
  let A : E3 →L[ℝ] E3 := l⁻¹ • ContinuousLinearMap.id ℝ E3
  let θ := η ∘ A
  have hn : ∀ x, ‖A x‖ = ‖x‖ / l := by
    intro x
    change ‖l⁻¹ • x‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
    ring
  have hz : ∀ x, 4 * l ≤ ‖x‖ → θ x = 0 := by
    intro x hx
    apply h₀
    rw [hn]
    exact (le_div_iff₀ hl).mpr hx
  refine ⟨θ, hc.comp A.contDiff, ?_, hz, fun x => ha _, ?_, ?_⟩
  · intro x hx
    apply h₁
    rw [hn]
    apply (div_le_iff₀ hl).mpr
    have hh := cell_in_ball hl hl hl hx
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    linarith
  · intro x j hx
    have hd := ((hc.differentiable (by simp)) (A x)).hasFDerivAt.comp x A.hasFDerivAt
    have hax : ‖A x‖ ≤ 4 := by
      rw [hn]
      exact (div_le_iff₀ hl).mpr hx
    have h := hb (A x) j hax
    change |fderiv ℝ (η ∘ A) x (basisVec j)| ≤ B / l
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    change |fderiv ℝ η (A x) (l⁻¹ • basisVec j)| ≤ _
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hl)]
    calc
      _ ≤ l⁻¹ * B := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl.le)
      _ = B / l := by ring
  · intro x j hx
    have he : θ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact hz y hy.le
    rw [he.fderiv_eq]
    simp

private theorem cubic_local_sq {l : ℝ} (hl : 0 < l) {f : E3 → ℝ}
    (hp : SlabPer l l f) (ho : OffSlab l f) (hf : LocallyIntegrable f volume)
    (hi : MemLp f 2 (volume.restrict (slabCell l l l))) :
    MemLp f 2 (volume.restrict (Metric.closedBall (0 : E3) (4 * l))) ∧
      (∫ x in Metric.closedBall (0 : E3) (4 * l), f x ^ 2) ≤
        ((shiftWindow 4).card : ℝ) * ∫ x in slabCell l l l, f x ^ 2 := by
  apply local_sq_bound hl hl hl hp ho hf hi (isCompact_closedBall _ _) (n := 4)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  norm_num
  exact ⟨(coord_le x 0).trans hx, (coord_le x 2).trans hx⟩

private theorem extend_sq {f : E3 → ℝ} {K : Set E3} (hK : IsCompact K)
    (hf : LocallyIntegrable f volume) (hz : ∀ x ∉ K, f x = 0)
    (hi : IntegrableOn (fun x => f x ^ 2) K volume) :
    MemLp f 2 volume ∧ (∫ x, f x ^ 2) = ∫ x in K, f x ^ 2 := by
  classical
  have he : K.indicator (fun x => f x ^ 2) = (fun x => f x ^ 2) := by
    funext x
    by_cases hx : x ∈ K
    · exact Set.indicator_of_mem hx _
    · simp [Set.indicator_of_notMem hx, hz x hx]
  have hi' := (integrable_indicator_iff hK.measurableSet).mpr hi
  rw [he] at hi'
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi', ?_⟩
  rw [← integral_indicator hK.measurableSet, he]

private theorem cutoff_gradient_bound {l B : ℝ} (hl : 0 < l) (hB : 0 < B)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField l l l w G)
    {θ : E3 → ℝ} (hc : ContDiff ℝ ∞ θ)
    (hz : ∀ x, 4 * l ≤ ‖x‖ → θ x = 0) (ha : ∀ x, |θ x| ≤ 1)
    (hb : ∀ x j, ‖x‖ ≤ 4 * l → |fderiv ℝ θ x (basisVec j)| ≤ B / l)
    (hd : ∀ x j, 4 * l < ‖x‖ → fderiv ℝ θ x (basisVec j) = 0)
    (i j : Fin 3) :
    let g := fun x => G x i j * θ x + w x i * fderiv ℝ θ x (basisVec j)
    MemLp g 2 volume ∧
      (∫ x, g x ^ 2) ≤
        2 * ((shiftWindow 4).card : ℝ) * (1 + 4 * B ^ 2) *
          ∫ x in slabCell l l l, frob (G x) (G x) := by
  intro g
  let K := Metric.closedBall (0 : E3) (4 * l)
  let S := slabCell l l l
  let N : ℝ := (shiftWindow 4).card
  let E := ∫ x in S, frob (G x) (G x)
  have hN : 0 ≤ N := by unfold N; positivity
  have hE : 0 ≤ E := integral_nonneg fun x => frob_nonneg_aux _
  have hk : IsCompact K := isCompact_closedBall _ _
  have hG := cubic_local_sq hl (G_per hw i j) (G_off hw i j)
    (hw.weak.locInt_G i j) (hw.l2_G i j)
  have hW := cubic_local_sq hl (w_per hw i) (w_off hw i)
    (hw.weak.locInt_u i) (hw.l2_w i)
  have hg := (hw.weak.weakD i j).mul_smooth hc
  have hgo : ∀ x ∉ K, g x = 0 := by
    intro x hx
    have hx' : 4 * l < ‖x‖ := by
      simpa [K, Metric.mem_closedBall] using hx
    simp [g, hz x hx'.le, hd x j hx']
  let F := fun x => 2 * (G x i j ^ 2 + (B / l) ^ 2 * w x i ^ 2)
  have hFi : IntegrableOn F K volume :=
    (hG.1.integrable_sq.add (hW.1.integrable_sq.const_mul ((B / l) ^ 2))).const_mul 2
  have hle : ∀ᵐ x ∂(volume.restrict K), g x ^ 2 ≤ F x := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have hx' : ‖x‖ ≤ 4 * l := by simpa [K, Metric.mem_closedBall] using hx
    have h₁ : θ x ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
      simpa [sq_abs] using h
    have h₂ : fderiv ℝ θ x (basisVec j) ^ 2 ≤ (B / l) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hb x j hx') 2
      simpa [sq_abs] using h
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (G x i j))
    have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (w x i))
    unfold g F
    nlinarith [sq_nonneg (G x i j * θ x - w x i * fderiv ℝ θ x (basisVec j))]
  have hgi : IntegrableOn (fun x => g x ^ 2) K volume := by
    have hm : AEStronglyMeasurable g (volume.restrict K) :=
      (hg.locInt_g.integrableOn_isCompact hk).aestronglyMeasurable
    apply hFi.mono'
    · simp only [sq]
      exact hm.mul hm
    · filter_upwards [hle] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx
  obtain ⟨hgm, hge⟩ := extend_sq hk hg.locInt_g hgo hgi
  refine ⟨hgm, ?_⟩
  have hGe : (∫ x in K, G x i j ^ 2) ≤ N * E := by
    apply hG.2.trans
    apply mul_le_mul_of_nonneg_left _ hN
    exact integral_mono (hw.l2_G i j).integrable_sq (int_frob hw.l2_G)
      (fun x => entry_sq_le (G x) i j)
  have hWe : (∫ x in K, w x i ^ 2) ≤ N * (4 * l ^ 2 * E) := by
    apply hW.2.trans
    apply mul_le_mul_of_nonneg_left _ hN
    apply le_trans _ (slab_poincare hl hl hl hw)
    apply integral_mono (hw.l2_w i).integrable_sq (int_vec_sq hw.l2_w)
    intro x
    simp only [vec_sq]
    exact Finset.single_le_sum (f := fun k => w x k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [hge]
  calc
    _ ≤ ∫ x in K, F x := integral_mono_ae hgi hFi hle
    _ = 2 * ((∫ x in K, G x i j ^ 2) + (B / l) ^ 2 * ∫ x in K, w x i ^ 2) := by
      unfold F
      rw [integral_const_mul, integral_add hG.1.integrable_sq
        (hW.1.integrable_sq.const_mul ((B / l) ^ 2)), integral_const_mul]
    _ ≤ 2 * (N * E + (B / l) ^ 2 * (N * (4 * l ^ 2 * E))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hGe (mul_le_mul_of_nonneg_left hWe (sq_nonneg _))) (by norm_num)
    _ = 2 * N * (1 + 4 * B ^ 2) * E := by
      field_simp
      <;> ring

private theorem cutoff_function_l2 {l : ℝ} (hl : 0 < l)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField l l l w G)
    {θ : E3 → ℝ} (hc : ContDiff ℝ ∞ θ)
    (hz : ∀ x, 4 * l ≤ ‖x‖ → θ x = 0) (ha : ∀ x, |θ x| ≤ 1)
    (i : Fin 3) : MemLp (fun x => w x i * θ x) 2 volume := by
  let K := Metric.closedBall (0 : E3) (4 * l)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hW := cubic_local_sq hl (w_per hw i) (w_off hw i)
    (hw.weak.locInt_u i) (hw.l2_w i)
  have hf := ((hw.weak.weakD i 1).mul_smooth hc).locInt_f
  have ho : ∀ x ∉ K, w x i * θ x = 0 := by
    intro x hx
    have hx' : 4 * l < ‖x‖ := by simpa [K, Metric.mem_closedBall] using hx
    simp [hz x hx'.le]
  apply (extend_sq hk hf ho ?_).1
  have hm := (hf.integrableOn_isCompact hk).aestronglyMeasurable
  apply hW.1.integrable_sq.mono'
  · simp only [sq]
    exact hm.mul hm
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have ht : θ x ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
      simpa [sq_abs] using h
    simpa using mul_le_mul_of_nonneg_left ht (sq_nonneg (w x i))

/-- Sobolev's inequality in a cubic cell, with one constant for all sizes of the cell. -/
theorem slab_sobolev : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℝ), 0 < l → ∀ (w : E3 → E3) (G : E3 → M3),
    IsSlabField l l l w G →
      IntegrableOn (fun x => ‖w x‖ ^ 6) (slabCell l l l) volume ∧
      ∫ x in slabCell l l l, ‖w x‖ ^ 6 ≤ C * (∫ x in slabCell l l l, frob (G x) (G x)) ^ 3 := by
  obtain ⟨C, hC, hs⟩ := sobolev_six
  obtain ⟨η, B, hB, hc, h₁, h₀, ha, hb⟩ := unit_cutoff
  let N : ℝ := (shiftWindow 4).card
  let A := 6 * (N + 1) * (1 + 4 * B ^ 2)
  have hN : 0 ≤ N := by unfold N; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨81 * (C * A ^ 3), by positivity, ?_⟩
  intro l hl w G hw
  let S := slabCell l l l
  let E := ∫ x in S, frob (G x) (G x)
  have hE : 0 ≤ E := integral_nonneg fun x => frob_nonneg_aux _
  obtain ⟨θ, hθ, hθ₁, hθ₀, hθa, hθb, hθd⟩ :=
    scaled_cutoff hc h₁ h₀ ha hb hl
  have hcomp : ∀ i, IntegrableOn (fun x => |w x i| ^ 6) S volume ∧
      (∫ x in S, |w x i| ^ 6) ≤ C * A ^ 3 * E ^ 3 := by
    intro i
    let f := fun x => w x i * θ x
    let g := fun j x => G x i j * θ x + w x i * fderiv ℝ θ x (basisVec j)
    have hd : ∀ j, IsWeakD j f (g j) :=
      fun j => (hw.weak.weakD i j).mul_smooth hθ
    have hgm : ∀ j, MemLp (g j) 2 volume ∧
        (∫ x, g j x ^ 2) ≤ 2 * N * (1 + 4 * B ^ 2) * E :=
      fun j => cutoff_gradient_bound hl hB hw hθ hθ₀ hθa hθb hθd i j
    have hfo : ∃ R : ℝ, ∀ᵐ x, R ≤ ‖x‖ → f x = 0 := by
      refine ⟨4 * l, ?_⟩
      filter_upwards with x
      intro hx
      simp [f, hθ₀ x hx]
    obtain ⟨hfi, hfs⟩ := hs f g hd (cutoff_function_l2 hl hw hθ hθ₀ hθa i)
      (fun j => (hgm j).1) hfo
    have he : (fun x => |f x| ^ 6) =ᵐ[volume.restrict S] (fun x => |w x i| ^ 6) := by
      filter_upwards [ae_restrict_mem (vol_slabCell hl hl hl).2.1] with x hx
      simp [f, hθ₁ x hx]
    have hsum : (∑ j, ∫ x, g j x ^ 2) ≤ A * E := by
      calc
        _ ≤ ∑ _j : Fin 3, 2 * N * (1 + 4 * B ^ 2) * E :=
          Finset.sum_le_sum fun j _ => (hgm j).2
        _ = 6 * N * (1 + 4 * B ^ 2) * E := by
          simp [Finset.sum_const, nsmul_eq_mul]
          <;> ring
        _ ≤ A * E := by
          unfold A
          apply mul_le_mul_of_nonneg_right _ hE
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
    refine ⟨hfi.integrableOn.congr he, ?_⟩
    calc
      _ = ∫ x in S, |f x| ^ 6 := integral_congr_ae he.symm
      _ ≤ ∫ x, |f x| ^ 6 :=
        setIntegral_le_integral hfi (Eventually.of_forall fun x => by positivity)
      _ ≤ C * (∑ j, ∫ x, g j x ^ 2) ^ 3 := hfs
      _ ≤ C * (A * E) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply pow_le_pow_left₀ _ hsum
        exact Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
      _ = C * A ^ 3 * E ^ 3 := by ring
  obtain ⟨hi, hle⟩ := vec_six_bound hw.l2_w hcomp
  refine ⟨hi, ?_⟩
  exact hle.trans_eq (by change 81 * (C * A ^ 3 * E ^ 3) = 81 * (C * A ^ 3) * E ^ 3; ring)

/-- Sobolev's inequality for the test fields of a shell. -/
theorem shell_sobolev : ∃ C : ℝ, 0 < C ∧ ∀ (a L : ℝ) (w : E3 → E3) (G : E3 → M3),
    IsH10Sigma (shell a L) w G →
      Integrable (fun x => ‖w x‖ ^ 6) volume ∧ ∫ x, ‖w x‖ ^ 6 ≤ C * gradSq G ^ 3 := by
  obtain ⟨C, hC, hs⟩ := sobolev_six
  refine ⟨81 * C, by positivity, ?_⟩
  intro a L w G hw
  have hcomp : ∀ i, Integrable (fun x => |w x i| ^ 6) volume ∧
      (∫ x, |w x i| ^ 6) ≤ C * gradSq G ^ 3 := by
    intro i
    have ho : ∃ R : ℝ, ∀ᵐ x, R ≤ ‖x‖ → w x i = 0 := by
      refine ⟨L * a, ?_⟩
      filter_upwards [hw.zero_off] with x hx
      intro h
      have hx' : x ∉ shell a L := fun ht => (not_lt_of_ge h) ht.2
      simp [hx hx']
    obtain ⟨hi, hle⟩ := hs (fun x => w x i) (fun j x => G x i j)
      (hw.weak.weakD i) (hw.l2_w i) (hw.l2_G i) ho
    refine ⟨hi, hle.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply pow_le_pow_left₀ _ (int_row hw.l2_G i)
    exact Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  obtain ⟨hi, hle⟩ := vec_six_bound hw.l2_w hcomp
  exact ⟨hi, hle.trans_eq (by ring)⟩

end SuspensionViscosity
