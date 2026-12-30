-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Periodic

/-!
# Fields in a cell with drops
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace DropCell

variable {N : ℕ} (S : DropCell N)

theorem V_pos : 0 < S.V := by
  exact vol_cell_pos

private def copySet (p : Fin N × (Fin 3 → ℤ)) : Set E3 :=
  (fun x => x + latticeVec S.b p.2) '' S.D p.1

private lemma compact_copySet (p : Fin N × (Fin 3 → ℤ)) :
    IsCompact (S.copySet p) := by
  exact (S.compact p.1).image (continuous_id.add continuous_const)

private lemma mem_drops_iff (x : E3) :
    x ∈ S.drops ↔ ∃ p, x ∈ S.copySet p := by
  simp only [drops, mem_iUnion, Prod.exists, copySet]

theorem measurableSet_drops : MeasurableSet S.drops := by
  unfold drops
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m =>
    (S.compact_copySet (i, m)).measurableSet

private lemma vec_sub (m n : Fin 3 → ℤ) :
    latticeVec S.b (m - n) = latticeVec S.b m - latticeVec S.b n := by
  simp [latticeVec, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

private lemma vec_neg (m : Fin 3 → ℤ) :
    latticeVec S.b (-m) = -latticeVec S.b m := by
  simp [latticeVec, Finset.sum_neg_distrib]

private lemma coord_vec (m : Fin 3 → ℤ) (k : Fin 3) :
    S.b.coord k (latticeVec S.b m) = (m k : ℝ) := by
  have hc (j : Fin 3) : S.b.coord k (S.b j) = if j = k then 1 else 0 := by
    change S.b.repr (S.b j) k = _
    simp [Finsupp.single_apply, eq_comm]
  simp [latticeVec, map_sum, hc]

private lemma mem_cell_iff (x : E3) :
    x ∈ cell S.b ↔ ∀ k, S.b.coord k x ∈ Ico (0 : ℝ) 1 := by
  rfl

private lemma copy_unique {p q : Fin N × (Fin 3 → ℤ)} {x : E3}
    (hp : x ∈ S.copySet p) (hq : x ∈ S.copySet q) : p = q := by
  by_contra hne
  obtain ⟨y, hy, rfl⟩ := hp
  obtain ⟨z, hz, he⟩ := hq
  have h : p.1 ≠ q.1 ∨ q.2 - p.2 ≠ 0 := by
    by_contra! hn
    exact hne (Prod.ext hn.1 (sub_eq_zero.mp hn.2).symm)
  apply Set.disjoint_left.mp (S.disjoint p.1 q.1 (q.2 - p.2) h) hy
  refine ⟨z, hz, ?_⟩
  change z + latticeVec S.b (q.2 - p.2) = y
  change z + latticeVec S.b q.2 = y + latticeVec S.b p.2 at he
  rw [S.vec_sub, ← add_sub_assoc, he, add_sub_cancel_right]

private lemma exists_cell_shift (x : E3) :
    ∃ m : Fin 3 → ℤ, x + latticeVec S.b m ∈ cell S.b := by
  refine ⟨fun k => -⌊S.b.coord k x⌋, (S.mem_cell_iff _).mpr ?_⟩
  intro k
  rw [map_add, S.coord_vec]
  simp only [Int.cast_neg]
  constructor
  · linarith [Int.floor_le (S.b.coord k x)]
  · linarith [Int.lt_floor_add_one (S.b.coord k x)]

private lemma cell_shift_unique {x : E3} {m n : Fin 3 → ℤ}
    (hm : x + latticeVec S.b m ∈ cell S.b)
    (hn : x + latticeVec S.b n ∈ cell S.b) : m = n := by
  funext k
  have hm' := (S.mem_cell_iff _).mp hm k
  have hn' := (S.mem_cell_iff _).mp hn k
  rw [map_add, S.coord_vec] at hm' hn'
  have h₁ : (m k : ℝ) < (n k : ℝ) + 1 := by
    linarith [hm'.2, hn'.1]
  have h₂ : (n k : ℝ) < (m k : ℝ) + 1 := by
    linarith [hn'.2, hm'.1]
  have h₃ : m k < n k + 1 := by exact_mod_cast h₁
  have h₄ : n k < m k + 1 := by exact_mod_cast h₂
  omega

-- Only finitely many translates meet a bounded coordinate box.
private lemma finite_shifts (B : Set E3) (R : Fin 3 → ℝ)
    (hB : ∀ x ∈ B, ∀ k, |S.b.coord k x| ≤ R k) :
    ∃ T : Finset (Fin 3 → ℤ), ∀ (i : Fin N) (m : Fin 3 → ℤ) (x : E3),
      x ∈ B → x ∈ S.copySet (i, m) → m ∈ T := by
  classical
  have hC : IsCompact (⋃ i, S.D i) := isCompact_iUnion S.compact
  choose C hC' using fun k : Fin 3 =>
    hC.exists_bound_of_continuousOn
      (S.b.coord k).continuous_of_finiteDimensional.continuousOn
  let M : Fin 3 → ℤ := fun k => ⌈R k + C k⌉
  refine ⟨Finset.Icc (-M) M, ?_⟩
  intro i m x hx hxm
  obtain ⟨y, hy, rfl⟩ := hxm
  have hb (k : Fin 3) : |(m k : ℝ)| ≤ (M k : ℝ) := by
    have h₁ := hB (y + latticeVec S.b m) hx k
    rw [map_add, S.coord_vec] at h₁
    have h₂ := hC' k y (mem_iUnion.mpr ⟨i, hy⟩)
    rw [Real.norm_eq_abs] at h₂
    have h₃ : R k + C k ≤ (M k : ℝ) := Int.le_ceil _
    obtain ⟨ha, hb⟩ := abs_le.mp h₁
    obtain ⟨hc, hd⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply Finset.mem_Icc.mpr
  constructor
  · intro k
    change -M k ≤ m k
    exact_mod_cast (abs_le.mp (hb k)).1
  · intro k
    exact_mod_cast (abs_le.mp (hb k)).2

private lemma finite_cell_shifts :
    ∃ T : Finset (Fin 3 → ℤ), ∀ (i : Fin N) (m : Fin 3 → ℤ) (x : E3),
      x ∈ cell S.b → x ∈ S.copySet (i, m) → m ∈ T := by
  apply S.finite_shifts (cell S.b) (fun _ => 1)
  intro x hx k
  have h := (S.mem_cell_iff x).mp hx k
  rw [abs_of_nonneg h.1]
  exact h.2.le

private lemma closed_copies (P : Fin N × (Fin 3 → ℤ) → Prop) :
    IsClosed {x | ∃ p, P p ∧ x ∈ S.copySet p} := by
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hK : IsCompact (Metric.closedBall x 1) := isCompact_closedBall _ _
  choose R hR using fun k : Fin 3 =>
    hK.exists_bound_of_continuousOn
      (S.b.coord k).continuous_of_finiteDimensional.continuousOn
  obtain ⟨T, hT⟩ := S.finite_shifts (Metric.closedBall x 1) R (by
    intro y hy k
    simpa only [Real.norm_eq_abs] using hR k y hy)
  have he : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, ∀ m : ↥T,
      P (i, m.val) → y ∉ S.copySet (i, m.val) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun m => ?_
    by_cases hp : P (i, m.val)
    · have hn : x ∉ S.copySet (i, m.val) := by
        intro hh
        exact hx ⟨(i, m.val), hp, hh⟩
      have ho := (S.compact_copySet (i, m.val)).isClosed.isOpen_compl
      filter_upwards [ho.mem_nhds hn] with y hy
      exact fun _ => hy
    · exact Eventually.of_forall fun _ h => (hp h).elim
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one, he] with y hy hey
  rintro ⟨⟨i, m⟩, hp, hm⟩
  have ht := hT i m y (Metric.ball_subset_closedBall hy) hm
  exact hey i ⟨m, ht⟩ hp hm

theorem closed_drops : IsClosed S.drops := by
  have h : S.drops = {x | ∃ p, True ∧ x ∈ S.copySet p} := by
    ext x
    simp [S.mem_drops_iff]
  rw [h]
  exact S.closed_copies (fun _ => True)

theorem complement_nonempty : S.dropsᶜ.Nonempty := by
  classical
  by_contra hn
  have hall (x : E3) : x ∈ S.drops := by
    by_contra hx
    exact hn ⟨x, hx⟩
  obtain ⟨⟨i, m⟩, hm⟩ := (S.mem_drops_iff 0).mp (hall 0)
  obtain ⟨y, hy, _⟩ := hm
  let p : Fin N × (Fin 3 → ℤ) := (i, 0)
  let q : Fin N × (Fin 3 → ℤ) := (i, 1)
  have hc : (S.copySet p)ᶜ = {x | ∃ r, r ≠ p ∧ x ∈ S.copySet r} := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr⟩ := (S.mem_drops_iff x).mp (hall x)
      refine ⟨r, ?_, hr⟩
      rintro rfl
      exact hx hr
    · rintro ⟨r, hr, hxr⟩ hxp
      exact hr (S.copy_unique hxr hxp)
  have ho : IsOpen (S.copySet p) := by
    apply isClosed_compl_iff.mp
    rw [hc]
    exact S.closed_copies (fun r => r ≠ p)
  have hcl : IsClopen (S.copySet p) := by
    have hclosed := (S.compact_copySet p).isClosed
    constructor <;> assumption
  have hp : (S.copySet p).Nonempty :=
    ⟨y + latticeVec S.b p.2, y, hy, rfl⟩
  have hu := hcl.eq_univ hp
  have hq : y + latticeVec S.b q.2 ∈ S.copySet q := ⟨y, hy, rfl⟩
  have hp' : y + latticeVec S.b q.2 ∈ S.copySet p := by
    rw [hu]
    exact mem_univ _
  have he := congrArg Prod.snd (S.copy_unique hp' hq)
  have he' : (0 : ℤ) = 1 := congrFun he 0
  norm_num at he'

theorem complement_shift {x : E3} (hx : x ∉ S.drops) (m : Fin 3 → ℤ) :
    x + latticeVec S.b m ∉ S.drops := by
  intro h
  obtain ⟨⟨i, n⟩, hn⟩ := (S.mem_drops_iff _).mp h
  obtain ⟨y, hy, he⟩ := hn
  apply hx
  apply (S.mem_drops_iff x).mpr
  refine ⟨(i, n - m), y, hy, ?_⟩
  change y + latticeVec S.b (n - m) = x
  change y + latticeVec S.b n = x + latticeVec S.b m at he
  rw [S.vec_sub, ← add_sub_assoc, he, add_sub_cancel_right]

theorem matrix_volume_pos : 0 < volume (cell S.b \ S.drops) := by
  by_contra! hn
  have hz : volume (cell S.b \ S.drops) = 0 := le_antisymm hn bot_le
  have hm : MeasurableSet (cell S.b \ S.drops) :=
    measurableSet_cell.diff S.measurableSet_drops
  let A := fun m : Fin 3 → ℤ =>
    (fun x => x + latticeVec S.b m) ⁻¹' (cell S.b \ S.drops)
  have ha (m : Fin 3 → ℤ) : volume (A m) = 0 := by
    have ht := measurePreserving_add_right (volume : Measure E3) (latticeVec S.b m)
    exact (ht.measure_preimage hm.nullMeasurableSet).trans hz
  have hs : S.dropsᶜ ⊆ ⋃ m, A m := by
    intro x hx
    obtain ⟨m, hm'⟩ := S.exists_cell_shift x
    exact mem_iUnion.mpr ⟨m, hm', S.complement_shift hx m⟩
  have hp := S.closed_drops.isOpen_compl.measure_pos volume S.complement_nonempty
  exact hp.ne' (measure_mono_null hs (measure_iUnion_null ha))

-- A finite disjoint partition, written with indicators.
private lemma integral_partition {ι : Type*} (T : Finset ι)
    (U : Set E3) (A : ι → Set E3) (f : E3 → ℝ)
    (hU : MeasurableSet U) (hA : ∀ p, MeasurableSet (A p))
    (hi : ∀ p ∈ T, Integrable ((A p).indicator f) volume)
    (hcover : ∀ x, x ∈ U ↔ ∃ p ∈ T, x ∈ A p)
    (huniq : ∀ x p q, x ∈ A p → x ∈ A q → p = q) :
    ∫ x in U, f x = ∑ p ∈ T, ∫ x in A p, f x := by
  classical
  have he : U.indicator f = fun x => ∑ p ∈ T, (A p).indicator f x := by
    funext x
    by_cases hx : x ∈ U
    · obtain ⟨p, hp, hxp⟩ := (hcover x).mp hx
      rw [indicator_of_mem hx, Finset.sum_eq_single_of_mem p hp]
      · rw [indicator_of_mem hxp]
      · intro q hq hqp
        exact indicator_of_notMem (fun hxq => hqp (huniq x q p hxq hxp)) _
    · rw [indicator_of_notMem hx]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      exact indicator_of_notMem (fun hxp => hx ((hcover x).mpr ⟨p, hp, hxp⟩)) _
  rw [← integral_indicator hU, he,
    integral_finsetSum T (f := fun p => (A p).indicator f) hi]
  exact Finset.sum_congr rfl fun p _ => integral_indicator (hA p)

private def slice (i : Fin N) (m : Fin 3 → ℤ) : Set E3 :=
  S.D i ∩ (fun x => x + latticeVec S.b m) ⁻¹' cell S.b

private lemma measurable_slice (i : Fin N) (m : Fin 3 → ℤ) :
    MeasurableSet (S.slice i m) := by
  exact (S.compact i).measurableSet.inter
    (measurableSet_cell.preimage (continuous_id.add continuous_const).measurable)

private lemma translated_indicator {f : E3 → ℝ} (hf : IsPer S.b f)
    (i : Fin N) (m : Fin 3 → ℤ) :
    (cell S.b ∩ S.copySet (i, m)).indicator f =
      fun x => (S.slice i m).indicator f (x + latticeVec S.b (-m)) := by
  classical
  funext x
  have he : x + latticeVec S.b (-m) + latticeVec S.b m = x := by
    rw [S.vec_neg]
    abel
  have hm : x ∈ cell S.b ∩ S.copySet (i, m) ↔
      x + latticeVec S.b (-m) ∈ S.slice i m := by
    constructor
    · rintro ⟨hx, y, hy, hxy⟩
      constructor
      · rw [← hxy, S.vec_neg, add_neg_cancel_right]
        exact hy
      · change x + latticeVec S.b (-m) + latticeVec S.b m ∈ cell S.b
        rwa [he]
    · rintro ⟨hy, hx⟩
      change x + latticeVec S.b (-m) + latticeVec S.b m ∈ cell S.b at hx
      rw [he] at hx
      exact ⟨hx, x + latticeVec S.b (-m), hy, he⟩
  by_cases h : x ∈ cell S.b ∩ S.copySet (i, m)
  · rw [indicator_of_mem h, indicator_of_mem (hm.mp h), hf (-m) x]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mpr h)]

/-- Integrals of periodic functions over the drops in one cell. -/
theorem setIntegral_drops {f : E3 → ℝ} (hf : IsPer S.b f) (hi : ∀ i, IntegrableOn f (S.D i) volume) :
    ∫ x in cell S.b ∩ S.drops, f x = ∑ i, ∫ x in S.D i, f x := by
  classical
  obtain ⟨T, hT⟩ := S.finite_cell_shifts
  let A := fun p : Fin N × (Fin 3 → ℤ) => cell S.b ∩ S.copySet p
  have hA (p) : MeasurableSet (A p) :=
    measurableSet_cell.inter (S.compact_copySet p).measurableSet
  have his (i : Fin N) (m : Fin 3 → ℤ) :
      Integrable ((S.slice i m).indicator f) volume := by
    exact (integrable_indicator_iff (S.measurable_slice i m)).mpr
      ((hi i).mono_set inter_subset_left)
  have hit (p : Fin N × (Fin 3 → ℤ)) :
      Integrable ((A p).indicator f) volume := by
    rcases p with ⟨i, m⟩
    change Integrable ((cell S.b ∩ S.copySet (i, m)).indicator f) volume
    rw [S.translated_indicator hf i m]
    have ht := measurePreserving_add_right (volume : Measure E3) (latticeVec S.b (-m))
    have hmap : Integrable ((S.slice i m).indicator f)
        (Measure.map (fun x => x + latticeVec S.b (-m)) volume) := by
      rw [ht.map_eq]
      exact his i m
    exact (integrable_map_measure hmap.aestronglyMeasurable
      ht.measurable.aemeasurable).mp hmap
  have htrans (i : Fin N) (m : Fin 3 → ℤ) :
      ∫ x in A (i, m), f x = ∫ x in S.slice i m, f x := by
    rw [← integral_indicator (hA (i, m))]
    change (∫ x, (cell S.b ∩ S.copySet (i, m)).indicator f x) = _
    rw [S.translated_indicator hf i m]
    rw [integral_add_right_eq_self, integral_indicator (S.measurable_slice i m)]
  have hpart :
      ∫ x in cell S.b ∩ S.drops, f x =
        ∑ p ∈ Finset.univ ×ˢ T, ∫ x in A p, f x := by
    apply integral_partition _ _ A f
      (measurableSet_cell.inter S.measurableSet_drops) hA (fun p _ => hit p)
    · intro x
      constructor
      · rintro ⟨hx, hd⟩
        obtain ⟨⟨i, m⟩, hm⟩ := (S.mem_drops_iff x).mp hd
        exact ⟨(i, m), Finset.mem_product.mpr
          ⟨Finset.mem_univ _, hT i m x hx hm⟩, hx, hm⟩
      · rintro ⟨p, _, hx, hp⟩
        exact ⟨hx, (S.mem_drops_iff x).mpr ⟨p, hp⟩⟩
    · intro x p q hp hq
      exact S.copy_unique hp.2 hq.2
  rw [hpart, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ m ∈ T, ∫ x in S.slice i m, f x :=
      Finset.sum_congr rfl fun m _ => htrans i m
    _ = ∫ x in S.D i, f x := by
      symm
      apply integral_partition T _ (S.slice i) f
        (S.compact i).measurableSet (S.measurable_slice i) (fun m _ => his i m)
      · intro x
        constructor
        · intro hx
          obtain ⟨m, hm⟩ := S.exists_cell_shift x
          have ht := hT i m (x + latticeVec S.b m) hm ⟨x, hx, rfl⟩
          exact ⟨m, ht, hx, hm⟩
        · rintro ⟨m, _, hm⟩
          exact hm.1
      · intro x m n hm hn
        exact S.cell_shift_unique hm.2 hn.2

theorem phi_bounds : 0 ≤ S.phi ∧ S.phi < 1 ∧ (0 < N → 0 < S.phi) := by
  have hvol : vol (cell S.b ∩ S.drops) = ∑ i, vol (S.D i) := by
    have h := S.setIntegral_drops (f := fun _ => (1 : ℝ))
      (fun _ _ => rfl) (fun i => integrableOn_const (S.compact i).measure_lt_top.ne)
    simpa [vol, setIntegral_const, Measure.real] using h
  have hlt : volume (cell S.b ∩ S.drops) < volume (cell S.b) := by
    refine lt_of_le_of_ne (measure_mono inter_subset_left) ?_
    intro he
    have hz : volume (cell S.b \ (cell S.b ∩ S.drops)) = 0 := by
      rw [measure_diff inter_subset_left
        (measurableSet_cell.inter S.measurableSet_drops).nullMeasurableSet
        (ne_top_of_le_ne_top volume_cell_lt_top.ne (measure_mono inter_subset_left)),
        he, tsub_self]
    have he' : cell S.b \ (cell S.b ∩ S.drops) = cell S.b \ S.drops := by
      ext x
      simp only [mem_diff, mem_inter_iff]
      tauto
    rw [he'] at hz
    exact S.matrix_volume_pos.ne' hz
  have hreal : (∑ i, vol (S.D i)) < S.V := by
    rw [← hvol]
    exact (ENNReal.toReal_lt_toReal (hlt.trans volume_cell_lt_top).ne
      volume_cell_lt_top.ne).mpr hlt
  have hn (i : Fin N) : 0 ≤ vol (S.D i) := ENNReal.toReal_nonneg
  unfold phi
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => hn i) S.V_pos.le,
    (div_lt_one S.V_pos).mpr hreal, ?_⟩
  intro hN
  let i : Fin N := ⟨0, hN⟩
  have hp : 0 < vol (S.D i) := by
    exact ENNReal.toReal_pos
      (ne_of_gt ((S.vol_pos i).trans_le (measure_mono interior_subset)))
      (S.compact i).measure_lt_top.ne
  apply div_pos _ S.V_pos
  exact hp.trans_le (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))

private lemma area_mem (i : Fin N) : ∀ᵐ x ∂(S.area i), x ∈ S.D i := by
  have hf : ∀ᵐ x ∂(S.area i), x ∈ frontier (S.D i) := by
    rw [ae_iff]
    exact S.area_supp i
  filter_upwards [hf] with x hx
  exact (S.compact i).isClosed.closure_eq ▸ frontier_subset_closure hx

private lemma continuous_mul_integrable {ν : Measure E3} {K : Set E3}
    (hK : IsCompact K) (hm : ∀ᵐ x ∂ν, x ∈ K)
    {f g : E3 → ℝ} (hf : Continuous f) (hg : Integrable g ν) :
    Integrable (fun x => f x * g x) ν := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hm] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private lemma green_integrable {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) (i : Fin N) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k j : Fin 3) :
    IntegrableOn (fun x => v x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x)
      (S.D i) volume ∧
    Integrable (fun x => φ x * S.n i x j * tr i x k) (S.area i) := by
  letI := S.area_finite i
  have hm := ae_restrict_mem (μ := volume) (S.compact i).measurableSet
  have hd : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hu := (hv.h1.weak.locInt_u k).integrableOn_isCompact (S.compact i)
  have hg := (hv.h1.weak.locInt_G k j).integrableOn_isCompact (S.compact i)
  have h₁ := continuous_mul_integrable (S.compact i) hm hd hu
  have h₂ := continuous_mul_integrable (S.compact i) hm hφ.continuous hg
  constructor
  · have h₁' : IntegrableOn (fun x => v x k * fderiv ℝ φ x (basisVec j))
        (S.D i) volume := by
      simpa only [IntegrableOn, mul_comm] using h₁
    have h₂' : IntegrableOn (fun x => G x k j * φ x) (S.D i) volume := by
      simpa only [IntegrableOn, mul_comm] using h₂
    exact h₁'.add h₂'
  · have hn : Continuous (fun x => S.n i x j) := by
      have hc := S.n_cont i
      fun_prop
    exact continuous_mul_integrable (S.compact i) (S.area_mem i)
      (hφ.continuous.mul hn) ((hv.l2_tr i k).integrable (by norm_num))

theorem IsPerField.add {v w : E3 → E3} {G K : E3 → M3} {tr ts : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) (hw : S.IsPerField w K ts) :
    S.IsPerField (fun x => v x + w x) (fun x => G x + K x) (fun i x => tr i x + ts i x) := by
  refine ⟨hv.h1.add hw.h1, ?_, ?_, ?_⟩
  · unfold IsSolenoidal
    filter_upwards [hv.div, hw.div] with x hx hy
    rw [Matrix.trace_add, hx, hy, add_zero]
  · intro i k
    simp only [PiLp.add_apply]
    exact (hv.l2_tr i k).add (hw.l2_tr i k)
  · intro i φ hφ hc k j
    obtain ⟨h₁, h₂⟩ := S.green_integrable hv i hφ k j
    obtain ⟨h₃, h₄⟩ := S.green_integrable hw i hφ k j
    calc
      _ = (∫ x in S.D i, v x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) +
          ∫ x in S.D i, w x k * fderiv ℝ φ x (basisVec j) + K x k j * φ x := by
        rw [← integral_add h₁ h₃]
        apply integral_congr_ae
        filter_upwards with x
        simp only [PiLp.add_apply, Matrix.add_apply]
        ring
      _ = _ := by
        rw [hv.green i φ hφ hc k j, hw.green i φ hφ hc k j, ← integral_add h₂ h₄]
        apply integral_congr_ae
        filter_upwards with x
        simp only [PiLp.add_apply]
        ring

theorem IsPerField.smul {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3} (r : ℝ)
    (hv : S.IsPerField v G tr) :
    S.IsPerField (fun x => r • v x) (fun x => r • G x) (fun i x => r • tr i x) := by
  refine ⟨hv.h1.smul r, ?_, ?_, ?_⟩
  · unfold IsSolenoidal
    filter_upwards [hv.div] with x hx
    rw [Matrix.trace_smul, hx, smul_zero]
  · intro i k
    simpa only [PiLp.smul_apply, smul_eq_mul] using (hv.l2_tr i k).const_mul r
  · intro i φ hφ hc k j
    calc
      _ = r * ∫ x in S.D i, v x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      _ = _ := by
        rw [hv.green i φ hφ hc k j, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring

private lemma cutoff (i : Fin N) :
    ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ S.D i, φ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨C, hC⟩ := (S.compact i).exists_bound_of_continuousOn
    (continuous_id : Continuous (fun x : E3 => x)).continuousOn
  let b : ContDiffBump (0 : E3) :=
    ⟨|C| + 1, |C| + 2, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  intro x hx
  have hb : x ∈ Metric.ball (0 : E3) b.rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < |C| + 1
    have h := hC x hx
    change ‖x‖ ≤ C at h
    linarith [le_abs_self C]
  filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

private lemma green_coordinate {v : E3 → E3} {G : E3 → M3}
    {tr : Fin N → E3 → E3} (hv : S.IsPerField v G tr) (i : Fin N) (k j : Fin 3) :
    ∫ x in S.D i, G x k j = ∫ x, S.n i x j * tr i x k ∂(S.area i) := by
  obtain ⟨φ, hφ, hc, he⟩ := S.cutoff i
  calc
    _ = ∫ x in S.D i, v x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (S.compact i).measurableSet] with x hx
      have h := he x hx
      rw [h.fderiv_eq, h.self_of_nhds]
      simp
    _ = _ := by
      rw [hv.green i φ hφ hc k j]
      apply integral_congr_ae
      filter_upwards [S.area_mem i] with x hx
      rw [(he x hx).self_of_nhds, one_mul]

/-- The flux of a field of `V_per` through the surface of every drop vanishes. -/
theorem IsPerField.flux_eq_zero {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) (i : Fin N) : ∫ x, ⟪tr i x, S.n i x⟫ ∂(S.area i) = 0 := by
  letI := S.area_finite i
  have hi (k : Fin 3) : Integrable (fun x => S.n i x k * tr i x k) (S.area i) := by
    have hn : Continuous (fun x => S.n i x k) := by
      have hc := S.n_cont i
      fun_prop
    exact continuous_mul_integrable (S.compact i) (S.area_mem i) hn
      ((hv.l2_tr i k).integrable (by norm_num))
  have hg (k : Fin 3) : IntegrableOn (fun x => G x k k) (S.D i) volume :=
    (hv.h1.weak.locInt_G k k).integrableOn_isCompact (S.compact i)
  calc
    _ = ∫ x, ∑ k, S.n i x k * tr i x k ∂(S.area i) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
    _ = ∑ k, ∫ x, S.n i x k * tr i x k ∂(S.area i) :=
      integral_finsetSum Finset.univ
        (f := fun k x => S.n i x k * tr i x k) (fun k _ => hi k)
    _ = ∑ k, ∫ x in S.D i, G x k k := by
      exact Finset.sum_congr rfl fun k _ => (S.green_coordinate hv i k k).symm
    _ = ∫ x in S.D i, ∑ k, G x k k :=
      (integral_finsetSum Finset.univ (μ := volume.restrict (S.D i))
        (f := fun k x => G x k k) (fun k _ => hg k)).symm
    _ = 0 := by
      have hd : ∀ᵐ x ∂(volume.restrict (S.D i)), (G x).trace = 0 :=
        ae_restrict_of_ae hv.div
      have he : (fun x => ∑ k, G x k k) =ᵐ[volume.restrict (S.D i)]
          fun _ => (0 : ℝ) := by
        filter_upwards [hd] with x hx
        simpa [Matrix.trace] using hx
      rw [integral_congr_ae he, integral_zero]

private lemma curvature_test (i : Fin N) (f : E3 → E3) (L : M3)
    (hf : ContDiff ℝ ∞ f) (hL : ∀ x, gradMat f x = L) :
    ∫ x, S.kap i x * ⟪f x, S.n i x⟫ ∂(S.area i) =
      ∫ x, frob ((1 : M3) - outer (S.n i x) (S.n i x)) L ∂(S.area i) := by
  obtain ⟨φ, hφ, hc, he⟩ := S.cutoff i
  let g : E3 → E3 := fun x => φ x • f x
  have hg : ContDiff ℝ ∞ g := hφ.smul hf
  have hgc : HasCompactSupport g := by
    have hs : Function.support g ⊆ Function.support φ := by
      intro x hx
      show φ x ≠ 0
      intro h
      apply hx
      simp [g, h]
    exact IsCompact.of_isClosed_subset hc isClosed_closure (closure_mono hs)
  have heq (x : E3) (hx : x ∈ S.D i) : g =ᶠ[𝓝 x] f := by
    filter_upwards [he x hx] with y hy
    simp [g, hy]
  calc
    _ = ∫ x, S.kap i x * ⟪g x, S.n i x⟫ ∂(S.area i) := by
      apply integral_congr_ae
      filter_upwards [S.area_mem i] with x hx
      rw [(heq x hx).self_of_nhds]
    _ = ∫ x, frob ((1 : M3) - outer (S.n i x) (S.n i x))
        (gradMat g x) ∂(S.area i) := (S.curvature i g hg hgc).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [S.area_mem i] with x hx
      have hd : gradMat g x = gradMat f x := by
        unfold gradMat
        rw [(heq x hx).fderiv_eq]
      rw [hd, hL]

private def mulLinear (L : M3) : E3 →ₗ[ℝ] E3 where
  toFun := mulV L
  map_add' := by
    intro x y
    ext i
    change (∑ j, L i j * (x j + y j)) =
      (∑ j, L i j * x j) + ∑ j, L i j * y j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext i
    change (∑ j, L i j * (c * x j)) = c * ∑ j, L i j * x j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma gradMat_mulV (L : M3) (x : E3) : gradMat (mulV L) x = L := by
  let A := (mulLinear L).toContinuousLinearMap
  have hd : fderiv ℝ (mulV L) x = A := A.hasFDerivAt.fderiv
  ext i j
  change fderiv ℝ (mulV L) x (basisVec j) i = L i j
  rw [hd]
  change (∑ k, L i k * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) = L i j
  simp [Pi.single_apply]

/-- On a closed surface `∫ kap n dS = 0`, and `∫ kap (L x) · n dS = ∫ (I - n ⊗ n) : L dS`. -/
theorem curvature_affine (i : Fin N) (L : M3) (W : E3) :
    ∫ x, S.kap i x * ⟪W, S.n i x⟫ ∂(S.area i) = 0 ∧
    ∫ x, S.kap i x * ⟪mulV L x, S.n i x⟫ ∂(S.area i) =
      ∫ x, frob ((1 : M3) - outer (S.n i x) (S.n i x)) L ∂(S.area i) := by
  constructor
  · have hd : ∀ x, gradMat (fun _ => W) x = 0 := by
      intro x
      ext k j
      simp [gradMat]
    rw [S.curvature_test i (fun _ => W) 0 contDiff_const hd]
    simp [frob]
  · have hc : ContDiff ℝ ∞ (mulV L) :=
      (mulLinear L).toContinuousLinearMap.contDiff
    exact S.curvature_test i (mulV L) L hc (gradMat_mulV L)

private lemma sym_entry (A : M3) (i j : Fin 3) :
    symPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  simp [symPart]

private lemma sym_add_entry (A B : M3) (i j : Fin 3) :
    symPart (A + B) i j = symPart A i j + symPart B i j := by
  simp only [sym_entry, Matrix.add_apply]
  ring

private lemma sym_smul_entry (r : ℝ) (A : M3) (i j : Fin 3) :
    symPart (r • A) i j = r * symPart A i j := by
  simp only [sym_entry, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma sym_memLp {ν : Measure E3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 ν) (i j : Fin 3) :
    MemLp (fun x => symPart (G x) i j) 2 ν := by
  simp only [sym_entry]
  exact ((hG i j).add (hG j i)).const_mul (1 / 2 : ℝ)

private lemma weighted_eq (μ lam : ℝ) (f : E3 → ℝ) :
    (fun x => 2 * S.visc μ lam x * f x) =
      fun x => 2 * μ * f x + 2 * (lam * μ - μ) * S.drops.indicator f x := by
  classical
  funext x
  by_cases hx : x ∈ S.drops
  · simp only [visc, if_pos hx, indicator_of_mem hx]
    ring
  · simp [visc, hx]

private lemma weighted_integrable {ν : Measure E3} (μ lam : ℝ) {f : E3 → ℝ}
    (hf : Integrable f ν) : Integrable (fun x => 2 * S.visc μ lam x * f x) ν := by
  rw [S.weighted_eq μ lam f]
  exact (hf.const_mul _).add ((hf.indicator S.measurableSet_drops).const_mul _)

private lemma form_integrable (μ lam : ℝ) {G K : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (cell S.b))) :
    IntegrableOn (fun x => 2 * S.visc μ lam x * frob (symPart (G x)) (symPart (K x)))
      (cell S.b) volume := by
  apply S.weighted_integrable μ lam
  unfold frob
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (sym_memLp hG i j).integrable_mul (sym_memLp hK i j)

private lemma form_comm_aux (μ lam : ℝ) (G K : E3 → M3) :
    S.form μ lam G K = S.form μ lam K G := by
  unfold form
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  unfold frob
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma form_add_aux (μ lam : ℝ) {G M K : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b)))
    (hM : ∀ i j, MemLp (fun x => M x i j) 2 (volume.restrict (cell S.b)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (cell S.b))) :
    S.form μ lam (fun x => G x + M x) K =
      S.form μ lam G K + S.form μ lam M K := by
  unfold form
  rw [← mul_add, ← integral_add (S.form_integrable μ lam hG hK)
    (S.form_integrable μ lam hM hK)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [frob, sym_add_entry, add_mul, Finset.sum_add_distrib, mul_add]

private lemma form_smul_aux (μ lam r : ℝ) (G K : E3 → M3) :
    S.form μ lam (fun x => r • G x) K = r * S.form μ lam G K := by
  unfold form
  rw [mul_left_comm r]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : frob (symPart (r • G x)) (symPart (K x)) =
      r * frob (symPart (G x)) (symPart (K x)) := by
    unfold frob
    simp only [sym_smul_entry, Finset.mul_sum, mul_assoc]
  rw [he]
  ring

private lemma form_nonneg_aux {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 ≤ lam)
    (G : E3 → M3) : 0 ≤ S.form μ lam G G := by
  unfold form
  apply mul_nonneg (inv_nonneg.mpr S.V_pos.le)
  apply integral_nonneg
  intro x
  have hv : 0 ≤ S.visc μ lam x := by
    unfold visc
    split
    · exact mul_nonneg hl hμ.le
    · exact hμ.le
  apply mul_nonneg (mul_nonneg (by norm_num) hv)
  unfold frob
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma quadratic_bound {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    · have ht := h (-(c + 1) / (2 * b))
      have he : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
        field_simp
      rw [he] at ht
      linarith
  · have ht := mul_nonneg ha.le (h (-b / a))
    have he : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) =
        a * c - b ^ 2 := by
      field_simp
      <;> ring
    rw [he] at ht
    exact sub_nonneg.mp ht

private lemma form_cauchy {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 ≤ lam)
    {G K : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (cell S.b))) :
    S.form μ lam G K ^ 2 ≤ S.form μ lam G G * S.form μ lam K K := by
  apply quadratic_bound (S.form_nonneg_aux hμ hl G)
  intro t
  let A : E3 → M3 := fun x => t • G x
  let H : E3 → M3 := fun x => A x + K x
  have hA (i j : Fin 3) :
      MemLp (fun x => A x i j) 2 (volume.restrict (cell S.b)) := by
    simpa only [A, Matrix.smul_apply, smul_eq_mul] using (hG i j).const_mul t
  have hH (i j : Fin 3) :
      MemLp (fun x => H x i j) 2 (volume.restrict (cell S.b)) := by
    simp only [H, Matrix.add_apply]
    exact (hA i j).add (hK i j)
  have h₁ : S.form μ lam H H = S.form μ lam A H + S.form μ lam K H :=
    S.form_add_aux μ lam hA hK hH
  have h₂ : S.form μ lam A H =
      t * (t * S.form μ lam G G + S.form μ lam K G) := by
    calc
      _ = t * S.form μ lam G H := S.form_smul_aux μ lam t G H
      _ = t * S.form μ lam H G := by rw [S.form_comm_aux μ lam G H]
      _ = t * (S.form μ lam A G + S.form μ lam K G) := by
        rw [show S.form μ lam H G = _ from S.form_add_aux μ lam hA hK hG]
      _ = _ := by
        rw [show S.form μ lam A G = _ from S.form_smul_aux μ lam t G G]
  have h₃ : S.form μ lam K H =
      t * S.form μ lam G K + S.form μ lam K K := by
    rw [S.form_comm_aux μ lam K H]
    rw [show S.form μ lam H K = _ from S.form_add_aux μ lam hA hK hK]
    rw [show S.form μ lam A K = _ from S.form_smul_aux μ lam t G K]
  have hp := S.form_nonneg_aux hμ hl H
  rw [h₁, h₂, h₃, S.form_comm_aux μ lam K G] at hp
  linarith

/-- The form is bilinear, symmetric and nonnegative, and it satisfies the Cauchy--Schwarz
inequality. -/
theorem form_props {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 ≤ lam) {G K M : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (cell S.b)))
    (hM : ∀ i j, MemLp (fun x => M x i j) 2 (volume.restrict (cell S.b))) (r : ℝ) :
    S.form μ lam G K = S.form μ lam K G ∧
    S.form μ lam (fun x => G x + M x) K = S.form μ lam G K + S.form μ lam M K ∧
    S.form μ lam (fun x => r • G x) K = r * S.form μ lam G K ∧
    0 ≤ S.diss μ lam G ∧ S.form μ lam G K ^ 2 ≤ S.diss μ lam G * S.diss μ lam K := by
  exact ⟨S.form_comm_aux μ lam G K, S.form_add_aux μ lam hG hM hK,
    S.form_smul_aux μ lam r G K, S.form_nonneg_aux hμ hl G,
    S.form_cauchy hμ hl hG hK⟩

private lemma sym_integrable_compact {v : E3 → E3} {G : E3 → M3}
    (hv : IsWeakGrad v G) {K : Set E3} (hK : IsCompact K) (i j : Fin 3) :
    IntegrableOn (fun x => symPart (G x) i j) K volume := by
  simp only [sym_entry]
  exact (((hv.locInt_G i j).integrableOn_isCompact hK).add
    ((hv.locInt_G j i).integrableOn_isCompact hK)).const_mul _

private lemma cell_finite : IsFiniteMeasure (volume.restrict (cell S.b)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact volume_cell_lt_top

private lemma integral_sym_zero {v : E3 → E3} {G : E3 → M3}
    (hv : IsH1Per S.b v G) (i j : Fin 3) :
    ∫ x in cell S.b, symPart (G x) i j = 0 := by
  letI := S.cell_finite
  have h₁ := (hv.l2_G i j).integrable (by norm_num)
  have h₂ := (hv.l2_G j i).integrable (by norm_num)
  simp only [sym_entry]
  rw [integral_const_mul, integral_add h₁ h₂, hv.integral_grad_eq_zero i j,
    hv.integral_grad_eq_zero j i]
  ring

private lemma weighted_sym_integral (μ lam : ℝ) {v : E3 → E3} {G : E3 → M3}
    (hv : IsH1Per S.b v G) (i j : Fin 3) :
    ∫ x in cell S.b, 2 * S.visc μ lam x * symPart (G x) i j =
      2 * (lam * μ - μ) * ∑ k, ∫ x in S.D k, symPart (G x) i j := by
  letI := S.cell_finite
  let f : E3 → ℝ := fun x => symPart (G x) i j
  have hf : IntegrableOn f (cell S.b) volume :=
    (sym_memLp hv.l2_G i j).integrable (by norm_num)
  have hi : Integrable (S.drops.indicator f) (volume.restrict (cell S.b)) :=
    hf.indicator S.measurableSet_drops
  have hp : IsPer S.b f := by
    intro m x
    simp only [f, hv.per_G m x]
  have hd (k : Fin N) : IntegrableOn f (S.D k) volume :=
    sym_integrable_compact hv.weak (S.compact k) i j
  have hz : ∫ x in cell S.b, f x = 0 := S.integral_sym_zero hv i j
  change (∫ x in cell S.b, 2 * S.visc μ lam x * f x) =
    2 * (lam * μ - μ) * ∑ k, ∫ x in S.D k, f x
  rw [S.weighted_eq μ lam f,
    integral_add (hf.const_mul (2 * μ)) (hi.const_mul (2 * (lam * μ - μ))),
    integral_const_mul, integral_const_mul, hz, mul_zero, zero_add,
    integral_indicator S.measurableSet_drops,
    Measure.restrict_restrict S.measurableSet_drops, inter_comm,
    S.setIntegral_drops hp hd]

/-- The strain power of a constant matrix against a periodic field:
`form μ lam L G = dropStress μ lam G : sym L`. -/
theorem form_const {μ lam : ℝ} (L : M3) {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) :
    S.form μ lam (fun _ => L) G = frob (S.dropStress μ lam G) (symPart L) := by
  letI := S.cell_finite
  let F := fun (i j : Fin 3) (x : E3) =>
    2 * S.visc μ lam x * symPart (G x) i j * symPart L i j
  have hi (i j : Fin 3) : IntegrableOn (F i j) (cell S.b) volume := by
    have h := (sym_memLp hv.h1.l2_G i j).integrable (by norm_num)
    exact (S.weighted_integrable μ lam h).mul_const _
  have hs (i : Fin 3) :
      IntegrableOn (fun x => ∑ j, F i j x) (cell S.b) volume := by
    apply integrable_finsetSum
    exact fun j _ => hi i j
  have he : (fun x => 2 * S.visc μ lam x * frob (symPart L) (symPart (G x))) =
      fun x => ∑ i, ∑ j, F i j x := by
    funext x
    unfold frob
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F
    ring
  unfold form
  rw [he, integral_finsetSum Finset.univ (μ := volume.restrict (cell S.b))
    (f := fun i x => ∑ j, F i j x) (fun i _ => hs i), Finset.mul_sum]
  unfold frob
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (μ := volume.restrict (cell S.b))
    (f := F i) (fun j _ => hi i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (S.V)⁻¹ * (∫ x in cell S.b,
    2 * S.visc μ lam x * symPart (G x) i j * symPart L i j) =
      (2 * (lam * μ - μ) * (S.V)⁻¹ * ∑ k, ∫ x in S.D k, symPart (G x) i j) *
        symPart L i j
  rw [integral_mul_const, S.weighted_sym_integral μ lam hv.h1 i j]
  ring

end DropCell

end SuspensionViscosity
