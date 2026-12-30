-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Periodic

/-!
# Volume and integrals of the spheres in a cell
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace SphereCell

variable {N : ℕ} (S : SphereCell N)

theorem V_pos : 0 < S.V := by
  exact vol_cell_pos

theorem measurableSet_solid : MeasurableSet S.solid := by
  exact MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun m =>
      (isCompact_closedBall (S.c i + latticeVec S.b m) (S.a i)).isClosed.measurableSet

theorem measurableSet_fluid : MeasurableSet S.fluid := by
  exact measurableSet_cell.diff S.measurableSet_solid

private theorem lattice_sub (b : Module.Basis (Fin 3) ℝ E3) (m n : Fin 3 → ℤ) :
    latticeVec b (m - n) = latticeVec b m - latticeVec b n := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]

private theorem lattice_coord (b : Module.Basis (Fin 3) ℝ E3)
    (m : Fin 3 → ℤ) (i : Fin 3) :
    b.repr (latticeVec b m) i = (m i : ℝ) := by
  change b.equivFun (latticeVec b m) i = (m i : ℝ)
  rw [latticeVec, map_sum, Finset.sum_apply]
  change (∑ j, b.repr ((m j : ℝ) • b j) i) = (m i : ℝ)
  simp [Finsupp.single_apply, smul_eq_mul, mul_ite]

-- The unique translate of a point lying in the half-open cell.
private theorem tile_iff (b : Module.Basis (Fin 3) ℝ E3) (x : E3)
    (m : Fin 3 → ℤ) :
    x + latticeVec b m ∈ cell b ↔ m = fun i => -⌊b.repr x i⌋ := by
  change (∀ i, b.repr (x + latticeVec b m) i ∈ Set.Ico (0 : ℝ) 1) ↔ _
  simp only [map_add, Finsupp.add_apply, lattice_coord, Set.mem_Ico]
  constructor
  · intro h
    funext i
    have hi : ⌊b.repr x i⌋ = -m i := by
      apply Int.floor_eq_iff.mpr
      rw [Int.cast_neg]
      constructor <;> linarith [(h i).1, (h i).2]
    rw [hi, neg_neg]
  · rintro rfl i
    rw [Int.cast_neg]
    constructor <;>
      linarith [Int.floor_le (b.repr x i), Int.lt_floor_add_one (b.repr x i)]

private def imageBall (i : Fin N) (m : Fin 3 → ℤ) : Set E3 :=
  Metric.closedBall (S.c i + latticeVec S.b m) (S.a i)

private theorem closed_ball (i : Fin N) : IsClosed (S.ball i) :=
  (isCompact_closedBall (S.c i) (S.a i)).isClosed

private theorem closed_imageBall (i : Fin N) (m : Fin 3 → ℤ) :
    IsClosed (S.imageBall i m) :=
  (isCompact_closedBall (S.c i + latticeVec S.b m) (S.a i)).isClosed

private theorem mem_imageBall (i : Fin N) (m : Fin 3 → ℤ) (x : E3) :
    x + latticeVec S.b m ∈ S.imageBall i m ↔ x ∈ S.ball i := by
  simp only [imageBall, ball, Metric.mem_closedBall, dist_eq_norm,
    add_sub_add_right_eq_sub]

private theorem mem_solid_iff (x : E3) :
    x ∈ S.solid ↔ ∃ p : Fin N × (Fin 3 → ℤ), x ∈ S.imageBall p.1 p.2 := by
  simp only [solid, imageBall, mem_iUnion, Prod.exists]

private theorem imageBall_disjoint (p q : Fin N × (Fin 3 → ℤ)) (hne : p ≠ q) :
    Disjoint (S.imageBall p.1 p.2) (S.imageBall q.1 q.2) := by
  have hd := S.disjoint p.1 q.1 (q.2 - p.2) (by
    by_cases h : p.1 = q.1
    · exact Or.inr (sub_ne_zero.mpr fun he => hne (Prod.ext h he.symm))
    · exact Or.inl h)
  have hc :
      S.c q.1 + latticeVec S.b q.2 - (S.c p.1 + latticeVec S.b p.2) =
        S.c q.1 + latticeVec S.b (q.2 - p.2) - S.c p.1 := by
    rw [lattice_sub]
    abel
  refine Set.disjoint_left.mpr ?_
  intro x hp hq
  rw [imageBall, Metric.mem_closedBall] at hp hq
  have ht := dist_triangle (S.c q.1 + latticeVec S.b q.2) x
    (S.c p.1 + latticeVec S.b p.2)
  rw [dist_eq_norm, hc, dist_comm (S.c q.1 + latticeVec S.b q.2) x] at ht
  linarith

-- Only finitely many lattice translates can meet a bounded region.
private theorem finite_images (R : ℝ) :
    ∃ t : Finset (Fin 3 → ℤ), ∀ i m x, ‖x‖ ≤ R →
      x ∈ S.imageBall i m → m ∈ t := by
  classical
  have hK : IsCompact (⋃ i, S.ball i) :=
    isCompact_iUnion fun i => isCompact_closedBall _ _
  obtain ⟨B, hB⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : E3)).mp hK.isBounded
  have hc : Continuous (fun x : E3 => S.b.equivFun x) :=
    S.b.equivFun.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (R + B)).exists_bound_of_continuousOn
    hc.continuousOn
  let s : Finset ℤ := Finset.Icc (-⌈C⌉) ⌈C⌉
  refine ⟨Finset.univ.image (fun f : Fin 3 → ↥s => fun j => (f j : ℤ)), ?_⟩
  intro i m x hx hxm
  have hx' : x - latticeVec S.b m ∈ S.ball i := by
    rw [← S.mem_imageBall i m, sub_add_cancel]
    exact hxm
  have hb := hB (mem_iUnion.mpr ⟨i, hx'⟩)
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hm : latticeVec S.b m ∈ Metric.closedBall (0 : E3) (R + B) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := norm_sub_le x (x - latticeVec S.b m)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add hx hb)
  have hms : ∀ j, m j ∈ s := by
    intro j
    have h := (norm_le_pi_norm (S.b.equivFun (latticeVec S.b m)) j).trans
      (hC _ hm)
    change ‖S.b.repr (latticeVec S.b m) j‖ ≤ C at h
    rw [lattice_coord, Real.norm_eq_abs] at h
    have ha := abs_le.mp (h.trans (Int.le_ceil C))
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast ha.1
    · exact_mod_cast ha.2
  exact Finset.mem_image.mpr
    ⟨fun j => ⟨m j, hms j⟩, Finset.mem_univ _, rfl⟩

private theorem shift_preserving (a : E3) :
    MeasurePreserving (fun x : E3 => x + a) volume volume := by
  apply measurePreserving_add_right

private theorem imageBall_integrable {f : E3 → ℝ} (hf : IsPer S.b f)
    (i : Fin N) (m : Fin 3 → ℤ) (hi : IntegrableOn f (S.ball i) volume) :
    IntegrableOn f (S.imageBall i m) volume := by
  classical
  have hb : MeasurableSet (S.ball i) := (S.closed_ball i).measurableSet
  have hm : MeasurableSet (S.imageBall i m) := (S.closed_imageBall i m).measurableSet
  have he : (S.imageBall i m).indicator f =
      (S.ball i).indicator f ∘ (fun x => x + -latticeVec S.b m) := by
    funext x
    have hmem := S.mem_imageBall i m (x + -latticeVec S.b m)
    have hval := hf m (x + -latticeVec S.b m)
    have hcancel : x + -latticeVec S.b m + latticeVec S.b m = x := by abel
    rw [hcancel] at hmem hval
    simp only [Function.comp_apply, Set.indicator, hmem, hval]
  rw [← integrable_indicator_iff hm, he]
  have hs := shift_preserving (-latticeVec S.b m)
  have hi' : Integrable ((S.ball i).indicator f)
      (Measure.map (fun x : E3 => x + -latticeVec S.b m) volume) := by
    rw [hs.map_eq]
    exact hi.integrable_indicator hb
  exact (integrable_map_measure hi'.aestronglyMeasurable
    hs.measurable.aemeasurable).mp hi'

-- Integration over a finite disjoint partition.
private theorem integral_partition {ι : Type*} (t : Finset ι) (D : ι → Set E3)
    (U : Set E3) (f : E3 → ℝ) (hU : MeasurableSet U)
    (hm : ∀ i, MeasurableSet (D i))
    (hi : ∀ i, IntegrableOn f (D i) volume)
    (hcover : ∀ x, x ∈ U ↔ ∃ i ∈ t, x ∈ D i)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    ∫ x in U, f x = ∑ i ∈ t, ∫ x in D i, f x := by
  classical
  have he : U.indicator f = fun x => ∑ i ∈ t, (D i).indicator f x := by
    funext x
    by_cases hx : x ∈ U
    · obtain ⟨i, hit, hxi⟩ := (hcover x).mp hx
      rw [Set.indicator_of_mem hx, Finset.sum_eq_single_of_mem i hit]
      · rw [Set.indicator_of_mem hxi]
      · intro j _ hji
        exact Set.indicator_of_notMem
          (fun hxj => Set.disjoint_left.mp (hd j i hji) hxj hxi) _
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro i hit
      exact Set.indicator_of_notMem
        (fun hxi => hx ((hcover x).mpr ⟨i, hit, hxi⟩)) _
  rw [← integral_indicator hU, he]
  refine (integral_finsetSum t (f := fun i => (D i).indicator f)
    (fun i _ => (hi i).integrable_indicator (hm i))).trans ?_
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hm i)

private def tilePiece (i : Fin N) (m : Fin 3 → ℤ) : Set E3 :=
  S.ball i ∩ {x | x + latticeVec S.b m ∈ cell S.b}

private theorem measurableSet_tilePiece (i : Fin N) (m : Fin 3 → ℤ) :
    MeasurableSet (S.tilePiece i m) := by
  have h : Measurable (fun x : E3 => x + latticeVec S.b m) :=
    (continuous_id.add continuous_const).measurable
  exact (S.closed_ball i).measurableSet.inter
    ((measurableSet_cell (b := S.b)).preimage h)

private theorem integral_image_piece {f : E3 → ℝ} (hf : IsPer S.b f)
    (i : Fin N) (m : Fin 3 → ℤ) :
    ∫ x in cell S.b ∩ S.imageBall i m, f x =
      ∫ x in S.tilePiece i m, f x := by
  classical
  have hm : MeasurableSet (cell S.b ∩ S.imageBall i m) :=
    measurableSet_cell.inter (S.closed_imageBall i m).measurableSet
  rw [← integral_indicator hm, ← integral_indicator (S.measurableSet_tilePiece i m)]
  let g := (cell S.b ∩ S.imageBall i m).indicator f
  have hshift : ∫ x : E3, g (x + latticeVec S.b m) = ∫ x : E3, g x := by
    apply integral_add_right_eq_self
  refine hshift.symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [g, tilePiece, Set.indicator, mem_inter_iff, mem_setOf_eq,
      S.mem_imageBall, hf m x, and_comm]

/-- The integral of a periodic function over the solid part of a cell is the sum of its integrals
over the spheres. -/
theorem setIntegral_solid {f : E3 → ℝ} (hf : IsPer S.b f)
    (hi : ∀ i, IntegrableOn f (S.ball i) volume) :
    ∫ x in cell S.b ∩ S.solid, f x = ∑ i, ∫ x in S.ball i, f x := by
  classical
  have hb : Bornology.IsBounded (cell S.b) := by
    unfold cell
    apply ZSpan.fundamentalDomain_isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E3)).mp hb
  obtain ⟨t, ht⟩ := S.finite_images R
  have hhit : ∀ i m x, x ∈ cell S.b → x ∈ S.imageBall i m → m ∈ t := by
    intro i m x hx hxm
    have h := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact ht i m x h hxm
  let D : Fin N × (Fin 3 → ℤ) → Set E3 :=
    fun p => cell S.b ∩ S.imageBall p.1 p.2
  have hpartition :
      ∫ x in cell S.b ∩ S.solid, f x =
        ∑ p ∈ Finset.univ ×ˢ t, ∫ x in D p, f x := by
    apply integral_partition _ D _ _ (measurableSet_cell.inter S.measurableSet_solid)
    · intro p
      exact measurableSet_cell.inter (S.closed_imageBall p.1 p.2).measurableSet
    · intro p
      exact (S.imageBall_integrable hf p.1 p.2 (hi p.1)).mono_set inter_subset_right
    · intro x
      constructor
      · rintro ⟨hc, hs⟩
        obtain ⟨p, hp⟩ := (S.mem_solid_iff x).mp hs
        exact ⟨p, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, hhit p.1 p.2 x hc hp⟩, hc, hp⟩
      · rintro ⟨p, _, hc, hp⟩
        exact ⟨hc, (S.mem_solid_iff x).mpr ⟨p, hp⟩⟩
    · intro p q hpq
      exact (S.imageBall_disjoint p q hpq).mono inter_subset_right inter_subset_right
  rw [hpartition, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro i _
  calc
    ∑ m ∈ t, ∫ x in D (i, m), f x =
        ∑ m ∈ t, ∫ x in S.tilePiece i m, f x := by
      exact Finset.sum_congr rfl fun m _ => S.integral_image_piece hf i m
    _ = ∫ x in S.ball i, f x := by
      symm
      apply integral_partition t (S.tilePiece i) _ _ (S.closed_ball i).measurableSet
      · exact S.measurableSet_tilePiece i
      · intro m
        exact (hi i).mono_set inter_subset_left
      · intro x
        constructor
        · intro hx
          let m : Fin 3 → ℤ := fun j => -⌊S.b.repr x j⌋
          have hc : x + latticeVec S.b m ∈ cell S.b :=
            (tile_iff S.b x m).mpr rfl
          have hm := hhit i m _ hc ((S.mem_imageBall i m x).mpr hx)
          exact ⟨m, hm, hx, hc⟩
        · rintro ⟨m, _, hx, _⟩
          exact hx
      · intro m n hmn
        refine Set.disjoint_left.mpr ?_
        intro x hx hy
        exact hmn (((tile_iff S.b x m).mp hx.2).trans
          ((tile_iff S.b x n).mp hy.2).symm)

private theorem vol_ball (i : Fin N) :
    vol (S.ball i) = 4 / 3 * Real.pi * S.a i ^ 3 := by
  have ha := S.a_pos i
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hg₁ : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one,
      Real.Gamma_one_half_eq] <;> norm_num
  have hg : Real.Gamma (3 / 2 + 1) = 3 / 2 * (1 / 2 * Real.sqrt Real.pi) := by
    rw [Real.Gamma_add_one, hg₁] <;> norm_num
  have hc : Real.sqrt Real.pi ^ 3 / (3 / 2 * (1 / 2 * Real.sqrt Real.pi)) =
      4 / 3 * Real.pi := by
    field_simp
    <;> nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [vol, ball, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hg, hc, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_div]
  repeat' rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem vol_fluid : vol S.fluid = S.V * (1 - S.phi) := by
  have hsolid : vol (cell S.b ∩ S.solid) = ∑ i, vol (S.ball i) := by
    have hi : ∀ i, IntegrableOn (fun _ : E3 => (1 : ℝ)) (S.ball i) volume := by
      intro i
      exact continuousOn_const.integrableOn_compact
        (isCompact_closedBall (S.c i) (S.a i))
    have h := S.setIntegral_solid (f := fun _ => 1) (by intro m x; rfl) hi
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h
    exact h
  have hsum : vol (cell S.b ∩ S.solid) =
      ∑ i, 4 / 3 * Real.pi * S.a i ^ 3 :=
    hsolid.trans (Finset.sum_congr rfl fun i _ => S.vol_ball i)
  have hdis : Disjoint S.fluid (cell S.b ∩ S.solid) := by
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  have hunion : S.fluid ∪ (cell S.b ∩ S.solid) = cell S.b := by
    ext x
    by_cases h : x ∈ S.solid <;> simp [fluid, h]
  have he : volume (cell S.b) =
      volume S.fluid + volume (cell S.b ∩ S.solid) := by
    calc
      _ = volume (S.fluid ∪ (cell S.b ∩ S.solid)) := congrArg volume hunion.symm
      _ = _ := measure_union hdis (measurableSet_cell.inter S.measurableSet_solid)
  have hf : volume S.fluid ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show S.fluid ⊆ cell S.b from diff_subset))
      volume_cell_lt_top).ne
  have hi : volume (cell S.b ∩ S.solid) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) volume_cell_lt_top).ne
  have hpart : vol S.fluid + vol (cell S.b ∩ S.solid) = S.V := by
    unfold V vol
    rw [he, ENNReal.toReal_add hf hi]
  rw [hsum] at hpart
  unfold phi
  rw [mul_sub, mul_one, mul_comm S.V, div_mul_cancel₀ _ S.V_pos.ne']
  linarith

-- The complement of any subfamily of images is open.
private theorem open_avoid (P : Fin N × (Fin 3 → ℤ) → Prop) :
    IsOpen {x : E3 | ∀ p, P p → x ∉ S.imageBall p.1 p.2} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨t, ht⟩ := S.finite_images (‖x‖ + 1)
  let u : Finset (Fin N × (Fin 3 → ℤ)) := (Finset.univ ×ˢ t).filter P
  let U : Set E3 := ⋂ p : ↥u, (S.imageBall p.val.1 p.val.2)ᶜ
  have ho : IsOpen U := by
    exact isOpen_iInter_of_finite fun p =>
      (S.closed_imageBall p.val.1 p.val.2).isOpen_compl
  have hxu : x ∈ U := by
    apply mem_iInter.mpr
    intro p
    exact hx p.val (Finset.mem_filter.mp p.property).2
  have hn : {y : E3 | ‖y‖ < ‖x‖ + 1} ∈ 𝓝 x :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x‖ < ‖x‖ + 1 by linarith)
  filter_upwards [hn, ho.mem_nhds hxu] with y hy hyu
  intro p hp hyp
  have hle : ‖y‖ ≤ ‖x‖ + 1 := le_of_lt hy
  have hpu : p ∈ u := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ht p.1 p.2 y hle hyp⟩, hp⟩
  exact (mem_iInter.mp hyu ⟨p, hpu⟩) hyp

private theorem open_compl_solid : IsOpen S.solidᶜ := by
  have he : S.solidᶜ =
      {x : E3 | ∀ p : Fin N × (Fin 3 → ℤ), True → x ∉ S.imageBall p.1 p.2} := by
    ext x
    simp only [mem_compl_iff, S.mem_solid_iff, not_exists, mem_setOf_eq, true_implies]
  rw [he]
  exact S.open_avoid (fun _ => True)

private theorem nonempty_compl_solid : (S.solidᶜ).Nonempty := by
  classical
  by_contra hempty
  have hcover : ∀ x : E3, ∃ p : Fin N × (Fin 3 → ℤ),
      x ∈ S.imageBall p.1 p.2 := by
    intro x
    apply (S.mem_solid_iff x).mp
    by_contra hx
    exact hempty ⟨x, hx⟩
  obtain ⟨p, hp⟩ := hcover 0
  have he : S.imageBall p.1 p.2 =
      {x : E3 | ∀ q : Fin N × (Fin 3 → ℤ), q ≠ p → x ∉ S.imageBall q.1 q.2} := by
    ext x
    constructor
    · intro hx q hqp hq
      exact Set.disjoint_left.mp (S.imageBall_disjoint q p hqp) hq hx
    · intro hx
      obtain ⟨q, hq⟩ := hcover x
      by_cases hqp : q = p
      · subst q
        exact hq
      · exact (hx q hqp hq).elim
  have hopen : IsOpen (S.imageBall p.1 p.2) := by
    rw [he]
    exact S.open_avoid (fun q => q ≠ p)
  have hclopen : IsClopen (S.imageBall p.1 p.2) := by
    constructor <;> first | exact hopen | exact S.closed_imageBall p.1 p.2
  have hu : S.imageBall p.1 p.2 = Set.univ := hclopen.eq_univ ⟨0, hp⟩
  let q : Fin N × (Fin 3 → ℤ) := (p.1, fun j => p.2 j + 1)
  have hpq : p ≠ q := by
    intro h
    have h0 : p.2 0 = p.2 0 + 1 :=
      congrArg (fun z : Fin N × (Fin 3 → ℤ) => z.2 0) h
    omega
  have hq : S.c q.1 + latticeVec S.b q.2 ∈ S.imageBall q.1 q.2 :=
    Metric.mem_closedBall_self (S.a_pos q.1).le
  exact Set.disjoint_left.mp (S.imageBall_disjoint p q hpq)
    (by rw [hu]; exact mem_univ _) hq

private theorem solid_of_translate (x : E3) (m : Fin 3 → ℤ)
    (h : x + latticeVec S.b m ∈ S.solid) : x ∈ S.solid := by
  obtain ⟨p, hp⟩ := (S.mem_solid_iff _).mp h
  apply (S.mem_solid_iff x).mpr
  refine ⟨(p.1, p.2 - m), ?_⟩
  change x ∈ S.imageBall p.1 (p.2 - m)
  rw [imageBall, Metric.mem_closedBall, dist_eq_norm] at hp ⊢
  rw [lattice_sub]
  have he : x - (S.c p.1 + (latticeVec S.b p.2 - latticeVec S.b m)) =
      x + latticeVec S.b m - (S.c p.1 + latticeVec S.b p.2) := by abel
  rw [he]
  exact hp

private theorem vol_fluid_pos : 0 < vol S.fluid := by
  have hpos : 0 < volume S.solidᶜ :=
    S.open_compl_solid.measure_pos volume S.nonempty_compl_solid
  have hfin : volume S.fluid < ⊤ :=
    lt_of_le_of_lt (measure_mono (show S.fluid ⊆ cell S.b from diff_subset))
      volume_cell_lt_top
  apply ENNReal.toReal_pos _ hfin.ne
  intro hz
  have ha : ∀ᵐ x : E3, x ∉ S.fluid := by
    rw [ae_iff]
    simpa using hz
  have ht : ∀ᵐ x : E3, ∀ m : Fin 3 → ℤ, x + latticeVec S.b m ∉ S.fluid := by
    apply ae_all_iff.mpr
    intro m
    exact (shift_preserving (latticeVec S.b m)).quasiMeasurePreserving.ae ha
  have hs : ∀ᵐ x : E3, x ∈ S.solid := by
    filter_upwards [ht] with x hx
    let m : Fin 3 → ℤ := fun j => -⌊S.b.repr x j⌋
    have hc : x + latticeVec S.b m ∈ cell S.b :=
      (tile_iff S.b x m).mpr rfl
    apply S.solid_of_translate x m
    by_contra hn
    exact hx m ⟨hc, hn⟩
  exact hpos.ne' (ae_iff.mp hs)

theorem phi_lt_one : S.phi < 1 := by
  have h := S.vol_fluid_pos
  rw [S.vol_fluid] at h
  by_contra! hphi
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos S.V_pos.le
    (sub_nonpos.mpr hphi))) h

theorem phi_nonneg : 0 ≤ S.phi := by
  unfold phi
  apply div_nonneg _ S.V_pos.le
  apply Finset.sum_nonneg
  intro i _
  have ha := S.a_pos i
  positivity

/-- A periodic property that holds almost everywhere on the spheres holds almost everywhere on the
solid part. -/
theorem ae_solid_of_ae_ball {p : E3 → Prop} (hp : ∀ (m : Fin 3 → ℤ) x, p (x + latticeVec S.b m) ↔ p x)
    (h : ∀ i, ∀ᵐ x ∂(volume.restrict (S.ball i)), p x) :
    ∀ᵐ x ∂(volume.restrict S.solid), p x := by
  have hi : ∀ i m, ∀ᵐ x : E3, x ∈ S.imageBall i m → p x := by
    intro i m
    have hb : MeasurableSet (S.ball i) := (S.closed_ball i).measurableSet
    have ha := (ae_restrict_iff' hb).mp (h i)
    filter_upwards [(shift_preserving (-latticeVec S.b m)).quasiMeasurePreserving.ae ha]
      with x hx
    intro hxm
    have he : x + -latticeVec S.b m + latticeVec S.b m = x := by abel
    have hmem : x + -latticeVec S.b m ∈ S.ball i := by
      apply (S.mem_imageBall i m _).mp
      rw [he]
      exact hxm
    have hv : p (x + -latticeVec S.b m) := hx hmem
    have hw := (hp m _).mpr hv
    rwa [he] at hw
  rw [ae_restrict_iff' S.measurableSet_solid]
  have hall : ∀ᵐ x : E3, ∀ i m, x ∈ S.imageBall i m → p x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hi i)
  filter_upwards [hall] with x hx
  intro hs
  obtain ⟨q, hq⟩ := (S.mem_solid_iff x).mp hs
  exact hx q.1 q.2 hq

end SphereCell

end SuspensionViscosity
