-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.SlabFields
public import SuspensionViscosity.Proofs.Lattice

/-!
# The mean vertical velocity of the fluid between two walls

The bodies and their images are unfolded along the shifts in `x` and `z`. A divergence-free flow has no mean
velocity through horizontal planes, so the fluid moves down by as much volume as the bodies move up.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Pointwise

variable {Lx H Lz : ℝ}

private def planeShift (Lx Lz : ℝ) : (Fin 2 → ℤ) →+ E3 where
  toFun := slabShift Lx Lz
  map_zero' := by simp [slabShift]
  map_add' := by
    intro m n
    simp [slabShift, add_mul, add_smul]
    <;> abel

private theorem plane_coords (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 0 = (m 0 : ℝ) * Lx ∧ slabShift Lx Lz m 1 = 0 ∧
      slabShift Lx Lz m 2 = (m 1 : ℝ) * Lz := by
  simp [slabShift, basisVec]

private theorem plane_small (hLx : 0 < Lx) (hLz : 0 < Lz) (g : (planeShift Lx Lz).range)
    (h₀ : |(g : E3) 0| < Lx) (h₂ : |(g : E3) 2| < Lz) : g = 0 := by
  have hz (L : ℝ) (hL : 0 < L) (z : ℤ) (h : |(z : ℝ) * L| < L) : z = 0 := by
    rw [abs_mul, abs_of_pos hL] at h
    have h' : |(z : ℝ)| < 1 := by
      by_contra! hn
      exact (not_lt_of_ge (le_mul_of_one_le_left hL.le hn)) h
    have h'' : (-1 : ℤ) < z ∧ z < 1 := by
      exact_mod_cast abs_lt.mp h'
    omega
  obtain ⟨m, hm⟩ := g.property
  change slabShift Lx Lz m = (g : E3) at hm
  apply Subtype.ext
  change (g : E3) = (0 : E3)
  rw [← hm] at h₀ h₂ ⊢
  rw [(plane_coords Lx Lz m).1] at h₀
  rw [(plane_coords Lx Lz m).2.2] at h₂
  simp [slabShift, hz Lx hLx (m 0) h₀, hz Lz hLz (m 1) h₂]

private def planeCell (Lx Lz : ℝ) : Set E3 :=
  {x | (0 ≤ x 0 ∧ x 0 < Lx) ∧ (0 ≤ x 2 ∧ x 2 < Lz)}

private theorem measurable_planeCell (Lx Lz : ℝ) : MeasurableSet (planeCell Lx Lz) := by
  have hm (i : Fin 3) : Measurable (fun x : E3 => x i) :=
    (show Continuous (fun x : E3 => x i) by fun_prop).measurable
  have h (i : Fin 3) (L : ℝ) : MeasurableSet {x : E3 | 0 ≤ x i ∧ x i < L} :=
    (hm i) measurableSet_Ico
  exact (h 0 Lx).inter (h 2 Lz)

private theorem plane_fundamental (hLx : 0 < Lx) (hLz : 0 < Lz)
    [Countable (planeShift Lx Lz).range] :
    IsAddFundamentalDomain (planeShift Lx Lz).range (planeCell Lx Lz) (volume : Measure E3) where
  nullMeasurableSet := (measurable_planeCell Lx Lz).nullMeasurableSet
  ae_covers := by
    refine ae_of_all _ fun x => ?_
    let m : Fin 2 → ℤ := ![-⌊x 0 / Lx⌋, -⌊x 2 / Lz⌋]
    refine ⟨⟨planeShift Lx Lz m, ⟨m, rfl⟩⟩, ?_⟩
    change slabShift Lx Lz m + x ∈ planeCell Lx Lz
    have ht (L : ℝ) (hL : 0 < L) (u : ℝ) :
        0 ≤ -(⌊u / L⌋ : ℝ) * L + u ∧ -(⌊u / L⌋ : ℝ) * L + u < L := by
      have h₁ := (le_div_iff₀ hL).mp (Int.floor_le (u / L))
      have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (u / L))
      constructor <;> linarith
    simp only [planeCell, mem_setOf_eq, PiLp.add_apply,
      (plane_coords Lx Lz m).1, (plane_coords Lx Lz m).2.2]
    simpa [m] using And.intro (ht Lx hLx (x 0)) (ht Lz hLz (x 2))
  aedisjoint := by
    intro g h hne
    apply Disjoint.aedisjoint
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have hg := mem_vadd_set_iff_neg_vadd_mem.mp hx
    have hh := mem_vadd_set_iff_neg_vadd_mem.mp hy
    change -(g : E3) + x ∈ planeCell Lx Lz at hg
    change -(h : E3) + x ∈ planeCell Lx Lz at hh
    have hcoord (i : Fin 3) (L : ℝ)
        (hg' : 0 ≤ (-(g : E3) + x) i ∧ (-(g : E3) + x) i < L)
        (hh' : 0 ≤ (-(h : E3) + x) i ∧ (-(h : E3) + x) i < L) :
        |((g - h : (planeShift Lx Lz).range) : E3) i| < L := by
      change |((g : E3) - (h : E3)) i| < L
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] at hg' hh' ⊢
      exact abs_lt.mpr ⟨by linarith [hg'.1, hh'.2], by linarith [hg'.2, hh'.1]⟩
    exact hne (sub_eq_zero.mp (plane_small hLx hLz (g - h)
      (hcoord 0 Lx hg.1 hh.1) (hcoord 2 Lz hg.2 hh.2)))

private theorem plane_vadd (B : Set E3) (g : (planeShift Lx Lz).range) {m : Fin 2 → ℤ}
    (hm : slabShift Lx Lz m = (g : E3)) :
    g +ᵥ B = (fun x => x + slabShift Lx Lz m) '' B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    change y + slabShift Lx Lz m = (g : E3) + y
    rw [hm, add_comm]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    change (g : E3) + y = y + slabShift Lx Lz m
    rw [hm, add_comm]

namespace SlabArrangement

variable {N : ℕ} (S : SlabArrangement Lx H Lz N)

/-- The integral of a periodic function over all bodies and images in one cell is the sum of its integrals
over the bodies. -/
theorem setIntegral_solid (hLx : 0 < Lx) (hLz : 0 < Lz) {f : E3 → ℝ}
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift Lx Lz m) = f x)
    (hi : ∀ i, IntegrableOn f (S.B i) volume) :
    ∫ x in slabCell Lx H Lz ∩ S.solid, f x = ∑ i, ∫ x in S.B i, f x := by
  letI : Countable (planeShift Lx Lz).range :=
    (Set.countable_range (planeShift Lx Lz)).to_subtype
  have hdis : ∀ (i j : Fin N) (g : (planeShift Lx Lz).range), (i ≠ j ∨ g ≠ 0) →
      Disjoint (S.B i) (g +ᵥ S.B j) := by
    intro i j g h
    obtain ⟨m, hm⟩ := g.property
    change slabShift Lx Lz m = (g : E3) at hm
    rw [plane_vadd _ g hm]
    apply S.disjoint
    refine h.imp id fun hg hm₀ => hg ?_
    apply Subtype.ext
    change (g : E3) = 0
    rw [← hm, hm₀]
    simp [slabShift]
  have hper : ∀ (g : (planeShift Lx Lz).range) x, f (g +ᵥ x) = f x := by
    rintro ⟨_, m, rfl⟩ x
    change f (slabShift Lx Lz m + x) = f x
    rw [add_comm]
    exact hp m x
  have hset : planeCell Lx Lz ∩ ⋃ i, orbit (planeShift Lx Lz).range (S.B i) =
      slabCell Lx H Lz ∩ S.solid := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨i, hx'⟩ := mem_iUnion.mp hx'
      obtain ⟨g, hx'⟩ := mem_iUnion.mp hx'
      obtain ⟨m, hm⟩ := g.property
      change slabShift Lx Lz m = (g : E3) at hm
      rw [plane_vadd _ g hm] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      refine ⟨⟨hx.1, ?_, hx.2⟩, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨m, y, hy, rfl⟩⟩⟩
      have h1 := S.inside i y hy
      change 0 < (y + slabShift Lx Lz m) 1 ∧ (y + slabShift Lx Lz m) 1 < H
      rw [PiLp.add_apply, (plane_coords Lx Lz m).2.1, add_zero]
      exact h1
    · rintro ⟨hx, hx'⟩
      obtain ⟨i, hx'⟩ := mem_iUnion.mp hx'
      obtain ⟨m, hx'⟩ := mem_iUnion.mp hx'
      refine ⟨⟨hx.1, hx.2.2⟩, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨planeShift Lx Lz m,
        AddMonoidHom.mem_range.mpr ⟨m, rfl⟩⟩, ?_⟩⟩⟩
      rw [plane_vadd _ _ (m := m) rfl]
      exact hx'
  rw [← hset]
  exact (setIntegral_orbits (plane_fundamental hLx hLz) (measurable_planeCell Lx Lz)
    (fun i => (S.compact i).measurableSet) hdis hper hi).2

private theorem vol_body_pos (i : Fin N) : 0 < vol (S.B i) := by
  refine ENNReal.toReal_pos ?_ (S.compact i).measure_lt_top.ne
  exact ((S.vol_pos i).trans_le (measure_mono interior_subset)).ne'

private theorem coord_integrable (i : Fin N) (k : Fin 3) :
    IntegrableOn (fun x : E3 => x k) (S.B i) volume :=
  (show Continuous (fun x : E3 => x k) by fun_prop).continuousOn.integrableOn_compact (S.compact i)

private theorem center_moment (i : Fin N) (k : Fin 3) :
    ∫ x in S.B i, (x k - S.center i k) = 0 := by
  have hv := S.vol_body_pos i
  have hfin : volume (S.B i) ≠ ⊤ := (S.compact i).measure_lt_top.ne
  rw [integral_sub (S.coord_integrable i k) (integrableOn_const hfin)]
  rw [setIntegral_const]
  change (∫ x in S.B i, x k) - vol (S.B i) • ((vol (S.B i))⁻¹ * ∫ x in S.B i, x k) = 0
  rw [smul_eq_mul, mul_inv_cancel_left₀ hv.ne', sub_self]

private theorem body_vertical {γ : ℝ} {ut : E3 → E3} {V Om : Fin N → E3}
    (h : S.IsRigidOn (fun x => (γ * x 1) • basisVec 0 + ut x) V Om) (i : Fin N) :
    ∫ x in S.B i, ut x 1 = vol (S.B i) * V i 1 := by
  have hfin : volume (S.B i) ≠ ⊤ := (S.compact i).measure_lt_top.ne
  have he : (fun x => ut x 1) =ᵐ[volume.restrict (S.B i)] fun x =>
      V i 1 + (Om i 2 * (x 0 - S.center i 0) - Om i 0 * (x 2 - S.center i 2)) := by
    filter_upwards [h i] with x hx
    have h1 := congrArg (fun v : E3 => v 1) hx
    simpa [basisVec, cross3] using h1
  have hc (k : Fin 3) : IntegrableOn (fun x : E3 => x k - S.center i k) (S.B i) volume :=
    (S.coord_integrable i k).sub (integrableOn_const hfin)
  have hs : IntegrableOn (fun x : E3 => Om i 2 * (x 0 - S.center i 0) - Om i 0 * (x 2 - S.center i 2))
      (S.B i) volume := ((hc 0).const_mul _).sub ((hc 2).const_mul _)
  rw [integral_congr_ae he, integral_add (integrableOn_const hfin) hs,
    integral_sub ((hc 0).const_mul _) ((hc 2).const_mul _), integral_const_mul, integral_const_mul,
    S.center_moment i 0, S.center_moment i 2, setIntegral_const]
  simp [vol, Measure.real]

/-- The fluid moves down by as much volume as the bodies move up. -/
theorem integral_vertical_fluid (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) {γ : ℝ} {ut : E3 → E3}
    {Gt : E3 → M3} {V Om : Fin N → E3} (hu : S.IsCouetteField γ ut Gt V Om) :
    IntegrableOn (fun x => ut x 1) S.fluid volume ∧
      ∫ x in S.fluid, ut x 1 = -∑ i, vol (S.B i) * V i 1 := by
  obtain ⟨_, _, hfin⟩ := vol_slabCell hLx hH hLz
  letI : IsFiniteMeasure (volume.restrict (slabCell Lx H Lz)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hint : IntegrableOn (fun x => ut x 1) (slabCell Lx H Lz) volume :=
    (hu.1.l2_w 1).integrable (by norm_num)
  have hsolid : MeasurableSet S.solid :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m =>
      ((S.compact i).image (continuous_id.add continuous_const)).measurableSet
  have hcell := hu.1.integral_vertical_eq_zero hLx hH hLz hu.2.1
  have hbody := S.setIntegral_solid hLx hLz (f := fun x => ut x 1)
    (fun m x => by rw [hu.1.per_w m x])
    (fun i => (hu.1.weak.locInt_u 1).integrableOn_isCompact (S.compact i))
  have hsplit := integral_inter_add_diff hsolid hint
  rw [hcell, hbody, Finset.sum_congr rfl fun i _ => S.body_vertical hu.2.2 i] at hsplit
  refine ⟨hint.mono_set diff_subset, ?_⟩
  change ∫ x in slabCell Lx H Lz \ S.solid, ut x 1 = _
  linarith

end SlabArrangement

end SuspensionViscosity
