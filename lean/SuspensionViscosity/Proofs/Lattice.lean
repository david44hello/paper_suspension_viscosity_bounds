-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MeanZero

/-!
# Integrals of functions that are periodic under a lattice of shifts

`Λ` is a countable group of shifts of `ℝ³` with fundamental domain `D`. Sets with pairwise disjoint
translates are themselves fundamental domains of the union of their translates.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Pointwise

variable {Λ : AddSubgroup E3} [Countable Λ] {D : Set E3}

/-- Translates of a periodic function have the same integrals over a fundamental domain. -/
theorem transInv_of_fundamentalDomain (hD : IsAddFundamentalDomain Λ D (volume : Measure E3))
    {f : E3 → ℝ} (hf : ∀ (g : Λ) x, f (g +ᵥ x) = f x) (hi : IntegrableOn f D volume) :
    TransInv D f := by
  have hz (z : E3) : IsAddFundamentalDomain Λ (z +ᵥ D) (volume : Measure E3) := hD.vadd_of_comm z
  have heq (h : E3 → ℝ) (hh : ∀ (g : Λ) x, h (g +ᵥ x) = h x) (z : E3) :
      ∫ x in D, h (x + z) = ∫ x in D, h x := by
    have h1 := (measurePreserving_vadd z (volume : Measure E3)).setIntegral_image_emb
      (measurableEmbedding_const_vadd z) h D
    rw [← (hz z).setIntegral_eq hD (f := h) hh]
    refine Eq.trans ?_ h1.symm
    simp only [vadd_eq_add, add_comm z]
  refine ⟨fun z => ?_, heq f hf, heq (fun x => |f x|) fun g x => by beta_reduce; rw [hf]⟩
  have h1 := (measurePreserving_vadd z (volume : Measure E3)).integrableOn_image
    (measurableEmbedding_const_vadd z) (f := f) (s := D)
  have h3 := h1.mp (((hz z).integrableOn_iff hD (f := f) hf).mpr hi)
  have he : (f ∘ fun x => z +ᵥ x) = fun x => f (x + z) := by
    funext x
    simp only [Function.comp, vadd_eq_add, add_comm z]
  rwa [he] at h3

/-- All translates of a set. -/
def orbit (Λ : AddSubgroup E3) (B : Set E3) : Set E3 := ⋃ g : Λ, g +ᵥ B

omit [Countable Λ] in
theorem preimage_orbit (B : Set E3) (c : Λ) : (fun x => c +ᵥ x) ⁻¹' orbit Λ B = orbit Λ B := by
  ext x
  simp only [orbit, mem_preimage, mem_iUnion, mem_vadd_set_iff_neg_vadd_mem]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨-c + g, by rwa [neg_add_rev, neg_neg, add_vadd]⟩
  · rintro ⟨g, hg⟩
    exact ⟨c + g, by rwa [neg_add_rev, add_vadd, neg_vadd_vadd]⟩

theorem measurableSet_orbit {B : Set E3} (hB : MeasurableSet B) : MeasurableSet (orbit Λ B) :=
  MeasurableSet.iUnion fun g => hB.const_vadd g

omit [Countable Λ] in
theorem subset_orbit (B : Set E3) : B ⊆ orbit Λ B := fun x hx =>
  mem_iUnion.mpr ⟨0, by simpa using hx⟩

/-- A set with disjoint translates is a fundamental domain of the union of its translates. -/
theorem isAddFundamentalDomain_orbit {B : Set E3} (hB : MeasurableSet B)
    (hdis : ∀ g : Λ, g ≠ 0 → Disjoint B (g +ᵥ B)) :
    IsAddFundamentalDomain Λ B (volume.restrict (orbit Λ B)) where
  nullMeasurableSet := hB.nullMeasurableSet
  ae_covers := by
    refine (ae_restrict_mem (measurableSet_orbit hB)).mono fun x hx => ?_
    obtain ⟨g, hg⟩ := mem_iUnion.mp hx
    exact ⟨-g, mem_vadd_set_iff_neg_vadd_mem.mp hg⟩
  aedisjoint := by
    intro g h hgh
    refine Disjoint.aedisjoint ?_
    have h1 := hdis (-g + h) (fun h0 => hgh (by rwa [neg_add_eq_zero] at h0))
    have h2 : Disjoint (g +ᵥ B) (g +ᵥ ((-g + h) +ᵥ B)) := disjoint_vadd_set.mpr h1
    rwa [vadd_vadd, add_neg_cancel_left] at h2

theorem vaddInvariant_orbit {B : Set E3} (hB : MeasurableSet B) :
    VAddInvariantMeasure Λ E3 (volume.restrict (orbit Λ B)) where
  measure_preimage_vadd c s hs := by
    have hm : MeasurableSet ((fun x : E3 => c +ᵥ x) ⁻¹' s) := (measurable_const_vadd c) hs
    rw [Measure.restrict_apply hm, Measure.restrict_apply hs]
    conv_lhs => rw [← preimage_orbit B c, ← preimage_inter]
    exact measure_preimage_vadd (volume : Measure E3) c (s ∩ orbit Λ B)

/-- The integral of a periodic function over all translates of `B` in one fundamental domain is its
integral over `B`. -/
theorem setIntegral_orbit (hD : IsAddFundamentalDomain Λ D (volume : Measure E3))
    (hDm : MeasurableSet D) {B : Set E3} (hB : MeasurableSet B)
    (hdis : ∀ g : Λ, g ≠ 0 → Disjoint B (g +ᵥ B)) {f : E3 → ℝ}
    (hf : ∀ (g : Λ) x, f (g +ᵥ x) = f x) :
    (IntegrableOn f (D ∩ orbit Λ B) volume ↔ IntegrableOn f B volume) ∧
      ∫ x in D ∩ orbit Λ B, f x = ∫ x in B, f x := by
  have hinv := vaddInvariant_orbit (Λ := Λ) hB
  have hB' := isAddFundamentalDomain_orbit hB hdis
  have hD' : IsAddFundamentalDomain Λ D (volume.restrict (orbit Λ B)) :=
    hD.mono Measure.restrict_le_self.absolutelyContinuous
  have e1 : (volume.restrict (orbit Λ B)).restrict D = volume.restrict (D ∩ orbit Λ B) :=
    Measure.restrict_restrict hDm
  have e2 : (volume.restrict (orbit Λ B)).restrict B = volume.restrict B := by
    rw [Measure.restrict_restrict hB, inter_eq_self_of_subset_left (subset_orbit B)]
  constructor
  · have h := hD'.integrableOn_iff hB' (f := f) hf
    unfold IntegrableOn at h ⊢
    rwa [e1, e2] at h
  · have h := hD'.setIntegral_eq hB' (f := f) hf
    rwa [e1, e2] at h

/-- The same for finitely many sets whose translates are pairwise disjoint. -/
theorem setIntegral_orbits (hD : IsAddFundamentalDomain Λ D (volume : Measure E3))
    (hDm : MeasurableSet D) {N : ℕ} {B : Fin N → Set E3} (hB : ∀ i, MeasurableSet (B i))
    (hdis : ∀ (i j : Fin N) (g : Λ), (i ≠ j ∨ g ≠ 0) → Disjoint (B i) (g +ᵥ B j)) {f : E3 → ℝ}
    (hf : ∀ (g : Λ) x, f (g +ᵥ x) = f x) (hi : ∀ i, IntegrableOn f (B i) volume) :
    IntegrableOn f (D ∩ ⋃ i, orbit Λ (B i)) volume ∧
      ∫ x in D ∩ ⋃ i, orbit Λ (B i), f x = ∑ i, ∫ x in B i, f x := by
  have hself (i : Fin N) (g : Λ) (hg : g ≠ 0) : Disjoint (B i) (g +ᵥ B i) := hdis i i g (Or.inr hg)
  have hone (i : Fin N) := setIntegral_orbit hD hDm (hB i) (hself i) hf
  have hd : Pairwise (Function.onFun Disjoint fun i => D ∩ orbit Λ (B i)) := by
    intro i j hij
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    simp only [orbit, disjoint_iUnion_left, disjoint_iUnion_right]
    intro g h
    have h1 := hdis i j (-h + g) (Or.inl hij)
    have h2 : Disjoint (h +ᵥ B i) (h +ᵥ ((-h + g) +ᵥ B j)) := disjoint_vadd_set.mpr h1
    rwa [vadd_vadd, add_neg_cancel_left] at h2
  have hint (i : Fin N) : IntegrableOn f (D ∩ orbit Λ (B i)) volume := (hone i).1.mpr (hi i)
  rw [inter_iUnion]
  refine ⟨integrableOn_finite_iUnion.mpr hint, ?_⟩
  rw [integral_iUnion_fintype (fun i => hDm.inter (measurableSet_orbit (hB i))) hd hint]
  exact Finset.sum_congr rfl fun i _ => (hone i).2

/-- A periodic property that holds almost everywhere on `B` holds almost everywhere on all its
translates. -/
theorem ae_orbit {B : Set E3} (hB : MeasurableSet B) {p : E3 → Prop}
    (hp : ∀ (g : Λ) x, p (g +ᵥ x) ↔ p x) (h : ∀ᵐ x ∂(volume.restrict B), p x) :
    ∀ᵐ x ∂(volume.restrict (orbit Λ B)), p x := by
  rw [orbit, ae_restrict_iUnion_iff]
  intro g
  rw [ae_restrict_iff' hB] at h
  rw [ae_restrict_iff' (hB.const_vadd g)]
  have h1 := (measurePreserving_vadd (-g) (volume : Measure E3)).quasiMeasurePreserving.ae h
  filter_upwards [h1] with x hx hxB
  exact (hp (-g) x).mp (hx (mem_vadd_set_iff_neg_vadd_mem.mp hxB))

end SuspensionViscosity
