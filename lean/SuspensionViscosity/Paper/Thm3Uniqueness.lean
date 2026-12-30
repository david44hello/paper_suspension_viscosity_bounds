-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.Thm3Split
public import SuspensionViscosity.Proofs.Rigid

/-!
# Theorem 3 (i) and (iii): the splitting exists and is unique, the steady flow is the only minimizer
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Pointwise

namespace DropCell

variable {N : ℕ} (S : DropCell N) {μ lam ga : ℝ} {L : M3}

private theorem split_sym_sub (A B : M3) :
    symPart (A - B) = symPart A - symPart B := by
  ext i j
  simp [symPart] <;> ring

private theorem split_per_sub {u v : E3 → E3} {G H : E3 → M3}
    {tr ts : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts) :
    S.IsPerField (fun x => u x - v x) (fun x => G x - H x)
      (fun i x => tr i x - ts i x) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    IsPerField.add S hu (IsPerField.smul S (-1) hv)

private theorem split_form_sub (hμ : 0 < μ) (hl : 0 ≤ lam) (L : M3)
    {u v w : E3 → E3} {G H K : E3 → M3} {tr ts tw : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts)
    (hw : S.IsPerField w K tw) :
    S.form μ lam (fun x => G x - H x) K =
      S.form μ lam (fun x => L + G x) K - S.form μ lam (fun x => L + H x) K := by
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact volume_cell_lt_top
  have hLH : ∀ i j, MemLp (fun x => (L + H x) i j) 2
      (volume.restrict (cell S.b)) := by
    intro i j
    have hc : MemLp (fun _ : E3 => L i j) 2 (volume.restrict (cell S.b)) :=
      memLp_const _
    exact hc.add (hv.h1.l2_G i j)
  have hd := S.split_per_sub hu hv
  have ha := (S.form_props hμ hl (G := fun x => G x - H x) (K := K)
    (M := fun x => L + H x) hd.h1.l2_G hw.h1.l2_G hLH 0).2.1
  have hid : (fun x => G x - H x + (L + H x)) = (fun x => L + G x) := by
    funext x
    abel
  rw [hid] at ha
  exact eq_sub_iff_add_eq.mpr ha.symm

private theorem split_diss_sub (hμ : 0 < μ) (hl : 0 ≤ lam) (L : M3)
    {u v : E3 → E3} {G H : E3 → M3} {tr ts : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts)
    (heq : ∀ w K tw, S.IsPerField w K tw →
      S.form μ lam (fun x => L + G x) K = S.form μ lam (fun x => L + H x) K) :
    S.diss μ lam (fun x => G x - H x) = 0 := by
  have hd := S.split_per_sub hu hv
  unfold diss
  rw [S.split_form_sub hμ hl L hu hv hd, heq _ _ _ hd, sub_self]

-- Use superposition with the two zero flows.
private theorem split_zero_strain (hμ : 0 < μ) (hl : 0 ≤ lam)
    {u : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hd : S.diss μ lam G = 0) :
    ∀ᵐ x ∂(volume.restrict (cell S.b)), S.visc μ lam x ≠ 0 → symPart (G x) = 0 := by
  have hz : S.IsPerField (fun _ => 0) (fun _ => 0) (fun _ _ => 0) := by
    simpa only [zero_smul] using IsPerField.smul S 0 hu
  have hsym : symPart (0 : M3) = 0 := by
    simp [symPart]
  have he : S.IsAffineFlow μ lam 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) := by
    refine ⟨hz, ?_⟩
    intro w K tw hw
    simp [form, hsym, frob]
  have hg : S.IsCapillaryFlow μ lam 0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0) := by
    refine ⟨hz, ?_⟩
    intro w K tw hw
    simpa only [zero_add, neg_zero, zero_mul] using he.2 w K tw hw
  have ht : S.IsEmulsionFlow μ lam 0 0 u G tr := by
    refine ⟨hu, ?_⟩
    intro w K tw hw
    have hcs := (S.form_props hμ hl (G := G) (K := K) (M := G)
      hu.h1.l2_G hw.h1.l2_G hu.h1.l2_G 0).2.2.2.2
    rw [hd, zero_mul] at hcs
    simp only [zero_add, neg_zero, zero_mul]
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  simpa only [zero_add, hsym] using (S.thm3_i_superposition hμ hl he hg).2 u G tr ht

-- Extend a null exceptional set by the countably many lattice translations.
private theorem split_strain_global {G : E3 → M3} (hp : IsPer S.b G)
    (hz : ∀ᵐ x ∂(volume.restrict (cell S.b)), symPart (G x) = 0) :
    ∀ᵐ x ∂(volume : Measure E3), symPart (G x) = 0 := by
  have hcell := (ae_restrict_iff' (measurableSet_cell (b := S.b))).mp hz
  have hall : ∀ᵐ x ∂(volume : Measure E3),
      ∀ g : (Submodule.span ℤ (Set.range S.b)).toAddSubgroup,
        g +ᵥ x ∈ cell S.b → symPart (G (g +ᵥ x)) = 0 := by
    refine ae_all_iff.mpr fun g => ?_
    exact (measurePreserving_add_left (volume : Measure E3)
      (g : E3)).quasiMeasurePreserving.ae hcell
  filter_upwards [hall, (isAddFundamentalDomain_cell (b := S.b)).ae_covers] with x hx hc
  obtain ⟨g, hg⟩ := hc
  have h := hx g hg
  rwa [hp.vadd g x] at h

private theorem split_const_of_diss_zero (hμ : 0 < μ) (hl : 0 < lam)
    {u v : E3 → E3} {G H : E3 → M3} {tr ts : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts)
    (hd : S.diss μ lam (fun x => G x - H x) = 0) :
    ∃ W : E3, u =ᵐ[volume] fun x => v x + W := by
  have hdiff := S.split_per_sub hu hv
  have hs := S.split_zero_strain hμ hl.le hdiff hd
  have hz : ∀ᵐ x ∂(volume.restrict (cell S.b)), symPart (G x - H x) = 0 := by
    filter_upwards [hs] with x hx
    apply hx
    unfold visc
    split
    · exact mul_ne_zero hl.ne' hμ.ne'
    · exact hμ.ne'
  have hall := S.split_strain_global hdiff.h1.per_G hz
  obtain ⟨W, hW⟩ := (hdiff.h1.const_of_strain_zero hall).2
  refine ⟨W, ?_⟩
  filter_upwards [hW] with x hx
  change u x - v x = W at hx
  change u x = v x + W
  rw [← hx]
  abel

private theorem split_eq_of_mean {u v : E3 → E3} {G H : E3 → M3}
    {tr ts : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts)
    (hc : ∃ W : E3, v =ᵐ[volume] fun x => u x + W)
    (hm : ∀ i, ∫ x in cell S.b, u x i = ∫ x in cell S.b, v x i) :
    v =ᵐ[volume] u := by
  obtain ⟨W, hW⟩ := hc
  have hzero : W = 0 := by
    ext i
    have hi : S.V * W i = 0 := by
      calc
        S.V * W i = ∫ _x in cell S.b, W i := by
          rw [setIntegral_const, smul_eq_mul] <;> rfl
        _ = ∫ x in cell S.b, (v x i - u x i) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hW] with x hx
          change v x = u x + W at hx
          rw [hx]
          change W i = (u x i + W i) - u x i
          abel
        _ = 0 := by
          rw [integral_sub
            (SuspensionViscosity.MemLp.integrableOn_cell (hv.h1.l2_u i))
            (SuspensionViscosity.MemLp.integrableOn_cell (hu.h1.l2_u i)),
            hm i, sub_self]
    exact (mul_eq_zero.mp hi).resolve_left S.V_pos.ne'
  simpa only [hzero, add_zero] using hW

/-- The splitting exists: the flow of the emulsion minus the flow without surface tension is the relaxation
flow. -/
theorem thm3_i_splitting (hμ : 0 < μ) (hl : 0 ≤ lam) {ut ue : E3 → E3} {Gt Ge : E3 → M3}
    {tr tre : Fin N → E3 → E3} (hu : S.IsEmulsionFlow μ lam ga L ut Gt tr)
    (he : S.IsAffineFlow μ lam L ue Ge tre) :
    S.IsCapillaryFlow μ lam ga (fun x => ut x - ue x) (fun x => Gt x - Ge x)
      (fun i x => tr i x - tre i x) := by
  refine ⟨S.split_per_sub hu.1 he.1, ?_⟩
  intro v K tv hv
  rw [S.split_form_sub hμ hl L hu.1 he.1 hv, hu.2 v K tv hv, he.2 v K tv hv, sub_zero]

/-- For drops with positive viscosity the splitting is unique up to one constant velocity, and unique for
fields with the same mean over the cell. -/
theorem thm3_i_unique (hμ : 0 < μ) (hl : 0 < lam) {ue ue' ug ug' : E3 → E3} {Ge Ge' Gg Gg' : E3 → M3}
    {tre tre' trg trg' : Fin N → E3 → E3} (he : S.IsAffineFlow μ lam L ue Ge tre)
    (he' : S.IsAffineFlow μ lam L ue' Ge' tre') (hg : S.IsCapillaryFlow μ lam ga ug Gg trg)
    (hg' : S.IsCapillaryFlow μ lam ga ug' Gg' trg') :
    (∃ W : E3, ue' =ᵐ[volume] fun x => ue x + W) ∧ (∃ W : E3, ug' =ᵐ[volume] fun x => ug x + W) ∧
    ((∀ i, ∫ x in cell S.b, ue x i = ∫ x in cell S.b, ue' x i) → ue' =ᵐ[volume] ue) ∧
    ((∀ i, ∫ x in cell S.b, ug x i = ∫ x in cell S.b, ug' x i) → ug' =ᵐ[volume] ug) := by
  have de := S.split_diss_sub hμ hl.le L he'.1 he.1 (by
    intro v K tv hv
    exact (he'.2 v K tv hv).trans (he.2 v K tv hv).symm)
  have dg := S.split_diss_sub hμ hl.le 0 hg'.1 hg.1 (by
    intro v K tv hv
    simp only [zero_add]
    exact (hg'.2 v K tv hv).trans (hg.2 v K tv hv).symm)
  have ce := S.split_const_of_diss_zero hμ hl he'.1 he.1 de
  have cg := S.split_const_of_diss_zero hμ hl hg'.1 hg.1 dg
  exact ⟨ce, cg, S.split_eq_of_mean he.1 he'.1 ce, S.split_eq_of_mean hg.1 hg'.1 cg⟩

private theorem split_matrix_strain {u v : E3 → E3} {G H : E3 → M3} {tr ts : Fin N → E3 → E3} (hμ : 0 < μ)
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts) (hd : S.diss μ 0 (fun x => G x - H x) = 0) :
    ∀ᵐ x ∂(volume : Measure E3), x ∈ S.dropsᶜ → symPart (G x - H x) = 0 := by
  have hdiff := S.split_per_sub hu hv
  have hs := S.split_zero_strain hμ (le_refl 0) hdiff hd
  have hcell := (ae_restrict_iff' (measurableSet_cell (b := S.b))).mp hs
  have hall : ∀ᵐ x ∂(volume : Measure E3), ∀ m : Fin 3 → ℤ, x + latticeVec S.b m ∈ cell S.b →
      S.visc μ 0 (x + latticeVec S.b m) ≠ 0 →
        symPart (G (x + latticeVec S.b m) - H (x + latticeVec S.b m)) = 0 := by
    refine ae_all_iff.mpr fun m => ?_
    exact (measurePreserving_add_right (volume : Measure E3) (latticeVec S.b m)).quasiMeasurePreserving.ae hcell
  filter_upwards [hall] with x hx hxd
  obtain ⟨m, hm⟩ := exists_add_latticeVec_mem_cell S.b x
  have hv' : S.visc μ 0 (x + latticeVec S.b m) ≠ 0 := by
    simpa only [visc, if_neg (S.complement_shift hxd m)] using hμ.ne'
  have h := hx m hm hv'
  have hp : G (x + latticeVec S.b m) - H (x + latticeVec S.b m) = G x - H x := hdiff.h1.per_G m x
  rwa [hp] at h

private theorem split_const_bubbles (hμ : 0 < μ) (hconn : IsPreconnected S.dropsᶜ)
    {u v : E3 → E3} {G H : E3 → M3} {tr ts : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts)
    (hd : S.diss μ 0 (fun x => G x - H x) = 0) :
    ∃ W : E3, ∀ᵐ x, x ∉ S.drops → u x = v x + W := by
  obtain ⟨W, hW⟩ := (S.split_per_sub hu hv).h1.const_on S.closed_drops.isOpen_compl hconn
    S.complement_nonempty (fun x hx m => S.complement_shift hx m) (S.split_matrix_strain hμ hu hv hd)
  refine ⟨W, ?_⟩
  filter_upwards [hW] with x hx hxd
  rw [← hx hxd]
  abel

private theorem split_eq_of_mean_bubbles {u v : E3 → E3} {G H : E3 → M3} {tr ts : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H ts)
    (hc : ∃ W : E3, ∀ᵐ x, x ∉ S.drops → v x = u x + W)
    (hm : ∀ i, ∫ x in cell S.b \ S.drops, u x i = ∫ x in cell S.b \ S.drops, v x i) :
    ∀ᵐ x, x ∉ S.drops → v x = u x := by
  obtain ⟨W, hW⟩ := hc
  have hms : MeasurableSet (cell S.b \ S.drops) := measurableSet_cell.diff S.measurableSet_drops
  have hfin : volume (cell S.b \ S.drops) < ⊤ := (measure_mono diff_subset).trans_lt volume_cell_lt_top
  have hzero : W = 0 := by
    ext i
    have hi : (volume.real (cell S.b \ S.drops)) * W i = 0 := by
      calc
        (volume.real (cell S.b \ S.drops)) * W i = ∫ _x in cell S.b \ S.drops, W i := by
          rw [setIntegral_const, smul_eq_mul]
        _ = ∫ x in cell S.b \ S.drops, (v x i - u x i) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hW, ae_restrict_mem hms] with x hx hxm
          rw [hx hxm.2]
          change W i = (u x i + W i) - u x i
          abel
        _ = 0 := by
          rw [integral_sub
            ((SuspensionViscosity.MemLp.integrableOn_cell (hv.h1.l2_u i)).mono_set diff_subset)
            ((SuspensionViscosity.MemLp.integrableOn_cell (hu.h1.l2_u i)).mono_set diff_subset),
            hm i, sub_self]
    exact (mul_eq_zero.mp hi).resolve_left (ENNReal.toReal_pos S.matrix_volume_pos.ne' hfin.ne).ne'
  simpa only [hzero, add_zero] using hW

/-- For bubbles in a connected matrix the splitting is unique in the matrix up to one constant velocity, and
unique for fields with the same mean over the matrix. `hconn` says that the matrix together with all its images
is connected. -/
theorem thm3_i_unique_bubbles (hμ : 0 < μ) (hconn : IsPreconnected S.dropsᶜ) {ue ue' ug ug' : E3 → E3}
    {Ge Ge' Gg Gg' : E3 → M3} {tre tre' trg trg' : Fin N → E3 → E3} (he : S.IsAffineFlow μ 0 L ue Ge tre)
    (he' : S.IsAffineFlow μ 0 L ue' Ge' tre') (hg : S.IsCapillaryFlow μ 0 ga ug Gg trg)
    (hg' : S.IsCapillaryFlow μ 0 ga ug' Gg' trg') :
    (∃ W : E3, ∀ᵐ x, x ∉ S.drops → ue' x = ue x + W) ∧ (∃ W : E3, ∀ᵐ x, x ∉ S.drops → ug' x = ug x + W) ∧
    ((∀ i, ∫ x in cell S.b \ S.drops, ue x i = ∫ x in cell S.b \ S.drops, ue' x i) →
      ∀ᵐ x, x ∉ S.drops → ue' x = ue x) ∧
    ((∀ i, ∫ x in cell S.b \ S.drops, ug x i = ∫ x in cell S.b \ S.drops, ug' x i) →
      ∀ᵐ x, x ∉ S.drops → ug' x = ug x) := by
  have de := S.split_diss_sub hμ (le_refl 0) L he'.1 he.1 (by
    intro v K tv hv
    exact (he'.2 v K tv hv).trans (he.2 v K tv hv).symm)
  have dg := S.split_diss_sub hμ (le_refl 0) 0 hg'.1 hg.1 (by
    intro v K tv hv
    simp only [zero_add]
    exact (hg'.2 v K tv hv).trans (hg.2 v K tv hv).symm)
  have ce := S.split_const_bubbles hμ hconn he'.1 he.1 de
  have cg := S.split_const_bubbles hμ hconn hg'.1 hg.1 dg
  exact ⟨ce, cg, S.split_eq_of_mean_bubbles he.1 he'.1 ce, S.split_eq_of_mean_bubbles hg.1 hg'.1 cg⟩

/-- A field that has the same dissipation as the steady flow differs from it by a constant velocity. `hpyth` is
the identity of Pythagoras of part (iii). -/
theorem thm3_iii_steady_unique (hμ : 0 < μ) (hl : 0 < lam) {ut vt : E3 → E3} {Gt Gv : E3 → M3}
    {tr trv : Fin N → E3 → E3} (hu : S.IsPerField ut Gt tr) (hv : S.IsPerField vt Gv trv)
    (hpyth : S.diss μ lam (fun x => L + Gv x) =
      S.diss μ lam (fun x => L + Gt x) + S.diss μ lam (fun x => Gv x - Gt x))
    (heq : S.diss μ lam (fun x => L + Gv x) = S.diss μ lam (fun x => L + Gt x)) :
    ∃ W : E3, vt =ᵐ[volume] fun x => ut x + W := by
  have hd : S.diss μ lam (fun x => Gv x - Gt x) = 0 := by
    linarith only [hpyth, heq]
  exact S.split_const_of_diss_zero hμ hl hv hu hd

/-- The same for bubbles in a connected matrix: the two fields differ in the matrix by a constant velocity. -/
theorem thm3_iii_steady_unique_bubbles (hμ : 0 < μ) (hconn : IsPreconnected S.dropsᶜ) {ut vt : E3 → E3}
    {Gt Gv : E3 → M3} {tr trv : Fin N → E3 → E3} (hu : S.IsPerField ut Gt tr) (hv : S.IsPerField vt Gv trv)
    (hpyth : S.diss μ 0 (fun x => L + Gv x) =
      S.diss μ 0 (fun x => L + Gt x) + S.diss μ 0 (fun x => Gv x - Gt x))
    (heq : S.diss μ 0 (fun x => L + Gv x) = S.diss μ 0 (fun x => L + Gt x)) :
    ∃ W : E3, ∀ᵐ x, x ∉ S.drops → vt x = ut x + W := by
  have hd : S.diss μ 0 (fun x => Gv x - Gt x) = 0 := by
    linarith only [hpyth, heq]
  exact S.split_const_bubbles hμ hconn hv hu hd

end DropCell

end SuspensionViscosity
