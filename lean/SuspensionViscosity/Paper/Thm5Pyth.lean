-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.SlabFields
public import SuspensionViscosity.Paper.Thm5Energy

/-!
# Theorem 5 (i) and (ii): the splitting of the dissipation and the dual formula
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {N : ℕ}

private theorem cross3_sub_left (u v z : E3) :
    cross3 (u - v) z = cross3 u z - cross3 v z := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private theorem cross3_zero_left (z : E3) : cross3 0 z = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

private theorem mulV_zero_matrix (x : E3) : mulV 0 x = 0 := by
  ext i
  simp [mulV]

private theorem couette_difference {Lx H Lz γ : ℝ}
    {S : SlabArrangement Lx H Lz N}
    {u v : E3 → E3} {G K : E3 → M3} {W O V Q : Fin N → E3}
    (hu : S.IsCouetteField γ u G W O) (hv : S.IsCouetteField γ v K V Q) :
    S.IsRigTest (fun x => u x - v x) (fun x => G x - K x)
      (fun i => W i - V i) (fun i => O i - Q i) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [neg_one_smul, sub_eq_add_neg] using
      hu.1.add (hv.1.smul (-1 : ℝ))
  · unfold IsSolenoidal
    filter_upwards [hu.2.1, hv.2.1] with x hx hy
    simp only [Matrix.trace_sub, hx, hy, sub_zero]
  · intro i
    filter_upwards [hu.2.2 i, hv.2.2 i] with x hx hy
    change u x - v x = W i - V i + cross3 (O i - Q i) (x - S.center i)
    calc
      u x - v x =
          ((γ * x 1) • basisVec 0 + u x) - ((γ * x 1) • basisVec 0 + v x) := by
            abel
      _ = (W i + cross3 (O i) (x - S.center i)) -
          (V i + cross3 (Q i) (x - S.center i)) :=
            congrArg₂ (fun a b : E3 => a - b) hx hy
      _ = _ := by rw [cross3_sub_left]; abel

private theorem fluid_l2 {Lx H Lz : ℝ} (S : SlabArrangement Lx H Lz N)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G) :
    ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S.fluid) := by
  intro i j
  exact (hw.l2_G i j).mono_measure
    (Measure.restrict_mono (show S.fluid ⊆ slabCell Lx H Lz from diff_subset) le_rfl)

private theorem fluid_l2_add_const {Lx H Lz : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (S : SlabArrangement Lx H Lz N) (A : M3)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G) :
    ∀ i j, MemLp (fun x => (A + G x) i j) 2 (volume.restrict S.fluid) := by
  haveI : IsFiniteMeasure (volume.restrict (slabCell Lx H Lz)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (vol_slabCell hLx hH hLz).2.2
  intro i j
  have hc : MemLp (fun _ : E3 => A i j) 2 (volume.restrict (slabCell Lx H Lz)) :=
    memLp_const _
  exact (hc.add (hw.l2_G i j)).mono_measure
    (Measure.restrict_mono (show S.fluid ⊆ slabCell Lx H Lz from diff_subset) le_rfl)

/-- Orthogonality at almost every instant, and the splitting of the viscous dissipation. -/
theorem thm5_i_orthogonal (F : CouetteFlow N) :
    ∀ᵐ t, dissipB F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gs t x)
        (fun x => F.Gt t x - F.Gs t x) = 0 ∧
      F.visc t = F.viscSt t + F.viscIn t := by
  filter_upwards [F.field, F.stokes] with t hu hs
  obtain ⟨Vs, oms, hv⟩ := hs.1
  have hi := couette_difference hu hv
  have ho := hs.2 _ _ _ _ hi
  refine ⟨ho, ?_⟩
  have ha := dissip_add (μ := F.μ)
    (G := fun x => SlabArrangement.shearGrad F.γ + F.Gs t x)
    (H := fun x => F.Gt t x - F.Gs t x)
    (fluid_l2_add_const F.Lx_pos F.H_pos F.Lz_pos (F.arr t)
      (SlabArrangement.shearGrad F.γ) hv.1)
    (fluid_l2 (F.arr t) hi.1)
  have he :
      (fun x => SlabArrangement.shearGrad F.γ + F.Gs t x + (F.Gt t x - F.Gs t x)) =
      (fun x => SlabArrangement.shearGrad F.γ + F.Gt t x) := by
    funext x
    abel
  rw [he, ho, mul_zero, add_zero] at ha
  exact ha

private theorem average_lower_bound {f : ℝ → ℝ} {c m : ℝ}
    (hf : ∀ T, IntervalIntegrable f volume 0 T)
    (hm : HasLongTimeAverage f m) (hc : ∀ᵐ t, c ≤ f t) : c ≤ m := by
  unfold HasLongTimeAverage at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hle : (∫ _t in (0 : ℝ)..T, c) ≤ ∫ t in (0 : ℝ)..T, f t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    have hi : IntervalIntegrable (fun _ : ℝ => c) volume 0 T :=
      intervalIntegrable_const
    exact integral_mono_ae hi.1 (hf T).1 (ae_restrict_of_ae hc)
  calc
    c = T⁻¹ * (∫ _t in (0 : ℝ)..T, c) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT.ne', one_mul]
    _ ≤ T⁻¹ * (∫ t in (0 : ℝ)..T, f t) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)

private theorem average_nonneg {f : ℝ → ℝ} {m : ℝ}
    (hm : HasLongTimeAverage f m) (hf : ∀ᵐ t, 0 ≤ f t) : 0 ≤ m := by
  unfold HasLongTimeAverage at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  change 0 ≤ T⁻¹ * (∫ t in (0 : ℝ)..T, f t)
  rw [intervalIntegral.integral_of_le hT]
  exact mul_nonneg (inv_nonneg.mpr hT)
    (integral_nonneg_of_ae (ae_restrict_of_ae hf))

private theorem viscosity_denominator_pos (F : CouetteFlow N) :
    0 < F.γ ^ 2 * F.V :=
  mul_pos (pow_pos F.γ_pos _) (mul_pos (mul_pos F.Lx_pos F.H_pos) F.Lz_pos)

private theorem average_visc (F : CouetteFlow N) {DSt DIn : ℝ}
    (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) :
    HasLongTimeAverage F.visc (DSt + DIn) := by
  have hv : ∀ T, IntervalIntegrable F.visc volume 0 T := F.int_visc
  have hs : ∀ T, IntervalIntegrable F.viscSt volume 0 T := F.int_St
  have he : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, F.viscIn t) =
        (∫ t in (0 : ℝ)..T, F.visc t) - ∫ t in (0 : ℝ)..T, F.viscSt t := by
    intro T hT
    rw [← intervalIntegral.integral_sub (hv T) (hs T),
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (thm5_i_orthogonal F)] with t ht
    change F.viscIn t = F.visc t - F.viscSt t
    rw [ht.2]
    ring
  unfold HasLongTimeAverage at hSt hIn ⊢
  refine (hSt.add hIn).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [he T hT]
  ring

private theorem average_power_identity (F : CouetteFlow N) (hE : F.HasEnergyBalance)
    {P D DC : ℝ} (hP : HasLongTimeAverage F.Pwall P)
    (hD : HasLongTimeAverage F.visc D) (hC : HasLongTimeAverage F.Ddiss DC) :
    P = D + DC := by
  have hv : ∀ T, IntervalIntegrable F.visc volume 0 T := F.int_visc
  unfold HasLongTimeAverage at hP hD hC
  have hz : P - D - DC = 0 := by
    refine tendsto_nhds_unique ((hP.sub hD).sub hC) (hE.storage.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hwd : IntervalIntegrable (fun t => F.Pwall t - F.visc t) volume 0 T :=
      (F.int_wall T).sub (hv T)
    rw [hE.balance T hT, intervalIntegral.integral_sub hwd (F.int_diss T),
      intervalIntegral.integral_sub (F.int_wall T) (hv T)]
    ring
  linarith

private theorem average_collision_work (F : CouetteFlow N) (hE : F.HasEnergyBalance)
    {DC : ℝ} (hC : HasLongTimeAverage F.Ddiss DC) :
    HasLongTimeAverage F.Dcoll DC := by
  unfold HasLongTimeAverage at hC ⊢
  have hl := hE.storage_coll.add hC
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [hE.collisions T hT]
  ring

private theorem stokes_viscosity_floor (F : CouetteFlow N) {DSt : ℝ}
    (hSt : HasLongTimeAverage F.viscSt DSt) :
    F.μ * (1 - F.phi)⁻¹ ≤ F.toViscosity DSt := by
  unfold CouetteFlow.toViscosity
  apply (le_div_iff₀ (viscosity_denominator_pos F)).2
  have hs : ∀ T, IntervalIntegrable F.viscSt volume 0 T := F.int_St
  apply average_lower_bound hs hSt
  filter_upwards [F.stokes] with t ht
  obtain ⟨Vs, oms, hv⟩ := ht.1
  have hb := (F.arr t).harmonic_bound F.Lx_pos F.H_pos F.Lz_pos F.μ_pos hv
  have he : (F.arr t).phi = F.phi := by
    unfold CouetteFlow.phi SlabArrangement.phi
    simp only [F.vol_const t]
  rw [he] at hb
  exact hb

/-- Eq. (2.32): `μ_eff = ⟨μ_St⟩ + Δμ_in + Δμ_coll` with nonnegative excess terms, the equality
`⟨D_coll⟩ = ⟨D_coll^diss⟩`, and the floor `μ₀ (1 - φ)⁻¹`. -/
theorem thm5_i_pythagoras (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3} {Fw : ℝ → ℝ}
    (hS : F.HasStorage acc dV dL Fw) {P DSt DIn DC : ℝ}
    (hP : HasLongTimeAverage F.Pwall P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC) :
    F.toViscosity P = F.toViscosity DSt + F.toViscosity DIn + F.toViscosity DC ∧
    0 ≤ F.toViscosity DIn ∧ 0 ≤ F.toViscosity DC ∧
    HasLongTimeAverage F.Dcoll DC ∧
    F.toViscosity DSt ≤ F.toViscosity P ∧
    F.μ * (1 - F.phi)⁻¹ ≤ F.toViscosity P := by
  have hE := (thm5_i_energy F hS).2
  have hp := average_power_identity F hE hP (average_visc F hSt hIn) hC
  have hi : 0 ≤ DIn := by
    apply average_nonneg hIn
    exact Eventually.of_forall fun t => dissip_nonneg F.μ_pos.le _ _
  have hc : 0 ≤ DC := average_nonneg hC F.diss_nonneg
  have hd := viscosity_denominator_pos F
  have hi' : 0 ≤ F.toViscosity DIn := div_nonneg hi hd.le
  have hc' : 0 ≤ F.toViscosity DC := div_nonneg hc hd.le
  have he : F.toViscosity P =
      F.toViscosity DSt + F.toViscosity DIn + F.toViscosity DC := by
    unfold CouetteFlow.toViscosity
    rw [hp, add_div, add_div]
  have hle : F.toViscosity DSt ≤ F.toViscosity P := by
    rw [he]
    exact le_trans (le_add_of_nonneg_right hi') (le_add_of_nonneg_right hc')
  exact ⟨he, hi', hc', average_collision_work F hE hC, hle,
    (stokes_viscosity_floor F hSt).trans hle⟩

/-- Inertia lowers the viscosity below that of a reference state without excess terms only if the
mean Stokes viscosity of the arrangements is lower. -/
theorem thm5_i_reduction (F F₀ : CouetteFlow N) {acc acc₀ : ℝ → E3 → E3} {dV dL dV₀ dL₀ : ℝ → Fin N → E3}
    {Fw Fw₀ : ℝ → ℝ} (hS : F.HasStorage acc dV dL Fw) (hS₀ : F₀.HasStorage acc₀ dV₀ dL₀ Fw₀)
    {P DSt DIn DC P₀ DSt₀ : ℝ}
    (hP : HasLongTimeAverage F.Pwall P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC)
    (hP₀ : HasLongTimeAverage F₀.Pwall P₀) (hSt₀ : HasLongTimeAverage F₀.viscSt DSt₀)
    (hIn₀ : HasLongTimeAverage F₀.viscIn 0) (hC₀ : HasLongTimeAverage F₀.Ddiss 0)
    (hlt : F.toViscosity P < F₀.toViscosity P₀) :
    F.toViscosity DSt < F₀.toViscosity DSt₀ := by
  have hle := (thm5_i_pythagoras F hS hP hSt hIn hC).2.2.2.2.1
  have he := (thm5_i_pythagoras F₀ hS₀ hP₀ hSt₀ hIn₀ hC₀).1
  have hz : F₀.toViscosity 0 = 0 := by simp [CouetteFlow.toViscosity]
  rw [hz, add_zero, add_zero] at he
  rw [he] at hlt
  exact lt_of_le_of_lt hle hlt

/-- The Hashin--Shtrikman floor in the bulk limit. The number of bodies, the cell, the viscosity and the
volume fraction may change along the family. The published bound for isotropic media enters as the
hypothesis `hHS`: the mean Stokes viscosities of the arrangements are at least `μ_HS(φ)` up to an error that
tends to zero. -/
theorem thm5_i_hashin_shtrikman {κ : Type*} (l : Filter κ) {Nb : κ → ℕ} (F : ∀ k, CouetteFlow (Nb k))
    {acc : κ → ℝ → E3 → E3} {dV dL : ∀ k, ℝ → Fin (Nb k) → E3} {Fw : κ → ℝ → ℝ}
    (hS : ∀ k, (F k).HasStorage (acc k) (dV k) (dL k) (Fw k)) {P DSt DIn DC : κ → ℝ}
    (hP : ∀ k, HasLongTimeAverage (F k).Pwall (P k))
    (hSt : ∀ k, HasLongTimeAverage (F k).viscSt (DSt k))
    (hIn : ∀ k, HasLongTimeAverage (F k).viscIn (DIn k))
    (hC : ∀ k, HasLongTimeAverage (F k).Ddiss (DC k))
    (hHS : ∀ ε > 0, ∀ᶠ k in l, muHS (F k).μ (F k).phi - ε ≤ (F k).toViscosity (DSt k)) :
    ∀ ε > 0, ∀ᶠ k in l, muHS (F k).μ (F k).phi - ε ≤ (F k).toViscosity (P k) := by
  intro ε hε
  filter_upwards [hHS ε hε] with k hk
  exact hk.trans (thm5_i_pythagoras (F k) (hS k) (hP k) (hSt k) (hIn k) (hC k)).2.2.2.2.1

private theorem symPart_add_matrix (A B : M3) :
    symPart (A + B) = symPart A + symPart B := by
  ext i j
  simp [symPart]
  ring

private theorem symPart_smul_matrix (r : ℝ) (A : M3) :
    symPart (r • A) = r • symPart A := by
  ext i j
  simp [symPart]
  ring

private theorem frob_add_first (A B C : M3) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]

private theorem frob_smul_first (r : ℝ) (A B : M3) :
    frob (r • A) B = r * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dissipB_add_first {μ : ℝ} {s : Set E3} {A B C : E3 → M3}
    (ha : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict s))
    (hb : ∀ i j, MemLp (fun x => B x i j) 2 (volume.restrict s))
    (hc : ∀ i j, MemLp (fun x => C x i j) 2 (volume.restrict s)) :
    dissipB μ s (fun x => A x + B x) C = dissipB μ s A C + dissipB μ s B C := by
  have hi : Integrable (fun x => frob (symPart (A x)) (symPart (C x)))
      (volume.restrict s) := integrableOn_frob_symPart ha hc
  have hj : Integrable (fun x => frob (symPart (B x)) (symPart (C x)))
      (volume.restrict s) := integrableOn_frob_symPart hb hc
  unfold dissipB
  simp only [symPart_add_matrix, frob_add_first, mul_add]
  exact integral_add (hi.const_mul (2 * μ)) (hj.const_mul (2 * μ))

private theorem dissipB_symmetric (μ : ℝ) (s : Set E3) (A B : E3 → M3) :
    dissipB μ s A B = dissipB μ s B A := by
  unfold dissipB
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [frob, mul_comm]

private theorem dissipB_smul_first (μ : ℝ) (s : Set E3) (A B : E3 → M3) (r : ℝ) :
    dissipB μ s (fun x => r • A x) B = r * dissipB μ s A B := by
  unfold dissipB
  simp only [symPart_smul_matrix, frob_smul_first]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

private theorem dissip_smul_field (μ : ℝ) (s : Set E3) (A : E3 → M3) (r : ℝ) :
    dissip μ s (fun x => r • A x) = r * (r * dissip μ s A) := by
  change dissipB μ s (fun x => r • A x) (fun x => r • A x) =
    r * (r * dissipB μ s A A)
  rw [dissipB_smul_first, dissipB_symmetric μ s A (fun x => r • A x),
    dissipB_smul_first]

private theorem frob_self_nonnegative (A : M3) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private theorem matrix_zero_of_frob_zero {A : M3} (h : frob A A = 0) : A = 0 := by
  have hn : ∀ i : Fin 3, 0 ≤ ∑ j, A i j * A i j :=
    fun i => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  unfold frob at h
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp h i
    (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_self_nonneg (A i k))).mp hi j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hij with he | he <;> exact he

private theorem strain_zero_of_dissip_zero {μ : ℝ} (hμ : 0 < μ)
    {s : Set E3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict s))
    (hd : dissip μ s G = 0) :
    ∀ᵐ x ∂(volume.restrict s), symPart (G x) = 0 := by
  have hi : Integrable (fun x => frob (symPart (G x)) (symPart (G x)))
      (volume.restrict s) := integrableOn_frob_symPart hG hG
  have hn : ∀ᵐ x ∂(volume.restrict s),
      0 ≤ 2 * μ * frob (symPart (G x)) (symPart (G x)) :=
    Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (by norm_num) hμ.le) (frob_self_nonnegative _)
  unfold dissip at hd
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hi.const_mul (2 * μ))).mp hd
  filter_upwards [hz] with x hx
  change 2 * μ * frob (symPart (G x)) (symPart (G x)) = 0 at hx
  exact matrix_zero_of_frob_zero
    ((mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) hμ.ne'))

private theorem ae_sub_vector {p : E3 → Prop}
    (hp : ∀ᵐ x : E3, p x) (v : E3) : ∀ᵐ x : E3, p (x - v) := by
  simpa only [sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure E3) (-v)).quasiMeasurePreserving.ae hp

private theorem ae_vertical_ne (a : ℝ) : ∀ᵐ x : E3, x 1 ≠ a := by
  have hm : MeasurableSet {z : ℝ × E3 | z.2 1 + z.1 ≠ a} := by
    have hc : Continuous (fun z : ℝ × E3 => z.2 1 + z.1) := by fun_prop
    exact (isClosed_eq hc (show Continuous (fun _ : ℝ × E3 => a) from
      continuous_const)).measurableSet.compl
  have hs : ∀ᵐ t : ℝ, ∀ᵐ x : E3, x 1 + t ≠ a := by
    rw [Measure.ae_ae_comm (p := fun (t : ℝ) (x : E3) => x 1 + t ≠ a) hm]
    refine Eventually.of_forall fun x => ?_
    have hn : ∀ᵐ t : ℝ, t ≠ a - x 1 := by simp [ae_iff]
    filter_upwards [hn] with t ht
    intro he
    apply ht
    linarith
  obtain ⟨t, ht⟩ := hs.exists
  filter_upwards [ae_sub_vector ht (t • basisVec 1)] with x hx
  simpa [basisVec] using hx

private theorem floor_cell_coordinate {L : ℝ} (hL : 0 < L) (z : ℝ) :
    0 ≤ z - (⌊z / L⌋ : ℝ) * L ∧ z - (⌊z / L⌋ : ℝ) * L < L := by
  have h₁ := (le_div_iff₀ hL).mp (Int.floor_le (z / L))
  have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z / L))
  constructor <;> linarith

private theorem cell_representative {Lx H Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    {x : E3} (hx : 0 < x 1 ∧ x 1 < H) :
    ∃ m : Fin 2 → ℤ, x - slabShift Lx Lz m ∈ slabCell Lx H Lz := by
  let m : Fin 2 → ℤ := ![⌊x 0 / Lx⌋, ⌊x 2 / Lz⌋]
  refine ⟨m, ?_⟩
  have h₀ : (x - slabShift Lx Lz m) 0 =
      x 0 - (⌊x 0 / Lx⌋ : ℝ) * Lx := by
    simp [slabShift, basisVec, m]
  have h₁ : (x - slabShift Lx Lz m) 1 = x 1 := by
    simp [slabShift, basisVec, m]
  have h₂ : (x - slabShift Lx Lz m) 2 =
      x 2 - (⌊x 2 / Lz⌋ : ℝ) * Lz := by
    simp [slabShift, basisVec, m]
  simp only [slabCell, mem_setOf_eq, h₀, h₁, h₂]
  exact ⟨floor_cell_coordinate hLx _, hx, floor_cell_coordinate hLz _⟩

private theorem grad_zero_on_open {w : E3 → E3} {G : E3 → M3}
    (hw : IsWeakGrad w G) {U : Set E3} (hU : IsOpen U)
    (hz : ∀ᵐ x ∂(volume.restrict U), w x = 0) :
    ∀ᵐ x ∂(volume.restrict U), G x = 0 := by
  apply hw.eq_of_affine_on hU 0 0
  simpa only [mulV_zero_matrix, zero_add] using hz

private theorem strain_zero_from_cell {Lx H Lz : ℝ}
    (hLx : 0 < Lx) (hLz : 0 < Lz)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G)
    (hc : ∀ᵐ x : E3, x ∈ slabCell Lx H Lz → symPart (G x) = 0) :
    ∀ᵐ x : E3, symPart (G x) = 0 := by
  let U : Set E3 := {x | x 1 < 0 ∨ H < x 1}
  have hcoord : Continuous (fun x : E3 => x 1) := by fun_prop
  have hU : IsOpen U :=
    (isOpen_lt hcoord continuous_const).union (isOpen_lt continuous_const hcoord)
  have hz : ∀ᵐ x ∂(volume.restrict U), w x = 0 := by
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [hw.zero_off] with x hx h
    apply hx
    exact h.imp le_of_lt le_of_lt
  have hoff := (ae_restrict_iff' hU.measurableSet).mp
    (grad_zero_on_open hw.weak hU hz)
  have hp : ∀ᵐ x : E3, ∀ m : Fin 2 → ℤ,
      x - slabShift Lx Lz m ∈ slabCell Lx H Lz →
        symPart (G (x - slabShift Lx Lz m)) = 0 :=
    ae_all_iff.mpr fun m => ae_sub_vector hc (slabShift Lx Lz m)
  filter_upwards [hp, hoff, ae_vertical_ne 0, ae_vertical_ne H] with x hx ho hn hm
  by_cases hi : 0 < x 1 ∧ x 1 < H
  · obtain ⟨m, hmem⟩ := cell_representative hLx hLz hi
    have he := hw.per_G m (x - slabShift Lx Lz m)
    rw [sub_add_cancel] at he
    rw [he]
    exact hx m hmem
  · have hu : x ∈ U := by
      change x 1 < 0 ∨ H < x 1
      by_contra! he
      exact hi ⟨lt_of_le_of_ne he.1 hn.symm, lt_of_le_of_ne he.2 hm⟩
    rw [ho hu]
    simp [symPart]

private theorem solid_measurable {Lx H Lz : ℝ} (S : SlabArrangement Lx H Lz N) :
    MeasurableSet S.solid := by
  unfold SlabArrangement.solid
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m => ?_
  exact ((S.compact i).image
    (show Continuous (fun x : E3 => x + slabShift Lx Lz m) by fun_prop)).measurableSet

private theorem test_strain_solid {Lx H Lz : ℝ} {S : SlabArrangement Lx H Lz N}
    {w : E3 → E3} {G : E3 → M3} {W Om : Fin N → E3}
    (hw : S.IsRigTest w G W Om) :
    ∀ᵐ x ∂(volume.restrict S.solid), symPart (G x) = 0 := by
  have hr : S.IsRigidOn (fun x => mulV 0 x + w x) W Om := by
    simpa only [mulV_zero_matrix, zero_add] using hw.2.2
  simpa only [zero_add] using S.strain_zero_on_solid 0 hw.1 hr

private theorem slab_dissip_zero_iff {Lx H Lz μ : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) (hμ : 0 < μ)
    (S : SlabArrangement Lx H Lz N)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G)
    (hsolid : ∀ᵐ x ∂(volume.restrict S.solid), symPart (G x) = 0) :
    dissip μ S.fluid G = 0 ↔ w =ᵐ[volume] fun _ => 0 := by
  constructor
  · intro hd
    have hf := strain_zero_of_dissip_zero hμ (fluid_l2 S hw) hd
    have hf' := (ae_restrict_iff' (S.measurableSet_fluid hLx hH hLz)).mp hf
    have hs' := (ae_restrict_iff' (solid_measurable S)).mp hsolid
    apply hw.zero_of_strain_zero hLx hH hLz
    apply strain_zero_from_cell hLx hLz hw
    filter_upwards [hf', hs'] with x hx hy hc
    by_cases h : x ∈ S.solid
    · exact hy h
    · exact hx ⟨hc, h⟩
  · intro hz
    have hu : ∀ᵐ x ∂(volume.restrict (univ : Set E3)), w x = 0 := by
      rw [Measure.restrict_univ]
      exact hz
    have hg := grad_zero_on_open hw.weak isOpen_univ hu
    rw [Measure.restrict_univ] at hg
    have he :
        (fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))) =ᵐ[volume.restrict S.fluid]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_of_ae hg] with x hx
      simp [hx, symPart, frob]
    unfold dissip
    rw [integral_congr_ae he, integral_zero]

private theorem test_dissip_pos {Lx H Lz μ : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) (hμ : 0 < μ)
    {S : SlabArrangement Lx H Lz N}
    {w : E3 → E3} {G : E3 → M3} {W Om : Fin N → E3}
    (hw : S.IsRigTest w G W Om) (hn : ¬ w =ᵐ[volume] fun _ => 0) :
    0 < dissip μ S.fluid G := by
  have he := slab_dissip_zero_iff hLx hH hLz hμ S hw.1 (test_strain_solid hw)
  exact lt_of_le_of_ne (dissip_nonneg hμ.le _ _) (Ne.symm (mt he.mp hn))

private theorem residual_dissip {Lx H Lz μ : ℝ}
    (S : SlabArrangement Lx H Lz N)
    {v w : E3 → E3} {I G : E3 → M3}
    (hv : IsSlabField Lx H Lz v I) (hw : IsSlabField Lx H Lz w G) (r : ℝ) :
    dissip μ S.fluid (fun x => (-r) • I x + G x) =
      dissip μ S.fluid G - 2 * r * dissipB μ S.fluid I G +
        r ^ 2 * dissip μ S.fluid I := by
  rw [dissip_add (G := fun x => (-r) • I x) (H := G)
    (fluid_l2 S (hv.smul (-r))) (fluid_l2 S hw),
    dissip_smul_field, dissipB_smul_first]
  ring

private theorem residual_zero_iff {Lx H Lz μ : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) (hμ : 0 < μ)
    {S : SlabArrangement Lx H Lz N}
    {v w : E3 → E3} {I G : E3 → M3} {V O W Om : Fin N → E3}
    (hv : S.IsRigTest v I V O) (hw : S.IsRigTest w G W Om) (r : ℝ) :
    dissip μ S.fluid G - 2 * r * dissipB μ S.fluid I G +
        r ^ 2 * dissip μ S.fluid I = 0 ↔
      w =ᵐ[volume] fun x => r • v x := by
  have hr := (hv.1.smul (-r)).add hw.1
  have hs : ∀ᵐ x ∂(volume.restrict S.solid), symPart ((-r) • I x + G x) = 0 := by
    filter_upwards [test_strain_solid hv, test_strain_solid hw] with x hx hy
    rw [symPart_add_matrix, symPart_smul_matrix, hx, hy, smul_zero, zero_add]
  rw [← residual_dissip S hv.1 hw.1 r,
    slab_dissip_zero_iff hLx hH hLz hμ S hr hs]
  constructor
  · intro he
    filter_upwards [he] with x hx
    change (-r) • v x + w x = (0 : E3) at hx
    rw [neg_smul] at hx
    change w x = r • v x
    calc
      w x = r • v x + (-(r • v x) + w x) := by abel
      _ = _ := by rw [hx, add_zero]
  · intro he
    filter_upwards [he] with x hx
    change w x = r • v x at hx
    change (-r) • v x + w x = (0 : E3)
    rw [neg_smul, hx, neg_add_cancel]

private theorem scalar_equality_case {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hle : b ^ 2 ≤ a * c) :
    b ^ 2 = a * c ↔ ∃ r : ℝ, r ≠ 0 ∧ c - 2 * r * b + r ^ 2 * a = 0 := by
  constructor
  · intro he
    have hb : b ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 2 ≠ 0)] at he
      exact (mul_pos ha hc).ne he
    refine ⟨b / a, div_ne_zero hb ha.ne', ?_⟩
    have hr : b / a * a = b := div_mul_cancel₀ _ ha.ne'
    apply mul_right_cancel₀ ha.ne'
    calc
      (c - 2 * (b / a) * b + (b / a) ^ 2 * a) * a =
          a * c - b ^ 2 + (b / a * a - b) ^ 2 := by ring
      _ = 0 * a := by rw [hr, he]; ring
  · rintro ⟨r, _, hr⟩
    have hid : (r * a - b) ^ 2 + (a * c - b ^ 2) =
        (c - 2 * r * b + r ^ 2 * a) * a := by ring
    rw [hr, zero_mul] at hid
    linarith [sq_nonneg (r * a - b)]

private theorem inertial_pairing {Lx H Lz : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    {S : SlabArrangement Lx H Lz N} {μ γ ρf : ℝ} {ρp : Fin N → ℝ}
    {ut us acc : E3 → E3} {Gt Gs : E3 → M3} {g : E3}
    {Vel om dV dL Fc Tc : Fin N → E3}
    (hu : S.IsCouetteField γ ut Gt Vel om) (hs : S.IsStokesReference μ γ us Gs)
    (hNS : S.IsNavierStokes μ γ ρf ρp Gt acc g dV dL Fc Tc)
    {w : E3 → E3} {G : E3 → M3} {W Om : Fin N → E3}
    (hw : S.IsRigTest w G W Om) :
    S.inertial ρf ρp acc g dV dL Fc Tc w W Om =
      dissipB μ S.fluid (fun x => Gt x - Gs x) G := by
  obtain ⟨Vs, oms, hv⟩ := hs.1
  have hi := couette_difference hu hv
  have ha := dissipB_add_first (μ := μ)
    (A := fun x => SlabArrangement.shearGrad γ + Gs x)
    (B := fun x => Gt x - Gs x) (C := G)
    (fluid_l2_add_const hLx hH hLz S (SlabArrangement.shearGrad γ) hv.1)
    (fluid_l2 S hi.1) (fluid_l2 S hw.1)
  have he :
      (fun x => SlabArrangement.shearGrad γ + Gs x + (Gt x - Gs x)) =
      (fun x => SlabArrangement.shearGrad γ + Gt x) := by
    funext x
    abel
  rw [he, hs.2 _ _ _ _ hw, zero_add] at ha
  exact (hNS _ _ _ _ hw).symm.trans ha

/-- Eq. (2.33), at one instant: the dissipation of `u_in` is the largest value of
`F_in(w)² / ∫ 2μ|e(w)|²` over the nonzero test fields. It is attained at `u_in` if `F_in ≠ 0`, and then
only at the nonzero multiples of `u_in`. -/
theorem thm5_ii_dual {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (S : SlabArrangement Lx H Lz N) {μ γ ρf : ℝ} (hμ : 0 < μ) {ρp : Fin N → ℝ}
    {ut us acc : E3 → E3} {Gt Gs : E3 → M3} {g : E3} {Vel om dV dL Fc Tc : Fin N → E3}
    (hu : S.IsCouetteField γ ut Gt Vel om) (hs : S.IsStokesReference μ γ us Gs)
    (_hacc : ∀ w G W Om, S.IsRigTest w G W Om → IntegrableOn (fun x => ⟪acc x, w x⟫) S.fluid volume)
    (hNS : S.IsNavierStokes μ γ ρf ρp Gt acc g dV dL Fc Tc) :
    IsLUB {q | ∃ w G W Om, S.IsRigTest w G W Om ∧ ¬ w =ᵐ[volume] (fun _ => 0) ∧
        q = S.inertial ρf ρp acc g dV dL Fc Tc w W Om ^ 2 / dissip μ S.fluid G}
      (dissip μ S.fluid (fun x => Gt x - Gs x)) ∧
    ((∃ w G W Om, S.IsRigTest w G W Om ∧ S.inertial ρf ρp acc g dV dL Fc Tc w W Om ≠ 0) →
      ∀ w G W Om, S.IsRigTest w G W Om → ¬ w =ᵐ[volume] (fun _ => 0) →
        (S.inertial ρf ρp acc g dV dL Fc Tc w W Om ^ 2 / dissip μ S.fluid G =
          dissip μ S.fluid (fun x => Gt x - Gs x) ↔
        ∃ r : ℝ, r ≠ 0 ∧ w =ᵐ[volume] fun x => r • (ut x - us x))) := by
  obtain ⟨Vs, oms, hv⟩ := hs.1
  let v : E3 → E3 := fun x => ut x - us x
  let I : E3 → M3 := fun x => Gt x - Gs x
  let V : Fin N → E3 := fun i => Vel i - Vs i
  let O : Fin N → E3 := fun i => om i - oms i
  have hi : S.IsRigTest v I V O := couette_difference hu hv
  have hpair : ∀ w G W Om, S.IsRigTest w G W Om →
      S.inertial ρf ρp acc g dV dL Fc Tc w W Om = dissipB μ S.fluid I G := by
    intro w G W Om hw
    exact inertial_pairing hLx hH hLz hu hs hNS hw
  have hbound : ∀ w G W Om, S.IsRigTest w G W Om →
      S.inertial ρf ρp acc g dV dL Fc Tc w W Om ^ 2 ≤
        dissip μ S.fluid I * dissip μ S.fluid G := by
    intro w G W Om hw
    rw [hpair _ _ _ _ hw]
    exact dissipB_sq_le hμ (fluid_l2 S hi.1) (fluid_l2 S hw.1)
  constructor
  · constructor
    · rintro q ⟨w, G, W, Om, hw, hn, rfl⟩
      have hp := test_dissip_pos hLx hH hLz hμ hw hn
      exact (div_le_iff₀ hp).2 (hbound _ _ _ _ hw)
    · intro b hb
      change dissip μ S.fluid I ≤ b
      by_cases hz : v =ᵐ[volume] fun _ => 0
      · have hd := (slab_dissip_zero_iff hLx hH hLz hμ S hi.1
          (test_strain_solid hi)).2 hz
        rw [hd]
        obtain ⟨w, G, hw, hn⟩ := S.exists_rigTest_ne_zero hLx hH hLz
        have hq : S.inertial ρf ρp acc g dV dL Fc Tc w
            (fun _ => 0) (fun _ => 0) ^ 2 / dissip μ S.fluid G ≤ b :=
          hb ⟨w, G, (fun _ => 0), (fun _ => 0), hw, hn, rfl⟩
        exact le_trans (div_nonneg (sq_nonneg _) (dissip_nonneg hμ.le _ _)) hq
      · have hp := test_dissip_pos hLx hH hLz hμ hi hz
        have hq : S.inertial ρf ρp acc g dV dL Fc Tc v V O ^ 2 /
            dissip μ S.fluid I ≤ b :=
          hb ⟨v, I, V, O, hi, hz, rfl⟩
        rw [hpair _ _ _ _ hi] at hq
        change dissip μ S.fluid I ^ 2 / dissip μ S.fluid I ≤ b at hq
        rw [pow_two, mul_div_cancel_right₀ _ hp.ne'] at hq
        exact hq
  · rintro ⟨w₀, G₀, W₀, Om₀, hw₀, hn₀⟩
    have hI : 0 < dissip μ S.fluid I := by
      by_contra! h
      have hle := (hbound _ _ _ _ hw₀).trans
        (mul_nonpos_of_nonpos_of_nonneg h (dissip_nonneg hμ.le _ _))
      exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hn₀)
    intro w G W Om hw hn
    have hp := test_dissip_pos hLx hH hLz hμ hw hn
    have hcs : dissipB μ S.fluid I G ^ 2 ≤
        dissip μ S.fluid I * dissip μ S.fluid G :=
      dissipB_sq_le hμ (fluid_l2 S hi.1) (fluid_l2 S hw.1)
    rw [hpair _ _ _ _ hw, div_eq_iff hp.ne']
    refine (scalar_equality_case hI hp hcs).trans ?_
    apply exists_congr
    intro r
    exact and_congr Iff.rfl (residual_zero_iff hLx hH hLz hμ hi hw r)

private theorem zero_on_solid {Lx H Lz : ℝ} {S : SlabArrangement Lx H Lz N}
    {w : E3 → E3} {G : E3 → M3}
    (hw : S.IsRigTest w G (fun _ => 0) (fun _ => 0)) :
    ∀ᵐ x : E3, x ∈ S.solid → w x = 0 := by
  have hb : ∀ i, ∀ᵐ x : E3, x ∈ S.B i → w x = 0 := by
    intro i
    apply (ae_restrict_iff' (S.compact i).measurableSet).mp
    filter_upwards [hw.2.2 i] with x hx
    simpa only [cross3_zero_left, zero_add] using hx
  have ht : ∀ᵐ x : E3, ∀ i, ∀ m : Fin 2 → ℤ,
      x - slabShift Lx Lz m ∈ S.B i → w (x - slabShift Lx Lz m) = 0 :=
    ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun m => ae_sub_vector (hb i) (slabShift Lx Lz m)
  filter_upwards [ht] with x hx hs
  unfold SlabArrangement.solid at hs
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  obtain ⟨y, hy, rfl⟩ := hm
  rw [hw.1.per_w m y]
  have he := hx i m
  rw [add_sub_cancel_right] at he
  exact he hy

private theorem fluid_vertical_zero {Lx H Lz : ℝ}
    (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    {S : SlabArrangement Lx H Lz N} {w : E3 → E3} {G : E3 → M3}
    (hw : S.IsRigTest w G (fun _ => 0) (fun _ => 0)) :
    ∫ x in S.fluid, w x 1 = 0 := by
  calc
    (∫ x in S.fluid, w x 1) = ∫ x in slabCell Lx H Lz, w x 1 := by
      rw [← integral_indicator (S.measurableSet_fluid hLx hH hLz),
        ← integral_indicator (vol_slabCell hLx hH hLz).2.1]
      apply integral_congr_ae
      filter_upwards [zero_on_solid hw] with x hx
      by_cases hs : x ∈ S.solid
      · simp [Set.indicator, SlabArrangement.fluid, hs, hx hs]
      · by_cases hc : x ∈ slabCell Lx H Lz
        · have hf : x ∈ S.fluid := ⟨hc, hs⟩
          simp [Set.indicator, hf, hc]
        · have hf : x ∉ S.fluid := fun h => hc h.1
          simp [Set.indicator, hf, hc]
    _ = 0 := hw.1.integral_vertical_eq_zero hLx hH hLz hw.2.1

private theorem inner_coordinates (u v : E3) :
    ⟪u, v⟫ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]
  simp [Real.inner_apply, mul_comm]

private theorem integrable_acc_pairing {s : Set E3} {a w : E3 → E3}
    (ha : ∀ i, MemLp (fun x => a x i) 2 (volume.restrict s))
    (hw : ∀ i, MemLp (fun x => w x i) 2 (volume.restrict s)) (ρ : ℝ) :
    Integrable (fun x => ρ * ⟪a x, w x⟫) (volume.restrict s) := by
  have hp : ∀ i, Integrable (fun x => a x i * w x i) (volume.restrict s) :=
    fun i => (ha i).integrable_mul (hw i)
  simp_rw [inner_coordinates, Fin.sum_univ_three]
  exact (((hp 0).add (hp 1)).add (hp 2)).const_mul ρ

/-- For a test field that vanishes on all bodies, the accelerations of the bodies, gravity and
collisions drop out of `F_in`. -/
theorem thm5_ii_vanishing_trace {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (S : SlabArrangement Lx H Lz N) {ρf : ℝ} {ρp : Fin N → ℝ} {acc : E3 → E3} {g : E3}
    (hg : g 0 = 0 ∧ g 2 = 0) {dV dL Fc Tc : Fin N → E3} {w : E3 → E3} {G : E3 → M3}
    (hacc : IntegrableOn (fun x => ⟪acc x, w x⟫) S.fluid volume)
    (hw : S.IsRigTest w G (fun _ => 0) (fun _ => 0)) :
    S.inertial ρf ρp acc g dV dL Fc Tc w (fun _ => 0) (fun _ => 0) =
      -(∫ x in S.fluid, ρf * ⟪acc x, w x⟫) := by
  have hm : volume S.fluid < ⊤ :=
    lt_of_le_of_lt (measure_mono
      (show S.fluid ⊆ slabCell Lx H Lz from diff_subset))
      (vol_slabCell hLx hH hLz).2.2
  haveI : IsFiniteMeasure (volume.restrict S.fluid) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hm
  have hw2 : ∀ i, MemLp (fun x => w x i) 2 (volume.restrict S.fluid) := by
    intro i
    exact (hw.1.l2_w i).mono_measure
      (Measure.restrict_mono (show S.fluid ⊆ slabCell Lx H Lz from diff_subset) le_rfl)
  have hi : Integrable (fun x => ρf * ⟪acc x, w x⟫) (volume.restrict S.fluid) := hacc.const_mul ρf
  have hw1 : Integrable (fun x => w x 1) (volume.restrict S.fluid) :=
    (hw2 1).integrable (by norm_num)
  have he (x : E3) :
      ρf * ⟪acc x - g, w x⟫ = ρf * ⟪acc x, w x⟫ - (ρf * g 1) * w x 1 := by
    rw [inner_sub_left, inner_coordinates g (w x), Fin.sum_univ_three, hg.1, hg.2]
    ring
  have hz : (∫ x in S.fluid, (ρf * g 1) * w x 1) = 0 := by
    rw [integral_const_mul, fluid_vertical_zero hLx hH hLz hw, mul_zero]
  unfold SlabArrangement.inertial
  simp only [inner_zero_right, add_zero, Finset.sum_const_zero, sub_zero, he]
  rw [integral_sub hi (hw1.const_mul (ρf * g 1)), hz, sub_zero]

end SuspensionViscosity
