-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MidComplete
public import SuspensionViscosity.Proofs.MidTools

/-!
# The steady flow around a sphere on the midplane for small Reynolds numbers
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {l a : ℝ} {c : E3}

/-- The velocity relative to the center of the sphere, which moves with `(γ l/2) e_x`. -/
def midRel (γ l : ℝ) (ut : E3 → E3) (x : E3) : E3 :=
  (γ * x 1) • basisVec 0 + ut x - (γ * l / 2) • basisVec 0

/-- A steady flow, odd about the center of the sphere, that solves the Navier--Stokes equations with density
`ρ` for all odd test fields. For `ρ = 0` it is a Stokes flow. -/
structure MidSol (S : SlabArrangement l l l 1) (a : ℝ) (c : E3) (μ γ ρ : ℝ) (ut : E3 → E3)
    (Gt : E3 → M3) (om : E3) : Prop where
  field : S.IsCouetteField γ ut Gt (fun _ => (γ * l / 2) • basisVec 0) (fun _ => om)
  odd : ∀ᵐ r, ut (c - r) = -ut (c + r)
  weak : ∀ w G o, MidField l a c w G o →
    dissipB μ S.fluid (fun x => SlabArrangement.shearGrad γ + Gt x) G =
      ∫ x in S.fluid, ⟪(-ρ) • mulV (SlabArrangement.shearGrad γ + Gt x) (midRel γ l ut x), w x⟫

namespace MidBranchAux

private def energyNorm (l : ℝ) (G : E3 → M3) : ℝ := Real.sqrt (midE l G G)

private theorem energyNorm_nonneg (l : ℝ) (G : E3 → M3) : 0 ≤ energyNorm l G :=
  Real.sqrt_nonneg _

private theorem energy_nonneg (l : ℝ) (G : E3 → M3) : 0 ≤ midE l G G := by
  unfold midE
  apply integral_nonneg
  intro x
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private theorem energyNorm_sq (l : ℝ) (G : E3 → M3) :
    energyNorm l G ^ 2 = midE l G G :=
  Real.sq_sqrt (energy_nonneg l G)

private theorem energy_comm (l : ℝ) (G H : E3 → M3) :
    midE l G H = midE l H G := by
  unfold midE
  apply integral_congr_ae
  filter_upwards with x
  unfold frob
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem sym_add (A B : M3) :
    symPart (A + B) = symPart A + symPart B := by
  unfold symPart
  rw [Matrix.transpose_add]
  module

private theorem sym_smul (r : ℝ) (A : M3) :
    symPart (r • A) = r • symPart A := by
  unfold symPart
  rw [Matrix.transpose_smul]
  module

private theorem energy_add {G H K : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (slabCell l l l)))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (slabCell l l l)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (slabCell l l l))) :
    midE l (fun x => G x + H x) K = midE l G K + midE l H K := by
  unfold midE
  rw [← integral_add (integrableOn_frob_symPart hG hK)
    (integrableOn_frob_symPart hH hK)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [sym_add, frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem energy_smul (l : ℝ) (r : ℝ) (G H : E3 → M3) :
    midE l (fun x => r • G x) H = r * midE l G H := by
  unfold midE
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [sym_smul, frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

private theorem energy_sub {G H K : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (slabCell l l l)))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (slabCell l l l)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (slabCell l l l))) :
    midE l (fun x => G x - H x) K = midE l G K - midE l H K := by
  have hn : ∀ i j, MemLp (fun x => ((-1 : ℝ) • H x) i j) 2
      (volume.restrict (slabCell l l l)) := by
    intro i j
    simp only [neg_one_smul, Matrix.neg_apply]
    exact (hH i j).neg
  have h := energy_add hG hn hK
  rw [energy_smul] at h
  simpa [sub_eq_add_neg] using h

private theorem energy_cs {G H : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (slabCell l l l)))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (slabCell l l l))) :
    |midE l G H| ≤ energyNorm l G * energyNorm l H := by
  have h := dissipB_sq_le (μ := (1 / 2 : ℝ)) (by norm_num) hG hH
  have he : midE l G H ^ 2 ≤ midE l G G * midE l H H := by
    simpa [dissipB, dissip, midE] using h
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (energyNorm_nonneg _ _)
    (energyNorm_nonneg _ _))).mp
  rw [sq_abs, mul_pow, energyNorm_sq, energyNorm_sq]
  exact he

private theorem energyNorm_add {G H : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (slabCell l l l)))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (slabCell l l l))) :
    energyNorm l (fun x => G x + H x) ≤ energyNorm l G + energyNorm l H := by
  have hA : ∀ i j, MemLp (fun x => (G x + H x) i j) 2
      (volume.restrict (slabCell l l l)) := by
    intro i j
    exact (hG i j).add (hH i j)
  apply (sq_le_sq₀ (energyNorm_nonneg _ _) (add_nonneg
    (energyNorm_nonneg _ _) (energyNorm_nonneg _ _))).mp
  rw [energyNorm_sq, energy_add hG hH hA, energy_comm l G, energy_comm l H,
    energy_add hG hH hG, energy_add hG hH hH, energy_comm l H G]
  have h := (le_abs_self _).trans (energy_cs hG hH)
  nlinarith [energyNorm_sq l G, energyNorm_sq l H]

private theorem div_add {G H : E3 → M3} (hG : IsSolenoidal G) (hH : IsSolenoidal H) :
    IsSolenoidal (fun x => G x + H x) := by
  filter_upwards [hG, hH] with x hx hy
  simp [Matrix.trace_add, hx, hy]

private theorem div_sub {G H : E3 → M3} (hG : IsSolenoidal G) (hH : IsSolenoidal H) :
    IsSolenoidal (fun x => G x - H x) := by
  filter_upwards [hG, hH] with x hx hy
  simp [Matrix.trace_sub, hx, hy]

private theorem slab_sub {w v : E3 → E3} {G H : E3 → M3}
    (hw : IsSlabField l l l w G) (hv : IsSlabField l l l v H) :
    IsSlabField l l l (fun x => w x - v x) (fun x => G x - H x) := by
  simpa [sub_eq_add_neg] using hw.add (hv.smul (-1 : ℝ))

private theorem cross_sub (p q r : E3) :
    cross3 (p - q) r = cross3 p r - cross3 q r := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private structure Pt (l a : ℝ) (c : E3) where
  w : E3 → E3
  G : E3 → M3
  o : E3
  good : MidField l a c w G o

private def Pt.diff (p q : Pt l a c) : Pt l a c where
  w := fun x => p.w x - q.w x
  G := fun x => p.G x - q.G x
  o := p.o - q.o
  good := by
    refine ⟨slab_sub p.good.slab q.good.slab, div_sub p.good.div q.good.div, ?_, ?_⟩
    · filter_upwards [p.good.odd, q.good.odd] with r hp hq
      rw [hp, hq]
      abel
    · filter_upwards [p.good.rot, q.good.rot] with x hp hq
      rw [hp, hq, cross_sub]

private def Pt.n (p : Pt l a c) : ℝ := energyNorm l p.G

private def Pt.d (p q : Pt l a c) : ℝ := (p.diff q).n

private theorem Pt.nn (p : Pt l a c) : 0 ≤ p.n := energyNorm_nonneg _ _

private theorem Pt.dnn (p q : Pt l a c) : 0 ≤ p.d q := (p.diff q).nn

private theorem Pt.dsq (p q : Pt l a c) :
    p.d q ^ 2 = midE l (fun x => p.G x - q.G x) (fun x => p.G x - q.G x) :=
  energyNorm_sq _ _

private theorem Pt.dself (p : Pt l a c) : p.d p = 0 := by
  simp [Pt.d, Pt.diff, Pt.n, energyNorm, midE, symPart, frob]

private theorem Pt.dsymm (p q : Pt l a c) : p.d q = q.d p := by
  have h : (fun x => q.G x - p.G x) =
      (fun x => (-1 : ℝ) • (p.G x - q.G x)) := by
    funext x
    simp
  apply (sq_eq_sq₀ (p.dnn q) (q.dnn p)).mp
  rw [p.dsq, q.dsq, h, energy_smul,
    energy_comm l (fun x => p.G x - q.G x)
      (fun x => (-1 : ℝ) • (p.G x - q.G x)), energy_smul]
  ring

private theorem Pt.tri (p q r : Pt l a c) : p.d r ≤ p.d q + q.d r := by
  have h := energyNorm_add (p.diff q).good.slab.l2_G (q.diff r).good.slab.l2_G
  have he : (fun x => (p.diff q).G x + (q.diff r).G x) = (p.diff r).G := by
    funext x
    exact sub_add_sub_cancel _ _ _
  rw [he] at h
  exact h

private theorem Pt.nle (p q : Pt l a c) : p.n ≤ p.d q + q.n := by
  have h := energyNorm_add (p.diff q).good.slab.l2_G q.good.slab.l2_G
  have he : (fun x => (p.diff q).G x + q.G x) = p.G := by
    funext x
    exact sub_add_cancel _ _
  rw [he] at h
  exact h

private theorem Pt.complete (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2)
    (p : ℕ → Pt l a c)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (p m).d (p n) ≤ ε) :
    ∃ q : Pt l a c, Tendsto (fun n => (p n).d q) atTop (𝓝 0) := by
  have hC : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      midE l (fun x => (p m).G x - (p n).G x)
        (fun x => (p m).G x - (p n).G x) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← Pt.dsq]
    exact (pow_le_pow_left₀ ((p m).dnn (p n)) (hN m hm n hn) 2).trans
      (Real.sq_sqrt hε.le).le
  obtain ⟨w, G, o, hg, ht⟩ := midField_complete ha hl hc
    (w := fun n => (p n).w) (G := fun n => (p n).G) (om := fun n => (p n).o)
    (fun n => (p n).good) hC
  refine ⟨⟨w, G, o, hg⟩, ?_⟩
  simpa only [Pt.d, Pt.diff, Pt.n, energyNorm, Real.sqrt_zero] using ht.sqrt

private theorem Pt.fixed (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2)
    (z : Pt l a c) (T : Pt l a c → Pt l a c)
    (hball : ∀ p, p.d z ≤ 1 → (T p).d z ≤ 1)
    (hcontr : ∀ p q, p.d z ≤ 1 → q.d z ≤ 1 → (T p).d (T q) ≤ (1 / 2 : ℝ) * p.d q) :
    ∃ p : Pt l a c, p.d z ≤ 1 ∧ (T p).d p = 0 := by
  let u : ℕ → Pt l a c := fun n => T^[n] z
  have hu : ∀ n, u (n + 1) = T (u n) := by
    intro n
    exact Function.iterate_succ_apply' T n z
  have hb : ∀ n, (u n).d z ≤ 1 := by
    intro n
    induction n with
    | zero => change z.d z ≤ 1; rw [z.dself]; norm_num
    | succ n ih => rw [hu]; exact hball _ ih
  have hgeo : ∀ k m n : ℕ, k ≤ m → k ≤ n →
      (u m).d (u n) ≤ (1 / 2 : ℝ) ^ k * 2 := by
    intro k
    induction k with
    | zero =>
      intro m n _ _
      have h := (u m).tri z (u n)
      rw [z.dsymm] at h
      norm_num
      linarith [hb m, hb n]
    | succ k ih =>
      intro m n hm hn
      cases m with
      | zero => omega
      | succ m =>
        cases n with
        | zero => omega
        | succ n =>
          rw [hu, hu]
          refine (hcontr _ _ (hb m) (hb n)).trans ?_
          have h := ih m n (by omega) (by omega)
          rw [pow_succ]
          linarith
  have hC : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (u m).d (u n) ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const 2
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨N, fun m hm n hn => (hgeo N m n hm hn).trans hN.le⟩
  obtain ⟨p, hp⟩ := Pt.complete ha hl hc u hC
  have hpb : p.d z ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
    have h' := p.tri (u n) z
    rw [p.dsymm (u n)] at h'
    linarith [hb n]
  refine ⟨p, hpb, le_antisymm ?_ ((T p).dnn p)⟩
  by_contra! h
  have hev : ∀ᶠ n in atTop, (u n).d p < (T p).d p / 3 :=
    hp.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have h₁ := hN N le_rfl
  have h₂ := hN (N + 1) (by omega)
  rw [hu] at h₂
  have h₃ := hcontr p (u N) hpb (hb N)
  rw [p.dsymm] at h₃
  linarith [(T p).tri (T (u N)) p]

private theorem solid_energy {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (ha : 0 < a) {w : E3 → E3} {G : E3 → M3} {o : E3}
    (hw : MidField l a c w G o) :
    ∀ᵐ x ∂(volume.restrict S.solid), symPart (G x) = 0 := by
  have hrig : S.IsRigidOn (fun x => mulV 0 x + w x) (fun _ => 0) (fun _ => o) := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hS.2, hS.center_eq ha]
    filter_upwards [hw.rot] with x hx
    have hz : mulV 0 x = 0 := by
      ext j
      simp [mulV]
    simp [hz, hx]
  simpa using S.strain_zero_on_solid 0 hw.slab hrig

private theorem fluid_pair {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (ha : 0 < a) (μ : ℝ) (H : E3 → M3) {w : E3 → E3} {G : E3 → M3} {o : E3}
    (hw : MidField l a c w G o) :
    dissipB μ S.fluid H G = 2 * μ * midE l H G := by
  have hs : MeasurableSet S.solid := by
    unfold SlabArrangement.solid
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro m
    exact ((S.compact i).image (continuous_id.add continuous_const)).measurableSet
  let f : E3 → ℝ := fun x => frob (symPart (H x)) (symPart (G x))
  have hz := (ae_restrict_iff' hs).1 (solid_energy hS ha hw)
  have he : f =ᵐ[volume.restrict (slabCell l l l)] S.solidᶜ.indicator f := by
    filter_upwards [ae_restrict_of_ae hz] with x hx
    by_cases h : x ∈ S.solid
    · simp [Set.indicator, h, f, hx h, frob]
    · simp [Set.indicator, h]
  have hi : midE l H G = ∫ x in S.fluid, f x := by
    change (∫ x in slabCell l l l, f x) = _
    rw [integral_congr_ae he, integral_indicator hs.compl,
      Measure.restrict_restrict hs.compl, inter_comm]
    rfl
  rw [hi]
  unfold dissipB
  exact integral_const_mul _ _

private theorem fluid_diff {S : SlabArrangement l l l 1} (hS : IsMidplane S a c)
    (ha : 0 < a) (μ : ℝ) (p q : Pt l a c) :
    dissip μ S.fluid (fun x => p.G x - q.G x) = 2 * μ * p.d q ^ 2 := by
  rw [Pt.dsq]
  exact fluid_pair hS ha μ _ (p.diff q).good

private theorem integrable_sum_real {ι : Type*} {ν : Measure E3}
    (s : Finset ι) (f : ι → E3 → ℝ) (h : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x => ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem integrable_sq_of_two {ν : Measure E3} {f : E3 → ℝ}
    (hf : MemLp f 2 ν) : Integrable (fun x => f x ^ 2) ν := by
  simp only [pow_two]
  exact hf.integrable_mul hf

private theorem basis_coord (i j : Fin 3) :
    basisVec i j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem norm_sq_coords (v : E3) :
    ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [Real.inner_apply, pow_two]

private theorem slab_norm_int {w : E3 → E3} {G : E3 → M3}
    (h : IsSlabField l l l w G) :
    IntegrableOn (fun x => ‖w x‖ ^ 2) (slabCell l l l) volume := by
  simp_rw [norm_sq_coords]
  apply integrable_sum_real
  intro i _
  exact integrable_sq_of_two (h.l2_w i)

private theorem slab_frob_int {w : E3 → E3} {G : E3 → M3}
    (h : IsSlabField l l l w G) :
    IntegrableOn (fun x => frob (G x) (G x)) (slabCell l l l) volume := by
  unfold frob
  apply integrable_sum_real
  intro i _
  apply integrable_sum_real
  intro j _
  exact (h.l2_G i j).integrable_mul (h.l2_G i j)

private theorem slab_zero_of_cell (hl : 0 < l) {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField l l l w G)
    (hz : ∀ᵐ x ∂(volume.restrict (slabCell l l l)), w x = 0) :
    w =ᵐ[volume] fun _ => 0 := by
  have hcell := (ae_restrict_iff' (vol_slabCell hl hl hl).2.1).1 hz
  have hshift : ∀ m : Fin 2 → ℤ, ∀ᵐ x ∂(volume : Measure E3),
      x + slabShift l l m ∈ slabCell l l l → w (x + slabShift l l m) = 0 := by
    intro m
    exact (measurePreserving_add_right volume (slabShift l l m)).quasiMeasurePreserving.ae
      hcell
  filter_upwards [hw.zero_off, ae_all_iff.2 hshift] with x hx hs
  by_cases h : x 1 ≤ 0 ∨ l ≤ x 1
  · exact hx h
  push Not at h
  let m : Fin 2 → ℤ := ![-⌊x 0 / l⌋, -⌊x 2 / l⌋]
  have hcoord (i : Fin 3) :
      0 ≤ x i + (-(⌊x i / l⌋ : ℤ) : ℝ) * l ∧
        x i + (-(⌊x i / l⌋ : ℤ) : ℝ) * l < l := by
    have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (x i / l))
    have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (x i / l))
    constructor <;> push_cast <;> linarith
  have hm : x + slabShift l l m ∈ slabCell l l l := by
    have h₀ := hcoord 0
    have h₂ := hcoord 2
    simp [slabCell, slabShift, m, basis_coord] at h₀ h₂ ⊢
    exact ⟨h₀, h, h₂⟩
  rw [← hw.per_w m x]
  exact hs m hm

private theorem Pt.ae_eq (hl : 0 < l) (p q : Pt l a c) (h : p.d q = 0) :
    p.w =ᵐ[volume] q.w := by
  let r := p.diff q
  have he : midE l r.G r.G = 0 := by
    change midE l (fun x => p.G x - q.G x) (fun x => p.G x - q.G x) = 0
    rw [← p.dsq, h]
    norm_num
  have hk := slab_korn hl hl hl r.good.slab r.good.div
  change (∫ x in slabCell l l l, frob (r.G x) (r.G x)) = 2 * midE l r.G r.G at hk
  rw [he, mul_zero] at hk
  have hp := slab_poincare hl hl hl r.good.slab
  rw [hk, mul_zero] at hp
  have hi : (∫ x in slabCell l l l, ‖r.w x‖ ^ 2) = 0 :=
    le_antisymm hp (integral_nonneg fun _ => sq_nonneg _)
  have hz : ∀ᵐ x ∂(volume.restrict (slabCell l l l)), ‖r.w x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (slab_norm_int r.good.slab)).1 hi
  have hw : ∀ᵐ x ∂(volume.restrict (slabCell l l l)), r.w x = 0 := by
    filter_upwards [hz] with x hx
    simpa using hx
  have hzero := slab_zero_of_cell hl r.good.slab hw
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

private structure Mode (l : ℝ) where
  r : ℝ
  w : E3 → E3
  G : E3 → M3
  slab : IsSlabField l l l w G
  div : IsSolenoidal G

private def Mode.grad (v : Mode l) (x : E3) : M3 :=
  SlabArrangement.shearGrad v.r + v.G x

private def Mode.vel (v : Mode l) (x : E3) : E3 :=
  (v.r * (x 1 - l / 2)) • basisVec 0 + v.w x

private def Mode.weight (v : Mode l) : ℝ := |v.r| + energyNorm l v.G

private theorem Mode.wn (v : Mode l) : 0 ≤ v.weight :=
  add_nonneg (abs_nonneg _) (energyNorm_nonneg _ _)

private def Mode.plus (v : Mode l) (p : Pt l a c) : Mode l where
  r := v.r
  w := fun x => v.w x + p.w x
  G := fun x => v.G x + p.G x
  slab := v.slab.add p.good.slab
  div := div_add v.div p.good.div

private def Pt.mode (p : Pt l a c) : Mode l where
  r := 0
  w := p.w
  G := p.G
  slab := p.good.slab
  div := p.good.div

private theorem Pt.mode_weight (p : Pt l a c) : p.mode.weight = p.n := by
  simp [Pt.mode, Mode.weight, Pt.n]

private theorem Mode.plus_weight (v : Mode l) (p : Pt l a c) :
    (v.plus p).weight ≤ v.weight + p.n := by
  unfold Mode.weight Mode.plus Pt.n
  dsimp
  linarith [energyNorm_add v.slab.l2_G p.good.slab.l2_G]

private theorem Mode.grad_l2 (hl : 0 < l) (v : Mode l) :
    ∀ i j, MemLp (fun x => v.grad x i j) 2 (volume.restrict (slabCell l l l)) := by
  letI : IsFiniteMeasure (volume.restrict (slabCell l l l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (vol_slabCell hl hl hl).2.2⟩
  intro i j
  exact (memLp_const (SlabArrangement.shearGrad v.r i j)).add (v.slab.l2_G i j)

private theorem Mode.rel (v : Mode l) (x : E3) :
    midRel v.r l v.w x = v.vel x := by
  unfold midRel Mode.vel
  rw [show v.r * (x 1 - l / 2) = v.r * x 1 - v.r * l / 2 by ring, sub_smul]
  abel

private def term (v u : Mode l) (w : E3 → E3) (x : E3) : ℝ :=
  ⟪mulV (v.grad x) (u.vel x), w x⟫

private def conv (S : SlabArrangement l l l 1) (v u : Mode l) (w : E3 → E3) : ℝ :=
  ∫ x in S.fluid, term v u w x

private theorem term_add (v u : Mode l) (w z : E3 → E3) (x : E3) :
    term v u (fun y => w y + z y) x = term v u w x + term v u z x := by
  simp only [term, inner_add_right]

private theorem conv_smul (S : SlabArrangement l l l 1) (v u : Mode l)
    (w : E3 → E3) (r : ℝ) :
    conv S v u (fun x => r • w x) = r * conv S v u w := by
  unfold conv term
  simp_rw [real_inner_smul_right]
  rw [integral_const_mul]

private theorem mulV_sub_matrix (A B : M3) (v : E3) :
    mulV (A - B) v = mulV A v - mulV B v := by
  ext i
  simp [mulV, sub_mul, Finset.sum_sub_distrib]

private theorem term_diff (b : Mode l) (p q : Pt l a c) (w : E3 → E3) (x : E3) :
    term (b.plus p) (b.plus p) w x - term (b.plus q) (b.plus q) w x =
      term (p.diff q).mode (b.plus p) w x + term (b.plus q) (p.diff q).mode w x := by
  have hg : (p.diff q).mode.grad x = (b.plus p).grad x - (b.plus q).grad x := by
    simp [Pt.mode, Pt.diff, Mode.grad, Mode.plus, SlabArrangement.shearGrad]
  have hv : (p.diff q).mode.vel x = (b.plus p).vel x - (b.plus q).vel x := by
    simp [Pt.mode, Pt.diff, Mode.vel, Mode.plus]
  unfold term
  rw [hg, hv, mulV_sub_matrix]
  have hm (A : M3) (s t : E3) : mulV A (s - t) = mulV A s - mulV A t := by
    exact map_sub (mulVL A) s t
  rw [hm, inner_sub_left, inner_sub_left]
  ring

private def Estimate (l : ℝ) (f : E3 → ℝ) (B : ℝ) : Prop :=
  IntegrableOn f (slabCell l l l) volume ∧
    (∫ x in slabCell l l l, |f x|) ≤ B

private theorem Estimate.add {f g : E3 → ℝ} {B D : ℝ}
    (hf : Estimate l f B) (hg : Estimate l g D) :
    Estimate l (fun x => f x + g x) (B + D) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  calc
    _ ≤ ∫ x in slabCell l l l, (|f x| + |g x|) :=
      integral_mono (hf.1.add hg.1).abs (hf.1.abs.add hg.1.abs)
        (fun x => abs_add_le _ _)
    _ = _ := integral_add hf.1.abs hg.1.abs
    _ ≤ _ := add_le_add hf.2 hg.2

private theorem Estimate.coeff {f k : E3 → ℝ} {B K : ℝ}
    (hf : Estimate l f B) (hl : 0 < l) (hk : Continuous k) (hK : 0 ≤ K)
    (hb : ∀ x ∈ slabCell l l l, |k x| ≤ K) :
    Estimate l (fun x => k x * f x) (K * B) := by
  have hle : ∀ᵐ x ∂(volume.restrict (slabCell l l l)),
      |k x * f x| ≤ K * |f x| := by
    filter_upwards [ae_restrict_mem (vol_slabCell hl hl hl).2.1] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _)
  have hi : IntegrableOn (fun x => k x * f x) (slabCell l l l) volume := by
    apply (hf.1.abs.const_mul K).mono'
    · exact hk.aestronglyMeasurable.mul hf.1.aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hle
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x in slabCell l l l, K * |f x| :=
      integral_mono_ae hi.abs (hf.1.abs.const_mul K) hle
    _ = _ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hf.2 hK

private theorem Estimate.fluid {f : E3 → ℝ} {B : ℝ}
    (hf : Estimate l f B) (S : SlabArrangement l l l 1) :
    IntegrableOn f S.fluid volume ∧ |∫ x in S.fluid, f x| ≤ B := by
  have hsub : S.fluid ⊆ slabCell l l l := fun _ hx => hx.1
  refine ⟨hf.1.mono_set hsub, ?_⟩
  calc
    _ ≤ ∫ x in S.fluid, |f x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict S.fluid) f)
    _ ≤ ∫ x in slabCell l l l, |f x| :=
      setIntegral_mono_set hf.1.abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)
    _ ≤ _ := hf.2

private theorem product_estimate {f g : E3 → ℝ} {B D : ℝ}
    (hf : MemLp f 2 (volume.restrict (slabCell l l l)))
    (hg : MemLp g 2 (volume.restrict (slabCell l l l)))
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hf' : (∫ x in slabCell l l l, f x ^ 2) ≤ B ^ 2)
    (hg' : (∫ x in slabCell l l l, g x ^ 2) ≤ D ^ 2) :
    Estimate l (fun x => f x * g x) (B * D) := by
  have hi : IntegrableOn (fun x => f x * g x) (slabCell l l l) volume :=
    hf.integrable_mul hg
  have hfi : IntegrableOn (fun x => f x ^ 2) (slabCell l l l) volume :=
    integrable_sq_of_two hf
  have hgi : IntegrableOn (fun x => g x ^ 2) (slabCell l l l) volume :=
    integrable_sq_of_two hg
  let I := ∫ x in slabCell l l l, |f x * g x|
  have hq (s t : ℝ) : 2 * s * t * I ≤ s ^ 2 * B ^ 2 + t ^ 2 * D ^ 2 := by
    have hp : (fun x => 2 * s * t * |f x * g x|) ≤
        (fun x => s ^ 2 * f x ^ 2 + t ^ 2 * g x ^ 2) := by
      intro x
      dsimp
      rw [abs_mul]
      nlinarith [sq_nonneg (s * |f x| - t * |g x|),
        sq_abs (f x), sq_abs (g x),
        congrArg (fun z : ℝ => s ^ 2 * z) (sq_abs (f x)),
        congrArg (fun z : ℝ => t ^ 2 * z) (sq_abs (g x))]
    have h : (∫ x in slabCell l l l, 2 * s * t * |f x * g x|) ≤
        ∫ x in slabCell l l l, s ^ 2 * f x ^ 2 + t ^ 2 * g x ^ 2 :=
      integral_mono (hi.abs.const_mul (2 * s * t))
        ((hfi.const_mul (s ^ 2)).add (hgi.const_mul (t ^ 2))) hp
    rw [integral_add (hfi.const_mul (s ^ 2)) (hgi.const_mul (t ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hg' (sq_nonneg _)))
  refine ⟨hi, ?_⟩
  change I ≤ B * D
  by_contra! h
  have hI : 0 < I := lt_of_le_of_lt (mul_nonneg hb hd) h
  by_cases hD : D = 0
  · have h' := hq 1 ((B ^ 2 + 1) / (2 * I))
    rw [hD] at h'
    field_simp at h'
    nlinarith
  · have h' := hq 1 (I / D ^ 2)
    have hD' : 0 < D := lt_of_le_of_ne hd (Ne.symm hD)
    have hs : (B * D) ^ 2 < I ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg hb hd) hI.le).mpr h
    field_simp at h'
    nlinarith

private theorem Mode.grad_bound (hl : 0 < l) (v : Mode l) (i j : Fin 3) :
    (∫ x in slabCell l l l, v.G x i j ^ 2) ≤
      (Real.sqrt 2 * v.weight) ^ 2 := by
  have hi : IntegrableOn (fun x => v.G x i j ^ 2) (slabCell l l l) volume := by
    exact integrable_sq_of_two (v.slab.l2_G i j)
  calc
    _ ≤ ∫ x in slabCell l l l, frob (v.G x) (v.G x) := by
      apply integral_mono hi (slab_frob_int v.slab)
      intro x
      simp only [frob, pow_two]
      refine le_trans ?_ (Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun m _ => mul_self_nonneg (v.G x k m))
        (Finset.mem_univ i))
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg (v.G x i k))
        (Finset.mem_univ j)
    _ = 2 * midE l v.G v.G := slab_korn hl hl hl v.slab v.div
    _ ≤ _ := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← energyNorm_sq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (energyNorm_nonneg _ _)
        (le_add_of_nonneg_left (abs_nonneg _)) 2

private theorem Mode.vel_bound (hl : 0 < l) (v : Mode l) (i : Fin 3) :
    (∫ x in slabCell l l l, v.w x i ^ 2) ≤
      (2 * l * Real.sqrt 2 * v.weight) ^ 2 := by
  have hi : IntegrableOn (fun x => v.w x i ^ 2) (slabCell l l l) volume := by
    exact integrable_sq_of_two (v.slab.l2_w i)
  have hn : energyNorm l v.G ≤ v.weight := le_add_of_nonneg_left (abs_nonneg _)
  calc
    _ ≤ ∫ x in slabCell l l l, ‖v.w x‖ ^ 2 := by
      apply integral_mono hi (slab_norm_int v.slab)
      intro x
      change v.w x i ^ 2 ≤ ‖v.w x‖ ^ 2
      rw [norm_sq_coords]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v.w x j)) (Finset.mem_univ i)
    _ ≤ _ := slab_poincare hl hl hl v.slab
    _ = 4 * l ^ 2 * (2 * midE l v.G v.G) := by
      rw [slab_korn hl hl hl v.slab v.div]
      rfl
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (energyNorm_nonneg _ _) hn 2
      rw [energyNorm_sq] at h
      calc
        _ ≤ 4 * l ^ 2 * (2 * v.weight ^ 2) := by
          gcongr
        _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring

private theorem Mode.grad_root (hl : 0 < l) (v : Mode l) :
    Real.sqrt (∫ x in slabCell l l l, frob (v.G x) (v.G x)) ≤
      Real.sqrt 2 * v.weight := by
  rw [slab_korn hl hl hl v.slab v.div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left
    (show energyNorm l v.G ≤ v.weight from le_add_of_nonneg_left (abs_nonneg _))
    (Real.sqrt_nonneg _)

private theorem term_expand (v u : Mode l) (w : E3 → E3) (x : E3) :
    term v u w x =
      ⟪mulV (v.G x) (u.w x), w x⟫ +
      v.r * (u.w x 1 * w x 0) +
      (u.r * (x 1 - l / 2)) * (v.G x 0 0 * w x 0) +
      (u.r * (x 1 - l / 2)) * (v.G x 1 0 * w x 1) +
      (u.r * (x 1 - l / 2)) * (v.G x 2 0 * w x 2) := by
  simp [term, Mode.grad, Mode.vel, SlabArrangement.shearGrad, mulV, outer,
    basis_coord, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
  <;> ring

private theorem convection_bound (hl : 0 < l) (S : SlabArrangement l l l 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v u : Mode l) (w : E3 → E3) (G : E3 → M3) (o : E3),
      MidField l a c w G o →
      IntegrableOn (term v u w) S.fluid volume ∧
      |conv S v u w| ≤ C * v.weight * u.weight * energyNorm l G := by
  obtain ⟨C, hC, hconv⟩ := slab_convect_bound hl
  let R := Real.sqrt 2
  let P := 2 * l * R
  have hR : 0 < R := Real.sqrt_pos.2 (by norm_num)
  have hP : 0 < P := by unfold P; positivity
  refine ⟨C * R ^ 3 + P ^ 2 + 3 * l * R * P, by positivity, ?_⟩
  intro v u w G o hw
  let p : Pt l a c := ⟨w, G, o, hw⟩
  have hp : p.mode.weight = energyNorm l G := p.mode_weight
  have hv := v.wn
  have hu := u.wn
  have he := energyNorm_nonneg l G
  have htest (i : Fin 3) :
      (∫ x in slabCell l l l, w x i ^ 2) ≤ (P * energyNorm l G) ^ 2 := by
    have h := p.mode.vel_bound hl i
    rw [hp] at h
    exact h
  have h₀ : Estimate l (fun x => ⟪mulV (v.G x) (u.w x), w x⟫)
      (C * (R * v.weight) * (R * u.weight) * (R * energyNorm l G)) := by
    obtain ⟨hi, hb⟩ := hconv v.w w u.w v.G G u.G v.slab hw.slab u.slab
    refine ⟨hi, hb.trans ?_⟩
    have ht := p.mode.grad_root hl
    rw [hp] at ht
    have h₁ := v.grad_root hl
    have h₂ := u.grad_root hl
    change Real.sqrt (∫ x in slabCell l l l, frob (G x) (G x)) ≤ R * energyNorm l G at ht
    change Real.sqrt (∫ x in slabCell l l l, frob (v.G x) (v.G x)) ≤ R * v.weight at h₁
    change Real.sqrt (∫ x in slabCell l l l, frob (u.G x) (u.G x)) ≤ R * u.weight at h₂
    gcongr
  have h₁ : Estimate l (fun x => v.r * (u.w x 1 * w x 0))
      (v.weight * (P * u.weight * (P * energyNorm l G))) := by
    have h := product_estimate (u.slab.l2_w 1) (hw.slab.l2_w 0)
      (B := P * u.weight) (D := P * energyNorm l G)
      (by positivity) (by positivity) (u.vel_bound hl 1) (htest 0)
    exact h.coeff hl continuous_const hv
      (fun _ _ => le_add_of_nonneg_right (energyNorm_nonneg _ _))
  have hm (i : Fin 3) :
      Estimate l (fun x => (u.r * (x 1 - l / 2)) * (v.G x i 0 * w x i))
        (u.weight * l * (R * v.weight * (P * energyNorm l G))) := by
    have h := product_estimate (v.slab.l2_G i 0) (hw.slab.l2_w i)
      (B := R * v.weight) (D := P * energyNorm l G)
      (by positivity) (by positivity) (v.grad_bound hl i 0) (htest i)
    apply h.coeff hl (by fun_prop) (by positivity)
    intro x hx
    rw [abs_mul]
    have hxl : |x 1 - l / 2| ≤ l := by
      rw [abs_le]
      constructor <;> linarith [hx.2.1.1, hx.2.1.2]
    exact mul_le_mul (le_add_of_nonneg_right (energyNorm_nonneg _ _)) hxl
      (abs_nonneg _) hu
  have h := ((((h₀.add h₁).add (hm 0)).add (hm 1)).add (hm 2)).fluid S
  have eq : term v u w =
      (fun x => ⟪mulV (v.G x) (u.w x), w x⟫ +
        v.r * (u.w x 1 * w x 0) +
        (u.r * (x 1 - l / 2)) * (v.G x 0 0 * w x 0) +
        (u.r * (x 1 - l / 2)) * (v.G x 1 0 * w x 1) +
        (u.r * (x 1 - l / 2)) * (v.G x 2 0 * w x 2)) :=
    funext (term_expand v u w)
  unfold conv
  rw [eq]
  exact ⟨h.1, h.2.trans (by exact le_of_eq (by ring))⟩

private structure Data (l a : ℝ) (c : E3) where
  S : SlabArrangement l l l 1
  hs : IsMidplane S a c
  ha : 0 < a
  hl : 4 * a < l
  b : Mode l
  odd : ∀ r, b.w (c - r) = -b.w (c + r)
  ball : ∀ x, ‖x - c‖ ≤ a → b.w x = -(b.r * (x 1 - l / 2)) • basisVec 0
  C : ℝ
  pos : 0 < C
  bound : ∀ (v u : Mode l) (w : E3 → E3) (G : E3 → M3) (o : E3),
    MidField l a c w G o →
    IntegrableOn (term v u w) S.fluid volume ∧
    |conv S v u w| ≤ C * v.weight * u.weight * energyNorm l G

private theorem Data.lp (D : Data l a c) : 0 < l := by
  linarith [D.ha, D.hl]

private def Data.F (D : Data l a c) (p : Pt l a c) (w : E3 → E3) : ℝ :=
  conv D.S (D.b.plus p) (D.b.plus p) w

private def Data.Solves (D : Data l a c) (t : ℝ) (p q : Pt l a c) : Prop :=
  ∀ w G o, MidField l a c w G o →
    midE l q.G G = -midE l D.b.grad G - t * D.F p w

private theorem Data.F_bound (D : Data l a c) (p : Pt l a c)
    {w : E3 → E3} {G : E3 → M3} {o : E3} (hw : MidField l a c w G o) :
    |D.F p w| ≤ D.C * (D.b.plus p).weight * (D.b.plus p).weight * energyNorm l G :=
  (D.bound _ _ _ _ _ hw).2

private theorem Data.F_diff (D : Data l a c) (p q : Pt l a c)
    {w : E3 → E3} {G : E3 → M3} {o : E3} (hw : MidField l a c w G o) :
    |D.F p w - D.F q w| ≤
      D.C * ((D.b.plus p).weight + (D.b.plus q).weight) * p.d q * energyNorm l G := by
  have hp := (D.bound (D.b.plus p) (D.b.plus p) w G o hw).1
  have hq := (D.bound (D.b.plus q) (D.b.plus q) w G o hw).1
  have h₁ := D.bound (p.diff q).mode (D.b.plus p) w G o hw
  have h₂ := D.bound (D.b.plus q) (p.diff q).mode w G o hw
  have he : D.F p w - D.F q w =
      conv D.S (p.diff q).mode (D.b.plus p) w +
      conv D.S (D.b.plus q) (p.diff q).mode w := by
    unfold Data.F conv
    rw [← integral_sub hp hq, ← integral_add h₁.1 h₂.1]
    exact integral_congr_ae (Filter.Eventually.of_forall (term_diff D.b p q w))
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add h₁.2 h₂.2).trans ?_)
  rw [Pt.mode_weight]
  unfold Pt.d
  exact le_of_eq (by ring)

private theorem Data.represent (D : Data l a c) (t : ℝ) (p : Pt l a c) :
    ∃ q : Pt l a c, D.Solves t p q := by
  let f := fun (w : E3 → E3) (G : E3 → M3) =>
    -midE l D.b.grad G - t * D.F p w
  let V := D.b.plus p
  let K := energyNorm l D.b.grad + |t| * (D.C * V.weight * V.weight)
  have hK : 0 ≤ K := by
    have h₁ := energyNorm_nonneg l D.b.grad
    have h₂ := D.pos
    have h₃ := V.wn
    unfold K
    positivity
  have hadd : ∀ w G o v H ov, MidField l a c w G o → MidField l a c v H ov →
      f (fun x => w x + v x) (fun x => G x + H x) = f w G + f v H := by
    intro w G o v H ov hw hv
    have he : midE l D.b.grad (fun x => G x + H x) =
        midE l D.b.grad G + midE l D.b.grad H := by
      rw [energy_comm, energy_add hw.slab.l2_G hv.slab.l2_G (D.b.grad_l2 D.lp),
        energy_comm l G, energy_comm l H]
    have hc : D.F p (fun x => w x + v x) = D.F p w + D.F p v := by
      unfold Data.F conv
      rw [← integral_add (D.bound V V w G o hw).1 (D.bound V V v H ov hv).1]
      exact integral_congr_ae (Filter.Eventually.of_forall (term_add V V w v))
    dsimp only [f]
    rw [he, hc]
    ring
  have hsmul : ∀ (r : ℝ) w G o, MidField l a c w G o →
      f (fun x => r • w x) (fun x => r • G x) = r * f w G := by
    intro r w G o _
    have he : midE l D.b.grad (fun x => r • G x) = r * midE l D.b.grad G := by
      rw [energy_comm, energy_smul, energy_comm]
    dsimp only [f, Data.F]
    rw [he, conv_smul]
    ring
  have hbd : ∀ w G o, MidField l a c w G o → |f w G| ≤ K * Real.sqrt (midE l G G) := by
    intro w G o hw
    dsimp only [f]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    refine (add_le_add (energy_cs (D.b.grad_l2 D.lp) hw.slab.l2_G)
      (mul_le_mul_of_nonneg_left (D.F_bound p hw) (abs_nonneg t))).trans ?_
    change _ ≤ K * energyNorm l G
    unfold K V
    exact le_of_eq (by ring)
  obtain ⟨w, G, o, hw, _, h⟩ :=
    midField_riesz D.ha D.hl D.hs.1 f hK hadd hsmul hbd
  exact ⟨⟨w, G, o, hw⟩, h⟩

private theorem Data.compare (D : Data l a c) {t s K : ℝ}
    {p q x y : Pt l a c} (hx : D.Solves t p x) (hy : D.Solves s q y)
    (hK : 0 ≤ K)
    (hb : ∀ w G o, MidField l a c w G o →
      |t * D.F p w - s * D.F q w| ≤ K * energyNorm l G) :
    x.d y ≤ K := by
  let r := x.diff y
  have he : midE l r.G r.G = -(t * D.F p r.w - s * D.F q r.w) := by
    change midE l (fun z => x.G z - y.G z) r.G = _
    rw [energy_sub x.good.slab.l2_G y.good.slab.l2_G r.good.slab.l2_G,
      hx _ _ _ r.good, hy _ _ _ r.good]
    ring
  have h := hb _ _ _ r.good
  have h' : r.n ^ 2 ≤ K * r.n := by
    have hsq : r.n ^ 2 = midE l r.G r.G := energyNorm_sq _ _
    rw [hsq, he]
    exact (neg_le_abs _).trans h
  change r.n ≤ K
  by_contra! hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) (lt_of_le_of_lt hK hlt)]

private theorem Data.solves_of_dist (D : Data l a c) {t : ℝ} {p x y : Pt l a c}
    (hx : D.Solves t p x) (hxy : x.d y = 0) : D.Solves t p y := by
  intro w G o hw
  have h := energy_cs (x.diff y).good.slab.l2_G hw.slab.l2_G
  change |midE l (fun z => x.G z - y.G z) G| ≤ x.d y * energyNorm l G at h
  rw [hxy, zero_mul, energy_sub x.good.slab.l2_G y.good.slab.l2_G hw.slab.l2_G] at h
  have he := abs_nonpos_iff.mp h
  rw [← sub_eq_zero.mp he]
  exact hx w G o hw

private theorem Data.branch (D : Data l a c) (z₀ : Pt l a c) :
    ∃ t₀ > 0, ∃ K > 0, ∃ v : ℝ → Pt l a c,
      ∀ t, 0 ≤ t → t < t₀ →
        D.Solves t (v t) (v t) ∧ (v t).d (v 0) ≤ t * K ∧
        ∀ q, q.d (v 0) < 1 → D.Solves t q q → q.d (v t) = 0 := by
  classical
  choose T hT using D.represent
  let z := T 0 z₀
  let R := D.b.weight + z.n + 1
  let K := D.C * R * R
  have hR : 1 ≤ R := by
    unfold R
    linarith [D.b.wn, z.nn]
  have hRp : 0 < R := by linarith
  have hC := D.pos
  have hK : 0 < K := by unfold K; positivity
  let t₀ := 1 / (4 * K)
  have ht₀ : 0 < t₀ := by unfold t₀; positivity
  have hweight (p : Pt l a c) (hp : p.d z ≤ 1) :
      (D.b.plus p).weight ≤ R := by
    unfold R
    linarith [D.b.plus_weight p, p.nle z]
  have hsmall (t : ℝ) (ht : t < t₀) : t * K < 1 / 4 := by
    have h := (lt_div_iff₀ (show 0 < 4 * K by positivity)).mp ht
    linarith
  have hnear (t : ℝ) (ht : 0 ≤ t) (p x : Pt l a c) (hp : p.d z ≤ 1)
      (hx : D.Solves t p x) : x.d z ≤ t * K := by
    apply D.compare hx (hT 0 z₀) (mul_nonneg ht hK.le)
    intro w G o hw
    rw [zero_mul, sub_zero, abs_mul, abs_of_nonneg ht]
    have h := D.F_bound p hw
    have h₁ := hweight p hp
    have h₂ := (D.b.plus p).wn
    have h₃ := energyNorm_nonneg l G
    calc
      _ ≤ t * (D.C * (D.b.plus p).weight * (D.b.plus p).weight * energyNorm l G) :=
        mul_le_mul_of_nonneg_left h ht
      _ ≤ t * (D.C * R * R * energyNorm l G) := by gcongr
      _ = _ := by unfold K; ring
  have hcontract (t : ℝ) (ht : 0 ≤ t) (ht' : t < t₀)
      (p q x y : Pt l a c) (hp : p.d z ≤ 1) (hq : q.d z ≤ 1)
      (hx : D.Solves t p x) (hy : D.Solves t q y) :
      x.d y ≤ (1 / 2 : ℝ) * p.d q := by
    have hd := p.dnn q
    apply D.compare hx hy (by positivity)
    intro w G o hw
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    have he := energyNorm_nonneg l G
    have h₁ : (D.b.plus p).weight + (D.b.plus q).weight ≤ 2 * R := by
      linarith [hweight p hp, hweight q hq]
    have h₂ : t * (D.C * (2 * R)) ≤ 1 / 2 := by
      have h₃ : D.C * R ≤ K := by
        unfold K
        exact le_mul_of_one_le_right (by positivity) hR
      have h₄ := mul_le_mul_of_nonneg_left h₃ ht
      linarith [hsmall t ht']
    calc
      _ ≤ t * (D.C * ((D.b.plus p).weight + (D.b.plus q).weight) *
          p.d q * energyNorm l G) :=
        mul_le_mul_of_nonneg_left (D.F_diff p q hw) ht
      _ ≤ t * (D.C * (2 * R) * p.d q * energyNorm l G) := by gcongr
      _ = t * (D.C * (2 * R)) * p.d q * energyNorm l G := by ring
      _ ≤ _ := by gcongr
  have hex : ∀ t : ℝ, ∃ p : Pt l a c, 0 ≤ t → t < t₀ →
      p.d z ≤ 1 ∧ D.Solves t p p ∧ p.d z ≤ t * K := by
    intro t
    by_cases ht : 0 ≤ t ∧ t < t₀
    · have hb : ∀ p, p.d z ≤ 1 → (T t p).d z ≤ 1 := by
        intro p hp
        exact (hnear t ht.1 p _ hp (hT t p)).trans (by linarith [hsmall t ht.2])
      have hc : ∀ p q, p.d z ≤ 1 → q.d z ≤ 1 →
          (T t p).d (T t q) ≤ (1 / 2 : ℝ) * p.d q :=
        fun p q hp hq => hcontract t ht.1 ht.2 p q _ _ hp hq (hT t p) (hT t q)
      obtain ⟨p, hp, hfix⟩ := Pt.fixed D.ha D.hl D.hs.1 z (T t) hb hc
      have hsol := D.solves_of_dist (hT t p) hfix
      exact ⟨p, fun _ _ => ⟨hp, hsol, hnear t ht.1 p p hp hsol⟩⟩
    · exact ⟨z, fun h₁ h₂ => (ht ⟨h₁, h₂⟩).elim⟩
  choose v hv using hex
  have hv₀ : (v 0).d z = 0 := by
    have h := (hv 0 le_rfl ht₀).2.2
    exact le_antisymm (by simpa using h) ((v 0).dnn z)
  refine ⟨t₀, ht₀, K, hK, v, ?_⟩
  intro t ht ht'
  obtain ⟨hp, hsol, hdist⟩ := hv t ht ht'
  refine ⟨hsol, ?_, ?_⟩
  · have h := (v t).tri z (v 0)
    rw [z.dsymm, hv₀, add_zero] at h
    exact h.trans hdist
  · intro q hq hqsol
    have hq' : q.d z ≤ 1 := by
      have h := q.tri (v 0) z
      rw [hv₀] at h
      linarith
    have h := hcontract t ht ht' q (v t) q (v t) hq' hp hqsol hsol
    linarith [q.dnn (v t)]

private theorem Data.weak_iff (D : Data l a c) {μ ρ : ℝ} (hμ : 0 < μ)
    (p : Pt l a c) :
    (∀ w G o, MidField l a c w G o →
      dissipB μ D.S.fluid (fun x => SlabArrangement.shearGrad D.b.r + (D.b.plus p).G x) G =
        ∫ x in D.S.fluid, ⟪(-ρ) • mulV
          (SlabArrangement.shearGrad D.b.r + (D.b.plus p).G x)
          (midRel D.b.r l (D.b.plus p).w x), w x⟫) ↔
      D.Solves (ρ / (2 * μ)) p p := by
  have he (w : E3 → E3) (G : E3 → M3) (o : E3) (hw : MidField l a c w G o) :
      dissipB μ D.S.fluid (fun x => SlabArrangement.shearGrad D.b.r + (D.b.plus p).G x) G =
        2 * μ * (midE l D.b.grad G + midE l p.G G) := by
    have hgrad : (fun x => SlabArrangement.shearGrad D.b.r + (D.b.plus p).G x) =
        (fun x => D.b.grad x + p.G x) := by
      funext x
      exact (add_assoc _ _ _).symm
    rw [hgrad, fluid_pair D.hs D.ha μ _ hw,
      energy_add (D.b.grad_l2 D.lp) p.good.slab.l2_G hw.slab.l2_G]
  have hf (w : E3 → E3) :
      (∫ x in D.S.fluid, ⟪(-ρ) • mulV
        (SlabArrangement.shearGrad D.b.r + (D.b.plus p).G x)
        (midRel D.b.r l (D.b.plus p).w x), w x⟫) =
        -ρ * D.F p w := by
    change (∫ x in D.S.fluid, ⟪(-ρ) • mulV ((D.b.plus p).grad x)
      (midRel (D.b.plus p).r l (D.b.plus p).w x), w x⟫) = _
    simp_rw [Mode.rel, real_inner_smul_left]
    exact integral_const_mul _ _
  constructor
  · intro h w G o hw
    have h' := h w G o hw
    rw [he w G o hw, hf] at h'
    field_simp
    linarith
  · intro h w G o hw
    rw [he w G o hw, hf, h w G o hw]
    field_simp
    <;> ring

private theorem Data.restore (D : Data l a c) {μ ρ : ℝ} (hμ : 0 < μ)
    (p : Pt l a c) (h : D.Solves (ρ / (2 * μ)) p p) :
    MidSol D.S a c μ D.b.r ρ (D.b.plus p).w (D.b.plus p).G p.o := by
  refine ⟨⟨(D.b.plus p).slab, (D.b.plus p).div, ?_⟩, ?_, (D.weak_iff hμ p).2 h⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [D.hs.2, D.hs.center_eq D.ha]
    filter_upwards [p.good.rot, ae_restrict_mem measurableSet_closedBall] with x hx hx'
    have hb := D.ball x (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx')
    change (D.b.r * x 1) • basisVec 0 + (D.b.w x + p.w x) =
      (D.b.r * l / 2) • basisVec 0 + cross3 p.o (x - c)
    rw [hb, hx, neg_smul]
    module
  · filter_upwards [p.good.odd] with r hr
    change D.b.w (c - r) + p.w (c - r) = -(D.b.w (c + r) + p.w (c + r))
    rw [D.odd, hr]
    abel

private theorem Data.remove (D : Data l a c) {μ ρ : ℝ} (hμ : 0 < μ)
    {v : E3 → E3} {G : E3 → M3} {o : E3} (h : MidSol D.S a c μ D.b.r ρ v G o) :
    ∃ p : Pt l a c, (D.b.plus p).w = v ∧ (D.b.plus p).G = G ∧
      D.Solves (ρ / (2 * μ)) p p := by
  have hm : MidField l a c (fun x => v x - D.b.w x) (fun x => G x - D.b.G x) o := by
    refine ⟨slab_sub h.field.1 D.b.slab, div_sub h.field.2.1 D.b.div, ?_, ?_⟩
    · filter_upwards [h.odd] with r hr
      rw [hr, D.odd]
      abel
    · have hr := h.field.2.2 0
      rw [D.hs.2, D.hs.center_eq D.ha] at hr
      filter_upwards [hr, ae_restrict_mem measurableSet_closedBall] with x hx hx'
      have hb := D.ball x (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx')
      rw [hb]
      have hv : v x = (D.b.r * l / 2) • basisVec 0 + cross3 o (x - c) -
          (D.b.r * x 1) • basisVec 0 := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hx
      rw [hv, neg_smul]
      module
  let p : Pt l a c :=
    ⟨fun x => v x - D.b.w x, fun x => G x - D.b.G x, o, hm⟩
  have hv : (D.b.plus p).w = v := by
    funext x
    exact add_sub_cancel _ _
  have hg : (D.b.plus p).G = G := by
    funext x
    exact add_sub_cancel _ _
  refine ⟨p, hv, hg, (D.weak_iff hμ p).1 ?_⟩
  rw [hv, hg]
  exact h.weak

private theorem Data.dissip_eq (D : Data l a c) (μ : ℝ) (p q : Pt l a c) :
    dissip μ D.S.fluid (fun x => (D.b.plus p).G x - (D.b.plus q).G x) =
      2 * μ * p.d q ^ 2 := by
  have he : (fun x => (D.b.plus p).G x - (D.b.plus q).G x) =
      (fun x => p.G x - q.G x) := by
    funext x
    exact add_sub_add_left_eq_sub _ _ _
  rw [he]
  exact fluid_diff D.hs D.ha _ _ _

private theorem Data.grad_eq (D : Data l a c) (p q : Pt l a c) :
    (∫ x in slabCell l l l,
      frob ((D.b.plus p).G x - (D.b.plus q).G x)
        ((D.b.plus p).G x - (D.b.plus q).G x)) = 2 * p.d q ^ 2 := by
  have he (x : E3) : (D.b.plus p).G x - (D.b.plus q).G x = (p.diff q).G x :=
    add_sub_add_left_eq_sub _ _ _
  simp_rw [he]
  rw [slab_korn D.lp D.lp D.lp (p.diff q).good.slab (p.diff q).good.div, Pt.dsq]
  rfl

private theorem Data.zero_pt (D : Data l a c) : Nonempty (Pt l a c) := by
  have hs : IsSlabField l l l (fun _ => 0) (fun _ => 0) := by
    simpa using D.b.slab.smul (0 : ℝ)
  have hm : MidField l a c (fun _ => 0) (fun _ => 0) 0 := by
    refine ⟨hs, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => by simp
    · exact Filter.Eventually.of_forall fun _ => by simp
    · apply Filter.Eventually.of_forall
      intro x
      ext i
      fin_cases i <;> simp [cross3]
  exact ⟨⟨_, _, _, hm⟩⟩

private theorem Data.result (D : Data l a c) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ρ₀ > 0, ∃ (ut : ℝ → E3 → E3) (Gt : ℝ → E3 → M3) (om : ℝ → E3),
      (∀ ρ, 0 ≤ ρ → ρ < ρ₀ → MidSol D.S a c μ D.b.r ρ (ut ρ) (Gt ρ) (om ρ)) ∧
      (∃ δ > 0, ∀ ρ, 0 ≤ ρ → ρ < ρ₀ → ∀ vt Gv ov, MidSol D.S a c μ D.b.r ρ vt Gv ov →
        dissip μ D.S.fluid (fun x => Gv x - Gt 0 x) < δ → vt =ᵐ[volume] ut ρ) ∧
      ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ, 0 ≤ ρ → ρ < ρ₁ →
        ∫ x in slabCell l l l, frob (Gt ρ x - Gt 0 x) (Gt ρ x - Gt 0 x) ≤ ε := by
  obtain ⟨z⟩ := D.zero_pt
  obtain ⟨t₀, ht₀, K, hK, v, hv⟩ := D.branch z
  let t : ℝ → ℝ := fun ρ => ρ / (2 * μ)
  let p : ℝ → Pt l a c := fun ρ => v (t ρ)
  let ρ₀ := t₀ * (2 * μ)
  have hρ₀ : 0 < ρ₀ := by unfold ρ₀; positivity
  have hden : 0 < 2 * μ := by positivity
  have ht (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < ρ₀) :
      0 ≤ t ρ ∧ t ρ < t₀ :=
    ⟨div_nonneg hρ hden.le, (div_lt_iff₀ hden).2 hρ'⟩
  have hp₀ : p 0 = v 0 := by simp [p, t]
  refine ⟨ρ₀, hρ₀, fun ρ => (D.b.plus (p ρ)).w,
    fun ρ => (D.b.plus (p ρ)).G, fun ρ => (p ρ).o, ?_, ?_, ?_⟩
  · intro ρ hρ hρ'
    obtain ⟨ht₁, ht₂⟩ := ht ρ hρ hρ'
    exact D.restore hμ (p ρ) (hv (t ρ) ht₁ ht₂).1
  · refine ⟨2 * μ, hden, ?_⟩
    intro ρ hρ hρ' vt Gv ov hs hd
    obtain ⟨q, hqv, hqG, hqs⟩ := D.remove hμ hs
    rw [← hqG, D.dissip_eq, hp₀] at hd
    have hd' : q.d (v 0) ^ 2 < 1 := by
      exact (mul_lt_mul_iff_right₀ hden).mp (by simpa using hd)
    have hq : q.d (v 0) < 1 := by nlinarith [q.dnn (v 0)]
    obtain ⟨ht₁, ht₂⟩ := ht ρ hρ hρ'
    have he : q.d (p ρ) = 0 := (hv (t ρ) ht₁ ht₂).2.2 q hq hqs
    have hw := Pt.ae_eq D.lp q (p ρ) he
    rw [← hqv]
    filter_upwards [hw] with x hx
    change D.b.w x + q.w x = D.b.w x + (p ρ).w x
    rw [hx]
  · intro ε hε
    let η := Real.sqrt (ε / 2)
    have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
    refine ⟨min ρ₀ (η / K * (2 * μ)), lt_min hρ₀ (by positivity), ?_⟩
    intro ρ hρ hρ'
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hρ'
    obtain ⟨ht₁, ht₂⟩ := ht ρ hρ h₁
    have hd : (p ρ).d (v 0) ≤ t ρ * K := (hv (t ρ) ht₁ ht₂).2.1
    have hsmall : t ρ * K < η :=
      (lt_div_iff₀ hK).mp ((div_lt_iff₀ hden).2 h₂)
    rw [D.grad_eq, hp₀]
    have hs := pow_le_pow_left₀ ((p ρ).dnn (v 0)) (hd.trans hsmall.le) 2
    have he : η ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
    linarith

end MidBranchAux

open MidBranchAux

/-- For small densities there is a steady flow, it is the only one near the Stokes flow, and it tends to the
Stokes flow in the energy norm. -/
theorem mid_branch {S : SlabArrangement l l l 1} (hS : IsMidplane S a c) (ha : 0 < a) (hl : 4 * a < l)
    {μ γ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) :
    ∃ ρ₀ > 0, ∃ (ut : ℝ → E3 → E3) (Gt : ℝ → E3 → M3) (om : ℝ → E3),
      (∀ ρ, 0 ≤ ρ → ρ < ρ₀ → MidSol S a c μ γ ρ (ut ρ) (Gt ρ) (om ρ)) ∧
      (∃ δ > 0, ∀ ρ, 0 ≤ ρ → ρ < ρ₀ → ∀ vt Gv ov, MidSol S a c μ γ ρ vt Gv ov →
        dissip μ S.fluid (fun x => Gv x - Gt 0 x) < δ → vt =ᵐ[volume] ut ρ) ∧
      ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ, 0 ≤ ρ → ρ < ρ₁ →
        ∫ x in slabCell l l l, frob (Gt ρ x - Gt 0 x) (Gt ρ x - Gt 0 x) ≤ ε := by
  obtain ⟨u, U, hu, hd, ho, hb, _⟩ := exists_midLift ha hl hS.1 γ
  have hl' : 0 < l := by linarith
  obtain ⟨C, hC, hbound⟩ := convection_bound (a := a) (c := c) hl' S
  let D : Data l a c :=
    { S := S
      hs := hS
      ha := ha
      hl := hl
      b := ⟨γ, u, U, hu, hd⟩
      odd := ho
      ball := hb
      C := C
      pos := hC
      bound := hbound }
  exact D.result hμ

end SuspensionViscosity
