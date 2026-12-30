-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MidBranch
public import SuspensionViscosity.Proofs.MidCut

/-!
# The Stokes flow in the cell is close to that of an isolated sphere
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {a l γ μ : ℝ} {c : E3}

private abbrev MCIndex := Fin 2 → ℤ

private def mcCenter (l : ℝ) (c : E3) (m : MCIndex) : E3 :=
  c + slabShift l l m

private def mcPeriod {X : Type*} [NormedAddCommGroup X]
    (l : ℝ) (c : E3) (f : E3 → X) (x : E3) : X :=
  ∑' m : MCIndex, f (x - mcCenter l c m)

private theorem mc_coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem mc_shift_zero (l : ℝ) : slabShift l l 0 = 0 := by
  simp [slabShift]

private theorem mc_shift_add (l : ℝ) (m n : MCIndex) :
    slabShift l l (m + n) = slabShift l l m + slabShift l l n := by
  simp only [slabShift, Pi.add_apply, Int.cast_add, add_mul, add_smul]
  abel

private theorem mc_shift_neg (l : ℝ) (m : MCIndex) :
    slabShift l l (-m) = -slabShift l l m := by
  simp only [slabShift, Pi.neg_apply, Int.cast_neg, neg_mul, neg_smul]
  abel

private theorem mc_shift_coord (l : ℝ) (m : MCIndex) :
    slabShift l l m 0 = (m 0 : ℝ) * l ∧
    slabShift l l m 1 = 0 ∧
    slabShift l l m 2 = (m 1 : ℝ) * l := by
  norm_num [slabShift, basisVec]

private theorem mc_int_zero (hl : 0 < l) (n : ℤ)
    (h : |(n : ℝ) * l| < l) : n = 0 := by
  have h' := abs_lt.mp h
  have hn : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
    constructor
    · apply (mul_lt_mul_iff_left₀ hl).mp
      linarith
    · apply (mul_lt_mul_iff_left₀ hl).mp
      linarith
  have h₁ : (-1 : ℤ) < n := by exact_mod_cast hn.1
  have h₂ : n < (1 : ℤ) := by exact_mod_cast hn.2
  omega

private theorem mc_shift_small (hl : 0 < l) (m : MCIndex)
    (h : ‖slabShift l l m‖ < l) : m = 0 := by
  have h₀ := lt_of_le_of_lt (mc_coord_le (slabShift l l m) 0) h
  have h₂ := lt_of_le_of_lt (mc_coord_le (slabShift l l m) 2) h
  rw [(mc_shift_coord l m).1] at h₀
  rw [(mc_shift_coord l m).2.2] at h₂
  funext i
  fin_cases i
  · exact mc_int_zero hl _ h₀
  · exact mc_int_zero hl _ h₂

private theorem mc_unique (hl : 0 < l) {x : E3} {m n : MCIndex}
    (hm : ‖x - mcCenter l c m‖ < l / 3)
    (hn : ‖x - mcCenter l c n‖ < l / 3) : m = n := by
  have he : x - mcCenter l c n - (x - mcCenter l c m) =
      slabShift l l (m - n) := by
    rw [sub_eq_add_neg m n, mc_shift_add, mc_shift_neg]
    unfold mcCenter
    abel
  have h := norm_sub_le (x - mcCenter l c n) (x - mcCenter l c m)
  rw [he] at h
  exact sub_eq_zero.mp (mc_shift_small hl (m - n) (by linarith))

private theorem mc_single {X : Type*} [NormedAddCommGroup X]
    {f : E3 → X} (hl : 0 < l)
    (hf : ∀ x, l / 3 ≤ ‖x‖ → f x = 0)
    {x : E3} {m : MCIndex} (hm : ‖x - mcCenter l c m‖ < l / 3) :
    mcPeriod l c f x = f (x - mcCenter l c m) := by
  unfold mcPeriod
  apply tsum_eq_single m
  intro n hn
  apply hf
  exact le_of_not_gt fun h => hn (mc_unique hl h hm)

private theorem mc_off {X : Type*} [NormedAddCommGroup X]
    {f : E3 → X} (hf : ∀ x, l / 3 ≤ ‖x‖ → f x = 0)
    {x : E3} (hx : ∀ m, l / 3 ≤ ‖x - mcCenter l c m‖) :
    mcPeriod l c f x = 0 := by
  have h : (fun m => f (x - mcCenter l c m)) = fun _ => (0 : X) := by
    funext m
    exact hf _ (hx m)
  unfold mcPeriod
  rw [h]
  simp

private theorem mc_near {X : Type*} [NormedAddCommGroup X]
    {f : E3 → X} (hl : 0 < l)
    (hf : ∀ x, l / 3 ≤ ‖x‖ → f x = 0)
    {x : E3} (hx : ‖x - c‖ < l / 3) :
    mcPeriod l c f x = f (x - c) := by
  have he : mcCenter l c 0 = c := by simp [mcCenter, mc_shift_zero]
  have h : ‖x - mcCenter l c 0‖ < l / 3 := by rwa [he]
  rw [mc_single hl hf h, he]

private theorem mc_per {X : Type*} [NormedAddCommGroup X]
    (f : E3 → X) (n : MCIndex) (x : E3) :
    mcPeriod l c f (x + slabShift l l n) = mcPeriod l c f x := by
  unfold mcPeriod
  rw [← (Equiv.addRight n).tsum_eq
    (fun m => f (x + slabShift l l n - mcCenter l c m))]
  apply tsum_congr
  intro m
  change f (x + slabShift l l n - mcCenter l c (m + n)) =
    f (x - mcCenter l c m)
  simp only [mcCenter, mc_shift_add]
  congr 1
  abel

private theorem mc_odd {f : E3 → E3} (hf : ∀ x, f (-x) = -f x)
    (r : E3) : mcPeriod l c f (c - r) = -mcPeriod l c f (c + r) := by
  unfold mcPeriod
  rw [← (Equiv.neg MCIndex).tsum_eq (fun m => f (c - r - mcCenter l c m))]
  rw [← tsum_neg]
  apply tsum_congr
  intro m
  change f (c - r - mcCenter l c (-m)) = -f (c + r - mcCenter l c m)
  rw [← hf]
  simp only [mcCenter, mc_shift_neg]
  congr 1
  abel

private theorem mc_zero_off {f : E3 → E3} (hl : 0 < l) (hc : c 1 = l / 2)
    (hf : ∀ x, l / 3 ≤ ‖x‖ → f x = 0)
    (x : E3) (hx : x 1 ≤ 0 ∨ l ≤ x 1) : mcPeriod l c f x = 0 := by
  apply mc_off hf
  intro m
  apply le_trans _ (mc_coord_le _ 1)
  simp only [mcCenter, PiLp.sub_apply, PiLp.add_apply, (mc_shift_coord l m).2.1,
    hc, add_zero]
  rcases hx with hx | hx
  · linarith [neg_le_abs (x 1 - l / 2)]
  · linarith [le_abs_self (x 1 - l / 2)]

private theorem mc_finite (hl : 0 < l) (c : E3) (R : ℝ) :
    ∃ F : Finset MCIndex, ∀ x : E3, (∀ i, |x i| ≤ R) →
      ∀ m : MCIndex, ‖x - mcCenter l c m‖ < l / 3 → m ∈ F := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + ‖c‖ + l) / l)
  have hN' : R + ‖c‖ + l < (N : ℝ) * l := (div_lt_iff₀ hl).mp hN
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨(I ×ˢ I).image (fun p : ℤ × ℤ => ![p.1, p.2]), ?_⟩
  intro x hx m hm
  have hb (i : Fin 3) (n : ℤ) (he : slabShift l l m i = (n : ℝ) * l) :
      n ∈ I := by
    have h₁ := lt_of_le_of_lt (mc_coord_le (x - mcCenter l c m) i) hm
    simp only [mcCenter, PiLp.sub_apply, PiLp.add_apply, he] at h₁
    have h₂ := abs_le.mp (hx i)
    have h₃ := abs_le.mp (mc_coord_le c i)
    have h₄ := abs_lt.mp h₁
    have hlow : -(N : ℝ) ≤ (n : ℝ) := by
      apply (mul_le_mul_iff_left₀ hl).mp
      linarith
    have hhigh : (n : ℝ) ≤ (N : ℝ) := by
      apply (mul_le_mul_iff_left₀ hl).mp
      linarith
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast hlow
    · exact_mod_cast hhigh
  apply Finset.mem_image.mpr
  refine ⟨(m 0, m 1), Finset.mem_product.mpr
    ⟨hb 0 _ (mc_shift_coord l m).1, hb 2 _ (mc_shift_coord l m).2.2⟩, ?_⟩
  funext i
  fin_cases i <;> rfl

private theorem mc_cell_bound (hl : 0 < l) {x : E3} (hx : x ∈ slabCell l l l) :
    ∀ i, |x i| ≤ l := by
  rcases hx with ⟨⟨hx₀, hx₀'⟩, ⟨hx₁, hx₁'⟩, hx₂, hx₂'⟩
  intro i
  fin_cases i
  · exact (abs_of_nonneg hx₀).le.trans hx₀'.le
  · exact (abs_of_nonneg hx₁.le).le.trans hx₁'.le
  · exact (abs_of_nonneg hx₂).le.trans hx₂'.le

private theorem mc_sum {X : Type*} [NormedAddCommGroup X]
    {f : E3 → X} (hf : ∀ x, l / 3 ≤ ‖x‖ → f x = 0)
    {x : E3} {F : Finset MCIndex}
    (hF : ∀ m, ‖x - mcCenter l c m‖ < l / 3 → m ∈ F) :
    mcPeriod l c f x = ∑ m ∈ F, f (x - mcCenter l c m) := by
  apply tsum_eq_sum
  intro m hm
  exact hf _ (le_of_not_gt fun h => hm (hF m h))

private theorem mc_mp (v : E3) :
    MeasurePreserving (fun x : E3 => x + v) volume volume := by
  exact measurePreserving_add_right volume v

private theorem mc_translate {u : E3 → E3} {G : E3 → M3}
    (hu : IsWeakGrad u G) (v : E3) :
    IsWeakGrad (fun x => u (x + v)) (fun x => G (x + v)) := by
  have hloc (f : E3 → ℝ) (hf : LocallyIntegrable f volume) :
      LocallyIntegrable (fun x => f (x + v)) volume := by
    intro x
    let K := Metric.closedBall (x + v) 1
    have hK : MeasurableSet K := measurableSet_closedBall
    refine ⟨(fun y : E3 => y + v) ⁻¹' K, ?_, ?_⟩
    · exact (continuous_id.add continuous_const).continuousAt
        (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
    · have hfK : MemLp f 1 (volume.restrict K) :=
        memLp_one_iff_integrable.mpr
          (hf.integrableOn_isCompact (isCompact_closedBall (x + v) 1))
      exact memLp_one_iff_integrable.mp
        (hfK.comp_measurePreserving ((mc_mp v).restrict_preimage hK))
  refine ⟨fun i => hloc _ (hu.locInt_u i), fun i j => hloc _ (hu.locInt_G i j), ?_⟩
  intro φ hφ hφc i j
  have hψ : ContDiff ℝ ∞ (fun x : E3 => φ (0 - (v - x))) :=
    hφ.comp (contDiff_const.sub (contDiff_const.sub contDiff_id))
  have hψc : HasCompactSupport (fun x : E3 => φ (0 - (v - x))) :=
    hasCompactSupport_reflect (hasCompactSupport_reflect hφc 0) v
  have hp := hu.parts _ hψ hψc i j
  have ht (f : E3 → ℝ) : (∫ x, f x) = ∫ x, f (x + v) :=
    (integral_add_right_eq_self f v).symm
  rw [ht, ht (fun x => G x i j * φ (0 - (v - x)))] at hp
  have hφ' : ContDiff ℝ ∞ (fun t : E3 => φ (0 - t)) :=
    hφ.comp (contDiff_const.sub contDiff_id)
  have he (x : E3) : 0 - (v - (x + v)) = x := by abel
  simpa only [fderiv_reflect hφ', fderiv_reflect hφ, neg_neg, he] using hp

private theorem mc_trim {z : E3 → E3} {Z : E3 → M3}
    (hz : IsWeakGrad z Z) (hzero : ∀ x, l / 3 ≤ ‖x‖ → z x = 0) :
    Z =ᵐ[volume] (Metric.ball (0 : E3) (l / 3)).indicator Z := by
  let U : Set E3 := {x | l / 3 < ‖x‖}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_norm
  have haff : ∀ᵐ x ∂(volume.restrict U), z x = (0 : E3) + mulV 0 x := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [hzero x (le_of_lt hx)]
    ext i
    simp [mulV]
  have hG := (ae_restrict_iff' ho.measurableSet).mp
    (hz.eq_of_affine_on ho 0 0 haff)
  have hs : ∀ᵐ x : E3, x ∉ Metric.sphere (0 : E3) (l / 3) := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using
      Measure.addHaar_sphere (volume : Measure E3) (0 : E3) (l / 3)
  filter_upwards [hG, hs] with x hx hxs
  by_cases hb : x ∈ Metric.ball (0 : E3) (l / 3)
  · rw [Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem hb]
    apply hx
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hb
    simp only [Metric.mem_sphere, dist_zero_right] at hxs
    exact lt_of_le_of_ne hb (Ne.symm hxs)

private theorem mc_weak_congr {z : E3 → E3} {Z P : E3 → M3}
    (hz : IsWeakGrad z Z) (he : Z =ᵐ[volume] P) : IsWeakGrad z P := by
  refine ⟨hz.locInt_u, ?_, ?_⟩
  · intro i j
    apply (hz.locInt_G i j).congr
    filter_upwards [he] with x hx
    rw [hx]
  · intro φ hφ hc i j
    rw [hz.parts φ hφ hc i j]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]

private theorem mc_weak_sum {z : E3 → E3} {Z : E3 → M3}
    (hz : IsWeakGrad z Z) (l : ℝ) (c : E3) (F : Finset MCIndex) :
    IsWeakGrad (fun x => ∑ m ∈ F, z (x - mcCenter l c m))
      (fun x => ∑ m ∈ F, Z (x - mcCenter l c m)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using hz.smul 0
  | @insert m F hm ih =>
    have h := (mc_translate hz (-mcCenter l c m)).add ih
    simpa only [Finset.sum_insert hm, sub_eq_add_neg] using h

private theorem mc_weak_period {z : E3 → E3} {Z : E3 → M3}
    (hl : 0 < l) (hz : IsWeakGrad z Z)
    (hs : ∀ x, l / 3 ≤ ‖x‖ → z x = 0)
    (hS : ∀ x, l / 3 ≤ ‖x‖ → Z x = 0) :
    IsWeakGrad (mcPeriod l c z) (mcPeriod l c Z) := by
  have hlocal (K : Set E3) (hK : IsCompact K) :
      ∃ u G, IsWeakGrad u G ∧ EqOn (mcPeriod l c z) u K ∧
        EqOn (mcPeriod l c Z) G K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
    obtain ⟨F, hF⟩ := mc_finite hl c R
    refine ⟨_, _, mc_weak_sum hz l c F, ?_, ?_⟩
    · intro x hx
      have hxr := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at hxr
      exact mc_sum hs (hF x fun i => (mc_coord_le x i).trans hxr)
    · intro x hx
      have hxr := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at hxr
      exact mc_sum hS (hF x fun i => (mc_coord_le x i).trans hxr)
  constructor
  · intro i x
    obtain ⟨u, G, hu, he, _⟩ := hlocal _ (isCompact_closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds _ (by norm_num), ?_⟩
    apply ((hu.locInt_u i).integrableOn_isCompact (isCompact_closedBall x 1)).congr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [he hy]
  · intro i j x
    obtain ⟨u, G, hu, _, he⟩ := hlocal _ (isCompact_closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds _ (by norm_num), ?_⟩
    apply ((hu.locInt_G i j).integrableOn_isCompact (isCompact_closedBall x 1)).congr
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [he hy]
  · intro φ hφ hφc i j
    let ψ := fun x => fderiv ℝ φ x (basisVec j)
    have hψ : HasCompactSupport ψ := hasCompactSupport_dirDeriv hφc _
    obtain ⟨u, G, hu, he, hE⟩ :=
      hlocal (tsupport φ ∪ tsupport ψ)
        ((show IsCompact (tsupport φ) from hφc).union hψ)
    have h₁ : (fun x => mcPeriod l c z x i * ψ x) = fun x => u x i * ψ x := by
      funext x
      by_cases hx : ψ x = 0
      · simp [hx]
      · rw [he (show x ∈ tsupport φ ∪ tsupport ψ from
          Or.inr (subset_tsupport ψ hx))]
    have h₂ : (fun x => mcPeriod l c Z x i j * φ x) = fun x => G x i j * φ x := by
      funext x
      by_cases hx : φ x = 0
      · simp [hx]
      · rw [hE (show x ∈ tsupport φ ∪ tsupport ψ from
          Or.inl (subset_tsupport φ hx))]
    change (∫ x, mcPeriod l c z x i * ψ x) =
      -∫ x, mcPeriod l c Z x i j * φ x
    rw [h₁, h₂]
    exact hu.parts φ hφ hφc i j

private theorem mc_sol_period {Z : E3 → M3} (hl : 0 < l)
    (hZ : IsSolenoidal Z) (hs : ∀ x, l / 3 ≤ ‖x‖ → Z x = 0) :
    IsSolenoidal (mcPeriod l c Z) := by
  have hall : ∀ᵐ x, ∀ m : MCIndex, (Z (x - mcCenter l c m)).trace = 0 := by
    rw [ae_all_iff]
    intro m
    simp only [sub_eq_add_neg]
    exact (mc_mp (-mcCenter l c m)).quasiMeasurePreserving.ae hZ
  filter_upwards [hall] with x hx
  by_cases h : ∃ m, ‖x - mcCenter l c m‖ < l / 3
  · obtain ⟨m, hm⟩ := h
    rw [mc_single hl hs hm]
    exact hx m
  · rw [mc_off hs (fun m => le_of_not_gt fun hm => h ⟨m, hm⟩)]
    simp

private theorem mc_memLp_congr {ν : Measure E3} {f g : E3 → ℝ}
    (hf : MemLp f 2 ν) (he : f =ᵐ[ν] g) : MemLp g 2 ν :=
  (memLp_congr_ae he).mp hf

private theorem mc_l2_sum {ι : Type*} {ν : Measure E3}
    (F : Finset ι) (f : ι → E3 → ℝ) (hf : ∀ i, MemLp (f i) 2 ν) :
    MemLp (fun x => ∑ i ∈ F, f i x) 2 ν := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private theorem mc_l2_period {X : Type*} [NormedAddCommGroup X]
    {f : E3 → X} (hl : 0 < l) (hf : ∀ x, l / 3 ≤ ‖x‖ → f x = 0)
    (p : X → ℝ) (hp : p 0 = 0) (h₂ : MemLp (fun x => p (f x)) 2 volume) :
    MemLp (fun x => p (mcPeriod l c f x)) 2 (volume.restrict (slabCell l l l)) := by
  let g := fun x => p (f x)
  have hg (x : E3) (hx : l / 3 ≤ ‖x‖) : g x = 0 := by
    simp only [g, hf x hx, hp]
  obtain ⟨F, hF⟩ := mc_finite hl c l
  have hsum := mc_l2_sum (ν := volume.restrict (slabCell l l l)) F
    (fun m x => g (x - mcCenter l c m)) (by
      intro m
      simp only [g, sub_eq_add_neg]
      exact (h₂.comp_measurePreserving (mc_mp (-mcCenter l c m))).restrict
        (s := slabCell l l l))
  apply mc_memLp_congr hsum
  filter_upwards [ae_restrict_mem (vol_slabCell hl hl hl).2.1] with x hx
  rw [← mc_sum hg (hF x (mc_cell_bound hl hx))]
  by_cases h : ∃ m, ‖x - mcCenter l c m‖ < l / 3
  · obtain ⟨m, hm⟩ := h
    rw [mc_single hl hg hm, mc_single hl hf hm]
  · have ho : ∀ m, l / 3 ≤ ‖x - mcCenter l c m‖ :=
      fun m => le_of_not_gt fun hm => h ⟨m, hm⟩
    rw [mc_off hg ho, mc_off hf ho, hp]

private theorem mc_slab {z : E3 → E3} {Z : E3 → M3}
    (hl : 0 < l) (hc : c 1 = l / 2) (hz : IsWeakGrad z Z)
    (hzcont : Continuous z) (hZ₂ : ∀ i j, MemLp (fun x => Z x i j) 2 volume)
    (hs : ∀ x, l / 3 ≤ ‖x‖ → z x = 0)
    (hS : ∀ x, l / 3 ≤ ‖x‖ → Z x = 0) :
    IsSlabField l l l (mcPeriod l c z) (mcPeriod l c Z) := by
  refine ⟨mc_weak_period hl hz hs hS, mc_per z, mc_per Z,
    Eventually.of_forall (mc_zero_off hl hc hs), ?_, ?_⟩
  · intro i
    apply mc_l2_period hl hs (fun v => v i) (by simp)
    have hci : Continuous (fun x => z x i) := by fun_prop
    have hki : HasCompactSupport (fun x => z x i) := by
      apply (isCompact_closedBall (0 : E3) (l / 3)).of_isClosed_subset
        isClosed_closure
      apply closure_minimal _ (isCompact_closedBall (0 : E3) (l / 3)).isClosed
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hn
      exact hx (by simp [hs x hn.le])
    exact hci.memLp_of_hasCompactSupport hki
  · intro i j
    exact mc_l2_period hl hS (fun A : M3 => A i j) (by simp) (hZ₂ i j)

private theorem mc_floor (hl : 0 < l) (x : ℝ) :
    ∃! n : ℤ, 0 ≤ x + (n : ℝ) * l ∧ x + (n : ℝ) * l < l := by
  have he (n : ℤ) : (0 ≤ x + (n : ℝ) * l ∧ x + (n : ℝ) * l < l) ↔
      ⌊x / l⌋ = -n := by
    rw [Int.floor_eq_iff]
    push_cast
    rw [le_div_iff₀ hl, div_lt_iff₀ hl]
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      constructor <;> linarith
  refine ⟨-⌊x / l⌋, (he _).mpr (by simp), ?_⟩
  intro n hn
  have := (he n).mp hn
  omega

private theorem mc_cover (hl : 0 < l) (hc : c 1 = l / 2)
    {y : E3} (hy : ‖y‖ < l / 3) :
    ∃! m : MCIndex, y + mcCenter l c m ∈ slabCell l l l := by
  obtain ⟨p, hp, hp'⟩ := mc_floor hl (y 0 + c 0)
  obtain ⟨q, hq, hq'⟩ := mc_floor hl (y 2 + c 2)
  have hy₁ := abs_lt.mp (lt_of_le_of_lt (mc_coord_le y 1) hy)
  have he (m : MCIndex) :
      y + mcCenter l c m ∈ slabCell l l l ↔
        (0 ≤ y 0 + c 0 + (m 0 : ℝ) * l ∧ y 0 + c 0 + (m 0 : ℝ) * l < l) ∧
        (0 ≤ y 2 + c 2 + (m 1 : ℝ) * l ∧ y 2 + c 2 + (m 1 : ℝ) * l < l) := by
    simp only [slabCell, Set.mem_setOf_eq, mcCenter, PiLp.add_apply,
      (mc_shift_coord l m).1, (mc_shift_coord l m).2.1, (mc_shift_coord l m).2.2,
      hc, add_zero, ← add_assoc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, ⟨by linarith, by linarith⟩, h.2⟩
  refine ⟨![p, q], (he _).mpr ⟨hp, hq⟩, ?_⟩
  intro m hm
  obtain ⟨h₀, h₂⟩ := (he m).mp hm
  funext i
  fin_cases i
  · exact hp' _ h₀
  · exact hq' _ h₂

private theorem mc_fold (hl : 0 < l) (hc : c 1 = l / 2)
    {F : Finset MCIndex}
    (hF : ∀ x : E3, (∀ i, |x i| ≤ l) →
      ∀ m : MCIndex, ‖x - mcCenter l c m‖ < l / 3 → m ∈ F)
    (f : E3 → ℝ) {y : E3} (hy : ‖y‖ < l / 3) :
    (∑ m ∈ F, (slabCell l l l).indicator
      (fun x => f (x - mcCenter l c m)) (y + mcCenter l c m)) = f y := by
  obtain ⟨m, hm, hm'⟩ := mc_cover hl hc hy
  have hmF := hF _ (mc_cell_bound hl hm) m (by simpa using hy)
  rw [Finset.sum_eq_single_of_mem m hmF]
  · rw [Set.indicator_of_mem hm, add_sub_cancel_right]
  · intro n _ hn
    exact Set.indicator_of_notMem (fun h => hn (hm' n h)) _

private theorem mc_unfold (hl : 0 < l) (hc : c 1 = l / 2)
    (f : E3 → ℝ) (hs : ∀ y, l / 3 ≤ ‖y‖ → f y = 0)
    (hi : ∀ m, IntegrableOn (fun x => f (x - mcCenter l c m))
      (slabCell l l l) volume) :
    (∫ x in slabCell l l l, mcPeriod l c f x) =
      ∫ y in Metric.ball (0 : E3) (l / 3), f y := by
  classical
  obtain ⟨F, hF⟩ := mc_finite hl c l
  let A := slabCell l l l
  let B := Metric.ball (0 : E3) (l / 3)
  let g := fun (m : MCIndex) (x : E3) => f (x - mcCenter l c m)
  let k := fun (m : MCIndex) (y : E3) =>
    A.indicator (g m) (y + mcCenter l c m)
  have hA : MeasurableSet A := (vol_slabCell hl hl hl).2.1
  have hB : MeasurableSet B := measurableSet_ball
  have hk (m : MCIndex) : Integrable (k m) volume := by
    have h₁ : MemLp (g m) 1 (volume.restrict A) :=
      memLp_one_iff_integrable.mpr (hi m)
    have h₂ : MemLp (A.indicator (g m)) 1 volume :=
      (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr h₁
    exact memLp_one_iff_integrable.mp
      (h₂.comp_measurePreserving (mc_mp (mcCenter l c m)))
  have he : (fun y => ∑ m ∈ F, k m y) = B.indicator f := by
    funext y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact mc_fold hl hc hF f (by simpa [B] using hy)
    · rw [Set.indicator_of_notMem hy]
      have hy' : l / 3 ≤ ‖y‖ := by simpa [B] using hy
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : y + mcCenter l c m ∈ A
      · simp only [k, g, Set.indicator_of_mem hm, add_sub_cancel_right, hs y hy']
      · exact Set.indicator_of_notMem hm _
  calc
    (∫ x in slabCell l l l, mcPeriod l c f x) =
        ∫ x in A, ∑ m ∈ F, g m x := by
          apply setIntegral_congr_fun hA
          intro x hx
          exact mc_sum hs (hF x (mc_cell_bound hl hx))
    _ = ∑ m ∈ F, ∫ x in A, g m x := by
          rw [integral_finsetSum _ (fun m _ => hi m)]
    _ = ∑ m ∈ F, ∫ y, k m y := by
          apply Finset.sum_congr rfl
          intro m _
          change (∫ x in A, g m x) =
            ∫ y, A.indicator (g m) (y + mcCenter l c m)
          rw [integral_add_right_eq_self, integral_indicator hA]
    _ = ∫ y, ∑ m ∈ F, k m y := by
          rw [integral_finsetSum _ (fun m _ => hk m)]
    _ = ∫ y in Metric.ball (0 : E3) (l / 3), f y := by
          rw [he, integral_indicator hB]

private theorem mc_cancel_shift {X : Type*} {f : E3 → X}
    (hp : ∀ m x, f (x + slabShift l l m) = f x) (x : E3) (m : MCIndex) :
    f (x - mcCenter l c m + c) = f x := by
  have he : x - mcCenter l c m + c = x + slabShift l l (-m) := by
    rw [mc_shift_neg]
    unfold mcCenter
    abel
  rw [he, hp]

private theorem mc_l2_ball (hl : 0 < l) (hc : c 1 = l / 2)
    {f : E3 → ℝ} (hp : ∀ m x, f (x + slabShift l l m) = f x)
    (h₂ : MemLp f 2 (volume.restrict (slabCell l l l))) :
    MemLp (fun y => f (y + c)) 2 (volume.restrict (Metric.ball (0 : E3) (l / 3))) := by
  obtain ⟨F, hF⟩ := mc_finite hl c l
  let A := slabCell l l l
  let B := Metric.ball (0 : E3) (l / 3)
  let k := fun (m : MCIndex) (y : E3) =>
    A.indicator (fun x => f (x - mcCenter l c m + c)) (y + mcCenter l c m)
  have hA : MeasurableSet A := (vol_slabCell hl hl hl).2.1
  have hk (m : MCIndex) : MemLp (k m) 2 volume := by
    have he : (fun x => f (x - mcCenter l c m + c)) = f :=
      funext fun x => mc_cancel_shift hp x m
    unfold k
    rw [he]
    have hf : MemLp (A.indicator f) 2 volume :=
      (memLp_indicator_iff_restrict hA.nullMeasurableSet).mpr h₂
    exact hf.comp_measurePreserving (mc_mp (mcCenter l c m))
  apply mc_memLp_congr ((mc_l2_sum F k hk).restrict (s := B))
  filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_ball)] with y hy
  exact mc_fold hl hc hF (fun x => f (x + c)) (by simpa [B] using hy)

private theorem mc_cross (o r : E3) (γ : ℝ) :
    cross3 (o + (γ / 2) • basisVec 2) r =
      cross3 o r - γ • cross3 (-(1 / 2 : ℝ) • basisVec 2) r := by
  ext i
  fin_cases i <;>
    norm_num [cross3, basisVec] <;> ring

private theorem mc_iso (γ a : ℝ) (r : E3) : γ • uIso 1 a r = uIso γ a r := by
  simp [uIso]

private theorem mc_difference {S : SlabArrangement l l l 1}
    {ut z : E3 → E3} {Gt P : E3 → M3} {om : E3}
    (ha : 0 < a) (hl : 4 * a < l) (hS : IsMidplane S a c)
    (hu : MidSol S a c μ γ 0 ut Gt om)
    (hp : IsSlabField l l l (mcPeriod l c z) P) (hdiv : IsSolenoidal P)
    (hodd : ∀ x, z (-x) = -z x) (hs : ∀ x, l / 3 ≤ ‖x‖ → z x = 0)
    (hr : ∀ x, ‖x‖ ≤ a →
      z x = cross3 (-(1 / 2 : ℝ) • basisVec 2) x - x 1 • basisVec 0) :
    MidField l a c (fun x => ut x - γ • mcPeriod l c z x)
      (fun x => Gt x - γ • P x) (om + (γ / 2) • basisVec 2) := by
  have hl' : 0 < l := by linarith
  constructor
  · simpa only [neg_smul, sub_eq_add_neg] using hu.field.1.add (hp.smul (-γ))
  · filter_upwards [hu.field.2.1, hdiv] with x hx hy
    simp [Matrix.trace_sub, Matrix.trace_smul, hx, hy]
  · filter_upwards [hu.odd] with r hr'
    rw [hr', mc_odd hodd, smul_neg]
    abel
  · have hb := hu.field.2.2 0
    rw [hS.2, hS.center_eq ha] at hb
    filter_upwards [hb, ae_restrict_mem measurableSet_closedBall] with x hx hxb
    rw [Metric.mem_closedBall, dist_eq_norm] at hxb
    have hn : ‖x - c‖ < l / 3 := by linarith
    have hut : ut x = (γ * l / 2) • basisVec 0 + cross3 om (x - c) -
        (γ * x 1) • basisVec 0 := by
      rw [← hx]
      abel
    rw [hut, mc_near hl' hs hn, hr _ hxb, mc_cross]
    simp only [PiLp.sub_apply, hS.1, smul_sub, smul_smul]
    module

private theorem mc_annulus {ut z : E3 → E3} (ha : 0 < a) (hl : 4 * a < l)
    (hs : ∀ x, l / 3 ≤ ‖x‖ → z x = 0)
    (hi : ∀ x, a ≤ ‖x‖ → ‖x‖ ≤ l / 4 →
      z x = uIso 1 a x - x 1 • basisVec 0) :
    ∀ᵐ x, a ≤ ‖x - c‖ → ‖x - c‖ ≤ l / 4 →
      ut x = uIso γ a (x - c) - (γ * (x - c) 1) • basisVec 0 +
        (ut x - γ • mcPeriod l c z x) := by
  apply Eventually.of_forall
  intro x hx hx'
  have hl' : 0 < l := by linarith
  rw [mc_near hl' hs (show ‖x - c‖ < l / 3 by linarith), hi _ hx hx',
    smul_sub, smul_smul, mc_iso]
  abel

private theorem mc_pair_add (A B H : M3) :
    frob (symPart (A + B)) (symPart H) =
      frob (symPart A) (symPart H) + frob (symPart B) (symPart H) := by
  simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem mc_pair_smul (t : ℝ) (A H : M3) :
    frob (symPart (t • A)) (symPart H) =
      t * frob (symPart A) (symPart H) := by
  simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem mc_midE_add {A B H : E3 → M3}
    (hA : ∀ i j, MemLp (fun x => A x i j) 2 (volume.restrict (slabCell l l l)))
    (hB : ∀ i j, MemLp (fun x => B x i j) 2 (volume.restrict (slabCell l l l)))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (slabCell l l l))) :
    midE l (fun x => A x + B x) H = midE l A H + midE l B H := by
  unfold midE
  simp only [mc_pair_add]
  exact integral_add (integrableOn_frob_symPart hA hH)
    (integrableOn_frob_symPart hB hH)

private theorem mc_midE_smul (t : ℝ) (A H : E3 → M3) :
    midE l (fun x => t • A x) H = t * midE l A H := by
  unfold midE
  simp only [mc_pair_smul]
  rw [integral_const_mul]

private theorem mc_shear_pair (γ : ℝ) (A : M3) :
    frob (symPart (SlabArrangement.shearGrad γ)) (symPart A) =
      γ / 2 * (A 0 1 + A 1 0) := by
  simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  norm_num [SlabArrangement.shearGrad, outer, basisVec, Function.swap,
    Fin.sum_univ_three] <;> ring

private theorem mc_finite_measure (hl : 0 < l) :
    IsFiniteMeasure (volume.restrict (slabCell l l l)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (vol_slabCell hl hl hl).2.2

private theorem mc_shear_zero {d : E3 → E3} {D : E3 → M3}
    (hl : 0 < l) (hd : IsSlabField l l l d D) (γ : ℝ) :
    midE l (fun _ => SlabArrangement.shearGrad γ) D = 0 := by
  letI := mc_finite_measure hl
  have hi (i j : Fin 3) :
      Integrable (fun x => D x i j) (volume.restrict (slabCell l l l)) :=
    (hd.l2_G i j).integrable (by norm_num)
  unfold midE
  simp only [mc_shear_pair]
  rw [integral_const_mul, integral_add (hi 0 1) (hi 1 0),
    hd.integral_grad_eq_zero hl hl hl 0 1,
    hd.integral_grad_eq_zero hl hl hl 1 0]
  ring

private theorem mc_solid_zero {S : SlabArrangement l l l 1}
    {d : E3 → E3} {D : E3 → M3} {o : E3}
    (ha : 0 < a) (hS : IsMidplane S a c) (hd : MidField l a c d D o) :
    ∀ᵐ x ∂(volume.restrict S.solid), symPart (D x) = 0 := by
  have hrig : S.IsRigidOn (fun x => mulV 0 x + d x) (fun _ => 0) (fun _ => o) := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hS.2, hS.center_eq ha]
    have hzero (x : E3) : mulV 0 x = 0 := by
      ext j
      simp [mulV]
    simpa only [hzero, zero_add] using hd.rot
  simpa only [zero_add] using S.strain_zero_on_solid 0 hd.slab hrig

private theorem mc_whole_cell {S : SlabArrangement l l l 1}
    {D : E3 → M3} (hl : 0 < l) (A : E3 → M3)
    (hz : ∀ᵐ x ∂(volume.restrict S.solid), symPart (D x) = 0) :
    dissipB μ S.fluid A D = 2 * μ * midE l A D := by
  have hs : MeasurableSet S.solid := by
    unfold SlabArrangement.solid
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro m
    exact ((S.compact i).image (continuous_id.add continuous_const)).measurableSet
  have hf := S.measurableSet_fluid hl hl hl
  have hsub : S.fluid ⊆ slabCell l l l := fun _ hx => hx.1
  let f := fun x => frob (symPart (A x)) (symPart (D x))
  have he : (∫ x in S.fluid, f x) = ∫ x in slabCell l l l, f x := by
    calc
      (∫ x in S.fluid, f x) =
          ∫ x in slabCell l l l, S.fluid.indicator f x := by
            rw [integral_indicator hf, Measure.restrict_restrict hf,
              Set.inter_eq_self_of_subset_left hsub]
      _ = ∫ x in slabCell l l l, f x := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem (vol_slabCell hl hl hl).2.1,
              ae_restrict_of_ae ((ae_restrict_iff' hs).mp hz)] with x hx hzx
            by_cases h : x ∈ S.solid
            · have hn : x ∉ S.fluid := fun h' => h'.2 h
              rw [Set.indicator_of_notMem hn]
              simp [f, hzx h, frob]
            · exact Set.indicator_of_mem (show x ∈ S.fluid from ⟨hx, h⟩) _
  unfold dissipB
  rw [integral_const_mul]
  exact congrArg (fun t => 2 * μ * t) he

private theorem mc_orthogonal {S : SlabArrangement l l l 1}
    {ut d : E3 → E3} {Gt D : E3 → M3} {om o : E3}
    (ha : 0 < a) (hl : 0 < l) (hμ : 0 < μ)
    (hS : IsMidplane S a c) (hu : MidSol S a c μ γ 0 ut Gt om)
    (hd : MidField l a c d D o) :
    midE l Gt D = 0 := by
  letI := mc_finite_measure hl
  have hw := hu.weak d D o hd
  have hz : dissipB μ S.fluid (fun x => SlabArrangement.shearGrad γ + Gt x) D = 0 := by
    simpa using hw
  rw [mc_whole_cell hl _ (mc_solid_zero ha hS hd)] at hz
  have hμ' : 2 * μ ≠ 0 := by positivity
  have he := (mul_eq_zero.mp hz).resolve_left hμ'
  have hconst : ∀ i j, MemLp (fun _ : E3 => SlabArrangement.shearGrad γ i j)
      2 (volume.restrict (slabCell l l l)) := fun _ _ => memLp_const _
  rw [mc_midE_add (A := fun _ => SlabArrangement.shearGrad γ)
    hconst hu.field.1.l2_G hd.slab.l2_G, mc_shear_zero hl hd.slab, zero_add] at he
  exact he

private theorem mc_energy_identity {Gt P D : E3 → M3} {d z : E3 → E3}
    (hd : IsSlabField l l l d D) (hp : IsSlabField l l l z P)
    (he : ∀ x, D x = Gt x - γ • P x) (ho : midE l Gt D = 0) :
    midE l D D = -γ * midE l P D := by
  have hG : Gt = fun x => D x + γ • P x := by
    funext x
    rw [he, sub_add_cancel]
  rw [hG, mc_midE_add hd.l2_G (hp.smul γ).l2_G hd.l2_G,
    mc_midE_smul] at ho
  linarith

private theorem mc_pair_unfold {Z D : E3 → M3} {d : E3 → E3}
    (hl : 0 < l) (hc : c 1 = l / 2)
    (hZ : ∀ i j, MemLp (fun x => Z x i j) 2 volume)
    (hs : ∀ x, l / 3 ≤ ‖x‖ → Z x = 0)
    (hd : IsSlabField l l l d D) :
    2 * midE l (mcPeriod l c Z) D =
      ∫ y in Metric.ball (0 : E3) (l / 3),
        2 * frob (symPart (Z y)) (symPart (D (y + c))) := by
  let f := fun y => 2 * frob (symPart (Z y)) (symPart (D (y + c)))
  have hf (y : E3) (hy : l / 3 ≤ ‖y‖) : f y = 0 := by
    simp [f, hs y hy, symPart, frob]
  have hi (m : MCIndex) :
      IntegrableOn (fun x => f (x - mcCenter l c m)) (slabCell l l l) volume := by
    have h₂ (i j : Fin 3) :
        MemLp (fun x => Z (x - mcCenter l c m) i j) 2
          (volume.restrict (slabCell l l l)) := by
      simp only [sub_eq_add_neg]
      exact ((hZ i j).comp_measurePreserving (mc_mp (-mcCenter l c m))).restrict
        (s := slabCell l l l)
    have h := (integrableOn_frob_symPart
      (G := fun x => Z (x - mcCenter l c m)) h₂ hd.l2_G).const_mul (2 : ℝ)
    simp only [f, mc_cancel_shift hd.per_G]
    exact h
  have he (x : E3) : mcPeriod l c f x =
      2 * frob (symPart (mcPeriod l c Z x)) (symPart (D x)) := by
    by_cases h : ∃ m, ‖x - mcCenter l c m‖ < l / 3
    · obtain ⟨m, hm⟩ := h
      rw [mc_single hl hf hm, mc_single hl hs hm]
      simp only [f, mc_cancel_shift hd.per_G]
    · have ho : ∀ m, l / 3 ≤ ‖x - mcCenter l c m‖ :=
        fun m => le_of_not_gt fun hm => h ⟨m, hm⟩
      rw [mc_off hf ho, mc_off hs ho]
      simp [symPart, frob]
  have hu := mc_unfold hl hc f hf hi
  simp only [he, integral_const_mul] at hu
  exact hu

private theorem mc_norm_integrable {d : E3 → E3} {D : E3 → M3}
    (hl : 0 < l) (hd : IsSlabField l l l d D) :
    IntegrableOn (fun x => ‖d x‖) (slabCell l l l) volume ∧
    IntegrableOn (fun x => ‖d x‖ ^ 2) (slabCell l l l) volume := by
  letI := mc_finite_measure hl
  have hi : Integrable d (volume.restrict (slabCell l l l)) := by
    have hs : Integrable (fun x => ∑ i, d x i • basisVec i)
        (volume.restrict (slabCell l l l)) := by
      apply integrable_finsetSum
      intro i _
      exact ((hd.l2_w i).integrable (by norm_num)).smul_const _
    simpa only [sum_smul_basisVec] using hs
  refine ⟨hi.norm, ?_⟩
  obtain ⟨C, _, hC⟩ := slab_sobolev
  have h₆ := (hC l hl d D hd).1
  have hm : AEStronglyMeasurable (fun x => ‖d x‖ ^ 2)
      (volume.restrict (slabCell l l l)) := by
    simp only [sq]
    exact hi.norm.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable
  apply (h₆.add (integrable_const (1 : ℝ))).mono' hm
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖d x‖ ^ 2 ≤ ‖d x‖ ^ 6 + 1
  by_cases hx : ‖d x‖ ≤ 1
  · have h₂ := pow_le_one₀ (norm_nonneg (d x)) hx (n := 2)
    linarith [show 0 ≤ ‖d x‖ ^ 6 by positivity]
  · have h₂ := pow_le_pow_right₀ (le_of_not_ge hx) (by norm_num : 2 ≤ 6)
    linarith

private theorem mc_l1_cell {d : E3 → E3} {D : E3 → M3}
    (hl : 0 < l) (hc : c 1 = l / 2) (hd : IsSlabField l l l d D) :
    (∫ y in Metric.ball (0 : E3) (l / 3), ‖d (y + c)‖) ≤
      ∫ x in slabCell l l l, ‖d x‖ := by
  let B := Metric.ball (0 : E3) (l / 3)
  let f := B.indicator (fun y => ‖d (y + c)‖)
  have hi := (mc_norm_integrable hl hd).1
  have hs (y : E3) (hy : l / 3 ≤ ‖y‖) : f y = 0 :=
    Set.indicator_of_notMem (show y ∉ B by simpa [B] using hy) _
  have hfi (m : MCIndex) :
      IntegrableOn (fun x => f (x - mcCenter l c m)) (slabCell l l l) volume := by
    let T := (fun x => x - mcCenter l c m) ⁻¹' B
    have hT : MeasurableSet T :=
      measurableSet_ball.preimage (measurable_id.sub measurable_const)
    have he : (fun x => f (x - mcCenter l c m)) =
        T.indicator (fun x => ‖d x‖) := by
      funext x
      by_cases hx : x - mcCenter l c m ∈ B
      · rw [Set.indicator_of_mem (show x ∈ T from hx)]
        simp only [f, Set.indicator_of_mem hx, mc_cancel_shift hd.per_w]
      · rw [Set.indicator_of_notMem (show x ∉ T from hx)]
        exact Set.indicator_of_notMem hx _
    rw [he]
    exact hi.indicator hT
  have he := mc_unfold hl hc f hs hfi
  have hb : (∫ y in B, f y) = ∫ y in B, ‖d (y + c)‖ := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact Set.indicator_of_mem hy _
  rw [hb] at he
  rw [← he]
  apply integral_mono_of_nonneg
  · filter_upwards with x
    by_cases h : ∃ m, ‖x - mcCenter l c m‖ < l / 3
    · obtain ⟨m, hm⟩ := h
      rw [mc_single hl hs hm]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    · change 0 ≤ mcPeriod l c f x
      exact (mc_off hs (fun m => le_of_not_gt fun hm => h ⟨m, hm⟩)).ge
  · exact hi
  · filter_upwards with x
    by_cases h : ∃ m, ‖x - mcCenter l c m‖ < l / 3
    · obtain ⟨m, hm⟩ := h
      have hm' : x - mcCenter l c m ∈ B := by simpa [B] using hm
      rw [mc_single hl hs hm]
      simp only [f, Set.indicator_of_mem hm', mc_cancel_shift hd.per_w, le_refl]
    · rw [mc_off hs (fun m => le_of_not_gt fun hm => h ⟨m, hm⟩)]
      exact norm_nonneg _

private theorem mc_l1_bound {d : E3 → E3} {D : E3 → M3} {o : E3}
    (hl : 0 < l) (hc : c 1 = l / 2) (hd : MidField l a c d D o)
    (t : ℝ) (ht : 0 ≤ t) :
    t * (∫ y in Metric.ball (0 : E3) (l / 3), ‖d (y + c)‖) ≤
      l ^ 3 * t ^ 2 + 8 * l ^ 2 * midE l D D := by
  letI := mc_finite_measure hl
  obtain ⟨hi, hi₂⟩ := mc_norm_integrable hl hd.slab
  have hp := slab_poincare hl hl hl hd.slab
  have hk : (∫ x in slabCell l l l, frob (D x) (D x)) = 2 * midE l D D :=
    slab_korn hl hl hl hd.slab hd.div
  rw [hk] at hp
  have hv : (∫ _x in slabCell l l l, t ^ 2) = l ^ 3 * t ^ 2 := by
    rw [integral_const, smul_eq_mul]
    have he : (volume.restrict (slabCell l l l)).real Set.univ = l * l * l := by
      rw [Measure.real, Measure.restrict_apply_univ]
      exact (vol_slabCell hl hl hl).1
    rw [he]
    ring
  calc
    t * (∫ y in Metric.ball (0 : E3) (l / 3), ‖d (y + c)‖) ≤
        t * ∫ x in slabCell l l l, ‖d x‖ :=
      mul_le_mul_of_nonneg_left (mc_l1_cell hl hc hd.slab) ht
    _ = ∫ x in slabCell l l l, t * ‖d x‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ x in slabCell l l l, t ^ 2 + ‖d x‖ ^ 2 := by
      apply integral_mono (hi.const_mul t) ((integrable_const _).add hi₂)
      intro x
      change t * ‖d x‖ ≤ t ^ 2 + ‖d x‖ ^ 2
      nlinarith [sq_nonneg (t - ‖d x‖), sq_nonneg t, sq_nonneg ‖d x‖]
    _ = l ^ 3 * t ^ 2 + ∫ x in slabCell l l l, ‖d x‖ ^ 2 := by
      rw [integral_add (integrable_const _) hi₂, hv]
    _ ≤ l ^ 3 * t ^ 2 + 8 * l ^ 2 * midE l D D := by
      linarith

private theorem mc_rot_translate {d : E3 → E3} {D : E3 → M3} {o : E3}
    (hd : MidField l a c d D o) :
    ∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : E3) a)),
      d (y + c) = cross3 o y := by
  have h := (ae_restrict_iff' measurableSet_closedBall).mp hd.rot
  have h' := (mc_mp c).quasiMeasurePreserving.ae h
  filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae h']
    with y hy he
  have hy' : y + c ∈ Metric.closedBall c a := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero]
      using hy
  simpa only [add_sub_cancel_right] using he hy'

private theorem mc_residual {d : E3 → E3} {D Z : E3 → M3} {o : E3} {C : ℝ}
    (hl : 0 < l) (hc : c 1 = l / 2) (hd : MidField l a c d D o)
    (hZ : ∀ i j, MemLp (fun x => Z x i j) 2 volume)
    (hs : ∀ x, l / 3 ≤ ‖x‖ → Z x = 0)
    (hcut : ∀ (w : E3 → E3) (Gw : E3 → M3) (om : E3),
      IsWeakGrad w Gw → IsSolenoidal Gw →
      (∀ i, MemLp (fun x => w x i) 2 (volume.restrict (Metric.ball 0 (l / 3)))) →
      (∀ i j, MemLp (fun x => Gw x i j) 2 (volume.restrict (Metric.ball 0 (l / 3)))) →
      (∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 a)), w x = cross3 om x) →
      |∫ x in Metric.ball (0 : E3) (l / 3), 2 * frob (symPart (Z x)) (symPart (Gw x))| ≤
        C * a ^ 3 / l ^ 4 * ∫ x in Metric.ball (0 : E3) (l / 3), ‖w x‖) :
    |2 * midE l (mcPeriod l c Z) D| ≤
      C * a ^ 3 / l ^ 4 * ∫ y in Metric.ball (0 : E3) (l / 3), ‖d (y + c)‖ := by
  rw [mc_pair_unfold hl hc hZ hs hd.slab]
  apply hcut (fun y => d (y + c)) (fun y => D (y + c)) o
  · exact mc_translate hd.slab.weak c
  · exact (mc_mp c).quasiMeasurePreserving.ae hd.div
  · intro i
    apply mc_l2_ball hl hc (f := fun x => d x i) _ (hd.slab.l2_w i)
    intro m x
    rw [hd.slab.per_w]
  · intro i j
    apply mc_l2_ball hl hc (f := fun x => D x i j) _ (hd.slab.l2_G i j)
    intro m x
    rw [hd.slab.per_G]
  · exact mc_rot_translate hd

private theorem mc_estimate {C E J I : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hγ : 0 < γ) (hC : 0 < C)
    (he : E = -γ * J)
    (hj : |2 * J| ≤ C * a ^ 3 / l ^ 4 * I)
    (hi : ∀ t : ℝ, 0 ≤ t → t * I ≤ l ^ 3 * t ^ 2 + 8 * l ^ 2 * E) :
    E ≤ 8 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 := by
  let T := γ * (C * a ^ 3 / l ^ 4)
  have hT : 0 < T := by unfold T; positivity
  have hE : 2 * E ≤ T * I := by
    calc
      2 * E = γ * (-(2 * J)) := by rw [he]; ring
      _ ≤ γ * |2 * J| := mul_le_mul_of_nonneg_left (neg_le_abs _) hγ.le
      _ ≤ γ * (C * a ^ 3 / l ^ 4 * I) :=
        mul_le_mul_of_nonneg_left hj hγ.le
      _ = T * I := by unfold T; ring
  let t := 8 * T * l ^ 2
  have ht : 0 < t := by unfold t; positivity
  have h₁ := mul_le_mul_of_nonneg_left hE ht.le
  have h₂ := mul_le_mul_of_nonneg_left (hi t ht.le) hT.le
  have h₃ : E ≤ 8 * T ^ 2 * l ^ 5 := by
    apply le_of_mul_le_mul_left _ ht
    dsimp [t] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  calc
    E ≤ 8 * T ^ 2 * l ^ 5 := h₃
    _ = 8 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 := by
      unfold T
      field_simp
      <;> ring

private theorem mc_finish {C : ℝ} {d : E3 → E3} {D : E3 → M3} {o : E3}
    (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2)
    (hd : MidField l a c d D o)
    (he : midE l D D ≤ 8 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3) :
    (∫ x in slabCell l l l, frob (D x) (D x)) ≤
        16 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 ∧
      ‖o‖ ^ 2 ≤ 16 * C ^ 2 * γ ^ 2 * a ^ 3 / l ^ 3 := by
  have hl' : 0 < l := by linarith
  have hk : (∫ x in slabCell l l l, frob (D x) (D x)) = 2 * midE l D D :=
    slab_korn hl' hl' hl' hd.slab hd.div
  have hb : 2 * midE l D D ≤ 16 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 := by
    calc
      2 * midE l D D ≤ 2 * (8 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3) :=
        mul_le_mul_of_nonneg_left he (by norm_num)
      _ = 16 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 := by ring
  constructor
  · exact hk.le.trans hb
  · apply le_of_mul_le_mul_left _ (pow_pos ha 3)
    have ho := hd.om_bound ha hl hc
    have hn : 0 ≤ a ^ 3 * ‖o‖ ^ 2 := by positivity
    calc
      a ^ 3 * ‖o‖ ^ 2 ≤ 2 * midE l D D := by linarith only [ho, hn]
      _ ≤ 16 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 := hb
      _ = a ^ 3 * (16 * C ^ 2 * γ ^ 2 * a ^ 3 / l ^ 3) := by ring

/-- The difference `d` between the Stokes flow in the cell and the flow around an isolated sphere, near the sphere.
Its gradient has the norm `O(γ a³ l^{-3/2})`, and the spin differs from `-γ/2` by `O(γ (a/l)^{3/2})`. -/
theorem mid_compare : ∃ C : ℝ, 0 < C ∧ ∀ (a l γ μ : ℝ) (c : E3) (S : SlabArrangement l l l 1) (ut : E3 → E3)
    (Gt : E3 → M3) (om : E3), 0 < a → 4 * a < l → 0 < γ → 0 < μ → IsMidplane S a c →
    MidSol S a c μ γ 0 ut Gt om →
    ∃ (d : E3 → E3) (D : E3 → M3), IsSlabField l l l d D ∧ IsSolenoidal D ∧
      (∀ᵐ x, a ≤ ‖x - c‖ → ‖x - c‖ ≤ l / 4 →
        ut x = uIso γ a (x - c) - (γ * (x - c) 1) • basisVec 0 + d x) ∧
      ∫ x in slabCell l l l, frob (D x) (D x) ≤ C * γ ^ 2 * a ^ 6 / l ^ 3 ∧
      ‖om + (γ / 2) • basisVec 2‖ ^ 2 ≤ C * γ ^ 2 * a ^ 3 / l ^ 3 := by
  obtain ⟨C, hC, hcut⟩ := mid_cut
  refine ⟨16 * C ^ 2, by positivity, ?_⟩
  intro a l γ μ c S ut Gt om ha hl hγ hμ hS hu
  have hl' : 0 < l := by linarith
  obtain ⟨z, Z, hw, hdiv, ⟨K, hK⟩, hZ, hodd, hs, hr, hi, hb⟩ :=
    hcut a l ha hl
  let B := Metric.ball (0 : E3) (l / 3)
  let P := B.indicator Z
  have htrim : Z =ᵐ[volume] P := mc_trim hw hs
  have hwP : IsWeakGrad z P := mc_weak_congr hw htrim
  have hdivP : IsSolenoidal P := by
    filter_upwards [htrim, hdiv] with x hx hdx
    rw [← hx]
    exact hdx
  have hP (i j : Fin 3) : MemLp (fun x => P x i j) 2 volume := by
    apply mc_memLp_congr (hZ i j)
    filter_upwards [htrim] with x hx
    rw [hx]
  have hPs (x : E3) (hx : l / 3 ≤ ‖x‖) : P x = 0 :=
    Set.indicator_of_notMem (show x ∉ B by simpa [B] using hx) _
  have hp := mc_slab hl' hS.1 hwP hK.continuous hP hs hPs
  have hpd : IsSolenoidal (mcPeriod l c P) := mc_sol_period hl' hdivP hPs
  let d := fun x => ut x - γ • mcPeriod l c z x
  let D := fun x => Gt x - γ • mcPeriod l c P x
  let o := om + (γ / 2) • basisVec 2
  have hd : MidField l a c d D o :=
    mc_difference ha hl hS hu hp hpd hodd hs hr
  have ho := mc_orthogonal ha hl' hμ hS hu hd
  have he : midE l D D = -γ * midE l (mcPeriod l c P) D :=
    mc_energy_identity hd.slab hp (fun _ => rfl) ho
  have hj : |2 * midE l (mcPeriod l c P) D| ≤
      C * a ^ 3 / l ^ 4 * ∫ y in B, ‖d (y + c)‖ := by
    apply mc_residual hl' hS.1 hd hP hPs
    intro w Gw spin hww hsol hw₂ hG₂ hrot
    have h := hb w Gw spin hww hsol hw₂ hG₂ hrot
    have heq : (∫ y in B, 2 * frob (symPart (P y)) (symPart (Gw y))) =
        ∫ y in B, 2 * frob (symPart (Z y)) (symPart (Gw y)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae htrim] with y hy
      rw [hy]
    rw [heq]
    exact h
  have henergy : midE l D D ≤ 8 * C ^ 2 * γ ^ 2 * a ^ 6 / l ^ 3 :=
    mc_estimate ha hl' hγ hC he hj (mc_l1_bound hl' hS.1 hd)
  exact ⟨d, D, hd.slab, hd.div, mc_annulus ha hl hs hi, mc_finish ha hl hS.1 hd henergy⟩

end SuspensionViscosity
