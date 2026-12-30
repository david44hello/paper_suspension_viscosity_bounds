-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Proofs.MidCompare
public import SuspensionViscosity.Proofs.MidDual
/-!
# Lemma 7.1 to Theorem 5: one neutrally buoyant sphere in the middle of the cell

The cell is `𝕋_ℓ × (0,ℓ) × 𝕋_ℓ`. The sphere moves with the constant velocity `(γℓ/2) e_x` in the midplane.
In the frame that moves with it the flow is steady.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
open MeasureTheory.Measure in
private lemma mid_reflect_preserving (z : E3) :
    MeasurePreserving (fun x : E3 => z - x) volume volume := by
  have hn : MeasurePreserving (fun x : E3 => -x) volume volume := by
    apply measurePreserving_neg
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_left (volume : Measure E3) z).comp hn
private lemma mid_reflect_locInt (z : E3) {f : E3 → ℝ}
    (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x => f (z - x)) volume := by
  intro x
  let s := Metric.closedBall (z - x) 1
  have hs : MeasurableSet s :=
    (isCompact_closedBall (z - x) 1).isClosed.measurableSet
  have hi : IntegrableOn f s volume :=
    hf.integrableOn_isCompact (isCompact_closedBall (z - x) 1)
  have hp := mid_reflect_preserving z
  refine ⟨(fun y : E3 => z - y) ⁻¹' s, ?_, ?_⟩
  · have hc : Continuous (fun y : E3 => z - y) := by fun_prop
    exact (hc.tendsto x) (Metric.closedBall_mem_nhds _ zero_lt_one)
  · exact (hp.restrict_preimage hs).integrable_comp_of_integrable hi
private lemma mid_reflect_integral (z : E3) (f : E3 → ℝ) :
    ∫ x, f (z - x) = ∫ x, f x := by
  have hm : Measurable (fun x : E3 => z - x) := by fun_prop
  let e : E3 ≃ᵐ E3 :=
    { toFun := fun x => z - x
      invFun := fun x => z - x
      left_inv := fun x => sub_sub_cancel z x
      right_inv := fun x => sub_sub_cancel z x
      measurable_toFun := hm
      measurable_invFun := hm }
  have hp : MeasurePreserving e volume volume := mid_reflect_preserving z
  exact hp.integral_comp e.measurableEmbedding f
-- Reflection of an odd field preserves its weak gradient.
private lemma mid_grad_even {c : E3} {u : E3 → E3} {G : E3 → M3}
    (hu : IsWeakGrad u G) (ho : ∀ᵐ r, u (c - r) = -u (c + r)) :
    ∀ᵐ r, G (c - r) = G (c + r) := by
  let z := c + c
  have ho' : ∀ᵐ x, u (z - x) = -u x := by
    have ht : ∀ᵐ x, u (c - (-c + x)) = -u (c + (-c + x)) :=
      (measurePreserving_add_left (volume : Measure E3) (-c)).quasiMeasurePreserving.ae ho
    filter_upwards [ht] with x hx
    rw [show c - (-c + x) = z - x by unfold z; abel,
      show c + (-c + x) = x by abel] at hx
    exact hx
  have hr : IsWeakGrad u (fun x => G (z - x)) := by
    refine ⟨hu.locInt_u, fun i j => mid_reflect_locInt z (hu.locInt_G i j), ?_⟩
    intro φ hφ hc i j
    have ht : ContDiff ℝ ∞ (fun x : E3 => z - x) := by fun_prop
    calc
      _ = ∫ x, u (z - x) i * fderiv ℝ φ (z - x) (basisVec j) :=
        (mid_reflect_integral z (fun x => u x i * fderiv ℝ φ x (basisVec j))).symm
      _ = ∫ x, u x i * fderiv ℝ (fun t => φ (z - t)) x (basisVec j) := by
        apply integral_congr_ae
        filter_upwards [ho'] with x hx
        simp only [hx, PiLp.neg_apply, fderiv_reflect hφ, neg_mul, mul_neg]
      _ = -(∫ x, G x i j * φ (z - x)) :=
        hu.parts (fun t => φ (z - t)) (hφ.comp ht) (hasCompactSupport_reflect hc z) i j
      _ = _ := by
        rw [← mid_reflect_integral z (fun x => G x i j * φ (z - x))]
        simp only [sub_sub_cancel]
  have he : ∀ᵐ x, G x = G (z - x) := hu.unique hr
  have ht : ∀ᵐ r, G (c + r) = G (z - (c + r)) :=
    (measurePreserving_add_left (volume : Measure E3) c).quasiMeasurePreserving.ae he
  filter_upwards [ht] with r hr'
  rw [show z - (c + r) = c - r by unfold z; abel] at hr'
  exact hr'.symm
private lemma mid_rel_split (γ l : ℝ) (u : E3 → E3) (x : E3) :
    midRel γ l u x = u x + (γ * x 1 - γ * l / 2) • basisVec 0 := by
  unfold midRel
  rw [sub_smul]
  abel
private lemma mid_rel_odd {l γ : ℝ} {c : E3} {u : E3 → E3}
    (hc : c 1 = l / 2) (ho : ∀ᵐ r, u (c - r) = -u (c + r)) :
    ∀ᵐ r, midRel γ l u (c - r) = -midRel γ l u (c + r) := by
  filter_upwards [ho] with r hr
  rw [mid_rel_split, mid_rel_split, hr, PiLp.sub_apply, PiLp.add_apply, hc,
    show γ * (l / 2 - r 1) - γ * l / 2 =
      -(γ * (l / 2 + r 1) - γ * l / 2) by ring, neg_smul]
  abel
private lemma mid_rel_periodic {l γ : ℝ} {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (m : Fin 2 → ℤ) (x : E3) :
    midRel γ l u (x + slabShift l l m) = midRel γ l u x := by
  have hy : (x + slabShift l l m) 1 = x 1 := by
    simp [slabShift, basisVec, EuclideanSpace.single]
  unfold midRel
  rw [hu.per_w m x, hy]
private lemma mid_grad_l2 {l : ℝ} (hl : 0 < l) {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (A : M3) (i j : Fin 3) :
    MemLp (fun x => (A + G x) i j) 2 (volume.restrict (slabCell l l l)) := by
  letI : IsFiniteMeasure (volume.restrict (slabCell l l l)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (vol_slabCell hl hl hl).2.2⟩
  have hA : MemLp (fun _ : E3 => A i j) 2 (volume.restrict (slabCell l l l)) :=
    memLp_const _
  exact hA.add (hu.l2_G i j)
private lemma mid_inner_coords (v w : E3) :
    ⟪v, w⟫ = ∑ i, v i * w i := by
  change (∑ i, ⟪v i, w i⟫) = _
  simp [Real.inner_apply, mul_comm]
private lemma mid_integrable_sum {ν : Measure E3} (f : Fin 3 → E3 → ℝ)
    (h : ∀ i, Integrable (f i) ν) :
    Integrable (fun x => ∑ i, f i x) ν := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)
private lemma mid_force_expand (A B : M3) (u w : E3) (q ρ : ℝ) :
    ⟪(-ρ) • mulV (A + B) (u + q • basisVec 0), w⟫ =
      -ρ * ((⟪mulV A u, w⟫ + ⟪mulV B u, w⟫) +
        q * ⟪mulV (A + B) (basisVec 0), w⟫) := by
  have hadd : mulV (A + B) u = mulV A u + mulV B u := by
    ext i
    simp [mulV, add_mul, Finset.sum_add_distrib]
  rw [real_inner_smul_left, ← mulVL_apply, map_add, map_smul,
    mulVL_apply, mulVL_apply, hadd, inner_add_left, inner_add_left, real_inner_smul_left]
-- The two terms involving the imposed shear use only square integrability.
private lemma mid_force_integrable {l : ℝ} (hl : 0 < l)
    (S : SlabArrangement l l l 1) (γ ρ : ℝ) {u w : E3 → E3} {G W : E3 → M3}
    (hu : IsSlabField l l l u G) (hw : IsSlabField l l l w W) :
    IntegrableOn (fun x =>
      ⟪(-ρ) • mulV (SlabArrangement.shearGrad γ + G x) (midRel γ l u x), w x⟫)
      S.fluid volume := by
  let ν := (volume : Measure E3).restrict (slabCell l l l)
  let A := SlabArrangement.shearGrad γ
  let q : E3 → ℝ := fun x => γ * x 1 - γ * l / 2
  obtain ⟨_, _, hconv⟩ := slab_convect_bound hl
  have h0 : Integrable (fun x => ⟪mulV (G x) (u x), w x⟫) ν :=
    (hconv u w u G W G hu hw hu).1
  have h1 : Integrable (fun x => ⟪mulV A (u x), w x⟫) ν := by
    simp_rw [mid_inner_coords]
    refine mid_integrable_sum (fun i x => mulV A (u x) i * w x i) ?_
    intro i
    change Integrable (fun x => (∑ j, A i j * u x j) * w x i) ν
    simp_rw [Finset.sum_mul, mul_assoc]
    refine mid_integrable_sum (fun j x => A i j * (u x j * w x i)) ?_
    intro j
    exact ((hu.l2_w j).integrable_mul (hw.l2_w i)).const_mul _
  have h2 : Integrable (fun x => ⟪mulV (A + G x) (basisVec 0), w x⟫) ν := by
    simp_rw [mid_inner_coords, mulV_basisVec]
    refine mid_integrable_sum (fun i x => (A + G x) i 0 * w x i) ?_
    intro i
    exact (mid_grad_l2 hl hu A i 0).integrable_mul (hw.l2_w i)
  have hq : Continuous q := by
    unfold q
    fun_prop
  have h3 : Integrable (fun x => q x * ⟪mulV (A + G x) (basisVec 0), w x⟫) ν := by
    have hm : AEStronglyMeasurable q ν := hq.aestronglyMeasurable
    refine (h2.norm.const_mul (|γ| * l + |γ * l / 2|)).mono'
      (hm.mul h2.aestronglyMeasurable) ?_
    have hcell : ∀ᵐ x ∂ν, x ∈ slabCell l l l :=
      ae_restrict_mem (vol_slabCell hl hl hl).2.1
    filter_upwards [hcell] with x hx
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le (γ * x 1) (γ * l / 2)).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hx.2.1.1]
    exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1.2.le (abs_nonneg _)) le_rfl
  have hi : IntegrableOn (fun x =>
      ⟪(-ρ) • mulV (SlabArrangement.shearGrad γ + G x) (midRel γ l u x), w x⟫)
      (slabCell l l l) volume := by
    refine (((h1.add h0).add h3).const_mul (-ρ)).congr ?_
    filter_upwards with x
    rw [mid_rel_split]
    exact (mid_force_expand A (G x) (u x) (w x) (q x) ρ).symm
  exact hi.mono_set (fun _ hx => hx.1)
private lemma mid_inertial_eq {l : ℝ} (S : SlabArrangement l l l 1)
    (ρ : ℝ) (acc w : E3 → E3) (W Om : Fin 1 → E3) :
    S.inertial ρ (fun _ => ρ) acc 0 (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) w W Om =
      ∫ x in S.fluid, ⟪(-ρ) • acc x, w x⟫ := by
  simp [SlabArrangement.inertial, real_inner_smul_left, neg_mul, integral_neg]
private lemma mid_rig_test {l a : ℝ} {c : E3} {S : SlabArrangement l l l 1}
    (hS : IsMidplane S a c) (ha : 0 < a) {w : E3 → E3} {G : E3 → M3} {o : E3}
    (hw : MidField l a c w G o) :
    S.IsRigTest w G (fun _ => 0) (fun _ => o) := by
  refine ⟨hw.slab, hw.div, ?_⟩
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa only [hS.2, hS.center_eq ha, zero_add] using hw.rot
private lemma mid_to_steady {l a μ γ ρ : ℝ} {c : E3} {S : SlabArrangement l l l 1}
    (hS : IsMidplane S a c) (ha : 0 < a) (hl : 4 * a < l)
    {u : E3 → E3} {G : E3 → M3} {o : E3} (h : MidSol S a c μ γ ρ u G o) :
    IsSteadyMidplaneFlow S c μ γ ρ u G o := by
  have hl' : 0 < l := by linarith
  let GU : E3 → M3 := fun x => SlabArrangement.shearGrad γ + G x
  let F : E3 → E3 := fun x => (-ρ) • mulV (GU x) (midRel γ l u x)
  have hp : ∀ (m : Fin 2 → ℤ) x, GU (x + slabShift l l m) = GU x := by
    intro m x
    unfold GU
    rw [h.field.1.per_G m x]
  have hFp : ∀ (m : Fin 2 → ℤ) x, F (x + slabShift l l m) = F x := by
    intro m x
    unfold F
    rw [hp m x, mid_rel_periodic h.field.1 m x]
  have he : ∀ᵐ r, GU (c - r) = GU (c + r) := by
    filter_upwards [mid_grad_even h.field.1.weak h.odd] with r hr
    unfold GU
    rw [hr]
  have hFo : ∀ᵐ r, F (c - r) = -F (c + r) := by
    filter_upwards [he, mid_rel_odd (γ := γ) hS.1 h.odd] with r hr hr'
    unfold F
    rw [hr, hr', ← mulVL_apply, map_neg, mulVL_apply, smul_neg]
  have hfull := midField_reduction hS ha hl (μ := μ) (GU := GU) (F := F)
    hp hFp (mid_grad_l2 hl' h.field.1 (SlabArrangement.shearGrad γ))
    he hFo (fun _ _ hw => mid_force_integrable hl' S γ ρ h.field.1 hw) h.weak
  refine ⟨h.field, h.odd, ?_⟩
  intro w W V Ω hw
  rw [mid_inertial_eq]
  exact hfull w W V Ω hw
private lemma steady_to_mid {l a μ γ ρ : ℝ} {c : E3} {S : SlabArrangement l l l 1}
    (hS : IsMidplane S a c) (ha : 0 < a)
    {u : E3 → E3} {G : E3 → M3} {o : E3} (h : IsSteadyMidplaneFlow S c μ γ ρ u G o) :
    MidSol S a c μ γ ρ u G o := by
  refine ⟨h.field, h.odd, ?_⟩
  intro w W spin hw
  have he := h.navier w W (fun _ => 0) (fun _ => spin) (mid_rig_test hS ha hw)
  rw [mid_inertial_eq] at he
  exact he
private lemma steady_zero_stokes {l μ γ : ℝ} {c : E3} {S : SlabArrangement l l l 1}
    {u : E3 → E3} {G : E3 → M3} {o : E3}
    (h : IsSteadyMidplaneFlow S c μ γ 0 u G o) :
    S.IsStokesReference μ γ u G := by
  refine ⟨⟨_, _, h.field⟩, ?_⟩
  intro w W V Ω hw
  simpa [SlabArrangement.inertial] using h.navier w W V Ω hw
private lemma mid_cross_sub (u v x : E3) :
    cross3 (u - v) x = cross3 u x - cross3 v x := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
private lemma mid_difference_field {l a μ γ ρ σ : ℝ} {c : E3}
    {S : SlabArrangement l l l 1} (hS : IsMidplane S a c) (ha : 0 < a)
    {u v : E3 → E3} {G H : E3 → M3} {o p : E3}
    (hu : MidSol S a c μ γ ρ u G o) (hv : MidSol S a c μ γ σ v H p) :
    MidField l a c (fun x => u x - v x) (fun x => G x - H x) (o - p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_eq_add_neg, neg_one_smul] using
      hu.field.1.add (hv.field.1.smul (-1))
  · filter_upwards [hu.field.2.1, hv.field.2.1] with x hx hy
    rw [Matrix.trace_sub, hx, hy, sub_zero]
  · filter_upwards [hu.odd, hv.odd] with r hr hs
    rw [hr, hs]
    abel
  · have h1 := hu.field.2.2 0
    have h2 := hv.field.2.2 0
    rw [hS.2, hS.center_eq ha] at h1 h2
    filter_upwards [h1, h2] with x hx hy
    calc
      u x - v x = ((γ * x 1) • basisVec 0 + u x) -
          ((γ * x 1) • basisVec 0 + v x) := by abel
      _ = cross3 (o - p) (x - c) := by
        rw [hx, hy, mid_cross_sub]
        abel
private lemma mid_spin_difference {l a t : ℝ} {c : E3}
    (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2)
    {w : E3 → E3} {G : E3 → M3} {o : E3} (hw : MidField l a c w G o)
    (ht : 0 ≤ t) (hsmall : ∫ x in slabCell l l l, frob (G x) (G x) ≤ a ^ 3 * t ^ 2) :
    ‖o‖ ≤ t := by
  have hl' : 0 < l := by linarith
  have hk : ∫ x in slabCell l l l, frob (G x) (G x) = 2 * midE l G G :=
    slab_korn hl' hl' hl' hw.slab hw.div
  have ho := hw.om_bound ha hl hc
  have hn : 0 ≤ a ^ 3 * ‖o‖ ^ 2 := by positivity
  rw [hk] at hsmall
  apply le_of_sq_le_sq _ ht
  apply le_of_mul_le_mul_left _ (pow_pos ha 3)
  linarith only [ho, hn, hsmall]
private lemma mid_spin_compare {K C γ a l : ℝ} {v : E3}
    (hK : 0 < K) (hC : Real.sqrt K ≤ C) (hγ : 0 < γ) (ha : 0 < a) (hl : 0 < l)
    (h : ‖v‖ ^ 2 ≤ K * γ ^ 2 * a ^ 3 / l ^ 3) :
    ‖v‖ ≤ C * γ * (a / l) ^ (3 / 2 : ℝ) := by
  have hp : ((a / l) ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 / l ^ 3 := by
    rw [sq, ← Real.rpow_add (div_pos ha hl),
      show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow]
  have hs : ‖v‖ ^ 2 ≤ (Real.sqrt K * γ * (a / l) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, hp, ← mul_div_assoc]
    exact h
  calc
    ‖v‖ ≤ Real.sqrt K * γ * (a / l) ^ (3 / 2 : ℝ) :=
      le_of_sq_le_sq hs (by positivity)
    _ ≤ C * γ * (a / l) ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hγ.le) (by positivity)
private lemma mid_dual_mono {D : Set E3} {f : E3 → E3} {b d : ℝ}
    (h : DualNormLe D f b) (hbd : b ≤ d) : DualNormLe D f d := by
  intro w G hw
  exact (h w G hw).trans (mul_le_mul_of_nonneg_right hbd (Real.sqrt_nonneg _))
private lemma mid_small_error {M b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    ∃ e > 0, M * (e + e ^ 2) ≤ b := by
  let e := min 1 (b / (2 * M))
  have he : 0 < e := lt_min zero_lt_one (div_pos hb (by positivity))
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e * (2 * M) ≤ b :=
    (le_div_iff₀ (by positivity : 0 < 2 * M)).mp (min_le_right _ _)
  have hesq : e ^ 2 ≤ e := by nlinarith
  refine ⟨e, he, ?_⟩
  calc
    M * (e + e ^ 2) ≤ M * (e + e) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hesq) hM.le
    _ = e * (2 * M) := by ring
    _ ≤ b := he2
private lemma mid_re_lt {γ a μ r s : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hμ : 0 < μ)
    (h : r * γ * a ^ 2 / μ < s * γ * a ^ 2 / μ) : r < s := by
  by_contra! hsr
  apply h.not_ge
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsr hγ.le)
      (sq_nonneg a)) hμ.le
/-- For every `L > 1` there is a constant `C` such that for every cell with `ℓ > 4La` and all small
Reynolds numbers there is a steady co-moving flow. It is the only one near the Stokes flow. As
`Re_p → 0` the relative convective force tends to that of the Stokes flow in the cell, which differs from
that of the isolated sphere by at most `C (a/ℓ)^{3/2} γ² a^{7/2}` in the dual norm of the shell, and the
spin of the Stokes flow differs from `-γ/2` by at most `C γ (a/ℓ)^{3/2}`. -/
theorem lem5_midplane {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a γ μ l : ℝ) (S : SlabArrangement l l l 1) (c : E3), 0 < a → 0 < γ → 0 < μ →
      4 * L * a < l → IsMidplane S a c →
      ∃ Re0 > 0, ∃ (ut : ℝ → E3 → E3) (Gt : ℝ → E3 → M3) (om : ℝ → E3),
        (∀ ρ, 0 ≤ ρ → ρ * γ * a ^ 2 / μ < Re0 → IsSteadyMidplaneFlow S c μ γ ρ (ut ρ) (Gt ρ) (om ρ)) ∧
        (∃ δ > 0, ∀ ρ, 0 ≤ ρ → ρ * γ * a ^ 2 / μ < Re0 → ∀ vt Gv ov,
          IsSteadyMidplaneFlow S c μ γ ρ vt Gv ov →
          dissip μ S.fluid (fun x => Gv x - Gt 0 x) < δ → vt =ᵐ[volume] ut ρ) ∧
        S.IsStokesReference μ γ (ut 0) (Gt 0) ∧
        ‖om 0 + (γ / 2) • basisVec 2‖ ≤ C * γ * (a / l) ^ (3 / 2 : ℝ) ∧
        DualNormLe (shell a L)
          (fun r => midConvect γ l c (ut 0) (Gt 0) r - convect (uIso γ a) (uIso γ a) r)
          (C * (a / l) ^ (3 / 2 : ℝ) * (γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧
        ∀ ε > 0, ∃ Re1 > 0, ∀ ρ, 0 ≤ ρ → ρ * γ * a ^ 2 / μ < Re1 →
          DualNormLe (shell a L)
            (fun r => midConvect γ l c (ut ρ) (Gt ρ) r - midConvect γ l c (ut 0) (Gt 0) r)
            (ε * (γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧ ‖om ρ - om 0‖ ≤ ε * γ := by
  obtain ⟨K, hK, hcompare⟩ := mid_compare
  obtain ⟨B, hB, hdual⟩ := mid_dual_stokes hL K hK
  let C := max K (max B (Real.sqrt K))
  have hC : 0 < C := lt_of_lt_of_le hK (le_max_left _ _)
  have hBC : B ≤ C := (le_max_left B (Real.sqrt K)).trans (le_max_right _ _)
  have hKC : Real.sqrt K ≤ C :=
    (le_max_right B (Real.sqrt K)).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro a γ μ l S c ha hγ hμ hl hS
  have hl4 : 4 * a < l := by
    have hlt : 4 * a < 4 * L * a := by
      nlinarith [mul_pos (sub_pos.mpr hL) ha]
    exact hlt.trans hl
  have hl' : 0 < l := by linarith
  obtain ⟨ρ₀, hρ₀, ut, Gt, om, hsol, huniq, hcont⟩ :=
    mid_branch hS ha hl4 hμ hγ
  have hzero := hsol 0 le_rfl hρ₀
  obtain ⟨d, D, hd, _, heq, hD, hspin⟩ :=
    hcompare a l γ μ c S (ut 0) (Gt 0) (om 0) ha hl4 hγ hμ hS hzero
  refine ⟨ρ₀ * γ * a ^ 2 / μ, by positivity, ut, Gt, om, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ hr
    exact mid_to_steady hS ha hl4 (hsol ρ hρ (mid_re_lt hγ ha hμ hr))
  · obtain ⟨δ, hδ, huniq'⟩ := huniq
    refine ⟨δ, hδ, ?_⟩
    intro ρ hρ hr vt Gv ov hv hnear
    exact huniq' ρ hρ (mid_re_lt hγ ha hμ hr) vt Gv ov
      (steady_to_mid hS ha hv) hnear
  · exact steady_zero_stokes (mid_to_steady hS ha hl4 hzero)
  · exact mid_spin_compare hK hKC hγ ha hl' hspin
  · have hd0 := hdual a l γ c (ut 0) d (Gt 0) D ha hl hγ hS.1
      hzero.field.1 hd heq hD
    exact mid_dual_mono hd0 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (by positivity)) (by positivity))
  · intro ε hε
    obtain ⟨M, hM, hdiff⟩ :=
      mid_dual_diff (γ := γ) hL ha hl hS.1 hzero.field.1
    obtain ⟨e, he, heb⟩ := mid_small_error hM
      (by positivity : 0 < ε * (γ ^ 2 * a ^ (7 / 2 : ℝ)))
    obtain ⟨ρ₁, hρ₁, hsmall⟩ :=
      hcont (min (e ^ 2) (a ^ 3 * (ε * γ) ^ 2)) (by positivity)
    refine ⟨min ρ₀ ρ₁ * γ * a ^ 2 / μ, by positivity, ?_⟩
    intro ρ hρ hr
    have hr' : ρ < min ρ₀ ρ₁ := mid_re_lt hγ ha hμ hr
    obtain ⟨hr₀, hr₁⟩ := lt_min_iff.mp hr'
    have hu := hsol ρ hρ hr₀
    obtain ⟨hgrad, hgrad'⟩ := le_min_iff.mp (hsmall ρ hρ hr₁)
    constructor
    · exact mid_dual_mono (hdiff (ut ρ) (Gt ρ) e he.le hu.field.1 hgrad) heb
    · exact mid_spin_difference ha hl4 hS.1 (mid_difference_field hS ha hu hzero)
        (mul_pos hε hγ).le hgrad'
end SuspensionViscosity