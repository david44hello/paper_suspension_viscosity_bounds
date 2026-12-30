-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.SlipLimit
public import SuspensionViscosity.Proofs.Lattice

/-!
# Theorem 2 (ii): with slip the viscosity can lie below the harmonic bound
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology Stresslet
open scoped Matrix ContDiff RealInnerProductSpace Pointwise

-- B is the uncorrected two-sphere gradient and H is its correction.
private structure TrialEstimates (S : SphereCell 2) (d : ℝ) (E : M3)
    (u : E3 → E3) (B H : E3 → M3) : Prop where
  field : S.IsFluidField u (fun x => B x + H x) (fun _ => radialTrace E)
  div : ∀ᵐ x ∂(volume.restrict S.fluid), (B x + H x).trace = 0
  mean : ∀ i, ∫ x in S.fluid, u x i = 0
  l2_B : ∀ i j, MemLp (fun x => B x i j) 2 (volume.restrict S.fluid)
  l2_H : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S.fluid)
  affine :
    dissipB 1 S.fluid (fun _ => E) (fun x => B x + H x) ≤
      particleEnergy E * (2 / 5)
  base :
    dissip 1 S.fluid B ≤
      particleEnergy E * (6 / 5 + 3 / 10 * (1 / d ^ 3))
  interaction :
    dissipB 1 S.fluid B H ≤
      particleEnergy E * (-(1 / 2) * (1 / d ^ 3))
  correction :
    dissip 1 S.fluid H ≤
      particleEnergy E * (1 / 10 * (1 / d ^ 3))

/-! ### Periodic images -/

private def sumImages (b : Module.Basis (Fin 3) ℝ E3) (f : E3 → E3) (x : E3) : E3 :=
  ∑' m : Fin 3 → ℤ, f (x + latticeVec b m)

private theorem sumImages_per (b : Module.Basis (Fin 3) ℝ E3) (f : E3 → E3) : IsPer b (sumImages b f) := by
  intro m x
  have he := (Equiv.addLeft m).tsum_eq (fun n : Fin 3 → ℤ => f (x + latticeVec b n))
  change (∑' n, f (x + latticeVec b (m + n))) = ∑' n, f (x + latticeVec b n) at he
  simpa only [sumImages, lattice_add, add_assoc] using he

private theorem lattice_long {d : ℝ} (hd : 4 ≤ d) {m : Fin 3 → ℤ} (hm : m ≠ 0) :
    4 * d ^ 2 ≤ ‖latticeVec (pairCell d hd).b m‖ := cube_lattice_lower _ _ m hm

/-- Fields that vanish at the distance `15 d²/8` and beyond. -/
private def Inside (d : ℝ) (f : E3 → E3) : Prop := ∀ x, 15 / 8 * d ^ 2 < ‖x‖ → f x = 0

-- Near every point at most one image contributes.
private theorem one_image {d : ℝ} (hd : 4 ≤ d) (x₀ : E3) : ∃ m₀ : Fin 3 → ℤ, ∀ᶠ x in 𝓝 x₀,
    ∀ m ≠ m₀, 15 / 8 * d ^ 2 < ‖x + latticeVec (pairCell d hd).b m‖ := by
  have h0 : 0 < d := by linarith
  have hr : 0 < d ^ 2 / 8 := by positivity
  by_cases h : ∃ m₀ : Fin 3 → ℤ, ∃ y ∈ Metric.ball x₀ (d ^ 2 / 8),
      ‖y + latticeVec (pairCell d hd).b m₀‖ ≤ 15 / 8 * d ^ 2
  · obtain ⟨m₀, y, hy, hm₀⟩ := h
    refine ⟨m₀, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx m hm
    have hl := lattice_long hd (sub_ne_zero.mpr hm)
    rw [lattice_sub_vec] at hl
    have hxy : ‖x - y‖ < d ^ 2 / 4 := by
      rw [← dist_eq_norm]
      have := dist_triangle_right x y x₀
      rw [Metric.mem_ball] at hx hy
      linarith
    have h1 := norm_sub_le (x + latticeVec (pairCell d hd).b m - (y + latticeVec (pairCell d hd).b m₀)) (x - y)
    rw [show x + latticeVec (pairCell d hd).b m - (y + latticeVec (pairCell d hd).b m₀) - (x - y) =
      latticeVec (pairCell d hd).b m - latticeVec (pairCell d hd).b m₀ by abel] at h1
    have h2 := norm_sub_le (x + latticeVec (pairCell d hd).b m) (y + latticeVec (pairCell d hd).b m₀)
    linarith
  · push Not at h
    refine ⟨0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx m _
    exact h m x hx

private theorem image_local {d : ℝ} (hd : 4 ≤ d) (x₀ : E3) : ∃ m₀ : Fin 3 → ℤ, ∀ f, Inside d f →
    sumImages (pairCell d hd).b f =ᶠ[𝓝 x₀] fun x => f (x + latticeVec (pairCell d hd).b m₀) := by
  obtain ⟨m₀, h⟩ := one_image hd x₀
  refine ⟨m₀, fun f hf => ?_⟩
  filter_upwards [h] with x hx
  exact tsum_eq_single m₀ fun m hm => hf _ (hx m hm)

private theorem image_near {d : ℝ} (hd : 4 ≤ d) {x₀ : E3} (hx : ‖x₀‖ < 2 * d ^ 2) {f : E3 → E3}
    (hf : Inside d f) : sumImages (pairCell d hd).b f =ᶠ[𝓝 x₀] f := by
  have h0 : 0 < d := by linarith
  have ho : ∀ᶠ x in 𝓝 x₀, ‖x‖ < 2 * d ^ 2 := (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  filter_upwards [ho] with x hx'
  have h1 : sumImages (pairCell d hd).b f x = f (x + latticeVec (pairCell d hd).b 0) := by
    refine tsum_eq_single 0 fun m hm => hf _ ?_
    have hl := lattice_long hd hm
    have h2 := norm_sub_le (x + latticeVec (pairCell d hd).b m) x
    rw [add_sub_cancel_left] at h2
    nlinarith
  rw [h1, show latticeVec (pairCell d hd).b 0 = 0 by simp [latticeVec], add_zero]

private theorem image_smooth {d : ℝ} (hd : 4 ≤ d) {f : E3 → E3} (hf : Inside d f) (hs : Smooth f) :
    Smooth (sumImages (pairCell d hd).b f) := by
  intro k
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨m₀, h⟩ := image_local hd x
  exact ((smooth_shift hs _) k).contDiffAt.congr_of_eventuallyEq ((h f hf).mono fun y hy => congrArg (fun v : E3 => v k) hy)

private theorem image_grad {d : ℝ} (hd : 4 ≤ d) (x : E3) : ∃ m₀ : Fin 3 → ℤ, ∀ f, Inside d f → Smooth f →
    grad (sumImages (pairCell d hd).b f) x = grad f (x + latticeVec (pairCell d hd).b m₀) := by
  obtain ⟨m₀, h⟩ := image_local hd x
  exact ⟨m₀, fun f hf hs => by rw [grad_congr (h f hf), grad_shift hs]⟩

private theorem grad_per {b : Module.Basis (Fin 3) ℝ E3} {u : E3 → E3} (hu : Smooth u) (hp : IsPer b u) :
    IsPer b (grad u) := by
  intro m x
  rw [← grad_shift hu, show (fun y => u (y + latticeVec b m)) = u from funext (hp m)]

private theorem cont_cell_l2 {b : Module.Basis (Fin 3) ℝ E3} {f : E3 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (cell b)) := by
  have : IsFiniteMeasure (volume.restrict (cell b)) := ⟨by simpa using volume_cell_lt_top⟩
  have hb : Bornology.IsBounded (cell b) := by
    unfold cell
    apply ZSpan.fundamentalDomain_isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E3)).mp hb
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_cell] with x hx
  exact hC x (hR hx)

private theorem smooth_h1per {b : Module.Basis (Fin 3) ℝ E3} {u : E3 → E3} (hu : Smooth u) (hp : IsPer b u) :
    IsH1Per b u (grad u) where
  weak :=
    { locInt_u := fun i => (hu i).continuous.locallyIntegrable
      locInt_G := fun i j => (grad_smooth hu i j).continuous.locallyIntegrable
      parts := by
        intro φ hφ hc i j
        have h0 := integral_pd_zero ((hu i).mul hφ) hc.mul_left j
        have h1 : ∀ x, pd j (fun y => u y i * φ y) x = u x i * pd j φ x + φ x * pd j (fun y => u y i) x :=
          pd_mul (hu i) hφ j
        have i1 : Integrable (fun x => u x i * pd j φ x) volume :=
          ((hu i).continuous.mul (pd_smooth hφ j).continuous).integrable_of_hasCompactSupport
            (hasCompactSupport_dirDeriv hc (basisVec j)).mul_left
        have i2 : Integrable (fun x => φ x * pd j (fun y => u y i) x) volume :=
          (hφ.continuous.mul (pd_smooth (hu i) j).continuous).integrable_of_hasCompactSupport hc.mul_right
        have h2 : (∫ x, pd j (fun y => u y i * φ y) x) = 0 := h0
        rw [integral_congr_ae (Eventually.of_forall h1), integral_add i1 i2] at h2
        have h3 : (∫ x, grad u x i j * φ x) = ∫ x, φ x * pd j (fun y => u y i) x :=
          integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        rw [h3]
        change (∫ x, u x i * pd j φ x) = _
        linarith }
  per_u := hp
  per_G := grad_per hu hp
  l2_u i := cont_cell_l2 (hu i).continuous
  l2_G i j := cont_cell_l2 (grad_smooth hu i j).continuous

/-! ### Integrals over the fluid part of the cell -/

private theorem solid_shift {d : ℝ} (hd : 4 ≤ d) {x : E3} (hx : x ∈ (pairCell d hd).solidᶜ) (m : Fin 3 → ℤ) :
    x + latticeVec (pairCell d hd).b m ∈ (pairCell d hd).solidᶜ := by
  have h := SphereCell.fluid_translate _ x hx (-m)
  rwa [lattice_neg, neg_neg] at h

private theorem center_cases (d : ℝ) (i : Fin 2) : pairCenter d i = 0 ∨ pairCenter d i = ctr d := by
  fin_cases i
  · exact Or.inl (by simp [pairCenter])
  · exact Or.inr (by simp [pairCenter, ctr, ax])

private theorem outside_solid {d : ℝ} (hd : 4 ≤ d) {x : E3} (hx : x ∈ (pairCell d hd).solidᶜ) :
    x ∈ Om (ctr d) := by
  have hz : latticeVec (pairCell d hd).b 0 = 0 := by simp [latticeVec]
  rintro (h | h)
  · refine hx (mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨0, ?_⟩⟩)
    rw [hz, add_zero]
    have h0 : (pairCell d hd).c 0 = 0 := by simp [pairCell, pairCenter]
    rw [h0]
    exact h
  · refine hx (mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨0, ?_⟩⟩)
    rw [hz, add_zero]
    have h1 : (pairCell d hd).c 1 = ctr d := by simp [pairCell, pairCenter, ctr, ax]
    rw [h1]
    exact h

private theorem solid_outside {d : ℝ} (hd : 4 ≤ d) {x : E3} (hx : x ∈ Om (ctr d)) (hn : ‖x‖ < 2 * d ^ 2) :
    x ∈ (pairCell d hd).solidᶜ := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  change x ∈ Metric.closedBall (pairCenter d i + latticeVec (pairCell d hd).b m) 1 at hm
  by_cases h0 : m = 0
  · subst h0
    rw [show latticeVec (pairCell d hd).b 0 = 0 by simp [latticeVec], add_zero] at hm
    rcases center_cases d i with hc | hc
    · rw [hc] at hm; exact hx (Or.inl hm)
    · rw [hc] at hm; exact hx (Or.inr hm)
  · have hl := lattice_long hd h0
    have hc : ‖pairCenter d i‖ ≤ d := by
      rcases center_cases d i with hc | hc
      · rw [hc, norm_zero]; linarith
      · rw [hc, ctr_norm (by linarith)]
    rw [Metric.mem_closedBall, dist_eq_norm] at hm
    have h1 := norm_sub_le (x - pairCenter d i) (x - (pairCenter d i + latticeVec (pairCell d hd).b m))
    rw [show x - pairCenter d i - (x - (pairCenter d i + latticeVec (pairCell d hd).b m)) =
      latticeVec (pairCell d hd).b m by abel] at h1
    have h2 := norm_sub_le x (pairCenter d i)
    nlinarith

private theorem unfold_integral {d : ℝ} (hd : 4 ≤ d) {F f : E3 → ℝ} (hF : IsPer (pairCell d hd).b F)
    (h1 : ∀ x, ‖x‖ < 2 * d ^ 2 → F x = f x)
    (h2 : ∀ x, (∀ m, 2 * d ^ 2 ≤ ‖x + latticeVec (pairCell d hd).b m‖) → F x = 0)
    (h3 : ∀ x, 2 * d ^ 2 ≤ ‖x‖ → f x = 0) :
    ∫ x in (pairCell d hd).fluid, F x = ∫ x in Om (ctr d), f x := by
  let S := pairCell d hd
  let L := (Submodule.span ℤ (Set.range S.b)).toAddSubgroup
  let Q : Set E3 := Metric.ball 0 (2 * d ^ 2) ∩ S.solidᶜ
  have hQ : MeasurableSet Q := Metric.isOpen_ball.measurableSet.inter S.measurableSet_solid.compl
  have hdis : ∀ g : L, g ≠ 0 → Disjoint Q (g +ᵥ Q) := by
    intro g hg
    rw [Set.disjoint_left]
    intro x hx hy
    rw [mem_vadd_set_iff_neg_vadd_mem] at hy
    obtain ⟨m, hm⟩ := exists_latticeVec g
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hg
      ext1
      rw [hm]
      simp [latticeVec]
    have hl := lattice_long hd hm0
    have e1 : ‖x‖ < 2 * d ^ 2 := by simpa using hx.1
    have e2 : ‖-(g : E3) + x‖ < 2 * d ^ 2 := by
      have h := hy.1
      rw [Metric.mem_ball, dist_zero_right] at h
      exact h
    have h4 := norm_sub_le x (-(g : E3) + x)
    rw [show x - (-(g : E3) + x) = (g : E3) by abel, hm] at h4
    rw [hm] at e2
    linarith
  have horb (x : E3) : x ∈ orbit L Q ↔ ∃ m, x + latticeVec S.b m ∈ Q := by
    simp only [orbit, mem_iUnion, mem_vadd_set_iff_neg_vadd_mem]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨m, hm⟩ := exists_latticeVec g
      refine ⟨-m, ?_⟩
      rw [lattice_neg, ← hm, add_comm]
      exact hg
    · rintro ⟨m, hm⟩
      refine ⟨-⟨latticeVec S.b m, latticeVec_mem m⟩, ?_⟩
      rw [neg_neg]
      change latticeVec S.b m + x ∈ Q
      rwa [add_comm]
  have hback {x : E3} {m : Fin 3 → ℤ} (hx : x + latticeVec S.b m ∈ S.solidᶜ) : x ∈ S.solidᶜ := by
    have h := solid_shift hd hx (-m)
    rwa [lattice_neg, add_neg_cancel_right] at h
  have hsub : cell S.b ∩ orbit L Q ⊆ S.fluid := by
    rintro x ⟨hc, ho⟩
    obtain ⟨m, hm⟩ := (horb x).mp ho
    exact ⟨hc, hback hm.2⟩
  have e1 : (∫ x in S.fluid, F x) = ∫ x in cell S.b ∩ orbit L Q, F x := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero S.measurableSet_fluid hsub
    rintro x ⟨hx, hn⟩
    apply h2
    intro m
    by_contra! hlt
    exact hn ⟨hx.1, (horb x).mpr ⟨m, by simpa using hlt, solid_shift hd hx.2 m⟩⟩
  have e2 := (setIntegral_orbit (Λ := L) isAddFundamentalDomain_cell measurableSet_cell hQ hdis
    (f := F) hF.vadd).2
  have e3 : (∫ x in Q, F x) = ∫ x in Q, f x :=
    setIntegral_congr_fun hQ fun x hx => h1 x (by simpa using hx.1)
  have e4 : (∫ x in Om (ctr d), f x) = ∫ x in Q, f x := by
    have hQs : Q ⊆ Om (ctr d) := fun x hx => outside_solid hd hx.2
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero (om_measurable _) hQs
    rintro x ⟨hx, hn⟩
    apply h3
    by_contra! hlt
    exact hn ⟨by simpa using hlt, solid_outside hd hx hlt⟩
  change (∫ x in S.fluid, F x) = _
  rw [e1, e2, e3, e4]

/-! ### The mean value -/

private theorem psi_even (x : E3) : psi (-x) = psi x := by
  have hk : Stresslet.ker 3 (-x) = Stresslet.ker 3 x := by simp only [Stresslet.ker, eta, norm_neg]
  ext k
  fin_cases k <;> simp [psi, hk]

private theorem cut_even (R : ℝ) (x : E3) : cut R (-x) = cut R x := by
  simp only [cut, norm_neg]

private theorem phi_even (R : ℝ) (x : E3) : phi R (-x) = phi R x := by
  simp only [phi, cut_even, psi_even]

private theorem loc_even (t : ℝ) (x : E3) : loc t (-x) = loc (-t) x := by
  simp only [loc, cut_even]
  rw [show -x + t • ax = -(x + (-t) • ax) by rw [neg_smul]; abel, psi_even]

private theorem flip₁ (d : ℝ) (x : E3) : ctr d - x = -(x + (-d) • ax) := by
  rw [ctr, neg_smul]; abel

private theorem flip₂ (d : ℝ) (x : E3) : ctr d - x + (-d) • ax = -x := by
  rw [ctr, neg_smul]; abel

private theorem Ab_flip (d : ℝ) (x : E3) : Stresslet.Ab d (ctr d - x) = Stresslet.Ab d x := by
  unfold Stresslet.Ab
  rw [flip₂, phi_even, flip₁, phi_even, add_comm]

private theorem Ah_flip (d : ℝ) (x : E3) : Ah d (ctr d - x) = Ah d x := by
  unfold Ah
  rw [flip₂, loc_even, flip₁, loc_even, neg_neg, add_comm]

private theorem curl_flip {A : E3 → E3} (hA : Smooth A) {c : E3} (h : ∀ x, A (c - x) = A x) (x : E3) :
    curl A (c - x) = -curl A x := by
  have he : A = fun y => (1 : ℝ) • A ((-1 : ℝ) • y + c) := by
    funext y
    rw [one_smul, neg_one_smul, neg_add_eq_sub, h]
  have h1 := curl_affine hA 1 (-1) c x
  rw [← he, one_mul, neg_one_smul, neg_one_smul, neg_add_eq_sub] at h1
  rw [h1, neg_neg]

private theorem image_flip (b : Module.Basis (Fin 3) ℝ E3) {f : E3 → E3} {c : E3}
    (h : ∀ x, f (c - x) = -f x) (x : E3) : sumImages b f (c - x) = -sumImages b f x := by
  let e : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  change (∑' m, f (c - x + latticeVec b m)) = -(∑' m, f (x + latticeVec b m))
  rw [← e.tsum_eq (fun m => f (c - x + latticeVec b m)), ← tsum_neg]
  apply tsum_congr
  intro m
  change f (c - x + latticeVec b (-m)) = -f (x + latticeVec b m)
  rw [lattice_neg, show c - x + -latticeVec b m = c - (x + latticeVec b m) by abel, h]

/-! ### The trial flow -/

private theorem trace_shear {n : E3} (hn : ‖n‖ = 1) : wav n = radialTrace shear n := by
  ext k
  rw [wav_far (far_of_one_le hn.ge), wavE, ker_unit hn, radialTrace, shear_quad, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem trial_estimates_eventually :
    ∃ D : ℝ, ∀ d ≥ D, ∀ hd : 4 ≤ d,
      ∃ u B H, TrialEstimates (pairCell d hd) d shear u B H := by
  obtain ⟨D, hD8, hD⟩ := trial_energies
  refine ⟨D, fun d hdD hd => ?_⟩
  have hd8 : 8 ≤ d := hD8.trans hdD
  have h0 : 0 < d := by linarith
  obtain ⟨en1, en2, en3⟩ := hD d hdD
  let S := pairCell d hd
  let ub := sumImages S.b (Ub d)
  let uh := sumImages S.b (Uh d)
  have ib : Inside d (Ub d) := fun x hx => (Ub_outside hd8 hx).1
  have ih : Inside d (Uh d) := fun x hx => (Uh_outside hd8 hx).1
  have sb : Smooth ub := image_smooth hd ib (Ub_smooth d)
  have sh : Smooth uh := image_smooth hd ih (Uh_smooth d)
  have pb : IsPer S.b ub := sumImages_per _ _
  have ph : IsPer S.b uh := sumImages_per _ _
  have su : Smooth fun x => ub x + uh x := smooth_add sb sh
  have pu : IsPer S.b fun x => ub x + uh x := fun m x => congrArg₂ (· + ·) (pb m x) (ph m x)
  have gu : grad (fun x => ub x + uh x) = fun x => grad ub x + grad uh x := funext (grad_add sb sh)
  have hsub : volume.restrict S.fluid ≤ volume.restrict (cell S.b) := Measure.restrict_mono diff_subset le_rfl
  have hlt : d + 1 < 2 * d ^ 2 := by nlinarith
  have hext : S.SmoothExtension (fun x => ub x + uh x) (fun x => grad ub x + grad uh x)
      (fun _ => radialTrace shear) := by
    refine ⟨gu ▸ smooth_h1per su pu, fun k => (su k).of_le (by simp), fun x k j => ?_, fun i ν => ?_⟩
    · have h := congrFun gu x
      exact congrFun (congrFun h k) j
    · have hn : ‖(ν : E3)‖ = 1 := by simpa using ν.2
      have hx : S.c i + S.a i • (ν : E3) = pairCenter d i + (ν : E3) := by
        change pairCenter d i + (1 : ℝ) • (ν : E3) = _
        rw [one_smul]
      have hcn : ‖pairCenter d i + (ν : E3)‖ < 2 * d ^ 2 := by
        refine (norm_add_le _ _).trans_lt ?_
        rw [hn]
        rcases center_cases d i with hc | hc
        · rw [hc, norm_zero]; linarith
        · rw [hc, ctr_norm h0.le]; exact hlt
      change ub _ + uh _ = _
      rw [hx, show ub (pairCenter d i + (ν : E3)) = Ub d _ from (image_near hd hcn ib).self_of_nhds,
        show uh (pairCenter d i + (ν : E3)) = Uh d _ from (image_near hd hcn ih).self_of_nhds, ← trace_shear hn]
      rcases center_cases d i with hc | hc
      · rw [hc, zero_add, (Ub_sphere hd8 hn).1, (Uh_sphere hd8 hn).1]; abel
      · rw [hc, (Ub_sphere hd8 hn).2, (Uh_sphere hd8 hn).2]; abel
  have hen {f g : E3 → E3} (hf : Inside d f) (hg : Inside d g) (sf : Smooth f) (sg : Smooth g)
      (hg0 : ∀ x, 15 / 8 * d ^ 2 < ‖x‖ → grad g x = 0) :
      ∫ x in S.fluid, bil (grad (sumImages S.b f) x) (grad (sumImages S.b g) x) =
        ∫ x in Om (ctr d), bil (grad f x) (grad g x) := by
    have hbig {y : ℝ} (hy : 2 * d ^ 2 ≤ y) : 15 / 8 * d ^ 2 < y := by nlinarith
    apply unfold_integral hd
    · intro m x
      exact congrArg₂ bil (grad_per (image_smooth hd hf sf) (sumImages_per _ _) m x)
        (grad_per (image_smooth hd hg sg) (sumImages_per _ _) m x)
    · intro x hx
      rw [grad_congr (image_near hd hx hf), grad_congr (image_near hd hx hg)]
    · intro x hx
      obtain ⟨m, hm⟩ := image_grad hd x
      rw [hm g hg sg, hg0 _ (hbig (hx m)), bil_zero_right]
    · intro x hx
      rw [hg0 x (hbig hx), bil_zero_right]
  have gb0 : ∀ x, 15 / 8 * d ^ 2 < ‖x‖ → grad (Ub d) x = 0 := fun x hx => (Ub_outside hd8 hx).2
  have gh0 : ∀ x, 15 / 8 * d ^ 2 < ‖x‖ → grad (Uh d) x = 0 := fun x hx => (Uh_outside hd8 hx).2
  refine ⟨fun x => ub x + uh x, grad ub, grad uh, ?_⟩
  refine
    { field := hext.fluidField
      div := ?_
      mean := ?_
      l2_B := fun i j => (cont_cell_l2 (grad_smooth sb i j).continuous).mono_measure hsub
      l2_H := fun i j => (cont_cell_l2 (grad_smooth sh i j).continuous).mono_measure hsub
      affine := (affine_pairing (S := S) (fun _ => rfl) hext).le
      base := (hen ib ib (Ub_smooth d) (Ub_smooth d) gb0).trans_le en1
      interaction := (hen ib ih (Ub_smooth d) (Uh_smooth d) gh0).trans_le en2
      correction := (hen ih ih (Uh_smooth d) (Uh_smooth d) gh0).trans_le en3 }
  · refine Eventually.of_forall fun x => ?_
    obtain ⟨m, hm⟩ := image_grad hd x
    rw [Matrix.trace_add]
    change (grad (sumImages S.b (Ub d)) x).trace + (grad (sumImages S.b (Uh d)) x).trace = 0
    rw [hm _ ib (Ub_smooth d), hm _ ih (Uh_smooth d)]
    exact (congrArg₂ (· + ·) (curl_div (Ab_smooth d) _) (curl_div (Ah_smooth d) _)).trans (add_zero 0)
  · intro i
    have hcent : pairCenter d 1 = ctr d := by simp [pairCenter, ctr, ax]
    apply periodic_odd_integral S (pairCenter d 1) (pair_fluid_reflect d hd)
    · intro m x
      exact congrArg (fun y : E3 => y i) (pu m x)
    · intro x
      rw [hcent]
      change (ub (ctr d - x) + uh (ctr d - x)) i = _
      rw [show ub (ctr d - x) = -ub x from image_flip _ (curl_flip (Ab_smooth d) (Ab_flip d)) x,
        show uh (ctr d - x) = -uh x from image_flip _ (curl_flip (Ah_smooth d) (Ah_flip d)) x, ← neg_add]
      rfl
    · have : IsFiniteMeasure (volume.restrict (cell S.b)) := ⟨by simpa using volume_cell_lt_top⟩
      exact IntegrableOn.mono_set ((cont_cell_l2 (su i).continuous).integrable (by norm_num)) diff_subset

private theorem trial_bulk_bound {S : SphereCell 2} {d : ℝ} {E : M3}
    {u : E3 → E3} {B H : E3 → M3}
    (hE : IsStrainRate E) (h : TrialEstimates S d E u B H) :
    dissip 1 S.fluid (fun x => E + (B x + H x)) ≤
      2 * frob E E * S.V * (1 - S.phi) +
        particleEnergy E * (2 - 3 / 5 * (1 / d ^ 3)) := by
  letI := SphereCell.finite_fluid_measure S
  have hc : ∀ i j, MemLp (fun _ : E3 => E i j) 2 (volume.restrict S.fluid) :=
    fun i j => memLp_const (E i j)
  have h₁ := dissip_add (μ := 1) (G := fun _ => E)
    (H := fun x => B x + H x) hc h.field.l2_G
  have h₂ := dissip_add (μ := 1) h.l2_B h.l2_H
  rw [h₁, h₂, SphereCell.constant_dissip S hE]
  linarith only [h.affine, h.base, h.interaction, h.correction]

private theorem trial_viscosity_lt {S : SphereCell 2} (ha : ∀ i, S.a i = 1)
    {d : ℝ} (hd : 4 ≤ d) {E : M3} (hE : IsStrainRate E)
    {u : E3 → E3} {B H : E3 → M3}
    (h : TrialEstimates S d E u B H)
    (hk : surfaceCost E / particleEnergy E ≤ d) :
    S.slipViscosity 1 (fun _ => d ^ 5) E (fun x => B x + H x)
      (fun _ => radialTrace E) (fun i => mulV E (S.c i)) (fun _ => 0) <
      (1 - S.phi)⁻¹ := by
  have hd' : 0 < d := by linarith
  have hA := particleEnergy_pos hE
  have hden : 0 < 2 * frob E E * S.V :=
    mul_pos (mul_pos (by norm_num) hE.ne_zero) S.V_pos
  have hs := surface_cost_small hA hd hk
  have hb := trial_bulk_bound hE h
  have hp := particleEnergy_eq ha E
  have hg : 0 < particleEnergy E * (1 / d ^ 3) :=
    mul_pos hA (by positivity)
  apply lt_of_lt_of_le _ (SphereCell.one_add_phi_le S)
  unfold SphereCell.slipViscosity
  rw [div_lt_iff₀ hden]
  unfold SphereCell.slipDissip
  rw [trial_surface_cost ha hd' E]
  linarith only [hs, hb, hp, hg]

/-- With positive slip the bound `μ₀ (1 - φ)⁻¹` can fail: for all large `d` there are two unit spheres
at distance `d` in a cubic cell of side `4d²`, with slip length `d⁵`, and an admissible flow whose
dissipation is below that of the bound. So every Stokes flow with slip in this cell has a viscosity
below `μ₀ (1 - φ)⁻¹`. -/
theorem thm2_ii_slip_counterexample :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ S : SphereCell 2, (∀ i, S.a i = 1) ∧ S.V = 64 * d ^ 6 ∧
      ‖S.c 1 - S.c 0‖ = d ∧ ∃ E : M3, IsStrainRate E ∧
      (∃ ut Gt tr Vel om, S.IsSlipField (fun _ => d ^ 5) E ut Gt tr Vel om ∧
        S.slipViscosity 1 (fun _ => d ^ 5) E Gt tr Vel om < (1 - S.phi)⁻¹) ∧
      ∀ μ > 0, ∀ ut Gt tr Vel om, S.IsSlipFlow μ (fun _ => d ^ 5) E ut Gt tr Vel om →
        S.slipViscosity μ (fun _ => d ^ 5) E Gt tr Vel om < μ * (1 - S.phi)⁻¹ := by
  obtain ⟨D, hD⟩ := trial_estimates_eventually
  let K := surfaceCost shear / particleEnergy shear
  refine ⟨max 4 (max D K), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro d hd
  have hd4 : 4 ≤ d := (le_max_left _ _).trans hd
  have hdD : D ≤ d :=
    (le_max_left D K).trans ((le_max_right 4 _).trans hd)
  have hdK : K ≤ d :=
    (le_max_right D K).trans ((le_max_right 4 _).trans hd)
  have hd' : 0 < d := by linarith
  obtain ⟨u, B, H, h⟩ := hD d hdD hd4
  let S := pairCell d hd4
  have ha : ∀ i, S.a i = 1 := fun _ => rfl
  have hadm := trial_admissible ha hd' h.field h.div h.mean
  have hlt := trial_viscosity_lt ha hd4 shear_strain h hdK
  have hsl : ∀ _ : Fin 2, 0 < d ^ 5 := fun _ => pow_pos hd' _
  refine ⟨S, ha, pairCell_volume d hd4, pairCell_distance d hd4,
    shear, shear_strain, ?_, ?_⟩
  · exact ⟨u, (fun x => B x + H x), (fun _ => radialTrace shear),
      (fun i => mulV shear (S.c i)), (fun _ => 0), hadm, hlt⟩
  · exact SphereCell.flow_lt_of_trial hsl shear_strain hadm hlt

end SuspensionViscosity
