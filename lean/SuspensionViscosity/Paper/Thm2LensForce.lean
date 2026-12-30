-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.BallGauss

/-!
# Theorem 2 (i): forces and torques of the stress field on the two spheres
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {g : Gap} (q : g.Profile)

private abbrev area : Measure Direction :=
  (volume : Measure E3).toSphere

open scoped Pointwise in
private def truncatedCone (s : Set Direction) : Set E3 :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' s : Set E3)

private lemma area_cone (s : Set Direction) (hs : MeasurableSet s) :
    area s = 3 * volume (truncatedCone s) := by
  norm_num [area, Measure.toSphere_apply', hs, truncatedCone, E3]

private def dirAct (e : E3 ≃ₗᵢ[ℝ] E3) (u : Direction) : Direction :=
  ⟨e (u : E3), by
    simpa only [Metric.mem_sphere, dist_zero_right, e.norm_map] using u.property⟩

private lemma dirAct_cont (e : E3 ≃ₗᵢ[ℝ] E3) : Continuous (dirAct e) := by
  have h : Continuous (fun u : Direction => e (u : E3)) :=
    e.continuous.comp continuous_subtype_val
  exact h.subtype_mk (fun u => (dirAct e u).property)

private def dirEquiv (e : E3 ≃ₗᵢ[ℝ] E3) : Direction ≃ᵐ Direction where
  toFun := dirAct e
  invFun := dirAct e.symm
  left_inv u := Subtype.ext (e.symm_apply_apply (u : E3))
  right_inv u := Subtype.ext (e.apply_symm_apply (u : E3))
  measurable_toFun := (dirAct_cont e).measurable
  measurable_invFun := (dirAct_cont e.symm).measurable

private lemma cone_preimage (e : E3 ≃ₗᵢ[ℝ] E3) (s : Set Direction) :
    truncatedCone ((dirEquiv e) ⁻¹' s) = e ⁻¹' truncatedCone s := by
  ext x
  constructor
  · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨t, ht, e (u : E3), ⟨dirEquiv e u, hu, rfl⟩,
      (map_smul e t (u : E3)).symm⟩
  · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, heq⟩
    refine ⟨t, ht, e.symm (u : E3), ⟨(dirEquiv e).symm u, ?_, rfl⟩, ?_⟩
    · change dirEquiv e ((dirEquiv e).symm u) ∈ s
      simpa using hu
    · apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact heq

private lemma dirEquiv_preserving (e : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (dirEquiv e) area area := by
  have hvol (s : Set E3) : volume (e ⁻¹' s) = volume s := by
    calc
      volume (e ⁻¹' s) = (Measure.map e (volume : Measure E3)) s :=
        (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.map_apply
          (volume : Measure E3) s).symm
      _ = volume s := by rw [e.measurePreserving.map_eq]
  refine ⟨(dirEquiv e).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (dirEquiv e).measurable hs,
    area_cone _ ((dirEquiv e).measurable hs), area_cone _ hs,
    cone_preimage, hvol]

private def axisFlip (v x : E3) : E3 :=
  (2 * ⟪x, v⟫) • v - x

private lemma axisFlip_involutive (v : E3) (hv : ‖v‖ = 1) :
    Function.Involutive (axisFlip v) := by
  intro x
  have h : ⟪axisFlip v x, v⟫ = ⟪x, v⟫ := by
    rw [axisFlip, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv]
    ring
  change (2 * ⟪axisFlip v x, v⟫) • v - axisFlip v x = x
  rw [h, axisFlip, sub_sub_cancel]

private def flipIso (v : E3) (hv : ‖v‖ = 1) : E3 ≃ₗᵢ[ℝ] E3 where
  toLinearEquiv :=
    { toFun := axisFlip v
      invFun := axisFlip v
      left_inv := axisFlip_involutive v hv
      right_inv := axisFlip_involutive v hv
      map_add' := by
        intro x y
        unfold axisFlip
        rw [inner_add_left]
        module
      map_smul' := by
        intro c x
        change axisFlip v (c • x) = c • axisFlip v x
        unfold axisFlip
        rw [real_inner_smul_left]
        module }
  norm_map' := by
    intro x
    change ‖axisFlip v x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hc : ⟪v, x⟫ = ⟪x, v⟫ := real_inner_comm x v
    rw [axisFlip, norm_sub_sq_real, real_inner_smul_left, hc,
      norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
    ring

private lemma sphere_flip (v : E3) (hv : ‖v‖ = 1) (f : E3 → ℝ) :
    (∫ u : Direction, f ((2 * ⟪(u : E3), v⟫) • v - (u : E3)) ∂area) =
      ∫ u : Direction, f (u : E3) ∂area := by
  let e := flipIso v hv
  exact (dirEquiv_preserving e).integral_comp
    (dirEquiv e).measurableEmbedding (fun u : Direction => f (u : E3))

private lemma sphere_swap (v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne : v + w ≠ 0) (f : ℝ → ℝ) :
    (∫ u : Direction, f ⟪(u : E3), v⟫ ∂area) =
      ∫ u : Direction, f ⟪(u : E3), w⟫ ∂area := by
  let n := ‖v + w‖⁻¹ • (v + w)
  have hp := norm_ne_zero_iff.mpr hne
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hp]
  have hsq : 2 * ⟪v + w, v⟫ = ‖v + w‖ ^ 2 := by
    have hc : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm v w
    rw [inner_add_left, real_inner_self_eq_norm_sq, hc, norm_add_sq_real, hv, hw]
    ring
  have hnv : 2 * ⟪n, v⟫ = ‖v + w‖ := by
    unfold n
    rw [real_inner_smul_left, mul_left_comm, hsq]
    field_simp
  have heq (x : E3) :
      ⟪(2 * ⟪x, n⟫) • n - x, v⟫ = ⟪x, w⟫ := by
    rw [inner_sub_left, real_inner_smul_left,
      mul_right_comm (2 : ℝ) ⟪x, n⟫ ⟪n, v⟫, hnv]
    unfold n
    rw [real_inner_smul_right, inner_add_right]
    field_simp
    <;> ring
  have h := sphere_flip n hn (fun x => f ⟪x, v⟫)
  simpa only [heq] using h.symm

private lemma sphere_height (v : E3) (hv : ‖v‖ = 1) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1 : ℝ) 1))) :
    (∫ u : Direction, f ⟪(u : E3), v⟫ ∂area) =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, f t :=
  integral_height v hv hf

private def arc (a s : ℝ) : ℝ := Real.sqrt (a ^ 2 - s ^ 2)

private def axisCenter (g : Gap) (d : ℝ) : E3 := g.p + d • g.n

private def level (a d e s : ℝ) : ℝ := d + e * arc a s

private def patch (g : Gap) (a d e : ℝ) : Set E3 :=
  {x | g.r x < g.R ∧ g.z x = level a d e (g.r x)}

private lemma arc_cont (a : ℝ) : Continuous (arc a) := by
  unfold arc
  fun_prop

private lemma arc_nonneg (a s : ℝ) : 0 ≤ arc a s :=
  Real.sqrt_nonneg _

private lemma arc_arg_pos {a R s : ℝ} (ha : R < a) (hs : s ∈ Icc 0 R) :
    0 < a ^ 2 - s ^ 2 := by
  have hsa := lt_of_le_of_lt hs.2 ha
  have h₁ : 0 < a - s := sub_pos.mpr hsa
  have h₂ : 0 < a + s := by linarith [hs.1]
  nlinarith [mul_pos h₁ h₂]

private lemma arc_pos {a R s : ℝ} (ha : R < a) (hs : s ∈ Icc 0 R) :
    0 < arc a s :=
  Real.sqrt_pos.2 (arc_arg_pos ha hs)

private lemma arc_sq {a R s : ℝ} (ha : R < a) (hs : s ∈ Icc 0 R) :
    arc a s ^ 2 = a ^ 2 - s ^ 2 :=
  Real.sq_sqrt (arc_arg_pos ha hs).le

private lemma arc_deriv {a R s : ℝ} (ha : R < a) (hs : s ∈ Icc 0 R) :
    HasDerivAt (arc a) (-s / arc a s) s := by
  have h := ((hasDerivAt_const s (a ^ 2)).sub
    ((hasDerivAt_id' s).pow 2)).sqrt (arc_arg_pos ha hs).ne'
  convert h using 1
  · rfl
  · unfold arc
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring

private lemma rad_perp (g : Gap) (x : E3) : ⟪g.rad x, g.n⟫ = 0 := by
  rw [Gap.rad, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, g.n_unit]
  simp [Gap.z]

private lemma center_decomp (g : Gap) (d : ℝ) (x : E3) :
    x - axisCenter g d = g.rad x + (g.z x - d) • g.n := by
  unfold axisCenter Gap.rad
  module

private lemma center_height (g : Gap) (d a : ℝ) (u : E3) :
    g.z (axisCenter g d + a • u) = d + a * ⟪u, g.n⟫ := by
  unfold Gap.z axisCenter
  rw [show g.p + d • g.n + a • u - g.p = d • g.n + a • u by abel]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, g.n_unit]
  ring

private lemma center_rad (g : Gap) (d a : ℝ) (u : E3) :
    g.rad (axisCenter g d + a • u) =
      a • u - (a * ⟪u, g.n⟫) • g.n := by
  rw [Gap.rad, center_height]
  unfold axisCenter
  module

private lemma center_radius_sq (g : Gap) (d a : ℝ) (u : Direction) :
    g.r (axisCenter g d + a • (u : E3)) ^ 2 +
      (a * ⟪(u : E3), g.n⟫) ^ 2 = a ^ 2 := by
  let x := axisCenter g d + a • (u : E3)
  have hu : ‖(u : E3)‖ = 1 := by
    simpa [Metric.mem_sphere] using u.property
  have hx : x - axisCenter g d = a • (u : E3) := by
    dsimp [x]
    abel
  have hz : g.z x - d = a * ⟪(u : E3), g.n⟫ := by
    dsimp [x]
    rw [center_height]
    ring
  have h := congrArg (fun y : E3 => ‖y‖ ^ 2) (center_decomp g d x)
  change ‖x - axisCenter g d‖ ^ 2 =
    ‖g.rad x + (g.z x - d) • g.n‖ ^ 2 at h
  rw [hx, hz, norm_add_sq_real, real_inner_smul_right, rad_perp,
    norm_smul, norm_smul, hu, g.n_unit] at h
  simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero] at h
  change ‖g.rad x‖ ^ 2 + (a * ⟪(u : E3), g.n⟫) ^ 2 = a ^ 2
  linarith

private lemma cutoff {a R s t : ℝ} (hR : 0 < R) (ha : R < a)
    (hs : 0 ≤ s) (h : s ^ 2 + (a * t) ^ 2 = a ^ 2) :
    (s < R ∧ a * t = arc a s) ↔ t ∈ Ioc (arc a R / a) 1 := by
  have ha₀ := hR.trans ha
  have hR₂ := arc_sq ha (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩)
  have hR₀ := arc_nonneg a R
  rw [mem_Ioc, div_lt_iff₀ ha₀, mul_comm t a]
  constructor
  · rintro ⟨hsR, ht⟩
    have ht₀ : 0 ≤ a * t := by rw [ht]; exact arc_nonneg _ _
    constructor
    · apply (sq_lt_sq₀ hR₀ ht₀).mp
      have hlt := (sq_lt_sq₀ hs hR.le).mpr hsR
      linarith
    · apply le_of_mul_le_mul_left _ ha₀
      rw [mul_one]
      apply (sq_le_sq₀ ht₀ ha₀.le).mp
      nlinarith [sq_nonneg s]
  · rintro ⟨ht, _⟩
    have ht₀ : 0 ≤ a * t := hR₀.trans ht.le
    constructor
    · apply (sq_lt_sq₀ hs hR.le).mp
      have hlt := (sq_lt_sq₀ hR₀ ht₀).mpr ht
      linarith
    · unfold arc
      rw [show a ^ 2 - s ^ 2 = (a * t) ^ 2 by linarith,
        Real.sqrt_sq ht₀]

private lemma patch_on_sphere (g : Gap) (a d e : ℝ) (ha : g.R < a)
    (he : e = 1 ∨ e = -1) (u : Direction) :
    let x := axisCenter g d + a • (u : E3)
    let t := ⟪(u : E3), e • g.n⟫
    (x ∈ patch g a d e ↔ t ∈ Ioc (arc a g.R / a) 1) ∧
      g.r x = arc a (a * t) := by
  let x := axisCenter g d + a • (u : E3)
  let t := ⟪(u : E3), e • g.n⟫
  have ht : (a * t) ^ 2 = (a * ⟪(u : E3), g.n⟫) ^ 2 := by
    dsimp [t]
    rw [real_inner_smul_right]
    rcases he with rfl | rfl <;> ring
  have h : g.r x ^ 2 + (a * t) ^ 2 = a ^ 2 := by
    rw [ht]
    exact center_radius_sq g d a u
  have hs : 0 ≤ g.r x := norm_nonneg _
  have hz : g.z x = level a d e (g.r x) ↔ a * t = arc a (g.r x) := by
    have hx : g.z x = d + a * ⟪(u : E3), g.n⟫ := center_height g d a u
    rw [hx, level]
    dsimp [t]
    rw [real_inner_smul_right]
    rcases he with rfl | rfl <;> constructor <;> intro h' <;> linarith
  change (x ∈ patch g a d e ↔ t ∈ Ioc (arc a g.R / a) 1) ∧
    g.r x = arc a (a * t)
  constructor
  · change (g.r x < g.R ∧ g.z x = level a d e (g.r x)) ↔ _
    rw [hz]
    exact cutoff g.R_pos ha hs h
  · unfold arc
    rw [show a ^ 2 - (a * t) ^ 2 = g.r x ^ 2 by linarith,
      Real.sqrt_sq hs]

private lemma cap_substitution {a R : ℝ} (hR : 0 < R) (ha : R < a)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 R)) :
    a ^ 2 * (2 * Real.pi * ∫ t in (arc a R / a)..1, F (arc a (a * t))) =
      ∫ s in (0 : ℝ)..R, 2 * Real.pi * s * (a * F s / arc a s) := by
  let f : ℝ → ℝ := fun s => arc a s / a
  let f' : ℝ → ℝ := fun s => (-s / arc a s) / a
  let H : ℝ → ℝ := fun t => F (arc a (a * t))
  have ha₀ := hR.trans ha
  have hu : uIcc (0 : ℝ) R = Icc 0 R := uIcc_of_le hR.le
  have hd : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt f (f' s) s := by
    intro s hs
    rw [hu] at hs
    exact (arc_deriv ha hs).div_const a
  have hc : ContinuousOn f' (uIcc (0 : ℝ) R) := by
    rw [hu]
    exact (continuousOn_id.neg.div (arc_cont a).continuousOn
      (fun s hs => (arc_pos ha hs).ne')).div_const a
  have hinv : ∀ s ∈ Icc 0 R, arc a (a * f s) = s := by
    intro s hs
    dsimp [f]
    rw [mul_div_cancel₀ _ ha₀.ne']
    unfold arc at *
    rw [Real.sq_sqrt (arc_arg_pos ha hs).le,
      sub_sub_cancel, Real.sqrt_sq hs.1]
  have hH : ContinuousOn H (f '' uIcc (0 : ℝ) R) := by
    have hcomp : Continuous (fun t : ℝ => arc a (a * t)) :=
      (arc_cont a).comp (continuous_const.mul continuous_id)
    apply hF.comp hcomp.continuousOn
    rintro _ ⟨s, hs, rfl⟩
    rw [hu] at hs
    change arc a (a * f s) ∈ Icc 0 R
    rw [hinv s hs]
    exact hs
  have hsub :
      (∫ s in (0 : ℝ)..R, (H ∘ f) s * f' s) =
        ∫ t in f 0..f R, H t :=
    intervalIntegral.integral_comp_mul_deriv' hd hc hH
  have hf₀ : f 0 = 1 := by
    simp [f, arc, Real.sqrt_sq ha₀.le, ha₀.ne']
  have hfR : f R = arc a R / a := rfl
  rw [hf₀, hfR] at hsub
  change a ^ 2 * (2 * Real.pi * ∫ t in (arc a R / a)..1, H t) = _
  rw [intervalIntegral.integral_symm, ← hsub, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [hu] at hs
  have hr := (arc_pos ha hs).ne'
  change a ^ 2 * (2 * Real.pi * -(F (arc a (a * f s)) * ((-s / arc a s) / a))) =
    2 * Real.pi * s * (a * F s / arc a s)
  rw [hinv s hs]
  field_simp
  <;> ring

private lemma patch_axial (g : Gap) (a d e : ℝ) (ha : g.R < a)
    (he : e = 1 ∨ e = -1) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 g.R)) :
    sphereInt (axisCenter g d) a ((patch g a d e).indicator fun x => F (g.r x)) =
      ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * (a * F s / arc a s) := by
  let b := arc a g.R / a
  let H := (Ioc b 1).indicator (fun t : ℝ => F (arc a (a * t)))
  have hv : ‖e • g.n‖ = 1 := by
    rcases he with rfl | rfl <;> simp [g.n_unit]
  have ha₀ := g.R_pos.trans ha
  have hb : 0 ≤ b := div_nonneg (arc_nonneg _ _) ha₀.le
  have hb₁ : b ≤ 1 := by
    rw [show b = arc a g.R / a from rfl, div_le_iff₀ ha₀, one_mul]
    apply (sq_le_sq₀ (arc_nonneg _ _) ha₀.le).mp
    rw [arc_sq ha (show g.R ∈ Icc 0 g.R from ⟨g.R_pos.le, le_rfl⟩)]
    exact sub_le_self _ (sq_nonneg _)
  have heq :
      (fun u : Direction =>
        (patch g a d e).indicator (fun x => F (g.r x))
          (axisCenter g d + a • (u : E3))) =
      fun u : Direction => H ⟪(u : E3), e • g.n⟫ := by
    funext u
    obtain ⟨hm, hr⟩ := patch_on_sphere g a d e ha he u
    by_cases hx : axisCenter g d + a • (u : E3) ∈ patch g a d e
    · have ht : ⟪(u : E3), e • g.n⟫ ∈ Ioc b 1 := hm.mp hx
      unfold H
      rw [indicator_of_mem hx, indicator_of_mem ht, hr]
    · have ht : ⟪(u : E3), e • g.n⟫ ∉ Ioc b 1 := mt hm.mpr hx
      unfold H
      rw [indicator_of_notMem hx, indicator_of_notMem ht]
  have hrestrict :
      (∫ t in (-1 : ℝ)..1, H t) = ∫ t in b..1, F (arc a (a * t)) := by
    have hsub : Ioc b 1 ⊆ Ioc (-1 : ℝ) 1 := by
      intro t ht
      exact ⟨lt_of_le_of_lt (by linarith : -1 ≤ b) ht.1, ht.2⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le hb₁]
    unfold H
    rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  have hmeas : AEStronglyMeasurable H (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine AEStronglyMeasurable.restrict ?_
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine hF.comp ((arc_cont a).comp (continuous_const.mul continuous_id)).continuousOn ?_
    intro t ht
    refine ⟨arc_nonneg _ _, ?_⟩
    have h1 : arc a g.R < a * t := by
      have := (div_lt_iff₀ ha₀).mp ht.1
      linarith
    have h2 := arc_sq ha (show g.R ∈ Icc 0 g.R from ⟨g.R_pos.le, le_rfl⟩)
    have h3 := arc_nonneg a g.R
    refine Real.sqrt_le_iff.mpr ⟨g.R_pos.le, ?_⟩
    nlinarith
  unfold sphereInt
  rw [heq, sphere_height _ hv H hmeas, hrestrict]
  exact cap_substitution g.R_pos ha F hF

private lemma patch_odd (g : Gap) (a d e : ℝ) (G : ℝ → ℝ)
    (L : E3 → ℝ) (hL : ∀ u, L (-u) = -L u) :
    sphereInt (axisCenter g d) a ((patch g a d e).indicator
      fun x => G (g.r x) * L (g.rad x)) = 0 := by
  let X : E3 → E3 := fun u => axisCenter g d + a • u
  let T : E3 → E3 := fun u => (2 * ⟪u, g.n⟫) • g.n - u
  let f : E3 → ℝ := fun u =>
    (patch g a d e).indicator (fun x => G (g.r x) * L (g.rad x)) (X u)
  have ho : ∀ u, f (T u) = -f u := by
    intro u
    have ht : ⟪T u, g.n⟫ = ⟪u, g.n⟫ := by
      unfold T
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        g.n_unit]
      ring
    have hz : g.z (X (T u)) = g.z (X u) := by
      unfold X
      rw [center_height, center_height, ht]
    have hr : g.rad (X (T u)) = -g.rad (X u) := by
      unfold X
      rw [center_rad, center_rad, ht]
      unfold T
      module
    have hs : g.r (X (T u)) = g.r (X u) := by
      unfold Gap.r
      rw [hr, norm_neg]
    have hm : X (T u) ∈ patch g a d e ↔ X u ∈ patch g a d e := by
      simp only [patch, mem_setOf_eq, hs, hz]
    unfold f
    by_cases hx : X u ∈ patch g a d e
    · rw [indicator_of_mem (hm.mpr hx), indicator_of_mem hx, hs, hr, hL, mul_neg]
    · rw [indicator_of_notMem (mt hm.mp hx), indicator_of_notMem hx, neg_zero]
  have h := sphere_flip g.n g.n_unit f
  change (∫ u : Direction, f (T (u : E3)) ∂area) =
    ∫ u : Direction, f (u : E3) ∂area at h
  simp only [ho, integral_neg] at h
  change a ^ 2 * (∫ u : Direction, f (u : E3) ∂area) = 0
  have hz : (∫ u : Direction, f (u : E3) ∂area) = 0 := by linarith
  rw [hz, mul_zero]

private lemma radius_cont (g : Gap) : Continuous g.r := by
  unfold Gap.r Gap.rad Gap.z
  fun_prop

private lemma patch_integrable (g : Gap) (a d e : ℝ) (f : E3 → ℝ)
    (hf : ContinuousOn f {x | g.r x ∈ Icc 0 g.R}) :
    Integrable (fun u : Direction =>
      (patch g a d e).indicator f (axisCenter g d + a • (u : E3))) area := by
  let X : Direction → E3 := fun u => axisCenter g d + a • (u : E3)
  let D : Set Direction := {u | g.r (X u) ≤ g.R}
  let S := X ⁻¹' patch g a d e
  have hX : Continuous X := by
    unfold X
    fun_prop
  have hr := radius_cont g
  have hz : Continuous g.z := by
    unfold Gap.z
    fun_prop
  have hl : Continuous (level a d e) :=
    continuous_const.add (continuous_const.mul (arc_cont a))
  have hp : MeasurableSet (patch g a d e) :=
    (isOpen_lt hr continuous_const).measurableSet.inter
      (isClosed_eq hz (hl.comp hr)).measurableSet
  have hS : MeasurableSet S := hX.measurable hp
  have hD : IsCompact D :=
    (isClosed_le (hr.comp hX) continuous_const).isCompact
  have hc : ContinuousOn (fun u => f (X u)) D := by
    apply hf.comp hX.continuousOn
    intro u hu
    exact ⟨norm_nonneg _, hu⟩
  have hi : IntegrableOn (fun u => f (X u)) D area :=
    hc.integrableOn_compact hD
  have hsub : S ⊆ D := by
    intro u hu
    change X u ∈ patch g a d e at hu
    exact hu.1.le
  have heq :
      (fun u : Direction => (patch g a d e).indicator f (X u)) =
        S.indicator (fun u => f (X u)) := by
    funext u
    by_cases hu : X u ∈ patch g a d e <;> simp [S, hu]
  change Integrable (fun u : Direction => (patch g a d e).indicator f (X u)) area
  rw [heq, integrable_indicator_iff hS]
  exact hi.mono_set hsub

private lemma patch_split (g : Gap) (a d e : ℝ)
    (F G : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 g.R))
    (hG : ContinuousOn G (Icc 0 g.R)) (k : Fin 3) (f : E3 → ℝ)
    (hf : ∀ x ∈ patch g a d e,
      f x = F (g.r x) + G (g.r x) * g.rad x k) :
    sphereInt (axisCenter g d) a ((patch g a d e).indicator f) =
      sphereInt (axisCenter g d) a
        ((patch g a d e).indicator fun x => F (g.r x)) := by
  let A : E3 → ℝ := fun x => F (g.r x)
  let B : E3 → ℝ := fun x => G (g.r x) * g.rad x k
  have hA : ContinuousOn A {x | g.r x ∈ Icc 0 g.R} :=
    hF.comp (radius_cont g).continuousOn (fun _ hx => hx)
  have hB : ContinuousOn B {x | g.r x ∈ Icc 0 g.R} := by
    have hrad : Continuous (fun x => g.rad x k) := by
      unfold Gap.rad Gap.z
      fun_prop
    exact (hG.comp (radius_cont g).continuousOn
      (show MapsTo g.r {x | g.r x ∈ Icc 0 g.R} (Icc 0 g.R) from
        fun _ hx => hx)).mul hrad.continuousOn
  have hzero : sphereInt (axisCenter g d) a ((patch g a d e).indicator B) = 0 :=
    patch_odd g a d e G (fun u => u k) (by intro u; simp)
  have hadd :
      sphereInt (axisCenter g d) a ((patch g a d e).indicator f) =
        sphereInt (axisCenter g d) a ((patch g a d e).indicator A) +
        sphereInt (axisCenter g d) a ((patch g a d e).indicator B) := by
    unfold sphereInt
    rw [← mul_add, ← integral_add (patch_integrable g a d e A hA)
      (patch_integrable g a d e B hB)]
    apply congrArg (fun t : ℝ => a ^ 2 * t)
    apply integral_congr_ae
    filter_upwards with u
    let x := axisCenter g d + a • (u : E3)
    change (patch g a d e).indicator f x =
      (patch g a d e).indicator A x + (patch g a d e).indicator B x
    by_cases hx : x ∈ patch g a d e
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      exact hf x hx
    · simp [hx]
  rw [hadd, hzero, add_zero]

private def ratio (s : ℝ) : ℝ :=
  if s = 0 then q.ddP 0 else q.dP s / s

private lemma P_cont : ContinuousOn q.P (Icc 0 g.R) :=
  fun s hs => (q.hP s hs).continuousWithinAt

private lemma dP_cont : ContinuousOn q.dP (Icc 0 g.R) :=
  fun s hs => (q.hdP s hs).continuousWithinAt

private lemma zm_cont : ContinuousOn q.zm (Icc 0 g.R) :=
  fun s hs => (q.hzm s hs).continuousWithinAt

private lemma ratio_cont : ContinuousOn (ratio q) (Icc 0 g.R) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    have hc : ContinuousWithinAt (ratio q) (Icc 0 g.R \ {0}) 0 := by
      unfold ContinuousWithinAt
      rw [show ratio q 0 = q.ddP 0 by simp [ratio]]
      refine (hasDerivWithinAt_iff_tendsto_slope.mp (q.hdP 0 hs)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy₀ : y ≠ 0 := hy.2
      simp [slope_def_field, q.dP_zero, ratio, hy₀]
    have hset : insert (0 : ℝ) (Icc 0 g.R \ {0}) = Icc 0 g.R := by
      ext y
      by_cases hy : y = 0 <;> simp [hy, g.R_pos.le]
    have hc' : ContinuousWithinAt (ratio q) (insert 0 (Icc 0 g.R \ {0})) 0 :=
      continuousWithinAt_insert_self.mpr hc
    rwa [hset] at hc'
  · have hc : ContinuousWithinAt (fun y => q.dP y / y) (Icc 0 g.R) s :=
      ((dP_cont q) s hs).div continuousWithinAt_id h
    unfold ContinuousWithinAt at hc ⊢
    rw [show ratio q s = q.dP s / s by simp [ratio, h]]
    refine hc.congr' ?_
    have hn : ({0} : Set ℝ)ᶜ ∈ 𝓝 s :=
      isOpen_compl_singleton.mem_nhds h
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with y hy
    have hy₀ : y ≠ 0 := hy
    simp [ratio, hy₀]

private lemma lap_cont : ContinuousOn q.lap (Icc 0 g.R) := by
  have heq : q.lap = fun s => q.ddP s + ratio q s := by
    funext s
    by_cases hs : s = 0
    · subst s
      simp [Gap.Profile.lap, ratio, two_mul]
    · simp [Gap.Profile.lap, ratio, hs]
  rw [heq]
  exact q.cont.add (ratio_cont q)

private def shift (a d e s : ℝ) : ℝ := level a d e s - q.zm s

private def shear (a d e s : ℝ) : ℝ := shift q a d e s * ratio q s

private def normalStress (a d e s : ℝ) : ℝ :=
  -q.P s - shift q a d e s ^ 2 / 2 * q.lap s +
    shift q a d e s * q.dzm s * q.dP s

private def transverse (a d e s : ℝ) : ℝ :=
  -q.P s + shear q a d e s * (e * arc a s)

private def axial (a d e s : ℝ) : ℝ :=
  shear q a d e s * s ^ 2 + normalStress q a d e s * (e * arc a s)

private lemma shift_cont (a d e : ℝ) :
    ContinuousOn (shift q a d e) (Icc 0 g.R) :=
  (continuousOn_const.add (continuousOn_const.mul
    (arc_cont a).continuousOn)).sub (zm_cont q)

private lemma shear_cont (a d e : ℝ) :
    ContinuousOn (shear q a d e) (Icc 0 g.R) :=
  (shift_cont q a d e).mul (ratio_cont q)

private lemma normalStress_cont (a d e : ℝ) :
    ContinuousOn (normalStress q a d e) (Icc 0 g.R) :=
  ((P_cont q).neg.sub ((((shift_cont q a d e).pow 2).div_const 2).mul
    (lap_cont q))).add
      (((shift_cont q a d e).mul q.cont_dzm).mul (dP_cont q))

private lemma transverse_cont (a d e : ℝ) :
    ContinuousOn (transverse q a d e) (Icc 0 g.R) :=
  (P_cont q).neg.add ((shear_cont q a d e).mul
    (continuousOn_const.mul (arc_cont a).continuousOn))

private lemma axial_cont (a d e : ℝ) :
    ContinuousOn (axial q a d e) (Icc 0 g.R) :=
  ((shear_cont q a d e).mul (continuousOn_id.pow 2)).add
    ((normalStress_cont q a d e).mul
      (continuousOn_const.mul (arc_cont a).continuousOn))

private lemma mv_add (A B : M3) (v : E3) :
    mulV (A + B) v = mulV A v + mulV B v := by
  ext i
  change (∑ j, (A i j + B i j) * v j) =
    (∑ j, A i j * v j) + ∑ j, B i j * v j
  simp [add_mul, Finset.sum_add_distrib]

private lemma mv_sub (A B : M3) (v : E3) :
    mulV (A - B) v = mulV A v - mulV B v := by
  ext i
  change (∑ j, (A i j - B i j) * v j) =
    (∑ j, A i j * v j) - ∑ j, B i j * v j
  simp [sub_mul, Finset.sum_sub_distrib]

private lemma mv_scale (b : ℝ) (A : M3) (v : E3) :
    mulV (b • A) v = b • mulV A v := by
  ext i
  change (∑ j, b * A i j * v j) = b * ∑ j, A i j * v j
  simp [Finset.mul_sum, mul_assoc]

private lemma mv_scale_arg (b : ℝ) (A : M3) (v : E3) :
    mulV A (b • v) = b • mulV A v := by
  ext i
  change (∑ j, A i j * (b * v j)) = b * ∑ j, A i j * v j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma mv_one (v : E3) : mulV (1 : M3) v = v := by
  ext i
  change (∑ j, (1 : M3) i j * v j) = v i
  simp [Matrix.one_apply]

private lemma mv_outer (u w v : E3) :
    mulV (outer u w) v = ⟪w, v⟫ • u := by
  have hi : ⟪w, v⟫ = ∑ j, w j * v j := by
    simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
  ext i
  change (∑ j, u i * w j * v j) = ⟪w, v⟫ * u i
  rw [hi, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma patch_vector (g : Gap) (a d e : ℝ) (x : E3)
    (hx : x ∈ patch g a d e) :
    x - axisCenter g d = g.rad x + (e * arc a (g.r x)) • g.n := by
  rw [center_decomp, hx.2, level, add_sub_cancel_left]

private lemma patch_traction (a d e : ℝ) (x : E3) (hx : x ∈ patch g a d e) :
    mulV (q.stress x) (a⁻¹ • (x - axisCenter g d)) =
      a⁻¹ • (transverse q a d e (g.r x) • g.rad x +
        axial q a d e (g.r x) • g.n) := by
  let w := e * arc a (g.r x)
  have hn : ⟪g.n, g.rad x + w • g.n⟫ = w := by
    rw [inner_add_right, ← real_inner_comm g.n (g.rad x), rad_perp,
      real_inner_smul_right, real_inner_self_eq_norm_sq, g.n_unit]
    ring
  have hr : ⟪g.rad x, g.rad x + w • g.n⟫ = g.r x ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, rad_perp,
      real_inner_self_eq_norm_sq]
    simp [Gap.r]
  have hz : q.zeta x = shift q a d e (g.r x) := by
    unfold Gap.Profile.zeta shift
    rw [hx.2]
  have hzz : q.szz x = normalStress q a d e (g.r x) := by
    unfold Gap.Profile.szz normalStress
    rw [hz]
  rw [patch_vector g a d e x hx, mv_scale_arg]
  change a⁻¹ • mulV (q.stress x) (g.rad x + w • g.n) = _
  simp only [Gap.Profile.stress, mv_add, mv_sub, mv_scale, mv_one, mv_outer,
    hn, hr, hz, hzz]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
    transverse, axial, shear, w]
  by_cases hs : g.r x = 0
  · have hrad : g.rad x = 0 := norm_eq_zero.mp hs
    have hzero : g.rad x i = 0 := by simp [hrad]
    simp only [hs, hzero]
    <;> ring
  · simp only [ratio, if_neg hs]
    ring

private lemma cross_expand (u n : E3) (a w U V : ℝ) (k : Fin 3) :
    cross3 (u + w • n) (a⁻¹ • (U • u + V • n)) k =
      (a⁻¹ * (V - w * U)) * cross3 u n k := by
  fin_cases k <;> simp [cross3] <;> ring

private lemma cross_neg_left (u n : E3) (k : Fin 3) :
    cross3 (-u) n k = -cross3 u n k := by
  fin_cases k <;> simp [cross3] <;> ring

private lemma side_torque (a d e : ℝ) (k : Fin 3) :
    sphereInt (axisCenter g d) a ((patch g a d e).indicator fun x =>
      cross3 (x - axisCenter g d)
        (mulV (q.stress x) (a⁻¹ • (x - axisCenter g d))) k) = 0 := by
  let G : ℝ → ℝ := fun s =>
    a⁻¹ * (axial q a d e s - e * arc a s * transverse q a d e s)
  have heq :
      (patch g a d e).indicator (fun x =>
        cross3 (x - axisCenter g d)
          (mulV (q.stress x) (a⁻¹ • (x - axisCenter g d))) k) =
      (patch g a d e).indicator (fun x =>
        G (g.r x) * cross3 (g.rad x) g.n k) := by
    funext x
    by_cases hx : x ∈ patch g a d e
    · rw [indicator_of_mem hx, indicator_of_mem hx, patch_traction q a d e x hx,
        patch_vector g a d e x hx]
      exact cross_expand (g.rad x) g.n a (e * arc a (g.r x))
        (transverse q a d e (g.r x)) (axial q a d e (g.r x)) k
    · simp [hx]
  rw [heq]
  exact patch_odd g a d e G (fun u => cross3 u g.n k)
    (fun u => cross_neg_left u g.n k)

private def boundaryTerm (a d e s : ℝ) : ℝ :=
  s * q.dP s * shift q a d e s ^ 2 / 2

private lemma boundary_deriv (a d e b : ℝ) (ha : g.R < a)
    (he : e = 1 ∨ e = -1) (s : ℝ) (hs : s ∈ Ioo 0 g.R) :
    HasDerivAt (fun t => (-e * (2 * Real.pi)) * boundaryTerm q a d e t * b)
      (2 * Real.pi * s * (a * (a⁻¹ * axial q a d e s * b) / arc a s) -
        -e * (2 * Real.pi * s * q.P s) * b) s := by
  have hs' : s ∈ Icc 0 g.R := ⟨hs.1.le, hs.2.le⟩
  have hn : Icc 0 g.R ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hd := (q.hdP s hs').hasDerivAt hn
  have hm := (q.hzm s hs').hasDerivAt hn
  have hshift :
      HasDerivAt (shift q a d e) (0 + e * (-s / arc a s) - q.dzm s) s :=
    ((hasDerivAt_const s d).add ((arc_deriv ha hs').const_mul e)).sub hm
  have hf := ((((hasDerivAt_id' s).mul hd).mul (hshift.pow 2)).div_const 2)
  have hD := (hf.const_mul (-e * (2 * Real.pi))).mul_const b
  have ha₀ := (g.R_pos.trans ha).ne'
  have hs₀ := hs.1.ne'
  have hr := (arc_pos ha hs').ne'
  convert hD using 1
  · rfl
  · simp only [axial, normalStress, shear, ratio, Gap.Profile.lap, if_neg hs₀,
      Pi.mul_apply, Pi.pow_apply]
    rcases he with rfl | rfl <;> field_simp <;> ring

private lemma axial_integral (a d e b : ℝ) (ha : g.R < a)
    (he : e = 1 ∨ e = -1) :
    (∫ s in (0 : ℝ)..g.R,
      2 * Real.pi * s * (a * (a⁻¹ * axial q a d e s * b) / arc a s)) =
      -e * q.force * b := by
  let K : ℝ → ℝ := fun s =>
    2 * Real.pi * s * (a * (a⁻¹ * axial q a d e s * b) / arc a s)
  let H : ℝ → ℝ := fun s => -e * (2 * Real.pi * s * q.P s) * b
  let B : ℝ → ℝ := fun s => (-e * (2 * Real.pi)) * boundaryTerm q a d e s * b
  have hK : ContinuousOn K (Icc 0 g.R) := by
    have hF : ContinuousOn (fun s => a⁻¹ * axial q a d e s * b) (Icc 0 g.R) :=
      (continuousOn_const.mul (axial_cont q a d e)).mul continuousOn_const
    exact (continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_const.mul hF).div (arc_cont a).continuousOn
        (fun s hs => (arc_pos ha hs).ne'))
  have hH : ContinuousOn H (Icc 0 g.R) :=
    (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).mul (P_cont q))).mul continuousOn_const
  have hB : ContinuousOn B (Icc 0 g.R) :=
    (continuousOn_const.mul
      (((continuousOn_id.mul (dP_cont q)).mul
        ((shift_cont q a d e).pow 2)).div_const 2)).mul continuousOn_const
  have hiK : IntervalIntegrable K volume 0 g.R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.R_pos.le]
    exact hK
  have hiH : IntervalIntegrable H volume 0 g.R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.R_pos.le]
    exact hH
  have hd : ∀ s ∈ Ioo 0 g.R, HasDerivAt B (K s - H s) s :=
    fun s hs => boundary_deriv q a d e b ha he s hs
  have hint : (∫ s in (0 : ℝ)..g.R, K s - H s) = B g.R - B 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      g.R_pos.le hB hd (hiK.sub hiH)
  have h₀ : B 0 = 0 := by simp [B, boundaryTerm]
  have hR : B g.R = 0 := by simp [B, boundaryTerm, q.dP_R]
  rw [intervalIntegral.integral_sub hiK hiH, hR, h₀, sub_zero] at hint
  change (∫ s in (0 : ℝ)..g.R, K s) = -e * q.force * b
  rw [sub_eq_zero.mp hint]
  unfold H Gap.Profile.force
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

private lemma side_force (a d e : ℝ) (ha : g.R < a)
    (he : e = 1 ∨ e = -1) (k : Fin 3) :
    sphereInt (axisCenter g d) a ((patch g a d e).indicator fun x =>
      mulV (q.stress x) (a⁻¹ • (x - axisCenter g d)) k) =
      -e * q.force * g.n k := by
  let F : ℝ → ℝ := fun s => a⁻¹ * axial q a d e s * g.n k
  let G : ℝ → ℝ := fun s => a⁻¹ * transverse q a d e s
  let f : E3 → ℝ := fun x => mulV (q.stress x) (a⁻¹ • (x - axisCenter g d)) k
  have hF : ContinuousOn F (Icc 0 g.R) :=
    (continuousOn_const.mul (axial_cont q a d e)).mul continuousOn_const
  have hG : ContinuousOn G (Icc 0 g.R) :=
    continuousOn_const.mul (transverse_cont q a d e)
  have hf : ∀ x ∈ patch g a d e, f x = F (g.r x) + G (g.r x) * g.rad x k := by
    intro x hx
    unfold f F G
    rw [patch_traction q a d e x hx]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  change sphereInt (axisCenter g d) a ((patch g a d e).indicator f) = _
  rw [patch_split g a d e F G hF hG k f hf, patch_axial g a d e ha he F hF]
  exact axial_integral q a d e (g.n k) ha he

private lemma center_i (g : Gap) :
    axisCenter g (-(g.h / 2 + g.ai)) = g.ci := by
  rw [axisCenter, Gap.ci, neg_smul, sub_eq_add_neg]

private lemma center_j (g : Gap) :
    axisCenter g (g.h / 2 + g.aj) = g.cj := rfl

private lemma patch_i (g : Gap) :
    patch g g.ai (-(g.h / 2 + g.ai)) 1 = g.capi := by
  ext x
  have h : level g.ai (-(g.h / 2 + g.ai)) 1 (g.r x) = -g.zi (g.r x) := by
    unfold level arc Gap.zi
    ring
  simp only [patch, Gap.capi, mem_setOf_eq, h]

private lemma patch_j (g : Gap) :
    patch g g.aj (g.h / 2 + g.aj) (-1) = g.capj := by
  ext x
  have h : level g.aj (g.h / 2 + g.aj) (-1) (g.r x) = g.zj (g.r x) := by
    unfold level arc Gap.zj
    ring
  simp only [patch, Gap.capj, mem_setOf_eq, h]

/-- The forces on the two spheres are `-F n` and `+F n`, along the line of centers. The unit normals
point out of the spheres. -/
theorem thm2_i_force (k : Fin 3) :
    sphereInt g.ci g.ai (g.capi.indicator fun x => mulV (q.stress x) ((g.ai)⁻¹ • (x - g.ci)) k) =
      -q.force * g.n k ∧
    sphereInt g.cj g.aj (g.capj.indicator fun x => mulV (q.stress x) ((g.aj)⁻¹ • (x - g.cj)) k) =
      q.force * g.n k := by
  constructor
  · simpa only [center_i, patch_i, neg_one_mul] using
      side_force q g.ai (-(g.h / 2 + g.ai)) 1 g.R_lt_ai (Or.inl rfl) k
  · simpa only [center_j, patch_j, neg_neg, one_mul] using
      side_force q g.aj (g.h / 2 + g.aj) (-1) g.R_lt_aj (Or.inr rfl) k

/-- The torques about both centers vanish. -/
theorem thm2_i_torque (k : Fin 3) :
    sphereInt g.ci g.ai (g.capi.indicator fun x =>
      cross3 (x - g.ci) (mulV (q.stress x) ((g.ai)⁻¹ • (x - g.ci))) k) = 0 ∧
    sphereInt g.cj g.aj (g.capj.indicator fun x =>
      cross3 (x - g.cj) (mulV (q.stress x) ((g.aj)⁻¹ • (x - g.cj))) k) = 0 := by
  constructor
  · simpa only [center_i, patch_i] using
      side_torque q g.ai (-(g.h / 2 + g.ai)) 1 k
  · simpa only [center_j, patch_j] using
      side_torque q g.aj (g.h / 2 + g.aj) (-1) k

end SuspensionViscosity
