-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MeanZero
public import SuspensionViscosity.Defs

/-!
# The divergence theorem on balls and the height map of the unit sphere

Everything is proved for the surface measure `toSphere` of Mathlib and for balls in `ℝ³`.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- The unit sphere. -/
abbrev Direction := ↥(Metric.sphere (0 : E3) 1)

/-- Its surface measure. -/
abbrev dirMeasure : Measure Direction := (volume : Measure E3).toSphere

open Metric in
/-- Polar coordinates: `∫ F = ∫₀^∞ r² ∫_{S²} F(r ω) dω dr`. -/
theorem polar_integral (F : E3 → ℝ) (hF : Integrable F) :
    (∫ x, F x) =
      ∫ r in Set.Ioi (0 : ℝ),
        ∫ u : Direction, r ^ 2 * F (r • (u : E3)) ∂dirMeasure := by
  let S : Set E3 := {0}ᶜ
  let ν : Measure S := (volume : Measure E3).comap Subtype.val
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have hae : S =ᵐ[volume] (Set.univ : Set E3) := by
    have hn : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    simp [S, hx]
  have heq : (volume : Measure E3).restrict S = volume := by
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
  have hm : MeasurePreserving (Subtype.val : S → E3) ν volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext s hs
    unfold ν
    rw [Measure.map_apply measurable_subtype_coe hs,
      (MeasurableEmbedding.subtype_coe hS).comap_apply,
      Set.image_preimage_eq_inter_range, Subtype.range_coe,
      ← Measure.restrict_apply hs, heq]
  let e := (homeomorphUnitSphereProd E3).toMeasurableEquiv
  have hp : MeasurePreserving e ν
      (dirMeasure.prod (Measure.volumeIoiPow 2)) := by
    have h := Measure.measurePreserving_homeomorphUnitSphereProd
      (volume : Measure E3)
    rw [show Module.finrank ℝ E3 - 1 = 2 by simp [E3]] at h
    exact h
  have mp := hm.comp hp.symm
  have emb := (MeasurableEmbedding.subtype_coe hS).comp
    e.symm.measurableEmbedding
  let G : Direction × Set.Ioi (0 : ℝ) → ℝ :=
    fun z => F (z.2.val • z.1.val)
  have hG : Integrable G (dirMeasure.prod (Measure.volumeIoiPow 2)) := by
    rw [← mp.integrable_comp_emb emb] at hF
    exact hF
  calc
    _ = ∫ z, G z ∂dirMeasure.prod (Measure.volumeIoiPow 2) := by
      rw [← mp.integral_comp emb]
      <;> rfl
    _ = ∫ r : Set.Ioi (0 : ℝ), (∫ u : Direction, G (u, r) ∂dirMeasure)
          ∂Measure.volumeIoiPow 2 := integral_prod_symm G hG
    _ = _ := by
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
      · rw [← integral_subtype_comap measurableSet_Ioi]
        apply integral_congr_ae
        filter_upwards with r
        rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
          integral_const_mul]
        <;> rfl
      all_goals first | fun_prop | simp

private lemma coordinate_integral (F : (Fin 3 → ℝ) → ℝ) :
    (∫ x : E3, F (fun i => x i)) = ∫ x : Fin 3 → ℝ, F x := by
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).integral_comp' F

theorem direction_norm (u : Direction) : ‖(u : E3)‖ = 1 := by simpa using u.2

theorem norm_smul_direction {r : ℝ} (hr : 0 ≤ r) (u : Direction) : ‖r • (u : E3)‖ = r := by
  rw [norm_smul, direction_norm, mul_one, Real.norm_of_nonneg hr]

theorem ae_norm_ne (r : ℝ) : ∀ᵐ x : E3, ‖x‖ ≠ r := by
  rw [ae_iff]
  have : {x : E3 | ¬ ‖x‖ ≠ r} = Metric.sphere (0 : E3) r := by ext x; simp
  rw [this]
  exact Measure.addHaar_sphere _ _ _

/-- Derivative of the norm along a line. -/
theorem hasDerivAt_norm_line {x : E3} (hx : x ≠ 0) (v : E3) :
    HasDerivAt (fun t : ℝ => ‖x + t • v‖) (⟪x, v⟫ / ‖x‖) 0 := by
  have hsq : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫ + t ^ 2 * ‖v‖ ^ 2) (2 * ⟪x, v⟫) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫) (2 * ⟪x, v⟫) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const ⟪x, v⟫).const_add (‖x‖ ^ 2)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖v‖ ^ 2) 0 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)
      simpa using this
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h3 := hsq.sqrt (by simpa using pow_ne_zero 2 hn)
  have he : (fun t : ℝ => ‖x + t • v‖) =
      fun t : ℝ => Real.sqrt (‖x‖ ^ 2 + 2 * t * ⟪x, v⟫ + t ^ 2 * ‖v‖ ^ 2) := by
    funext t
    rw [← Real.sqrt_sq (norm_nonneg (x + t • v)), norm_add_sq_real, inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring_nf
  rw [he]
  convert h3 using 1
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_sq (norm_nonneg x)]
  field_simp

/-- The Lipschitz cutoff: `1` for `‖x‖ ≤ a`, `0` for `‖x‖ ≥ a + δ`, linear in between. -/
def hat (a δ : ℝ) (x : E3) : ℝ := max 0 (min 1 ((a + δ - ‖x‖) / δ))

theorem hat_lipschitz {a δ : ℝ} (hδ : 0 < δ) : LipschitzWith (Real.toNNReal δ⁻¹) (hat a δ) := by
  have h : LipschitzWith (Real.toNNReal δ⁻¹) (fun x : E3 => (a + δ - ‖x‖) / δ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le), Real.dist_eq, dist_eq_norm]
    have : (a + δ - ‖x‖) / δ - (a + δ - ‖y‖) / δ = δ⁻¹ * (‖y‖ - ‖x‖) := by field_simp; ring
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    gcongr
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  exact (h.const_min 1).const_max 0

theorem hat_eq_one {a δ : ℝ} (hδ : 0 < δ) {x : E3} (hx : ‖x‖ ≤ a) : hat a δ x = 1 := by
  have : 1 ≤ (a + δ - ‖x‖) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [hat, min_eq_left this, max_eq_right zero_le_one]

theorem hat_eq_zero {a δ : ℝ} (hδ : 0 < δ) {x : E3} (hx : a + δ ≤ ‖x‖) : hat a δ x = 0 := by
  have : (a + δ - ‖x‖) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [hat, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem hat_eq_mid {a δ : ℝ} (hδ : 0 < δ) {x : E3} (h1 : a ≤ ‖x‖) (h2 : ‖x‖ ≤ a + δ) :
    hat a δ x = (a + δ - ‖x‖) / δ := by
  have h3 : (a + δ - ‖x‖) / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  have h4 : 0 ≤ (a + δ - ‖x‖) / δ := div_nonneg (by linarith) hδ.le
  rw [hat, min_eq_right h3, max_eq_right h4]

theorem hat_nonneg (a δ : ℝ) (x : E3) : 0 ≤ hat a δ x := le_max_left _ _

theorem hat_le_one (a δ : ℝ) (x : E3) : hat a δ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem hat_compact {a δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (hat a δ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (a + δ)) fun x hx => hat_eq_zero hδ ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

/-- Continuity of the surface integrals in the radius. -/
theorem continuous_direction_integral {f : E3 → ℝ} (hf : Continuous f) (g : E3 → ℝ) (hg : Continuous g) :
    Continuous fun r : ℝ => r ^ 2 * ∫ u : Direction, f (r • (u : E3)) * g u ∂dirMeasure := by
  have hF : Continuous (Function.uncurry fun (r : ℝ) (u : Direction) => f (r • (u : E3)) * g u) :=
    (hf.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).mul
      (hg.comp (continuous_subtype_val.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := dirMeasure) hF
    (isCompact_univ (X := Direction))
  simp only [Measure.restrict_univ] at h
  exact (continuous_pow 2).mul h

/-- The averaged identity for the cutoff. -/
theorem integral_deriv_mul_hat {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (j : Fin 3)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∫ x, fderiv ℝ f x (basisVec j) * hat a δ x =
      δ⁻¹ * ∫ r in a..(a + δ), r ^ 2 * ∫ u : Direction, f (r • (u : E3)) * (u : E3) j ∂dirMeasure := by
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h1 := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure E3)) hC
    (hat_lipschitz (a := a) hδ) (hat_compact hδ) (basisVec j)
  have h2 : ∀ x, lineDeriv ℝ f x (basisVec j) = fderiv ℝ f x (basisVec j) := fun x =>
    (hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  simp only [h2] at h1
  rw [h1]
  let A : Set E3 := {x | a < ‖x‖ ∧ ‖x‖ < a + δ}
  have hA : MeasurableSet A := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  let F : E3 → ℝ := A.indicator fun x => δ⁻¹ * (f x * (x j / ‖x‖))
  have h3 : (fun x => lineDeriv ℝ (hat a δ) x (-basisVec j) * f x) =ᵐ[volume] F := by
    filter_upwards [ae_norm_ne a, ae_norm_ne (a + δ)] with x hx1 hx2
    have hline : Tendsto (fun t : ℝ => ‖x + t • (-basisVec j)‖) (𝓝 0) (𝓝 ‖x‖) := by
      have : Continuous fun t : ℝ => ‖x + t • (-basisVec j)‖ := by fun_prop
      simpa using this.tendsto 0
    rcases lt_or_gt_of_ne hx1 with h | h
    · have hn : x ∉ A := fun hh => absurd hh.1 (not_lt.mpr h.le)
      have he : (fun t : ℝ => hat a δ (x + t • (-basisVec j))) =ᶠ[𝓝 0] fun _ => 1 := by
        filter_upwards [hline.eventually (gt_mem_nhds h)] with t ht
        exact hat_eq_one hδ ht.le
      simp only [F, indicator_of_notMem hn, lineDeriv]
      rw [he.deriv_eq, deriv_const, zero_mul]
    · rcases lt_or_gt_of_ne hx2 with h' | h'
      · have hm : x ∈ A := ⟨h, h'⟩
        have hx0 : x ≠ 0 := norm_pos_iff.mp (ha.trans h)
        have he : (fun t : ℝ => hat a δ (x + t • (-basisVec j))) =ᶠ[𝓝 0]
            fun t => (a + δ - ‖x + t • (-basisVec j)‖) / δ := by
          filter_upwards [hline.eventually (lt_mem_nhds h), hline.eventually (gt_mem_nhds h')]
            with t ht1 ht2
          exact hat_eq_mid hδ ht1.le ht2.le
        have hd := ((hasDerivAt_norm_line hx0 (-basisVec j)).const_sub (a + δ)).div_const δ
        simp only [F, indicator_of_mem hm, lineDeriv]
        rw [he.deriv_eq, hd.deriv, inner_neg_right]
        have hin : ⟪x, basisVec j⟫ = x j := by simp [basisVec, EuclideanSpace.inner_single_right]
        rw [hin]
        field_simp
      · have hn : x ∉ A := fun hh => absurd hh.2 (not_lt.mpr h'.le)
        have he : (fun t : ℝ => hat a δ (x + t • (-basisVec j))) =ᶠ[𝓝 0] fun _ => 0 := by
          filter_upwards [hline.eventually (lt_mem_nhds h')] with t ht
          exact hat_eq_zero hδ ht.le
        simp only [F, indicator_of_notMem hn, lineDeriv]
        rw [he.deriv_eq, deriv_const, zero_mul]
  have hFi : Integrable F volume := by
    rw [← integrable_congr h3]
    have hm : AEStronglyMeasurable (fun x => lineDeriv ℝ (hat a δ) x (-basisVec j) * f x) volume :=
      (measurable_lineDeriv (hat_lipschitz (a := a) hδ).continuous).aestronglyMeasurable.mul
        hf.continuous.aestronglyMeasurable
    refine ((hf.continuous.integrable_of_hasCompactSupport hc).norm.const_mul
      (Real.toNNReal δ⁻¹ * ‖-basisVec j‖)).mono' hm (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    gcongr
    exact norm_lineDeriv_le_of_lipschitz ℝ (hat_lipschitz hδ)
  rw [integral_congr_ae h3, polar_integral F hFi]
  have h4 : ∀ r ∈ Ioi (0 : ℝ), (∫ u : Direction, r ^ 2 * F (r • (u : E3)) ∂dirMeasure) =
      (Ioo a (a + δ)).indicator (fun r => δ⁻¹ * (r ^ 2 *
        ∫ u : Direction, f (r • (u : E3)) * (u : E3) j ∂dirMeasure)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases hrm : r ∈ Ioo a (a + δ)
    · rw [indicator_of_mem hrm, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hm : r • (u : E3) ∈ A := by
        change a < ‖r • (u : E3)‖ ∧ ‖r • (u : E3)‖ < a + δ
        rw [norm_smul_direction hr0.le]; exact hrm
      simp only [F, indicator_of_mem hm, norm_smul_direction hr0.le, PiLp.smul_apply, smul_eq_mul]
      field_simp
    · rw [indicator_of_notMem hrm]
      have hz : ∀ u : Direction, r ^ 2 * F (r • (u : E3)) = 0 := by
        intro u
        have hm : r • (u : E3) ∉ A := by
          change ¬ (a < ‖r • (u : E3)‖ ∧ ‖r • (u : E3)‖ < a + δ)
          rw [norm_smul_direction hr0.le]; exact hrm
        simp only [F, indicator_of_notMem hm, mul_zero]
      simp [hz]
  have hsub : Ioo a (a + δ) ⊆ Ioi (0 : ℝ) := fun r hr => ha.trans hr.1
  rw [setIntegral_congr_fun measurableSet_Ioi h4, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr hsub, integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : a ≤ a + δ), integral_Ioc_eq_integral_Ioo]

/-- The divergence theorem on a ball around the origin, for `C¹` functions with compact support. -/
theorem ball_gauss_compact {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (j : Fin 3)
    {a : ℝ} (ha : 0 < a) :
    ∫ x in Metric.closedBall (0 : E3) a, fderiv ℝ f x (basisVec j) =
      a ^ 2 * ∫ u : Direction, f (a • (u : E3)) * (u : E3) j ∂dirMeasure := by
  let Ψ : ℝ → ℝ := fun r => r ^ 2 * ∫ u : Direction, f (r • (u : E3)) * (u : E3) j ∂dirMeasure
  have hΨ : Continuous Ψ := continuous_direction_integral hf.continuous (fun x => x j) (by fun_prop)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hder : HasDerivAt (fun b => ∫ r in a..b, Ψ r) (Ψ a) a :=
    intervalIntegral.integral_hasDerivAt_right (hΨ.intervalIntegrable _ _)
      (hΨ.stronglyMeasurableAtFilter _ _) hΨ.continuousAt
  have h1 : Tendsto (fun n => (δ n)⁻¹ * ∫ r in a..(a + δ n), Ψ r) atTop (𝓝 (Ψ a)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hder
    have h' : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hδ0, Eventually.of_forall fun n => (hδ n).ne'⟩
    refine (h.comp h').congr fun n => ?_
    simp [smul_eq_mul]
  have hdc : Continuous fun x => fderiv ℝ f x (basisVec j) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdi : Integrable (fun x => fderiv ℝ f x (basisVec j)) volume :=
    hdc.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have h2 : Tendsto (fun n => ∫ x, fderiv ℝ f x (basisVec j) * hat a (δ n) x) atTop
      (𝓝 (∫ x, (Metric.closedBall (0 : E3) a).indicator (fun x => fderiv ℝ f x (basisVec j)) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ f x (basisVec j)‖)
      (fun n => (hdc.mul (hat_lipschitz (hδ n)).continuous).aestronglyMeasurable) hdi.norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hat_nonneg _ _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hat_le_one _ _ _)
    · by_cases hx : x ∈ Metric.closedBall (0 : E3) a
      · rw [indicator_of_mem hx]
        have hx' : ‖x‖ ≤ a := by simpa using hx
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hat_eq_one (hδ n) hx', mul_one]
      · rw [indicator_of_notMem hx]
        have hx' : a < ‖x‖ := by simpa using hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hδ0.eventually (gt_mem_nhds (sub_pos.mpr hx'))] with n hn
        rw [hat_eq_zero (hδ n) (by linarith), mul_zero]
  have h3 := h2.congr fun n => integral_deriv_mul_hat hf hc j ha (hδ n)
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet] at h3
  exact tendsto_nhds_unique h3 h1

/-- The divergence theorem on a ball, for functions that are `C¹` on the whole space. -/
theorem ball_gauss {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (c : E3) {a : ℝ} (ha : 0 < a) :
    ∫ x in Metric.closedBall c a, fderiv ℝ f x (basisVec j) =
      a ^ 2 * ∫ u : Direction, f (c + a • (u : E3)) * (u : E3) j ∂dirMeasure := by
  let B : ContDiffBump (0 : E3) := ⟨a + 1, a + 2, by linarith, by linarith⟩
  let g : E3 → ℝ := fun x => B x * f (c + x)
  have hfc : ContDiff ℝ 1 fun x => f (c + x) := hf.comp (contDiff_const.add contDiff_id)
  have hg : ContDiff ℝ 1 g := (B.contDiff (n := 1)).mul hfc
  have hgc : HasCompactSupport g := B.hasCompactSupport.mul_right
  have hone : ∀ x : E3, ‖x‖ < a + 1 → g =ᶠ[𝓝 x] fun x => f (c + x) := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    have : B y = 1 := B.one_of_mem_closedBall (by simpa using (show ‖y‖ < a + 1 from hy).le)
    simp only [g, this, one_mul]
  have h := ball_gauss_compact hg hgc j ha
  have h1 : ∫ x in Metric.closedBall (0 : E3) a, fderiv ℝ g x (basisVec j) =
      ∫ x in Metric.closedBall (0 : E3) a, fderiv ℝ f (c + x) (basisVec j) := by
    refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx => ?_
    have hx' : ‖x‖ < a + 1 := by
      have : ‖x‖ ≤ a := by simpa using hx
      linarith
    simp only [(hone x hx').fderiv_eq, fderiv_comp_add_left]
  have h2 : ∀ u : Direction, g (a • (u : E3)) = f (c + a • (u : E3)) := fun u =>
    (hone _ (by rw [norm_smul_direction ha.le]; linarith)).eq_of_nhds
  simp only [h1, h2] at h
  rw [← h]
  have h3 := (measurePreserving_add_left (volume : Measure E3) c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) (fun x => fderiv ℝ f x (basisVec j)) (Metric.closedBall c a)
  rw [← h3]
  congr 2
  ext x
  simp

/-- The same with `sphereInt`. -/
theorem ball_gauss_sphereInt {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (c : E3) {a : ℝ} (ha : 0 < a) :
    ∫ x in Metric.closedBall c a, fderiv ℝ f x (basisVec j) =
      sphereInt c a fun x => f x * (a⁻¹ • (x - c)) j := by
  rw [ball_gauss hf j c ha, sphereInt]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- Green's formula on a ball for a product of two `C¹` functions. -/
theorem ball_gauss_mul {u φ : E3 → ℝ} (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (j : Fin 3) (c : E3)
    {a : ℝ} (ha : 0 < a) :
    ∫ x in Metric.closedBall c a, (u x * fderiv ℝ φ x (basisVec j) + fderiv ℝ u x (basisVec j) * φ x) =
      a ^ 2 * ∫ om : Direction, u (c + a • (om : E3)) * φ (c + a • (om : E3)) * (om : E3) j ∂dirMeasure := by
  rw [← ball_gauss (hu.mul hφ) j c ha]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h := ((hu.differentiable one_ne_zero x).hasFDerivAt).mul ((hφ.differentiable one_ne_zero x).hasFDerivAt)
  have h' : fderiv ℝ (fun x => u x * φ x) x = _ := h.fderiv
  beta_reduce
  rw [h']
  simp [mul_comm]

/-! ## The height map -/

theorem dirMeasure_univ : ∫ _u : Direction, (1 : ℝ) ∂dirMeasure = 4 * Real.pi := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.toSphere_real_apply_univ, Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  have : (Module.finrank ℝ E3 : ℝ) = 3 := by simp [E3]
  rw [this, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The moments of the height `⟪u, n⟫` on the unit sphere are those of `2π dt` on `[-1,1]`. -/
theorem height_moment (n : E3) (hn : ‖n‖ = 1) (k : ℕ) :
    ∫ u : Direction, ⟪(u : E3), n⟫ ^ k ∂dirMeasure = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, t ^ k := by
  have hcoord (i : Fin 3) : ContDiff ℝ 1 fun x : E3 => x i := by fun_prop
  have hheight : ContDiff ℝ 1 fun x : E3 => ⟪x, n⟫ := contDiff_id.inner ℝ contDiff_const
  have hd (i : Fin 3) (x : E3) : HasFDerivAt (fun x : E3 => x i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hdn (x : E3) : HasFDerivAt (fun x : E3 => ⟪x, n⟫) (innerSL ℝ n) x := by
    have h := (innerSL ℝ n).hasFDerivAt (x := x)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  have hnb (j : Fin 3) : ⟪n, (basisVec j : E3)⟫ = n j := by
    simp [basisVec, EuclideanSpace.inner_single_right]
  have hb (i j : Fin 3) : (basisVec j : E3) i = if i = j then 1 else 0 := by
    simp [basisVec, Pi.single_apply]
  have hpb (j : Fin 3) : (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) (basisVec j) = 1 := by
    change (basisVec j : E3) j = 1
    rw [hb, if_pos rfl]
  have hsum (x y : E3) : ⟪x, y⟫ = ∑ j, x j * y j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hnn : ∑ j, n j * n j = 1 := by rw [← hsum, real_inner_self_eq_norm_sq, hn, one_pow]
  let I : ℕ → ℝ := fun k => ∫ x in Metric.closedBall (0 : E3) 1, ⟪x, n⟫ ^ k
  let M : ℕ → ℝ := fun k => ∫ u : Direction, ⟪(u : E3), n⟫ ^ k ∂dirMeasure
  have hcu (f : E3 → ℝ) (hf : Continuous f) : Integrable (fun u : Direction => f u) dirMeasure :=
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcb (f : E3 → ℝ) (hf : Continuous f) : IntegrableOn f (Metric.closedBall (0 : E3) 1) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have r1 (k : ℕ) : M (k + 1) = k * I (k - 1) := by
    have h (j : Fin 3) := ball_gauss (hheight.pow k) j 0 one_pos
    have h1 (j : Fin 3) (x : E3) : fderiv ℝ (fun x : E3 => ⟪x, n⟫ ^ k) x (basisVec j) =
        n j * (k * ⟪x, n⟫ ^ (k - 1)) := by
      rw [show fderiv ℝ (fun x : E3 => ⟪x, n⟫ ^ k) x = _ from ((hdn x).pow k).fderiv]
      simp only [smul_apply, innerSL_apply_apply, hnb, nsmul_eq_mul, smul_eq_mul]
      ring
    simp only [h1, zero_add, one_smul, one_pow, one_mul, integral_const_mul] at h
    have h2 : M (k + 1) = ∑ j, n j * ∫ u : Direction, ⟪(u : E3), n⟫ ^ k * (u : E3) j ∂dirMeasure := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (hcu (fun x => ⟪x, n⟫ ^ k * x j) (by fun_prop)).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [pow_succ]
      nth_rewrite 2 [hsum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    simp only [← h, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hnn, one_mul]
  have r2 (k : ℕ) : M k = (k + 3) * I k := by
    have h (j : Fin 3) := ball_gauss ((hcoord j).mul (hheight.pow k)) j 0 one_pos
    have h1 (j : Fin 3) (x : E3) : fderiv ℝ (fun x : E3 => x j * ⟪x, n⟫ ^ k) x (basisVec j) =
        ⟪x, n⟫ ^ k + x j * n j * (k * ⟪x, n⟫ ^ (k - 1)) := by
      rw [show fderiv ℝ (fun x : E3 => x j * ⟪x, n⟫ ^ k) x = _ from
        ((hd j x).mul ((hdn x).pow k)).fderiv]
      simp only [add_apply, smul_apply, innerSL_apply_apply, hnb, nsmul_eq_mul, smul_eq_mul,
        hpb]
      ring
    simp only [h1, zero_add, one_smul, one_pow, one_mul] at h
    have h2 : ∑ j : Fin 3, ∫ u : Direction, (u : E3) j * ⟪(u : E3), n⟫ ^ k * (u : E3) j ∂dirMeasure = M k := by
      rw [← integral_finsetSum _ fun j _ => hcu (fun x => x j * ⟪x, n⟫ ^ k * x j) (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hn1 : ∑ j : Fin 3, (u : E3) j * (u : E3) j = 1 := by
        rw [← hsum, real_inner_self_eq_norm_sq, direction_norm, one_pow]
      calc ∑ j : Fin 3, (u : E3) j * ⟪(u : E3), n⟫ ^ k * (u : E3) j
          = (∑ j : Fin 3, (u : E3) j * (u : E3) j) * ⟪(u : E3), n⟫ ^ k := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ⟪(u : E3), n⟫ ^ k := by rw [hn1, one_mul]
    have h3 : ∑ j : Fin 3, ∫ x in Metric.closedBall (0 : E3) 1,
        (⟪x, n⟫ ^ k + x j * n j * (k * ⟪x, n⟫ ^ (k - 1))) = (k + 3) * I k := by
      rw [← integral_finsetSum _ fun j _ =>
        hcb (fun x => ⟪x, n⟫ ^ k + x j * n j * (k * ⟪x, n⟫ ^ (k - 1))) (by fun_prop)]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases k with _ | k
      · simp
      · push_cast
        ring
    rw [← h2, ← h3]
    exact Finset.sum_congr rfl fun j _ => (h j).symm
  have key : ∀ k, M k = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, t ^ k ∧
      M (k + 1) = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, t ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · have : M 0 = 4 * Real.pi := by simpa [M] using dirMeasure_univ
        rw [this]; norm_num; ring
      · rw [r1 0]; norm_num [integral_pow]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := r1 (k + 1)
      have h2 := r2 k
      rw [ih.1] at h2
      simp only [Nat.add_sub_cancel] at h1
      rw [h1]
      have h3 : (0 : ℝ) < k + 3 := by positivity
      have h4 : (0 : ℝ) < k + 1 := by positivity
      have h5 : I k = (2 * Real.pi * ∫ t in (-1 : ℝ)..1, t ^ k) / (k + 3) := by
        rw [h2]; field_simp
      rw [h5, integral_pow, integral_pow]
      have h6 : ((-1 : ℝ)) ^ (k + 1 + 1 + 1) = (-1) ^ (k + 1) := by ring
      rw [h6]
      push_cast
      field_simp
      ring
  exact (key k).1

/-- Archimedes: the height `⟪u, n⟫` maps the surface measure to `2π` times Lebesgue measure on `(-1,1)`. -/
theorem map_height (n : E3) (hn : ‖n‖ = 1) : Measure.map (fun u : Direction => ⟪(u : E3), n⟫) dirMeasure =
    ENNReal.ofReal (2 * Real.pi) • (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  let H : Direction → ℝ := fun u => ⟪(u : E3), n⟫
  have hH : Continuous H := continuous_subtype_val.inner continuous_const
  have hrange (u : Direction) : H u ∈ Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (u : E3) n
    rw [direction_norm, hn, one_mul] at h
    exact abs_le.mp h
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have : IsFiniteMeasure (Measure.map H dirMeasure) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi) • (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hH.measurable.aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hpi, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hpoly (p : Polynomial ℝ) : ∫ u, p.eval (H u) ∂dirMeasure =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, p.eval t := by
    simp only [Polynomial.eval_eq_sum_range]
    have hs := integral_finsetSum (μ := dirMeasure) (Finset.range (p.natDegree + 1))
      (f := fun k u => p.coeff k * H u ^ k) fun k _ =>
        (continuous_const.mul (hH.pow k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hs' := intervalIntegral.integral_finsetSum (a := (-1 : ℝ)) (b := 1) (μ := volume)
      (s := Finset.range (p.natDegree + 1)) (f := fun k t => p.coeff k * t ^ k) fun k _ =>
        (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    rw [hs, hs', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, intervalIntegral.integral_const_mul, height_moment n hn k]
    ring
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn
    (ε / (8 * Real.pi)) (by positivity)
  have hfH : Integrable (fun u => f (H u)) dirMeasure :=
    (f.continuous.comp hH).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpH : Integrable (fun u => p.eval (H u)) dirMeasure :=
    (p.continuous.comp hH).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : |(∫ u, f (H u) ∂dirMeasure) - ∫ u, p.eval (H u) ∂dirMeasure| ≤ ε / 2 := by
    rw [← integral_sub hfH hpH]
    have h := norm_integral_le_of_norm_le_const (μ := dirMeasure) (C := ε / (8 * Real.pi))
      (f := fun u => f (H u) - p.eval (H u)) (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp _ (hrange u)).le)
    have h4 : dirMeasure.real univ = 4 * Real.pi := by
      have := dirMeasure_univ
      simpa using this
    rw [h4, Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    field_simp
    norm_num
  have e2 : |(∫ t in (-1 : ℝ)..1, p.eval t) - ∫ t in (-1 : ℝ)..1, f t| ≤ ε / (4 * Real.pi) := by
    rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
      (f.continuous.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := ε / (8 * Real.pi)) (f := fun t => p.eval t - f t) (fun t ht => by
        rw [uIoc_of_le (by norm_num)] at ht
        exact (hp t ⟨ht.1.le, ht.2⟩).le)
    rw [Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    rw [show |(1 : ℝ) - -1| = 2 by norm_num]
    field_simp
    norm_num
  rw [Real.dist_eq]
  calc |∫ u, f (H u) ∂dirMeasure - 2 * Real.pi * ∫ t in (-1 : ℝ)..1, f t|
      = |(∫ u, f (H u) ∂dirMeasure - ∫ u, p.eval (H u) ∂dirMeasure) +
          2 * Real.pi * ((∫ t in (-1 : ℝ)..1, p.eval t) - ∫ t in (-1 : ℝ)..1, f t)| := by
        rw [hpoly]; ring_nf
    _ ≤ ε / 2 + 2 * Real.pi * (ε / (4 * Real.pi)) := by
        refine (abs_add_le _ _).trans (add_le_add e1 ?_)
        rw [abs_mul, abs_of_nonneg hpi]
        gcongr
    _ = ε := by field_simp; norm_num

/-- Surface integrals of functions of the height. -/
theorem integral_height (n : E3) (hn : ‖n‖ = 1) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ∫ u : Direction, f ⟪(u : E3), n⟫ ∂dirMeasure = 2 * Real.pi * ∫ t in (-1 : ℝ)..1, f t := by
  have hH : Continuous fun u : Direction => ⟪(u : E3), n⟫ := continuous_subtype_val.inner continuous_const
  have hf' : AEStronglyMeasurable f (Measure.map (fun u : Direction => ⟪(u : E3), n⟫) dirMeasure) := by
    rw [map_height n hn]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  rw [← integral_map hH.measurable.aemeasurable hf', map_height n hn, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

end SuspensionViscosity
