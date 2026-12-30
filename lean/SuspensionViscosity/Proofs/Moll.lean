-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.Periodic

/-!
# Mollification, products of weakly differentiable functions, Sobolev's inequality
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Convolution ENNReal

/-- The smooth bump with support in the ball of radius `ε`. -/
def bumpAt (ε : ℝ) (h : 0 < ε) : ContDiffBump (0 : E3) := ⟨ε / 2, ε, half_pos h, half_lt_self h⟩

/-- The mollification `ρ_ε * f`. -/
def moll (ε : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  if h : 0 < ε then ∫ y, (bumpAt ε h).normed volume y * f (x - y) else f x

/-- `g` is the weak derivative of `f` in the direction `e_j`. -/
structure IsWeakD (j : Fin 3) (f g : E3 → ℝ) : Prop where
  locInt_f : LocallyIntegrable f volume
  locInt_g : LocallyIntegrable g volume
  parts : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, f x * fderiv ℝ φ x (basisVec j) = - ∫ x, g x * φ x

/-- Square integrable on bounded sets. -/
def L2loc (f : E3 → ℝ) : Prop := ∀ K : Set E3, IsCompact K → MemLp f 2 (volume.restrict K)

theorem IsWeakGrad.weakD {u : E3 → E3} {G : E3 → M3} (h : IsWeakGrad u G) (i j : Fin 3) :
    IsWeakD j (fun x => u x i) (fun x => G x i j) :=
  ⟨h.locInt_u i, h.locInt_G i j, fun φ hφ hc => h.parts φ hφ hc i j⟩

private theorem bump_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ ((bumpAt ε hε).normed volume) := by
  apply ContDiffBump.contDiff_normed

private theorem bump_compact {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport ((bumpAt ε hε).normed volume) := by
  apply ContDiffBump.hasCompactSupport_normed

private theorem bump_mem_ball {ε : ℝ} (hε : 0 < ε) {y : E3}
    (hy : (bumpAt ε hε).normed volume y ≠ 0) :
    y ∈ Metric.ball (0 : E3) ε := by
  have hs : y ∈ Function.support ((bumpAt ε hε).normed volume) := hy
  rw [ContDiffBump.support_normed_eq] at hs
  exact hs

private theorem moll_eq_convolution {ε : ℝ} (hε : 0 < ε) (f : E3 → ℝ) :
    moll ε f =
      (bumpAt ε hε).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  funext x
  rw [moll, dif_pos hε] <;> rfl

private theorem moll_eq_integral {ε : ℝ} (hε : 0 < ε) (f : E3 → ℝ) (x : E3) :
    moll ε f x = ∫ y, f y * (bumpAt ε hε).normed volume (x - y) := by
  rw [moll, dif_pos hε]
  simpa only [sub_sub_cancel, mul_comm] using
    (integral_sub_left_eq_self (μ := volume)
      (fun y => (bumpAt ε hε).normed volume y * f (x - y)) x).symm

theorem moll_contDiff {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (moll ε f) := by
  rw [moll_eq_convolution hε f]
  apply HasCompactSupport.contDiff_convolution_left
  all_goals first | exact bump_compact hε | exact bump_smooth hε | exact hf

theorem fderiv_convolution_apply {ρ f : E3 → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (x v : E3) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x v =
      ∫ y, f y * fderiv ℝ ρ (x - y) v := by
  have hd := hc.hasFDerivAt_convolution_left (μ := (volume : Measure E3))
    (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.of_le (by simp)) hf x
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3
      (fderiv ℝ ρ (x - t))) (f t)) volume :=
    (((hc.fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3)
      (hρ.continuous_fderiv (by simp)) hf) x).integrable_swap
  rw [hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

theorem moll_fderiv_eq {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ} (hf : LocallyIntegrable f volume) (x v : E3) :
    fderiv ℝ (moll ε f) x v = ∫ y, f y * fderiv ℝ ((bumpAt ε hε).normed volume) (x - y) v := by
  rw [moll_eq_convolution hε f, fderiv_convolution_apply (bump_smooth hε) (bump_compact hε) hf]

/-- Second derivatives commute. -/
theorem fderiv_fderiv_comm {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (u v x : E3) :
    fderiv ℝ (fun y => fderiv ℝ φ y u) x v = fderiv ℝ (fun y => fderiv ℝ φ y v) x u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x
  have he (a b : E3) : fderiv ℝ (fun y => fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a := by
    have h : fderiv ℝ (fun y => fderiv ℝ φ y a) x = _ :=
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).fderiv
    rw [h]
    simp
  rw [he, he]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The derivative of the mollification is the mollification of the weak derivative. -/
theorem moll_fderiv {ε : ℝ} (hε : 0 < ε) {j : Fin 3} {f g : E3 → ℝ} (h : IsWeakD j f g) (x : E3) :
    fderiv ℝ (moll ε f) x (basisVec j) = moll ε g x := by
  let ρ : E3 → ℝ := (bumpAt ε hε).normed volume
  have hρ : ContDiff ℝ ∞ ρ := bump_smooth hε
  have hc : HasCompactSupport ρ := bump_compact hε
  have ht : ContDiff ℝ ∞ (fun y => ρ (x - y)) :=
    hρ.comp (contDiff_const.sub contDiff_id)
  have hp := h.parts (fun y => ρ (x - y)) ht (hasCompactSupport_reflect hc x)
  simp only [fderiv_reflect hρ, mul_neg, integral_neg, neg_inj] at hp
  rw [moll_eq_convolution hε f,
    fderiv_convolution_apply hρ hc h.locInt_f, moll_eq_integral hε g x]
  exact hp

/-- Mollification keeps periods. -/
theorem moll_shift (ε : ℝ) {f : E3 → ℝ} {z : E3} (h : ∀ x, f (x + z) = f x) (x : E3) :
    moll ε f (x + z) = moll ε f x := by
  by_cases hε : 0 < ε
  · simp only [moll, dif_pos hε]
    apply integral_congr_ae
    filter_upwards with y
    rw [show x + z - y = x - y + z by abel, h]
  · simp only [moll, dif_neg hε, h]

private theorem moll_congr_ball {ε : ℝ} (hε : 0 < ε) {f g : E3 → ℝ} {x : E3}
    (h : ∀ᵐ y ∂(volume.restrict (Metric.closedBall x ε)), f y = g y) :
    moll ε f x = moll ε g x := by
  rw [moll_eq_integral hε f x, moll_eq_integral hε g x]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp h] with y hy
  by_cases hz : (bumpAt ε hε).normed volume (x - y) = 0
  · simp only [hz, mul_zero]
  · have hb := bump_mem_ball hε hz
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hb
    rw [hy (Metric.mem_closedBall.mpr hb.le)]

/-- The mollification vanishes at `x` if `f` vanishes on the ball of radius `ε` around `x`. -/
theorem moll_zero {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ} {x : E3}
    (h : ∀ᵐ y ∂(volume.restrict (Metric.closedBall x ε)), f y = 0) : moll ε f x = 0 := by
  calc
    moll ε f x = moll ε (fun _ => 0) x := moll_congr_ball hε h
    _ = 0 := by simp [moll, hε]

private theorem moll_sub_eq {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ}
    (hf : LocallyIntegrable f volume) :
    (fun x => moll ε f x - f x) =
      fun x => ∫ y, (bumpAt ε hε).normed volume y * (f (x - y) - f x) := by
  let ρ : E3 → ℝ := (bumpAt ε hε).normed volume
  have hρ : Continuous ρ := (bump_smooth hε).continuous
  have hc : HasCompactSupport ρ := bump_compact hε
  have hi : Integrable ρ volume := hρ.integrable_of_hasCompactSupport hc
  have hone : ∫ y, ρ y = 1 := by
    apply ContDiffBump.integral_normed
  funext x
  have ht : Continuous (fun y => ρ (x - y)) :=
    hρ.comp (continuous_const.sub continuous_id)
  have hp := integrable_mul_test hf ht (hasCompactSupport_reflect hc x)
  have hi' : Integrable (fun y => ρ y * f (x - y)) volume := by
    simpa only [Function.comp_def, sub_sub_cancel, mul_comm] using
      (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable hp
  rw [moll, dif_pos hε]
  change (∫ y, ρ y * f (x - y)) - f x = ∫ y, ρ y * (f (x - y) - f x)
  simp only [mul_sub]
  rw [integral_sub hi' (hi.mul_const (f x)), integral_mul_const, hone, one_mul]

private theorem tendsto_translate_two {f : E3 → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun y : E3 => eLpNorm (fun x => f (x - y) - f x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  let g : E3 → C(E3, E3) := fun y => ⟨fun x => x - y, by fun_prop⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_snd.sub continuous_fst
  have hgm (y : E3) : MeasurePreserving (g y) volume volume := measurePreserving_sub_right volume y
  have h := Filter.Tendsto.compMeasurePreservingLp (tendsto_const_nhds (x := hf.toLp f) (f := 𝓝 (0 : E3)))
    (hg.tendsto 0) hgm (hgm 0) (by norm_num)
  refine (tendsto_iff_edist_tendsto_0.mp h).congr fun y => ?_
  rw [Lp.toLp_compMeasurePreserving hf (hgm y), Lp.toLp_compMeasurePreserving hf (hgm 0), Lp.edist_toLp_toLp]
  congr 1
  funext x
  simp [g]

private theorem integral_minkowski_two (F : E3 → E3 → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    eLpNorm (fun x => ∫ y, F y x) 2 volume ≤
      ∫⁻ y, eLpNorm (F y) 2 volume := by
  have hE : Measurable fun p : E3 × E3 => ‖F p.1 p.2‖ₑ := hF.enorm
  have hy (y : E3) : Measurable (F y) := hF.comp measurable_prodMk_left
  have hnorm {f : E3 → ℝ} (hf : AEStronglyMeasurable f volume) :
      eLpNorm f 2 volume = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf]
    simp [eLpNorm']
  have hI : AEStronglyMeasurable (fun x => ∫ y, F y x) volume :=
    (hF.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  have hN : Measurable fun y => eLpNorm (F y) 2 volume := by
    simp only [fun y => hnorm (hy y).aestronglyMeasurable]
    exact (Measurable.lintegral_prod_right' (hE.pow_const (2 : ℝ))).pow_const _
  set A := ∫⁻ y, eLpNorm (F y) 2 volume with hA
  have hsq (a : ℝ≥0∞) : a ^ (2 : ℝ) = a * a := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  have hmain : ∫⁻ x, (∫⁻ y, ‖F y x‖ₑ) ^ (2 : ℝ) ≤ A ^ (2 : ℝ) := by
    have hx (x : E3) : Measurable fun y => ‖F y x‖ₑ := hE.comp measurable_prodMk_right
    calc
      ∫⁻ x, (∫⁻ y, ‖F y x‖ₑ) ^ (2 : ℝ) = ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖F y x‖ₑ * ‖F z x‖ₑ := by
        refine lintegral_congr fun x => ?_
        rw [hsq, ← lintegral_mul_const _ (hx x)]
        exact lintegral_congr fun y => (lintegral_const_mul _ (hx x)).symm
      _ = ∫⁻ y, ∫⁻ x, ∫⁻ z, ‖F y x‖ₑ * ‖F z x‖ₑ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine Measurable.lintegral_prod_right' (f := fun p : (E3 × E3) × E3 =>
          ‖F p.1.2 p.1.1‖ₑ * ‖F p.2 p.1.1‖ₑ) ?_
        exact (hE.comp (measurable_fst.snd.prodMk measurable_fst.fst)).mul
          (hE.comp (measurable_snd.prodMk measurable_fst.fst))
      _ = ∫⁻ y, ∫⁻ z, ∫⁻ x, ‖F y x‖ₑ * ‖F z x‖ₑ := by
        refine lintegral_congr fun y => lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hE.comp (measurable_const.prodMk measurable_fst)).mul
          (hE.comp (measurable_snd.prodMk measurable_fst))
      _ ≤ ∫⁻ y, ∫⁻ z, eLpNorm (F y) 2 volume * eLpNorm (F z) 2 volume := by
        refine lintegral_mono fun y => lintegral_mono fun z => ?_
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          (hy y).enorm.aemeasurable (hy z).enorm.aemeasurable
        beta_reduce
        rw [hnorm (hy y).aestronglyMeasurable, hnorm (hy z).aestronglyMeasurable]
        exact h
      _ = A ^ (2 : ℝ) := by
        rw [hsq]
        simp only [lintegral_const_mul _ hN]
        rw [lintegral_mul_const _ hN]
  rw [hnorm hI]
  calc
    (∫⁻ x, ‖∫ y, F y x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (∫⁻ x, (∫⁻ y, ‖F y x‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
      exact ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by norm_num)
    _ ≤ (A ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hmain (by norm_num)
    _ = A := by rw [← ENNReal.rpow_mul]; norm_num

private theorem moll_sub_bound {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ}
    (hf : MemLp f 2 volume) (hm : Measurable f) {a : ℝ≥0∞}
    (hb : ∀ y ∈ Metric.ball (0 : E3) ε,
      eLpNorm (fun x => f (x - y) - f x) 2 volume ≤ a) :
    eLpNorm (fun x => moll ε f x - f x) 2 volume ≤ a := by
  let ρ : E3 → ℝ := (bumpAt ε hε).normed volume
  have hc : Continuous ρ := (bump_smooth hε).continuous
  have hρ : Measurable ρ := hc.measurable
  have hi : Integrable ρ volume :=
    hc.integrable_of_hasCompactSupport (bump_compact hε)
  have hn : ∀ y, 0 ≤ ρ y := by
    intro y
    exact (bumpAt ε hε).nonneg_normed y
  have hone : ∫ y, ρ y = 1 := by
    apply ContDiffBump.integral_normed
  let F : E3 → E3 → ℝ := fun y x => ρ y * (f (x - y) - f x)
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : E3 × E3 => ρ p.1 * (f (p.2 - p.1) - f p.2))
    exact (hρ.comp measurable_fst).mul
      ((hm.comp (measurable_snd.sub measurable_fst)).sub (hm.comp measurable_snd))
  rw [moll_sub_eq hε (hf.locallyIntegrable (by norm_num))]
  refine (integral_minkowski_two F hF).trans ?_
  calc
    (∫⁻ y, eLpNorm (F y) 2 volume) ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * a := by
      apply lintegral_mono
      intro y
      change eLpNorm (ρ y • (fun x => f (x - y) - f x)) 2 volume ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hn y)]
      by_cases hy : ρ y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (hb y (bump_mem_ball hε hy)) (by positivity)
    _ = a := by
      rw [lintegral_mul_const _ hρ.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
        hone, ENNReal.ofReal_one, one_mul]

private theorem moll_tendsto_measurable {f : E3 → ℝ}
    (hf : MemLp f 2 volume) (hm : Measurable f) :
    Tendsto (fun ε => eLpNorm (fun x => moll ε f x - f x) 2 volume)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact False.elim ((not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ a)) ha)
  · intro a ha
    obtain ⟨δ, hδ, hδa⟩ := exists_between ha
    have ht : ∀ᶠ y : E3 in 𝓝 0,
        eLpNorm (fun x => f (x - y) - f x) 2 volume < δ :=
      (tendsto_translate_two hf).eventually (Iio_mem_nhds hδ)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
    filter_upwards [hpos, hsmall] with ε hε hεr
    refine lt_of_le_of_lt (moll_sub_bound hε hf hm ?_) hδa
    intro y hy
    have hy' : eLpNorm (fun x => f (x - y) - f x) 2 volume < δ :=
      hball (Metric.ball_subset_ball hεr.le hy)
    exact hy'.le

/-- Convergence in `L²(ℝ³)`. -/
theorem moll_tendsto {f : E3 → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun ε => eLpNorm (fun x => moll ε f x - f x) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg : MemLp g 2 volume := (memLp_congr_ae he).mp hf
  refine (moll_tendsto_measurable hg hm).congr' ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos] with ε hε
  apply eLpNorm_congr_ae
  filter_upwards [he] with x hx
  have he' : moll ε f x = moll ε g x :=
    moll_congr_ball hε (ae_restrict_of_ae he)
  simp only [he', hx]

/-- Convergence in `L²` on bounded sets. -/
theorem moll_tendsto_on {f : E3 → ℝ} (hf : L2loc f) {K : Set E3} (hK : IsCompact K) :
    Tendsto (fun ε => eLpNorm (fun x => moll ε f x - f x) 2 (volume.restrict K)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let S := Metric.closedBall (0 : E3) (R + 1)
  let F := S.indicator f
  have hS : IsCompact S := isCompact_closedBall _ _
  have hF : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr (hf S hS)
  have hlocal : ∀ x ∈ K, ∀ y : E3, dist y x ≤ 1 → F y = f y := by
    intro x hx y hy
    have hx' : dist x (0 : E3) ≤ R := Metric.mem_closedBall.mp (hR hx)
    have hyS : y ∈ S := by
      apply Metric.mem_closedBall.mpr
      calc
        dist y (0 : E3) ≤ dist y x + dist x (0 : E3) := dist_triangle _ _ _
        _ ≤ R + 1 := by linarith
    exact Set.indicator_of_mem hyS f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (moll_tendsto hF) ?_ ?_
  · exact Eventually.of_forall fun _ => bot_le
  · have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hsmall] with ε hε hε1
    have he : (fun x => moll ε f x - f x) =ᵐ[volume.restrict K]
        (fun x => moll ε F x - F x) := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hxF := hlocal x hx x (by simp)
      have hm : moll ε f x = moll ε F x := by
        apply moll_congr_ball hε
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
        exact (hlocal x hx y ((Metric.mem_closedBall.mp hy).trans hε1.le)).symm
      simp only [hm, hxF]
    rw [eLpNorm_congr_ae he]
    apply eLpNorm_mono_measure
    exact Measure.restrict_le_self

end SuspensionViscosity
