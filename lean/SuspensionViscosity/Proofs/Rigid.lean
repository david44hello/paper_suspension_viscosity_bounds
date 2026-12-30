-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MeanZero
public import SuspensionViscosity.Proofs.WeakGrad
public import SuspensionViscosity.Proofs.Periodic

/-!
# Fields without strain on a connected open set
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Convolution

/-- A locally integrable function whose weak derivatives vanish in `U` is constant near every point of `U`. -/
theorem ae_const_near {f : E3 → ℝ} (hf : LocallyIntegrable f volume) {U : Set E3} (hU : IsOpen U)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ j,
      ∫ x, f x * fderiv ℝ φ x (basisVec j) = 0) {x₀ : E3} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, Metric.ball x₀ r ⊆ U ∧ ∃ c : ℝ, ∀ᵐ x, x ∈ Metric.ball x₀ r → f x = c := by
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hall (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ U) (v : E3) :
      ∫ x, f x * fderiv ℝ φ x v = 0 := by
    have hv : ∀ x, f x * fderiv ℝ φ x v = ∑ j, v j * (f x * fderiv ℝ φ x (basisVec j)) := by
      intro x
      conv_lhs => rw [← sum_smul_basisVec v]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hv]
    rw [integral_finsetSum _ fun j _ => (integrable_mul_test hf (continuous_dirDeriv hφ _)
      (hasCompactSupport_dirDeriv hc _)).const_mul _]
    simp [integral_const_mul, h φ hφ hc ht]
  let φ : ℕ → ContDiffBump (0 : E3) := fun n =>
    { rIn := 1 / (n + 1), rOut := 2 / (n + 1), rIn_pos := by positivity
      rIn_lt_rOut := by gcongr; norm_num }
  have hrad : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [φ, div_eq_mul_inv] using this
  have hconst (n : ℕ) (hn : (φ n).rOut < s / 2) (x : E3) (hx : x ∈ Metric.ball x₀ (s / 2)) :
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x₀ := by
    let ρ : E3 → ℝ := (φ n).normed volume
    have hρ : ContDiff ℝ ∞ ρ := (φ n).contDiff_normed
    have hc : HasCompactSupport ρ := (φ n).hasCompactSupport_normed
    have hd (z : E3) := hc.hasFDerivAt_convolution_left (μ := (volume : Measure E3))
      (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.of_le (by simp)) hf z
    refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (s := Metric.ball x₀ (s / 2))
      (convex_ball _ _).isPreconnected (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_) hx (Metric.mem_ball_self (half_pos hs))
    rw [(hd z).fderiv]
    ext v
    have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3
        (fderiv ℝ ρ (z - t))) (f t)) volume := by
      exact (((hc.fderiv ℝ).convolutionExists_left
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL E3)
        (hρ.continuous_fderiv (by simp)) hf) z).integrable_swap
    have hsupp : tsupport (fun t => ρ (z - t)) ⊆ U := by
      have h1 : Function.support (fun t => ρ (z - t)) ⊆ Metric.closedBall z (φ n).rOut := by
        intro t ht
        have h2 : z - t ∈ Function.support ((φ n).normed volume) := ht
        rw [ContDiffBump.support_normed_eq] at h2
        have h3 : ‖z - t‖ < (φ n).rOut := by simpa using h2
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact h3.le
      refine (closure_minimal h1 Metric.isClosed_closedBall).trans fun t ht => hsU ?_
      have h4 : dist t z ≤ (φ n).rOut := ht
      have h5 : dist z x₀ < s / 2 := hz
      have h6 := dist_triangle t z x₀
      rw [Metric.mem_ball]
      linarith
    rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hint]
    have h2 := hall (fun t => ρ (z - t)) (hρ.comp (contDiff_const.sub contDiff_id))
      (hasCompactSupport_reflect hc z) hsupp v
    simp only [fderiv_reflect hρ, mul_neg, integral_neg, neg_eq_zero] at h2
    simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine Eq.trans ?_ h2
    exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure E3)) (φ := φ) (l := atTop) (K := 2) hrad
    (Eventually.of_forall fun n => by simp only [φ]; ring_nf; exact le_rfl) hf
  refine ⟨s / 2, half_pos hs, (Metric.ball_subset_ball (by linarith)).trans hsU,
    limUnder atTop fun n => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x₀, ?_⟩
  filter_upwards [hlim] with x hx hxb
  have h1 : Tendsto (fun n => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x₀) atTop
      (𝓝 (f x)) := by
    refine hx.congr' ?_
    filter_upwards [hrad.eventually (gt_mem_nhds (half_pos hs))] with n hn
    exact hconst n hn x hxb
  exact h1.limUnder_eq.symm

/-- On a connected open set such a function is constant. -/
theorem ae_const_on {f : E3 → ℝ} (hf : LocallyIntegrable f volume) {U : Set E3} (hU : IsOpen U)
    (hc : IsPreconnected U)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ j,
      ∫ x, f x * fderiv ℝ φ x (basisVec j) = 0) :
    ∃ c : ℝ, ∀ᵐ x, x ∈ U → f x = c := by
  have hloc := fun x : U => ae_const_near hf hU h x.2
  choose r hr hrU c hrc using hloc
  have hcl : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (x : E3) (hr x))] with y hy
    by_contra hne
    have hpos : 0 < volume (Metric.ball (x : E3) (r x) ∩ Metric.ball (y : E3) (r y)) :=
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume
        ⟨y, hy, Metric.mem_ball_self (hr y)⟩
    obtain ⟨z, hz, h1, h2⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually
      ((hrc x).and (hrc y))).exists
    exact hne ((h2 hz.2).symm.trans (h1 hz.1))
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace hc
  rcases U.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [he]⟩
  refine ⟨c ⟨x₀, hx₀⟩, ?_⟩
  have hnull : volume {x | x ∈ U ∧ f x ≠ c ⟨x₀, hx₀⟩} = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    refine ⟨{y | y ∈ Metric.ball x (r ⟨x, hx.1⟩) ∧ f y ≠ c ⟨x₀, hx₀⟩},
      mem_nhdsWithin.mpr ⟨_, Metric.isOpen_ball, Metric.mem_ball_self (hr ⟨x, hx.1⟩),
        fun y hy => ⟨hy.1, hy.2.2⟩⟩, ?_⟩
    have h1 := hrc ⟨x, hx.1⟩
    rw [hcl.apply_eq_of_preconnectedSpace ⟨x, hx.1⟩ ⟨x₀, hx₀⟩] at h1
    rw [ae_iff] at h1
    convert h1 using 2
    ext y
    simp
  rw [ae_iff]
  convert hnull using 2
  ext y
  simp

/-- A field without strain in a connected open set is there an affine motion. -/
theorem IsWeakGrad.affine_on {u : E3 → E3} {G : E3 → M3} (hu : IsWeakGrad u G) {U : Set E3} (hU : IsOpen U)
    (hc : IsPreconnected U) (h : ∀ᵐ x, x ∈ U → symPart (G x) = 0) :
    ∃ (A : M3) (W : E3), ∀ᵐ x, x ∈ U → u x = W + mulV A x := by
  have hanti (i j : Fin 3) (ψ : E3 → ℝ) (hψ : ∀ x, x ∉ U → ψ x = 0) :
      ∫ x, G x i j * ψ x = - ∫ x, G x j i * ψ x := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    by_cases hxU : x ∈ U
    · have := congrFun (congrFun (hx hxU) i) j
      simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
        Matrix.zero_apply] at this
      have h2 : G x i j = - G x j i := by linarith
      rw [h2]; ring
    · simp [hψ x hxU]
  have hoff {φ : E3 → ℝ} (hs : tsupport φ ⊆ U) (k : Fin 3) (x : E3) (hx : x ∉ U) :
      fderiv ℝ φ x (basisVec k) = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hxs => hx (hs hxs))]
    simp
  have hzero (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
      (i j k : Fin 3) : ∫ x, G x i j * fderiv ℝ φ x (basisVec k) = 0 := by
    have hT (i j k : Fin 3) : ∫ x, G x i j * fderiv ℝ φ x (basisVec k) =
        ∫ x, G x i k * fderiv ℝ φ x (basisVec j) := by
      have h1 := hu.parts _ (contDiff_dirDeriv hφ (basisVec k))
        (hasCompactSupport_dirDeriv hcs (basisVec k)) i j
      have h2 := hu.parts _ (contDiff_dirDeriv hφ (basisVec j))
        (hasCompactSupport_dirDeriv hcs (basisVec j)) i k
      simp only [fderiv_dirDeriv_comm hφ _ (basisVec k) (basisVec j)] at h1
      linarith
    have a1 := hT i j k
    have a2 := hanti i k (fun x => fderiv ℝ φ x (basisVec j)) (hoff hs j)
    have a3 := hT k i j
    have a4 := hanti k j (fun x => fderiv ℝ φ x (basisVec i)) (hoff hs i)
    have a5 := hT j k i
    have a6 := hanti j i (fun x => fderiv ℝ φ x (basisVec k)) (hoff hs k)
    linarith
  choose A hA using fun i j => ae_const_on (hu.locInt_G i j) hU hc
    (fun φ hφ hcs hs k => hzero φ hφ hcs hs i j k)
  have hG : ∀ᵐ x, x ∈ U → G x = Matrix.of A := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hA i)] with x hx hxU
    ext i j
    exact hx i j hxU
  have hv := hu.add ((isWeakGrad_affine 0 (Matrix.of A)).smul (-1))
  choose W hW using fun i => ae_const_on (hv.locInt_u i) hU hc (fun φ hφ hcs hs j => by
    rw [hv.parts φ hφ hcs i j, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hG] with x hx
    by_cases hxU : x ∈ U
    · simp [hx hxU]
    · simp [image_eq_zero_of_notMem_tsupport (fun hxs => hxU (hs hxs))])
  refine ⟨Matrix.of A, WithLp.toLp 2 W, ?_⟩
  filter_upwards [ae_all_iff.mpr hW] with x hx hxU
  ext i
  have h1 := hx i hxU
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_add] at h1 ⊢
  change u x i = W i + mulV (Matrix.of A) x i
  linarith

theorem exists_add_latticeVec_mem_cell (b : Module.Basis (Fin 3) ℝ E3) (x : E3) :
    ∃ m : Fin 3 → ℤ, x + latticeVec b m ∈ cell b := by
  refine ⟨fun i => -⌊b.repr x i⌋, ?_⟩
  change ∀ i, b.repr (x + latticeVec b fun i => -⌊b.repr x i⌋) i ∈ Set.Ico (0 : ℝ) 1
  intro i
  have h : b.repr (latticeVec b fun i => -⌊b.repr x i⌋) i = -(⌊b.repr x i⌋ : ℝ) := by
    simp [latticeVec, Finsupp.single_apply]
  rw [map_add, Finsupp.add_apply, h, ← sub_eq_add_neg]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- A periodic field without strain in a connected periodic open set is constant there. -/
theorem IsH1Per.const_on {b : Module.Basis (Fin 3) ℝ E3} {u : E3 → E3} {G : E3 → M3} (hu : IsH1Per b u G)
    {U : Set E3} (hU : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty)
    (hper : ∀ x ∈ U, ∀ m, x + latticeVec b m ∈ U) (h : ∀ᵐ x, x ∈ U → symPart (G x) = 0) :
    ∃ W : E3, ∀ᵐ x, x ∈ U → u x = W := by
  obtain ⟨A, W, hA⟩ := hu.weak.affine_on hU hc h
  have hb (i : Fin 3) : mulVL A (b i) = 0 := by
    let m : Fin 3 → ℤ := Pi.single i 1
    have hm : latticeVec b m = b i := by
      simp [latticeVec, m, Pi.single_apply, ite_smul]
    have hs := (measurePreserving_add_right (volume : Measure E3) (latticeVec b m)).quasiMeasurePreserving.ae hA
    obtain ⟨x, hx, h1, h2⟩ := ((frequently_ae_mem_iff.mpr (hU.measure_pos volume hne).ne').and_eventually
      (hA.and hs)).exists
    have h3 := h2 (hper x hx m)
    rw [hu.per_u m x, h1 hx, ← mulVL_apply, ← mulVL_apply, map_add, hm] at h3
    have h4 : W + mulVL A x = W + (mulVL A x + mulVL A (b i)) := h3
    simpa using h4
  have hz : mulVL A = 0 := by
    have : (mulVL A : E3 →ₗ[ℝ] E3) = 0 := b.ext fun i => by simpa using hb i
    ext1 x
    simpa using LinearMap.congr_fun this x
  refine ⟨W, ?_⟩
  filter_upwards [hA] with x hx hxU
  rw [hx hxU, ← mulVL_apply, hz]
  simp

end SuspensionViscosity
