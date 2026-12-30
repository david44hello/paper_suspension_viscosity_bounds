-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Smooth radial coefficients that keep the equilibrium equations

The variable is the squared radius `s = r²` on `[0, S]`. A continuous function is approximated by smooth
functions that vanish near `S`. The mean value is corrected by a fixed bump, so that the averages
`(1/s) ∫₀ˢ` also vanish near `S`. In this way the relations between the coefficients of an axially symmetric
stress field hold exactly for the smooth coefficients.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-- Smooth functions that vanish from some point before `S` on and converge boundedly to `f` on `[0,S)`. -/
structure SmoothApprox (S : ℝ) (f : ℝ → ℝ) (e : ℕ → ℝ → ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (e n)
  off : ∀ n, ∃ a, 0 < a ∧ a < S ∧ ∀ s, a ≤ s → e n s = 0
  bound : ∃ C, ∀ n, ∀ s ∈ Icc 0 S, |e n s| ≤ C
  lim : ∀ s ∈ Ico 0 S, Tendsto (fun n => e n s) atTop (𝓝 (f s))

namespace SmoothApprox

variable {S : ℝ} {f : ℝ → ℝ} {e : ℕ → ℝ → ℝ}

theorem integrable (h : SmoothApprox S f e) (n : ℕ) (a b : ℝ) : IntervalIntegrable (e n) volume a b :=
  (h.smooth n).continuous.intervalIntegrable a b

theorem uIoc_sub {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) : Ι a b ⊆ Icc 0 S := fun _ hx =>
  ⟨(le_min ha.1 hb.1).trans hx.1.le, hx.2.trans (max_le ha.2 hb.2)⟩

theorem integral_tendsto (h : SmoothApprox S f e) {a b : ℝ} (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :
    Tendsto (fun n => ∫ t in a..b, e n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  obtain ⟨C, hC⟩ := h.bound
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => (h.smooth n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x hx => hC n x (uIoc_sub ha hb hx))
    intervalIntegrable_const ?_
  have hS : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ S := compl_mem_ae_iff.mpr (measure_singleton S)
  filter_upwards [hS] with x hx hm
  have hx' := uIoc_sub ha hb hm
  exact h.lim x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩

theorem integral_far (h : SmoothApprox S f e) (n : ℕ) :
    ∃ a, 0 < a ∧ a < S ∧ ∀ s, a ≤ s → ∫ t in S..s, e n t = 0 := by
  obtain ⟨a, h0, ha, hz⟩ := h.off n
  refine ⟨a, h0, ha, fun s hs => ?_⟩
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    exact hz t ((le_min ha.le hs).trans ht.1)

theorem primitive_deriv (h : SmoothApprox S f e) (n : ℕ) (a s : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, e n t) (e n s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.integrable n a s)
    (h.smooth n).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (h.smooth n).continuous.continuousAt

theorem primitive_smooth (h : SmoothApprox S f e) (n : ℕ) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..x, e n t) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (h.primitive_deriv n a x).differentiableAt, ?_⟩
  rw [show deriv (fun x => ∫ t in a..x, e n t) = e n from funext fun x => (h.primitive_deriv n a x).deriv]
  exact h.smooth n

/-- The primitives that vanish at `S`. -/
theorem primitive (hS : 0 < S) (h : SmoothApprox S f e) :
    SmoothApprox S (fun s => ∫ t in S..s, f t) (fun n s => ∫ t in S..s, e n t) where
  smooth n := h.primitive_smooth n S
  off n := h.integral_far n
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 ⟨le_rfl, hS.le⟩)
    refine ⟨C * S, fun n s hs => ?_⟩
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := S) (b := s) (f := e n) (C := C)
      fun x hx => hC n x (uIoc_sub ⟨hS.le, le_rfl⟩ hs hx)
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  lim s hs := h.integral_tendsto ⟨hS.le, le_rfl⟩ ⟨hs.1, hs.2.le⟩

theorem mul_const (c : ℝ) (h : SmoothApprox S f e) :
    SmoothApprox S (fun s => c * f s) (fun n s => c * e n s) where
  smooth n := contDiff_const.mul (h.smooth n)
  off n := by
    obtain ⟨a, h0, ha, hz⟩ := h.off n
    exact ⟨a, h0, ha, fun s hs => by rw [hz s hs, mul_zero]⟩
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    exact ⟨|c| * C, fun n s hs => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC n s hs) (abs_nonneg _)⟩
  lim s hs := (h.lim s hs).const_mul c

end SmoothApprox

open Real in
/-- Every continuous function has such an approximation, constant near zero. -/
theorem exists_smoothApprox {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 S)) :
    ∃ e, SmoothApprox S f e ∧ ∀ n, ∀ᶠ s in 𝓝 (0 : ℝ), e n s = f 0 := by
  choose p hp using fun n : ℕ =>
    exists_polynomial_near_of_continuousOn 0 S f hf (1 / ((n : ℝ) + 1)) (by positivity)
  let k : ℕ → ℝ := fun n => (n : ℝ) + 4
  have hk (n : ℕ) : 4 ≤ k n := by simp [k]
  have hkS (n : ℕ) : 0 < S / k n := div_pos hS (by linarith [hk n])
  let e : ℕ → ℝ → ℝ := fun n s => smoothTransition (k n * (1 - s / S) - 1) *
    (f 0 + smoothTransition (k n * (s / S) - 1) * ((p n).eval s - f 0))
  have hnear (n : ℕ) : ∀ᶠ s in 𝓝 (0 : ℝ), e n s = f 0 := by
    filter_upwards [Iio_mem_nhds (hkS n)] with s hs
    have hs' : k n * (s / S) < 1 := by
      have h1 : s < S / k n := hs
      rw [lt_div_iff₀ (by linarith [hk n])] at h1
      rw [mul_div_assoc', div_lt_one hS]
      linarith
    have h1 : smoothTransition (k n * (s / S) - 1) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have h2 : smoothTransition (k n * (1 - s / S) - 1) = 1 :=
      smoothTransition.one_of_one_le (by nlinarith [hk n])
    simp only [e, h1, h2]
    ring
  have hlarge {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, smoothTransition (k n * c - 1) = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply smoothTransition.one_of_one_le
    have h1 : 2 / c < k n := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [k]; linarith
    rw [div_lt_iff₀ hc] at h1
    linarith
  have hpoly (q : Polynomial ℝ) : ContDiff ℝ ∞ (fun s => q.eval s) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using q.contDiff_aeval (𝕜 := ℝ) ∞
  refine ⟨e, ⟨fun n => ?_, fun n => ?_, ?_, fun s hs => ?_⟩, hnear⟩
  · have h1 : ContDiff ℝ ∞ (fun s : ℝ => k n * (1 - s / S) - 1) := by fun_prop
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => k n * (s / S) - 1) := by fun_prop
    exact (smoothTransition.contDiff.comp h1).mul
      (contDiff_const.add ((smoothTransition.contDiff.comp h2).mul ((hpoly (p n)).sub contDiff_const)))
  · have hkp : 0 < k n := by linarith [hk n]
    have hle : S / k n ≤ S / 4 := div_le_div_of_nonneg_left hS.le (by norm_num) (hk n)
    refine ⟨S - S / k n, by linarith, by linarith [hkS n], fun s hs => ?_⟩
    have h1 : smoothTransition (k n * (1 - s / S) - 1) = 0 := by
      apply smoothTransition.zero_of_nonpos
      have h2 : 1 - s / S ≤ 1 / k n := by
        have h3 : 1 - 1 / k n ≤ s / S := by
          rw [le_div_iff₀ hS]
          calc (1 - 1 / k n) * S = S - S / k n := by ring
            _ ≤ s := hs
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2 hkp.le
      rw [mul_one_div_cancel hkp.ne'] at h4
      linarith
    simp only [e, h1, zero_mul]
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have h0 := hM 0 ⟨le_rfl, hS.le⟩
    refine ⟨|f 0| + 1 * ((M + 1) + |f 0|), fun n s hs => ?_⟩
    have hq : |(p n).eval s| ≤ M + 1 := by
      have h1 := (hp n s hs).le
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      have h3 : |f s| ≤ M := hM s hs
      calc |(p n).eval s| = |((p n).eval s - f s) + f s| := by ring_nf
        _ ≤ |(p n).eval s - f s| + |f s| := abs_add_le _ _
        _ ≤ M + 1 := by linarith
    have ht (x : ℝ) : |smoothTransition x| ≤ 1 := by
      rw [abs_of_nonneg (smoothTransition.nonneg x)]; exact smoothTransition.le_one x
    have h5 : |f 0 + smoothTransition (k n * (s / S) - 1) * ((p n).eval s - f 0)| ≤
        |f 0| + 1 * ((M + 1) + |f 0|) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul (ht _) ((abs_sub _ _).trans (add_le_add hq le_rfl)) (abs_nonneg _) zero_le_one
    simp only [e]
    rw [abs_mul]
    calc _ ≤ 1 * |f 0 + smoothTransition (k n * (s / S) - 1) * ((p n).eval s - f 0)| :=
          mul_le_mul_of_nonneg_right (ht _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h5
  · rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      exact tendsto_const_nhds.congr fun n => (hnear n).self_of_nhds.symm
    · have h1 : 0 < s / S := div_pos h0 hS
      have h2 : 0 < 1 - s / S := by rw [sub_pos, div_lt_one hS]; exact hs.2
      have h3 : Tendsto (fun n => (p n).eval s) atTop (𝓝 (f s)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.dist_eq]
        exact (hp n s ⟨hs.1, hs.2.le⟩).le
      refine h3.congr' ?_
      filter_upwards [hlarge h1, hlarge h2] with n hn1 hn2
      simp only [e, hn1, hn2]
      ring

/-- If the mean of `f` is zero, the approximation can have mean zero too. -/
theorem exists_smoothApprox_mean {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 S))
    (h0 : ∫ t in (0 : ℝ)..S, f t = 0) :
    ∃ e, SmoothApprox S f e ∧ (∀ n, ∀ᶠ s in 𝓝 (0 : ℝ), e n s = f 0) ∧
      ∀ n, ∫ t in (0 : ℝ)..S, e n t = 0 := by
  obtain ⟨e, he, hn⟩ := exists_smoothApprox hS hf
  let φ : ContDiffBump (S / 2) := ⟨S / 8, S / 4, by positivity, by linarith⟩
  let θ : ℝ → ℝ := φ.normed volume
  have hθ : ContDiff ℝ ∞ θ := φ.contDiff_normed
  have hsupp : Function.support θ = Metric.ball (S / 2) (S / 4) := φ.support_normed_eq
  have hzero {s : ℝ} (hs : S / 4 ≤ |s - S / 2|) : θ s = 0 := by
    by_contra h
    have h1 : s ∈ Function.support θ := h
    rw [hsupp, Metric.mem_ball, Real.dist_eq] at h1
    linarith
  have hone : ∫ t in (0 : ℝ)..S, θ t = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    · exact φ.integral_normed
    · rw [hsupp, Real.ball_eq_Ioo]
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 S) hθ.continuous.continuousOn
  let c : ℕ → ℝ := fun n => ∫ t in (0 : ℝ)..S, e n t
  have hc : Tendsto c atTop (𝓝 0) := by
    rw [← h0]
    exact he.integral_tendsto ⟨le_rfl, hS.le⟩ ⟨hS.le, le_rfl⟩
  obtain ⟨B, hB⟩ := hc.norm.bddAbove_range
  obtain ⟨C, hC⟩ := he.bound
  refine ⟨fun n s => e n s - c n * θ s, ⟨fun n => (he.smooth n).sub (contDiff_const.mul hθ), fun n => ?_,
    ⟨C + B * A, fun n s hs => ?_⟩, fun s hs => ?_⟩, fun n => ?_, fun n => ?_⟩
  · obtain ⟨a, ha0, ha, hz⟩ := he.off n
    refine ⟨max a (3 * S / 4), lt_max_of_lt_left ha0, max_lt ha (by linarith), fun s hs => ?_⟩
    have h1 : 3 * S / 4 ≤ s := (le_max_right _ _).trans hs
    rw [hz s ((le_max_left _ _).trans hs), hzero (by rw [abs_of_nonneg (by linarith)]; linarith)]
    ring
  · have h1 : |c n| ≤ B := hB ⟨n, rfl⟩
    have h2 : |θ s| ≤ A := hA s hs
    calc |e n s - c n * θ s| ≤ |e n s| + |c n * θ s| := abs_sub _ _
      _ ≤ C + B * A := by
        rw [abs_mul]
        exact add_le_add (hC n s hs) (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
  · simpa using (he.lim s hs).sub (hc.mul_const (θ s))
  · filter_upwards [hn n, Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < S / 4)] with s h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at h2
    rw [h1, hzero (by rw [abs_of_nonpos (by linarith)]; linarith)]
    ring
  · rw [intervalIntegral.integral_sub (he.integrable n _ _)
      ((hθ.continuous.const_mul (c n)).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hone]
    simp [c]

/-- The averages `(1/s) ∫₀ˢ` of an approximation with mean zero. -/
theorem SmoothApprox.average {S : ℝ} (hS : 0 < S) {f b : ℝ → ℝ} {e : ℕ → ℝ → ℝ} (h : SmoothApprox S f e)
    (hn : ∀ n, ∀ᶠ s in 𝓝 (0 : ℝ), e n s = f 0) (hm : ∀ n, ∫ t in (0 : ℝ)..S, e n t = 0)
    (hb : ∀ s ∈ Ioo 0 S, s * b s = ∫ t in (0 : ℝ)..s, f t) (hb0 : b 0 = f 0) :
    ∃ B : ℕ → ℝ → ℝ, SmoothApprox S b B ∧ ∀ n s, e n s = B n s + s * deriv (B n) s := by
  let I : ℕ → ℝ → ℝ := fun n s => ∫ t in (0 : ℝ)..s, e n t
  let B : ℕ → ℝ → ℝ := fun n s => if s = 0 then f 0 else I n s / s
  have hI (n : ℕ) (s : ℝ) : HasDerivAt (I n) (e n s) s := h.primitive_deriv n 0 s
  have hBne (n : ℕ) {s : ℝ} (hs : s ≠ 0) : B n =ᶠ[𝓝 s] fun t => I n t / t := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    simp only [B, if_neg ht]
  have hB0 (n : ℕ) : B n =ᶠ[𝓝 0] fun _ => f 0 := by
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.mp (hn n)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    by_cases h0 : s = 0
    · simp only [B, if_pos h0]
    · have h1 : I n s = s * f 0 := by
        have h2 : ∫ t in (0 : ℝ)..s, e n t = ∫ _t in (0 : ℝ)..s, f 0 := by
          apply intervalIntegral.integral_congr
          intro t ht
          apply hd
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs ⊢
          have h3 := abs_sub_left_of_mem_uIcc ht
          simp only [sub_zero] at h3
          exact h3.trans_lt hs
        simp only [I, h2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      simp only [B, if_neg h0, h1]
      field_simp
  refine ⟨B, ⟨fun n => ?_, fun n => ?_, ?_, fun s hs => ?_⟩, fun n s => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      exact contDiffAt_const.congr_of_eventuallyEq (hB0 n)
    · exact ((h.primitive_smooth n 0).contDiffAt.div contDiffAt_id hs).congr_of_eventuallyEq (hBne n hs)
  · obtain ⟨a, ha0, ha, hz⟩ := h.integral_far n
    refine ⟨a, ha0, ha, fun s hs => ?_⟩
    have h1 : I n s = 0 := by
      have h2 := intervalIntegral.integral_add_adjacent_intervals (h.integrable n 0 S) (h.integrable n S s)
      rw [hm n, hz s hs, add_zero] at h2
      exact h2.symm
    simp only [B, if_neg (ha0.trans_le hs).ne', h1, zero_div]
  · obtain ⟨C, hC⟩ := h.bound
    have hf0 : f 0 = e 0 0 := (hn 0).self_of_nhds.symm
    refine ⟨C, fun n s hs => ?_⟩
    by_cases h0 : s = 0
    · simp only [B, if_pos h0, hf0]
      exact hC 0 0 ⟨le_rfl, hS.le⟩
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (f := e n) (C := C)
        fun x hx => hC n x (SmoothApprox.uIoc_sub ⟨le_rfl, hS.le⟩ hs hx)
      rw [sub_zero, abs_of_pos hsp] at h1
      simp only [B, if_neg h0]
      rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
      exact h1
  · by_cases h0 : s = 0
    · subst h0
      simp only [B, if_pos, hb0]
      exact tendsto_const_nhds
    · have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have h1 := (h.integral_tendsto ⟨le_rfl, hS.le⟩ ⟨hs.1, hs.2.le⟩).div_const s
      rw [← hb s ⟨hsp, hs.2⟩, mul_div_cancel_left₀ _ h0] at h1
      simpa only [B, if_neg h0] using h1
  · by_cases h0 : s = 0
    · subst h0
      rw [(hn n).self_of_nhds, (hB0 n).eq_of_nhds]
      ring
    · have h1 := ((hI n s).div (hasDerivAt_id' s) h0).congr_of_eventuallyEq (hBne n h0)
      rw [h1.deriv, (hBne n h0).eq_of_nhds]
      field_simp
      ring

/-- The fundamental theorem in the squared radius. -/
theorem radial_ftc {R : ℝ} {F f : ℝ → ℝ} (hR : 0 < R) (hF : ContinuousOn F (Icc 0 R))
    (hf : ContinuousOn f (Icc 0 R)) (hd : ∀ r ∈ Ioo 0 R, HasDerivAt F (2 * r * f r) r) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R ^ 2) :
    ∫ t in a..b, f (√t) = F (√b) - F (√a) := by
  have hm : MapsTo Real.sqrt (Icc a b) (Icc 0 R) := fun t ht =>
    ⟨Real.sqrt_nonneg t, Real.sqrt_le_iff.mpr ⟨hR.le, ht.2.trans hb⟩⟩
  have hcF : ContinuousOn (fun t => F (√t)) (Icc a b) := hF.comp Real.continuous_sqrt.continuousOn hm
  have hcf : ContinuousOn (fun t => f (√t)) (Icc a b) := hf.comp Real.continuous_sqrt.continuousOn hm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcF (fun t ht => ?_)
    (hcf.intervalIntegrable_of_Icc hab)
  have ht0 : 0 < t := ha.trans_lt ht.1
  have hs0 : 0 < √t := Real.sqrt_pos.mpr ht0
  have hsR : √t < R := (Real.sqrt_lt' hR).mpr (ht.2.trans_le hb)
  have h := (hd (√t) ⟨hs0, hsR⟩).comp t (Real.hasDerivAt_sqrt ht0.ne')
  have h2 : 2 * √t * f (√t) * (1 / (2 * √t)) = f (√t) := by
    have := hs0.ne'
    field_simp
  rw [h2] at h
  exact h

/-- Smooth radial coefficients of an equilibrated stress field. The variable is `s = r²`, the coefficients
are pressure `Q`, shear `D` and `m D`, and their weighted derivatives. -/
theorem stress_approx {R : ℝ} (hR : 0 < R) {Q D L m dm : ℝ → ℝ}
    (hQ : ContinuousOn Q (Icc 0 R)) (hD : ContinuousOn D (Icc 0 R)) (hL : ContinuousOn L (Icc 0 R))
    (hm : ContinuousOn m (Icc 0 R)) (hdm : ContinuousOn dm (Icc 0 R))
    (hq : ∀ r ∈ Ioo 0 R, HasDerivAt Q (r * D r) r)
    (hd : ∀ r ∈ Ioo 0 R, HasDerivAt D ((L r - 2 * D r) / r) r)
    (hz : ∀ r ∈ Ioo 0 R, HasDerivAt m (dm r) r)
    (hQR : Q R = 0) (hDR : D R = 0) (hL0 : L 0 = 2 * D 0) :
    ∃ U : ℕ → ℝ → Fin 6 → ℝ,
      (∀ n i, ContDiff ℝ ∞ (fun s => U n s i)) ∧
      (∀ n s, deriv (fun t => U n t 0) s = U n s 1 / 2) ∧
      (∀ n s, U n s 3 = U n s 1 + s * deriv (fun t => U n t 1) s) ∧
      (∀ n s, U n s 4 = U n s 2 + s * deriv (fun t => U n t 2) s) ∧
      (∀ n s, R ^ 2 ≤ s → U n =ᶠ[𝓝 s] fun _ => 0) ∧
      (∃ C : ℝ, ∀ n s, s ∈ Icc 0 (R ^ 2) → ‖U n s‖ ≤ C) ∧
      ∀ r ∈ Ico 0 R, Tendsto (fun n => U n (r ^ 2)) atTop
        (𝓝 ![Q r, D r, m r * D r, L r / 2, (m r * L r + dm r * (r * D r)) / 2,
          -(m r ^ 2) * L r / 2 - m r * dm r * (r * D r)]) := by
  have hS : 0 < R ^ 2 := by positivity
  have hRR : √(R ^ 2) = R := Real.sqrt_sq hR.le
  have hmap : MapsTo Real.sqrt (Icc 0 (R ^ 2)) (Icc 0 R) := fun t ht =>
    ⟨Real.sqrt_nonneg t, Real.sqrt_le_iff.mpr ⟨hR.le, ht.2⟩⟩
  have hcomp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R)) : ContinuousOn (fun t => f (√t)) (Icc 0 (R ^ 2)) :=
    hf.comp Real.continuous_sqrt.continuousOn hmap
  let f3 : ℝ → ℝ := fun r => L r / 2
  let f4 : ℝ → ℝ := fun r => (m r * L r + dm r * (r * D r)) / 2
  let f5 : ℝ → ℝ := fun r => -(m r ^ 2) * L r / 2 - m r * dm r * (r * D r)
  have c3 : ContinuousOn f3 (Icc 0 R) := by unfold f3; fun_prop
  have c4 : ContinuousOn f4 (Icc 0 R) := by unfold f4; fun_prop
  have c5 : ContinuousOn f5 (Icc 0 R) := by unfold f5; fun_prop
  have hsq (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (fun r => r ^ 2 * D r) (2 * r * f3 r) r := by
    have h := ((hasDerivAt_id' r).fun_pow 2).fun_mul (hd r hr)
    have hr0 := hr.1.ne'
    convert h using 1
    simp only [f3]
    field_simp
    norm_num
    ring
  have hsm (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt (fun r => r ^ 2 * D r * m r) (2 * r * f4 r) r := by
    have h := (hsq r hr).fun_mul (hz r hr)
    convert h using 1
    simp only [f3, f4]
    ring
  have i3 {s : ℝ} (hs : s ∈ Icc 0 (R ^ 2)) : ∫ t in (0 : ℝ)..s, f3 (√t) = s * D (√s) := by
    rw [radial_ftc hR (F := fun r => r ^ 2 * D r) (by fun_prop) c3 hsq le_rfl hs.1 hs.2, Real.sq_sqrt hs.1]
    simp
  have i4 {s : ℝ} (hs : s ∈ Icc 0 (R ^ 2)) : ∫ t in (0 : ℝ)..s, f4 (√t) = s * (m (√s) * D (√s)) := by
    rw [radial_ftc hR (F := fun r => r ^ 2 * D r * m r) (by fun_prop) c4 hsm le_rfl hs.1 hs.2,
      Real.sq_sqrt hs.1]
    simp
    ring
  have hmem : R ^ 2 ∈ Icc 0 (R ^ 2) := ⟨hS.le, le_rfl⟩
  obtain ⟨e3, h3, n3, z3⟩ := exists_smoothApprox_mean hS (hcomp c3) (by rw [i3 hmem, hRR, hDR, mul_zero])
  obtain ⟨e4, h4, n4, z4⟩ := exists_smoothApprox_mean hS (hcomp c4)
    (by rw [i4 hmem, hRR, hDR, mul_zero, mul_zero])
  obtain ⟨e5, h5, -⟩ := exists_smoothApprox hS (hcomp c5)
  obtain ⟨e1, h1, k1⟩ := h3.average hS (b := fun s => D (√s)) n3 z3
    (fun s hs => (i3 ⟨hs.1.le, hs.2.le⟩).symm) (by simp only [f3, Real.sqrt_zero, hL0]; ring)
  obtain ⟨e2, h2, k2⟩ := h4.average hS (b := fun s => m (√s) * D (√s)) n4 z4
    (fun s hs => (i4 ⟨hs.1.le, hs.2.le⟩).symm) (by simp only [f4, Real.sqrt_zero, hL0]; ring)
  have h0 := (h1.primitive hS).mul_const (1 / 2)
  let U : ℕ → ℝ → Fin 6 → ℝ := fun n s =>
    ![1 / 2 * ∫ t in (R ^ 2)..s, e1 n t, e1 n s, e2 n s, e3 n s, e4 n s, e5 n s]
  have hU : ∀ i : Fin 6, SmoothApprox (R ^ 2)
      (fun s => ![1 / 2 * ∫ t in (R ^ 2)..s, D (√t), D (√s), m (√s) * D (√s), f3 (√s), f4 (√s), f5 (√s)] i)
      (fun n s => U n s i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  refine ⟨U, fun n i => (hU i).smooth n, fun n s => ?_, k1, k2, fun n s hs => ?_, ?_, fun r hr => ?_⟩
  · have h := (h1.primitive_deriv n (R ^ 2) s).const_mul (1 / 2)
    change deriv (fun t => 1 / 2 * ∫ x in (R ^ 2)..t, e1 n x) s = e1 n s / 2
    rw [h.deriv]
    ring
  · have hi (i : Fin 6) : ∀ᶠ t in 𝓝 s, U n t i = 0 := by
      obtain ⟨a, -, ha, hz⟩ := (hU i).off n
      filter_upwards [Ioi_mem_nhds (ha.trans_le hs)] with t ht
      exact hz t (le_of_lt ht)
    filter_upwards [eventually_all.mpr hi] with t ht
    exact funext ht
  · choose C hC using fun i => (hU i).bound
    refine ⟨∑ i, |C i|, fun n s hs => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    intro i
    exact (hC i n s hs).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  · have hrs : √(r ^ 2) = r := Real.sqrt_sq hr.1
    have hr2 : r ^ 2 ∈ Ico 0 (R ^ 2) := ⟨sq_nonneg r, pow_lt_pow_left₀ hr.2 hr.1 two_ne_zero⟩
    have hp : 1 / 2 * ∫ t in (R ^ 2)..(r ^ 2), D (√t) = Q r := by
      have h := radial_ftc hR (F := Q) (f := fun r => D r / 2) hQ (by fun_prop)
        (fun x hx => by convert hq x hx using 1; ring) hr2.1 hr2.2.le le_rfl
      rw [hRR, hrs, hQR, intervalIntegral.integral_div] at h
      rw [intervalIntegral.integral_symm]
      linarith
    rw [tendsto_pi_nhds]
    intro i
    have h := (hU i).lim _ hr2
    simp only [hrs, hp] at h
    exact h

namespace Gap.Profile

variable {g : Gap} (q : g.Profile)

/-- `P'(r)/r`, with the value `P''(0)` on the axis. -/
def slope (s : ℝ) : ℝ := if s = 0 then q.ddP 0 else q.dP s / s

theorem mul_slope (s : ℝ) : s * q.slope s = q.dP s := by
  by_cases hs : s = 0
  · simp [hs, q.dP_zero]
  · rw [slope, if_neg hs, mul_div_cancel₀ _ hs]

theorem slope_cont : ContinuousOn q.slope (Icc 0 g.R) := by
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp (q.hdP 0 hs)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht' hdist
    by_cases ht0 : t = 0
    · simpa [ht0] using hε
    · have h := hd (show t ∈ Icc 0 g.R \ {0} from ⟨ht', ht0⟩) hdist
      simpa [slope, ht0, slope_def_field, q.dP_zero] using h
  · have hc : ContinuousWithinAt (fun t => q.dP t / t) (Icc 0 g.R) s :=
      (q.hdP s hs).continuousWithinAt.div continuousWithinAt_id hs0
    apply hc.congr_of_eventuallyEq
    · filter_upwards [eventually_ne_nhds hs0 |>.filter_mono nhdsWithin_le_nhds] with t ht
      simp [slope, ht]
    · simp [slope, hs0]

theorem lap_eq (s : ℝ) : q.lap s = q.ddP s + q.slope s := by
  by_cases hs : s = 0
  · simp [lap, slope, hs, two_mul]
  · simp [lap, slope, hs]

theorem lap_cont : ContinuousOn q.lap (Icc 0 g.R) := by
  rw [show q.lap = fun s => q.ddP s + q.slope s from funext q.lap_eq]
  exact q.cont.add q.slope_cont

theorem slope_deriv (s : ℝ) (hs : s ∈ Ioo 0 g.R) :
    HasDerivAt q.slope ((q.lap s - 2 * q.slope s) / s) s := by
  have hn := hs.1.ne'
  have hd := (q.hdP s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have he : q.slope =ᶠ[𝓝 s] (fun t => q.dP t / t) := by
    filter_upwards [eventually_ne_nhds hn] with t ht
    simp [slope, ht]
  have h := (hd.div (hasDerivAt_id' s) hn).congr_of_eventuallyEq he
  convert h using 1
  rw [lap, if_neg hn, slope, if_neg hn]
  field_simp
  <;> ring

/-- Smooth radial coefficients that approximate the stress field of a gap. -/
theorem approx : ∃ U : ℕ → ℝ → Fin 6 → ℝ,
      (∀ n i, ContDiff ℝ ∞ (fun s => U n s i)) ∧
      (∀ n s, deriv (fun t => U n t 0) s = U n s 1 / 2) ∧
      (∀ n s, U n s 3 = U n s 1 + s * deriv (fun t => U n t 1) s) ∧
      (∀ n s, U n s 4 = U n s 2 + s * deriv (fun t => U n t 2) s) ∧
      (∀ n s, g.R ^ 2 ≤ s → U n =ᶠ[𝓝 s] fun _ => 0) ∧
      (∃ C : ℝ, ∀ n s, s ∈ Icc 0 (g.R ^ 2) → ‖U n s‖ ≤ C) ∧
      ∀ r ∈ Ico 0 g.R, Tendsto (fun n => U n (r ^ 2)) atTop
        (𝓝 ![q.P r, q.slope r, q.zm r * q.slope r, q.lap r / 2,
          (q.zm r * q.lap r + q.dzm r * (r * q.slope r)) / 2,
          -(q.zm r ^ 2) * q.lap r / 2 - q.zm r * q.dzm r * (r * q.slope r)]) :=
  stress_approx g.R_pos (fun s hs => (q.hP s hs).continuousWithinAt) q.slope_cont q.lap_cont
    (fun s hs => (q.hzm s hs).continuousWithinAt) q.cont_dzm
    (fun r hr => by
      rw [q.mul_slope]
      exact (q.hP r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    q.slope_deriv (fun r hr => (q.hzm r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    q.P_R (by rw [slope, if_neg g.R_pos.ne', q.dP_R, zero_div]) (by simp [lap, slope])

end Gap.Profile

end SuspensionViscosity
