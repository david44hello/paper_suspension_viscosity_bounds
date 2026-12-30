-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Proofs.ShellSolution
public import SuspensionViscosity.Proofs.BallGauss
/-!
# Theorem 5 (iii): the four channels of the convective force
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def rawChannel (L : ℝ) (c : Fin 4) (x : E3) : E3 :=
  ![toroidal gradH3 (tT3 L) x, poloidal 2 H20 gradH20 (tP20 L) x,
    poloidal 2 H22 gradH22 (tP22 L) x, poloidal 4 H4 gradH4 (tP4 L) x] c
private def totalField (L : ℝ) (x : E3) : E3 :=
  open Classical in
  if x ∈ shell 1 L then wShell L x else 0
private def totalForce : E3 → E3 :=
  convect (uIso 1 1) (uIso 1 1)
private def torRad (r : ℝ) : ℝ :=
  5 / 6 * (r ^ (-5 : ℤ) - r ^ (-7 : ℤ))
private def pol20Rad (r : ℝ) : ℝ :=
  -5 / 7 * r ^ (-10 : ℤ) + 25 / 42 * r ^ (-8 : ℤ) +
    5 / 42 * r ^ (-5 : ℤ)
private def pol22Rad (r : ℝ) : ℝ :=
  5 / 6 * r ^ (-5 : ℤ)
private def pol4Rad (r : ℝ) : ℝ :=
  5 / 224 * r ^ (-12 : ℤ) - 5 / 112 * r ^ (-10 : ℤ) +
    5 / 224 * r ^ (-7 : ℤ)
private def torVec (x : E3) : E3 := cross3 (gradH3 x) x
private def channelForce (c : Fin 4) (x : E3) : E3 :=
  ![torRad ‖x‖ • torVec x, (pol20Rad ‖x‖ * H20 x) • x,
    (pol22Rad ‖x‖ * H22 x) • x, (pol4Rad ‖x‖ * H4 x) • x] c
private lemma channel_inside {L : ℝ} {x : E3} (hx : x ∈ shell 1 L)
    (c : Fin 4) : shellChannel L c x = rawChannel L c x := by
  classical
  simp only [shellChannel, rawChannel, if_pos hx]
private lemma channel_outside {L : ℝ} {x : E3} (hx : x ∉ shell 1 L)
    (c : Fin 4) : shellChannel L c x = 0 := by
  classical
  simp only [shellChannel, if_neg hx]
private lemma channels_sum (L : ℝ) (x : E3) :
    ∑ c, shellChannel L c x = totalField L x := by
  classical
  by_cases hx : x ∈ shell 1 L
  · simp [channel_inside hx, rawChannel, totalField, hx, wShell,
      Fin.sum_univ_succ, add_assoc]
  · simp [channel_outside hx, totalField, hx]
private lemma values_sum (L : ℝ) :
    ∑ c, channelValue L c = cInFull L := by
  simp [channelValue, cInFull, Fin.sum_univ_succ, add_assoc]
private lemma shell_measurable (L : ℝ) : MeasurableSet (shell 1 L) := by
  have ho : IsOpen (shell 1 L) :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  exact ho.measurableSet
private lemma shell_nonzero {L : ℝ} {x : E3} (hx : x ∈ shell 1 L) :
    x ≠ 0 := by
  have h : 1 < ‖x‖ := hx.1
  intro e
  rw [e, norm_zero] at h
  exact (not_lt_of_ge zero_le_one) h
private lemma q6_pos {L : ℝ} (hL : 1 < L) : 0 < Q6 L := by
  have hl : 0 < L := by linarith
  unfold Q6
  positivity
private lemma q14_pos {L : ℝ} (hL : 1 < L) : 0 < Q14 L := by
  have hl : 0 < L := by linarith
  unfold Q14
  positivity
private def radU (l : ℕ) (t : List (ℝ × ℤ)) (r : ℝ) : ℝ :=
  laurent (t.map fun ck => (((l : ℝ) + 1 + ck.2) * ck.1, ck.2)) r
private def radV (l : ℕ) (t : List (ℝ × ℤ)) (r : ℝ) : ℝ :=
  laurent (t.map fun ck => (-(l : ℝ) * ck.2 * ck.1, ck.2 - 2)) r
private lemma poloidal_eq (l : ℕ) (H : E3 → ℝ) (g : E3 → E3)
    (t : List (ℝ × ℤ)) (x : E3) :
    poloidal l H g t x =
      radU l t ‖x‖ • g x + (radV l t ‖x‖ * H x) • x := rfl
private lemma tor_boundary {L r : ℝ} (hL : 1 < L) (hr : r = 1 ∨ r = L) :
    laurent (tT3 L) r = 0 := by
  have hl : 0 < L := by linarith
  have hd : 0 < L ^ 6 + L ^ 5 + L ^ 4 + L ^ 3 + L ^ 2 + L + 1 := by
    positivity
  rcases hr with rfl | rfl <;>
    norm_num [laurent, tT3, zpow_neg] <;>
    field_simp <;> ring
private lemma p20_boundary {L r : ℝ} (hL : 1 < L) (hr : r = 1 ∨ r = L) :
    radU 2 (tP20 L) r = 0 ∧ radV 2 (tP20 L) r = 0 := by
  have hl : 0 < L := by linarith
  have hq := q6_pos hL
  rcases hr with rfl | rfl <;> constructor <;>
    norm_num [radU, radV, laurent, tP20, zpow_neg] <;>
    field_simp <;> unfold Q6 <;> ring
private lemma p22_boundary {L r : ℝ} (hL : 1 < L) (hr : r = 1 ∨ r = L) :
    radU 2 (tP22 L) r = 0 ∧ radV 2 (tP22 L) r = 0 := by
  have hl : 0 < L := by linarith
  have hq := q6_pos hL
  rcases hr with rfl | rfl <;> constructor <;>
    norm_num [radU, radV, laurent, tP22, zpow_neg] <;>
    field_simp <;> unfold Q6 <;> ring
private lemma p4_boundary {L r : ℝ} (hL : 1 < L) (hr : r = 1 ∨ r = L) :
    radU 4 (tP4 L) r = 0 ∧ radV 4 (tP4 L) r = 0 := by
  have hl : 0 < L := by linarith
  have hq := q14_pos hL
  rcases hr with rfl | rfl <;> constructor <;>
    norm_num [radU, radV, laurent, tP4, zpow_neg] <;>
    field_simp <;> unfold Q14 <;> ring
private lemma raw_boundary {L : ℝ} (hL : 1 < L) (c : Fin 4) {x : E3}
    (hx : ‖x‖ = 1 ∨ ‖x‖ = L) : rawChannel L c x = 0 := by
  fin_cases c
  · simp [rawChannel, toroidal, tor_boundary hL hx]
  · obtain ⟨hu, hv⟩ := p20_boundary hL hx
    simp [rawChannel, poloidal_eq, hu, hv]
  · obtain ⟨hu, hv⟩ := p22_boundary hL hx
    simp [rawChannel, poloidal_eq, hu, hv]
  · obtain ⟨hu, hv⟩ := p4_boundary hL hx
    simp [rawChannel, poloidal_eq, hu, hv]
-- Pointwise equations for the individual modes.
private def polPressureCoeff (l m a : ℝ) : ℝ :=
  m * (m + l - 1) * (m + 2 * l + 1) * a
private def polForceCoeff (l m a : ℝ) : ℝ :=
  m * (m - 2) * (m + 2 * l + 1) * (m + 2 * l - 1) * a
private def polPressure (l : ℕ) (H : E3 → ℝ) (t : List (ℝ × ℤ))
    (x : E3) : ℝ :=
  laurent (t.map fun ck => (polPressureCoeff l ck.2 ck.1, ck.2 - 2)) ‖x‖ * H x
private def polForce (l : ℕ) (t : List (ℝ × ℤ)) (r : ℝ) : ℝ :=
  laurent (t.map fun ck => (polForceCoeff l ck.2 ck.1, ck.2 - 4)) r
private def torForce (t : List (ℝ × ℤ)) (r : ℝ) : ℝ :=
  laurent (t.map fun ck =>
    (-(ck.2 : ℝ) * ((ck.2 : ℝ) + 7) * ck.1, ck.2 - 2)) r
private lemma tor_force (L r : ℝ) : torForce (tT3 L) r = torRad r := by
  norm_num [torForce, tT3, laurent, torRad] <;> ring
private lemma p20_force (L r : ℝ) : polForce 2 (tP20 L) r = pol20Rad r := by
  norm_num [polForce, polForceCoeff, tP20, laurent, pol20Rad] <;> ring
private lemma p22_force (L r : ℝ) : polForce 2 (tP22 L) r = pol22Rad r := by
  norm_num [polForce, polForceCoeff, tP22, laurent, pol22Rad] <;> ring
private lemma p4_force (L r : ℝ) : polForce 4 (tP4 L) r = pol4Rad r := by
  norm_num [polForce, polForceCoeff, tP4, laurent, pol4Rad] <;> ring
private structure ShellEquation (u : E3 → E3) (p : E3 → ℝ)
    (f : E3 → E3) : Prop where
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ u x
  pressure : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ p x
  div : ∀ x, x ≠ 0 → ∑ i, fderiv ℝ u x (basisVec i) i = 0
  eqn : ∀ x, x ≠ 0 → ∀ i,
    -(∑ j, fderiv ℝ (fun y => fderiv ℝ u y (basisVec j) i) x (basisVec j))
      + fderiv ℝ p x (basisVec i) = f x i
private lemma tor_equation (t : List (ℝ × ℤ)) :
    ShellEquation (toroidal gradH3 t) (fun _ => 0)
      (fun x => torForce t ‖x‖ • torVec x) where
  smooth x hx := (toroidal_smooth_div t hx).1
  pressure _ _ := contDiffAt_const
  div x hx := (toroidal_smooth_div t hx).2
  eqn x hx i := by
    rw [toroidal_stokes t x hx i]
    simp [torForce, torVec]
private lemma pol_equation (l : ℕ) (H : E3 → ℝ) (g : E3 → E3)
    (hh : (l = 2 ∧ H = H20 ∧ g = gradH20) ∨
          (l = 2 ∧ H = H22 ∧ g = gradH22) ∨
          (l = 4 ∧ H = H4 ∧ g = gradH4))
    (t : List (ℝ × ℤ)) :
    ShellEquation (poloidal l H g t) (polPressure l H t)
      (fun x => (polForce l t ‖x‖ * H x) • x) where
  smooth x hx := (poloidal_smooth_div hh t hx).1
  pressure x hx := (poloidal_stokes hh t).1 x hx
  div x hx := (poloidal_smooth_div hh t hx).2
  eqn x hx i := (poloidal_stokes hh t).2 x hx i
private lemma raw_equation (L : ℝ) (c : Fin 4) :
    ∃ p, ShellEquation (rawChannel L c) p (channelForce c) := by
  fin_cases c
  · refine ⟨fun _ => 0, ?_⟩
    change ShellEquation (toroidal gradH3 (tT3 L)) (fun _ => 0)
      (fun x => torRad ‖x‖ • torVec x)
    simpa only [tor_force] using tor_equation (tT3 L)
  · refine ⟨polPressure 2 H20 (tP20 L), ?_⟩
    change ShellEquation (poloidal 2 H20 gradH20 (tP20 L))
      (polPressure 2 H20 (tP20 L))
      (fun x => (pol20Rad ‖x‖ * H20 x) • x)
    simpa only [p20_force] using
      pol_equation 2 H20 gradH20 (.inl ⟨rfl, rfl, rfl⟩) (tP20 L)
  · refine ⟨polPressure 2 H22 (tP22 L), ?_⟩
    change ShellEquation (poloidal 2 H22 gradH22 (tP22 L))
      (polPressure 2 H22 (tP22 L))
      (fun x => (pol22Rad ‖x‖ * H22 x) • x)
    simpa only [p22_force] using
      pol_equation 2 H22 gradH22 (.inr (.inl ⟨rfl, rfl, rfl⟩)) (tP22 L)
  · refine ⟨polPressure 4 H4 (tP4 L), ?_⟩
    change ShellEquation (poloidal 4 H4 gradH4 (tP4 L))
      (polPressure 4 H4 (tP4 L))
      (fun x => (pol4Rad ‖x‖ * H4 x) • x)
    simpa only [p4_force] using
      pol_equation 4 H4 gradH4 (.inr (.inr ⟨rfl, rfl, rfl⟩)) (tP4 L)
-- The weak equation for a smooth solution with zero boundary data.
private def zeroExtension (L : ℝ) (u : E3 → E3) (x : E3) : E3 :=
  open Classical in
  if x ∈ shell 1 L then u x else 0
private def shellJac (u : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => fderiv ℝ u x (basisVec j) i
private lemma mem_shell_one {L : ℝ} {x : E3} :
    x ∈ shell 1 L ↔ 1 < ‖x‖ ∧ ‖x‖ < L := by
  simp [shell]
private lemma shell_open (L : ℝ) : IsOpen (shell 1 L) := by
  change IsOpen ({x : E3 | 1 < ‖x‖} ∩ {x : E3 | ‖x‖ < L * 1})
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
private lemma ae_ne_radius (r : ℝ) :
    ∀ᵐ x : E3, ‖x‖ ≠ r := by
  rw [ae_iff]
  simpa [Metric.sphere, dist_zero_right] using
    (Measure.addHaar_sphere (volume : Measure E3) (0 : E3) r)
private lemma smooth_shell_extension {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : ℝ} (hL : 1 < L) (f : E3 → F)
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ∃ u : E3 → F, ContDiff ℝ ∞ u ∧
      (∀ x, L + 2 < ‖x‖ → u x = 0) ∧
      ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ L → u =ᶠ[𝓝 x] f := by
  let a : ContDiffBump (0 : E3) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : E3) :=
    ⟨L + 1, L + 2, by linarith, by linarith⟩
  let u : E3 → F := fun x => (b x * (1 - a x)) • f x
  refine ⟨u, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      have hc : ContDiffAt ℝ ∞ (fun _ : E3 => (0 : F)) 0 :=
        contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : E3) a.rIn_pos] with y hy
      have ha : a y = 1 :=
        a.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [u, ha]
    · have ha : ContDiffAt ℝ ∞ a x := a.contDiff.contDiffAt
      have hb : ContDiffAt ℝ ∞ b x := b.contDiff.contDiffAt
      exact (hb.mul (contDiffAt_const.sub ha)).smul (hf x hx)
  · intro x hx
    have hb : b x = 0 := by
      apply b.zero_of_le_dist
      rw [dist_zero_right]
      exact hx.le
    simp [u, hb]
  · intro x hx hxl
    have ha : a.rOut < ‖x‖ := by
      change 1 / 2 < ‖x‖
      linarith
    have hb : ‖x‖ < b.rIn := by
      change ‖x‖ < L + 1
      linarith
    have hn : {y : E3 | a.rOut < ‖y‖ ∧ ‖y‖ < b.rIn} ∈ 𝓝 x :=
      (continuous_norm.tendsto x) (Ioo_mem_nhds ha hb)
    filter_upwards [hn] with y hy
    have hay : a y = 0 := by
      apply a.zero_of_le_dist
      rw [dist_zero_right]
      exact hy.1.le
    have hby : b y = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy.2.le
    simp [u, hay, hby]
private lemma compact_of_zero_far {F : Type} [Zero F] {f : E3 → F}
    {R : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  refine (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    isClosed_closure ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h => hx (hf x h))
private lemma square_of_zero_far {f : E3 → ℝ} {R : ℝ}
    (hc : Continuous f) (hf : ∀ x, R < ‖x‖ → f x = 0) :
    MemLp f 2 volume := by
  exact hc.memLp_of_hasCompactSupport (compact_of_zero_far hf)
private lemma fderiv_zero_far {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E3 → F} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) {x : E3} (hx : R < ‖x‖) :
    fderiv ℝ f x = 0 := by
  have hn : {y : E3 | R < ‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have he : f =ᶠ[𝓝 x] fun _ => (0 : F) := by
    filter_upwards [hn] with y hy
    exact hf y hy
  rw [he.fderiv_eq]
  simp
private lemma shellJac_smooth {u : E3 → E3} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => shellJac u x i j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have ha : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (basisVec j)) :=
    hd.clm_apply contDiff_const
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp ha
private lemma shell_boundary_point {L : ℝ} (hL : 1 < L) {x y : E3}
    (hx : x ∈ shell 1 L) (hy : y ∉ shell 1 L) :
    ∃ z : E3, (‖z‖ = 1 ∨ ‖z‖ = L) ∧ ‖x - z‖ ≤ ‖x - y‖ := by
  obtain ⟨hx1, hxL⟩ := mem_shell_one.mp hx
  have hx0 : 0 < ‖x‖ := by linarith
  have hr : ∃ r : ℝ, (r = 1 ∨ r = L) ∧ 0 ≤ r ∧
      |‖x‖ - r| ≤ |‖x‖ - ‖y‖| := by
    by_cases hy1 : 1 < ‖y‖
    · have hyL : L ≤ ‖y‖ :=
        le_of_not_gt fun h => hy (mem_shell_one.mpr ⟨hy1, h⟩)
      refine ⟨L, Or.inr rfl, by linarith, ?_⟩
      rw [abs_of_nonpos (by linarith : ‖x‖ - L ≤ 0),
        abs_of_nonpos (by linarith : ‖x‖ - ‖y‖ ≤ 0)]
      linarith
    · refine ⟨1, Or.inl rfl, zero_le_one, ?_⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - 1),
        abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - ‖y‖)]
      linarith
  obtain ⟨r, hr, hr0, hdist⟩ := hr
  refine ⟨(r / ‖x‖) • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hx0.le),
      div_mul_cancel₀ _ hx0.ne']
    exact hr
  · calc
      ‖x - (r / ‖x‖) • x‖ = ‖(1 - r / ‖x‖) • x‖ := by
        rw [sub_smul, one_smul]
      _ = |(1 - r / ‖x‖) * ‖x‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg x)]
      _ = |‖x‖ - r| := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
      _ ≤ |‖x‖ - ‖y‖| := hdist
      _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
private lemma zeroExtension_lipschitz {L : ℝ} (hL : 1 < L)
    {u w : E3 → E3} (hu : ContDiff ℝ ∞ u)
    (he : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ L → u =ᶠ[𝓝 x] w)
    (hb : ∀ x, ‖x‖ = 1 ∨ ‖x‖ = L → w x = 0) :
    ∃ K : NNReal, LipschitzWith K (zeroExtension L w) := by
  classical
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) L).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let K : NNReal := Real.toNNReal C
  have hbound : ∀ x ∈ Metric.closedBall (0 : E3) L, ‖fderiv ℝ u x‖ ≤ (K : ℝ) := by
    intro x hx
    exact (hC x hx).trans (Real.le_coe_toNNReal C)
  have hlip (x y : E3) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
      ‖u x - u y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    have hx' : x ∈ Metric.closedBall (0 : E3) L := by
      simpa [Metric.mem_closedBall] using hx
    have hy' : y ∈ Metric.closedBall (0 : E3) L := by
      simpa [Metric.mem_closedBall] using hy
    exact (convex_closedBall (0 : E3) L).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable (by simp) z) hbound hy' hx'
  have hin (x : E3) (hx : x ∈ shell 1 L) :
      zeroExtension L w x = u x := by
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    simp [zeroExtension, hx, (he x h1.le h2.le).eq_of_nhds]
  have hout (x : E3) (hx : x ∉ shell 1 L) :
      zeroExtension L w x = 0 := by
    simp [zeroExtension, hx]
  have hcross (x y : E3) (hx : x ∈ shell 1 L) (hy : y ∉ shell 1 L) :
      ‖zeroExtension L w x - zeroExtension L w y‖ ≤
        (K : ℝ) * ‖x - y‖ := by
    obtain ⟨z, hz, hdist⟩ := shell_boundary_point hL hx hy
    have hz1 : 1 ≤ ‖z‖ := by rcases hz with h | h <;> linarith
    have hzL : ‖z‖ ≤ L := by rcases hz with h | h <;> linarith
    have huz : u z = 0 := (he z hz1 hzL).eq_of_nhds.trans (hb z hz)
    rw [hin x hx, hout y hy, ← huz]
    exact (hlip x z (mem_shell_one.mp hx).2.le hzL).trans
      (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
  refine ⟨K, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  by_cases hx : x ∈ shell 1 L
  · by_cases hy : y ∈ shell 1 L
    · rw [hin x hx, hin y hy]
      exact hlip x y (mem_shell_one.mp hx).2.le (mem_shell_one.mp hy).2.le
    · exact hcross x y hx hy
  · by_cases hy : y ∈ shell 1 L
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact hcross y x hy hx
    · rw [hout x hx, hout y hy, sub_zero, norm_zero]
      positivity
private lemma weak_zero_on {u : E3 → E3} {G : E3 → M3}
    (hG : IsWeakGrad u G) {S : Set E3} (hS : IsOpen S)
    (hu : ∀ᵐ x, x ∈ S → u x = 0) :
    ∀ᵐ x, x ∈ S → G x = 0 := by
  have ha : ∀ᵐ x ∂(volume.restrict S), u x = 0 + mulV 0 x := by
    filter_upwards [ae_restrict_mem hS.measurableSet, ae_restrict_of_ae hu]
      with x hx h
    rw [h hx]
    ext i
    simp [mulV]
  exact (ae_restrict_iff' hS.measurableSet).mp
    (hG.eq_of_affine_on hS 0 0 ha)
private lemma weak_zero_off_shell {L : ℝ} {u : E3 → E3} {G : E3 → M3}
    (hG : IsWeakGrad u G)
    (hu : ∀ᵐ x, x ∉ shell 1 L → u x = 0) :
    ∀ᵐ x, x ∉ shell 1 L → G x = 0 := by
  let S := {x : E3 | ‖x‖ < 1 ∨ L < ‖x‖}
  have hS : IsOpen S :=
    (isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const continuous_norm)
  have hz : ∀ᵐ x, x ∈ S → u x = 0 := by
    filter_upwards [hu] with x h hx
    apply h
    intro hmem
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hmem
    rcases hx with h' | h' <;> linarith
  filter_upwards [weak_zero_on hG hS hz, ae_ne_radius 1, ae_ne_radius L]
    with x h hx1 hxL hx
  apply h
  change ‖x‖ < 1 ∨ L < ‖x‖
  by_contra! hn
  exact hx (mem_shell_one.mpr
    ⟨lt_of_le_of_ne hn.1 (Ne.symm hx1), lt_of_le_of_ne hn.2 hxL⟩)
private lemma weak_shell_inside {L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hG : IsWeakGrad (zeroExtension L w) G) {u : E3 → E3}
    (hu : ContDiff ℝ ∞ u)
    (he : ∀ x ∈ shell 1 L, u =ᶠ[𝓝 x] w) :
    ∀ᵐ x, x ∈ shell 1 L → G x = shellJac u x := by
  classical
  have hU : IsWeakGrad u (shellJac u) :=
    isWeakGrad_of_contDiff (hu.of_le (by simp))
  have hd := hG.add (hU.smul (-1))
  have hz : ∀ᵐ x, x ∈ shell 1 L →
      zeroExtension L w x + (-1 : ℝ) • u x = 0 := by
    filter_upwards with x hx
    simp [zeroExtension, hx, (he x hx).eq_of_nhds]
  filter_upwards [weak_zero_on hd (shell_open L) hz] with x hx hxs
  simpa only [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using hx hxs
private lemma smooth_shell_mem {L : ℝ} (hL : 1 < L) (u : E3 → E3)
    (hu : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ u x)
    (hd : ∀ x, x ≠ 0 → ∑ i, fderiv ℝ u x (basisVec i) i = 0)
    (hb : ∀ x, ‖x‖ = 1 ∨ ‖x‖ = L → u x = 0) :
    ∃ G, IsH10Sigma (shell 1 L) (zeroExtension L u) G := by
  classical
  obtain ⟨U, hU, hfar, he⟩ := smooth_shell_extension hL u hu
  obtain ⟨K, hK⟩ := zeroExtension_lipschitz hL hU he hb
  let G : E3 → M3 := fun x =>
    Matrix.of fun i j => lineDeriv ℝ (fun y => zeroExtension L u y i) x (basisVec j)
  have hG : IsWeakGrad (zeroExtension L u) G := isWeakGrad_of_lipschitz hK
  have he' : ∀ x ∈ shell 1 L, U =ᶠ[𝓝 x] u := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    exact he x h1.le h2.le
  have hz : ∀ᵐ x, x ∉ shell 1 L → zeroExtension L u x = 0 := by
    filter_upwards with x hx
    simp [zeroExtension, hx]
  have hin := weak_shell_inside hG hU he'
  have hout := weak_zero_off_shell hG hz
  refine ⟨G, hG, hz, ?_, ?_, ?_⟩
  · intro i
    have hc : Continuous (fun x => U x i) :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hU.continuous
    have hm : MemLp (fun x => U x i) 2 volume := by
      apply square_of_zero_far (R := L + 2) hc
      intro x hx
      simp [hfar x hx]
    have heq : (shell 1 L).indicator (fun x => U x i) =ᵐ[volume]
        (fun x => zeroExtension L u x i) := by
      filter_upwards with x
      by_cases hx : x ∈ shell 1 L
      · simp [Set.indicator_of_mem hx, zeroExtension, hx, (he' x hx).eq_of_nhds]
      · simp [Set.indicator_of_notMem hx, zeroExtension, hx]
    exact (memLp_congr_ae heq).mp
      (hm.indicator (shell_open L).measurableSet.nullMeasurableSet)
  · intro i j
    have hm : MemLp (fun x => shellJac U x i j) 2 volume := by
      apply square_of_zero_far (R := L + 2) (shellJac_smooth hU i j).continuous
      intro x hx
      simp [shellJac, fderiv_zero_far hfar hx]
    have heq : (shell 1 L).indicator (fun x => shellJac U x i j) =ᵐ[volume]
        (fun x => G x i j) := by
      filter_upwards [hin, hout] with x hi ho
      by_cases hx : x ∈ shell 1 L
      · simp [Set.indicator_of_mem hx, hi hx]
      · simp [Set.indicator_of_notMem hx, ho hx]
    exact (memLp_congr_ae heq).mp
      (hm.indicator (shell_open L).measurableSet.nullMeasurableSet)
  · unfold IsSolenoidal
    filter_upwards [hin, hout] with x hi ho
    by_cases hx : x ∈ shell 1 L
    · rw [hi hx]
      change ∑ i, fderiv ℝ U x (basisVec i) i = 0
      rw [(he' x hx).fderiv_eq]
      exact hd x (shell_nonzero hx)
    · simp [ho hx]
private lemma integral_grid (F : Fin 3 → Fin 3 → E3 → ℝ)
    (hF : ∀ i j, Integrable (F i j) volume) :
    (∫ x, ∑ i, ∑ j, F i j x) = ∑ i, ∑ j, ∫ x, F i j x := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finsetSum]
    exact fun j _ => hF i j
  · intro i _
    apply integrable_finsetSum
    exact fun j _ => hF i j
private lemma weak_matrix_test {S : Set E3} {v : E3 → E3} {Gv : E3 → M3}
    (hv : IsH10Sigma S v Gv)
    (T : Fin 3 → Fin 3 → E3 → ℝ) (hT : ∀ i j, ContDiff ℝ ∞ (T i j))
    {R : ℝ} (hfar : ∀ i j x, R < ‖x‖ → T i j x = 0) :
    (∫ x, ∑ i, ∑ j, Gv x i j * T i j x) =
      ∫ x, -(∑ i, ∑ j, v x i * fderiv ℝ (T i j) x (basisVec j)) := by
  let A := fun (i j : Fin 3) (x : E3) => Gv x i j * T i j x
  let B := fun (i j : Fin 3) (x : E3) =>
    v x i * fderiv ℝ (T i j) x (basisVec j)
  have hA : ∀ i j, Integrable (A i j) volume := by
    intro i j
    have hm : MemLp (T i j) 2 volume :=
      square_of_zero_far (hT i j).continuous (hfar i j)
    exact (hv.l2_G i j).integrable_mul hm
  have hB : ∀ i j, Integrable (B i j) volume := by
    intro i j
    have hd : ContDiff ℝ ∞ (fderiv ℝ (T i j)) :=
      (hT i j).fderiv_right (by simp)
    have hc : Continuous (fun x => fderiv ℝ (T i j) x (basisVec j)) :=
      hd.continuous.clm_apply continuous_const
    have hm : MemLp (fun x => fderiv ℝ (T i j) x (basisVec j)) 2 volume := by
      apply square_of_zero_far (R := R) hc
      intro x hx
      simp [fderiv_zero_far (hfar i j) hx]
    exact (hv.l2_w i).integrable_mul hm
  change (∫ x, ∑ i, ∑ j, A i j x) = ∫ x, -(∑ i, ∑ j, B i j x)
  rw [integral_neg, integral_grid A hA, integral_grid B hB,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hp : (∫ x, B i j x) = -∫ x, A i j x :=
    hv.weak.parts (T i j) (hT i j) (compact_of_zero_far (hfar i j)) i j
  rw [hp, neg_neg]
private def shellStress (u : E3 → E3) (p : E3 → ℝ) (i j : Fin 3) :
    E3 → ℝ :=
  fun x => shellJac u x i j - if j = i then p x else 0
private lemma shellStress_smooth {u : E3 → E3} {p : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (i j : Fin 3) :
    ContDiff ℝ ∞ (shellStress u p i j) := by
  by_cases h : j = i
  · rw [show shellStress u p i j = fun x => shellJac u x i j - p x by funext x; simp [shellStress, h]]
    exact (shellJac_smooth hu i j).sub hp
  · rw [show shellStress u p i j = fun x => shellJac u x i j by funext x; simp [shellStress, h]]
    exact shellJac_smooth hu i j
private lemma shellStress_pair (u : E3 → E3) (p : E3 → ℝ) (x : E3)
    (A : M3) (hA : A.trace = 0) :
    (∑ i, ∑ j, A i j * shellStress u p i j x) = frob (shellJac u x) A := by
  have ht : ∑ i, A i i = 0 := hA
  simp only [shellStress, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, ht, zero_mul, sub_zero]
  unfold frob
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _
private lemma shellStress_div {u U : E3 → E3} {p P : E3 → ℝ}
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    {x : E3} (he : U =ᶠ[𝓝 x] u) (hep : P =ᶠ[𝓝 x] p) (i : Fin 3) :
    -(∑ j, fderiv ℝ (shellStress U P i j) x (basisVec j)) =
      -(∑ j, fderiv ℝ (fun y => fderiv ℝ u y (basisVec j) i) x (basisVec j))
        + fderiv ℝ p x (basisVec i) := by
  have hj (j : Fin 3) :
      (fun y => shellJac U y i j) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ u y (basisVec j) i) := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    exact congrArg (fun A : E3 →L[ℝ] E3 => A (basisVec j) i) (Filter.EventuallyEq.fderiv_eq hy)
  have hd (j : Fin 3) :
      fderiv ℝ (shellStress U P i j) x (basisVec j) =
        fderiv ℝ (fun y => fderiv ℝ u y (basisVec j) i) x (basisVec j) -
          if j = i then fderiv ℝ p x (basisVec i) else 0 := by
    by_cases h : j = i
    · subst j
      have hs : shellStress U P i i = (fun y => shellJac U y i i) - P := by
        funext y
        simp [shellStress]
      rw [hs, fderiv_sub ((shellJac_smooth hU i i).differentiable (by simp) x)
        (hP.differentiable (by simp) x), if_pos rfl]
      change fderiv ℝ (fun y => shellJac U y i i) x (basisVec i) - fderiv ℝ P x (basisVec i) = _
      rw [(hj i).fderiv_eq, hep.fderiv_eq]
    · have hs : shellStress U P i j = fun y => shellJac U y i j := by
        funext y
        simp [shellStress, h]
      rw [hs, (hj j).fderiv_eq, if_neg h, sub_zero]
  rw [Finset.sum_congr rfl (fun j _ => hd j), Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i,
    if_pos (Finset.mem_univ i)]
  ring
private lemma smooth_shell_weak {L : ℝ} (hL : 1 < L)
    {u f : E3 → E3} {p : E3 → ℝ} (he : ShellEquation u p f)
    {G : E3 → M3} (hm : IsH10Sigma (shell 1 L) (zeroExtension L u) G)
    {v : E3 → E3} {Gv : E3 → M3} (hv : IsH10Sigma (shell 1 L) v Gv) :
    (∫ x, frob (G x) (Gv x)) = pairing (shell 1 L) f v := by
  classical
  obtain ⟨U, hU, hfar, hu⟩ := smooth_shell_extension hL u he.smooth
  obtain ⟨P, hP, hpfar, hp⟩ := smooth_shell_extension hL p he.pressure
  have hu' : ∀ x ∈ shell 1 L, U =ᶠ[𝓝 x] u := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    exact hu x h1.le h2.le
  have hp' : ∀ x ∈ shell 1 L, P =ᶠ[𝓝 x] p := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    exact hp x h1.le h2.le
  have hin := weak_shell_inside hm.weak hU hu'
  have hout := weak_zero_off_shell hm.weak hm.zero_off
  have hvout := weak_zero_off_shell hv.weak hv.zero_off
  have hT : ∀ i j x, L + 2 < ‖x‖ → shellStress U P i j x = 0 := by
    intro i j x hx
    simp [shellStress, shellJac, fderiv_zero_far hfar hx, hpfar x hx]
  have ht := weak_matrix_test hv (shellStress U P)
    (shellStress_smooth hU hP) hT
  calc
    (∫ x, frob (G x) (Gv x)) =
        ∫ x, ∑ i, ∑ j, Gv x i j * shellStress U P i j x := by
      apply integral_congr_ae
      filter_upwards [hin, hout, hvout, hv.div] with x hi ho hvo hd
      by_cases hx : x ∈ shell 1 L
      · rw [hi hx]
        exact (shellStress_pair U P x (Gv x) hd).symm
      · simp [ho hx, hvo hx, frob]
    _ = ∫ x, -(∑ i, ∑ j, v x i *
        fderiv ℝ (shellStress U P i j) x (basisVec j)) := ht
    _ = pairing (shell 1 L) f v := by
      unfold pairing
      rw [← integral_indicator (shell_measurable L)]
      apply integral_congr_ae
      filter_upwards [hv.zero_off] with x hzero
      by_cases hx : x ∈ shell 1 L
      · rw [Set.indicator_of_mem hx]
        have heq (i : Fin 3) :
            -(∑ j, fderiv ℝ (shellStress U P i j) x (basisVec j)) = f x i := by
          rw [shellStress_div hU hP (hu' x hx) (hp' x hx)]
          exact he.eqn x (shell_nonzero hx) i
        calc
          -(∑ i, ∑ j, v x i *
              fderiv ℝ (shellStress U P i j) x (basisVec j)) =
              ∑ i, v x i * f x i := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [← Finset.mul_sum, ← mul_neg, heq i]
          _ = ⟪f x, v x⟫ := by
            simp [PiLp.inner_apply, real_inner_comm, mul_comm]
      · rw [Set.indicator_of_notMem hx]
        simp [hzero hx]
private lemma channel_mem_weak {L : ℝ} (hL : 1 < L) (c : Fin 4) :
    ∃ G, IsH10Sigma (shell 1 L) (shellChannel L c) G ∧
      ∀ v Gv, IsH10Sigma (shell 1 L) v Gv →
        (∫ x, frob (G x) (Gv x)) = pairing (shell 1 L) (channelForce c) v := by
  obtain ⟨p, hp⟩ := raw_equation L c
  obtain ⟨G, hG⟩ := smooth_shell_mem hL (rawChannel L c) hp.smooth hp.div
    (fun _ hx => raw_boundary hL c hx)
  refine ⟨G, hG, ?_⟩
  intro v Gv hv
  exact smooth_shell_weak hL hp hG hv
-- Angular identities.
private lemma inner_three (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, real_inner_comm, mul_comm,
    add_assoc]
private lemma tor_tangent (x : E3) : ⟪x, torVec x⟫ = 0 := by
  rw [inner_three]
  simp [torVec, cross3, gradH3]
  ring
private lemma euler20 (x : E3) : ⟪x, gradH20 x⟫ = 2 * H20 x := by
  rw [inner_three]
  simp [gradH20, H20]
  ring
private lemma euler22 (x : E3) : ⟪x, gradH22 x⟫ = 2 * H22 x := by
  rw [inner_three]
  simp [gradH22, H22]
  ring
private lemma euler4 (x : E3) : ⟪x, gradH4 x⟫ = 4 * H4 x := by
  rw [inner_three]
  simp [gradH4, H4]
  ring
private lemma radial_combination (l : ℕ) (t : List (ℝ × ℤ)) {r : ℝ}
    (hr : r ≠ 0) :
    (l : ℝ) * radU l t r + r ^ 2 * radV l t r =
      (l : ℝ) * ((l : ℝ) + 1) * laurent t r := by
  induction t with
  | nil => simp [radU, radV, laurent]
  | cons a t ih =>
    rcases a with ⟨c, k⟩
    have hk : r ^ (k - 2) = r ^ k / r ^ (2 : ℕ) := by
      rw [zpow_sub₀ hr]
      norm_num
    simp only [radU, radV, laurent, List.map_cons, List.sum_cons] at ih ⊢
    have ht : r ^ 2 * (-(l : ℝ) * k * c * r ^ (k - 2)) =
        -(l : ℝ) * k * c * r ^ k := by
      rw [hk]
      field_simp
    linear_combination ih + ht
private lemma poloidal_dot (l : ℕ) (H : E3 → ℝ) (g : E3 → E3)
    (t : List (ℝ × ℤ)) {x : E3} (hx : x ≠ 0)
    (he : ⟪x, g x⟫ = (l : ℝ) * H x) :
    ⟪x, poloidal l H g t x⟫ =
      (l : ℝ) * ((l : ℝ) + 1) * laurent t ‖x‖ * H x := by
  rw [poloidal_eq, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, he, real_inner_self_eq_norm_sq]
  have h := radial_combination l t (norm_ne_zero_iff.mpr hx)
  linear_combination H x * h
private lemma raw_dot_zero (L : ℝ) (x : E3) :
    ⟪x, rawChannel L 0 x⟫ = 0 := by
  change ⟪x, laurent (tT3 L) ‖x‖ • torVec x⟫ = 0
  rw [real_inner_smul_right, tor_tangent, mul_zero]
private lemma raw_dot_20 (L : ℝ) {x : E3} (hx : x ≠ 0) :
    ⟪x, rawChannel L 1 x⟫ = 6 * laurent (tP20 L) ‖x‖ * H20 x := by
  have h := poloidal_dot 2 H20 gradH20 (tP20 L) hx (by
    simpa using euler20 x)
  norm_num at h
  exact h
private lemma raw_dot_22 (L : ℝ) {x : E3} (hx : x ≠ 0) :
    ⟪x, rawChannel L 2 x⟫ = 6 * laurent (tP22 L) ‖x‖ * H22 x := by
  have h := poloidal_dot 2 H22 gradH22 (tP22 L) hx (by
    simpa using euler22 x)
  norm_num at h
  exact h
private lemma raw_dot_4 (L : ℝ) {x : E3} (hx : x ≠ 0) :
    ⟪x, rawChannel L 3 x⟫ = 20 * laurent (tP4 L) ‖x‖ * H4 x := by
  have h := poloidal_dot 4 H4 gradH4 (tP4 L) hx (by
    simpa using euler4 x)
  norm_num at h
  exact h
private def oddProd : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (n : ℝ) + 1) * oddProd n
private def sphereMoment (i j k : ℕ) : ℝ :=
  oddProd i * oddProd j * oddProd k / oddProd (i + j + k + 1)
private def mon (i j k : ℕ) (x : E3) : ℝ :=
  x 0 ^ (2 * i) * x 1 ^ (2 * j) * x 2 ^ (2 * k)
private def Mean (n : ℕ) (F : E3 → ℝ) (a : ℝ) : Prop :=
  ∀ {L : ℝ}, 1 < L → ∀ g : ℝ → ℝ, ContinuousOn g (Icc 1 L) →
    IntegrableOn (fun x : E3 => g ‖x‖ * F x) (shell 1 L) ∧
      (∫ x in shell 1 L, g ‖x‖ * F x) =
        4 * Real.pi * (∫ r in (1 : ℝ)..L, g r * (a * r ^ (n + 2)))
private abbrev ShellDir := ↥(Metric.sphere (0 : E3) 1)
private abbrev shellArea : Measure ShellDir :=
  (volume : Measure E3).toSphere
private lemma area_monomial (i j k : ℕ) :
    (∫ u : ShellDir, mon i j k (u : E3) ∂shellArea) =
      4 * Real.pi * sphereMoment i j k := by
  have ho (n : ℕ) : oddProd n = oddProduct n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [oddProd, oddProduct, ih]
  have hs : sphereMoment i j k = moment i j k := by simp only [sphereMoment, moment, ho]
  rw [hs]
  exact sphere_monomial i j k
private lemma shellDir_norm (r : ℝ) (hr : 0 ≤ r) (u : ShellDir) :
    ‖r • (u : E3)‖ = r := by
  have hu : ‖(u : E3)‖ = 1 := by
    simpa [Metric.mem_sphere] using u.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one]
private lemma mon_smul (i j k : ℕ) (r : ℝ) (x : E3) :
    mon i j k (r • x) = r ^ (2 * (i + j + k)) * mon i j k x := by
  simp only [mon, PiLp.smul_apply, smul_eq_mul, mul_pow, Nat.mul_add, pow_add]
  ring
private lemma mon_integrable {L : ℝ} (i j k : ℕ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 1 L)) :
    IntegrableOn (fun x : E3 => g ‖x‖ * mon i j k x) (shell 1 L) := by
  let S := {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ L}
  have hs : IsCompact S := by
    refine (isCompact_closedBall (0 : E3) L).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2
  have hc (a : Fin 3) : Continuous (fun x : E3 => x a) :=
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).continuous
  have hm : Continuous (mon i j k) :=
    (((hc 0).pow _).mul ((hc 1).pow _)).mul ((hc 2).pow _)
  have hgc : ContinuousOn (fun x : E3 => g ‖x‖) S :=
    hg.comp continuous_norm.continuousOn (fun _ hx => hx)
  have hi : IntegrableOn (fun x : E3 => g ‖x‖ * mon i j k x) S :=
    (hgc.mul hm.continuousOn).integrableOn_compact hs
  apply hi.mono_set
  intro x hx
  obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
  exact ⟨h1.le, h2.le⟩
private lemma mon_mean (i j k : ℕ) :
    Mean (2 * (i + j + k)) (mon i j k) (sphereMoment i j k) := by
  intro L hL g hg
  have hi := mon_integrable i j k g hg
  refine ⟨hi, ?_⟩
  let F : E3 → ℝ := (shell 1 L).indicator (fun x => g ‖x‖ * mon i j k x)
  have hF : Integrable F := hi.integrable_indicator (shell_measurable L)
  let b : ℝ → ℝ := fun r =>
    g r * (sphereMoment i j k * r ^ (2 * (i + j + k) + 2))
  have hrad (r : ℝ) (hr : 0 < r) :
      (∫ u : ShellDir, r ^ 2 * F (r • (u : E3)) ∂shellArea) =
        (Ioo (1 : ℝ) L).indicator (fun s => 4 * Real.pi * b s) r := by
    have hm (u : ShellDir) :
        r • (u : E3) ∈ shell 1 L ↔ r ∈ Ioo (1 : ℝ) L := by
      rw [mem_shell_one, shellDir_norm r hr.le]
      rfl
    by_cases h : r ∈ Ioo (1 : ℝ) L
    · rw [Set.indicator_of_mem h]
      have he (u : ShellDir) :
          r ^ 2 * F (r • (u : E3)) =
            (r ^ 2 * g r * r ^ (2 * (i + j + k))) * mon i j k (u : E3) := by
        unfold F
        rw [Set.indicator_of_mem ((hm u).mpr h), shellDir_norm r hr.le,
          mon_smul]
        ring
      simp only [he]
      rw [integral_const_mul, area_monomial]
      unfold b
      rw [pow_add]
      ring
    · rw [Set.indicator_of_notMem h]
      have he (u : ShellDir) : F (r • (u : E3)) = 0 :=
        Set.indicator_of_notMem (mt (hm u).mp h) _
      simp [he]
  rw [← integral_indicator (shell_measurable L)]
  change (∫ x, F x) = 4 * Real.pi * ∫ r in (1 : ℝ)..L, b r
  rw [polar_integral F hF]
  calc
    (∫ r in Ioi (0 : ℝ),
        ∫ u : ShellDir, r ^ 2 * F (r • (u : E3)) ∂shellArea) =
        ∫ r in Ioi (0 : ℝ),
          (Ioo (1 : ℝ) L).indicator (fun s => 4 * Real.pi * b s) r := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hrad r hr
    _ = ∫ r in Ioo (1 : ℝ) L, 4 * Real.pi * b r := by
      rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]
      have hs : Ioo (1 : ℝ) L ⊆ Ioi (0 : ℝ) :=
        fun _ hx => lt_trans zero_lt_one hx.1
      rw [inter_eq_left.mpr hs]
    _ = 4 * Real.pi * ∫ r in (1 : ℝ)..L, b r := by
      rw [integral_const_mul, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo]
private lemma Mean.adjust {n : ℕ} {F G : E3 → ℝ} {a b : ℝ}
    (h : Mean n F a) (hf : ∀ x, F x = G x) (ha : a = b) :
    Mean n G b := by
  rw [← funext hf, ← ha]
  exact h
private lemma Mean.add {n : ℕ} {F G : E3 → ℝ} {a b : ℝ}
    (h : Mean n F a) (k : Mean n G b) :
    Mean n (fun x => F x + G x) (a + b) := by
  intro L hL g hg
  obtain ⟨hi, he⟩ := h hL g hg
  obtain ⟨ki, ke⟩ := k hL g hg
  have ia : IntervalIntegrable (fun r => g r * (a * r ^ (n + 2))) volume 1 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact hg.mul (continuousOn_const.mul (continuousOn_id.pow _))
  have ib : IntervalIntegrable (fun r => g r * (b * r ^ (n + 2))) volume 1 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact hg.mul (continuousOn_const.mul (continuousOn_id.pow _))
  constructor
  · simp only [mul_add]
    exact hi.add ki
  · simp only [mul_add, add_mul]
    rw [integral_add hi ki, he, ke, intervalIntegral.integral_add ia ib]
    ring
private lemma Mean.scale {n : ℕ} {F : E3 → ℝ} {a : ℝ}
    (h : Mean n F a) (c : ℝ) :
    Mean n (fun x => c * F x) (c * a) := by
  intro L hL g hg
  obtain ⟨hi, he⟩ := h hL g hg
  have hf : (fun x : E3 => g ‖x‖ * (c * F x)) =
      (fun x : E3 => c * (g ‖x‖ * F x)) := by
    funext x
    ring
  have hr : (fun r : ℝ => g r * (c * a * r ^ (n + 2))) =
      (fun r : ℝ => c * (g r * (a * r ^ (n + 2)))) := by
    funext r
    ring
  constructor
  · rw [hf]
    exact hi.const_mul c
  · rw [hf, hr, integral_const_mul, intervalIntegral.integral_const_mul, he]
    ring
private lemma mean_tor_sq :
    Mean 6 (fun x => ⟪torVec x, torVec x⟫) (4 / 35) := by
  refine Mean.adjust
    (Mean.add
      (Mean.add
        (Mean.add
          (Mean.add
            (Mean.add
              (Mean.add (mon_mean 2 1 0) (mon_mean 2 0 1))
              (mon_mean 1 2 0))
            (mon_mean 0 2 1))
          (mon_mean 1 0 2))
        (mon_mean 0 1 2))
      (Mean.scale (mon_mean 1 1 1) (-6))) ?_ ?_
  · intro x
    rw [inner_three]
    norm_num [mon, torVec, cross3, gradH3]
    ring
  · norm_num [sphereMoment, oddProd]
private lemma mean_20_sq :
    Mean 4 (fun x => H20 x * H20 x) (4 / 5) := by
  refine Mean.adjust
    (Mean.add
      (Mean.add
        (Mean.add
          (Mean.add
            (Mean.add (mon_mean 2 0 0) (mon_mean 0 2 0))
            (Mean.scale (mon_mean 0 0 2) 4))
          (Mean.scale (mon_mean 1 1 0) 2))
        (Mean.scale (mon_mean 1 0 1) (-4)))
      (Mean.scale (mon_mean 0 1 1) (-4))) ?_ ?_
  · intro x
    norm_num [mon, H20]
    ring
  · norm_num [sphereMoment, oddProd]
private lemma mean_22_sq :
    Mean 4 (fun x => H22 x * H22 x) (4 / 15) := by
  refine Mean.adjust
    (Mean.add (Mean.add (mon_mean 2 0 0) (mon_mean 0 2 0))
      (Mean.scale (mon_mean 1 1 0) (-2))) ?_ ?_
  · intro x
    norm_num [mon, H22]
    ring
  · norm_num [sphereMoment, oddProd]
private lemma mean_20_22 :
    Mean 4 (fun x => H20 x * H22 x) 0 := by
  refine Mean.adjust
    (Mean.add
      (Mean.add
        (Mean.add (Mean.scale (mon_mean 2 0 0) (-1)) (mon_mean 0 2 0))
        (Mean.scale (mon_mean 1 0 1) 2))
      (Mean.scale (mon_mean 0 1 1) (-2))) ?_ ?_
  · intro x
    norm_num [mon, H20, H22]
    ring
  · norm_num [sphereMoment, oddProd]
private lemma mean_20_4 :
    Mean 6 (fun x => H20 x * H4 x) 0 := by
  refine Mean.adjust
    (Mean.scale
      (Mean.add
        (Mean.add
          (Mean.add
            (Mean.add
              (Mean.add
                (Mean.add
                  (Mean.add
                    (Mean.add
                      (Mean.add
                        (Mean.scale (mon_mean 3 0 0) 4)
                        (Mean.scale (mon_mean 0 3 0) 4))
                      (Mean.scale (mon_mean 0 0 3) 2))
                    (Mean.scale (mon_mean 2 1 0) (-23)))
                  (Mean.scale (mon_mean 1 2 0) (-23)))
                (Mean.scale (mon_mean 2 0 1) (-5)))
              (Mean.scale (mon_mean 0 2 1) (-5)))
            (Mean.scale (mon_mean 1 0 2) (-7)))
          (Mean.scale (mon_mean 0 1 2) (-7)))
        (Mean.scale (mon_mean 1 1 1) 60)) 8) ?_ ?_
  · intro x
    norm_num [mon, H20, H4]
    ring
  · norm_num [sphereMoment, oddProd]
private lemma mean_22_4 :
    Mean 6 (fun x => H22 x * H4 x) 0 := by
  refine Mean.adjust
    (Mean.scale
      (Mean.add
        (Mean.add
          (Mean.add
            (Mean.add
              (Mean.add
                (Mean.add
                  (Mean.add
                    (Mean.scale (mon_mean 3 0 0) (-4))
                    (Mean.scale (mon_mean 0 3 0) 4))
                  (Mean.scale (mon_mean 2 1 0) 31))
                (Mean.scale (mon_mean 1 2 0) (-31)))
              (Mean.scale (mon_mean 2 0 1) (-3)))
            (Mean.scale (mon_mean 0 2 1) 3))
          (mon_mean 1 0 2))
        (Mean.scale (mon_mean 0 1 2) (-1))) 8) ?_ ?_
  · intro x
    norm_num [mon, H22, H4]
    ring
  · norm_num [sphereMoment, oddProd]
private lemma Mean.vanish {n : ℕ} {F : E3 → ℝ} (h : Mean n F 0)
    {L : ℝ} (hL : 1 < L) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 1 L)) :
    (∫ x in shell 1 L, g ‖x‖ * F x) = 0 := by
  simpa using (h hL g hg).2
private lemma laurent_continuous (t : List (ℝ × ℤ)) (L : ℝ) :
    ContinuousOn (laurent t) (Icc 1 L) := by
  induction t with
  | nil =>
    have he : laurent [] = fun _ => (0 : ℝ) := by
      funext r
      simp [laurent]
    rw [he]
    exact continuousOn_const
  | cons a t ih =>
    rcases a with ⟨c, k⟩
    have hp : ContinuousOn (fun r : ℝ => r ^ k) (Icc 1 L) := by
      intro r hr
      have hn : r ≠ 0 := by linarith [hr.1]
      exact (continuousAt_id.zpow₀ k (Or.inl hn)).continuousWithinAt
    have hc : ContinuousOn (fun r : ℝ => c * r ^ k) (Icc 1 L) :=
      continuousOn_const.mul hp
    have he : laurent ((c, k) :: t) = fun r => c * r ^ k + laurent t r := by
      funext r
      simp only [laurent, List.map_cons, List.sum_cons]
    rw [he]
    exact hc.add ih
private lemma torRad_cont (L : ℝ) : ContinuousOn torRad (Icc 1 L) := by
  have h := laurent_continuous ([(5 / 6, -5), (-5 / 6, -7)] : List (ℝ × ℤ)) L
  have he : torRad = laurent [(5 / 6, -5), (-5 / 6, -7)] := by
    funext r
    simp [torRad, laurent]
    ring
  rw [he]
  exact h
private lemma pol20Rad_cont (L : ℝ) : ContinuousOn pol20Rad (Icc 1 L) := by
  have he : pol20Rad =
      laurent [(-5 / 7, -10), (25 / 42, -8), (5 / 42, -5)] := by
    funext r
    simp [pol20Rad, laurent]
    ring
  rw [he]
  exact laurent_continuous _ _
private lemma pol22Rad_cont (L : ℝ) : ContinuousOn pol22Rad (Icc 1 L) := by
  have he : pol22Rad = laurent [(5 / 6, -5)] := by
    funext r
    simp [pol22Rad, laurent]
  rw [he]
  exact laurent_continuous _ _
private lemma pairing_congr_inside {L : ℝ} {f v : E3 → E3} {g : E3 → ℝ}
    (h : ∀ x ∈ shell 1 L, ⟪f x, v x⟫ = g x) :
    pairing (shell 1 L) f v = ∫ x in shell 1 L, g x := by
  unfold pairing
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (shell_measurable L)] with x hx
  exact h x hx
private lemma tor_test_pol {L : ℝ} (c : Fin 4) (hc : c ≠ 0) :
    pairing (shell 1 L) (channelForce c) (shellChannel L 0) = 0 := by
  have h : pairing (shell 1 L) (channelForce c) (shellChannel L 0) =
      ∫ _x in shell 1 L, (0 : ℝ) := by
    apply pairing_congr_inside
    intro x hx
    rw [channel_inside hx]
    fin_cases c
    · exact (hc rfl).elim
    · change ⟪(pol20Rad ‖x‖ * H20 x) • x, rawChannel L 0 x⟫ = 0
      rw [real_inner_smul_left, raw_dot_zero, mul_zero]
    · change ⟪(pol22Rad ‖x‖ * H22 x) • x, rawChannel L 0 x⟫ = 0
      rw [real_inner_smul_left, raw_dot_zero, mul_zero]
    · change ⟪(pol4Rad ‖x‖ * H4 x) • x, rawChannel L 0 x⟫ = 0
      rw [real_inner_smul_left, raw_dot_zero, mul_zero]
  simpa using h
private lemma work_20_22 {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (channelForce 1) (shellChannel L 2) = 0 := by
  let g : ℝ → ℝ := fun r => pol20Rad r * (6 * laurent (tP22 L) r)
  have hg : ContinuousOn g (Icc 1 L) :=
    (pol20Rad_cont L).mul (continuousOn_const.mul (laurent_continuous _ _))
  rw [← mean_20_22.vanish hL g hg]
  apply pairing_congr_inside
  intro x hx
  rw [channel_inside hx]
  change ⟪(pol20Rad ‖x‖ * H20 x) • x, rawChannel L 2 x⟫ =
    g ‖x‖ * (H20 x * H22 x)
  rw [real_inner_smul_left, raw_dot_22 L (shell_nonzero hx)]
  unfold g
  ring
private lemma work_20_4 {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (channelForce 1) (shellChannel L 3) = 0 := by
  let g : ℝ → ℝ := fun r => pol20Rad r * (20 * laurent (tP4 L) r)
  have hg : ContinuousOn g (Icc 1 L) :=
    (pol20Rad_cont L).mul (continuousOn_const.mul (laurent_continuous _ _))
  rw [← mean_20_4.vanish hL g hg]
  apply pairing_congr_inside
  intro x hx
  rw [channel_inside hx]
  change ⟪(pol20Rad ‖x‖ * H20 x) • x, rawChannel L 3 x⟫ =
    g ‖x‖ * (H20 x * H4 x)
  rw [real_inner_smul_left, raw_dot_4 L (shell_nonzero hx)]
  unfold g
  ring
private lemma work_22_4 {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (channelForce 2) (shellChannel L 3) = 0 := by
  let g : ℝ → ℝ := fun r => pol22Rad r * (20 * laurent (tP4 L) r)
  have hg : ContinuousOn g (Icc 1 L) :=
    (pol22Rad_cont L).mul (continuousOn_const.mul (laurent_continuous _ _))
  rw [← mean_22_4.vanish hL g hg]
  apply pairing_congr_inside
  intro x hx
  rw [channel_inside hx]
  change ⟪(pol22Rad ‖x‖ * H22 x) • x, rawChannel L 3 x⟫ =
    g ‖x‖ * (H22 x * H4 x)
  rw [real_inner_smul_left, raw_dot_4 L (shell_nonzero hx)]
  unfold g
  ring
-- Radial integrals for the first three channels.
private def primitive (L : ℝ) (n : ℤ) : ℝ :=
  (L ^ (n + 1) - 1) / ((n : ℝ) + 1)
private def RadValue (L : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IntervalIntegrable f volume 1 L ∧ (∫ r in (1 : ℝ)..L, f r) = a
private lemma RadValue.add {L : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RadValue L f a) (hg : RadValue L g b) :
    RadValue L (fun r => f r + g r) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [intervalIntegral.integral_add hf.1 hg.1, hf.2, hg.2]
private lemma RadValue.scale {L : ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hf : RadValue L f a) (c : ℝ) :
    RadValue L (fun r => c * f r) (c * a) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [intervalIntegral.integral_const_mul, hf.2]
private lemma rad_power {L : ℝ} (hL : 1 < L) (n : ℤ) (hn : n ≠ -1) :
    RadValue L (fun r => r ^ n) (primitive L n) := by
  have hpos : ∀ r ∈ uIcc (1 : ℝ) L, r ≠ 0 := by
    rw [uIcc_of_le hL.le]
    intro r hr
    linarith [hr.1]
  have hi : IntervalIntegrable (fun r : ℝ => r ^ n) volume 1 L := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    exact (continuousAt_id.zpow₀ n (Or.inl (hpos r hr))).continuousWithinAt
  refine ⟨hi, ?_⟩
  have hd : (n : ℝ) + 1 ≠ 0 := by
    have h : n + 1 ≠ 0 := by omega
    exact_mod_cast h
  have hf : ∀ r ∈ uIcc (1 : ℝ) L,
      HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (r ^ n) r := by
    intro r hr
    have hp : HasDerivAt (fun x : ℝ => x ^ (n + 1))
        (((n + 1 : ℤ) : ℝ) * r ^ (n + 1 - 1)) r := by
      apply hasDerivAt_zpow
      exact Or.inl (hpos r hr)
    convert hp.div_const ((n : ℝ) + 1) using 1
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi]
  simp only [primitive, one_zpow]
  ring
private def weighted (w : ℤ → (ℤ → ℝ) → ℝ) (t : List (ℝ × ℤ))
    (p : ℤ → ℝ) : ℝ :=
  (t.map fun ck => ck.1 * w ck.2 p).sum
private def wt (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  2 / 21 * p (k + 3) + (-2 / 21) * p (k + 1)
private def w20 (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  -24 / 7 * p (k - 4) + 20 / 7 * p (k - 2) + 4 / 7 * p (k + 1)
private def w22 (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  4 / 3 * p (k + 1)
private lemma weighted_integral {L : ℝ}
    (w : ℤ → (ℤ → ℝ) → ℝ) (t : List (ℝ × ℤ))
    (hw : ∀ k ∈ t.map Prod.snd,
      RadValue L (fun r => w k (fun n => r ^ n)) (w k (primitive L))) :
    RadValue L (fun r => weighted w t (fun n => r ^ n))
      (weighted w t (primitive L)) := by
  induction t with
  | nil =>
    simp [weighted, RadValue]
  | cons a t ih =>
    have h := hw a.2 (by simp)
    have ht := ih (fun k hk => hw k (by simp [hk]))
    simpa only [weighted, List.map_cons, List.sum_cons] using
      (h.scale a.1).add ht
private lemma integral_t {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => weighted wt (tT3 L) (fun n => r ^ n))
      (weighted wt (tT3 L) (primitive L)) := by
  apply weighted_integral
  intro k hk
  simp [tT3] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    unfold wt <;>
    exact ((rad_power hL _ (by decide)).scale _).add
      ((rad_power hL _ (by decide)).scale _)
private lemma integral_20 {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => weighted w20 (tP20 L) (fun n => r ^ n))
      (weighted w20 (tP20 L) (primitive L)) := by
  apply weighted_integral
  intro k hk
  simp [tP20] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold w20 <;>
    exact (((rad_power hL _ (by decide)).scale _).add
      ((rad_power hL _ (by decide)).scale _)).add
      ((rad_power hL _ (by decide)).scale _)
private lemma integral_22 {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => weighted w22 (tP22 L) (fun n => r ^ n))
      (weighted w22 (tP22 L) (primitive L)) := by
  apply weighted_integral
  intro k hk
  simp [tP22] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    unfold w22 <;>
    exact (rad_power hL _ (by decide)).scale _
private lemma weighted_point (w : ℤ → (ℤ → ℝ) → ℝ)
    (t : List (ℝ × ℤ)) (r a : ℝ)
    (hw : ∀ k : ℤ, a * r ^ k = w k (fun n => r ^ n)) :
    a * laurent t r = weighted w t (fun n => r ^ n) := by
  induction t with
  | nil => simp [laurent, weighted]
  | cons c t ih =>
    simp only [laurent, weighted, List.map_cons, List.sum_cons] at ih ⊢
    rw [← hw c.2]
    linear_combination ih
private lemma point_t {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    torRad r * laurent t r * (4 / 35 * r ^ (6 + 2 : ℕ)) =
      weighted wt t (fun n => r ^ n) := by
  have h := weighted_point wt t r (torRad r * (4 / 35 * r ^ 8)) (by
    intro k
    simp only [wt, torRad]
    rw [zpow_add₀ hr, zpow_add₀ hr]
    norm_num [zpow_neg]
    field_simp
    ring)
  rw [← h]
  ring
private lemma point_20 {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    pol20Rad r * (6 * laurent t r) * (4 / 5 * r ^ (4 + 2 : ℕ)) =
      weighted w20 t (fun n => r ^ n) := by
  have h := weighted_point w20 t r (pol20Rad r * 6 * (4 / 5 * r ^ 6)) (by
    intro k
    simp only [w20, pol20Rad]
    rw [zpow_sub₀ hr, zpow_sub₀ hr, zpow_add₀ hr]
    norm_num [zpow_neg]
    field_simp
    ring)
  rw [← h]
  ring
private lemma point_22 {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    pol22Rad r * (6 * laurent t r) * (4 / 15 * r ^ (4 + 2 : ℕ)) =
      weighted w22 t (fun n => r ^ n) := by
  have h := weighted_point w22 t r (pol22Rad r * 6 * (4 / 15 * r ^ 6)) (by
    intro k
    simp only [w22, pol22Rad]
    rw [zpow_add₀ hr]
    norm_num [zpow_neg]
    field_simp
    ring)
  rw [← h]
  ring
private lemma closed_t {L : ℝ} (hL : 1 < L) :
    weighted wt (tT3 L) (primitive L) = cT3 L / 3 := by
  have hl : 0 < L := by linarith
  have hd : 0 < L ^ 6 + L ^ 5 + L ^ 4 + L ^ 3 + L ^ 2 + L + 1 := by
    positivity
  norm_num [weighted, wt, primitive, tT3, cT3, zpow_neg]
  field_simp
  ring
private lemma closed_20 {L : ℝ} (hL : 1 < L) :
    weighted w20 (tP20 L) (primitive L) = cP20 L / 3 := by
  have hl : 0 < L := by linarith
  have hq := q6_pos hL
  norm_num [weighted, w20, primitive, tP20, cP20, zpow_neg]
  field_simp
  unfold Q6 P9
  ring
private lemma closed_22 {L : ℝ} (hL : 1 < L) :
    weighted w22 (tP22 L) (primitive L) = cP22 L / 3 := by
  have hl : 0 < L := by linarith
  have hq := q6_pos hL
  norm_num [weighted, w22, primitive, tP22, cP22, zpow_neg]
  field_simp
  unfold Q6
  ring
private lemma radial_congr {L : ℝ} (hL : 1 < L) {f g : ℝ → ℝ}
    (h : ∀ r, r ≠ 0 → f r = g r) :
    (∫ r in (1 : ℝ)..L, f r) = ∫ r in (1 : ℝ)..L, g r := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hL.le] at hr
  exact h r (by linarith [hr.1])
private lemma work_t {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (channelForce 0) (shellChannel L 0) =
      4 * Real.pi / 3 * cT3 L := by
  let g : ℝ → ℝ := fun r => torRad r * laurent (tT3 L) r
  have hg : ContinuousOn g (Icc 1 L) :=
    (torRad_cont L).mul (laurent_continuous _ _)
  have he : pairing (shell 1 L) (channelForce 0) (shellChannel L 0) =
      ∫ x in shell 1 L, g ‖x‖ * ⟪torVec x, torVec x⟫ := by
    apply pairing_congr_inside
    intro x hx
    rw [channel_inside hx]
    change ⟪torRad ‖x‖ • torVec x, laurent (tT3 L) ‖x‖ • torVec x⟫ =
      g ‖x‖ * ⟪torVec x, torVec x⟫
    rw [real_inner_smul_left, real_inner_smul_right]
    unfold g
    ring
  rw [he, (mean_tor_sq hL g hg).2]
  have hr :
      (∫ r in (1 : ℝ)..L, g r * (4 / 35 * r ^ (6 + 2 : ℕ))) =
        ∫ r in (1 : ℝ)..L, weighted wt (tT3 L) (fun n => r ^ n) :=
    radial_congr hL (fun _ hn => point_t hn _)
  rw [hr, (integral_t hL).2, closed_t hL]
  ring
private lemma work_20 {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (channelForce 1) (shellChannel L 1) =
      4 * Real.pi / 3 * cP20 L := by
  let g : ℝ → ℝ := fun r => pol20Rad r * (6 * laurent (tP20 L) r)
  have hg : ContinuousOn g (Icc 1 L) :=
    (pol20Rad_cont L).mul (continuousOn_const.mul (laurent_continuous _ _))
  have he : pairing (shell 1 L) (channelForce 1) (shellChannel L 1) =
      ∫ x in shell 1 L, g ‖x‖ * (H20 x * H20 x) := by
    apply pairing_congr_inside
    intro x hx
    rw [channel_inside hx]
    change ⟪(pol20Rad ‖x‖ * H20 x) • x, rawChannel L 1 x⟫ =
      g ‖x‖ * (H20 x * H20 x)
    rw [real_inner_smul_left, raw_dot_20 L (shell_nonzero hx)]
    unfold g
    ring
  rw [he, (mean_20_sq hL g hg).2]
  have hr :
      (∫ r in (1 : ℝ)..L, g r * (4 / 5 * r ^ (4 + 2 : ℕ))) =
        ∫ r in (1 : ℝ)..L, weighted w20 (tP20 L) (fun n => r ^ n) :=
    radial_congr hL (fun _ hn => point_20 hn _)
  rw [hr, (integral_20 hL).2, closed_20 hL]
  ring
private lemma work_22 {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (channelForce 2) (shellChannel L 2) =
      4 * Real.pi / 3 * cP22 L := by
  let g : ℝ → ℝ := fun r => pol22Rad r * (6 * laurent (tP22 L) r)
  have hg : ContinuousOn g (Icc 1 L) :=
    (pol22Rad_cont L).mul (continuousOn_const.mul (laurent_continuous _ _))
  have he : pairing (shell 1 L) (channelForce 2) (shellChannel L 2) =
      ∫ x in shell 1 L, g ‖x‖ * (H22 x * H22 x) := by
    apply pairing_congr_inside
    intro x hx
    rw [channel_inside hx]
    change ⟪(pol22Rad ‖x‖ * H22 x) • x, rawChannel L 2 x⟫ =
      g ‖x‖ * (H22 x * H22 x)
    rw [real_inner_smul_left, raw_dot_22 L (shell_nonzero hx)]
    unfold g
    ring
  rw [he, (mean_22_sq hL g hg).2]
  have hr :
      (∫ r in (1 : ℝ)..L, g r * (4 / 15 * r ^ (4 + 2 : ℕ))) =
        ∫ r in (1 : ℝ)..L, weighted w22 (tP22 L) (fun n => r ^ n) :=
    radial_congr hL (fun _ hn => point_22 hn _)
  rw [hr, (integral_22 hL).2, closed_22 hL]
  ring
-- Bilinearity and the sum of the four weak gradients.
private def gradPair (G H : E3 → M3) : ℝ :=
  ∫ x, frob (G x) (H x)
private lemma gradPair_comm (G H : E3 → M3) :
    gradPair G H = gradPair H G := by
  unfold gradPair
  apply integral_congr_ae
  filter_upwards with x
  unfold frob
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _
private lemma frob_integrable {S : Set E3} {u v : E3 → E3} {G H : E3 → M3}
    (hu : IsH10Sigma S u G) (hv : IsH10Sigma S v H) :
    Integrable (fun x => frob (G x) (H x)) volume := by
  have h : ∀ i j, Integrable (fun x => G x i j * H x i j) volume := by
    intro i j
    exact (hu.l2_G i j).integrable_mul (hv.l2_G i j)
  unfold frob
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => h i j
private lemma frob_sum_left (A : Fin 4 → M3) (B : M3) :
    frob (∑ c, A c) B = ∑ c, frob (A c) B := by
  simp only [frob, Matrix.sum_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]
private lemma gradPair_sum {S : Set E3} {u : Fin 4 → E3 → E3}
    {G : Fin 4 → E3 → M3} {v : E3 → E3} {H : E3 → M3}
    (hu : ∀ c, IsH10Sigma S (u c) (G c))
    (hv : IsH10Sigma S v H) :
    gradPair (fun x => ∑ c, G c x) H = ∑ c, gradPair (G c) H := by
  unfold gradPair
  simp only [frob_sum_left]
  exact integral_finsetSum _ fun c _ => frob_integrable (hu c) hv
private lemma weak_sum_four {u : Fin 4 → E3 → E3} {G : Fin 4 → E3 → M3}
    (h : ∀ c, IsWeakGrad (u c) (G c)) :
    IsWeakGrad (fun x => ∑ c, u c x) (fun x => ∑ c, G c x) := by
  simpa [Fin.sum_univ_succ, add_assoc] using
    (h 0).add ((h 1).add ((h 2).add (h 3)))
private lemma total_gradient {L : ℝ} (hL : 1 < L)
    {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c)) :
    ∃ H, IsH10Sigma (shell 1 L) (totalField L) H ∧
      (fun x => ∑ c, G c x) =ᵐ[volume] H := by
  obtain ⟨H, hH⟩ := wShell_mem hL
  have hs := weak_sum_four (fun c => (hm c).weak)
  have he : (fun x => ∑ c, shellChannel L c x) = totalField L :=
    funext (channels_sum L)
  rw [he] at hs
  exact ⟨H, hH, hs.unique hH.weak⟩
private lemma gradPair_congr_left {G H : E3 → M3} (h : G =ᵐ[volume] H)
    (K : E3 → M3) : gradPair G K = gradPair H K := by
  unfold gradPair
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
private lemma gradPair_congr_right {G H : E3 → M3} (h : G =ᵐ[volume] H)
    (K : E3 → M3) : gradPair K G = gradPair K H := by
  rw [gradPair_comm K G, gradPair_congr_left h, gradPair_comm H K]
private lemma total_pairing {L : ℝ} (hL : 1 < L)
    {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c))
    {v : E3 → E3} {Gv : E3 → M3} (hv : IsH10Sigma (shell 1 L) v Gv) :
    gradPair (fun x => ∑ c, G c x) Gv = pairing (shell 1 L) totalForce v := by
  obtain ⟨H, hH, he⟩ := total_gradient hL hm
  rw [gradPair_congr_left he]
  exact shell_weak_form (w := totalField L) hL hH hv
private lemma total_energy {L : ℝ} (hL : 1 < L)
    {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c)) :
    gradPair (fun x => ∑ c, G c x) (fun x => ∑ c, G c x) =
      4 * Real.pi / 3 * cInFull L := by
  obtain ⟨H, hH, he⟩ := total_gradient hL hm
  rw [gradPair_congr_right he, total_pairing hL hm hH]
  have hp : pairing (shell 1 L) totalForce (totalField L) =
      pairing (shell 1 L) totalForce (wShell L) := by
    unfold pairing
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (shell_measurable L)] with x hx
    simp [totalField, hx]
  rw [hp]
  exact wShell_work hL
private lemma channel_orthogonal {L : ℝ} (hL : 1 < L)
    {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c))
    (hw : ∀ c v Gv, IsH10Sigma (shell 1 L) v Gv →
      gradPair (G c) Gv = pairing (shell 1 L) (channelForce c) v) :
    ∀ c d, c ≠ d → gradPair (G c) (G d) = 0 := by
  have ht (c : Fin 4) (hc : c ≠ 0) : gradPair (G c) (G 0) = 0 := by
    rw [hw c _ _ (hm 0)]
    exact tor_test_pol c hc
  have h12 : gradPair (G 1) (G 2) = 0 := by
    rw [hw 1 _ _ (hm 2)]
    exact work_20_22 hL
  have h13 : gradPair (G 1) (G 3) = 0 := by
    rw [hw 1 _ _ (hm 3)]
    exact work_20_4 hL
  have h23 : gradPair (G 2) (G 3) = 0 := by
    rw [hw 2 _ _ (hm 3)]
    exact work_22_4 hL
  intro c d hcd
  fin_cases c <;> fin_cases d
  · exact (hcd rfl).elim
  · rw [gradPair_comm]
    exact ht 1 (by decide)
  · rw [gradPair_comm]
    exact ht 2 (by decide)
  · rw [gradPair_comm]
    exact ht 3 (by decide)
  · exact ht 1 (by decide)
  · exact (hcd rfl).elim
  · exact h12
  · exact h13
  · exact ht 2 (by decide)
  · rw [gradPair_comm]
    exact h12
  · exact (hcd rfl).elim
  · exact h23
  · exact ht 3 (by decide)
  · rw [gradPair_comm]
    exact h13
  · rw [gradPair_comm]
    exact h23
  · exact (hcd rfl).elim
private lemma sum_pair_single {L : ℝ} {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c))
    (ho : ∀ c d, c ≠ d → gradPair (G c) (G d) = 0)
    (d : Fin 4) :
    gradPair (fun x => ∑ c, G c x) (G d) = gradSq (G d) := by
  rw [gradPair_sum hm (hm d)]
  rw [Finset.sum_eq_single d]
  · rfl
  · intro c _ hc
    exact ho c d hc
  · simp
private lemma energy_sum {L : ℝ} (hL : 1 < L)
    {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c))
    (ho : ∀ c d, c ≠ d → gradPair (G c) (G d) = 0) :
    ∑ c, gradSq (G c) = 4 * Real.pi / 3 * cInFull L := by
  obtain ⟨H, hH, he⟩ := total_gradient hL hm
  calc
    ∑ c, gradSq (G c) =
        ∑ c, gradPair (fun x => ∑ d, G d x) (G c) := by
      exact Finset.sum_congr rfl fun c _ => (sum_pair_single hm ho c).symm
    _ = ∑ c, gradPair (G c) H := by
      apply Finset.sum_congr rfl
      intro c _
      rw [gradPair_congr_left he, gradPair_comm]
    _ = gradPair (fun x => ∑ c, G c x) H := (gradPair_sum hm hH).symm
    _ = gradPair (fun x => ∑ c, G c x) (fun x => ∑ c, G c x) := by
      exact (gradPair_congr_right he _).symm
    _ = 4 * Real.pi / 3 * cInFull L := total_energy hL hm
private lemma channel_energies {L : ℝ} (hL : 1 < L)
    {G : Fin 4 → E3 → M3}
    (hm : ∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c))
    (hw : ∀ c v Gv, IsH10Sigma (shell 1 L) v Gv →
      gradPair (G c) Gv = pairing (shell 1 L) (channelForce c) v)
    (ho : ∀ c d, c ≠ d → gradPair (G c) (G d) = 0) :
    ∀ c, gradSq (G c) = 4 * Real.pi / 3 * channelValue L c := by
  have h0 : gradSq (G 0) = 4 * Real.pi / 3 * cT3 L := by
    change gradPair (G 0) (G 0) = _
    rw [hw 0 _ _ (hm 0)]
    exact work_t hL
  have h1 : gradSq (G 1) = 4 * Real.pi / 3 * cP20 L := by
    change gradPair (G 1) (G 1) = _
    rw [hw 1 _ _ (hm 1)]
    exact work_20 hL
  have h2 : gradSq (G 2) = 4 * Real.pi / 3 * cP22 L := by
    change gradPair (G 2) (G 2) = _
    rw [hw 2 _ _ (hm 2)]
    exact work_22 hL
  have hs := energy_sum hL hm ho
  simp [Fin.sum_univ_succ, cInFull] at hs
  have h3 : gradSq (G 3) = 4 * Real.pi / 3 * cP4 L := by
    linear_combination hs - h0 - h1 - h2
  intro c
  fin_cases c
  · exact h0
  · exact h1
  · exact h2
  · exact h3
/-- Modulo gradients the convective force of the isolated sphere consists of exactly four channels: the Stokes flow
that it drives in the shell is the sum of four flows with mutually orthogonal gradients, and each of them
contributes its own rational function to the optimum. -/
theorem thm5_iii_channels {L : ℝ} (hL : 1 < L) :
    ∃ G : Fin 4 → E3 → M3, (∀ c, IsH10Sigma (shell 1 L) (shellChannel L c) (G c)) ∧
      (∀ c c', c ≠ c' → ∫ x, frob (G c x) (G c' x) = 0) ∧
      (∀ c, gradSq (G c) = 4 * Real.pi / 3 * channelValue L c) ∧
      (∀ c, pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) (shellChannel L c) =
        4 * Real.pi / 3 * channelValue L c) ∧
      ∀ v Gv, IsH10Sigma (shell 1 L) v Gv →
        ∫ x, frob (∑ c, G c x) (Gv x) = pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) v := by
  choose G hm hw using channel_mem_weak hL
  have hweak : ∀ c v Gv, IsH10Sigma (shell 1 L) v Gv →
      gradPair (G c) Gv = pairing (shell 1 L) (channelForce c) v := hw
  have ho := channel_orthogonal hL hm hweak
  have he := channel_energies hL hm hweak ho
  refine ⟨G, hm, ho, he, ?_, ?_⟩
  · intro c
    change pairing (shell 1 L) totalForce (shellChannel L c) = _
    rw [← total_pairing hL hm (hm c), sum_pair_single hm ho c]
    exact he c
  · intro v Gv hv
    exact total_pairing hL hm hv
end SuspensionViscosity