-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.Stresslet

/-!
# The trial flow around two spheres at a large distance

The flows of two single spheres are cut off at the distance `d²`. Near each sphere the flow of the other one
is removed. The energies are expanded up to an error that is small compared with `d⁻³`.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Stresslet

/-- The direction of the line of centers. -/
def ax : E3 := basisVec 1

theorem ax_apply (i : Fin 3) : ax i = dl 1 i := by
  fin_cases i <;> simp [ax, basisVec, dl]

theorem ax_norm : ‖ax‖ = 1 := by simp [ax, basisVec]

theorem cut_one {R : ℝ} (hR : 0 < R) {x : E3} (h : ‖x‖ ^ 2 ≤ 2 * R ^ 2) : cut R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : ‖x‖ ^ 2 / R ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; exact h
  linarith

theorem cut_zero {R : ℝ} (hR : 0 < R) {x : E3} (h : 3 * R ^ 2 ≤ ‖x‖ ^ 2) : cut R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 3 ≤ ‖x‖ ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact h
  linarith

/-- The potential of one sphere, cut off at the distance `R`. -/
def phi (R : ℝ) (x : E3) : E3 := cut R x • psi x

/-- The potential of the distant sphere near a sphere. -/
def loc (t : ℝ) (x : E3) : E3 := cut 1 x • psi (x + t • ax)

theorem smooth_smul {c : E3 → ℝ} {v : E3 → E3} (hc : ContDiff ℝ ∞ c) (hv : Smooth v) :
    Smooth (fun x => c x • v x) := fun k => hc.mul (hv k)

theorem smooth_shift {v : E3 → E3} (hv : Smooth v) (c : E3) : Smooth (fun x => v (x + c)) :=
  fun k => (hv k).comp (contDiff_id.add contDiff_const)

theorem smooth_add {u v : E3 → E3} (hu : Smooth u) (hv : Smooth v) : Smooth (fun x => u x + v x) :=
  fun k => (hu k).add (hv k)

theorem smooth_neg {u : E3 → E3} (hu : Smooth u) : Smooth (fun x => -u x) := fun k => (hu k).neg

theorem phi_smooth (R : ℝ) : Smooth (phi R) := smooth_smul (cut_smooth R) psi_smooth

theorem loc_smooth (t : ℝ) : Smooth (loc t) := smooth_smul (cut_smooth 1) (smooth_shift psi_smooth _)

/-- Potential of the two flows. -/
def Ab (d : ℝ) (x : E3) : E3 := phi (d ^ 2) x + phi (d ^ 2) (x + (-d) • ax)

/-- Potential of the correction near the spheres. -/
def Ah (d : ℝ) (x : E3) : E3 := -(loc d (x + (-d) • ax) + loc (-d) x)

theorem Ab_smooth (d : ℝ) : Smooth (Ab d) := smooth_add (phi_smooth _) (smooth_shift (phi_smooth _) _)

theorem Ah_smooth (d : ℝ) : Smooth (Ah d) :=
  smooth_neg (smooth_add (smooth_shift (loc_smooth _) _) (loc_smooth _))

/-- The two flows. -/
def Ub (d : ℝ) : E3 → E3 := curl (Ab d)

/-- The correction. -/
def Uh (d : ℝ) : E3 → E3 := curl (Ah d)

theorem Ub_smooth (d : ℝ) : Smooth (Ub d) := curl_smooth (Ab_smooth d)

theorem Uh_smooth (d : ℝ) : Smooth (Uh d) := curl_smooth (Ah_smooth d)

/-- The two flows without cutoff. -/
def Wd (d : ℝ) (x : E3) : E3 := wav x + wav (x + (-d) • ax)

theorem Wd_smooth (d : ℝ) : Smooth (Wd d) := smooth_add wav_smooth (smooth_shift wav_smooth _)

theorem curl_shift {u : E3 → E3} (hu : Smooth u) (c x : E3) :
    curl (fun y => u (y + c)) x = curl u (x + c) := by
  have h := curl_affine hu 1 1 c x
  simpa only [one_smul, mul_one] using h

theorem grad_shift {u : E3 → E3} (hu : Smooth u) (c x : E3) :
    grad (fun y => u (y + c)) x = grad u (x + c) := by
  have h := grad_affine hu 1 1 c x
  simpa only [one_smul, mul_one] using h

theorem curl_neg {u : E3 → E3} (hu : Smooth u) (x : E3) : curl (fun y => -u y) x = -curl u x := by
  have h := curl_affine hu (-1) 1 0 x
  simpa only [one_smul, mul_one, add_zero, neg_smul] using h

theorem grad_neg {u : E3 → E3} (hu : Smooth u) (x : E3) : grad (fun y => -u y) x = -grad u x := by
  have h := grad_affine hu (-1) 1 0 x
  simpa only [one_smul, mul_one, add_zero, neg_smul] using h

theorem grad_Wd (d : ℝ) (x : E3) : grad (Wd d) x = grad wav x + grad wav (x + (-d) • ax) := by
  unfold Wd
  rw [grad_add wav_smooth (smooth_shift wav_smooth _), grad_shift wav_smooth]

theorem nhds_norm {x c : E3} {A : ℝ} (h : ‖x + c‖ ^ 2 < A) : ∀ᶠ y in 𝓝 x, ‖y + c‖ ^ 2 < A :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds h

theorem nhds_norm' {x c : E3} {A : ℝ} (h : A < ‖x + c‖ ^ 2) : ∀ᶠ y in 𝓝 x, A < ‖y + c‖ ^ 2 :=
  (isOpen_lt continuous_const (by fun_prop)).mem_nhds h

/-- Inside the cutoff the trial flow is the sum of the two flows. -/
theorem Ub_near {d : ℝ} (hd : 0 < d) {x : E3} (h1 : ‖x‖ ^ 2 < 2 * d ^ 4)
    (h2 : ‖x + (-d) • ax‖ ^ 2 < 2 * d ^ 4) : Ub d =ᶠ[𝓝 x] Wd d := by
  have he : Ab d =ᶠ[𝓝 x] fun y => psi y + psi (y + (-d) • ax) := by
    filter_upwards [nhds_norm (c := 0) (by simpa using h1), nhds_norm h2] with y h3 h4
    rw [add_zero] at h3
    simp only [Ab, phi]
    rw [cut_one (by positivity) (by nlinarith), cut_one (by positivity) (by nlinarith), one_smul, one_smul]
  refine (curl_congr he).trans (Eventually.of_forall fun y => ?_)
  rw [curl_add psi_smooth (smooth_shift psi_smooth _), curl_shift psi_smooth]
  rfl

theorem back (d : ℝ) (y : E3) : y + (-d) • ax + d • ax = y := by
  rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]

/-- Near the first sphere the correction removes the flow of the second one. -/
theorem Uh_first (d : ℝ) {x : E3} (h1 : ‖x‖ ^ 2 < 2) (h2 : 3 < ‖x + (-d) • ax‖ ^ 2) :
    Uh d =ᶠ[𝓝 x] fun y => -wav (y + (-d) • ax) := by
  have he : Ah d =ᶠ[𝓝 x] fun y => -psi (y + (-d) • ax) := by
    filter_upwards [nhds_norm (c := 0) (by simpa using h1), nhds_norm' h2] with y h3 h4
    rw [add_zero] at h3
    simp only [Ah, loc]
    rw [cut_zero one_pos (by linarith), cut_one one_pos (by linarith), one_smul, zero_smul, zero_add]
  refine (curl_congr he).trans (Eventually.of_forall fun y => ?_)
  rw [curl_neg (smooth_shift psi_smooth _), curl_shift psi_smooth]
  rfl

/-- Near the second sphere the correction removes the flow of the first one. -/
theorem Uh_second (d : ℝ) {x : E3} (h1 : ‖x + (-d) • ax‖ ^ 2 < 2) (h2 : 3 < ‖x‖ ^ 2) :
    Uh d =ᶠ[𝓝 x] fun y => -wav y := by
  have he : Ah d =ᶠ[𝓝 x] fun y => -psi y := by
    filter_upwards [nhds_norm h1, nhds_norm' (c := 0) (by simpa using h2)] with y h3 h4
    rw [add_zero] at h4
    simp only [Ah, loc]
    rw [cut_one one_pos (by linarith), cut_zero one_pos (by linarith), one_smul, zero_smul, add_zero, back]
  refine (curl_congr he).trans (Eventually.of_forall fun y => ?_)
  rw [curl_neg psi_smooth]
  rfl

theorem zero_near {u : E3 → E3} {x : E3} (h : u =ᶠ[𝓝 x] fun _ => 0) :
    curl u x = 0 ∧ grad (curl u) x = 0 := by
  have h0 (y : E3) : grad (fun _ : E3 => (0 : E3)) y = 0 := by
    ext i j
    exact pd_const 0 j y
  have h1 : curl u =ᶠ[𝓝 x] fun _ => 0 :=
    (curl_congr h).trans (Eventually.of_forall fun y => by
      unfold curl
      rw [h0]
      ext i
      fin_cases i <;> simp [axialVec])
  exact ⟨h1.self_of_nhds, by rw [grad_congr h1, h0]⟩

theorem Uh_far (d : ℝ) {x : E3} (h1 : 3 < ‖x + (-d) • ax‖ ^ 2) (h2 : 3 < ‖x‖ ^ 2) :
    Uh d x = 0 ∧ grad (Uh d) x = 0 := by
  apply zero_near
  filter_upwards [nhds_norm' h1, nhds_norm' (c := 0) (by simpa using h2)] with y h3 h4
  rw [add_zero] at h4
  simp only [Ah, loc]
  rw [cut_zero one_pos (by linarith), cut_zero one_pos (by linarith), zero_smul, zero_smul, add_zero, neg_zero]

theorem shift_norm {d : ℝ} (hd : 0 ≤ d) (x : E3) :
    ‖x‖ - d ≤ ‖x + (-d) • ax‖ ∧ ‖x + (-d) • ax‖ ≤ ‖x‖ + d := by
  have hn : ‖(-d) • ax‖ = d := by rw [norm_smul, ax_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hd]
  have h1 := norm_add_le x ((-d) • ax)
  have h2 := norm_sub_le (x + (-d) • ax) ((-d) • ax)
  rw [add_sub_cancel_right, hn] at h2
  rw [hn] at h1
  exact ⟨by linarith, h1⟩

theorem Ub_outside {d : ℝ} (hd : 8 ≤ d) {x : E3} (h : 15 / 8 * d ^ 2 < ‖x‖) :
    Ub d x = 0 ∧ grad (Ub d) x = 0 := by
  apply zero_near
  have ho : ∀ᶠ y in 𝓝 x, 15 / 8 * d ^ 2 < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds h
  filter_upwards [ho] with y hy
  have h1 := (shift_norm (by linarith : 0 ≤ d) y).1
  have h2 : 7 / 4 * d ^ 2 ≤ ‖y‖ := by nlinarith
  have h3 : 7 / 4 * d ^ 2 ≤ ‖y + (-d) • ax‖ := by nlinarith
  have hc {z : E3} (hz : 7 / 4 * d ^ 2 ≤ ‖z‖) : cut (d ^ 2) z = 0 := by
    apply cut_zero (by positivity)
    have := pow_le_pow_left₀ (by positivity) hz 2
    nlinarith [sq_nonneg (d ^ 2)]
  simp only [Ab, phi]
  rw [hc h2, hc h3, zero_smul, zero_smul, add_zero]

theorem Uh_outside {d : ℝ} (hd : 8 ≤ d) {x : E3} (h : 15 / 8 * d ^ 2 < ‖x‖) :
    Uh d x = 0 ∧ grad (Uh d) x = 0 := by
  have h1 := (shift_norm (by linarith : 0 ≤ d) x).1
  have h2 : 100 ≤ ‖x‖ := by nlinarith
  have h3 : 100 ≤ ‖x + (-d) • ax‖ := by nlinarith
  exact Uh_far d (by nlinarith) (by nlinarith)

theorem compact_of_outside {f : E3 → ℝ} {r : ℝ} (h : ∀ x, r < ‖x‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun x hx =>
    h x (by rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx)

/-! ### Pointwise bounds -/

theorem grad_curl_cont {u : E3 → E3} (hu : Smooth u) (i j : Fin 3) :
    Continuous fun x => grad (curl u) x i j := (grad_smooth (curl_smooth hu) i j).continuous

theorem ball_bound {u : E3 → E3} (hu : Smooth u) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → ∀ i j, |grad (curl u) x i j| ≤ C := by
  choose B hB using fun i j =>
    (isCompact_closedBall (0 : E3) r).exists_bound_of_continuousOn (grad_curl_cont hu i j).continuousOn
  refine ⟨∑ i, ∑ j, |B i j|, by positivity, fun x hx i j => ?_⟩
  refine (hB i j x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans ((le_abs_self _).trans ?_)
  refine (Finset.single_le_sum (f := fun j => |B i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, |B i j|) (fun i _ => by positivity) (Finset.mem_univ i)

theorem psi_scale {D : ℝ} (hD : 1 ≤ D) {x : E3} (h : D ^ 2 / 2 < ‖x‖ ^ 2) :
    psi x = D⁻¹ • psi (D⁻¹ • x + 0) := by
  have h0 : 0 < D := by linarith
  have h1 : Far x := by unfold Far; nlinarith
  have hn : ‖D⁻¹ • x‖ = D⁻¹ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
  have h2 : Far (D⁻¹ • x) := by
    unfold Far
    rw [hn, mul_pow, inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
    linarith
  have hp := h1.pos
  rw [add_zero]
  ext k
  simp only [psi, PiLp.smul_apply, smul_eq_mul, ker_far h1, ker_far h2, hn]
  fin_cases k <;> simp <;> field_simp

theorem cut_scale {D : ℝ} (hD : 1 ≤ D) (x : E3) : cut D x = cut 1 (D⁻¹ • x + 0) := by
  have h0 : 0 < D := by linarith
  have hn : ‖D⁻¹ • x‖ = D⁻¹ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
  unfold cut
  rw [add_zero, hn]
  congr 2
  field_simp

/-- At the distance `D` the gradients have the size `D⁻³`. -/
theorem far_bound : ∃ C, 0 ≤ C ∧ ∀ D, 1 ≤ D → ∀ x : E3, D ≤ ‖x‖ → ‖x‖ ≤ 3 * D → ∀ i j,
    |grad (curl (phi D)) x i j| ≤ C / D ^ 3 ∧ |grad wav x i j| ≤ C / D ^ 3 := by
  obtain ⟨C1, h1, hC1⟩ := ball_bound (phi_smooth 1) 3
  obtain ⟨C2, h2, hC2⟩ := ball_bound psi_smooth 3
  refine ⟨C1 + C2, by positivity, fun D hD x hx hx3 i j => ?_⟩
  have h0 : 0 < D := by linarith
  have hr : D ^ 2 / 2 < ‖x‖ ^ 2 := by nlinarith
  have ho : ∀ᶠ y in 𝓝 x, D ^ 2 / 2 < ‖y‖ ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hr
  have hs : ‖D⁻¹ • x + 0‖ ≤ 3 := by
    rw [add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0), ← div_eq_inv_mul,
      div_le_iff₀ h0]
    linarith
  have hk : D⁻¹ * D⁻¹ * D⁻¹ = (D ^ 3)⁻¹ := by field_simp
  have hpos : 0 < (D ^ 3)⁻¹ := by positivity
  constructor
  · have he : phi D =ᶠ[𝓝 x] fun y => D⁻¹ • phi 1 (D⁻¹ • y + 0) := by
      filter_upwards [ho] with y hy
      unfold phi
      rw [psi_scale hD hy, cut_scale hD y, smul_comm]
    rw [grad_congr (curl_congr he), grad_curl_affine (phi_smooth 1), hk, Matrix.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos hpos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hC1 _ hs i j).trans (by linarith)) hpos.le
  · have he : psi =ᶠ[𝓝 x] fun y => D⁻¹ • psi (D⁻¹ • y + 0) := by
      filter_upwards [ho] with y hy
      exact psi_scale hD hy
    unfold wav
    rw [grad_congr (curl_congr he), grad_curl_affine psi_smooth, hk, Matrix.smul_apply, smul_eq_mul,
      abs_mul, abs_of_pos hpos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hC2 _ hs i j).trans (by linarith)) hpos.le

/-- The distant potential, scaled. -/
def Hs (p : ℝ × E3) : E3 := WithLp.toLp 2
  ![cut 1 p.2 * (ker 3 (ax + p.1 • p.2) * (-(2 / 3) * (p.2 0 * p.2 2))), 0,
    cut 1 p.2 * (ker 3 (ax + p.1 • p.2) * (2 / 3 * (p.2 0 * p.2 0)))]

theorem Hs_smooth (k : Fin 3) : ContDiff ℝ ∞ (fun p => Hs p k) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × E3 => cut 1 p.2 := (cut_smooth 1).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × E3 => ker 3 (ax + p.1 • p.2) :=
    (ker_smooth 3).comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 i := (coord_smooth i).comp contDiff_snd
  fin_cases k
  · exact h1.mul (h2.mul (contDiff_const.mul ((hc 0).mul (hc 2))))
  · exact contDiff_const
  · exact h1.mul (h2.mul (contDiff_const.mul ((hc 0).mul (hc 0))))

theorem scaled_point {t : ℝ} (ht : t ≠ 0) (s : E3) : s + t • ax = t • (ax + t⁻¹ • s) := by
  rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]

theorem near_axis {t : ℝ} (ht : 8 ≤ |t|) {s : E3} (hs : ‖s‖ ≤ 2) : 3 / 4 ≤ ‖ax + t⁻¹ • s‖ := by
  have h1 := norm_sub_le (ax + t⁻¹ • s) (t⁻¹ • s)
  rw [add_sub_cancel_right, ax_norm, norm_smul, Real.norm_eq_abs, abs_inv] at h1
  have h2 : |t|⁻¹ ≤ 1 / 8 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ht
  nlinarith [norm_nonneg s, inv_nonneg.mpr (abs_nonneg t)]

theorem far_axis {t : ℝ} (ht : 8 ≤ |t|) {s : E3} (hs : ‖s‖ ≤ 2) :
    Far (ax + t⁻¹ • s) ∧ Far (s + t • ax) := by
  have h1 := near_axis ht hs
  have h0 : t ≠ 0 := by rintro rfl; norm_num at ht
  refine ⟨by unfold Far; nlinarith, ?_⟩
  unfold Far
  rw [scaled_point h0, norm_smul, Real.norm_eq_abs]
  have h2 : 6 ≤ |t| * ‖ax + t⁻¹ • s‖ := by nlinarith
  nlinarith

theorem loc_eq {t : ℝ} (ht : 8 ≤ |t|) (s : E3) : loc t s = (|t| ^ 3)⁻¹ • Hs (t⁻¹, s) := by
  by_cases h : 3 ≤ ‖s‖ ^ 2
  · have hc : cut 1 s = 0 := cut_zero one_pos (by linarith)
    ext k
    fin_cases k <;> simp [loc, Hs, hc]
  · have hs : ‖s‖ ≤ 2 := by nlinarith [norm_nonneg s]
    have h0 : t ≠ 0 := by rintro rfl; norm_num at ht
    obtain ⟨f1, f2⟩ := far_axis ht hs
    have hn : ‖s + t • ax‖ = |t| * ‖ax + t⁻¹ • s‖ := by rw [scaled_point h0, norm_smul, Real.norm_eq_abs]
    have c0 : (s + t • ax) 0 = s 0 := by simp [ax_apply, dl]
    have c2 : (s + t • ax) 2 = s 2 := by simp [ax_apply, dl]
    ext k
    simp only [loc, psi, Hs, PiLp.smul_apply, smul_eq_mul, ker_far f1, ker_far f2, hn, c0, c2, mul_pow, mul_inv]
    fin_cases k <;> simp <;> ring

/-- Derivative in the second variable. -/
def pdP (j : Fin 3) (F : ℝ × E3 → ℝ) (p : ℝ × E3) : ℝ := fderiv ℝ F p (0, basisVec j)

theorem pdP_smooth {F : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin 3) : ContDiff ℝ ∞ (pdP j F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem pd_eq_pdP {F : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin 3) (t : ℝ) (s : E3) :
    pd j (fun y => F (t, y)) s = pdP j F (t, s) := by
  have h1 : HasFDerivAt (fun y : E3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E3) s :=
    hasFDerivAt_prodMk_right t s
  have h2 := (hF.differentiable (by simp) (t, s)).hasFDerivAt.comp s h1
  unfold pd pdP
  rw [show (fun y => F (t, y)) = F ∘ fun y => (t, y) from rfl, h2.fderiv]
  simp

theorem param_cont {H : ℝ × E3 → E3} (hH : ∀ k, ContDiff ℝ ∞ (fun p => H p k)) (i j : Fin 3) :
    Continuous fun p : ℝ × E3 => grad (curl (fun s => H (p.1, s))) p.2 i j := by
  have hsub {F G : ℝ × E3 → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (a b : Fin 3) :
      Continuous fun p : ℝ × E3 =>
        pd j (fun y => pd a (fun z => F (p.1, z)) y - pd b (fun z => G (p.1, z)) y) p.2 := by
    have he (p : ℝ × E3) : pd j (fun y => pd a (fun z => F (p.1, z)) y - pd b (fun z => G (p.1, z)) y) p.2 =
        pdP j (fun q => pdP a F q - pdP b G q) p := by
      simp only [pd_eq_pdP hF, pd_eq_pdP hG]
      exact pd_eq_pdP ((pdP_smooth hF a).sub (pdP_smooth hG b)) j p.1 p.2
    simp only [he]
    exact (pdP_smooth ((pdP_smooth hF a).sub (pdP_smooth hG b)) j).continuous
  fin_cases i
  · exact hsub (hH 2) (hH 1) 1 2
  · exact hsub (hH 0) (hH 2) 2 0
  · exact hsub (hH 1) (hH 0) 0 1

theorem loc_bound : ∃ C, 0 ≤ C ∧ ∀ t, 8 ≤ |t| → ∀ s : E3, ∀ i j,
    |grad (curl (loc t)) s i j| ≤ C / |t| ^ 3 := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : E3) 2) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  choose B hB using fun i j => hK.exists_bound_of_continuousOn (param_cont Hs_smooth i j).continuousOn
  refine ⟨∑ i, ∑ j, |B i j|, by positivity, fun t ht s i j => ?_⟩
  have hB' : |B i j| ≤ ∑ i, ∑ j, |B i j| :=
    (Finset.single_le_sum (f := fun j => |B i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |B i j|) (fun i _ => by positivity) (Finset.mem_univ i))
  by_cases hs : ‖s‖ ≤ 2
  · have hp : 0 < (|t| ^ 3)⁻¹ := by positivity
    have hsm : Smooth fun s => Hs (t⁻¹, s) := fun k =>
      (Hs_smooth k).comp (contDiff_const.prodMk contDiff_id)
    have he : loc t = fun y => (|t| ^ 3)⁻¹ • Hs (t⁻¹, (1 : ℝ) • y + 0) := by
      funext y
      rw [one_smul, add_zero, loc_eq ht]
    have h1 := grad_curl_affine hsm (|t| ^ 3)⁻¹ 1 0 s
    rw [he, h1, mul_one, mul_one, one_smul, add_zero, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp,
      div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (((hB i j (t⁻¹, s) ⟨?_, ?_⟩).trans (le_abs_self _)).trans hB') hp.le
    · have h2 : |t⁻¹| ≤ 1 := by
        rw [abs_inv]; exact inv_le_one_of_one_le₀ (by linarith)
      exact abs_le.mp h2
    · rwa [Metric.mem_closedBall, dist_zero_right]
  · have hz : loc t =ᶠ[𝓝 s] fun _ => 0 := by
      have h1 : 3 < ‖s + 0‖ ^ 2 := by rw [add_zero]; nlinarith [not_le.mp hs]
      filter_upwards [nhds_norm' h1] with y hy
      rw [add_zero] at hy
      rw [loc, cut_zero one_pos (by linarith), zero_smul]
    rw [(zero_near hz).2]
    simp only [Matrix.zero_apply, abs_zero]
    positivity

theorem grad_Uh (d : ℝ) (x : E3) :
    grad (Uh d) x = -(grad (curl (loc d)) (x + (-d) • ax) + grad (curl (loc (-d))) x) := by
  have hs1 := smooth_shift (loc_smooth d) ((-d) • ax)
  have he : Uh d = fun y => -(curl (loc d) (y + (-d) • ax) + curl (loc (-d)) y) := by
    funext y
    unfold Uh Ah
    rw [curl_neg (smooth_add hs1 (loc_smooth _)), curl_add hs1 (loc_smooth _), curl_shift (loc_smooth d)]
  have hc := curl_smooth (loc_smooth d)
  rw [he, grad_neg (smooth_add (smooth_shift hc _) (curl_smooth (loc_smooth _))),
    grad_add (smooth_shift hc _) (curl_smooth (loc_smooth _)), grad_shift hc]

theorem grad_Ub (d : ℝ) (x : E3) :
    grad (Ub d) x = grad (curl (phi (d ^ 2))) x + grad (curl (phi (d ^ 2))) (x + (-d) • ax) := by
  have hp := phi_smooth (d ^ 2)
  have hc := curl_smooth hp
  have he : Ub d = fun y => curl (phi (d ^ 2)) y + curl (phi (d ^ 2)) (y + (-d) • ax) := by
    funext y
    unfold Ub Ab
    rw [curl_add hp (smooth_shift hp _), curl_shift hp]
  rw [he, grad_add hc (smooth_shift hc _), grad_shift hc]

/-! ### Energies -/

/-- The integrand of the bilinear form. -/
def bil (A B : M3) : ℝ := 2 * 1 * frob (symPart A) (symPart B)

theorem bil_bound {A B : M3} {g h : ℝ} (hA : ∀ i j, |A i j| ≤ g) (hB : ∀ i j, |B i j| ≤ h) :
    |bil A B| ≤ 18 * g * h := by
  have hg : 0 ≤ g := (abs_nonneg _).trans (hA 0 0)
  have hs {C : M3} {k : ℝ} (hC : ∀ i j, |C i j| ≤ k) (i j : Fin 3) : |symPart C i j| ≤ k := by
    have h1 := abs_le.mp (hC i j)
    have h2 := abs_le.mp (hC j i)
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |frob (symPart A) (symPart B)| ≤ 9 * (g * h) := by
    unfold frob
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, g * h := Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hs hA i j) (hs hB i j) (abs_nonneg _) hg)
      _ = 9 * (g * h) := by simp; ring
  unfold bil
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 * 1)]
  linarith

theorem bil_zero_right (A : M3) : bil A 0 = 0 := by simp [bil, frob, symPart]

theorem bil_add_left (A B C : M3) : bil (A + B) C = bil A C + bil B C := by
  simp only [bil, frob, symPart, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem bil_sub_left (A B C : M3) : bil (A - B) C = bil A C - bil B C := by
  simp only [bil, frob, symPart, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

theorem bil_cont {G H : E3 → M3} (hG : ∀ i j, Continuous fun x => G x i j)
    (hH : ∀ i j, Continuous fun x => H x i j) : Continuous fun x => bil (G x) (H x) := by
  simp only [bil, frob, symPart, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  fun_prop

theorem bil_int {G H : E3 → M3} {r : ℝ} (hG : ∀ i j, Continuous fun x => G x i j)
    (hH : ∀ i j, Continuous fun x => H x i j) (h0 : ∀ x, r < ‖x‖ → H x = 0) (S : Set E3) :
    IntegrableOn (fun x => bil (G x) (H x)) S volume :=
  ((bil_cont hG hH).integrable_of_hasCompactSupport
    (compact_of_outside fun x hx => by rw [h0 x hx, bil_zero_right])).integrableOn

/-- The volume of the unit ball. -/
def vb : ℝ := (volume : Measure E3).real (Metric.ball 0 1)

theorem vb_nonneg : 0 ≤ vb := measureReal_nonneg

theorem ball_volume (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E3).real (Metric.closedBall c r) = r ^ 3 * vb := by
  have h := Measure.addHaar_real_closedBall (volume : Measure E3) c hr
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  exact h

theorem int_bound {S T : Set E3} (hS : MeasurableSet S) (hT : MeasurableSet T) (hTf : volume T < ⊤)
    {f : E3 → ℝ} {B : ℝ} (h0 : ∀ x ∈ S, x ∉ T → f x = 0) (hB : ∀ x ∈ S, x ∈ T → |f x| ≤ B) (hB0 : 0 ≤ B) :
    |∫ x in S, f x| ≤ B * (volume : Measure E3).real T := by
  have h1 : (∫ x in S, f x) = ∫ x in S ∩ T, f x := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero hS inter_subset_left
    intro x hx
    exact h0 x hx.1 fun h => hx.2 ⟨hx.1, h⟩
  have hf : volume (S ∩ T) < ⊤ := (measure_mono inter_subset_right).trans_lt hTf
  rw [h1]
  refine (norm_setIntegral_le_of_norm_le_const (f := f) (C := B) hf fun x hx => hB x hx.1 hx.2).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right hTf.ne) hB0

/-- The second center. -/
def ctr (d : ℝ) : E3 := d • ax

theorem ctr_norm {d : ℝ} (hd : 0 ≤ d) : ‖ctr d‖ = d := by
  rw [ctr, norm_smul, ax_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hd]

theorem om_ctr {d : ℝ} {x : E3} (h : x ∈ Om (ctr d)) : 1 < ‖x‖ ∧ 1 < ‖x + (-d) • ax‖ := by
  have h1 := om_far h
  rwa [ctr, sub_eq_add_neg, ← neg_smul] at h1

/-- The correction has the energy `O(d⁻⁶)`. -/
theorem corr_energy : ∃ C, 0 ≤ C ∧ ∀ d, 8 ≤ d →
    |∫ x in Om (ctr d), bil (grad (Uh d) x) (grad (Uh d) x)| ≤ C / d ^ 6 := by
  obtain ⟨C, hC0, hC⟩ := loc_bound
  refine ⟨18 * (2 * C) * (2 * C) * (16 * vb), by have := vb_nonneg; positivity, fun d hd => ?_⟩
  have h0 : 0 < d := by linarith
  let T : Set E3 := Metric.closedBall 0 2 ∪ Metric.closedBall (ctr d) 2
  have hT : MeasurableSet T := (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).measurableSet
  have hTf : volume T < ⊤ := (isCompact_closedBall _ _).union (isCompact_closedBall _ _) |>.measure_lt_top
  have hb (x : E3) (i j : Fin 3) : |grad (Uh d) x i j| ≤ 2 * C / d ^ 3 := by
    have h1 := hC d (by rwa [abs_of_pos h0]) (x + (-d) • ax) i j
    have h2 := hC (-d) (by rwa [abs_neg, abs_of_pos h0]) x i j
    rw [abs_neg] at h2
    rw [abs_of_pos h0] at h1 h2
    rw [grad_Uh, Matrix.neg_apply, abs_neg, Matrix.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  have hz : ∀ x ∈ Om (ctr d), x ∉ T → bil (grad (Uh d) x) (grad (Uh d) x) = 0 := by
    intro x _ hx
    simp only [T, mem_union, Metric.mem_closedBall, dist_eq_norm, sub_zero, not_or, not_le] at hx
    have h1 : 2 < ‖x + (-d) • ax‖ := by
      have := hx.2
      rwa [ctr, sub_eq_add_neg, ← neg_smul] at this
    rw [(Uh_far d (by nlinarith) (by nlinarith [hx.1])).2, bil_zero_right]
  have h := int_bound (om_measurable (ctr d)) hT hTf hz (fun x _ _ => bil_bound (hb x) (hb x)) (by positivity)
  have hv : (volume : Measure E3).real T ≤ 16 * vb := by
    refine (measureReal_union_le _ _).trans ?_
    rw [ball_volume _ (by norm_num), ball_volume _ (by norm_num)]
    linarith
  refine h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- Cutting off the two flows costs `O(d⁻⁶)`. -/
theorem cut_energy : ∃ C, 0 ≤ C ∧ ∀ d, 8 ≤ d →
    |∫ x in Om (ctr d), bil (grad (Wd d) x - grad (Ub d) x) (grad (Ub d) x)| ≤ C / d ^ 6 := by
  obtain ⟨C, hC0, hC⟩ := far_bound
  refine ⟨18 * (4 * C) * (2 * C) * (8 * vb), by have := vb_nonneg; positivity, fun d hd => ?_⟩
  have h0 : 0 < d := by linarith
  have hD1 : 1 ≤ d ^ 2 := by nlinarith
  have hdd : 8 * d ≤ d ^ 2 := by nlinarith
  let T : Set E3 := Metric.closedBall 0 (2 * d ^ 2)
  have hz : ∀ x ∈ Om (ctr d), x ∉ T → bil (grad (Wd d) x - grad (Ub d) x) (grad (Ub d) x) = 0 := by
    intro x _ hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [(Ub_outside hd (by nlinarith)).2, bil_zero_right]
  have hb : ∀ x ∈ Om (ctr d), x ∈ T → |bil (grad (Wd d) x - grad (Ub d) x) (grad (Ub d) x)| ≤
      18 * (4 * C / (d ^ 2) ^ 3) * (2 * C / (d ^ 2) ^ 3) := by
    intro x _ hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨s1, s2⟩ := shift_norm h0.le x
    by_cases hin : ‖x‖ ^ 2 < 2 * d ^ 4 ∧ ‖x + (-d) • ax‖ ^ 2 < 2 * d ^ 4
    · rw [grad_congr (Ub_near h0 hin.1 hin.2), sub_self]
      have : bil 0 (grad (Wd d) x) = 0 := by simp [bil, frob, symPart]
      rw [this, abs_zero]
      positivity
    · have hbig : 5 / 4 * d ^ 2 ≤ ‖x‖ ∨ 5 / 4 * d ^ 2 ≤ ‖x + (-d) • ax‖ := by
        by_contra! hn
        apply hin
        have e1 := pow_lt_pow_left₀ hn.1 (norm_nonneg _) two_ne_zero
        have e2 := pow_lt_pow_left₀ hn.2 (norm_nonneg _) two_ne_zero
        have e3 : (5 / 4 * d ^ 2) ^ 2 ≤ 2 * d ^ 4 := by nlinarith [sq_nonneg (d ^ 2)]
        exact ⟨e1.trans_le e3, e2.trans_le e3⟩
      have l1 : d ^ 2 ≤ ‖x‖ := by rcases hbig with h | h <;> nlinarith
      have l2 : d ^ 2 ≤ ‖x + (-d) • ax‖ := by rcases hbig with h | h <;> nlinarith
      have b1 := hC (d ^ 2) hD1 x l1 (by nlinarith)
      have b2 := hC (d ^ 2) hD1 (x + (-d) • ax) l2 (by nlinarith)
      have hu (i j : Fin 3) : |grad (Ub d) x i j| ≤ 2 * C / (d ^ 2) ^ 3 := by
        rw [grad_Ub, Matrix.add_apply]
        refine (abs_add_le _ _).trans ((add_le_add (b1 i j).1 (b2 i j).1).trans (le_of_eq (by ring)))
      have hw (i j : Fin 3) : |grad (Wd d) x i j| ≤ 2 * C / (d ^ 2) ^ 3 := by
        rw [grad_Wd, Matrix.add_apply]
        refine (abs_add_le _ _).trans ((add_le_add (b1 i j).2 (b2 i j).2).trans (le_of_eq (by ring)))
      refine bil_bound (fun i j => ?_) hu
      rw [Matrix.sub_apply]
      exact (abs_sub _ _).trans ((add_le_add (hw i j) (hu i j)).trans (le_of_eq (by ring)))
  have h := int_bound (om_measurable (ctr d)) Metric.isClosed_closedBall.measurableSet
    (isCompact_closedBall _ _).measure_lt_top hz hb (by positivity)
  rw [ball_volume _ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-! ### The boundary integrals -/

/-- Integrands on the unit sphere. -/
def sph (T : M3) (w n : E3) : ℝ := ∑ i, ∑ j, T i j * w i * n j

def S0 : ℝ := unitInt fun n => sph (sig n) (wav n) n
def Jt (t : ℝ) : ℝ := unitInt fun n => sph (sig n) (wav (n + t • ax)) n
def Kt (t : ℝ) : ℝ := unitInt fun n => sph (sig (n + t • ax)) (wav n) n
def Mt (t : ℝ) : ℝ := unitInt fun n => sph (sig (n + t • ax)) (wav (n + t • ax)) n

theorem unit_congr {f g : E3 → ℝ} (h : ∀ n : E3, ‖n‖ = 1 → f n = g n) : unitInt f = unitInt g :=
  integral_congr_ae (Eventually.of_forall fun ν => h ν (by simpa using ν.2))

theorem sph_cont {T : E3 → M3} {w : E3 → E3} (hT : ∀ i j, Continuous fun x => T x i j)
    (hw : ∀ i, Continuous fun x => w x i) : Continuous fun n => sph (T n) (w n) n := by
  unfold sph
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hT i j).mul (hw i)).mul (by fun_prop)

theorem sig_cont (c : E3) (i j : Fin 3) : Continuous fun x => sig (x + c) i j :=
  (sig_smooth i j).continuous.comp (by fun_prop)

theorem wav_cont (c : E3) (i : Fin 3) : Continuous fun x => wav (x + c) i :=
  (wav_smooth i).continuous.comp (by fun_prop)

theorem sph_add (T : M3) (u v n : E3) : sph T (u + v) n = sph T u n + sph T v n := by
  simp only [sph, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem sph_neg (T : M3) (u n : E3) : sph T (-u) n = -sph T u n := by
  simp only [sph, PiLp.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Values on the two spheres. -/
theorem sphere_dist {d : ℝ} (hd : 8 ≤ d) {n : E3} (hn : ‖n‖ = 1) :
    49 ≤ ‖n + (-d) • ax‖ ^ 2 ∧ ‖n + (-d) • ax‖ ^ 2 < 2 * d ^ 4 ∧
    49 ≤ ‖n + d • ax‖ ^ 2 ∧ ‖n + d • ax‖ ^ 2 < 2 * d ^ 4 := by
  have hd0 : 0 ≤ d := by linarith
  have h4 : (d + 1) ^ 2 < 2 * d ^ 4 := by
    have : (d + 1) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
    nlinarith [sq_nonneg (d ^ 2)]
  have key {y : E3} (h1 : d - 1 ≤ ‖y‖) (h2 : ‖y‖ ≤ d + 1) : 49 ≤ ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 < 2 * d ^ 4 :=
    ⟨by nlinarith, (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_lt h4⟩
  have hc : ‖d • ax‖ = d := ctr_norm hd0
  have a1 := norm_add_le n (d • ax)
  have a2 := norm_sub_le (n + d • ax) n
  rw [add_sub_cancel_left] at a2
  have b1 := norm_add_le n ((-d) • ax)
  have b2 := norm_sub_le (n + (-d) • ax) n
  rw [add_sub_cancel_left] at b2
  rw [neg_smul, norm_neg] at b1 b2
  rw [hc, hn] at a1 a2 b1 b2
  obtain ⟨k1, k2⟩ := key (y := n + (-d) • ax) (by rw [neg_smul]; linarith) (by rw [neg_smul]; linarith)
  obtain ⟨k3, k4⟩ := key (y := n + d • ax) (by linarith) (by linarith)
  exact ⟨k1, k2, k3, k4⟩

theorem fwd (d : ℝ) (n : E3) : ctr d + n + (-d) • ax = n := by
  rw [ctr, neg_smul]; abel

theorem Ub_sphere {d : ℝ} (hd : 8 ≤ d) {n : E3} (hn : ‖n‖ = 1) :
    Ub d n = wav n + wav (n + (-d) • ax) ∧ Ub d (ctr d + n) = wav (n + d • ax) + wav n := by
  obtain ⟨h1, h2, h3, h4⟩ := sphere_dist hd hn
  have h0 : 0 < d := by linarith
  have hd4 : 1 ≤ d ^ 4 := one_le_pow₀ (by linarith)
  have hc : ctr d + n = n + d • ax := add_comm _ _
  constructor
  · exact (Ub_near h0 (by rw [hn]; linarith) h2).self_of_nhds
  · have h := (Ub_near h0 (x := ctr d + n) (by rwa [hc]) (by rw [fwd, hn]; linarith)).self_of_nhds
    rw [h, Wd, fwd, hc]

theorem Uh_sphere {d : ℝ} (hd : 8 ≤ d) {n : E3} (hn : ‖n‖ = 1) :
    Uh d n = -wav (n + (-d) • ax) ∧ Uh d (ctr d + n) = -wav (n + d • ax) := by
  obtain ⟨h1, h2, h3, h4⟩ := sphere_dist hd hn
  have hc : ctr d + n = n + d • ax := add_comm _ _
  constructor
  · exact (Uh_first d (by rw [hn]; norm_num) (by linarith)).self_of_nhds
  · have h := (Uh_second d (x := ctr d + n) (by rw [fwd, hn]; norm_num) (by rw [hc]; linarith)).self_of_nhds
    rw [h, hc]

theorem trac_eq (T : E3 → M3) (v : E3 → E3) (c n : E3) : trac T v c n = sph (T (c + n)) (v (c + n)) n := rfl

/-- Green's formula with the two flows on one side. -/
theorem wave_work {d : ℝ} (hd : 8 ≤ d) {A : E3 → E3} (hA : Smooth A)
    (hc : ∀ x, 15 / 8 * d ^ 2 < ‖x‖ → curl A x = 0) :
    ∫ x in Om (ctr d), bil (grad (Wd d) x) (grad (curl A) x) =
      -unitInt (fun n => sph (sig n) (curl A n) n) - unitInt (fun n => sph (sig (n + d • ax)) (curl A (ctr d + n)) n)
      - unitInt (fun n => sph (sig (n + (-d) • ax)) (curl A n) n)
      - unitInt (fun n => sph (sig n) (curl A (ctr d + n)) n) := by
  have hd2 : 2 < ‖ctr d‖ := by rw [ctr_norm (by linarith)]; linarith
  have hv := curl_smooth hA
  have hcs (i : Fin 3) : HasCompactSupport fun x => curl A x i :=
    compact_of_outside fun x hx => by rw [hc x hx]; rfl
  have g1 := om_green hd2 sig_smooth hv hcs fun x hx i => sig_div (far_of_one_le (om_ctr hx).1.le) i
  have hs2 (i j : Fin 3) : ContDiff ℝ ∞ fun x => sig (x + (-d) • ax) i j :=
    (sig_smooth i j).comp (contDiff_id.add contDiff_const)
  have hdiv : ∀ x ∈ Om (ctr d), ∀ i, ∑ j, pd j (fun y => sig (y + (-d) • ax) i j) x = 0 := by
    intro x hx i
    have he (j : Fin 3) : pd j (fun y => sig (y + (-d) • ax) i j) x =
        pd j (fun y => sig y i j) (x + (-d) • ax) := by
      have h := pd_affine (sig_smooth i j) 1 ((-d) • ax) j x
      simpa only [one_smul, one_mul] using h
    simp only [he]
    exact sig_div (far_of_one_le (om_ctr hx).2.le) i
  have g2 := om_green hd2 hs2 hv hcs hdiv
  have he : ∀ x ∈ Om (ctr d), bil (grad (Wd d) x) (grad (curl A) x) =
      frob (sig x) (grad (curl A) x) + frob (sig (x + (-d) • ax)) (grad (curl A) x) := by
    intro x hx
    rw [grad_Wd, bil_add_left]
    exact congrArg₂ (· + ·) (sig_work (far_of_one_le (om_ctr hx).1.le) _ (curl_div hA x))
      (sig_work (far_of_one_le (om_ctr hx).2.le) _ (curl_div hA x))
  rw [setIntegral_congr_fun (om_measurable _) he, integral_add g1.1 g2.1, g1.2, g2.2]
  have e1 : unitInt (trac sig (curl A) 0) = unitInt fun n => sph (sig n) (curl A n) n :=
    unit_congr fun n _ => by rw [trac_eq, zero_add]
  have e2 : unitInt (trac sig (curl A) (ctr d)) = unitInt fun n => sph (sig (n + d • ax)) (curl A (ctr d + n)) n :=
    unit_congr fun n _ => by rw [trac_eq, show ctr d + n = n + d • ax from add_comm _ _]
  have e3 : unitInt (trac (fun x => sig (x + (-d) • ax)) (curl A) 0) =
      unitInt fun n => sph (sig (n + (-d) • ax)) (curl A n) n :=
    unit_congr fun n _ => by rw [trac_eq, zero_add]
  have e4 : unitInt (trac (fun x => sig (x + (-d) • ax)) (curl A) (ctr d)) =
      unitInt fun n => sph (sig n) (curl A (ctr d + n)) n :=
    unit_congr fun n _ => by rw [trac_eq, fwd]
  rw [e1, e2, e3, e4]
  ring

theorem sph_wav_cont (c e : E3) : Continuous fun n => sph (sig (n + c)) (wav (n + e)) n :=
  sph_cont (sig_cont c) (wav_cont e)

theorem base_work {d : ℝ} (hd : 8 ≤ d) :
    ∫ x in Om (ctr d), bil (grad (Wd d) x) (grad (Ub d) x) =
      -(2 * S0 + (Jt d + Jt (-d)) + (Kt d + Kt (-d)) + (Mt d + Mt (-d))) := by
  have h := wave_work hd (Ab_smooth d) fun x hx => (Ub_outside hd hx).1
  have c00 : Continuous fun n => sph (sig n) (wav n) n := by simpa using sph_wav_cont 0 0
  have c0 (e : E3) : Continuous fun n => sph (sig n) (wav (n + e)) n := by simpa using sph_wav_cont 0 e
  have c1 (e : E3) : Continuous fun n => sph (sig (n + e)) (wav n) n := by simpa using sph_wav_cont e 0
  have e1 : unitInt (fun n => sph (sig n) (Ub d n) n) = S0 + Jt (-d) := by
    rw [unit_congr fun n hn => by rw [(Ub_sphere hd hn).1, sph_add]]
    exact unitInt_add c00 (c0 _)
  have e2 : unitInt (fun n => sph (sig (n + d • ax)) (Ub d (ctr d + n)) n) = Mt d + Kt d := by
    rw [unit_congr fun n hn => by rw [(Ub_sphere hd hn).2, sph_add]]
    exact unitInt_add (sph_wav_cont _ _) (c1 _)
  have e3 : unitInt (fun n => sph (sig (n + (-d) • ax)) (Ub d n) n) = Kt (-d) + Mt (-d) := by
    rw [unit_congr fun n hn => by rw [(Ub_sphere hd hn).1, sph_add]]
    exact unitInt_add (c1 _) (sph_wav_cont _ _)
  have e4 : unitInt (fun n => sph (sig n) (Ub d (ctr d + n)) n) = Jt d + S0 := by
    rw [unit_congr fun n hn => by rw [(Ub_sphere hd hn).2, sph_add]]
    exact unitInt_add (c0 _) c00
  refine h.trans ?_
  change -unitInt (fun n => sph (sig n) (Ub d n) n) - unitInt (fun n => sph (sig (n + d • ax)) (Ub d (ctr d + n)) n)
      - unitInt (fun n => sph (sig (n + (-d) • ax)) (Ub d n) n)
      - unitInt (fun n => sph (sig n) (Ub d (ctr d + n)) n) = _
  rw [e1, e2, e3, e4]
  ring

theorem corr_work {d : ℝ} (hd : 8 ≤ d) :
    ∫ x in Om (ctr d), bil (grad (Wd d) x) (grad (Uh d) x) =
      (Jt d + Jt (-d)) + (Mt d + Mt (-d)) := by
  have h := wave_work hd (Ah_smooth d) fun x hx => (Uh_outside hd hx).1
  have hneg (f : E3 → ℝ) : unitInt (fun n => -f n) = -unitInt f := integral_neg _
  have e1 : unitInt (fun n => sph (sig n) (Uh d n) n) = -Jt (-d) := by
    rw [unit_congr fun n hn => by rw [(Uh_sphere hd hn).1, sph_neg]]; exact hneg _
  have e2 : unitInt (fun n => sph (sig (n + d • ax)) (Uh d (ctr d + n)) n) = -Mt d := by
    rw [unit_congr fun n hn => by rw [(Uh_sphere hd hn).2, sph_neg]]; exact hneg _
  have e3 : unitInt (fun n => sph (sig (n + (-d) • ax)) (Uh d n) n) = -Mt (-d) := by
    rw [unit_congr fun n hn => by rw [(Uh_sphere hd hn).1, sph_neg]]; exact hneg _
  have e4 : unitInt (fun n => sph (sig n) (Uh d (ctr d + n)) n) = -Jt d := by
    rw [unit_congr fun n hn => by rw [(Uh_sphere hd hn).2, sph_neg]]; exact hneg _
  refine h.trans ?_
  change -unitInt (fun n => sph (sig n) (Uh d n) n) - unitInt (fun n => sph (sig (n + d • ax)) (Uh d (ctr d + n)) n)
      - unitInt (fun n => sph (sig (n + (-d) • ax)) (Uh d n) n)
      - unitInt (fun n => sph (sig n) (Uh d (ctr d + n)) n) = _
  rw [e1, e2, e3, e4]
  ring

end Stresslet

end SuspensionViscosity
