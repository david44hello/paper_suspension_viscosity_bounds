-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.LensRadial

/-!
# Theorem 2 (iii): narrow gaps, with and without slip
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace HockingAux

private def base (a h s : ℝ) : ℝ := h + s ^ 2 / a

private def kernel (a h B s : ℝ) : ℝ :=
  s ^ 3 / (base a h s ^ 2 * (base a h s + B))

private def tail (a h B s : ℝ) : ℝ :=
  a ^ 2 / (2 * B) *
    ((1 + h / B) * Real.log (1 + B / base a h s) - h / base a h s)

private def leading (a h B : ℝ) : ℝ :=
  a ^ 2 / (2 * B) * ((1 + h / B) * Real.log (1 + B / h) - 1)

private lemma ahm_pos (g : Gap) : 0 < g.ahm := by
  have hi := g.ai_pos
  have hj := g.aj_pos
  unfold Gap.ahm
  positivity

private lemma base_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (s : ℝ) :
    0 < base a h s := by
  unfold base
  positivity

private lemma tail_zero {a h B : ℝ} (hh : 0 < h) :
    tail a h B 0 = leading a h B := by
  simp [tail, leading, base, div_self hh.ne']

private lemma log_lower {x : ℝ} (hx : 0 < x) :
    x / (1 + x) < Real.log (1 + x) := by
  have hp : 0 < 1 + x := by linarith
  have hn : (1 + x)⁻¹ ≠ 1 := by
    intro he
    have he' : (1 + x)⁻¹ * (1 + x) = 1 := inv_mul_cancel₀ hp.ne'
    rw [he, one_mul] at he'
    linarith
  have hl := Real.log_lt_sub_one_of_pos (inv_pos.mpr hp) hn
  rw [Real.log_inv] at hl
  have he : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp
    <;> ring
  rw [he]
  linarith

private lemma log_factor_pos {x : ℝ} (hx : 0 < x) :
    0 < (1 + 1 / x) * Real.log (1 + x) - 1 := by
  have hp : 0 < 1 + 1 / x := by positivity
  have hl := mul_lt_mul_of_pos_left (log_lower hx) hp
  have he : (1 + 1 / x) * (x / (1 + x)) = 1 := by
    have : 0 < 1 + x := by positivity
    field_simp
    <;> ring
  linarith

private lemma leading_pos {a h B : ℝ} (ha : 0 < a) (hh : 0 < h) (hB : 0 < B) :
    0 < leading a h B := by
  have hl := log_factor_pos (div_pos hB hh)
  have he : 1 / (B / h) = h / B := by
    field_simp
  rw [he] at hl
  unfold leading
  exact mul_pos (by positivity) hl

private lemma tail_nonneg {a h B : ℝ} (ha : 0 < a) (hh : 0 < h) (hB : 0 < B)
    (s : ℝ) : 0 ≤ tail a h B s := by
  let p := base a h s
  have hp : 0 < p := base_pos ha hh s
  have hph : h ≤ p := by
    dsimp [p, base]
    exact le_add_of_nonneg_right (by positivity)
  have hl := (log_lower (div_pos hB hp)).le
  have hq : 0 < 1 + h / B := by positivity
  have hm := mul_le_mul_of_nonneg_left hl hq.le
  have he : (1 + h / B) * (B / p / (1 + B / p)) =
      (B + h) / (p + B) := by
    have hpb : 0 < p + B := by positivity
    have hbp : 0 < 1 + B / p := by positivity
    field_simp
    <;> ring
  rw [he] at hm
  have hle : h / p ≤ (B + h) / (p + B) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hph hB.le]
  unfold tail
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr (hle.trans hm)

private lemma tail_upper {a h B R : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 < B) (hR : 0 < R) :
    tail a h B R ≤ a ^ 3 / (2 * R ^ 2) := by
  let p := base a h R
  have hp : 0 < p := base_pos ha hh R
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + B / p by positivity)
  have hl' : Real.log (1 + B / p) ≤ B / p := by linarith
  have hq : 0 < 1 + h / B := by positivity
  have hm := mul_le_mul_of_nonneg_left hl' hq.le
  have hpa : R ^ 2 ≤ a * p := by
    dsimp [p, base]
    have he : a * (h + R ^ 2 / a) = a * h + R ^ 2 := by
      field_simp
      <;> ring
    rw [he]
    nlinarith
  calc
    tail a h B R ≤
        a ^ 2 / (2 * B) * ((1 + h / B) * (B / p) - h / p) := by
          unfold tail
          exact mul_le_mul_of_nonneg_left
            (sub_le_sub hm le_rfl) (by positivity)
    _ = a ^ 2 / (2 * p) := by
          field_simp
          <;> ring
    _ ≤ a ^ 3 / (2 * R ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hpa (sq_nonneg a)]

private lemma base_deriv {a h : ℝ} (s : ℝ) :
    HasDerivAt (base a h) (2 * s / a) s := by
  unfold base
  convert (((hasDerivAt_id' s).pow 2).div_const a).const_add h using 1
  <;> norm_num
  <;> ring

set_option maxHeartbeats 800000 in
private lemma tail_deriv {a h B : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 < B) (s : ℝ) :
    HasDerivAt (tail a h B) (-kernel a h B s) s := by
  have hp := base_pos ha hh s
  have hpb : 0 < base a h s + B := by positivity
  have hlog : 0 < 1 + B / base a h s := by positivity
  have hd := base_deriv (a := a) (h := h) s
  have hdB := (hasDerivAt_const s B).div hd hp.ne'
  have hdh := (hasDerivAt_const s h).div hd hp.ne'
  have hdl := (hdB.const_add 1).log hlog.ne'
  have hd' := ((hdl.const_mul (1 + h / B)).sub hdh).const_mul (a ^ 2 / (2 * B))
  unfold tail kernel
  convert hd' using 1
  have he : s ^ 3 = s * (a * base a h s - a * h) := by
    unfold base
    field_simp
    <;> ring
  have hj : 1 + B / base a h s = (base a h s + B) / base a h s := by
    field_simp
    <;> ring
  simp only [Pi.div_apply, zero_mul, zero_sub]
  rw [hj, he]
  field_simp
  <;> ring

private lemma kernel_continuous {a h B : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 < B) : Continuous (kernel a h B) := by
  have hp : Continuous (base a h) := by
    unfold base
    fun_prop
  unfold kernel
  exact (continuous_id.pow 3).div
    ((hp.pow 2).mul (hp.add continuous_const)) (fun s => by
      have := base_pos ha hh s
      positivity)

private lemma kernel_integral {a h B : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 < B) (R : ℝ) :
    (∫ s in (0 : ℝ)..R, kernel a h B s) = leading a h B - tail a h B R := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun x => -tail a h B x) (kernel a h B s) s := by
    intro s _
    have hn := (tail_deriv ha hh hB s).neg
    rw [neg_neg] at hn
    exact hn
  have hi : IntervalIntegrable (kernel a h B) volume 0 R :=
    (kernel_continuous ha hh hB).intervalIntegrable 0 R
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  change (∫ s in (0 : ℝ)..R, kernel a h B s) =
    -tail a h B R - -tail a h B 0 at he
  rw [tail_zero hh] at he
  rw [he]
  ring

private lemma cutoff_continuous (X : Cutoff) :
    ContinuousOn X.chi (Icc (0 : ℝ) 1) := by
  intro s hs
  exact (X.h1 s hs).continuousWithinAt

private lemma cutoff_deriv_continuous (X : Cutoff) :
    ContinuousOn X.dchi (Icc (0 : ℝ) 1) := by
  intro s hs
  exact (X.h2 s hs).continuousWithinAt

private lemma cutoff_bounds (X : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |X.chi x| ≤ K ∧ |X.dchi x| ≤ K ∧ |X.chi x - 1| ≤ K * x := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cutoff_continuous X)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cutoff_deriv_continuous X)
  let K := |A| + |D| + 1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hAK : A ≤ K := by
    dsimp [K]
    linarith [le_abs_self A, abs_nonneg D]
  have hDK : D ≤ K := by
    dsimp [K]
    linarith [le_abs_self D, abs_nonneg A]
  refine ⟨K, hK, ?_⟩
  intro x hx
  have ha := (hA x hx).trans hAK
  have hd := (hD x hx).trans hDK
  rw [Real.norm_eq_abs] at ha hd
  refine ⟨ha, hd, ?_⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    X.h1 (fun y hy => (hD y hy).trans hDK) hx hz
  rw [abs_sub_comm]
  simpa [Real.norm_eq_abs, X.zero, abs_of_nonneg hx.1] using hm

private lemma scaled_mem (g : Gap) {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    s / g.R ∈ Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg hs.1 g.R_pos.le, (div_le_one g.R_pos).mpr hs.2⟩

private lemma width_pos (g : Gap) (q : g.Profile) {s : ℝ}
    (hs : s ∈ Icc 0 g.R) : 0 < g.H s := by
  obtain ⟨hl, hu⟩ := q.inside s hs
  unfold Gap.H
  linarith

private def slopeI (g : Gap) (s : ℝ) : ℝ :=
  1 / Real.sqrt (g.ai ^ 2 - s ^ 2)

private def slopeJ (g : Gap) (s : ℝ) : ℝ :=
  1 / Real.sqrt (g.aj ^ 2 - s ^ 2)

private def lapFactor (g : Gap) (X : Cutoff) (B s : ℝ) : ℝ :=
  -(2 * X.chi (s / g.R) + (s / g.R) * X.dchi (s / g.R)) +
    s ^ 2 / g.H s * X.chi (s / g.R) * (2 + g.H s / (g.H s + B)) *
      (slopeI g s + slopeJ g s)

private def shiftFactor (g : Gap) (X : Cutoff) (s : ℝ) : ℝ :=
  -(s ^ 2 / g.H s * X.chi (s / g.R) * ((slopeJ g s - slopeI g s) / 2))

private def excessFactor (l z y : ℝ) : ℝ := -(y ^ 2 / 2 * l) + y * z

private def moment (l z : ℝ) : ℝ := l ^ 2 / 320 + z ^ 2 / 12

private def gapKernel (g : Gap) (B s : ℝ) : ℝ :=
  s ^ 3 / (g.H s ^ 2 * (g.H s + B))

private def forceDensity (g : Gap) (X : Cutoff) (B s : ℝ) : ℝ :=
  gapKernel g B s * X.chi (s / g.R)

private def bulkDensity (g : Gap) (X : Cutoff) (B s : ℝ) : ℝ :=
  gapKernel g B s * (g.H s / (g.H s + B)) * X.chi (s / g.R) ^ 2 +
    4 * s * g.H s / (g.H s + B) ^ 2 *
      moment (lapFactor g X B s) (shiftFactor g X s)

private def capFactor (a s H c e : ℝ) : ℝ :=
  2 * (a / Real.sqrt (a ^ 2 - s ^ 2)) *
    (H / a * Real.sqrt (1 - (s / a) ^ 2) * e -
      c / 2 * (1 - 2 * (s / a) ^ 2)) ^ 2

private def capDensity (g : Gap) (X : Cutoff) (B a y s : ℝ) : ℝ :=
  gapKernel g B s / (g.H s + B) *
    capFactor a s (g.H s) (X.chi (s / g.R))
      (excessFactor (lapFactor g X B s) (shiftFactor g X s) y)

private def complianceDensity (g : Gap) (X : Cutoff) (B s : ℝ) : ℝ :=
  bulkDensity g X B s +
    B * capDensity g X B g.ai (-1 / 2) s +
    B * capDensity g X B g.aj (1 / 2) s

private lemma force_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B C : ℝ}
    (hq : ∀ s ∈ Icc 0 g.R,
      q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + B))) :
    q.force = Real.pi * C * ∫ s in (0 : ℝ)..g.R, forceDensity g X B s := by
  rw [q.force_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le g.R_pos.le] at hs
  dsimp only
  rw [hq s hs]
  unfold forceDensity gapKernel
  ring

private lemma mid_endpoints (g : Gap) (q : g.Profile) {s : ℝ}
    (hz : q.zm s = g.zmid s) :
    -g.zi s - q.zm s = -(g.H s) / 2 ∧
      g.zj s - q.zm s = g.H s / 2 := by
  rw [hz]
  unfold Gap.zmid Gap.H
  constructor <;> ring

private lemma shift_deriv (g : Gap) (q : g.Profile) {s : ℝ}
    (hs : s ∈ Icc 0 g.R)
    (hz : ∀ t ∈ Icc 0 g.R, q.zm t = g.zmid t)
    (hd : HasDerivAt g.zmid
      ((s / Real.sqrt (g.aj ^ 2 - s ^ 2) -
        s / Real.sqrt (g.ai ^ 2 - s ^ 2)) / 2) s) :
    q.dzm s = s * ((slopeJ g s - slopeI g s) / 2) := by
  have hq := q.hzm s hs
  have hm : HasDerivWithinAt q.zm
      ((s / Real.sqrt (g.aj ^ 2 - s ^ 2) -
        s / Real.sqrt (g.ai ^ 2 - s ^ 2)) / 2) (Icc 0 g.R) s :=
    hd.hasDerivWithinAt.congr hz (hz s hs)
  have hu := uniqueDiffOn_Icc g.R_pos s hs
  have he := (hq.derivWithin hu).symm.trans (hm.derivWithin hu)
  rw [he]
  unfold slopeI slopeJ
  ring

set_option maxHeartbeats 1200000 in
private lemma lap_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B C s : ℝ} (hB : 0 < B) (hs : s ∈ Icc 0 g.R)
    (hq : ∀ t ∈ Icc 0 g.R,
      q.dP t = -(C * t * X.chi (t / g.R)) / (g.H t ^ 2 * (g.H t + B)))
    (hd : HasDerivAt g.H
      (s / Real.sqrt (g.ai ^ 2 - s ^ 2) +
        s / Real.sqrt (g.aj ^ 2 - s ^ 2)) s) :
    q.lap s = C * lapFactor g X B s / (g.H s ^ 2 * (g.H s + B)) := by
  have hp := width_pos g q hs
  have hR := g.R_pos
  have ht : 0 < g.H s + B := by positivity
  have hden : g.H s ^ 2 * (g.H s + B) ≠ 0 := by positivity
  have hx : HasDerivWithinAt (fun t => X.chi (t / g.R))
      (X.dchi (s / g.R) * (1 / g.R)) (Icc 0 g.R) s := by
    exact (X.h1 _ (scaled_mem g hs)).comp s
      ((hasDerivAt_id' s).div_const g.R).hasDerivWithinAt
      (fun t ht => scaled_mem g ht)
  have hd' : HasDerivAt g.H (s * (slopeI g s + slopeJ g s)) s := by
    convert hd using 1
    unfold slopeI slopeJ
    ring
  have hH := hd'.hasDerivWithinAt (s := Icc 0 g.R)
  have hnum :=
    ((((hasDerivAt_id' s).hasDerivWithinAt (s := Icc 0 g.R)).const_mul C).mul hx).neg
  have hden' := (hH.pow 2).mul (hH.add_const B)
  have hquot := hnum.div hden' hden
  have hmatched : HasDerivWithinAt q.dP _ (Icc 0 g.R) s :=
    hquot.congr hq (hq s hs)
  have hu := uniqueDiffOn_Icc g.R_pos s hs
  have he := ((q.hdP s hs).derivWithin hu).symm.trans (hmatched.derivWithin hu)
  norm_num [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply] at he
  unfold Gap.Profile.lap
  split_ifs with hs0
  · subst s
    rw [he]
    simp [lapFactor]
    <;> field_simp
    <;> ring
  · rw [he, hq s hs]
    unfold lapFactor
    field_simp
    <;> ring

private lemma excess_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B C s : ℝ} (hB : 0 < B) (hs : s ∈ Icc 0 g.R)
    (hp : q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + B)))
    (hl : q.lap s = C * lapFactor g X B s / (g.H s ^ 2 * (g.H s + B)))
    (hz : q.dzm s = s * ((slopeJ g s - slopeI g s) / 2))
    (y : ℝ) :
    q.excess s (g.H s * y) =
      C / (g.H s + B) *
        excessFactor (lapFactor g X B s) (shiftFactor g X s) y := by
  have hh := width_pos g q hs
  have ht : 0 < g.H s + B := by positivity
  unfold Gap.Profile.excess
  rw [hp, hl, hz]
  unfold excessFactor shiftFactor
  field_simp
  <;> ring

private lemma polynomial_integral (H p l z : ℝ) :
    (∫ t in (-H / 2)..(H / 2),
      (2 * t ^ 2 * p ^ 2 + 2 / 3 * (-(t ^ 2 / 2 * l) + t * z) ^ 2)) =
      H ^ 3 / 6 * p ^ 2 + H ^ 5 / 480 * l ^ 2 + H ^ 3 / 18 * z ^ 2 := by
  let F : ℝ → ℝ := fun t =>
    t ^ 3 * (2 / 3 * p ^ 2 + 2 / 9 * z ^ 2) -
      t ^ 4 * (l * z / 6) + t ^ 5 * (l ^ 2 / 30)
  have hd : ∀ t ∈ uIcc (-H / 2) (H / 2),
      HasDerivAt F
        (2 * t ^ 2 * p ^ 2 + 2 / 3 * (-(t ^ 2 / 2 * l) + t * z) ^ 2) t := by
    intro t _
    have ht := hasDerivAt_id' t
    have h := ((((ht.pow 3).mul_const (2 / 3 * p ^ 2 + 2 / 9 * z ^ 2)).sub
      ((ht.pow 4).mul_const (l * z / 6))).add ((ht.pow 5).mul_const (l ^ 2 / 30)))
    unfold F
    convert h using 1
    <;> norm_num
    <;> ring
  have hc : Continuous (fun t : ℝ =>
      2 * t ^ 2 * p ^ 2 + 2 / 3 * (-(t ^ 2 / 2 * l) + t * z) ^ 2) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  unfold F
  ring

set_option maxHeartbeats 800000 in
private lemma bulk_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B C s : ℝ} (hB : 0 < B) (hs : s ∈ Icc 0 g.R)
    (hp : q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + B)))
    (hl : q.lap s = C * lapFactor g X B s / (g.H s ^ 2 * (g.H s + B)))
    (hz : q.dzm s = s * ((slopeJ g s - slopeI g s) / 2))
    (hm : q.zm s = g.zmid s) :
    (2 * Real.pi * s *
      ∫ t in (-g.zi s - q.zm s)..(g.zj s - q.zm s),
        (2 * t ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s t ^ 2)) =
      Real.pi * C ^ 2 / 3 * bulkDensity g X B s := by
  obtain ⟨hi, hj⟩ := mid_endpoints g q hm
  rw [hi, hj]
  have he : ∀ t : ℝ, q.excess s t =
      -(t ^ 2 / 2 * q.lap s) + t * (q.dzm s * q.dP s) := by
    intro t
    unfold Gap.Profile.excess
    ring
  simp_rw [he]
  rw [polynomial_integral, hl, hz, hp]
  have hh := width_pos g q hs
  have ht : 0 < g.H s + B := by positivity
  unfold bulkDensity gapKernel moment shiftFactor
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
private lemma cap_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B C s : ℝ} (hB : 0 < B) (hs : s ∈ Icc 0 g.R)
    (hp : q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + B)))
    (hl : q.lap s = C * lapFactor g X B s / (g.H s ^ 2 * (g.H s + B)))
    (hz : q.dzm s = s * ((slopeJ g s - slopeI g s) / 2))
    (a y σ : ℝ) (hy : σ * y = 1 / 2) :
    2 * Real.pi * s * (a / Real.sqrt (a ^ 2 - s ^ 2)) *
      q.capTraction σ a s (g.H s * y) ^ 2 =
      Real.pi * C ^ 2 * capDensity g X B a y s := by
  have hh := width_pos g q hs
  have ht : 0 < g.H s + B := by positivity
  have he := excess_formula g q X hB hs hp hl hz y
  have ht' : q.capTraction σ a s (g.H s * y) =
      C * s / (g.H s * (g.H s + B)) *
        (g.H s / a * Real.sqrt (1 - (s / a) ^ 2) *
          excessFactor (lapFactor g X B s) (shiftFactor g X s) y -
          X.chi (s / g.R) / 2 * (1 - 2 * (s / a) ^ 2)) := by
    unfold Gap.Profile.capTraction
    rw [he, hp]
    have he' : σ * (g.H s * y) = g.H s / 2 := by
      linear_combination g.H s * hy
    rw [he']
    by_cases ha : a = 0
    · subst a
      simp only [div_zero, zero_mul, mul_zero, sub_zero, zero_pow,
        OfNat.ofNat_ne_zero, not_false_eq_true, mul_one, zero_sub]
      field_simp
      <;> ring
    · field_simp
      <;> ring
  rw [ht']
  unfold capDensity capFactor gapKernel
  generalize a / Real.sqrt (a ^ 2 - s ^ 2) = w
  generalize g.H s / a * Real.sqrt (1 - (s / a) ^ 2) *
    excessFactor (lapFactor g X B s) (shiftFactor g X s) y -
    X.chi (s / g.R) / 2 * (1 - 2 * (s / a) ^ 2) = v
  field_simp
  <;> ring

private lemma sqrt_radius_pos {a s : ℝ} (hs : 0 ≤ s) (ha : s < a) :
    0 < Real.sqrt (a ^ 2 - s ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith

private lemma density_continuity (g : Gap) (q : g.Profile) (X : Cutoff)
    {B : ℝ} (hB : 0 < B) :
    ContinuousOn (forceDensity g X B) (Icc 0 g.R) ∧
    ContinuousOn (bulkDensity g X B) (Icc 0 g.R) ∧
    ContinuousOn (capDensity g X B g.ai (-1 / 2)) (Icc 0 g.R) ∧
    ContinuousOn (capDensity g X B g.aj (1 / 2)) (Icc 0 g.R) := by
  have hR := g.R_pos
  have hi := g.ai_pos
  have hj := g.aj_pos
  have hH : Continuous g.H := by
    unfold Gap.H Gap.zi Gap.zj
    fun_prop
  have hscale : ContinuousOn (fun s : ℝ => s / g.R) (Icc 0 g.R) :=
    (continuous_id.div_const g.R).continuousOn
  have hc : ContinuousOn (fun s => X.chi (s / g.R)) (Icc 0 g.R) :=
    (cutoff_continuous X).comp hscale (fun _ hs => scaled_mem g hs)
  have hd : ContinuousOn (fun s => X.dchi (s / g.R)) (Icc 0 g.R) :=
    (cutoff_deriv_continuous X).comp hscale (fun _ hs => scaled_mem g hs)
  have hhn : ∀ s ∈ Icc 0 g.R, g.H s ≠ 0 :=
    fun _ hs => (width_pos g q hs).ne'
  have htn : ∀ s ∈ Icc 0 g.R, g.H s + B ≠ 0 := by
    intro s hs
    exact (add_pos (width_pos g q hs) hB).ne'
  have hin : ∀ s ∈ Icc 0 g.R, Real.sqrt (g.ai ^ 2 - s ^ 2) ≠ 0 := by
    intro s hs
    exact (sqrt_radius_pos hs.1 (hs.2.trans_lt g.R_lt_ai)).ne'
  have hjn : ∀ s ∈ Icc 0 g.R, Real.sqrt (g.aj ^ 2 - s ^ 2) ≠ 0 := by
    intro s hs
    exact (sqrt_radius_pos hs.1 (hs.2.trans_lt g.R_lt_aj)).ne'
  have hsi : ContinuousOn (slopeI g) (Icc 0 g.R) := by
    unfold slopeI
    exact continuousOn_const.div (by fun_prop) hin
  have hsj : ContinuousOn (slopeJ g) (Icc 0 g.R) := by
    unfold slopeJ
    exact continuousOn_const.div (by fun_prop) hjn
  have ht : ContinuousOn (fun s => g.H s + B) (Icc 0 g.R) :=
    hH.continuousOn.add continuousOn_const
  have hr : ContinuousOn (fun s => s ^ 2 / g.H s) (Icc 0 g.R) :=
    (continuousOn_id.pow 2).div hH.continuousOn hhn
  have hu : ContinuousOn (fun s => g.H s / (g.H s + B)) (Icc 0 g.R) :=
    hH.continuousOn.div ht htn
  have hk : ContinuousOn (gapKernel g B) (Icc 0 g.R) := by
    unfold gapKernel
    exact (continuousOn_id.pow 3).div ((hH.continuousOn.pow 2).mul ht)
      (fun s hs => mul_ne_zero (pow_ne_zero _ (hhn s hs)) (htn s hs))
  have hl : ContinuousOn (lapFactor g X B) (Icc 0 g.R) := by
    unfold lapFactor
    exact ((continuousOn_const.mul hc).add (hscale.mul hd)).neg.add
      (((hr.mul hc).mul (continuousOn_const.add hu)).mul (hsi.add hsj))
  have hz : ContinuousOn (shiftFactor g X) (Icc 0 g.R) := by
    unfold shiftFactor
    exact ((hr.mul hc).mul ((hsj.sub hsi).div_const 2)).neg
  have hmoment : ContinuousOn
      (fun s => moment (lapFactor g X B s) (shiftFactor g X s)) (Icc 0 g.R) := by
    unfold moment
    exact ((hl.pow 2).div_const 320).add ((hz.pow 2).div_const 12)
  have hb : ContinuousOn (bulkDensity g X B) (Icc 0 g.R) := by
    unfold bulkDensity
    refine ((hk.mul hu).mul (hc.pow 2)).add (ContinuousOn.mul ?_ hmoment)
    exact ((continuousOn_const.mul continuousOn_id).mul hH.continuousOn).div
      (ht.pow 2) (fun s hs => pow_ne_zero _ (htn s hs))
  have hcap : ∀ (a y : ℝ), 0 < a →
      (∀ s ∈ Icc 0 g.R, Real.sqrt (a ^ 2 - s ^ 2) ≠ 0) →
      ContinuousOn (capDensity g X B a y) (Icc 0 g.R) := by
    intro a y ha hn
    have he : ContinuousOn (fun s =>
        excessFactor (lapFactor g X B s) (shiftFactor g X s) y) (Icc 0 g.R) := by
      unfold excessFactor
      exact (continuousOn_const.mul hl).neg.add (continuousOn_const.mul hz)
    have hw : ContinuousOn (fun s => a / Real.sqrt (a ^ 2 - s ^ 2)) (Icc 0 g.R) :=
      continuousOn_const.div (by fun_prop) hn
    have hv : ContinuousOn (fun s : ℝ => Real.sqrt (1 - (s / a) ^ 2)) (Icc 0 g.R) := by
      fun_prop
    have hv' : ContinuousOn (fun s : ℝ => 1 - 2 * (s / a) ^ 2) (Icc 0 g.R) := by
      fun_prop
    unfold capDensity capFactor
    exact (hk.div ht htn).mul ((continuousOn_const.mul hw).mul
      (((((hH.continuousOn.div_const a).mul hv).mul he).sub
        ((hc.div_const 2).mul hv')).pow 2))
  exact ⟨hk.mul hc, hb, hcap _ _ hi hin, hcap _ _ hj hjn⟩

private lemma interval_int {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Icc 0 R)) : IntervalIntegrable f volume 0 R := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le hR.le]

private lemma compliance_continuous (g : Gap) (q : g.Profile) (X : Cutoff)
    {B : ℝ} (hB : 0 < B) :
    ContinuousOn (complianceDensity g X B) (Icc 0 g.R) := by
  obtain ⟨_, hb, hi, hj⟩ := density_continuity g q X hB
  unfold complianceDensity
  exact (hb.add (continuousOn_const.mul hi)).add (continuousOn_const.mul hj)

set_option maxHeartbeats 1000000 in
private lemma compliance_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B C μ : ℝ} (hμ : 0 < μ) (hB : 0 < B)
    (hq : ∀ s ∈ Icc 0 g.R,
      q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + B)) ∧
      q.zm s = g.zmid s)
    (hd : ∀ s ∈ Icc 0 g.R,
      HasDerivAt g.H
        (s / Real.sqrt (g.ai ^ 2 - s ^ 2) +
          s / Real.sqrt (g.aj ^ 2 - s ^ 2)) s ∧
      HasDerivAt g.zmid
        ((s / Real.sqrt (g.aj ^ 2 - s ^ 2) -
          s / Real.sqrt (g.ai ^ 2 - s ^ 2)) / 2) s) :
    q.compliance μ (B / 6) (B / 6) =
      Real.pi * C ^ 2 / (6 * μ) *
        ∫ s in (0 : ℝ)..g.R, complianceDensity g X B s := by
  have hp := fun s hs => (hq s hs).1
  have hm := fun s hs => (hq s hs).2
  have hl := fun s hs => lap_formula g q X hB hs hp (hd s hs).1
  have hz := fun s hs => shift_deriv g q hs hm (hd s hs).2
  have hbulk :
      (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
        ∫ t in (-g.zi s - q.zm s)..(g.zj s - q.zm s),
          (2 * t ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s t ^ 2)) =
      Real.pi * C ^ 2 / 3 * ∫ s in (0 : ℝ)..g.R, bulkDensity g X B s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le g.R_pos.le] at hs
    exact bulk_formula g q X hB hs (hp s hs) (hl s hs) (hz s hs) (hm s hs)
  have hci :
      (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
        (g.ai / Real.sqrt (g.ai ^ 2 - s ^ 2)) *
        q.capTraction (-1) g.ai s (-g.zi s - q.zm s) ^ 2) =
      Real.pi * C ^ 2 * ∫ s in (0 : ℝ)..g.R, capDensity g X B g.ai (-1 / 2) s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le g.R_pos.le] at hs
    have he : -g.zi s - q.zm s = g.H s * (-1 / 2) := by
      rw [(mid_endpoints g q (hm s hs)).1]
      ring
    dsimp only
    rw [he]
    exact cap_formula g q X hB hs (hp s hs) (hl s hs) (hz s hs)
      g.ai (-1 / 2) (-1) (by norm_num)
  have hcj :
      (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
        (g.aj / Real.sqrt (g.aj ^ 2 - s ^ 2)) *
        q.capTraction 1 g.aj s (g.zj s - q.zm s) ^ 2) =
      Real.pi * C ^ 2 * ∫ s in (0 : ℝ)..g.R, capDensity g X B g.aj (1 / 2) s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le g.R_pos.le] at hs
    have he : g.zj s - q.zm s = g.H s * (1 / 2) := by
      rw [(mid_endpoints g q (hm s hs)).2]
      ring
    dsimp only
    rw [he]
    exact cap_formula g q X hB hs (hp s hs) (hl s hs) (hz s hs)
      g.aj (1 / 2) 1 (by norm_num)
  obtain ⟨_, hb, hi, hj⟩ := density_continuity g q X hB
  have ib := interval_int g.R_pos hb
  have ii : IntervalIntegrable
      (fun s => B * capDensity g X B g.ai (-1 / 2) s) volume 0 g.R :=
    interval_int g.R_pos (continuousOn_const.mul hi)
  have ij : IntervalIntegrable
      (fun s => B * capDensity g X B g.aj (1 / 2) s) volume 0 g.R :=
    interval_int g.R_pos (continuousOn_const.mul hj)
  have ibi : IntervalIntegrable
      (fun s => bulkDensity g X B s + B * capDensity g X B g.ai (-1 / 2) s)
      volume 0 g.R := ib.add ii
  rw [q.compliance_radial hμ (by positivity) (by positivity), hbulk, hci, hcj]
  unfold complianceDensity
  rw [intervalIntegral.integral_add ibi ij,
    intervalIntegral.integral_add ib ii,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  field_simp
  <;> ring

private lemma resistance_formula (g : Gap) (q : g.Profile) (X : Cutoff)
    {B μ : ℝ} (hμ : 0 < μ) (hB : 0 < B)
    (hq : q.IsHocking X (B / 6))
    (hd : ∀ s ∈ Icc 0 g.R,
      HasDerivAt g.H
        (s / Real.sqrt (g.ai ^ 2 - s ^ 2) +
          s / Real.sqrt (g.aj ^ 2 - s ^ 2)) s ∧
      HasDerivAt g.zmid
        ((s / Real.sqrt (g.aj ^ 2 - s ^ 2) -
          s / Real.sqrt (g.ai ^ 2 - s ^ 2)) / 2) s) :
    q.resistance μ (B / 6) (B / 6) =
      6 * Real.pi * μ *
        ((∫ s in (0 : ℝ)..g.R, forceDensity g X B s) ^ 2 /
          (∫ s in (0 : ℝ)..g.R, complianceDensity g X B s)) := by
  obtain ⟨C, hC, hq⟩ := hq
  have hq' : ∀ s ∈ Icc 0 g.R,
      q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + B)) ∧
      q.zm s = g.zmid s := by
    intro s hs
    simpa only [show 6 * (B / 6) = B by ring] using hq s hs
  have hf := force_formula g q X (fun s hs => (hq' s hs).1)
  have hc := compliance_formula g q X hμ hB hq' hd
  unfold Gap.Profile.resistance
  rw [hf, hc]
  have hπ := Real.pi_pos
  generalize (∫ s in (0 : ℝ)..g.R, forceDensity g X B s) = f
  generalize (∫ s in (0 : ℝ)..g.R, complianceDensity g X B s) = d
  by_cases h : d = 0
  · simp [h]
  · field_simp
    <;> ring

/- Uniform bounds for scalar functions on an arbitrary index set. -/

private def UniformBound {ι : Type*} (f : ι → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i, |f i| ≤ K

namespace UniformBound

variable {ι : Type*} {f g : ι → ℝ}

private lemma const (c : ℝ) : UniformBound (fun _ : ι => c) := by
  exact ⟨|c| + 1, by positivity, fun _ => by linarith⟩

private lemma add (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun i => f i + g i) := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  exact ⟨A + B, by positivity, fun i =>
    (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

private lemma neg (hf : UniformBound f) : UniformBound (fun i => -f i) := by
  obtain ⟨A, hA, ha⟩ := hf
  exact ⟨A, hA, fun i => by simpa using ha i⟩

private lemma sub (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma mul (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun i => f i * g i) := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  refine ⟨A * B, by positivity, fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hA.le

private lemma sq (hf : UniformBound f) : UniformBound (fun i => f i ^ 2) := by
  simpa only [pow_two] using hf.mul hf

private lemma div_const (hf : UniformBound f) (c : ℝ) :
    UniformBound (fun i => f i / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

private lemma congr (hf : UniformBound f) (he : ∀ i, f i = g i) :
    UniformBound g := by
  rwa [← funext he]

private lemma dominated (hg : UniformBound g) (he : ∀ i, |f i| ≤ |g i|) :
    UniformBound f := by
  obtain ⟨K, hK, hk⟩ := hg
  exact ⟨K, hK, fun i => (he i).trans (hk i)⟩

private lemma of_interval {A : ℝ} (hA : 0 < A)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ A) : UniformBound f := by
  exact ⟨A, hA, fun i => by rw [abs_of_nonneg (h i).1]; exact (h i).2⟩

private lemma compact {u : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hf : ∀ i, f i ∈ Icc a b) :
    UniformBound (fun i => u (f i)) := by
  obtain ⟨K, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨|K| + 1, by positivity, fun i => ?_⟩
  have h := hk _ (hf i)
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self K]

end UniformBound

private def RelativeBound {ι : Type*} (w f : ι → ℝ) : Prop :=
  UniformBound f ∧ UniformBound (fun i => w i * (f i - 1))

private lemma relative_mul {ι : Type*} {w f g : ι → ℝ}
    (hf : RelativeBound w f) (hg : RelativeBound w g) :
    RelativeBound w (fun i => f i * g i) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  exact ((hf.2.mul hg.1).add hg.2).congr (fun i => by ring)

private lemma relative_width {ι : Type*} {R s p H : ι → ℝ}
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hR : UniformBound R) (hs : UniformBound s)
    (hr : ∀ i, 0 < R i) (hs' : ∀ i, 0 < s i)
    (hp : ∀ i, 0 < p i) (hlo : ∀ i, p i ≤ H i)
    (hup : ∀ i, H i ≤ p i + A * s i ^ 4)
    (ht : ∀ i, s i ^ 2 ≤ a * p i) :
    RelativeBound (fun i => R i / s i) (fun i => p i / H i) := by
  have hh : ∀ i, 0 < H i := fun i => (hp i).trans_le (hlo i)
  constructor
  · apply UniformBound.of_interval zero_lt_one
    intro i
    exact ⟨(div_pos (hp i) (hh i)).le, (div_le_one (hh i)).mpr (hlo i)⟩
  · apply (((hR.mul hs).mul (UniformBound.const A)).mul
      (UniformBound.const a)).dominated
    intro i
    have hri := hr i
    have hsi := hs' i
    have hhi := hh i
    have hpi := hp i
    have ht' : s i ^ 2 / H i ≤ a := by
      rw [div_le_iff₀ hhi]
      exact (ht i).trans (mul_le_mul_of_nonneg_left (hlo i) ha.le)
    have hdiff : 0 ≤ H i - p i := sub_nonneg.mpr (hlo i)
    have he : R i / s i * (p i / H i - 1) =
        -(R i / s i * ((H i - p i) / H i)) := by
      field_simp
      <;> ring
    rw [he, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc
      R i / s i * ((H i - p i) / H i) ≤
          R i / s i * ((A * s i ^ 4) / H i) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith [hup i]) hhi.le
      _ = R i * s i * A * (s i ^ 2 / H i) := by
            field_simp
            <;> ring
      _ ≤ R i * s i * A * a :=
            mul_le_mul_of_nonneg_left ht' (by positivity)

private lemma cap_error_bound {ι : Type*} {s H c e : ι → ℝ}
    {a L : ℝ} (ha : 0 < a) (hL : L < a)
    (hs : ∀ i, s i ∈ Icc 0 L) (hh : ∀ i, 0 < H i)
    (hH : UniformBound H) (hc : UniformBound c) (he : UniformBound e)
    (ht : UniformBound (fun i => s i ^ 2 / H i)) :
    UniformBound (fun i =>
      (capFactor a (s i) (H i) (c i) (e i) - c i ^ 2 / 2) / H i) := by
  let r : ℝ → ℝ := fun x => Real.sqrt (a ^ 2 - x ^ 2)
  let v : ℝ → ℝ := fun x => Real.sqrt (1 - (x / a) ^ 2)
  have hr : ∀ x ∈ Icc 0 L, 0 < r x := by
    intro x hx
    exact sqrt_radius_pos hx.1 (hx.2.trans_lt hL)
  have hrc : Continuous r := by
    unfold r
    fun_prop
  have hvc : Continuous v := by
    unfold v
    fun_prop
  have hw : UniformBound (fun i => 1 / (r (s i) * (a + r (s i)))) := by
    refine UniformBound.compact (f := s)
      (u := fun x => 1 / (r x * (a + r x))) ?_ hs
    refine continuousOn_const.div ?_ ?_
    · exact hrc.continuousOn.mul (continuousOn_const.add hrc.continuousOn)
    · intro x hx
      have := hr x hx
      positivity
  have hv : UniformBound (fun i => v (s i)) :=
    UniformBound.compact hvc.continuousOn hs
  have hsB : UniformBound s :=
    UniformBound.compact (f := s) (u := fun x => x) continuousOn_id hs
  let Y : ι → ℝ := fun i =>
    H i / a * v (s i) * e i - c i / 2 * (1 - 2 * (s i / a) ^ 2)
  have hY : UniformBound Y := by
    exact (((hH.div_const a).mul hv).mul he).sub
      ((hc.div_const 2).mul ((UniformBound.const 1).sub
        ((UniformBound.const 2).mul (hsB.div_const a).sq)))
  have hY' : UniformBound (fun i => (Y i + c i / 2) / H i) := by
    apply (((hv.div_const a).mul he).add
      ((hc.mul ht).div_const (a ^ 2))).congr
    intro i
    have hhi := hh i
    dsimp [Y]
    field_simp
    <;> ring
  have hw' : UniformBound (fun i => (a / r (s i) - 1) / H i) := by
    apply (ht.mul hw).congr
    intro i
    have hhi := hh i
    have hri := hr _ (hs i)
    have hrai : 0 < a + r (s i) := by positivity
    have hsq : r (s i) ^ 2 = a ^ 2 - s i ^ 2 := by
      apply Real.sq_sqrt
      have hsi := (hs i).1
      have hsa := (hs i).2.trans_lt hL
      nlinarith
    field_simp
    <;> nlinarith
  have hE := ((UniformBound.const 2).mul (hw'.mul hY.sq)).add
    ((UniformBound.const 2).mul (hY'.mul (hY.sub (hc.div_const 2))))
  apply hE.congr
  intro i
  have hhi := hh i
  change 2 * (((a / r (s i) - 1) / H i) * Y i ^ 2) +
      2 * (((Y i + c i / 2) / H i) * (Y i - c i / 2)) =
    (2 * (a / r (s i)) * Y i ^ 2 - c i ^ 2 / 2) / H i
  generalize a / r (s i) = w
  field_simp
  <;> ring

private structure Sample (ai aj ρ : ℝ) where
  g : Gap
  B : ℝ
  s : ℝ
  hi : g.ai = ai
  hj : g.aj = aj
  small : g.h ≤ 1
  upper : g.R ≤ (1 - ρ) * min ai aj
  Bpos : 0 < B
  spos : 0 < s
  sle : s ≤ g.R

set_option maxHeartbeats 1600000 in
private lemma density_bounds {ai aj ρ : ℝ} (hai : 0 < ai) (haj : 0 < aj)
    (h0 : 0 < ρ) (h1 : ρ < 1) (X : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Gap) (B : ℝ), g.ai = ai → g.aj = aj →
      g.h ≤ 1 → g.R ≤ (1 - ρ) * min ai aj → 0 < B →
      ∀ s ∈ Icc 0 g.R,
        |forceDensity g X B s - kernel g.ahm g.h B s| ≤
          K / (g.R * (base g.ahm g.h s + B)) ∧
        |complianceDensity g X B s - kernel g.ahm g.h B s| ≤
          K / (g.R * (base g.ahm g.h s + B)) := by
  let ι := Sample ai aj ρ
  let G : ι → Gap := fun i => i.g
  let R : ι → ℝ := fun i => i.g.R
  let S : ι → ℝ := fun i => i.s
  let B : ι → ℝ := fun i => i.B
  let H : ι → ℝ := fun i => i.g.H i.s
  let a := 2 * ai * aj / (ai + aj)
  let L := (1 - ρ) * min ai aj
  let P : ι → ℝ := fun i => base a i.g.h i.s
  let T : ι → ℝ := fun i => H i + B i
  let D : ι → ℝ := fun i => P i + B i
  let W : ι → ℝ := fun i => R i / S i
  let c : ι → ℝ := fun i => X.chi (S i / R i)
  let d : ι → ℝ := fun i => X.dchi (S i / R i)
  have ha : 0 < a := by dsimp [a]; positivity
  have hmin : 0 < min ai aj := lt_min hai haj
  have hL : 0 < L := mul_pos (sub_pos.mpr h1) hmin
  have hLm : L < min ai aj := by
    dsimp [L]
    nlinarith
  have hLi := hLm.trans_le (min_le_left ai aj)
  have hLj := hLm.trans_le (min_le_right ai aj)
  have ha' : ∀ i : ι, (G i).ahm = a := by
    intro i
    dsimp [G, Gap.ahm, a]
    rw [i.hi, i.hj]
  have hr : ∀ i, 0 < R i := fun i => i.g.R_pos
  have hs : ∀ i, 0 < S i := fun i => i.spos
  have hb : ∀ i, 0 < B i := fun i => i.Bpos
  have hsm : ∀ i, S i ∈ Icc 0 L :=
    fun i => ⟨i.spos.le, i.sle.trans i.upper⟩
  have hR : UniformBound R :=
    UniformBound.of_interval hL (fun i => ⟨(hr i).le, i.upper⟩)
  have hS : UniformBound S :=
    UniformBound.of_interval hL hsm
  have hsc : ∀ i, S i / R i ∈ Icc (0 : ℝ) 1 :=
    fun i => scaled_mem i.g ⟨i.spos.le, i.sle⟩
  have hscale : UniformBound (fun i => S i / R i) :=
    UniformBound.of_interval zero_lt_one hsc
  obtain ⟨A, hA, hgeom⟩ := Gap.H_bounds hai haj h0 h1
  have hgeom' := fun i : ι => hgeom i.g i.hi i.hj i.s i.spos.le (i.sle.trans i.upper)
  have hp : ∀ i, 0 < P i := fun i => base_pos ha i.g.h_pos i.s
  have hlo : ∀ i, P i ≤ H i := by
    intro i
    have h := (hgeom' i).1
    change i.g.h + i.s ^ 2 / i.g.ahm ≤ i.g.H i.s at h
    rw [show i.g.ahm = a from ha' i] at h
    exact h
  have hup : ∀ i, H i ≤ P i + A * S i ^ 4 := by
    intro i
    have h := (hgeom' i).2.2.1
    rw [show i.g.ahm = a from ha' i] at h
    exact h
  have hh : ∀ i, 0 < H i := fun i => (hp i).trans_le (hlo i)
  have ht : ∀ i, 0 < T i := fun i => add_pos (hh i) (hb i)
  have hd : ∀ i, 0 < D i := fun i => add_pos (hp i) (hb i)
  have hsp : ∀ i, S i ^ 2 ≤ a * P i := by
    intro i
    have he : a * P i = a * i.g.h + S i ^ 2 := by
      dsimp [P, S, base]
      field_simp
      <;> ring
    rw [he]
    exact le_add_of_nonneg_left (mul_pos ha i.g.h_pos).le
  have hH : UniformBound H := by
    apply UniformBound.of_interval (show 0 < 1 + A * L ^ 2 by positivity)
    intro i
    refine ⟨(hh i).le, (hgeom' i).2.1.trans ?_⟩
    apply add_le_add i.small
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hs i).le (hsm i).2 2) hA.le
  have hPH : RelativeBound W (fun i => P i / H i) :=
    relative_width ha hA hR hS hr hs hp hlo hup hsp
  have hDT : RelativeBound W (fun i => D i / T i) := by
    apply relative_width ha hA hR hS hr hs hd
    · intro i
      exact add_le_add (hlo i) (le_refl (B i))
    · intro i
      dsimp [T, D]
      linarith [hup i]
    · intro i
      dsimp [D]
      exact (hsp i).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hb i).le) ha.le)
  have hu : UniformBound (fun i => H i / T i) := by
    apply UniformBound.of_interval zero_lt_one
    intro i
    exact ⟨(div_pos (hh i) (ht i)).le, (div_le_one (ht i)).mpr
      (le_add_of_nonneg_right (hb i).le)⟩
  have hv : UniformBound (fun i => B i / T i) := by
    apply UniformBound.of_interval zero_lt_one
    intro i
    exact ⟨(div_pos (hb i) (ht i)).le, (div_le_one (ht i)).mpr
      (le_add_of_nonneg_left (hh i).le)⟩
  have hsp' : UniformBound (fun i => S i ^ 2 / P i) := by
    apply UniformBound.of_interval ha
    intro i
    exact ⟨div_nonneg (sq_nonneg _) (hp i).le, (div_le_iff₀ (hp i)).mpr (hsp i)⟩
  have hsh : UniformBound (fun i => S i ^ 2 / H i) := by
    apply UniformBound.of_interval ha
    intro i
    exact ⟨div_nonneg (sq_nonneg _) (hh i).le, (div_le_iff₀ (hh i)).mpr
      ((hsp i).trans (mul_le_mul_of_nonneg_left (hlo i) ha.le))⟩
  obtain ⟨M, hM, hx⟩ := cutoff_bounds X
  have hc : RelativeBound W c := by
    refine ⟨⟨M, hM, fun i => (hx _ (hsc i)).1⟩, M, hM, ?_⟩
    intro i
    have hri := hr i
    have hsi := hs i
    change |R i / S i * (X.chi (S i / R i) - 1)| ≤ M
    rw [abs_mul, abs_of_pos (div_pos hri hsi)]
    calc
      _ ≤ R i / S i * (M * (S i / R i)) :=
        mul_le_mul_of_nonneg_left (hx _ (hsc i)).2.2 (by positivity)
      _ = M := by field_simp
  have hc' : UniformBound d := ⟨M, hM, fun i => (hx _ (hsc i)).2.1⟩
  have hsl : ∀ r : ℝ, L < r →
      UniformBound (fun i => 1 / Real.sqrt (r ^ 2 - S i ^ 2)) := by
    intro r hlt
    refine UniformBound.compact (f := S)
      (u := fun x => 1 / Real.sqrt (r ^ 2 - x ^ 2)) ?_ hsm
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    exact (sqrt_radius_pos hx.1 (hx.2.trans_lt hlt)).ne'
  have hsi : UniformBound (fun i => slopeI (G i) (S i)) := by
    apply (hsl ai hLi).congr
    intro i
    dsimp [slopeI, G]
    rw [i.hi]
  have hsj : UniformBound (fun i => slopeJ (G i) (S i)) := by
    apply (hsl aj hLj).congr
    intro i
    dsimp [slopeJ, G]
    rw [i.hj]
  let l : ι → ℝ := fun i => lapFactor (G i) X (B i) (S i)
  let z : ι → ℝ := fun i => shiftFactor (G i) X (S i)
  have hl : UniformBound l := by
    exact (((UniformBound.const 2).mul hc.1).add (hscale.mul hc')).neg.add
      (((hsh.mul hc.1).mul ((UniformBound.const 2).add hu)).mul (hsi.add hsj))
  have hz : UniformBound z := by
    exact ((hsh.mul hc.1).mul ((hsj.sub hsi).div_const 2)).neg
  have hm : UniformBound (fun i => moment (l i) (z i)) :=
    (hl.sq.div_const 320).add (hz.sq.div_const 12)
  have he : ∀ y : ℝ, UniformBound (fun i => excessFactor (l i) (z i) y) := by
    intro y
    exact ((UniformBound.const (y ^ 2 / 2)).mul hl).neg.add
      ((UniformBound.const y).mul hz)
  let E : ℝ → ℝ → ι → ℝ := fun r y i =>
    (capFactor r (S i) (H i) (c i) (excessFactor (l i) (z i) y) -
      c i ^ 2 / 2) / H i
  have hei : UniformBound (E ai (-1 / 2)) :=
    cap_error_bound hai hLi hsm hh hH hc.1 (he _) hsh
  have hej : UniformBound (E aj (1 / 2)) :=
    cap_error_bound haj hLj hsm hh hH hc.1 (he _) hsh
  have hratio := relative_mul (relative_mul hPH hPH) hDT
  let A0 : ι → ℝ := fun i => gapKernel (G i) (B i) (S i)
  let J : ι → ℝ := fun i => kernel a (G i).h (B i) (S i)
  have hmain : ∀ u : ι → ℝ, RelativeBound W u →
      UniformBound (fun i => R i * D i * (A0 i * u i - J i)) := by
    intro u hu'
    apply (hsp'.sq.mul (relative_mul hratio hu').2).congr
    intro i
    have hsi' := hs i
    have hpi := hp i
    have hhi := hh i
    have hti := ht i
    have hdi := hd i
    change (S i ^ 2 / P i) ^ 2 *
        (R i / S i * (P i / H i * (P i / H i) * (D i / T i) * u i - 1)) =
      R i * D i * (S i ^ 3 / (H i ^ 2 * T i) * u i -
        S i ^ 3 / (P i ^ 2 * D i))
    field_simp
    <;> ring
  have hf := hmain c hc
  have hcc := hmain (fun i => c i * c i) (relative_mul hc hc)
  have hex := (((((UniformBound.const 4).mul hR).mul hS).mul hu).mul hDT.1).mul hm
  have hcap := (((((hR.mul hS).mul hsh).mul hDT.1).mul hv).mul (hei.add hej))
  have hcom : UniformBound (fun i =>
      R i * D i * (complianceDensity (G i) X (B i) (S i) - J i)) := by
    apply ((hcc.add hex).add hcap).congr
    intro i
    have hhi := hh i
    have hti := ht i
    have hbi := hb i
    have hai' : (G i).ai = ai := i.hi
    have haj' : (G i).aj = aj := i.hj
    dsimp only [complianceDensity, bulkDensity, capDensity]
    rw [hai', haj']
    change R i * D i * (A0 i * (c i * c i) - J i) +
        4 * R i * S i * (H i / T i) * (D i / T i) * moment (l i) (z i) +
        R i * S i * (S i ^ 2 / H i) * (D i / T i) * (B i / T i) *
          (E ai (-1 / 2) i + E aj (1 / 2) i) =
      R i * D i *
        (A0 i * (H i / T i) * c i ^ 2 +
          4 * S i * H i / T i ^ 2 * moment (l i) (z i) +
          B i * (A0 i / T i *
            capFactor ai (S i) (H i) (c i) (excessFactor (l i) (z i) (-1 / 2))) +
          B i * (A0 i / T i *
            capFactor aj (S i) (H i) (c i) (excessFactor (l i) (z i) (1 / 2))) - J i)
    dsimp only [E]
    have ha0 : A0 i = S i ^ 3 / (H i ^ 2 * T i) := rfl
    rw [ha0]
    have ht0 : T i = H i + B i := rfl
    generalize capFactor ai (S i) (H i) (c i)
      (excessFactor (l i) (z i) (-1 / 2)) = fi
    generalize capFactor aj (S i) (H i) (c i)
      (excessFactor (l i) (z i) (1 / 2)) = fj
    field_simp
    <;> rw [ht0]
    <;> ring
  obtain ⟨Kf, hKf, hF⟩ := hf
  obtain ⟨Kc, hKc, hC⟩ := hcom
  refine ⟨Kf + Kc, by positivity, ?_⟩
  intro g b hi hj hsmall hupper hb' s hs'
  rcases eq_or_lt_of_le hs'.1 with hzero | hpos
  · subst s
    have hg := g.R_pos
    have hh' := g.h_pos
    have ha'' := ahm_pos g
    have hden : 0 ≤ (Kf + Kc) / (g.R * (base g.ahm g.h 0 + b)) := by
      have := base_pos ha'' hh' 0
      positivity
    simpa [forceDensity, complianceDensity, bulkDensity, capDensity, gapKernel,
      kernel] using And.intro hden hden
  · let i : ι := ⟨g, b, s, hi, hj, hsmall, hupper, hb', hpos, hs'.2⟩
    have hgi : g.ahm = a := ha' i
    have hrd : 0 < R i * D i := mul_pos (hr i) (hd i)
    have hf' : |R i * D i * (A0 i * c i - J i)| ≤ Kf := hF i
    have hc'' : |R i * D i *
        (complianceDensity (G i) X (B i) (S i) - J i)| ≤ Kc := hC i
    rw [abs_mul, abs_of_pos hrd] at hf' hc''
    have hrd' : 0 < g.R * (base a g.h s + b) := hrd
    rw [hgi]
    constructor
    · rw [le_div_iff₀ hrd', mul_comm]
      exact hf'.trans (le_add_of_nonneg_right hKc.le)
    · rw [le_div_iff₀ hrd', mul_comm]
      exact hc''.trans (le_add_of_nonneg_left hKf.le)

private lemma rational_majorant {a h B K R s : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hB : 0 < B) (hK : 0 < K)
    (hR : 0 < R) (hs : 0 ≤ s) :
    K / (R * (base a h s + B)) ≤
      (2 * (1 + a) * K / R) / (Real.sqrt (h + B) + s) ^ 2 := by
  have hroot := Real.sqrt_pos.mpr (add_pos hh hB)
  have hroot2 := Real.sq_sqrt (add_pos hh hB).le
  have hp := base_pos ha hh s
  have h1 : (Real.sqrt (h + B) + s) ^ 2 ≤
      2 * (h + B + s ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt (h + B) - s)]
  have h2 : h + B + s ^ 2 ≤ (1 + a) * (base a h s + B) := by
    have he : a * (base a h s + B) = a * (h + B) + s ^ 2 := by
      unfold base
      field_simp
      <;> ring
    have he' : h + B ≤ base a h s + B := by
      unfold base
      linarith [div_nonneg (sq_nonneg s) ha.le]
    nlinarith [mul_pos ha (add_pos hh hB)]
  have h3 : (Real.sqrt (h + B) + s) ^ 2 ≤
      2 * (1 + a) * (base a h s + B) := by linarith
  calc
    _ ≤ 2 * (1 + a) * K / (R * (Real.sqrt (h + B) + s) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hK hR).le]
    _ = _ := by
      field_simp
      <;> ring

private lemma majorant_integral {d m R : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hR : 0 < R) :
    (∫ s in (0 : ℝ)..R, m / (d + s) ^ 2) ≤ m / d := by
  have hc : ContinuousOn (fun s : ℝ => m / (d + s) ^ 2) (Icc 0 R) := by
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    exact pow_ne_zero _ (add_pos_of_pos_of_nonneg hd hs.1).ne'
  have hder : ∀ s ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun x => -m / (d + x)) (m / (d + s) ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hR.le] at hs
    have hs' : 0 < d + s := add_pos_of_pos_of_nonneg hd hs.1
    convert (hasDerivAt_const s (-m)).div
      ((hasDerivAt_id' s).const_add d) hs'.ne' using 1
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (interval_int hR hc)]
  simp only [add_zero, neg_div]
  linarith [div_pos hm (add_pos hd hR)]

private lemma integral_error {a h B K R : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 < B) (hK : 0 < K) (hR : 0 < R) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 R))
    (he : ∀ s ∈ Icc 0 R, |f s - kernel a h B s| ≤
      K / (R * (base a h s + B))) :
    |(∫ s in (0 : ℝ)..R, f s) - leading a h B| ≤
      2 * (1 + a) * K / (R * Real.sqrt (h + B)) + a ^ 3 / (2 * R ^ 2) := by
  let d := Real.sqrt (h + B)
  let m := 2 * (1 + a) * K / R
  let v : ℝ → ℝ := fun s => m / (d + s) ^ 2
  let u : ℝ → ℝ := fun s => f s - kernel a h B s
  have hd : 0 < d := Real.sqrt_pos.mpr (add_pos hh hB)
  have hm : 0 < m := by dsimp [m]; positivity
  have hv : ContinuousOn v (Icc 0 R) := by
    unfold v
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    exact pow_ne_zero _ (add_pos_of_pos_of_nonneg hd hs.1).ne'
  have hk := kernel_continuous ha hh hB
  have hu : ContinuousOn u (Icc 0 R) := hf.sub hk.continuousOn
  have hiu := interval_int hR hu
  have hiv := interval_int hR hv
  have hpoint : ∀ s ∈ Icc 0 R, |u s| ≤ v s := by
    intro s hs
    exact (he s hs).trans (rational_majorant ha hh hB hK hR hs.1)
  have hupper : (∫ s in (0 : ℝ)..R, u s) ≤ ∫ s in (0 : ℝ)..R, v s := by
    apply intervalIntegral.integral_mono_on hR.le hiu hiv
    intro s hs
    exact (le_abs_self _).trans (hpoint s hs)
  have hlower : (∫ s in (0 : ℝ)..R, -u s) ≤ ∫ s in (0 : ℝ)..R, v s := by
    apply intervalIntegral.integral_mono_on hR.le hiu.neg hiv
    intro s hs
    exact (neg_le_abs _).trans (hpoint s hs)
  rw [intervalIntegral.integral_neg] at hlower
  have hmain : |∫ s in (0 : ℝ)..R, u s| ≤ m / d := by
    have hmaj : (∫ s in (0 : ℝ)..R, v s) ≤ m / d :=
      majorant_integral hd hm hR
    exact abs_le.mpr ⟨by linarith, hupper.trans hmaj⟩
  unfold u at hmain
  rw [intervalIntegral.integral_sub (interval_int hR hf)
    (hk.intervalIntegrable _ _), kernel_integral ha hh hB R] at hmain
  have ht : |tail a h B R| ≤ a ^ 3 / (2 * R ^ 2) := by
    rw [abs_of_nonneg (tail_nonneg ha hh hB R)]
    exact tail_upper ha hh hB hR
  have he' : m / d = 2 * (1 + a) * K / (R * Real.sqrt (h + B)) := by
    dsimp [m, d]
    have hsqrt := Real.sqrt_pos.mpr (add_pos hh hB)
    field_simp
  rw [he'] at hmain
  obtain ⟨hl, hu'⟩ := abs_le.mp hmain
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu', htl, htu]

private def error (a K h B R : ℝ) : ℝ :=
  K / (R * Real.sqrt (h + B)) + a ^ 3 / (2 * R ^ 2)

private lemma normalized_estimate {ai aj μ ρ : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < ρ) (h1 : ρ < 1) (X : Cutoff) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : Gap) (q : g.Profile) (B : ℝ),
      g.ai = ai → g.aj = aj → g.h ≤ 1 →
      g.R ≤ (1 - ρ) * min ai aj → 0 < B → q.IsHocking X (B / 6) →
      ∃ f d : ℝ, q.resistance μ (B / 6) (B / 6) = 6 * Real.pi * μ * (f ^ 2 / d) ∧
        |f - leading g.ahm g.h B| ≤ error g.ahm K g.h B g.R ∧
        |d - leading g.ahm g.h B| ≤ error g.ahm K g.h B g.R := by
  obtain ⟨K, hK, hbound⟩ := density_bounds hai haj h0 h1 X
  obtain ⟨A, hA, hgeom⟩ := Gap.H_bounds hai haj h0 h1
  let a := 2 * ai * aj / (ai + aj)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨2 * (1 + a) * K, by positivity, ?_⟩
  intro g q B hi hj hsmall hupper hB hq
  have hag : g.ahm = a := by
    unfold Gap.ahm
    rw [hi, hj]
  have hd : ∀ s ∈ Icc 0 g.R,
      HasDerivAt g.H
        (s / Real.sqrt (g.ai ^ 2 - s ^ 2) +
          s / Real.sqrt (g.aj ^ 2 - s ^ 2)) s ∧
      HasDerivAt g.zmid
        ((s / Real.sqrt (g.aj ^ 2 - s ^ 2) -
          s / Real.sqrt (g.ai ^ 2 - s ^ 2)) / 2) s := by
    intro s hs
    rw [hi, hj]
    exact (hgeom g hi hj s hs.1 (hs.2.trans hupper)).2.2.2
  have he := hbound g B hi hj hsmall hupper hB
  refine ⟨∫ s in (0 : ℝ)..g.R, forceDensity g X B s,
    ∫ s in (0 : ℝ)..g.R, complianceDensity g X B s,
    resistance_formula g q X hμ hB hq hd, ?_, ?_⟩
  · have h := integral_error (ahm_pos g) g.h_pos hB hK g.R_pos
      (forceDensity g X B) (density_continuity g q X hB).1
      (fun s hs => (he s hs).1)
    unfold error
    rwa [← hag]
  · have h := integral_error (ahm_pos g) g.h_pos hB hK g.R_pos
      (complianceDensity g X B) (compliance_continuous g q X hB)
      (fun s hs => (he s hs).2)
    unfold error
    rwa [← hag]

private lemma quotient_error {f d I E : ℝ} (hI : 0 < I) (hE : 0 ≤ E)
    (hf : |f - I| ≤ E) (hd : |d - I| ≤ E) (hsmall : 2 * E ≤ I) :
    |f ^ 2 / d - I| ≤ 7 * E := by
  obtain ⟨hf1, hf2⟩ := abs_le.mp hf
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  have hdpos : 0 < d := by linarith
  have hsum : |f + I| ≤ 5 * I / 2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ f + I)]
    linarith
  have hnum : |f ^ 2 - I * d| ≤ 7 * E * d := by
    calc
      |f ^ 2 - I * d| = |(f - I) * (f + I) - I * (d - I)| := by ring_nf
      _ ≤ |(f - I) * (f + I)| + |I * (d - I)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le ((f - I) * (f + I)) (-(I * (d - I)))
      _ = |f - I| * |f + I| + I * |d - I| := by
        rw [abs_mul, abs_mul, abs_of_pos hI]
      _ ≤ E * (5 * I / 2) + I * E := by
        exact add_le_add (mul_le_mul hf hsum (abs_nonneg _) hE)
          (mul_le_mul_of_nonneg_left hd hI.le)
      _ ≤ 7 * E * d := by
        have hdi : I ≤ 2 * d := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hdi hE]
  have he : f ^ 2 / d - I = (f ^ 2 - I * d) / d := by
    field_simp
    <;> ring
  rw [he, abs_div, abs_of_pos hdpos]
  exact (div_le_iff₀ hdpos).mpr hnum

private lemma leading_scaled {a h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    leading a h (x * h) =
      (a ^ 2 / (2 * x) * ((1 + 1 / x) * Real.log (1 + x) - 1)) / h := by
  have he : h / (x * h) = 1 / x := by field_simp
  have he' : x * h / h = x := by field_simp
  unfold leading
  rw [he, he']
  field_simp
  <;> ring

private lemma scaled_error {a K h B R m : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hh : 0 < h) (hB : 0 < B) (hR : 0 < R) (hm : 1 ≤ m)
    (hr : m * Real.sqrt h ≤ R) :
    error a K h B R ≤ ((K + a ^ 3) / m) / h := by
  have hm' : 0 < m := by linarith
  have hs := Real.sqrt_pos.mpr hh
  have hs' := Real.sqrt_pos.mpr (add_pos hh hB)
  have hs2 := Real.sq_sqrt hh.le
  have hsr : Real.sqrt h ≤ R := by
    nlinarith [mul_le_mul_of_nonneg_right hm hs.le]
  have hroot : Real.sqrt h ≤ Real.sqrt (h + B) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right hB.le)
  have hprod : m * h ≤ R * Real.sqrt (h + B) := by
    calc
      m * h = m * Real.sqrt h * Real.sqrt h := by rw [mul_assoc, ← pow_two, hs2]
      _ ≤ R * Real.sqrt (h + B) :=
        mul_le_mul hr hroot hs.le hR.le
  have hsq : m * h ≤ R ^ 2 := by
    calc
      m * h = m * Real.sqrt h * Real.sqrt h := by rw [mul_assoc, ← pow_two, hs2]
      _ ≤ R * R := mul_le_mul hr hsr hs.le hR.le
      _ = R ^ 2 := by ring
  unfold error
  calc
    _ ≤ K / (m * h) + a ^ 3 / (m * h) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left hK.le (by positivity) hprod
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [sq_nonneg R])
    _ = ((K + a ^ 3) / m) / h := by
      field_simp
      <;> ring

private lemma fixed_error {a K h B R R0 : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hh : 0 < h) (hB : 0 < B) (hR0 : 0 < R0) (hr : R0 ≤ R) :
    error a K h B R ≤ K / (R0 * Real.sqrt B) + a ^ 3 / (2 * R0 ^ 2) := by
  have hroot := Real.sqrt_pos.mpr hB
  have hroot' : Real.sqrt B ≤ Real.sqrt (h + B) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left hh.le)
  unfold error
  apply add_le_add
  · exact div_le_div_of_nonneg_left hK.le (by positivity)
      (mul_le_mul hr hroot' hroot.le (hR0.trans_le hr).le)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hr 2) (by norm_num))

private lemma leading_fixed {a h B : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hB : 0 < B) (hsmall : h ≤ B) :
    |leading a h B - a ^ 2 / (2 * B) * Real.log (B / h)| ≤
      2 * (a ^ 2 / (2 * B)) := by
  have hratio : h / B ≤ 1 := (div_le_one hB).mpr hsmall
  have hlog1 : 0 ≤ Real.log (1 + h / B) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlog2 : 0 ≤ Real.log (1 + B / h) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlu : Real.log (1 + h / B) ≤ h / B := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + h / B by positivity)]
  have hlu' : Real.log (1 + B / h) ≤ B / h := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + B / h by positivity)]
  have hmul : h / B * Real.log (1 + B / h) ≤ 1 := by
    calc
      _ ≤ h / B * (B / h) :=
        mul_le_mul_of_nonneg_left hlu' (by positivity)
      _ = 1 := by field_simp
  have hmul' : 0 ≤ h / B * Real.log (1 + B / h) :=
    mul_nonneg (by positivity) hlog2
  have hlog : Real.log (1 + B / h) =
      Real.log (B / h) + Real.log (1 + h / B) := by
    rw [← Real.log_mul (by positivity : B / h ≠ 0)
      (by positivity : 1 + h / B ≠ 0)]
    congr 1
    field_simp
    <;> ring
  have hd : |(1 + h / B) * Real.log (1 + B / h) - 1 -
      Real.log (B / h)| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hp : 0 < a ^ 2 / (2 * B) := by positivity
  unfold leading
  rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm 2 (a ^ 2 / (2 * B))]
  exact mul_le_mul_of_nonneg_left hd hp.le

private lemma log_large {A B E : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ B ∧
      ∀ h : ℝ, 0 < h → h ≤ δ → 2 * E ≤ A * Real.log (B / h) := by
  let t := 2 * E / A
  let δ := min 1 (min B (B / Real.exp t))
  have he := Real.exp_pos t
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro h hh hsmall
  have hh' : h ≤ B / Real.exp t :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hex : Real.exp t ≤ B / h := by
    rw [le_div_iff₀ hh, mul_comm]
    exact (le_div_iff₀ he).mp hh'
  have hlog := Real.log_le_log he hex
  rw [Real.log_exp] at hlog
  have h := (div_le_iff₀ hA).mp hlog
  rwa [mul_comm A]

end HockingAux

open HockingAux

/-- Eq. (2.15): for equal slip lengths `b = ξ h / 6` with fixed `ξ > 0` the bound has Hocking's
asymptotic form. -/
theorem thm2_iii_hocking {ai aj μ rho xi : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < rho) (h1 : rho < 1) (hxi : 0 < xi) (X : Cutoff) :
    ∀ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj → g.h ≤ δ →
      M * Real.sqrt (g.ahm * g.h) ≤ g.R → g.R ≤ (1 - rho) * min ai aj →
      q.IsHocking X (xi * g.h / 6) →
      |q.resistance μ (xi * g.h / 6) (xi * g.h / 6) /
        (3 * Real.pi * μ * g.ahm ^ 2 / (2 * g.h) *
          (2 / xi * ((1 + 1 / xi) * Real.log (1 + xi) - 1))) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨K, hK, hestimate⟩ := normalized_estimate hai haj hμ h0 h1 X
  let a := 2 * ai * aj / (ai + aj)
  let A := a ^ 2 / (2 * xi) * ((1 + 1 / xi) * Real.log (1 + xi) - 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := mul_pos (by positivity) (log_factor_pos hxi)
  let η := min (A / 2) (ε * A / 7)
  have hη : 0 < η := by dsimp [η]; positivity
  let m := 1 + (K + a ^ 3) / η
  have hm : 1 ≤ m := by
    dsimp [m]
    exact le_add_of_nonneg_right (by positivity)
  have hm' : 0 < m := by linarith
  have hmη : (K + a ^ 3) / m ≤ η := by
    rw [div_le_iff₀ hm']
    dsimp [m]
    have he : η * ((K + a ^ 3) / η) = K + a ^ 3 := by
      field_simp
    nlinarith
  refine ⟨1, zero_lt_one, m / Real.sqrt a, ?_⟩
  intro g q hi hj hsmall hR hupper hq
  have hg := g.h_pos
  have hr := g.R_pos
  have ha' : g.ahm = a := by
    unfold Gap.ahm
    rw [hi, hj]
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hR' : m * Real.sqrt g.h ≤ g.R := by
    rw [ha', Real.sqrt_mul ha.le] at hR
    have he : m / Real.sqrt a * (Real.sqrt a * Real.sqrt g.h) =
        m * Real.sqrt g.h := by
      field_simp
    rwa [he] at hR
  have hB : 0 < xi * g.h := mul_pos hxi hg
  obtain ⟨f, d, hres, hf, hd⟩ :=
    hestimate g q (xi * g.h) hi hj hsmall hupper hB hq
  rw [ha', leading_scaled hg hxi] at hf hd
  have he := scaled_error ha hK hg hB hr hm hR'
  have he' : error a K g.h (xi * g.h) g.R ≤ η / g.h :=
    he.trans (div_le_div_of_nonneg_right hmη hg.le)
  have hf' : |f - A / g.h| ≤ η / g.h := hf.trans he'
  have hd' : |d - A / g.h| ≤ η / g.h := hd.trans he'
  have hηA : η ≤ A / 2 := min_le_left _ _
  have hηε : η ≤ ε * A / 7 := min_le_right _ _
  have hsmall' : 2 * (η / g.h) ≤ A / g.h := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hq' := quotient_error (div_pos hA hg) (div_pos hη hg).le hf' hd' hsmall'
  have hπ := Real.pi_pos
  have hden :
      3 * Real.pi * μ * g.ahm ^ 2 / (2 * g.h) *
        (2 / xi * ((1 + 1 / xi) * Real.log (1 + xi) - 1)) =
      6 * Real.pi * μ * (A / g.h) := by
    rw [ha']
    dsimp [A]
    field_simp
    <;> ring
  rw [hden, hres, mul_div_mul_left _ _ (by positivity : 6 * Real.pi * μ ≠ 0)]
  have hI := div_pos hA hg
  have heq : f ^ 2 / d / (A / g.h) - 1 =
      (f ^ 2 / d - A / g.h) / (A / g.h) := by
    rw [sub_div, div_self hI.ne']
  rw [heq, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  apply hq'.trans
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hg.le

/-- Fixed equal slip lengths `b > 0` on a lens of fixed size:
`R_lb = (π μ a_hm² / (2b)) (ln (6b/h) + O(1))`. -/
theorem thm2_iii_fixed_slip {ai aj μ rho b R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < rho) (h1 : rho < 1) (hb : 0 < b) (hR0 : 0 < R0) (X : Cutoff) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj → g.h ≤ δ → R0 ≤ g.R →
      g.R ≤ (1 - rho) * min ai aj → q.IsHocking X b →
      |q.resistance μ b b - Real.pi * μ * g.ahm ^ 2 / (2 * b) * Real.log (6 * b / g.h)| ≤ C := by
  obtain ⟨K, hK, hestimate⟩ := normalized_estimate hai haj hμ h0 h1 X
  let a := 2 * ai * aj / (ai + aj)
  let B := 6 * b
  let A := a ^ 2 / (2 * B)
  let E := K / (R0 * Real.sqrt B) + a ^ 3 / (2 * R0 ^ 2) + 2 * A
  have ha : 0 < a := by dsimp [a]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hE : 0 < E := by
    have := Real.sqrt_pos.mpr hB
    dsimp [E]
    positivity
  obtain ⟨δ, hδ, hδ1, hδB, hlarge⟩ := log_large (E := E) hA hB
  refine ⟨δ, hδ, 6 * Real.pi * μ * (7 * E), ?_⟩
  intro g q hi hj hsmall hR hupper hq
  have hg := g.h_pos
  have ha' : g.ahm = a := by
    unfold Gap.ahm
    rw [hi, hj]
  have hb' : B / 6 = b := by dsimp [B]; ring
  have hq' : q.IsHocking X (B / 6) := by rwa [hb']
  obtain ⟨f, d, hres, hf, hd⟩ :=
    hestimate g q B hi hj (hsmall.trans hδ1) hupper hB hq'
  rw [hb'] at hres
  rw [ha'] at hf hd
  have he := fixed_error ha hK hg hB hR0 hR
  have hl := leading_fixed ha hg hB (hsmall.trans hδB)
  let I := A * Real.log (B / g.h)
  have hf' : |f - I| ≤ E := by
    calc
      |f - I| ≤ |f - leading a g.h B| + |leading a g.h B - I| :=
        abs_sub_le _ _ _
      _ ≤ E := add_le_add (hf.trans he) hl
  have hd' : |d - I| ≤ E := by
    calc
      |d - I| ≤ |d - leading a g.h B| + |leading a g.h B - I| :=
        abs_sub_le _ _ _
      _ ≤ E := add_le_add (hd.trans he) hl
  have hbig : 2 * E ≤ I := hlarge g.h hg hsmall
  have hI : 0 < I := by linarith
  have hratio := quotient_error hI hE.le hf' hd' hbig
  have hπ := Real.pi_pos
  have heq : Real.pi * μ * g.ahm ^ 2 / (2 * b) * Real.log (6 * b / g.h) =
      6 * Real.pi * μ * I := by
    rw [ha']
    dsimp [I, A, B]
    field_simp
    <;> ring
  rw [hres, heq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 6 * Real.pi * μ)]
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

end SuspensionViscosity
