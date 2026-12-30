-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.LensRadial

/-!
# Theorem 2 (iii): narrow gaps, with and without slip

The radii are fixed and the width `h` of the gap tends to zero. Limits are written with `ε` and `δ`,
uniformly in the position of the gap and in the radius `R` of the lens within the stated range.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

private theorem permeability_square {bi bj H : ℝ}
    (hbi : 0 ≤ bi) (hbj : 0 ≤ bj) (hH : 0 < H) (t : ℝ) :
    (∫ zt in (-(H / 2) - t)..(H / 2 - t), zt ^ 2)
        + bi * (-(H / 2) - t) ^ 2 + bj * (H / 2 - t) ^ 2 =
      Gap.permeability bi bj H +
        (H + bi + bj) * (t - H / 2 * ((bj - bi) / (H + bi + bj))) ^ 2 := by
  have hd : 0 < H + bi + bj := by positivity
  rw [integral_pow]
  unfold Gap.permeability
  norm_num
  field_simp
  ring

/-- Unequal slip lengths: the shifted surface minimizes the leading quadratic form pointwise, and its
minimum is Vinogradova's permeability. -/
theorem thm2_iii_permeability {bi bj H : ℝ} (hbi : 0 ≤ bi) (hbj : 0 ≤ bj) (hH : 0 < H) :
    IsLeast {k | ∃ t : ℝ, k = (∫ zt in (-(H / 2) - t)..(H / 2 - t), zt ^ 2)
        + bi * (-(H / 2) - t) ^ 2 + bj * (H / 2 - t) ^ 2} (Gap.permeability bi bj H) ∧
      (∫ zt in (-(H / 2) - H / 2 * ((bj - bi) / (H + bi + bj)))..(H / 2 -
          H / 2 * ((bj - bi) / (H + bi + bj))), zt ^ 2)
        + bi * (-(H / 2) - H / 2 * ((bj - bi) / (H + bi + bj))) ^ 2
        + bj * (H / 2 - H / 2 * ((bj - bi) / (H + bi + bj))) ^ 2 = Gap.permeability bi bj H := by
  let t₀ := H / 2 * ((bj - bi) / (H + bi + bj))
  have he :
      (∫ zt in (-(H / 2) - t₀)..(H / 2 - t₀), zt ^ 2)
          + bi * (-(H / 2) - t₀) ^ 2 + bj * (H / 2 - t₀) ^ 2 =
        Gap.permeability bi bj H := by
    rw [permeability_square hbi hbj hH]
    simp [t₀]
  refine ⟨⟨⟨t₀, he.symm⟩, ?_⟩, he⟩
  rintro k ⟨t, rfl⟩
  rw [permeability_square hbi hbj hH]
  exact le_add_of_nonneg_right (by positivity)

private theorem error_chain {x y z e f : ℝ}
    (h : |x - y| ≤ e) (k : |y - z| ≤ f) :
    |x - z| ≤ e + f := by
  rw [abs_le] at h k ⊢
  constructor <;> linarith

private theorem error_scale {x y e w : ℝ} (hw : 0 ≤ w)
    (h : |x - y| ≤ e) : |w * x - w * y| ≤ w * e := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left h hw

private theorem quotient_error {u v t e : ℝ}
    (ht : 0 < t) (hs : 2 * e ≤ t)
    (hu : |u - t| ≤ e) (hv : |v - t| ≤ e) :
    0 < v ∧ |u ^ 2 / v - t| ≤ 7 * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans hu
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hvp : 0 < v := by linarith
  have hub : |u + t| ≤ 5 * t / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have h₁ : |(u - t) * (u + t)| ≤ e * (5 * t / 2) := by
    rw [abs_mul]
    exact mul_le_mul hu hub (abs_nonneg _) he
  have h₂ : |t * (v - t)| ≤ t * e := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hv ht.le
  refine ⟨hvp, ?_⟩
  rw [div_sub' hvp.ne', mul_comm v t, abs_div, abs_of_pos hvp, div_le_iff₀ hvp]
  calc
    |u ^ 2 - t * v| = |(u - t) * (u + t) - t * (v - t)| := by
      congr 1
      ring
    _ ≤ |(u - t) * (u + t)| + |t * (v - t)| := abs_sub _ _
    _ ≤ e * (5 * t / 2) + t * e := add_le_add h₁ h₂
    _ ≤ 7 * e * v := by
      have h : t ≤ 2 * v := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h he]

private def moment {g : Gap} (q : g.Profile) (μ bi bj c : ℝ) (k : Bool) : ℝ :=
  match k with
  | false => q.force / (Real.pi * c)
  | true => μ * q.compliance μ bi bj / (2 * Real.pi * c ^ 2)

private theorem resistance_error {g : Gap} (q : g.Profile)
    {μ bi bj c w t e : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hw : 0 < w)
    (ht : 0 < t) (hs : 2 * e ≤ t)
    (hm : ∀ k, |w * moment q μ bi bj c k - t| ≤ e) :
    |w * (q.resistance μ bi bj / (Real.pi * μ / 2)) - t| ≤ 7 * e := by
  obtain ⟨hv, he⟩ := quotient_error ht hs (hm false) (hm true)
  have hp := Real.pi_pos
  have hn : q.compliance μ bi bj ≠ 0 := by
    intro h
    simp [moment, h] at hv
  have hid :
      (w * moment q μ bi bj c false) ^ 2 / (w * moment q μ bi bj c true) =
        w * (q.resistance μ bi bj / (Real.pi * μ / 2)) := by
    simp only [moment, Gap.Profile.resistance]
    field_simp
    <;> ring
  rwa [hid] at he

private def width (a h s : ℝ) : ℝ := h + s ^ 2 / a

private theorem width_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (s : ℝ) :
    0 < width a h s := by
  unfold width
  positivity

private theorem width_deriv (a h s : ℝ) :
    HasDerivAt (width a h) (2 * s / a) s := by
  convert (hasDerivAt_const s h).add (((hasDerivAt_id' s).pow 2).div_const a)
    using 1
  all_goals first | rfl | (funext x; simp [width, div_eq_mul_inv]) | (norm_num <;> ring)

private def cubic (a h s : ℝ) : ℝ := s ^ 3 / width a h s ^ 3

private def quadratic (a h s : ℝ) : ℝ := s ^ 3 / width a h s ^ 2

private def auxiliary (a h s : ℝ) : ℝ := s / width a h s ^ 2

private def model (a h bi bj s : ℝ) : ℝ :=
  if bi = 0 then
    3 * cubic a h s + 9 * (s ^ 3 / (width a h s ^ 2 * (width a h s + 4 * bj)))
  else
    (bi + bj) / (bi * bj) * quadratic a h s

private theorem cubic_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Continuous (cubic a h) := by
  unfold cubic
  exact (continuous_id.pow 3).div
    (show Continuous (fun s => width a h s ^ 3) by unfold width; fun_prop)
    (fun s => pow_ne_zero _ (width_pos ha hh s).ne')

private theorem quadratic_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Continuous (quadratic a h) := by
  unfold quadratic
  exact (continuous_id.pow 3).div
    (show Continuous (fun s => width a h s ^ 2) by unfold width; fun_prop)
    (fun s => pow_ne_zero _ (width_pos ha hh s).ne')

private theorem auxiliary_cont {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    Continuous (auxiliary a h) := by
  unfold auxiliary
  exact continuous_id.div
    (show Continuous (fun s => width a h s ^ 2) by unfold width; fun_prop)
    (fun s => pow_ne_zero _ (width_pos ha hh s).ne')

private theorem model_cont {a h bi bj : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hbj : 0 ≤ bj) :
    Continuous (model a h bi bj) := by
  have hc := cubic_cont ha hh
  have hq := quadratic_cont ha hh
  have hd : Continuous
      (fun s => s ^ 3 / (width a h s ^ 2 * (width a h s + 4 * bj))) := by
    apply Continuous.div
    · fun_prop
    · unfold width
      fun_prop
    · intro s
      have hw := width_pos ha hh s
      positivity
  change Continuous (fun s => model a h bi bj s)
  by_cases hb : bi = 0
  · simp only [model, if_pos hb, if_true]
    fun_prop
  · simp only [model, if_neg hb, if_false]
    fun_prop

private theorem cubic_integral {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (R : ℝ) :
    (∫ s in (0 : ℝ)..R, cubic a h s) =
      a ^ 2 / (4 * h) -
        a ^ 2 / 4 * ((2 * width a h R - h) / width a h R ^ 2) := by
  let F : ℝ → ℝ := fun s =>
    -(a ^ 2 / 4) * ((2 * width a h s - h) / width a h s ^ 2)
  have hd : ∀ s : ℝ, HasDerivAt F (cubic a h s) s := by
    intro s
    have hw := width_pos ha hh s
    have hw' := width_deriv a h s
    have hd' := (((hw'.const_mul 2).sub_const h).div
      (hw'.pow 2) (pow_ne_zero 2 hw.ne')).const_mul (-(a ^ 2 / 4))
    convert hd' using 1
    all_goals
      first
      | rfl
      | (unfold width at hw
         norm_num [Pi.pow_apply, cubic, width]
         field_simp
         <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (fun s _ => hd s) ((cubic_cont ha hh).intervalIntegrable _ _)]
  have hw0 : width a h 0 = h := by simp [width]
  dsimp only [F]
  rw [hw0]
  have hw := width_pos ha hh R
  field_simp
  <;> ring

private theorem cubic_bounds {a h R R0 : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hR0 : 0 < R0) (hR : R0 ≤ R) :
    (∫ s in (0 : ℝ)..R, cubic a h s) ≤ a ^ 2 / (4 * h) ∧
    |(∫ s in (0 : ℝ)..R, cubic a h s) - a ^ 2 / (4 * h)| ≤
      a ^ 3 / (2 * R0 ^ 2) := by
  have hw := width_pos ha hh R
  have hw₁ : h ≤ width a h R := by
    unfold width
    exact le_add_of_nonneg_right (by positivity)
  have hw₂ : R0 ^ 2 / a ≤ width a h R := by
    unfold width
    have hsq : R0 ^ 2 ≤ R ^ 2 := by gcongr
    exact (div_le_div_of_nonneg_right hsq ha.le).trans
      (le_add_of_nonneg_left hh.le)
  have hn : 0 ≤ 2 * width a h R - h := by linarith
  have ht : 0 ≤ a ^ 2 / 4 * ((2 * width a h R - h) / width a h R ^ 2) :=
    by positivity
  rw [cubic_integral ha hh]
  constructor
  · exact sub_le_self _ ht
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg ht]
    calc
      _ ≤ a ^ 2 / 4 * (2 / width a h R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hw]
        nlinarith [mul_nonneg hh.le hw.le]
      _ ≤ a ^ 2 / 4 * (2 / (R0 ^ 2 / a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hw₂
      _ = a ^ 3 / (2 * R0 ^ 2) := by
        field_simp
        <;> ring

private theorem auxiliary_integral {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (R : ℝ) :
    (∫ s in (0 : ℝ)..R, auxiliary a h s) ≤ a / (2 * h) := by
  let F : ℝ → ℝ := fun s => -(a / 2) * (1 / width a h s)
  have hd : ∀ s : ℝ, HasDerivAt F (auxiliary a h s) s := by
    intro s
    have hw := width_pos ha hh s
    have hd' := ((hasDerivAt_const s (1 : ℝ)).div
      (width_deriv a h s) hw.ne').const_mul (-(a / 2))
    convert hd' using 1 <;> simp only [F, auxiliary] <;> field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (fun s _ => hd s) ((auxiliary_cont ha hh).intervalIntegrable _ _)]
  have hw0 : width a h 0 = h := by simp [width]
  have hw := width_pos ha hh R
  dsimp only [F]
  rw [hw0]
  have he : -(a / 2) * (1 / h) = -(a / (2 * h)) := by ring
  rw [he]
  have ht : 0 < a / 2 * (1 / width a h R) := by positivity
  linarith

private theorem quadratic_integral {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (R : ℝ) :
    (∫ s in (0 : ℝ)..R, quadratic a h s) =
      a ^ 2 / 2 * Real.log (1 / h) +
      a ^ 2 / 2 * (Real.log (width a h R) + h / width a h R - 1) := by
  let F : ℝ → ℝ := fun s =>
    a ^ 2 / 2 * (Real.log (width a h s) + h / width a h s)
  have hd : ∀ s : ℝ, HasDerivAt F (quadratic a h s) s := by
    intro s
    have hw := width_pos ha hh s
    have hw' := width_deriv a h s
    have hd' := ((hw'.log hw.ne').add
      ((hasDerivAt_const s h).div hw' hw.ne')).const_mul (a ^ 2 / 2)
    convert hd' using 1
    <;> simp only [F, quadratic, width] at *
    <;> field_simp
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (fun s _ => hd s) ((quadratic_cont ha hh).intervalIntegrable _ _)]
  have hw0 : width a h 0 = h := by simp [width]
  dsimp only [F]
  rw [hw0, div_self hh.ne', one_div, Real.log_inv]
  ring

private theorem integral_error {R : ℝ} (hR : 0 ≤ R)
    {f g d : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R)
    (hd : IntervalIntegrable d volume 0 R)
    (h : ∀ s ∈ Icc 0 R, |f s - g s| ≤ d s) :
    |(∫ s in (0 : ℝ)..R, f s) - (∫ s in (0 : ℝ)..R, g s)| ≤
      ∫ s in (0 : ℝ)..R, d s := by
  rw [← intervalIntegral.integral_sub hf hg]
  apply abs_le.mpr
  constructor
  · rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hR hd.neg (hf.sub hg)
      (fun s hs => (abs_le.mp (h s hs)).1)
  · exact intervalIntegral.integral_mono_on hR (hf.sub hg) hd
      (fun s hs => (abs_le.mp (h s hs)).2)

private theorem large_slip_kernel {a h b m s : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hbig : m ^ 2 * h ≤ b) (hs : 0 ≤ s) :
    |model a h 0 b s - 3 * cubic a h s| ≤
      (18 * a) * auxiliary a (m * h) s := by
  have hm0 : 0 < m := by linarith
  have hw := width_pos ha hh s
  have hw' := width_pos ha (mul_pos hm0 hh) s
  have hw₁ : h ≤ width a h s := by
    unfold width
    exact le_add_of_nonneg_right (by positivity)
  have hx : s ^ 2 ≤ a * width a h s := by
    unfold width
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    nlinarith
  have hmh : (m * h) ^ 2 ≤ width a h s * b := by
    calc
      (m * h) ^ 2 = h * (m ^ 2 * h) := by ring
      _ ≤ width a h s * b := mul_le_mul hw₁ hbig (by positivity) hw.le
  have hcomp : width a (m * h) s ^ 2 ≤
      2 * width a h s * (width a h s + 4 * b) := by
    have hu : width a (m * h) s ≤ width a h s + m * h := by
      unfold width
      linarith
    have hu' : width a (m * h) s ^ 2 ≤ (width a h s + m * h) ^ 2 := by
      gcongr
    nlinarith [sq_nonneg (width a h s - m * h), mul_nonneg hw.le hb]
  rw [model, if_pos rfl, add_sub_cancel_left]
  unfold auxiliary
  rw [abs_of_nonneg (by positivity)]
  have hden : 0 < width a h s ^ 2 * (width a h s + 4 * b) := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hden (by positivity)]
  calc
    9 * s ^ 3 * width a (m * h) s ^ 2 ≤
        9 * s ^ 3 * (2 * width a h s * (width a h s + 4 * b)) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = s ^ 2 * (18 * s * width a h s * (width a h s + 4 * b)) := by ring
    _ ≤ a * width a h s * (18 * s * width a h s * (width a h s + 4 * b)) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = 18 * a * s * (width a h s ^ 2 * (width a h s + 4 * b)) := by ring

private theorem small_slip_kernel {a h b m s : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hsmall : b ≤ h / m ^ 2) (hs : 0 ≤ s) :
    |model a h 0 b s - 12 * cubic a h s| ≤ (36 / m) * cubic a h s := by
  have hm0 : 0 < m := by linarith
  have hw := width_pos ha hh s
  have hw₁ : h ≤ width a h s := by
    unfold width
    exact le_add_of_nonneg_right (by positivity)
  have hbm : b * m ≤ h := by
    have hbm' := (le_div_iff₀ (by positivity : 0 < m ^ 2)).mp hsmall
    have hsq : m ≤ m ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsq hb).trans hbm'
  have hd : 0 < width a h s + 4 * b := by positivity
  have he :
      model a h 0 b s - 12 * cubic a h s =
        -(36 * b / (width a h s + 4 * b)) * cubic a h s := by
    rw [model, if_pos rfl]
    unfold cubic
    field_simp
    <;> ring
  have hc : 0 ≤ cubic a h s := by unfold cubic; positivity
  have hk : 36 * b / (width a h s + 4 * b) ≤ 36 / m := by
    rw [div_le_div_iff₀ hd hm0]
    nlinarith
  rw [he, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hk hc

private theorem one_model_estimate {a h b m R R0 r : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hR0 : 0 < R0) (hR : R0 ≤ R)
    (hr : (r = 1 / 4 ∧ m ^ 2 * h ≤ b) ∨ (r = 1 ∧ b ≤ h / m ^ 2)) :
    |h * (∫ s in (0 : ℝ)..R, model a h 0 b s) - r * (3 * a ^ 2)| ≤
      9 * a ^ 2 / m + h * (6 * a ^ 3 / R0 ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hRp := hR0.trans_le hR
  have hc : IntervalIntegrable (cubic a h) volume 0 R :=
    (cubic_cont ha hh).intervalIntegrable _ _
  have hf : IntervalIntegrable (model a h 0 b) volume 0 R :=
    (model_cont ha hh hb).intervalIntegrable _ _
  obtain ⟨hcu, hce⟩ := cubic_bounds ha hh hR0 hR
  rcases hr with ⟨rfl, hbig⟩ | ⟨rfl, hsmall⟩
  · have hd : IntervalIntegrable (auxiliary a (m * h)) volume 0 R :=
      (auxiliary_cont ha (mul_pos hm0 hh)).intervalIntegrable _ _
    have he := integral_error hRp.le hf (hc.const_mul 3) (hd.const_mul (18 * a))
      (fun s hs => large_slip_kernel ha hh hb hm hbig hs.1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
    have he' : |h * (∫ s in (0 : ℝ)..R, model a h 0 b s) -
        h * (3 * ∫ s in (0 : ℝ)..R, cubic a h s)| ≤ 9 * a ^ 2 / m := by
      refine (error_scale hh.le he).trans ?_
      calc
        _ ≤ h * (18 * a * (a / (2 * (m * h)))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (auxiliary_integral ha (mul_pos hm0 hh) R)
              (by positivity)) hh.le
        _ = 9 * a ^ 2 / m := by field_simp; ring
    have he'' : |h * (3 * ∫ s in (0 : ℝ)..R, cubic a h s) -
        1 / 4 * (3 * a ^ 2)| ≤ h * (6 * a ^ 3 / R0 ^ 2) := by
      have ht := error_scale hh.le (error_scale (by norm_num : (0 : ℝ) ≤ 3) hce)
      have hid : h * (3 * (a ^ 2 / (4 * h))) = 1 / 4 * (3 * a ^ 2) := by
        field_simp
        <;> ring
      rw [hid] at ht
      refine ht.trans (mul_le_mul_of_nonneg_left ?_ hh.le)
      field_simp
      <;> nlinarith [pow_pos ha 3]
    exact error_chain he' he''
  · have he := integral_error hRp.le hf (hc.const_mul 12) (hc.const_mul (36 / m))
      (fun s hs => small_slip_kernel ha hh hb hm hsmall hs.1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
    have he' : |h * (∫ s in (0 : ℝ)..R, model a h 0 b s) -
        h * (12 * ∫ s in (0 : ℝ)..R, cubic a h s)| ≤ 9 * a ^ 2 / m := by
      refine (error_scale hh.le he).trans ?_
      calc
        _ ≤ h * (36 / m * (a ^ 2 / (4 * h))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcu (by positivity)) hh.le
        _ = 9 * a ^ 2 / m := by field_simp; ring
    have he'' : |h * (12 * ∫ s in (0 : ℝ)..R, cubic a h s) -
        1 * (3 * a ^ 2)| ≤ h * (6 * a ^ 3 / R0 ^ 2) := by
      have ht := error_scale hh.le (error_scale (by norm_num : (0 : ℝ) ≤ 12) hce)
      have hid : h * (12 * (a ^ 2 / (4 * h))) = 1 * (3 * a ^ 2) := by
        field_simp
        <;> ring
      rw [hid] at ht
      convert ht using 1 <;> ring
    exact error_chain he' he''

private theorem two_model_estimate {a h bi bj R R0 A : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hbi : 0 < bi) (hbj : 0 < bj) (hR0 : 0 < R0)
    (hR : R0 ≤ R) (hA : R ≤ A) :
    |(∫ s in (0 : ℝ)..R, model a h bi bj s) -
        ((bi + bj) / (bi * bj) * (a ^ 2 / 2)) * Real.log (1 / h)| ≤
      ((bi + bj) / (bi * bj) * (a ^ 2 / 2)) *
        (|Real.log (R0 ^ 2 / a)| + |Real.log (1 + A ^ 2 / a)| + 2) := by
  have hRp := hR0.trans_le hR
  have hAp := hRp.trans_le hA
  have hw := width_pos ha hh R
  have hlo : R0 ^ 2 / a ≤ width a h R := by
    unfold width
    have hsq : R0 ^ 2 ≤ R ^ 2 := by gcongr
    exact (div_le_div_of_nonneg_right hsq ha.le).trans
      (le_add_of_nonneg_left hh.le)
  have hhi : width a h R ≤ 1 + A ^ 2 / a := by
    unfold width
    gcongr
  have hlog₁ := Real.log_le_log (by positivity : 0 < R0 ^ 2 / a) hlo
  have hlog₂ := Real.log_le_log hw hhi
  have hr₁ : 0 ≤ h / width a h R := by positivity
  have hr₂ : h / width a h R ≤ 1 := by
    rw [div_le_iff₀ hw, one_mul]
    unfold width
    exact le_add_of_nonneg_right (by positivity)
  have herr :
      |Real.log (width a h R) + h / width a h R - 1| ≤
        |Real.log (R0 ^ 2 / a)| + |Real.log (1 + A ^ 2 / a)| + 2 := by
    have hl := neg_abs_le (Real.log (R0 ^ 2 / a))
    have hu := le_abs_self (Real.log (1 + A ^ 2 / a))
    have hl' := abs_nonneg (Real.log (R0 ^ 2 / a))
    have hu' := abs_nonneg (Real.log (1 + A ^ 2 / a))
    rw [abs_le]
    constructor <;> linarith
  simp only [model, if_neg hbi.ne']
  rw [intervalIntegral.integral_const_mul, quadratic_integral ha hh]
  have he :
      (bi + bj) / (bi * bj) *
          (a ^ 2 / 2 * Real.log (1 / h) +
            a ^ 2 / 2 * (Real.log (width a h R) + h / width a h R - 1)) -
        (bi + bj) / (bi * bj) * (a ^ 2 / 2) * Real.log (1 / h) =
      (bi + bj) / (bi * bj) * (a ^ 2 / 2) *
        (Real.log (width a h R) + h / width a h R - 1) := by ring
  rw [he, abs_mul, abs_of_pos (by positivity :
    0 < (bi + bj) / (bi * bj) * (a ^ 2 / 2))]
  exact mul_le_mul_of_nonneg_left herr (by positivity)

private def bulkTerm {g : Gap} (q : g.Profile) (s : ℝ) : ℝ :=
  2 * Real.pi * s *
    ∫ zt in (-g.zi s - q.zm s)..(g.zj s - q.zm s),
      (2 * zt ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s zt ^ 2)

private def capTerm {g : Gap} (q : g.Profile) (sgn a : ℝ)
    (z : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * s * (a / Real.sqrt (a ^ 2 - s ^ 2)) *
    q.capTraction sgn a s (z s - q.zm s) ^ 2

private def density {g : Gap} (q : g.Profile) (bi bj c : ℝ)
    (k : Bool) (s : ℝ) : ℝ :=
  match k with
  | false => -(1 / (Real.pi * c)) * (Real.pi * s ^ 2 * q.dP s)
  | true =>
    1 / (4 * Real.pi * c ^ 2) * bulkTerm q s +
    bi / (2 * Real.pi * c ^ 2) * capTerm q (-1) g.ai (fun x => -g.zi x) s +
    bj / (2 * Real.pi * c ^ 2) * capTerm q 1 g.aj g.zj s

private theorem continuous_interval {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) : IntervalIntegrable f volume 0 R := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le hR.le]

private theorem lap_continuous {g : Gap} (q : g.Profile) (X : Cutoff)
    {bi bj c : ℝ} (hbi : 0 ≤ bi) (hbj : 0 ≤ bj)
    (hq : ∀ s ∈ Icc 0 g.R,
      q.dP s = -(c * s * X.chi (s / g.R)) / Gap.permeability bi bj (g.H s) ∧
      q.zm s = g.zeff bi bj s) :
    ContinuousOn q.lap (Icc 0 g.R) := by
  let S := Icc (0 : ℝ) g.R
  let Y : ℝ → ℝ := fun s => X.chi (s / g.R)
  let K : ℝ → ℝ := fun s => Gap.permeability bi bj (g.H s)
  let ψ : ℝ → ℝ := fun s => (-c * Y s) / K s
  have hz : (0 : ℝ) ∈ S := ⟨le_rfl, g.R_pos.le⟩
  have hm : MapsTo (fun s : ℝ => s / g.R) S (Icc 0 1) := by
    intro s hs
    exact ⟨div_nonneg hs.1 g.R_pos.le, (div_le_one g.R_pos).mpr hs.2⟩
  have hx : ContinuousOn X.chi (Icc 0 1) :=
    fun s hs => (X.h1 s hs).continuousWithinAt
  have hy : ContinuousOn Y S :=
    hx.comp (show ContinuousOn (fun s : ℝ => s / g.R) S by fun_prop) hm
  have hH : ∀ s ∈ S, 0 < g.H s := by
    intro s hs
    obtain ⟨hi, hj⟩ := q.inside s hs
    unfold Gap.H
    linarith
  have hK : ∀ s ∈ S, 0 < K s := by
    intro s hs
    have hp := hH s hs
    unfold K Gap.permeability
    positivity
  have hHc : ContinuousOn g.H S := by
    unfold Gap.H Gap.zi Gap.zj
    fun_prop
  have hKc : ContinuousOn K S := by
    unfold K Gap.permeability
    apply ContinuousOn.mul
    · fun_prop
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro s hs
        have hp := hH s hs
        positivity
  have hψ : ContinuousOn ψ S :=
    (show ContinuousOn (fun s => -c * Y s) S by fun_prop).div hKc
      (fun s hs => (hK s hs).ne')
  have hdp : EqOn q.dP (fun s => s * ψ s) S := by
    intro s hs
    rw [(hq s hs).1]
    dsimp [ψ, Y, K]
    ring
  have hy' : DifferentiableWithinAt ℝ Y S 0 :=
    (X.h1 _ (hm hz)).differentiableWithinAt.comp 0
      (show DifferentiableWithinAt ℝ (fun s : ℝ => s / g.R) S 0 by fun_prop) hm
  obtain ⟨_, _, hgeom⟩ := Gap.H_bounds g.ai_pos g.aj_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin : 0 < min g.ai g.aj := lt_min g.ai_pos g.aj_pos
  have hH' : DifferentiableWithinAt ℝ g.H S 0 :=
    (hgeom g rfl rfl 0 le_rfl (by positivity)).2.2.2.1.differentiableAt.differentiableWithinAt
  have hK' : DifferentiableWithinAt ℝ K S 0 := by
    unfold K Gap.permeability
    apply DifferentiableWithinAt.mul
    · fun_prop
    · apply DifferentiableWithinAt.div
      · fun_prop
      · fun_prop
      · have hp := hH 0 hz
        positivity
  have hψ' : DifferentiableWithinAt ℝ ψ S 0 :=
    (show DifferentiableWithinAt ℝ (fun s => -c * Y s) S 0 by
      fun_prop).div hK' (hK 0 hz).ne'
  have hd := ((hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.mul
    hψ'.hasDerivWithinAt).congr hdp (hdp hz)
  have hu := uniqueDiffOn_Icc g.R_pos 0 hz
  have he := ((q.hdP 0 hz).derivWithin hu).symm.trans (hd.derivWithin hu)
  have he' : q.ddP 0 = ψ 0 := by simpa using he
  apply (q.cont.add hψ).congr
  intro s hs
  change q.lap s = q.ddP s + ψ s
  by_cases hs₀ : s = 0
  · subst s
    simp [Gap.Profile.lap, he', two_mul]
  · rw [Gap.Profile.lap, if_neg hs₀, hdp hs]
    simp [hs₀]

private def bulkPrimitive (p l u z : ℝ) : ℝ :=
  (2 * p ^ 2 + 2 / 3 * u ^ 2) / 3 * z ^ 3 -
    l * u / 6 * z ^ 4 + l ^ 2 / 30 * z ^ 5

private theorem bulkPrimitive_deriv (p l u z : ℝ) :
    HasDerivAt (bulkPrimitive p l u)
      (2 * z ^ 2 * p ^ 2 + 2 / 3 * (-(z ^ 2 / 2 * l) + z * u) ^ 2) z := by
  have hd := hasDerivAt_id' z
  convert ((((hd.pow 3).const_mul ((2 * p ^ 2 + 2 / 3 * u ^ 2) / 3)).sub
    ((hd.pow 4).const_mul (l * u / 6))).add
      ((hd.pow 5).const_mul (l ^ 2 / 30))) using 1
  all_goals
    first
    | rfl
    | (funext x; simp only [bulkPrimitive, Pi.add_apply, Pi.sub_apply]; ring)
    | (norm_num; ring)

private theorem bulk_formula {g : Gap} (q : g.Profile) (s : ℝ) :
    bulkTerm q s = 2 * Real.pi * s *
      (bulkPrimitive (q.dP s) (q.lap s) (q.dzm s * q.dP s) (g.zj s - q.zm s) -
       bulkPrimitive (q.dP s) (q.lap s) (q.dzm s * q.dP s) (-g.zi s - q.zm s)) := by
  unfold bulkTerm
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := bulkPrimitive (q.dP s) (q.lap s) (q.dzm s * q.dP s))
  · intro z _
    convert bulkPrimitive_deriv (q.dP s) (q.lap s) (q.dzm s * q.dP s) z using 1
    unfold Gap.Profile.excess
    ring
  · apply Continuous.intervalIntegrable
    unfold Gap.Profile.excess
    fun_prop

private theorem radial_terms_continuous {g : Gap} (q : g.Profile)
    (hl : ContinuousOn q.lap (Icc 0 g.R)) :
    ContinuousOn (bulkTerm q) (Icc 0 g.R) ∧
    ContinuousOn (capTerm q (-1) g.ai (fun x => -g.zi x)) (Icc 0 g.R) ∧
    ContinuousOn (capTerm q 1 g.aj g.zj) (Icc 0 g.R) := by
  have hp : ContinuousOn q.dP (Icc 0 g.R) :=
    fun s hs => (q.hdP s hs).continuousWithinAt
  have hz : ContinuousOn q.zm (Icc 0 g.R) :=
    fun s hs => (q.hzm s hs).continuousWithinAt
  have hdz := q.cont_dzm
  have hi : Continuous g.zi := by unfold Gap.zi; fun_prop
  have hj : Continuous g.zj := by unfold Gap.zj; fun_prop
  have hcap (a : ℝ) (ha : g.R < a) (z : ℝ → ℝ) (hc : Continuous z) (sgn : ℝ) :
      ContinuousOn (capTerm q sgn a z) (Icc 0 g.R) := by
    have hfac : ContinuousOn (fun s => a / Real.sqrt (a ^ 2 - s ^ 2))
        (Icc 0 g.R) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro s hs
        have hsa : s < a := hs.2.trans_lt ha
        have h₁ : 0 < a - s := by linarith
        have h₂ : 0 < a + s := by linarith [hs.1]
        have hsq : 0 < a ^ 2 - s ^ 2 := by nlinarith [mul_pos h₁ h₂]
        exact (Real.sqrt_pos.2 hsq).ne'
    unfold capTerm Gap.Profile.capTraction Gap.Profile.excess
    fun_prop
  refine ⟨?_, hcap _ g.R_lt_ai _ hi.neg _, hcap _ g.R_lt_aj _ hj _⟩
  have he : bulkTerm q = fun s => 2 * Real.pi * s *
      (bulkPrimitive (q.dP s) (q.lap s) (q.dzm s * q.dP s) (g.zj s - q.zm s) -
       bulkPrimitive (q.dP s) (q.lap s) (q.dzm s * q.dP s) (-g.zi s - q.zm s)) :=
    funext (bulk_formula q)
  rw [he]
  unfold bulkPrimitive
  fun_prop

private theorem moment_integral {g : Gap} (q : g.Profile) (X : Cutoff)
    {μ bi bj c : ℝ} (hμ : 0 < μ) (hbi : 0 ≤ bi) (hbj : 0 ≤ bj) (hc : 0 < c)
    (hq : ∀ s ∈ Icc 0 g.R,
      q.dP s = -(c * s * X.chi (s / g.R)) / Gap.permeability bi bj (g.H s) ∧
      q.zm s = g.zeff bi bj s) (k : Bool) :
    IntervalIntegrable (density q bi bj c k) volume 0 g.R ∧
    moment q μ bi bj c k = ∫ s in (0 : ℝ)..g.R, density q bi bj c k s := by
  have hπ := Real.pi_pos
  cases k with
  | false =>
    constructor
    · have hp : ContinuousOn q.dP (Icc 0 g.R) :=
        fun s hs => (q.hdP s hs).continuousWithinAt
      apply continuous_interval g.R_pos
      change ContinuousOn
        (fun s => -(1 / (Real.pi * c)) * (Real.pi * s ^ 2 * q.dP s)) (Icc 0 g.R)
      fun_prop
    · simp only [moment, density]
      rw [q.force_eq, intervalIntegral.integral_const_mul]
      ring
  | true =>
    obtain ⟨hu, hi, hj⟩ :=
      radial_terms_continuous q (lap_continuous q X hbi hbj hq)
    have h₁ := (continuous_interval g.R_pos hu).const_mul (1 / (4 * Real.pi * c ^ 2))
    have h₂ := (continuous_interval g.R_pos hi).const_mul (bi / (2 * Real.pi * c ^ 2))
    have h₃ := (continuous_interval g.R_pos hj).const_mul (bj / (2 * Real.pi * c ^ 2))
    refine ⟨(h₁.add h₂).add h₃, ?_⟩
    simp only [moment, density]
    rw [intervalIntegral.integral_add (h₁.add h₂) h₃,
      intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      q.compliance_radial hμ hbi hbj]
    have halg (u i j : ℝ) :
        μ * (1 / (2 * μ) * u + bi / μ * i + bj / μ * j) /
            (2 * Real.pi * c ^ 2) =
          1 / (4 * Real.pi * c ^ 2) * u +
            bi / (2 * Real.pi * c ^ 2) * i +
            bj / (2 * Real.pi * c ^ 2) * j := by
      field_simp
      <;> ring
    exact halg
      (∫ s in (0 : ℝ)..g.R, bulkTerm q s)
      (∫ s in (0 : ℝ)..g.R, capTerm q (-1) g.ai (fun x => -g.zi x) s)
      (∫ s in (0 : ℝ)..g.R, capTerm q 1 g.aj g.zj s)

private theorem remainder_integral {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    IntervalIntegrable (fun s : ℝ => 1 / (d + s) ^ 2) volume 0 R ∧
    (∫ s in (0 : ℝ)..R, 1 / (d + s) ^ 2) ≤ 1 / d := by
  have hc : ContinuousOn (fun s : ℝ => 1 / (d + s) ^ 2) (Icc 0 R) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro s hs
      have hs' := hs.1
      positivity
  have hi := continuous_interval hR hc
  refine ⟨hi, ?_⟩
  let F : ℝ → ℝ := fun s => -(1 / (d + s))
  have hder : ∀ s ∈ uIcc (0 : ℝ) R, HasDerivAt F (1 / (d + s) ^ 2) s := by
    rw [uIcc_of_le hR.le]
    intro s hs
    have hs' := hs.1
    have hds : 0 < d + s := by positivity
    convert ((hasDerivAt_const s (1 : ℝ)).div
      ((hasDerivAt_id' s).const_add d) hds.ne').neg using 1
    all_goals first | rfl | (funext x; rfl) | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi]
  simp only [F, add_zero]
  have hp : 0 < 1 / (d + R) := by positivity
  linarith

private theorem permeability_lower {i j H : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hH : 0 < H) :
    H ^ 3 / 12 ≤ Gap.permeability i j H := by
  have hd : 0 < H + i + j := by positivity
  unfold Gap.permeability
  rw [← mul_div_assoc, le_div_iff₀ hd]
  have h₁ : 0 ≤ H ^ 3 * i := by positivity
  have h₂ : 0 ≤ H ^ 3 * j := by positivity
  have h₃ : 0 ≤ H ^ 2 * i * j := by positivity
  nlinarith

private theorem permeability_pos {i j H : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hH : 0 < H) :
    0 < Gap.permeability i j H :=
  lt_of_lt_of_le (by positivity) (permeability_lower hi hj hH)

private theorem permeability_one {j H : ℝ} (hj : 0 ≤ j) (hH : 0 < H) :
    1 / Gap.permeability 0 j H =
      3 / H ^ 3 + 9 / (H ^ 2 * (H + 4 * j)) := by
  have hd : 0 < H + j := by positivity
  have hn : 0 < H + 4 * j := by positivity
  have he : Gap.permeability 0 j H = H ^ 3 / 12 * ((H + 4 * j) / (H + j)) := by
    unfold Gap.permeability
    simp only [add_zero, zero_add, mul_zero, zero_mul]
    ring
  rw [he]
  field_simp
  <;> ring

private theorem permeability_two {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) :
    H ^ 2 / Gap.permeability i j H - (i + j) / (i * j) =
      H * ((12 - (i + j) / (i * j) * (H + 4 * (i + j))) /
        (H ^ 2 + 4 * H * (i + j) + 12 * i * j)) := by
  have hd : 0 < H + i + j := by positivity
  have hn : 0 < H ^ 2 + 4 * H * (i + j) + 12 * i * j := by positivity
  unfold Gap.permeability
  field_simp
  <;> ring

private def permeabilitySlope (i j H : ℝ) : ℝ :=
  2 + (2 * H ^ 2 + 4 * H * (i + j)) /
    (H ^ 2 + 4 * H * (i + j) + 12 * i * j) - H / (H + i + j)

private theorem permeabilitySlope_bounds {i j H : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hH : 0 < H) :
    1 ≤ permeabilitySlope i j H ∧ permeabilitySlope i j H ≤ 4 := by
  have hd : 0 < H + i + j := by positivity
  have hn : 0 < H ^ 2 + 4 * H * (i + j) + 12 * i * j := by positivity
  have h₁ : 0 ≤ (2 * H ^ 2 + 4 * H * (i + j)) /
      (H ^ 2 + 4 * H * (i + j) + 12 * i * j) := by positivity
  have h₂ : (2 * H ^ 2 + 4 * H * (i + j)) /
      (H ^ 2 + 4 * H * (i + j) + 12 * i * j) ≤ 2 := by
    rw [div_le_iff₀ hn]
    nlinarith [mul_nonneg hH.le (add_nonneg hi hj), mul_nonneg hi hj]
  have h₃ : 0 ≤ H / (H + i + j) := by positivity
  have h₄ : H / (H + i + j) ≤ 1 := by
    rw [div_le_iff₀ hd]
    linarith
  unfold permeabilitySlope
  constructor <;> linarith

private theorem permeability_deriv {i j H : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hH : 0 < H) :
    HasDerivAt (Gap.permeability i j)
      (Gap.permeability i j H / H * permeabilitySlope i j H) H := by
  have hd : 0 < H + i + j := by positivity
  have hn : 0 < H ^ 2 + 4 * H * (i + j) + 12 * i * j := by positivity
  have hx := hasDerivAt_id' H
  have hnum := ((hx.pow 2).add ((hx.const_mul 4).mul_const (i + j))).add_const
    (12 * i * j)
  have hden := (hx.add_const i).add_const j
  have hv := ((hx.pow 2).div_const 12).mul (hnum.div hden hd.ne')
  convert hv using 1
  all_goals
    first
    | rfl
    | (norm_num [Gap.permeability, permeabilitySlope, Pi.pow_apply, Pi.add_apply,
         Pi.div_apply]
       field_simp
       <;> ring)

private def shiftSlope (i j H : ℝ) : ℝ :=
  (j - i) / (H + i + j) * (1 - H / (H + i + j))

private theorem shiftSlope_bound {i j H : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hH : 0 < H) :
    |shiftSlope i j H| ≤ 1 := by
  have hd : 0 < H + i + j := by positivity
  have h₁ : |(j - i) / (H + i + j)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> linarith
  have h₂ : |1 - H / (H + i + j)| ≤ 1 := by
    have h₃ : H / (H + i + j) ≤ 1 := by
      rw [div_le_iff₀ hd]
      linarith
    have h₄ : 0 ≤ H / (H + i + j) := by positivity
    rw [abs_le]
    constructor <;> linarith
  unfold shiftSlope
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one).trans (by norm_num)

private theorem zeff_deriv {g : Gap} {i j s d m : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hH : 0 < g.H s)
    (hd : HasDerivAt g.H d s) (hm : HasDerivAt g.zmid m s) :
    HasDerivAt (g.zeff i j) (m + d / 2 * shiftSlope i j (g.H s)) s := by
  have hp : 0 < g.H s + i + j := by positivity
  have hden := (hd.add_const i).add_const j
  have hv := hm.add ((hd.div_const 2).mul
    ((hasDerivAt_const s (j - i)).div hden hp.ne'))
  convert hv using 1
  all_goals
    first
    | rfl
    | (simp only [shiftSlope, Pi.add_apply, Pi.div_apply]
       field_simp
       <;> ring)
    | (unfold shiftSlope; field_simp; ring)

private theorem profile_derivatives {g : Gap} (q : g.Profile) (X : Cutoff)
    {i j c s d m : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : s ∈ Icc 0 g.R) (hH : 0 < g.H s)
    (hd : HasDerivAt g.H d s) (hm : HasDerivAt g.zmid m s)
    (hq : ∀ t ∈ Icc 0 g.R,
      q.dP t = -(c * t * X.chi (t / g.R)) / Gap.permeability i j (g.H t) ∧
      q.zm t = g.zeff i j t) :
    q.dzm s = m + d / 2 * shiftSlope i j (g.H s) ∧
    q.lap s = -(c * (2 * X.chi (s / g.R) + s / g.R * X.dchi (s / g.R) -
      X.chi (s / g.R) * (s * d / g.H s) * permeabilitySlope i j (g.H s))) /
        Gap.permeability i j (g.H s) := by
  have hu := uniqueDiffOn_Icc g.R_pos s hs
  have hz := (zeff_deriv hi hj hH hd hm).hasDerivWithinAt.congr
    (fun t ht => (hq t ht).2) (hq s hs).2
  have hz' := ((q.hzm s hs).derivWithin hu).symm.trans (hz.derivWithin hu)
  refine ⟨hz', ?_⟩
  have hK := permeability_pos hi hj hH
  have hR := g.R_pos
  have hmap : MapsTo (fun t : ℝ => t / g.R) (Icc 0 g.R) (Icc 0 1) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hR.le, (div_le_one hR).mpr ht.2⟩
  have hx : HasDerivWithinAt (fun t => X.chi (t / g.R))
      (X.dchi (s / g.R) * (1 / g.R)) (Icc 0 g.R) s := by
    convert (X.h1 _ (hmap hs)).comp s
      ((hasDerivAt_id' s).div_const g.R).hasDerivWithinAt hmap using 1
    all_goals first | rfl | ring
  have hk := (permeability_deriv hi hj hH).comp s hd
  have hp := ((((hasDerivAt_id' s).const_mul c).hasDerivWithinAt.mul hx).neg.div
    hk.hasDerivWithinAt hK.ne').congr
      (fun t ht => (hq t ht).1) (hq s hs).1
  have he := ((q.hdP s hs).derivWithin hu).symm.trans (hp.derivWithin hu)
  have he' : q.ddP s =
      -(c * (X.chi (s / g.R) + s / g.R * X.dchi (s / g.R) -
        X.chi (s / g.R) * (s * d / g.H s) * permeabilitySlope i j (g.H s))) /
          Gap.permeability i j (g.H s) := by
    rw [he]
    simp only [Function.comp_apply, Pi.neg_apply, Pi.mul_apply]
    field_simp
    <;> ring
  by_cases hs₀ : s = 0
  · subst s
    rw [Gap.Profile.lap, if_pos rfl, he']
    ring
  · rw [Gap.Profile.lap, if_neg hs₀, he', (hq s hs).1]
    field_simp
    <;> ring

private theorem cutoff_bounds (X : Cutoff) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      |X.chi t| ≤ C ∧ |X.dchi t| ≤ C ∧ |X.chi t - 1| ≤ C * t := by
  have hc : ContinuousOn X.chi (Icc 0 1) :=
    fun t ht => (X.h1 t ht).continuousWithinAt
  have hd : ContinuousOn X.dchi (Icc 0 1) :=
    fun t ht => (X.h2 t ht).continuousWithinAt
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, hz⟩) (hc.abs.add hd.abs)
  let C := |X.chi x| + |X.dchi x| + 1
  have hC : 0 < C := by unfold C; positivity
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, |X.chi t| ≤ C ∧ |X.dchi t| ≤ C := by
    intro t ht
    have h := hmax ht
    change |X.chi t| + |X.dchi t| ≤ |X.chi x| + |X.dchi x| at h
    unfold C
    constructor <;> linarith [abs_nonneg (X.chi t), abs_nonneg (X.dchi t)]
  refine ⟨C, hC, ?_⟩
  intro t ht
  refine ⟨(hbound t ht).1, (hbound t ht).2, ?_⟩
  have hb : ∀ y ∈ Icc (0 : ℝ) 1, ‖X.dchi y‖ ≤ C := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact (hbound y hy).2
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    X.h1 hb hz ht
  simpa only [Real.norm_eq_abs, X.zero, sub_zero, abs_of_nonneg ht.1] using h

private theorem normalized_heights {g : Gap} (q : g.Profile)
    {i j s : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : s ∈ Icc 0 g.R) (hH : 0 < g.H s)
    (hz : q.zm s = g.zeff i j s) :
    let u := (-g.zi s - q.zm s) / g.H s
    let v := (g.zj s - q.zm s) / g.H s;
    (-1 : ℝ) ≤ u ∧ u ≤ 0 ∧ 0 ≤ v ∧ v ≤ 1 ∧
    (g.H s ^ 3 / Gap.permeability i j (g.H s)) * ((v ^ 3 - u ^ 3) / 3) +
      i * g.H s ^ 2 / Gap.permeability i j (g.H s) * u ^ 2 +
      j * g.H s ^ 2 / Gap.permeability i j (g.H s) * v ^ 2 = 1 := by
  let H := g.H s
  let K := Gap.permeability i j H
  let t := H / 2 * ((j - i) / (H + i + j))
  let u := (-g.zi s - q.zm s) / H
  let v := (g.zj s - q.zm s) / H
  have hHp : 0 < H := hH
  have hK : 0 < K := permeability_pos hi hj hHp
  have hwidth : g.zi s + g.zj s = H := rfl
  obtain ⟨h₁, h₂⟩ := q.inside s hs
  have hu : H * u = -g.zi s - q.zm s := mul_div_cancel₀ _ hHp.ne'
  have hv : H * v = g.zj s - q.zm s := mul_div_cancel₀ _ hHp.ne'
  have hshift : q.zm s = (g.zj s - g.zi s) / 2 + t := hz
  have hi' : -(H / 2) - t = H * u := by linarith
  have hj' : H / 2 - t = H * v := by linarith
  have he := permeability_square hi hj hHp t
  rw [show H / 2 * ((j - i) / (H + i + j)) = t from rfl,
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    hi', hj', integral_pow] at he
  change -1 ≤ u ∧ u ≤ 0 ∧ 0 ≤ v ∧ v ≤ 1 ∧
    H ^ 3 / K * ((v ^ 3 - u ^ 3) / 3) +
      i * H ^ 2 / K * u ^ 2 + j * H ^ 2 / K * v ^ 2 = 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold u
    rw [le_div_iff₀ hHp]
    linarith
  · unfold u
    rw [div_le_iff₀ hHp]
    linarith
  · unfold v
    rw [le_div_iff₀ hHp]
    linarith
  · unfold v
    rw [div_le_iff₀ hHp]
    linarith
  · have hval : ((H * v) ^ 3 - (H * u) ^ 3) / 3 +
        i * (H * u) ^ 2 + j * (H * v) ^ 2 = K := by
      norm_num at he
      exact he
    calc
      _ = (((H * v) ^ 3 - (H * u) ^ 3) / 3 +
          i * (H * u) ^ 2 + j * (H * v) ^ 2) / K := by ring
      _ = 1 := by rw [hval, div_self hK.ne']

private def bulkTail (l v z : ℝ) : ℝ :=
  v ^ 2 / 9 * z ^ 3 - l * v / 12 * z ^ 4 + l ^ 2 / 60 * z ^ 5

private theorem bulk_piece {H K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (s p l v z : ℝ) :
    1 / (4 * Real.pi * c ^ 2) * (2 * Real.pi * s *
      bulkPrimitive (-(c * s * p) / K) (-(c * l) / K) (-(c * H * v) / K) (H * z)) =
      s ^ 3 / K * (H ^ 3 / K * (z ^ 3 / 3)) * p ^ 2 +
      s * (H ^ 2 / K) * (H ^ 3 / K) * bulkTail l v z := by
  have hp := Real.pi_pos
  unfold bulkPrimitive bulkTail
  field_simp
  <;> ring

private def capCorrection (a σ s r p l v z : ℝ) : ℝ :=
  Real.sqrt (1 - (s / a) ^ 2) / a * (-(z / 2 * l) + v) -
    2 * σ * p * r / a ^ 2

private def capTail (a σ s r H p l v z : ℝ) : ℝ :=
  let w := Real.sqrt (a ^ 2 - s ^ 2)
  let d := capCorrection a σ s r p l v z
  r / (w * (a + w)) * p ^ 2 + a / w * (2 * σ * p * d + H * d ^ 2)

private theorem cap_area {a s H : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hsa : s < a)
    (hH : 0 < H) :
    a / Real.sqrt (a ^ 2 - s ^ 2) =
      1 + H * ((s ^ 2 / H) /
        (Real.sqrt (a ^ 2 - s ^ 2) * (a + Real.sqrt (a ^ 2 - s ^ 2)))) := by
  have hsq : 0 < a ^ 2 - s ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hsa) (add_pos_of_pos_of_nonneg ha hs)]
  have hw := Real.sqrt_pos.mpr hsq
  have hw' := Real.sq_sqrt hsq.le
  have hp : 0 < a + Real.sqrt (a ^ 2 - s ^ 2) := by positivity
  field_simp
  <;> nlinarith

private theorem cap_square {a s H : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hsa : s < a)
    (hH : 0 < H) (σ p l v z : ℝ) (hσ : σ = -1 ∨ σ = 1) :
    a / Real.sqrt (a ^ 2 - s ^ 2) *
      (σ * p + H * capCorrection a σ s (s ^ 2 / H) p l v z) ^ 2 =
    p ^ 2 + H * capTail a σ s (s ^ 2 / H) H p l v z := by
  let d := capCorrection a σ s (s ^ 2 / H) p l v z
  let w := Real.sqrt (a ^ 2 - s ^ 2)
  have he : (σ * p + H * d) ^ 2 = p ^ 2 + H * (2 * σ * p * d + H * d ^ 2) := by
    rcases hσ with rfl | rfl <;> ring
  have hw : a / w = 1 + H * ((s ^ 2 / H) / (w * (a + w))) :=
    cap_area ha hs hsa hH
  change a / w * (σ * p + H * d) ^ 2 =
    p ^ 2 + H * ((s ^ 2 / H) / (w * (a + w)) * p ^ 2 +
      a / w * (2 * σ * p * d + H * d ^ 2))
  rw [he, mul_add, hw]
  ring

private theorem cap_piece {g : Gap} (q : g.Profile)
    {a s H K c : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hsa : s < a)
    (hH : 0 < H) (hK : 0 < K) (hc : 0 < c)
    (b σ p l v z : ℝ) (hσ : σ = -1 ∨ σ = 1)
    (hp : q.dP s = -(c * s * p) / K)
    (hl : q.lap s = -(c * l) / K)
    (hv : q.dzm s * q.dP s = -(c * H * v) / K) :
    b / (2 * Real.pi * c ^ 2) *
      (2 * Real.pi * s * (a / Real.sqrt (a ^ 2 - s ^ 2)) *
        q.capTraction σ a s (H * z) ^ 2) =
    s ^ 3 / K * (b * H ^ 2 / K * z ^ 2) * p ^ 2 +
      s * (H ^ 2 / K) * (s ^ 2 / H) * (b * H ^ 2 / K * z ^ 2) *
        capTail a σ s (s ^ 2 / H) H p l v z := by
  have hπ := Real.pi_pos
  have he : q.excess s (H * z) =
      -(c * H ^ 2 / K) * z * (-(z / 2 * l) + v) := by
    unfold Gap.Profile.excess
    rw [mul_assoc (H * z) (q.dzm s) (q.dP s), hv, hl]
    ring
  have ht : q.capTraction σ a s (H * z) =
      -(c * s * H * z / K) *
        (σ * p + H * capCorrection a σ s (s ^ 2 / H) p l v z) := by
    unfold Gap.Profile.capTraction
    rw [he, hp]
    unfold capCorrection
    field_simp
    <;> ring
  rw [ht, mul_pow]
  have hsq := cap_square ha hs hsa hH σ p l v z hσ
  calc
    _ = s ^ 3 / K * (b * H ^ 2 / K * z ^ 2) *
        (a / Real.sqrt (a ^ 2 - s ^ 2) *
          (σ * p + H * capCorrection a σ s (s ^ 2 / H) p l v z) ^ 2) := by
      field_simp
      <;> ring
    _ = _ := by
      rw [hsq]
      field_simp
      <;> ring

private theorem compliance_decomposition {g : Gap} (q : g.Profile)
    {i j c s p l v : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hc : 0 < c)
    (hs : s ∈ Icc 0 g.R) (hH : 0 < g.H s)
    (hz : q.zm s = g.zeff i j s)
    (hp : q.dP s = -(c * s * p) / Gap.permeability i j (g.H s))
    (hl : q.lap s = -(c * l) / Gap.permeability i j (g.H s))
    (hv : q.dzm s * q.dP s = -(c * g.H s * v) / Gap.permeability i j (g.H s)) :
    let H := g.H s
    let K := Gap.permeability i j H
    let u := (-g.zi s - q.zm s) / H
    let w := (g.zj s - q.zm s) / H
    density q i j c true s =
      s ^ 3 / K * p ^ 2 +
      s * (H ^ 2 / K) *
        (H ^ 3 / K * (bulkTail l v w - bulkTail l v u) +
         (s ^ 2 / H) * (i * H ^ 2 / K * u ^ 2) *
           capTail g.ai (-1) s (s ^ 2 / H) H p l v u +
         (s ^ 2 / H) * (j * H ^ 2 / K * w ^ 2) *
           capTail g.aj 1 s (s ^ 2 / H) H p l v w) := by
  let H := g.H s
  let K := Gap.permeability i j H
  let u := (-g.zi s - q.zm s) / H
  let w := (g.zj s - q.zm s) / H
  have hHp : 0 < H := hH
  have hK : 0 < K := permeability_pos hi hj hH
  have hu : -g.zi s - q.zm s = H * u := (mul_div_cancel₀ _ hHp.ne').symm
  have hw : g.zj s - q.zm s = H * w := (mul_div_cancel₀ _ hHp.ne').symm
  have hbal : H ^ 3 / K * ((w ^ 3 - u ^ 3) / 3) +
      i * H ^ 2 / K * u ^ 2 + j * H ^ 2 / K * w ^ 2 = 1 :=
    (normalized_heights q hi hj hs hH hz).2.2.2.2
  have hbu := bulk_piece (H := H) hK hc s p l v u
  have hbw := bulk_piece (H := H) hK hc s p l v w
  have hci := cap_piece q g.ai_pos hs.1 (hs.2.trans_lt g.R_lt_ai)
    hHp hK hc i (-1) p l v u (Or.inl rfl) hp hl hv
  have hcj := cap_piece q g.aj_pos hs.1 (hs.2.trans_lt g.R_lt_aj)
    hHp hK hc j 1 p l v w (Or.inr rfl) hp hl hv
  simp only [density, bulk_formula, capTerm]
  conv_lhs => rw [hu, hw, hci, hcj, hv, hp, hl]
  change 1 / (4 * Real.pi * c ^ 2) *
      (2 * Real.pi * s *
        (bulkPrimitive (-(c * s * p) / K) (-(c * l) / K) (-(c * H * v) / K) (H * w) -
         bulkPrimitive (-(c * s * p) / K) (-(c * l) / K) (-(c * H * v) / K) (H * u))) +
      _ + _ = s ^ 3 / K * p ^ 2 +
        s * (H ^ 2 / K) *
          (H ^ 3 / K * (bulkTail l v w - bulkTail l v u) +
           (s ^ 2 / H) * (i * H ^ 2 / K * u ^ 2) *
             capTail g.ai (-1) s (s ^ 2 / H) H p l v u +
           (s ^ 2 / H) * (j * H ^ 2 / K * w ^ 2) *
             capTail g.aj 1 s (s ^ 2 / H) H p l v w)
  rw [mul_sub, mul_sub, hbw, hbu]
  linear_combination (s ^ 3 / K * p ^ 2) * hbal

private theorem force_decomposition {g : Gap} (q : g.Profile)
    {i j c s p : ℝ} (hc : 0 < c)
    (hp : q.dP s = -(c * s * p) / Gap.permeability i j (g.H s)) :
    density q i j c false s = s ^ 3 / Gap.permeability i j (g.H s) * p := by
  have hπ := Real.pi_pos
  rw [density, hp]
  field_simp
  <;> ring

private theorem model_one_difference {a h j s H : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hj : 0 ≤ j) (hH : 0 < H) :
    let U := width a h s
    s ^ 3 / Gap.permeability 0 j H - model a h 0 j s =
      s * (s ^ 2 / H) * (U / H) * ((H - U) / U ^ 2) / H *
        (9 * (U / H) * (H / (H + 4 * j)) * (4 * j / (U + 4 * j)) -
         ((H / U) ^ 2 + H / U + 1) * (3 + 9 * (U / (U + 4 * j)))) := by
  let U := width a h s
  have hU : 0 < U := width_pos ha hh s
  have h₁ : 0 < H + 4 * j := by positivity
  have h₂ : 0 < U + 4 * j := by positivity
  rw [model, if_pos rfl, cubic]
  rw [show s ^ 3 / Gap.permeability 0 j H =
    s ^ 3 * (1 / Gap.permeability 0 j H) by ring, permeability_one hj hH]
  change s ^ 3 * (3 / H ^ 3 + 9 / (H ^ 2 * (H + 4 * j))) -
    (3 * (s ^ 3 / U ^ 3) + 9 * (s ^ 3 / (U ^ 2 * (U + 4 * j)))) =
      s * (s ^ 2 / H) * (U / H) * ((H - U) / U ^ 2) / H *
        (9 * (U / H) * (H / (H + 4 * j)) * (4 * j / (U + 4 * j)) -
         ((H / U) ^ 2 + H / U + 1) * (3 + 9 * (U / (U + 4 * j))))
  field_simp
  <;> ring

private theorem model_two_difference {a h i j s H : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) :
    let U := width a h s
    let J := (i + j) / (i * j)
    s ^ 3 / Gap.permeability i j H - model a h i j s =
      s * (s ^ 2 / H) *
        ((12 - J * (H + 4 * (i + j))) / (H ^ 2 + 4 * H * (i + j) + 12 * i * j) -
          (U / H) * ((H - U) / U ^ 2) * (H / U + 1) * J) := by
  let U := width a h s
  let J := (i + j) / (i * j)
  let K := Gap.permeability i j H
  have hU : 0 < U := width_pos ha hh s
  have hK : 0 < K := permeability_pos hi.le hj.le hH
  have he : H ^ 2 / K - J =
      H * ((12 - J * (H + 4 * (i + j))) /
        (H ^ 2 + 4 * H * (i + j) + 12 * i * j)) :=
    permeability_two hi hj hH
  rw [model, if_neg hi.ne', quadratic]
  change s ^ 3 / K - J * (s ^ 3 / U ^ 2) =
    s * (s ^ 2 / H) *
      ((12 - J * (H + 4 * (i + j))) / (H ^ 2 + 4 * H * (i + j) + 12 * i * j) -
        (U / H) * ((H - U) / U ^ 2) * (H / U + 1) * J)
  have hsub :
      (12 - J * (H + 4 * (i + j))) / (H ^ 2 + 4 * H * (i + j) + 12 * i * j) =
        (H ^ 2 / K - J) / H := by
    rw [he, mul_div_cancel_left₀ _ hH.ne']
  rw [hsub]
  field_simp
  <;> ring

private theorem geometry_ratios {a h s H G : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hG : 0 < G)
    (hlo : width a h s ≤ H)
    (hhi : H ≤ width a h s + G * s ^ 4) :
    0 < H ∧ 0 ≤ s ^ 2 / H ∧ s ^ 2 / H ≤ a ∧
    0 ≤ width a h s / H ∧ width a h s / H ≤ 1 ∧
    0 ≤ (H - width a h s) / width a h s ^ 2 ∧
    (H - width a h s) / width a h s ^ 2 ≤ G * a ^ 2 := by
  let U := width a h s
  have hU : 0 < U := width_pos ha hh s
  have hH := hU.trans_le hlo
  have hsa : s ^ 2 ≤ a * U := by
    unfold U width
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    nlinarith
  have hs₄ : s ^ 4 ≤ (a * U) ^ 2 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (a * U) ^ 2 := by gcongr
  refine ⟨hH, div_nonneg (sq_nonneg _) hH.le, ?_,
    div_nonneg hU.le hH.le, (div_le_one hH).mpr hlo,
    div_nonneg (sub_nonneg.mpr hlo) (sq_nonneg _), ?_⟩
  · rw [div_le_iff₀ hH]
    exact hsa.trans (mul_le_mul_of_nonneg_left hlo ha.le)
  · rw [div_le_iff₀ (pow_pos hU 2)]
    have he := mul_le_mul_of_nonneg_left hs₄ hG.le
    change H - U ≤ G * a ^ 2 * U ^ 2
    change H ≤ U + G * s ^ 4 at hhi
    nlinarith

private theorem cap_radius_bounds {a ρ s : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hs : 0 ≤ s) (hs' : s ≤ (1 - ρ) * a) :
    0 < Real.sqrt (a ^ 2 - ((1 - ρ) * a) ^ 2) ∧
    Real.sqrt (a ^ 2 - ((1 - ρ) * a) ^ 2) ≤ Real.sqrt (a ^ 2 - s ^ 2) ∧
    Real.sqrt (1 - (s / a) ^ 2) ≤ 1 := by
  have h₁ : 0 ≤ (1 - ρ) * a := by positivity
  have h₂ : (1 - ρ) * a < a := by nlinarith
  have h₃ : 0 < a ^ 2 - ((1 - ρ) * a) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h₂) (add_pos_of_pos_of_nonneg ha h₁)]
  have h₄ : s ^ 2 ≤ ((1 - ρ) * a) ^ 2 := by gcongr
  refine ⟨Real.sqrt_pos.mpr h₃, Real.sqrt_le_sqrt (by linarith), ?_⟩
  exact (Real.sqrt_le_sqrt (show 1 - (s / a) ^ 2 ≤ 1 by
    linarith [sq_nonneg (s / a)])).trans (by simp)

-- Uniform bounds on the normalized factors.
private def UniformBound {ι : Type} (f : ι → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, |f x| ≤ C

private theorem ub_const {ι : Type} (a : ℝ) :
    UniformBound (fun _ : ι => a) :=
  ⟨|a|, fun _ => le_rfl⟩

private theorem ub_add {ι : Type} {f g : ι → ℝ}
    (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun x => f x + g x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

private theorem ub_sub {ι : Type} {f g : ι → ℝ}
    (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun x => f x - g x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun x => (abs_sub _ _).trans (add_le_add (hA x) (hB x))⟩

private theorem ub_mul {ι : Type} {f g : ι → ℝ}
    (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun x => f x * g x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A * B, ?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))

private theorem ub_neg {ι : Type} {f : ι → ℝ} (hf : UniformBound f) :
    UniformBound (fun x => -f x) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, fun x => by rw [abs_neg]; exact hA x⟩

private theorem ub_pow {ι : Type} {f : ι → ℝ} (n : ℕ) (hf : UniformBound f) :
    UniformBound (fun x => f x ^ n) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A ^ n, ?_⟩
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hA x) n

private theorem ub_div_const {ι : Type} {f : ι → ℝ} (a : ℝ)
    (hf : UniformBound f) : UniformBound (fun x => f x / a) := by
  simpa only [div_eq_mul_inv] using ub_mul hf (ub_const a⁻¹)

private theorem ub_div {ι : Type} {f g : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (hf : UniformBound f) (hg : ∀ x, a ≤ g x) :
    UniformBound (fun x => f x / g x) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨A / a, ?_⟩
  intro x
  have hp := ha.trans_le (hg x)
  rw [abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (hA x) hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hA x)) ha (hg x))

private theorem ub_interval {ι : Type} {f : ι → ℝ} (A : ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ A) : UniformBound f := by
  refine ⟨A, ?_⟩
  intro x
  rw [abs_of_nonneg (h x).1]
  exact (h x).2

private theorem ub_congr {ι : Type} {f g : ι → ℝ}
    (hf : UniformBound f) (h : ∀ x, g x = f x) : UniformBound g :=
  (funext h).symm ▸ hf

private theorem ub_bulkTail {ι : Type} {l v z : ι → ℝ}
    (hl : UniformBound l) (hv : UniformBound v) (hz : UniformBound z) :
    UniformBound (fun x => bulkTail (l x) (v x) (z x)) := by
  exact ub_add
    (ub_sub (ub_mul (ub_div_const 9 (ub_pow 2 hv)) (ub_pow 3 hz))
      (ub_mul (ub_div_const 12 (ub_mul hl hv)) (ub_pow 4 hz)))
    (ub_mul (ub_div_const 60 (ub_pow 2 hl)) (ub_pow 5 hz))

private theorem ub_capTail {ι : Type} {a ρ : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hρ' : ρ < 1) (σ : ℝ)
    {s r H p l v z : ι → ℝ}
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ (1 - ρ) * a)
    (hr : UniformBound r) (hH : UniformBound H) (hp : UniformBound p)
    (hl : UniformBound l) (hv : UniformBound v) (hz : UniformBound z) :
    UniformBound (fun x => capTail a σ (s x) (r x) (H x) (p x) (l x) (v x) (z x)) := by
  let w := fun x => Real.sqrt (a ^ 2 - s x ^ 2)
  let w₀ := Real.sqrt (a ^ 2 - ((1 - ρ) * a) ^ 2)
  have hw₀ : 0 < w₀ := by
    have ht : 0 ≤ (1 - ρ) * a := by positivity
    have hu : (1 - ρ) * a < a := by nlinarith
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hu) (add_pos_of_pos_of_nonneg ha ht)]
  have hw : ∀ x, w₀ ≤ w x :=
    fun x => (cap_radius_bounds ha hρ hρ' (hs x).1 (hs x).2).2.1
  have hy : UniformBound (fun x => Real.sqrt (1 - (s x / a) ^ 2)) :=
    ub_interval 1 (fun x => ⟨Real.sqrt_nonneg _,
      (cap_radius_bounds ha hρ hρ' (hs x).1 (hs x).2).2.2⟩)
  let d := fun x => capCorrection a σ (s x) (r x) (p x) (l x) (v x) (z x)
  have hd : UniformBound d := by
    exact ub_sub
      (ub_mul (ub_div_const a hy)
        (ub_add (ub_neg (ub_mul (ub_div_const 2 hz) hl)) hv))
      (ub_div_const (a ^ 2) (ub_mul (ub_mul (ub_const (2 * σ)) hp) hr))
  have hden : ∀ x, w₀ * a ≤ w x * (a + w x) := by
    intro x
    have hwx := hw₀.trans_le (hw x)
    exact mul_le_mul (hw x) (le_add_of_nonneg_right hwx.le) ha.le hwx.le
  exact ub_add
    (ub_mul (ub_div (mul_pos hw₀ ha) hr hden) (ub_pow 2 hp))
    (ub_mul (ub_div hw₀ (ub_const a) hw)
      (ub_add (ub_mul (ub_mul (ub_const (2 * σ)) hp) hd)
        (ub_mul hH (ub_pow 2 hd))))

private theorem ub_cap_weights {ι : Type} {i j H K u v : ι → ℝ}
    (hi : ∀ x, 0 ≤ i x) (hj : ∀ x, 0 ≤ j x)
    (hH : ∀ x, 0 < H x) (hK : ∀ x, 0 < K x)
    (hu : ∀ x, u x ≤ 0) (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, H x ^ 3 / K x * ((v x ^ 3 - u x ^ 3) / 3) +
      i x * H x ^ 2 / K x * u x ^ 2 + j x * H x ^ 2 / K x * v x ^ 2 = 1) :
    UniformBound (fun x => i x * H x ^ 2 / K x * u x ^ 2) ∧
    UniformBound (fun x => j x * H x ^ 2 / K x * v x ^ 2) := by
  have hb (x : ι) :
      0 ≤ i x * H x ^ 2 / K x * u x ^ 2 ∧
      i x * H x ^ 2 / K x * u x ^ 2 ≤ 1 ∧
      0 ≤ j x * H x ^ 2 / K x * v x ^ 2 ∧
      j x * H x ^ 2 / K x * v x ^ 2 ≤ 1 := by
    have h₁ := hi x
    have h₂ := hj x
    have h₃ := hH x
    have h₄ := hK x
    have h₅ := hv x
    have h₆ := hu x
    have h₇ : u x ^ 3 ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u x)) h₆
      nlinarith
    have h₈ : 0 ≤ v x ^ 3 - u x ^ 3 := sub_nonneg.mpr
      (h₇.trans (by positivity))
    have h₉ : 0 ≤ H x ^ 3 / K x * ((v x ^ 3 - u x ^ 3) / 3) := by positivity
    have h₁₀ : 0 ≤ i x * H x ^ 2 / K x * u x ^ 2 := by positivity
    have h₁₁ : 0 ≤ j x * H x ^ 2 / K x * v x ^ 2 := by positivity
    exact ⟨h₁₀, by linarith [he x], h₁₁, by linarith [he x]⟩
  exact ⟨ub_interval 1 (fun x => ⟨(hb x).1, (hb x).2.1⟩),
    ub_interval 1 (fun x => (hb x).2.2)⟩

private theorem ub_permeability_cubic {ι : Type} {i j H : ι → ℝ}
    (hi : ∀ x, 0 ≤ i x) (hj : ∀ x, 0 ≤ j x) (hH : ∀ x, 0 < H x) :
    UniformBound (fun x => H x ^ 3 / Gap.permeability (i x) (j x) (H x)) := by
  apply ub_interval 12
  intro x
  have hp := permeability_pos (hi x) (hj x) (hH x)
  have hh := hH x
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hp]
  linarith [permeability_lower (hi x) (hj x) (hH x)]

private theorem ub_permeability_quadratic {ι : Type} {i j : ℝ} {H : ι → ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : ∀ x, 0 < H x)
    (hb : UniformBound H) :
    UniformBound (fun x => H x ^ 2 / Gap.permeability i j (H x)) := by
  have hn : ∀ x, 12 * i * j ≤ H x ^ 2 + 4 * H x * (i + j) + 12 * i * j := by
    intro x
    have hx := hH x
    exact le_add_of_nonneg_left (by positivity)
  have hd := ub_div (by positivity : 0 < 12 * i * j)
    (ub_mul (ub_const 12) (ub_add (ub_add hb (ub_const i)) (ub_const j))) hn
  apply ub_congr hd
  intro x
  have hx := hH x
  have h₁ : 0 < H x + i + j := by positivity
  have h₂ : 0 < H x ^ 2 + 4 * H x * (i + j) + 12 * i * j := by positivity
  unfold Gap.permeability
  field_simp
  <;> ring

private theorem ub_one_model {ι : Type} {a G : ℝ} {h H j s : ι → ℝ}
    (ha : 0 < a) (hG : 0 < G) (hh : ∀ x, 0 < h x) (hj : ∀ x, 0 ≤ j x)
    (hs : UniformBound s) (hH : UniformBound H)
    (hlo : ∀ x, width a (h x) (s x) ≤ H x)
    (hhi : ∀ x, H x ≤ width a (h x) (s x) + G * s x ^ 4) :
    UniformBound (fun x => H x *
      (s x ^ 3 / Gap.permeability 0 (j x) (H x) - model a (h x) 0 (j x) (s x))) := by
  let U := fun x => width a (h x) (s x)
  have hU : ∀ x, 0 < U x := fun x => width_pos ha (hh x) _
  have hg := fun x => geometry_ratios ha (hh x) hG (hlo x) (hhi x)
  have hp : ∀ x, 0 < H x := fun x => (hg x).1
  have hr : UniformBound (fun x => s x ^ 2 / H x) :=
    ub_interval a (fun x => ⟨(hg x).2.1, (hg x).2.2.1⟩)
  have hu : UniformBound (fun x => U x / H x) :=
    ub_interval 1 (fun x => ⟨(hg x).2.2.2.1, (hg x).2.2.2.2.1⟩)
  have he : UniformBound (fun x => (H x - U x) / U x ^ 2) :=
    ub_interval (G * a ^ 2) (fun x => (hg x).2.2.2.2.2)
  have hUb : UniformBound U := by
    obtain ⟨C, hC⟩ := hH
    exact ub_interval C (fun x => ⟨(hU x).le,
      (hlo x).trans ((le_abs_self _).trans (hC x))⟩)
  have ht : UniformBound (fun x => H x / U x) := by
    apply ub_congr (ub_add (ub_const 1) (ub_mul hUb he))
    intro x
    have hx := hU x
    field_simp
    <;> ring
  have hf : UniformBound (fun x => H x / (H x + 4 * j x)) := by
    apply ub_interval 1
    intro x
    have hx := hp x
    have hy := hj x
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hf' : UniformBound (fun x => U x / (U x + 4 * j x)) := by
    apply ub_interval 1
    intro x
    have hx := hU x
    have hy := hj x
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hf'' : UniformBound (fun x => 4 * j x / (U x + 4 * j x)) := by
    apply ub_interval 1
    intro x
    have hx := hU x
    have hy := hj x
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have hb := ub_mul (ub_mul (ub_mul (ub_mul hs hr) hu) he)
    (ub_sub (ub_mul (ub_mul (ub_mul (ub_const 9) hu) hf) hf'')
      (ub_mul (ub_add (ub_add (ub_pow 2 ht) ht) (ub_const 1))
        (ub_add (ub_const 3) (ub_mul (ub_const 9) hf'))))
  apply ub_congr hb
  intro x
  rw [model_one_difference ha (hh x) (hj x) (hp x)]
  have hx := hp x
  dsimp only [U]
  rw [← mul_assoc, mul_div_cancel₀ _ hx.ne']

private theorem ub_two_model {ι : Type} {a G i j : ℝ} {h H s : ι → ℝ}
    (ha : 0 < a) (hG : 0 < G) (hi : 0 < i) (hj : 0 < j)
    (hh : ∀ x, 0 < h x) (hs : UniformBound s) (hH : UniformBound H)
    (hlo : ∀ x, width a (h x) (s x) ≤ H x)
    (hhi : ∀ x, H x ≤ width a (h x) (s x) + G * s x ^ 4) :
    UniformBound (fun x =>
      s x ^ 3 / Gap.permeability i j (H x) - model a (h x) i j (s x)) := by
  let U := fun x => width a (h x) (s x)
  let J := (i + j) / (i * j)
  have hU : ∀ x, 0 < U x := fun x => width_pos ha (hh x) _
  have hg := fun x => geometry_ratios ha (hh x) hG (hlo x) (hhi x)
  have hp : ∀ x, 0 < H x := fun x => (hg x).1
  have hr : UniformBound (fun x => s x ^ 2 / H x) :=
    ub_interval a (fun x => ⟨(hg x).2.1, (hg x).2.2.1⟩)
  have hu : UniformBound (fun x => U x / H x) :=
    ub_interval 1 (fun x => ⟨(hg x).2.2.2.1, (hg x).2.2.2.2.1⟩)
  have he : UniformBound (fun x => (H x - U x) / U x ^ 2) :=
    ub_interval (G * a ^ 2) (fun x => (hg x).2.2.2.2.2)
  have hUb : UniformBound U := by
    obtain ⟨C, hC⟩ := hH
    exact ub_interval C (fun x => ⟨(hU x).le,
      (hlo x).trans ((le_abs_self _).trans (hC x))⟩)
  have ht : UniformBound (fun x => H x / U x) := by
    apply ub_congr (ub_add (ub_const 1) (ub_mul hUb he))
    intro x
    have hx := hU x
    field_simp
    <;> ring
  have hn : ∀ x, 12 * i * j ≤ H x ^ 2 + 4 * H x * (i + j) + 12 * i * j := by
    intro x
    have hx := hp x
    exact le_add_of_nonneg_left (by positivity)
  have hd := ub_div (by positivity : 0 < 12 * i * j)
    (ub_sub (ub_const 12)
      (ub_mul (ub_const J) (ub_add hH (ub_const (4 * (i + j)))))) hn
  have hb := ub_mul (ub_mul hs hr)
    (ub_sub hd (ub_mul (ub_mul (ub_mul hu he)
      (ub_add ht (ub_const 1))) (ub_const J)))
  exact ub_congr hb (fun x => model_two_difference ha (hh x) hi hj (hp x))

private theorem ub_weighted_models {ι : Type} {a G i B : ℝ}
    {h H j s : ι → ℝ}
    (ha : 0 < a) (hG : 0 < G) (hi : 0 ≤ i) (hB : 0 < B)
    (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1)
    (hj : ∀ x, 0 ≤ j x) (hcase : ∀ x, i = 0 ∨ j x = B)
    (hs : UniformBound s) (hH : UniformBound H)
    (hlo : ∀ x, width a (h x) (s x) ≤ H x)
    (hhi : ∀ x, H x ≤ width a (h x) (s x) + G * s x ^ 4) :
    UniformBound (fun x => (Real.sqrt (h x) + i + s x) ^ 2 *
      (H x ^ 2 / Gap.permeability i (j x) (H x))) ∧
    UniformBound (fun x => (Real.sqrt (h x) + i + s x) ^ 2 *
      (s x ^ 3 / Gap.permeability i (j x) (H x) -
        model a (h x) i (j x) (s x))) := by
  have hp : ∀ x, 0 < H x :=
    fun x => (width_pos ha (hh x) _).trans_le (hlo x)
  by_cases hi₀ : i = 0
  · subst i
    simp only [add_zero]
    have hw : UniformBound (fun x => (Real.sqrt (h x) + s x) ^ 2 / H x) := by
      apply ub_interval (2 + 2 * a)
      intro x
      have hx := hp x
      have hhx := hh x
      have h₁ : h x ≤ H x := by
        apply le_trans _ (hlo x)
        unfold width
        exact le_add_of_nonneg_right (by positivity)
      have h₂ : s x ^ 2 ≤ a * H x := by
        have ht := (geometry_ratios ha hhx hG (hlo x) (hhi x)).2.2.1
        exact (div_le_iff₀ hx).mp ht
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hx]
      nlinarith [Real.sq_sqrt hhx.le, sq_nonneg (Real.sqrt (h x) - s x)]
    have hc := ub_permeability_cubic (i := fun _ : ι => (0 : ℝ))
      (fun _ => le_rfl) hj hp
    have hm := ub_one_model ha hG hh hj hs hH hlo hhi
    constructor
    · apply ub_congr (ub_mul hw hc)
      intro x
      have hx := hp x
      have hk := permeability_pos (le_refl (0 : ℝ)) (hj x) hx
      field_simp
      <;> ring
    · apply ub_congr (ub_mul hw hm)
      intro x
      rw [← mul_assoc (_ / H x) (H x), div_mul_cancel₀ _ (hp x).ne']
  · have hip := lt_of_le_of_ne hi (Ne.symm hi₀)
    have hjB : j = fun _ => B := funext fun x => (hcase x).resolve_left hi₀
    have hsqrt : UniformBound (fun x => Real.sqrt (h x)) := by
      apply ub_interval 1
      intro x
      exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (hh' x)).trans (by simp)⟩
    have hw := ub_pow 2 (ub_add (ub_add hsqrt (ub_const i)) hs)
    rw [hjB]
    exact ⟨ub_mul hw (ub_permeability_quadratic hip hB hp hH),
      ub_mul hw (ub_two_model ha hG hip hB hh hs hH hlo hhi)⟩

private theorem ub_cutoff_data {ι : Type} {R0 : ℝ} {s R : ι → ℝ}
    (X : Cutoff) (hR0 : 0 < R0) (hR : ∀ x, R0 ≤ R x)
    (hs : ∀ x, s x ∈ Icc 0 (R x)) :
    UniformBound (fun x => X.chi (s x / R x)) ∧
    UniformBound (fun x => X.dchi (s x / R x)) ∧
    UniformBound (fun x => s x / R x) ∧
    UniformBound (fun x => (X.chi (s x / R x) - 1) / s x) := by
  obtain ⟨C, hC, hb⟩ := cutoff_bounds X
  have hr : ∀ x, 0 < R x := fun x => hR0.trans_le (hR x)
  have ht : ∀ x, s x / R x ∈ Icc (0 : ℝ) 1 := by
    intro x
    exact ⟨div_nonneg (hs x).1 (hr x).le, (div_le_one (hr x)).mpr (hs x).2⟩
  refine ⟨⟨C, fun x => (hb _ (ht x)).1⟩,
    ⟨C, fun x => (hb _ (ht x)).2.1⟩,
    ub_interval 1 ht, C / R0, ?_⟩
  intro x
  change |(X.chi (s x / R x) - 1) / s x| ≤ C / R0
  by_cases hx : s x = 0
  · rw [hx, div_zero, abs_zero]
    positivity
  · have hxp := lt_of_le_of_ne (hs x).1 (Ne.symm hx)
    rw [abs_div, abs_of_pos hxp, div_le_iff₀ hxp]
    calc
      _ ≤ C * (s x / R x) := (hb _ (ht x)).2.2
      _ = C / R x * s x := by ring
      _ ≤ C / R0 * s x :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC.le hR0 (hR x)) hxp.le

private theorem ub_geometry_derivative {ι : Type} {a ρ : ℝ} {s H : ι → ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ (1 - ρ) * a)
    (hr : UniformBound (fun x => s x ^ 2 / H x)) :
    UniformBound (fun x =>
      s x * (s x / Real.sqrt (a ^ 2 - s x ^ 2)) / H x) := by
  have hw := (cap_radius_bounds ha hρ hρ' (le_refl (0 : ℝ))
    (by positivity)).1
  have hl : ∀ x, Real.sqrt (a ^ 2 - ((1 - ρ) * a) ^ 2) ≤
      Real.sqrt (a ^ 2 - s x ^ 2) :=
    fun x => (cap_radius_bounds ha hρ hρ' (hs x).1 (hs x).2).2.1
  apply ub_congr (ub_div hw hr hl)
  intro x
  ring

private def tailSum (ai aj i j s H K p l v u w : ℝ) : ℝ :=
  H ^ 3 / K * (bulkTail l v w - bulkTail l v u) +
    (s ^ 2 / H) * (i * H ^ 2 / K * u ^ 2) *
      capTail ai (-1) s (s ^ 2 / H) H p l v u +
    (s ^ 2 / H) * (j * H ^ 2 / K * w ^ 2) *
      capTail aj 1 s (s ^ 2 / H) H p l v w

private theorem ub_tailSum {ι : Type} {ai aj ρ i : ℝ}
    {j s H K p l v u w : ι → ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hi : 0 ≤ i) (hj : ∀ x, 0 ≤ j x)
    (hsi : ∀ x, 0 ≤ s x ∧ s x ≤ (1 - ρ) * ai)
    (hsj : ∀ x, 0 ≤ s x ∧ s x ≤ (1 - ρ) * aj)
    (hH : ∀ x, 0 < H x) (hK : ∀ x, 0 < K x)
    (hr : UniformBound (fun x => s x ^ 2 / H x))
    (hHb : UniformBound H) (hcub : UniformBound (fun x => H x ^ 3 / K x))
    (hp : UniformBound p) (hl : UniformBound l) (hv : UniformBound v)
    (hn : ∀ x, -1 ≤ u x ∧ u x ≤ 0 ∧ 0 ≤ w x ∧ w x ≤ 1 ∧
      H x ^ 3 / K x * ((w x ^ 3 - u x ^ 3) / 3) +
        i * H x ^ 2 / K x * u x ^ 2 + j x * H x ^ 2 / K x * w x ^ 2 = 1) :
    UniformBound (fun x =>
      tailSum ai aj i (j x) (s x) (H x) (K x) (p x) (l x) (v x) (u x) (w x)) := by
  have hu : UniformBound u := by
    refine ⟨1, ?_⟩
    intro x
    exact abs_le.mpr ⟨(hn x).1, (hn x).2.1.trans zero_le_one⟩
  have hw : UniformBound w :=
    ub_interval 1 (fun x => ⟨(hn x).2.2.1, (hn x).2.2.2.1⟩)
  obtain ⟨hwi, hwj⟩ := ub_cap_weights (i := fun _ : ι => i)
    (j := j) (H := H) (K := K) (u := u) (v := w)
    (fun _ => hi) hj hH hK (fun x => (hn x).2.1)
    (fun x => (hn x).2.2.1) (fun x => (hn x).2.2.2.2)
  have hci := ub_capTail hai hρ hρ' (-1) hsi hr hHb hp hl hv hu
  have hcj := ub_capTail haj hρ hρ' 1 hsj hr hHb hp hl hv hw
  exact ub_add
    (ub_add (ub_mul hcub (ub_sub (ub_bulkTail hl hv hw) (ub_bulkTail hl hv hu)))
      (ub_mul (ub_mul hr hwi) hci))
    (ub_mul (ub_mul hr hwj) hcj)

private theorem density_from_parts {ι : Type}
    {W H K s p T M : ι → ℝ} {f : Bool → ι → ℝ}
    (hw : ∀ x, 0 < W x) (hH : ∀ x, 0 < H x) (hK : ∀ x, 0 < K x)
    (hs : UniformBound s) (hp : UniformBound p) (hT : UniformBound T)
    (hr : UniformBound (fun x => s x ^ 2 / H x))
    (he : UniformBound (fun x => (p x - 1) / s x))
    (hu : UniformBound (fun x => W x * (H x ^ 2 / K x)))
    (hm : UniformBound (fun x => W x * (s x ^ 3 / K x - M x)))
    (hf : ∀ x, f false x = s x ^ 3 / K x * p x)
    (hc : ∀ x, f true x = s x ^ 3 / K x * p x ^ 2 +
      s x * (H x ^ 2 / K x) * T x) :
    ∃ C > 0, ∀ k x, |f k x - M x| ≤ C * (1 / W x) := by
  have hd := ub_mul (ub_pow 2 hr) he
  have hf' : UniformBound (fun x => W x * (f false x - M x)) := by
    apply ub_congr (ub_add hm (ub_mul hu hd))
    intro x
    rw [hf x]
    by_cases hx : s x = 0
    · simp [hx]
    · have h₁ := hH x
      have h₂ := hK x
      field_simp
      <;> ring
  have hc' : UniformBound (fun x => W x * (f true x - M x)) := by
    apply ub_congr (ub_add hm (ub_mul hu
      (ub_add (ub_mul hd (ub_add hp (ub_const 1))) (ub_mul hs hT))))
    intro x
    rw [hc x]
    by_cases hx : s x = 0
    · simp [hx]
    · have h₁ := hH x
      have h₂ := hK x
      field_simp
      <;> ring
  obtain ⟨A, hA⟩ := hf'
  obtain ⟨B, hB⟩ := hc'
  refine ⟨|A| + |B| + 1, by positivity, ?_⟩
  intro k x
  have hb : |W x * (f k x - M x)| ≤ |A| + |B| + 1 := by
    cases k
    · exact (hA x).trans (by linarith [le_abs_self A, abs_nonneg B])
    · exact (hB x).trans (by linarith [le_abs_self B, abs_nonneg A])
  rw [abs_mul, abs_of_pos (hw x)] at hb
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (hw x), mul_comm]
  exact hb

private structure RadialSample (ai aj ρ R0 i B : ℝ) (X : Cutoff) where
  g : Gap
  q : g.Profile
  j : ℝ
  c : ℝ
  s : ℝ
  hi : g.ai = ai
  hj : g.aj = aj
  hh : g.h ≤ 1
  hR : R0 ≤ g.R
  hR' : g.R ≤ (1 - ρ) * min ai aj
  hbj : 0 ≤ j
  hb : i = 0 ∨ j = B
  hc : 0 < c
  hq : ∀ t ∈ Icc 0 g.R,
    q.dP t = -(c * t * X.chi (t / g.R)) / Gap.permeability i j (g.H t) ∧
    q.zm t = g.zeff i j t
  hs : s ∈ Icc 0 g.R

-- The common pointwise estimate for force and compliance.
set_option maxHeartbeats 2000000 in
private theorem density_estimate {ai aj rho R0 bi B : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (h0 : 0 < rho) (h1 : rho < 1)
    (hR0 : 0 < R0) (hbi : 0 ≤ bi) (hB : 0 < B) (X : Cutoff) :
    ∃ C > 0, ∀ (g : Gap) (q : g.Profile) (bj c : ℝ),
      g.ai = ai → g.aj = aj → g.h ≤ 1 → R0 ≤ g.R →
      g.R ≤ (1 - rho) * min ai aj → 0 ≤ bj → (bi = 0 ∨ bj = B) → 0 < c →
      (∀ s ∈ Icc 0 g.R,
        q.dP s = -(c * s * X.chi (s / g.R)) / Gap.permeability bi bj (g.H s) ∧
        q.zm s = g.zeff bi bj s) →
      ∀ k s, s ∈ Icc 0 g.R →
        |density q bi bj c k s - model g.ahm g.h bi bj s| ≤
          C * (1 / (Real.sqrt g.h + bi + s) ^ 2) := by
  obtain ⟨G, hG, hgeom⟩ := Gap.H_bounds hai haj h0 h1
  let I := RadialSample ai aj rho R0 bi B X
  let a := 2 * ai * aj / (ai + aj)
  let s := fun x : I => x.s
  let j := fun x : I => x.j
  let h := fun x : I => x.g.h
  let R := fun x : I => x.g.R
  let H := fun x : I => x.g.H x.s
  let K := fun x : I => Gap.permeability bi (j x) (H x)
  let W := fun x : I => (Real.sqrt (h x) + bi + s x) ^ 2
  let d := fun x : I => s x / Real.sqrt (ai ^ 2 - s x ^ 2) +
    s x / Real.sqrt (aj ^ 2 - s x ^ 2)
  let m := fun x : I => (s x / Real.sqrt (aj ^ 2 - s x ^ 2) -
    s x / Real.sqrt (ai ^ 2 - s x ^ 2)) / 2
  have ha : 0 < a := by unfold a; positivity
  have hh : ∀ x : I, 0 < h x := fun x => x.g.h_pos
  have hj : ∀ x : I, 0 ≤ j x := fun x => x.hbj
  have hsi (x : I) : 0 ≤ s x ∧ s x ≤ (1 - rho) * ai := by
    exact ⟨x.hs.1, (x.hs.2.trans x.hR').trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr h1.le))⟩
  have hsj (x : I) : 0 ≤ s x ∧ s x ≤ (1 - rho) * aj := by
    exact ⟨x.hs.1, (x.hs.2.trans x.hR').trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr h1.le))⟩
  have hg (x : I) :
      width a (h x) (s x) ≤ H x ∧ H x ≤ h x + G * s x ^ 2 ∧
      H x ≤ width a (h x) (s x) + G * s x ^ 4 ∧
      HasDerivAt x.g.H (d x) (s x) ∧ HasDerivAt x.g.zmid (m x) (s x) := by
    have ht := hgeom x.g x.hi x.hj x.s x.hs.1 (x.hs.2.trans x.hR')
    have hag : x.g.ahm = a := by simp [Gap.ahm, x.hi, x.hj, a]
    rw [hag] at ht
    exact ht
  have hlo := fun x : I => (hg x).1
  have hhi := fun x : I => (hg x).2.2.1
  have hrat := fun x : I => geometry_ratios ha (hh x) hG (hlo x) (hhi x)
  have hH : ∀ x : I, 0 < H x := fun x => (hrat x).1
  have hK : ∀ x : I, 0 < K x :=
    fun x => permeability_pos hbi (hj x) (hH x)
  have hW : ∀ x : I, 0 < W x := by
    intro x
    have ht := hh x
    have hx := (hsi x).1
    unfold W
    positivity
  have hs : UniformBound s := ub_interval _ hsi
  have hr : UniformBound (fun x => s x ^ 2 / H x) :=
    ub_interval a (fun x => ⟨(hrat x).2.1, (hrat x).2.2.1⟩)
  have hHb : UniformBound H := by
    obtain ⟨C, hC⟩ := ub_add (ub_const 1) (ub_mul (ub_const G) (ub_pow 2 hs))
    apply ub_interval C
    intro x
    refine ⟨(hH x).le, ?_⟩
    calc
      H x ≤ h x + G * s x ^ 2 := (hg x).2.1
      _ ≤ 1 + G * s x ^ 2 := add_le_add x.hh le_rfl
      _ ≤ C := (le_abs_self _).trans (hC x)
  obtain ⟨hweighted, hmodel⟩ := ub_weighted_models ha hG hbi hB hh
    (fun x => x.hh) hj (fun x => x.hb) hs hHb hlo hhi
  let p := fun x : I => X.chi (s x / R x)
  let l := fun x : I =>
    2 * p x + s x / R x * X.dchi (s x / R x) -
      p x * (s x * d x / H x) * permeabilitySlope bi (j x) (H x)
  let v := fun x : I =>
    (s x * m x / H x + (s x * d x / H x) / 2 *
      shiftSlope bi (j x) (H x)) * p x
  let u := fun x : I => (-x.g.zi x.s - x.q.zm x.s) / H x
  let w := fun x : I => (x.g.zj x.s - x.q.zm x.s) / H x
  obtain ⟨hp, hdp, ht, he⟩ := ub_cutoff_data (s := s) (R := R)
    X hR0 (fun x => x.hR) (fun x => x.hs)
  have hdi := ub_geometry_derivative hai h0 h1 hsi hr
  have hdj := ub_geometry_derivative haj h0 h1 hsj hr
  have hd : UniformBound (fun x => s x * d x / H x) := by
    apply ub_congr (ub_add hdi hdj)
    intro x
    unfold d
    ring
  have hm : UniformBound (fun x => s x * m x / H x) := by
    apply ub_congr (ub_div_const 2 (ub_sub hdj hdi))
    intro x
    unfold m
    ring
  have hsl : UniformBound (fun x => permeabilitySlope bi (j x) (H x)) := by
    apply ub_interval 4
    intro x
    obtain ⟨h₁, h₂⟩ := permeabilitySlope_bounds hbi (hj x) (hH x)
    exact ⟨zero_le_one.trans h₁, h₂⟩
  have hsh : UniformBound (fun x => shiftSlope bi (j x) (H x)) :=
    ⟨1, fun x => shiftSlope_bound hbi (hj x) (hH x)⟩
  have hl : UniformBound l :=
    ub_sub (ub_add (ub_mul (ub_const 2) hp) (ub_mul ht hdp))
      (ub_mul (ub_mul hp hd) hsl)
  have hv : UniformBound v :=
    ub_mul (ub_add hm (ub_mul (ub_div_const 2 hd) hsh)) hp
  have hn (x : I) :
      -1 ≤ u x ∧ u x ≤ 0 ∧ 0 ≤ w x ∧ w x ≤ 1 ∧
      H x ^ 3 / K x * ((w x ^ 3 - u x ^ 3) / 3) +
        bi * H x ^ 2 / K x * u x ^ 2 +
        j x * H x ^ 2 / K x * w x ^ 2 = 1 :=
    normalized_heights x.q hbi x.hbj x.hs (hH x) (x.hq x.s x.hs).2
  have hcub : UniformBound (fun x => H x ^ 3 / K x) :=
    ub_permeability_cubic (i := fun _ : I => bi) (fun _ => hbi) hj hH
  let T := fun x : I =>
    tailSum ai aj bi (j x) (s x) (H x) (K x) (p x) (l x) (v x) (u x) (w x)
  have hT : UniformBound T :=
    ub_tailSum (u := u) (w := w) (p := p) hai haj h0 h1 hbi hj
      hsi hsj hH hK hr hHb hcub hp hl hv hn
  let f := fun (k : Bool) (x : I) => density x.q bi (j x) x.c k (s x)
  let M := fun x : I => model a (h x) bi (j x) (s x)
  have hf (x : I) : f false x = s x ^ 3 / K x * p x :=
    force_decomposition x.q x.hc (x.hq x.s x.hs).1
  have hc (x : I) : f true x = s x ^ 3 / K x * p x ^ 2 +
      s x * (H x ^ 2 / K x) * T x := by
    have hprof : x.q.dzm (s x) =
          m x + d x / 2 * shiftSlope bi (j x) (H x) ∧
        x.q.lap (s x) = -(x.c * l x) / K x :=
      profile_derivatives x.q X hbi x.hbj x.hs (hH x)
        (hg x).2.2.2.1 (hg x).2.2.2.2 x.hq
    have hpx : x.q.dP (s x) = -(x.c * s x * p x) / K x :=
      (x.hq x.s x.hs).1
    have hvx : x.q.dzm (s x) * x.q.dP (s x) =
        -(x.c * H x * v x) / K x := by
      rw [hprof.1, hpx]
      have h₁ := hH x
      have h₂ := hK x
      unfold v
      field_simp
      <;> ring
    have hdec := compliance_decomposition x.q (i := bi) (j := j x)
      (s := s x) (p := p x) (l := l x) (v := v x)
      hbi x.hbj x.hc x.hs (hH x) (x.hq x.s x.hs).2 hpx hprof.2 hvx
    dsimp only at hdec
    rw [x.hi, x.hj] at hdec
    exact hdec
  obtain ⟨C, hC, hest⟩ := density_from_parts
    (W := W) (H := H) (K := K) (s := s) (p := p) (T := T) (M := M) (f := f)
    hW hH hK hs hp hT hr he hweighted hmodel hf hc
  refine ⟨C, hC, ?_⟩
  intro g q bj c hi' hj' hh' hR hR' hbj hb hc' hq k t hts
  let x : I := ⟨g, q, bj, c, t, hi', hj', hh', hR, hR', hbj, hb, hc', hq, hts⟩
  have hag : g.ahm = a := by simp [Gap.ahm, hi', hj', a]
  rw [hag]
  exact hest k x

private theorem moment_estimate {ai aj μ rho R0 bi B : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (h0 : 0 < rho) (h1 : rho < 1)
    (hR0 : 0 < R0) (hbi : 0 ≤ bi) (hB : 0 < B) (X : Cutoff) :
    ∃ C > 0, ∀ (g : Gap) (q : g.Profile) (bj c : ℝ),
      g.ai = ai → g.aj = aj → g.h ≤ 1 → R0 ≤ g.R →
      g.R ≤ (1 - rho) * min ai aj → 0 ≤ bj → (bi = 0 ∨ bj = B) → 0 < c →
      (∀ s ∈ Icc 0 g.R,
        q.dP s = -(c * s * X.chi (s / g.R)) / Gap.permeability bi bj (g.H s) ∧
        q.zm s = g.zeff bi bj s) →
      ∀ k, |moment q μ bi bj c k -
        (∫ s in (0 : ℝ)..g.R, model g.ahm g.h bi bj s)| ≤
          C / (Real.sqrt g.h + bi) := by
  obtain ⟨C, hC, hest⟩ := density_estimate hai haj h0 h1 hR0 hbi hB X
  refine ⟨C, hC, ?_⟩
  intro g q bj c hi hj hh hR hR' hbj hb hc hq k
  have hgh := g.h_pos
  have hgi := g.ai_pos
  have hgj := g.aj_pos
  have ha : 0 < g.ahm := by unfold Gap.ahm; positivity
  have hd : 0 < Real.sqrt g.h + bi := by positivity
  obtain ⟨hf, he⟩ := moment_integral q X hμ hbi hbj hc hq k
  obtain ⟨hdint, hde⟩ := remainder_integral g.R_pos hd
  have hm : IntervalIntegrable (model g.ahm g.h bi bj) volume 0 g.R :=
    (model_cont ha hgh hbj).intervalIntegrable _ _
  rw [he]
  refine (integral_error g.R_pos.le hf hm (hdint.const_mul C)
    (hest g q bj c hi hj hh hR hR' hbj hb hc hq k)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ C * (1 / (Real.sqrt g.h + bi)) :=
      mul_le_mul_of_nonneg_left hde hC.le
    _ = C / (Real.sqrt g.h + bi) := by ring

private theorem one_error_parameters {a C R0 η : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hR0 : 0 < R0) (hη : 0 < η) :
    ∃ δ > 0, ∃ m : ℝ, 1 ≤ m ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      h ≤ 1 ∧
      h * (C / Real.sqrt h) +
        (9 * a ^ 2 / m + h * (6 * a ^ 3 / R0 ^ 2)) ≤ η * (3 * a ^ 2) := by
  let A := 3 * a ^ 2
  let D := 6 * a ^ 3 / R0 ^ 2
  let d := η * A / 2 / (C + D)
  let m := 1 + 6 / η
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 < d := by unfold d; positivity
  have hm : 1 ≤ m := by
    unfold m
    exact le_add_of_nonneg_right (by positivity)
  have hm0 : 0 < m := by linarith
  refine ⟨min 1 (d ^ 2), by positivity, m, hm, ?_⟩
  intro h hh hδ
  have hh₁ := hδ.trans (min_le_left _ _)
  have hh₂ := hδ.trans (min_le_right _ _)
  have hs := Real.sqrt_pos.mpr hh
  have hs₂ := Real.sq_sqrt hh.le
  have hs₁ : Real.sqrt h ≤ 1 := by nlinarith
  have hsh : h ≤ Real.sqrt h := by nlinarith
  have hsd : Real.sqrt h ≤ d := by nlinarith
  have hbound : Real.sqrt h * (C + D) ≤ η * A / 2 :=
    (le_div_iff₀ (by positivity : 0 < C + D)).mp hsd
  have htail : h * D ≤ Real.sqrt h * D :=
    mul_le_mul_of_nonneg_right hsh hD.le
  have hfirst : h * (C / Real.sqrt h) = Real.sqrt h * C := by
    rw [← mul_div_assoc, div_eq_iff hs.ne']
    nlinarith [congrArg (fun x : ℝ => x * C) hs₂]
  have hmη : 6 ≤ η * m := by
    unfold m
    rw [mul_add, mul_div_cancel₀ _ hη.ne']
    linarith
  have hmiddle : 9 * a ^ 2 / m ≤ η * A / 2 := by
    rw [div_le_iff₀ hm0]
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right hmη (sq_nonneg a)]
  refine ⟨hh₁, ?_⟩
  rw [hfirst]
  change Real.sqrt h * C + (9 * a ^ 2 / m + h * D) ≤ η * A
  linarith

/-- One sphere without slip on a lens of fixed size: if `b_j / h → ∞` the pole `1/h` stays with a
quarter of its strength, if `b_j / h → 0` it has its full strength. -/
theorem thm2_iii_one_slip {ai aj μ rho R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < rho) (h1 : rho < 1) (hR0 : 0 < R0) (X : Cutoff) :
    ∀ ε > 0, ∃ δ > 0, ∃ M > 0, ∀ (g : Gap) (q : g.Profile) (bj : ℝ), g.ai = ai → g.aj = aj →
      g.h ≤ δ → R0 ≤ g.R → g.R ≤ (1 - rho) * min ai aj → 0 ≤ bj → q.IsVinogradova X 0 bj →
      (M * g.h ≤ bj →
        |g.h * q.resistance μ 0 bj / (3 * Real.pi / 2 * μ * g.ahm ^ 2) - 1 / 4| ≤ ε) ∧
      (bj ≤ g.h / M →
        |g.h * q.resistance μ 0 bj / (3 * Real.pi / 2 * μ * g.ahm ^ 2) - 1| ≤ ε) := by
  intro ε hε
  let a := 2 * ai * aj / (ai + aj)
  let η := min (ε / 7) (1 / 8)
  have ha : 0 < a := by unfold a; positivity
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ ε / 7 := min_le_left _ _
  have hη₂ : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨C, hC, hest⟩ := moment_estimate hai haj hμ h0 h1 hR0
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1) X
  obtain ⟨δ, hδ, m, hm, hpar⟩ := one_error_parameters ha hC hR0 hη
  have hm0 : 0 < m := by linarith
  refine ⟨δ, hδ, m ^ 2, by positivity, ?_⟩
  intro g q bj hi hj hh hR hR' hbj hq
  obtain ⟨c, hc, hq⟩ := hq
  have hag : g.ahm = a := by simp [Gap.ahm, hi, hj, a]
  have hgh := g.h_pos
  obtain ⟨hh₁, hbound⟩ := hpar g.h hgh hh
  have he := hest g q bj c hi hj hh₁ hR hR' hbj (Or.inl rfl) hc hq
  simp only [hag, add_zero] at he
  have hπ := Real.pi_pos
  have hA : 0 < 3 * a ^ 2 := by positivity
  have main (r : ℝ) (hr₀ : 1 / 4 ≤ r)
      (hr : (r = 1 / 4 ∧ m ^ 2 * g.h ≤ bj) ∨ (r = 1 ∧ bj ≤ g.h / m ^ 2)) :
      |g.h * q.resistance μ 0 bj / (3 * Real.pi / 2 * μ * g.ahm ^ 2) - r| ≤ ε := by
    have hmodel := one_model_estimate ha hgh hbj hm hR0 hR hr
    have hmom : ∀ k,
        |g.h * moment q μ 0 bj c k - r * (3 * a ^ 2)| ≤ η * (3 * a ^ 2) := by
      intro k
      exact (error_chain (error_scale hgh.le (he k)) hmodel).trans hbound
    have hrp : 0 < r := by linarith
    have hs : 2 * (η * (3 * a ^ 2)) ≤ r * (3 * a ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hA.le
    have hres := resistance_error q hμ hc hgh (mul_pos hrp hA) hs hmom
    have hid :
        g.h * q.resistance μ 0 bj / (3 * Real.pi / 2 * μ * g.ahm ^ 2) - r =
          (g.h * (q.resistance μ 0 bj / (Real.pi * μ / 2)) - r * (3 * a ^ 2)) /
            (3 * a ^ 2) := by
      rw [hag]
      field_simp
      <;> ring
    rw [hid, abs_div, abs_of_pos hA, div_le_iff₀ hA]
    refine hres.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hA.le
  constructor
  · intro hb
    exact main (1 / 4) le_rfl (Or.inl ⟨rfl, hb⟩)
  · intro hb
    exact main 1 (by norm_num) (Or.inr ⟨rfl, hb⟩)

private theorem log_threshold {A E : ℝ} (hA : 0 < A) (hE : 0 < E) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ →
      h ≤ 1 ∧ 2 * E ≤ A * Real.log (1 / h) := by
  let L := 2 * E / A
  have hL : 0 < L := by unfold L; positivity
  have hexp := Real.exp_pos L
  refine ⟨min 1 (1 / Real.exp L), by positivity, ?_⟩
  intro h hh hδ
  have hh₁ := hδ.trans (min_le_left _ _)
  have hh₂ := hδ.trans (min_le_right _ _)
  have hexp' : Real.exp L ≤ 1 / h := by
    rw [le_div_iff₀ hh]
    rw [le_div_iff₀ hexp] at hh₂
    rwa [mul_comm]
  have hl := Real.log_le_log hexp hexp'
  rw [Real.log_exp] at hl
  have he := (div_le_iff₀ hA).mp hl
  refine ⟨hh₁, ?_⟩
  rw [mul_comm A]
  exact he

/-- Two fixed positive slip lengths: the bound grows only like a logarithm,
`R_lb = (π μ a_hm² (b_i + b_j) / (4 b_i b_j)) ln (1/h) + O(1)`. -/
theorem thm2_iii_two_slip {ai aj μ rho bi bj R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < rho) (h1 : rho < 1) (hbi : 0 < bi) (hbj : 0 < bj) (hR0 : 0 < R0) (X : Cutoff) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj → g.h ≤ δ → R0 ≤ g.R →
      g.R ≤ (1 - rho) * min ai aj → q.IsVinogradova X bi bj →
      |q.resistance μ bi bj -
        Real.pi * μ * g.ahm ^ 2 * (bi + bj) / (4 * bi * bj) * Real.log (1 / g.h)| ≤ C := by
  let a := 2 * ai * aj / (ai + aj)
  let A := (bi + bj) / (bi * bj) * (a ^ 2 / 2)
  have ha : 0 < a := by unfold a; positivity
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D, hD, hest⟩ := moment_estimate hai haj hμ h0 h1 hR0 hbi.le hbj X
  let E := D / bi + A *
    (|Real.log (R0 ^ 2 / a)| + |Real.log (1 + ai ^ 2 / a)| + 2)
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨δ, hδ, hpar⟩ := log_threshold hA hE
  have hπ := Real.pi_pos
  have hscale : 0 < Real.pi * μ / 2 := by positivity
  refine ⟨δ, hδ, Real.pi * μ / 2 * (7 * E), ?_⟩
  intro g q hi hj hh hR hR' hq
  obtain ⟨c, hc, hq⟩ := hq
  have hag : g.ahm = a := by simp [Gap.ahm, hi, hj, a]
  obtain ⟨hh₁, hs⟩ := hpar g.h g.h_pos hh
  have hr : g.R ≤ ai := by
    rw [← hi]
    exact g.R_lt_ai.le
  have he := hest g q bj c hi hj hh₁ hR hR' hbj.le (Or.inr rfl) hc hq
  simp only [hag] at he
  have hm := two_model_estimate ha g.h_pos hh₁ hbi hbj hR0 hR hr
  have hd : D / (Real.sqrt g.h + bi) ≤ D / bi := by
    exact div_le_div_of_nonneg_left hD.le hbi
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hmom : ∀ k,
      |1 * moment q μ bi bj c k - A * Real.log (1 / g.h)| ≤ E := by
    intro k
    rw [one_mul]
    exact error_chain ((he k).trans hd) hm
  have ht : 0 < A * Real.log (1 / g.h) := by linarith
  have hres := resistance_error q hμ hc (by norm_num : (0 : ℝ) < 1) ht hs hmom
  rw [one_mul] at hres
  have he' := error_scale hscale.le hres
  have hid :
      Real.pi * μ / 2 * (q.resistance μ bi bj / (Real.pi * μ / 2)) =
        q.resistance μ bi bj := mul_div_cancel₀ _ hscale.ne'
  have hcoef :
      Real.pi * μ / 2 * (A * Real.log (1 / g.h)) =
        Real.pi * μ * g.ahm ^ 2 * (bi + bj) / (4 * bi * bj) *
          Real.log (1 / g.h) := by
    rw [hag]
    unfold A
    field_simp
    <;> ring
  rwa [hid, hcoef] at he'

end SuspensionViscosity
