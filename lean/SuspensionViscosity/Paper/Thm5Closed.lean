-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Theorem 5 (iii): the closed form of the shell optimum, its values and its growth
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open Filter Topology Asymptotics

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem shell_P17_pos {L : ℝ} (hL : 1 < L) : 0 < P17 L := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ L = 1 + t :=
    ⟨L - 1, sub_pos.mpr hL, by ring⟩
  unfold P17
  ring_nf
  positivity

/-- Each channel contributes a positive amount for `L > 1`. -/
theorem thm5_iii_channels_pos {L : ℝ} (hL : 1 < L) :
    0 < cT3 L ∧ 0 < cP20 L ∧ 0 < cP22 L ∧ 0 < cP4 L ∧ 0 < cInFull L := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have h17 := shell_P17_pos hL
  have ht : 0 < cT3 L := by
    unfold cT3
    positivity
  have h20 : 0 < cP20 L := by
    unfold cP20 P9 Q6
    positivity
  have h22 : 0 < cP22 L := by
    unfold cP22 Q6
    positivity
  have h4 : 0 < cP4 L := by
    unfold cP4 Q14
    positivity
  refine ⟨ht, h20, h22, h4, ?_⟩
  unfold cInFull
  exact add_pos (add_pos (add_pos ht h20) h22) h4

/-- The printed values at `L = 2, 4, 8, 20`, correct to all printed digits. -/
theorem thm5_iii_values :
    |cInFull 2 - 2.883320e-3| ≤ 5e-10 ∧ |cInFull 4 - 6.077178e-2| ≤ 5e-9 ∧
    |cInFull 8 - 3.030204e-1| ≤ 5e-8 ∧ |cInFull 20 - 1.233864| ≤ 5e-7 := by
  norm_num [abs_le, cInFull, cT3, cP20, cP22, cP4, P9, P17, Q6, Q14]

private theorem shell_zpow_neg_two (x : ℝ) :
    x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  rw [zpow_neg, zpow_ofNat]

-- Clear the denominator and bound the scaled remainder.
private theorem shell_channel_bound (n d : ℝ → ℝ) (a b c : ℝ)
    (hd : ∀ x : ℝ, 0 < x → 0 < d x)
    (hr : ∀ t : ℝ, 0 < t →
      |(1 + t) * ((1 + t) * n (1 + t) -
        (a * (1 + t) ^ 2 + b * (1 + t) + c) * d (1 + t))| ≤
        1000000000 * d (1 + t)) :
    (fun x : ℝ => n x / d x - (a * x + b + c / x))
      =O[atTop] fun x : ℝ => x ^ (-2 : ℤ) := by
  refine IsBigO.of_bound (1000000000 : ℝ) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hdx := hd x hx0
  have hrx := hr (x - 1) (sub_pos.mpr hx)
  rw [show 1 + (x - 1) = x by ring] at hrx
  have heq :
      n x / d x - (a * x + b + c / x) =
        (x * (x * n x - (a * x ^ 2 + b * x + c) * d x) / d x) *
          (x ^ 2)⁻¹ := by
    field_simp
    <;> ring
  simp only [heq, Real.norm_eq_abs, shell_zpow_neg_two]
  rw [abs_mul, abs_div, abs_of_pos hdx]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hdx).2 hrx) (abs_nonneg _)

private theorem shell_cT3_asymptote :
    (fun L : ℝ => cT3 L -
      (225 / 15120 * L + (-832 / 15120) + (900 / 15120) / L))
      =O[atTop] fun L : ℝ => L ^ (-2 : ℤ) := by
  unfold cT3
  apply shell_channel_bound
  · intro x hx
    positivity
  · intro t ht
    rw [abs_le]
    constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private theorem shell_cP20_asymptote :
    (fun L : ℝ => cP20 L -
      (315 / 98784 * L + (-1200 / 98784) + 0 / L))
      =O[atTop] fun L : ℝ => L ^ (-2 : ℤ) := by
  unfold cP20 P9 Q6
  apply shell_channel_bound
  · intro x hx
    positivity
  · intro t ht
    rw [abs_le]
    constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private theorem shell_cP22_asymptote :
    (fun L : ℝ => cP22 L -
      (45 / 864 * L + (-320 / 864) + (900 / 864) / L))
      =O[atTop] fun L : ℝ => L ^ (-2 : ℤ) := by
  unfold cP22 Q6
  apply shell_channel_bound
  · intro x hx
    positivity
  · intro t ht
    rw [abs_le]
    constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private theorem shell_cP4_asymptote :
    (fun L : ℝ => cP4 L -
      (3500 / 263424 * L + (-13285 / 263424) + 0 / L))
      =O[atTop] fun L : ℝ => L ^ (-2 : ℤ) := by
  unfold cP4 P17 Q14
  apply shell_channel_bound
  · intro x hx
    positivity
  · intro t ht
    rw [abs_le]
    constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

/-- The expansion for large shells, with remainder `O(L⁻²)`. -/
theorem thm5_iii_asymptote :
    (fun L : ℝ => cInFull L - (785 / 9408 * L - 275453 / 564480 + 185 / (168 * L)))
      =O[atTop] fun L : ℝ => L ^ (-2 : ℤ) := by
  have hs := ((shell_cT3_asymptote.add shell_cP20_asymptote).add
    shell_cP22_asymptote).add shell_cP4_asymptote
  convert hs using 1
  funext L
  simp only [Pi.add_apply, cInFull]
  by_cases hL : L = 0
  · subst L
    norm_num <;> ring
  · field_simp <;> ring

/-- The optimum has no upper limit as the shell grows. -/
theorem thm5_iii_unbounded : Tendsto cInFull atTop atTop := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp thm5_iii_asymptote
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((b + |C| + 1) * (9408 / 785))] with L h hL hlarge
  have hL0 : 0 < L := by linarith
  have hpow : ‖L ^ (-2 : ℤ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, shell_zpow_neg_two,
      abs_of_pos (by positivity : 0 < (L ^ 2)⁻¹), ← one_div,
      div_le_iff₀ (by positivity : 0 < L ^ 2)]
    nlinarith [sq_nonneg (L - 1)]
  have hbound : C * ‖L ^ (-2 : ℤ)‖ ≤ |C| := by
    calc
      _ ≤ |C| * ‖L ^ (-2 : ℤ)‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = _ := mul_one _
  have herr := h.trans hbound
  rw [Real.norm_eq_abs] at herr
  have hpos : 0 < 185 / (168 * L) := by positivity
  linarith only [(abs_le.mp herr).1, hpos, hlarge]

end SuspensionViscosity
