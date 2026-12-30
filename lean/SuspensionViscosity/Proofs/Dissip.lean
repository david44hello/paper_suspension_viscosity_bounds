-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# The dissipation as a quadratic form
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- The strain products of square integrable gradients are integrable on every part of a cell. -/
theorem integrableOn_frob_symPart {G H : E3 → M3} {S : Set E3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S)) :
    IntegrableOn (fun x => frob (symPart (G x)) (symPart (H x))) S volume := by
  have hsym (F : E3 → M3)
      (hF : ∀ i j, MemLp (fun x => F x i j) 2 (volume.restrict S))
      (i j : Fin 3) :
      MemLp (fun x => symPart (F x) i j) 2 (volume.restrict S) := by
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
    exact ((hF i j).add (hF j i)).const_smul (1 / 2 : ℝ)
  unfold IntegrableOn frob
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (hsym G hG i j).integrable_mul (hsym H hH i j)

theorem dissip_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (S : Set E3) (G : E3 → M3) : 0 ≤ dissip μ S G := by
  unfold dissip
  apply integral_nonneg
  intro x
  apply mul_nonneg (mul_nonneg (by norm_num) hμ)
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private theorem frob_symPart_add_smul (A B : M3) (t : ℝ) :
    frob (symPart (A + t • B)) (symPart (A + t • B)) =
      frob (symPart A) (symPart A) + 2 * t * frob (symPart A) (symPart B) +
        t ^ 2 * frob (symPart B) (symPart B) := by
  simp only [frob, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

private theorem dissip_add_smul {μ : ℝ} {G H : E3 → M3} {S : Set E3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S))
    (t : ℝ) :
    dissip μ S (fun x => G x + t • H x) =
      dissip μ S G + 2 * t * dissipB μ S G H + t ^ 2 * dissip μ S H := by
  have hGG := integrableOn_frob_symPart hG hG
  have hGH := integrableOn_frob_symPart hG hH
  have hHH := integrableOn_frob_symPart hH hH
  unfold IntegrableOn at hGG hGH hHH
  have hsum : Integrable
      (fun x => frob (symPart (G x)) (symPart (G x)) +
        2 * t * frob (symPart (G x)) (symPart (H x))) (volume.restrict S) :=
    hGG.add (hGH.const_mul (2 * t))
  simp only [dissip, dissipB, frob_symPart_add_smul, integral_const_mul]
  rw [integral_add hsum (hHH.const_mul (t ^ 2)),
    integral_add hGG (hGH.const_mul (2 * t))]
  simp only [integral_const_mul]
  ring

private theorem quadratic_bound {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  rcases hc.eq_or_lt with hc₀ | hcpos
  · subst c
    by_cases hb : b = 0
    · simp [hb]
    have ht := hq ((-a - 1) / b)
    rw [mul_assoc (2 : ℝ) _ b, div_mul_cancel₀ _ hb, mul_zero] at ht
    linarith
  · apply sub_nonneg.mp
    calc
      0 ≤ (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) * c :=
        mul_nonneg (hq _) hcpos.le
      _ = a * c + 2 * ((-b / c) * c) * b + ((-b / c) * c) ^ 2 := by ring
      _ = a * c - b ^ 2 := by
        rw [div_mul_cancel₀ _ hcpos.ne']
        ring

/-- Cauchy--Schwarz for the dissipation. -/
theorem dissipB_sq_le {μ : ℝ} (hμ : 0 < μ) {G H : E3 → M3} {S : Set E3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S)) :
    dissipB μ S G H ^ 2 ≤ dissip μ S G * dissip μ S H := by
  apply quadratic_bound (dissip_nonneg hμ.le S G) (dissip_nonneg hμ.le S H)
  intro t
  rw [← dissip_add_smul (μ := μ) hG hH t]
  exact dissip_nonneg hμ.le S _

/-- The dissipation of a sum. -/
theorem dissip_add {μ : ℝ} {G H : E3 → M3} {S : Set E3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict S)) :
    dissip μ S (fun x => G x + H x) = dissip μ S G + 2 * dissipB μ S G H + dissip μ S H := by
  simpa only [one_smul, mul_one, one_pow, one_mul] using
    dissip_add_smul (μ := μ) hG hH 1

end SuspensionViscosity
