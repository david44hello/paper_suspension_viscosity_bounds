-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# The shell flow: boundary values, smoothness, divergence
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private lemma poloidal_zero (l : ℕ) (H : E3 → ℝ) (g : E3 → E3)
    (t : List (ℝ × ℤ)) (x : E3)
    (ha : laurent (t.map fun ck => (((l : ℝ) + 1 + ck.2) * ck.1, ck.2)) ‖x‖ = 0)
    (hb : laurent (t.map fun ck => (-(l : ℝ) * ck.2 * ck.1, ck.2 - 2)) ‖x‖ = 0) :
    poloidal l H g t x = 0 := by
  rw [poloidal, ha, hb]
  simp

private lemma boundaryT3 {L : ℝ} (hL : 1 < L) {x : E3}
    (hx : ‖x‖ = 1 ∨ ‖x‖ = L) :
    toroidal gradH3 (tT3 L) x = 0 := by
  have hp : 0 < L := by linarith
  have hD : 0 < L ^ 6 + L ^ 5 + L ^ 4 + L ^ 3 + L ^ 2 + L + 1 := by positivity
  have h : laurent (tT3 L) ‖x‖ = 0 := by
    rcases hx with h | h <;> rw [h] <;>
      norm_num [laurent, tT3, zpow_neg] <;>
      field_simp [hp.ne', hD.ne'] <;> ring
  simp [toroidal, h]

private lemma boundaryP20 {L : ℝ} (hL : 1 < L) {x : E3}
    (hx : ‖x‖ = 1 ∨ ‖x‖ = L) :
    poloidal 2 H20 gradH20 (tP20 L) x = 0 := by
  have hp : 0 < L := by linarith
  have hQ : 0 < Q6 L := by unfold Q6; positivity
  apply poloidal_zero <;>
    rcases hx with h | h <;> rw [h] <;>
    norm_num [laurent, tP20, zpow_neg] <;>
    field_simp [hp.ne', hQ.ne'] <;>
    (try unfold Q6) <;> ring

private lemma boundaryP22 {L : ℝ} (hL : 1 < L) {x : E3}
    (hx : ‖x‖ = 1 ∨ ‖x‖ = L) :
    poloidal 2 H22 gradH22 (tP22 L) x = 0 := by
  have hp : 0 < L := by linarith
  have hQ : 0 < Q6 L := by unfold Q6; positivity
  apply poloidal_zero <;>
    rcases hx with h | h <;> rw [h] <;>
    norm_num [laurent, tP22, zpow_neg] <;>
    field_simp [hp.ne', hQ.ne'] <;>
    (try unfold Q6) <;> ring

private lemma boundaryP4 {L : ℝ} (hL : 1 < L) {x : E3}
    (hx : ‖x‖ = 1 ∨ ‖x‖ = L) :
    poloidal 4 H4 gradH4 (tP4 L) x = 0 := by
  have hp : 0 < L := by linarith
  have hQ : 0 < Q14 L := by unfold Q14; positivity
  apply poloidal_zero <;>
    rcases hx with h | h <;> rw [h] <;>
    norm_num [laurent, tP4, zpow_neg] <;>
    field_simp [hp.ne', hQ.ne'] <;>
    (try unfold Q14) <;> ring

/-- `wShell` vanishes on both spheres. -/
theorem wShell_boundary {L : ℝ} (hL : 1 < L) {x : E3} (hx : ‖x‖ = 1 ∨ ‖x‖ = L) :
    wShell L x = 0 := by
  rw [wShell, boundaryT3 hL hx, boundaryP20 hL hx, boundaryP22 hL hx,
    boundaryP4 hL hx]
  simp

private lemma basis_component (i j : Fin 3) :
    basisVec i j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma sum_three (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc] <;> rfl

private lemma sum_coord_sq (x : E3) :
    ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm

private def coordMap (i : Fin 3) : E3 →L[ℝ] ℝ :=
  let m : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun y => y i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  m.toContinuousLinearMap

private lemma line_deriv (x : E3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => x + t • basisVec i) (basisVec i) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) x).add
    ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec i))
  simp only [one_smul, zero_add] at h
  exact h

private lemma line_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} {x : E3} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (x + t • basisVec i))
      (fderiv ℝ f x (basisVec i)) 0 := by
  let γ : ℝ → E3 := fun t => x + t • basisVec i
  have h : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by
    simpa [γ] using hf.hasFDerivAt
  have hg : HasDerivAt γ (basisVec i) 0 := line_deriv x i
  exact h.comp_hasDerivAt (0 : ℝ) hg

-- Smoothness and a specified coordinate derivative.
private structure ShellJet (x : E3) (i : Fin 3) (f : E3 → ℝ) (a : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  along : HasDerivAt (fun t : ℝ => f (x + t • basisVec i)) a 0

private lemma ShellJet.revalue {x : E3} {i : Fin 3} {f : E3 → ℝ} {a b : ℝ}
    (h : ShellJet x i f a) (hab : a = b) : ShellJet x i f b := by
  rw [← hab]
  exact h

private lemma jet_const (x : E3) (i : Fin 3) (a : ℝ) :
    ShellJet x i (fun _ => a) 0 :=
  ⟨contDiffAt_const, hasDerivAt_const (0 : ℝ) a⟩

private lemma jet_coord (x : E3) (i j : Fin 3) :
    ShellJet x i (fun y => y j) (basisVec i j) := by
  refine ⟨(coordMap j).contDiff.contDiffAt, ?_⟩
  have h : HasFDerivAt (coordMap j) (coordMap j)
      ((fun t : ℝ => x + t • basisVec i) 0) :=
    (coordMap j).hasFDerivAt
  exact h.comp_hasDerivAt (0 : ℝ) (line_deriv x i)

private lemma jet_self (x : E3) (i : Fin 3) :
    ShellJet x i (fun y => y i) 1 := by
  simpa [basis_component] using jet_coord x i i

private lemma ShellJet.add {x : E3} {i : Fin 3} {f g : E3 → ℝ} {a b : ℝ}
    (hf : ShellJet x i f a) (hg : ShellJet x i g b) :
    ShellJet x i (fun y => f y + g y) (a + b) :=
  ⟨hf.smooth.add hg.smooth, hf.along.add hg.along⟩

private lemma ShellJet.sub {x : E3} {i : Fin 3} {f g : E3 → ℝ} {a b : ℝ}
    (hf : ShellJet x i f a) (hg : ShellJet x i g b) :
    ShellJet x i (fun y => f y - g y) (a - b) :=
  ⟨hf.smooth.sub hg.smooth, hf.along.sub hg.along⟩

private lemma ShellJet.mul {x : E3} {i : Fin 3} {f g : E3 → ℝ} {a b : ℝ}
    (hf : ShellJet x i f a) (hg : ShellJet x i g b) :
    ShellJet x i (fun y => f y * g y) (a * g x + f x * b) := by
  refine ⟨hf.smooth.mul hg.smooth, ?_⟩
  have hd := hf.along.mul hg.along
  simp only [zero_smul, add_zero] at hd
  exact hd

private lemma ShellJet.pow {x : E3} {i : Fin 3} {f : E3 → ℝ} {a : ℝ}
    (hf : ShellJet x i f a) (n : ℕ) :
    ShellJet x i (fun y => f y ^ n) ((n : ℝ) * f x ^ (n - 1) * a) := by
  refine ⟨hf.smooth.pow n, ?_⟩
  have hd := hf.along.pow n
  simp only [zero_smul, add_zero, mul_assoc] at hd ⊢
  exact hd

private lemma ShellJet.inv {x : E3} {i : Fin 3} {f : E3 → ℝ} {a : ℝ}
    (hf : ShellJet x i f a) (hne : f x ≠ 0) :
    ShellJet x i (fun y => (f y)⁻¹) (-a / f x ^ 2) := by
  refine ⟨hf.smooth.inv hne, ?_⟩
  have h : f (x + (0 : ℝ) • basisVec i) ≠ 0 := by simpa using hne
  have hd := hf.along.inv h
  simp only [zero_smul, add_zero, neg_div] at hd ⊢
  exact hd

private lemma jet_norm {x : E3} (hx : x ≠ 0) (i : Fin 3) :
    ShellJet x i (fun y => ‖y‖) (x i / ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hid : ContDiffAt ℝ ∞ (fun y : E3 => y) x := contDiffAt_id
  have hs : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x :=
    hid.norm ℝ hx
  let a := fderiv ℝ (fun y : E3 => ‖y‖) x (basisVec i)
  have hd : ShellJet x i (fun y => ‖y‖) a :=
    ⟨hs, line_fderiv (hs.differentiableAt (by simp)) i⟩
  have heq : (fun y : E3 => ‖y‖ ^ 2) =
      (fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    funext y
    rw [← sum_coord_sq, sum_three]
  have hp : ShellJet x i (fun y => ‖y‖ ^ 2) (2 * x i) := by
    rw [heq]
    refine ((((jet_coord x i 0).pow 2).add ((jet_coord x i 1).pow 2)).add
      ((jet_coord x i 2).pow 2)).revalue ?_
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with h | h | h <;> rw [h] <;> norm_num [basis_component] <;> ring
  have he := (hd.pow 2).along.unique hp.along
  refine hd.revalue ((eq_div_iff hn).2 ?_)
  norm_num at he
  linarith

private def radialD (r : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) * r ^ k / r ^ 2

private lemma jet_radial {x : E3} (hx : x ≠ 0) (i : Fin 3) (k : ℤ) :
    ShellJet x i (fun y => ‖y‖ ^ k) (radialD ‖x‖ k * x i) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hr := jet_norm hx i
  have hp (n : ℕ) : ShellJet x i (fun y => ‖y‖ ^ n)
      ((n : ℝ) * ‖x‖ ^ n / ‖x‖ ^ 2 * x i) := by
    induction n with
    | zero => simpa using jet_const x i 1
    | succ n ih =>
      simp only [pow_succ, Nat.cast_succ]
      refine (ih.mul hr).revalue ?_
      field_simp [hn] <;> ring
  cases k with
  | ofNat n =>
    change ShellJet x i (fun y => ‖y‖ ^ (n : ℤ)) (radialD ‖x‖ (n : ℤ) * x i)
    simpa only [radialD, zpow_natCast, Int.cast_natCast] using hp n
  | negSucc n =>
    change ShellJet x i (fun y => ‖y‖ ^ (-(↑(n + 1 : ℕ) : ℤ)))
      (radialD ‖x‖ (-(↑(n + 1 : ℕ) : ℤ)) * x i)
    simp only [radialD, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
    refine ((hp (n + 1)).inv (pow_ne_zero _ hn)).revalue ?_
    field_simp [hn] <;> ring

-- The diagonal derivatives of a smooth divergence-free field.
private def ShellGood (x : E3) (f : E3 → E3) : Prop :=
  ∃ d : Fin 3 → ℝ, (∀ i, ShellJet x i (fun y => f y i) (d i)) ∧ ∑ i, d i = 0

private lemma ShellGood.zero (x : E3) : ShellGood x (fun _ => 0) := by
  refine ⟨fun _ => 0, fun i => jet_const x i 0, ?_⟩
  simp

private lemma ShellGood.add {x : E3} {f g : E3 → E3}
    (hf : ShellGood x f) (hg : ShellGood x g) :
    ShellGood x (fun y => f y + g y) := by
  obtain ⟨a, ha, sa⟩ := hf
  obtain ⟨b, hb, sb⟩ := hg
  refine ⟨fun i => a i + b i, fun i => (ha i).add (hb i), ?_⟩
  simp [Finset.sum_add_distrib, sa, sb]

private lemma ShellGood.smooth {x : E3} {f : E3 → E3}
    (hf : ShellGood x f) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨d, hd, _⟩ := hf
  have he : f = fun y => f y 0 • basisVec 0 + f y 1 • basisVec 1 +
      f y 2 • basisVec 2 := by
    funext y
    ext i
    fin_cases i <;> simp [basis_component]
  rw [he]
  exact (((hd 0).smooth.smul contDiffAt_const).add
    ((hd 1).smooth.smul contDiffAt_const)).add
      ((hd 2).smooth.smul contDiffAt_const)

private lemma ShellGood.div {x : E3} {f : E3 → E3}
    (hf : ShellGood x f) :
    ∑ i, fderiv ℝ f x (basisVec i) i = 0 := by
  have hs := hf.smooth
  obtain ⟨d, hd, sd⟩ := hf
  have he (i : Fin 3) : fderiv ℝ f x (basisVec i) i = d i := by
    have hv := line_fderiv (hs.differentiableAt (by simp)) i
    have hp : HasFDerivAt (coordMap i) (coordMap i)
        ((fun t : ℝ => f (x + t • basisVec i)) 0) :=
      (coordMap i).hasFDerivAt
    have hc := hp.comp_hasDerivAt (0 : ℝ) hv
    change HasDerivAt (fun t : ℝ => f (x + t • basisVec i) i)
      (fderiv ℝ f x (basisVec i) i) 0 at hc
    exact hc.unique (hd i).along
  simpa only [he] using sd

private def ShellHarmonic (x : E3) (l : ℕ) (H : E3 → ℝ) (g : E3 → E3) : Prop :=
  (∀ i, ShellJet x i H (g x i)) ∧
    (∑ i, x i * g x i = (l : ℝ) * H x) ∧ ShellGood x g

private lemma harmonic20 (x : E3) : ShellHarmonic x 2 H20 gradH20 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have u := jet_coord x i 0
    have v := jet_coord x i 1
    have w := jet_coord x i 2
    refine ((((jet_const x i 2).mul (w.pow 2)).sub (u.pow 2)).sub
      (v.pow 2)).revalue ?_
    fin_cases i <;> norm_num [basis_component, gradH20] <;> ring
  · rw [sum_three]
    norm_num [gradH20, H20] <;> ring
  · refine ⟨![-2, -2, 4], ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ((jet_const x 0 (-2)).mul (jet_self x 0)).revalue ?_
        norm_num
      · refine ((jet_const x 1 (-2)).mul (jet_self x 1)).revalue ?_
        norm_num
      · refine ((jet_const x 2 4).mul (jet_self x 2)).revalue ?_
        norm_num
    · norm_num [Fin.sum_univ_succ]

private lemma harmonic22 (x : E3) : ShellHarmonic x 2 H22 gradH22 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine (((jet_coord x i 0).pow 2).sub ((jet_coord x i 1).pow 2)).revalue ?_
    fin_cases i <;> norm_num [basis_component, gradH22] <;> ring
  · rw [sum_three]
    norm_num [gradH22, H22] <;> ring
  · refine ⟨![2, -2, 0], ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ((jet_const x 0 2).mul (jet_self x 0)).revalue ?_
        norm_num
      · refine ((jet_const x 1 (-2)).mul (jet_self x 1)).revalue ?_
        norm_num
      · exact jet_const x 2 0
    · norm_num [Fin.sum_univ_succ]

private lemma harmonic4_grad (x : E3) (i : Fin 3) :
    ShellJet x i H4 (gradH4 x i) := by
  have u := jet_coord x i 0
  have v := jet_coord x i 1
  have w := jet_coord x i 2
  let c := jet_const x i
  have a := (c (-4)).mul (u.pow 4)
  have b := ((c 27).mul (u.pow 2)).mul (v.pow 2)
  have d := ((c 3).mul (u.pow 2)).mul (w.pow 2)
  have e := (c 4).mul (v.pow 4)
  have f := ((c 3).mul (v.pow 2)).mul (w.pow 2)
  have p := (((((a.add b).sub d).sub e).sub f).add (w.pow 4))
  refine ((c 8).mul p).revalue ?_
  fin_cases i <;> norm_num [basis_component, gradH4] <;> ring

private lemma harmonic4_lap (x : E3) : ShellGood x gradH4 := by
  refine ⟨![8 * (-48 * x 0 ^ 2 + 54 * x 1 ^ 2 - 6 * x 2 ^ 2),
    8 * (54 * x 0 ^ 2 - 48 * x 1 ^ 2 - 6 * x 2 ^ 2),
    8 * (-6 * x 0 ^ 2 - 6 * x 1 ^ 2 + 12 * x 2 ^ 2)], ?_, ?_⟩
  · intro i
    have u := jet_coord x i 0
    have v := jet_coord x i 1
    have w := jet_coord x i 2
    let c := jet_const x i
    fin_cases i
    · have a := (c (-16)).mul (u.pow 3)
      have b := ((c 54).mul u).mul (v.pow 2)
      have d := ((c 6).mul u).mul (w.pow 2)
      refine ((c 8).mul ((a.add b).sub d)).revalue ?_
      norm_num [basis_component] <;> ring
    · have a := ((c 54).mul (u.pow 2)).mul v
      have b := (c 16).mul (v.pow 3)
      have d := ((c 6).mul v).mul (w.pow 2)
      refine ((c 8).mul ((a.sub b).sub d)).revalue ?_
      norm_num [basis_component] <;> ring
    · have a := ((c (-6)).mul (u.pow 2)).mul w
      have b := ((c 6).mul (v.pow 2)).mul w
      have d := (c 4).mul (w.pow 3)
      refine ((c 8).mul ((a.sub b).add d)).revalue ?_
      norm_num [basis_component] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

private lemma harmonic4 (x : E3) : ShellHarmonic x 4 H4 gradH4 := by
  refine ⟨harmonic4_grad x, ?_, harmonic4_lap x⟩
  rw [sum_three]
  norm_num [gradH4, H4] <;> ring

private lemma cross_gradH3_good (x : E3) :
    ShellGood x (fun y => cross3 (gradH3 y) y) := by
  refine ⟨![x 2 ^ 2 - x 1 ^ 2, x 0 ^ 2 - x 2 ^ 2, x 1 ^ 2 - x 0 ^ 2], ?_, ?_⟩
  · intro i
    have u := jet_coord x i 0
    have v := jet_coord x i 1
    have w := jet_coord x i 2
    fin_cases i
    · refine (((u.mul w).mul w).sub ((u.mul v).mul v)).revalue ?_
      norm_num [basis_component] <;> ring
    · refine (((u.mul v).mul u).sub ((v.mul w).mul w)).revalue ?_
      norm_num [basis_component] <;> ring
    · refine (((v.mul w).mul v).sub ((u.mul w).mul u)).revalue ?_
      norm_num [basis_component] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

private lemma cross_gradH3_orthogonal (x : E3) :
    ∑ i, x i * cross3 (gradH3 x) x i = 0 := by
  rw [sum_three]
  norm_num [cross3, gradH3] <;> ring

private lemma radial_smul_good {x : E3} (hx : x ≠ 0) {g : E3 → E3}
    (hg : ShellGood x g) (ho : ∑ i, x i * g x i = 0) (c : ℝ) (k : ℤ) :
    ShellGood x (fun y => (c * ‖y‖ ^ k) • g y) := by
  obtain ⟨d, hd, sd⟩ := hg
  refine ⟨fun i => c * radialD ‖x‖ k * (x i * g x i) +
    (c * ‖x‖ ^ k) * d i, ?_, ?_⟩
  · intro i
    refine (((jet_const x i c).mul (jet_radial hx i k)).mul (hd i)).revalue ?_
    ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ho, sd]
    ring

private lemma toroidal_good {x : E3} (hx : x ≠ 0) (t : List (ℝ × ℤ)) :
    ShellGood x (toroidal gradH3 t) := by
  induction t with
  | nil =>
    have he : toroidal gradH3 [] = fun _ => 0 := by
      funext y
      simp [toroidal, laurent]
    rw [he]
    exact ShellGood.zero x
  | cons ck t ih =>
    rcases ck with ⟨c, k⟩
    have hs := radial_smul_good hx (cross_gradH3_good x)
      (cross_gradH3_orthogonal x) c k
    have he : toroidal gradH3 ((c, k) :: t) =
        fun y => (c * ‖y‖ ^ k) • cross3 (gradH3 y) y + toroidal gradH3 t y := by
      funext y
      simp only [toroidal, laurent, List.map_cons, List.sum_cons, add_smul]
    rw [he]
    exact hs.add ih

private lemma poloidal_term_good {x : E3} (hx : x ≠ 0) {l : ℕ}
    {H : E3 → ℝ} {g : E3 → E3} (hh : ShellHarmonic x l H g)
    (c : ℝ) (k : ℤ) :
    ShellGood x (fun y =>
      (((l : ℝ) + 1 + k) * c * ‖y‖ ^ k) • g y +
      (-(l : ℝ) * k * c * ‖y‖ ^ (k - 2) * H y) • y) := by
  obtain ⟨hgrad, heuler, d, hd, sd⟩ := hh
  let A : ℝ := ((l : ℝ) + 1 + k) * c
  let B : ℝ := -(l : ℝ) * k * c
  let a : ℝ := A * ‖x‖ ^ k
  let b : ℝ := B * ‖x‖ ^ (k - 2)
  let da : ℝ := A * radialD ‖x‖ k
  let db : ℝ := B * radialD ‖x‖ (k - 2)
  refine ⟨fun i => da * (x i * g x i) + a * d i +
    (db * H x * x i ^ 2 + b * (x i * g x i) + b * H x), ?_, ?_⟩
  · intro i
    have ha := (jet_const x i A).mul (jet_radial hx i k)
    have hb := (jet_const x i B).mul (jet_radial hx i (k - 2))
    have h₁ := ha.mul (hd i)
    have h₂ := (hb.mul (hgrad i)).mul (jet_self x i)
    refine (h₁.add h₂).revalue ?_
    dsimp [a, b, da, db]
    ring
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, heuler, sd,
      sum_coord_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hz : ‖x‖ ^ (k - 2) = ‖x‖ ^ k / ‖x‖ ^ 2 := by
      simp [zpow_sub₀ hn]
    simp only [a, b, da, db, A, B, radialD, hz, Int.cast_sub, Int.cast_ofNat]
    push_cast
    field_simp [hn] <;> ring

private lemma poloidal_cons (l : ℕ) (H : E3 → ℝ) (g : E3 → E3)
    (c : ℝ) (k : ℤ) (t : List (ℝ × ℤ)) :
    poloidal l H g ((c, k) :: t) =
      fun y => ((((l : ℝ) + 1 + k) * c * ‖y‖ ^ k) • g y +
        (-(l : ℝ) * k * c * ‖y‖ ^ (k - 2) * H y) • y) +
          poloidal l H g t y := by
  funext y
  simp only [poloidal, laurent, List.map_cons, List.sum_cons, add_mul, add_smul]
  abel

private lemma poloidal_good {x : E3} (hx : x ≠ 0) {l : ℕ}
    {H : E3 → ℝ} {g : E3 → E3} (hh : ShellHarmonic x l H g)
    (t : List (ℝ × ℤ)) : ShellGood x (poloidal l H g t) := by
  induction t with
  | nil =>
    have he : poloidal l H g [] = fun _ => 0 := by
      funext y
      simp [poloidal, laurent]
    rw [he]
    exact ShellGood.zero x
  | cons ck t ih =>
    rcases ck with ⟨c, k⟩
    rw [poloidal_cons]
    exact (poloidal_term_good hx hh c k).add ih

private lemma wShell_good (L : ℝ) {x : E3} (hx : x ≠ 0) :
    ShellGood x (wShell L) := by
  have ht := toroidal_good hx (tT3 L)
  have h20 := poloidal_good hx (harmonic20 x) (tP20 L)
  have h22 := poloidal_good hx (harmonic22 x) (tP22 L)
  have h4 := poloidal_good hx (harmonic4 x) (tP4 L)
  exact ((ht.add h20).add h22).add h4

/-- `wShell` is smooth and divergence free away from the origin. -/
theorem wShell_contDiffAt (L : ℝ) {x : E3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (wShell L) x := by
  exact (wShell_good L hx).smooth

theorem wShell_div {L : ℝ} {x : E3} (hx : x ≠ 0) :
    ∑ i, fderiv ℝ (wShell L) x (basisVec i) i = 0 := by
  exact (wShell_good L hx).div

/-- The single toroidal and poloidal fields are smooth and divergence free away from the origin. -/
theorem toroidal_smooth_div (t : List (ℝ × ℤ)) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (toroidal gradH3 t) x ∧ ∑ i, fderiv ℝ (toroidal gradH3 t) x (basisVec i) i = 0 :=
  ⟨(toroidal_good hx t).smooth, (toroidal_good hx t).div⟩

theorem poloidal_smooth_div {l : ℕ} {H : E3 → ℝ} {G : E3 → E3}
    (hh : (l = 2 ∧ H = H20 ∧ G = gradH20) ∨ (l = 2 ∧ H = H22 ∧ G = gradH22) ∨
      (l = 4 ∧ H = H4 ∧ G = gradH4)) (t : List (ℝ × ℤ)) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (poloidal l H G t) x ∧ ∑ i, fderiv ℝ (poloidal l H G t) x (basisVec i) i = 0 := by
  have hc : ShellHarmonic x l H G := by
    rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact harmonic20 x
    · exact harmonic22 x
    · exact harmonic4 x
  exact ⟨(poloidal_good hx hc t).smooth, (poloidal_good hx hc t).div⟩

end SuspensionViscosity
