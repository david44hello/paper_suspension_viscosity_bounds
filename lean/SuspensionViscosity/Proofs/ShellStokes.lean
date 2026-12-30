-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# The shell flow solves the Stokes equation pointwise
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

set_option maxHeartbeats 0
set_option maxRecDepth 8000

private def dot3 (v x : E3) : ℝ := ∑ j, v j * x j

private def dd (f : E3 → ℝ) (v x : E3) : ℝ :=
  fderiv ℝ f x v

private def lap3 (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ j, dd (dd f (basisVec j)) (basisVec j) x

private def SmoothOff (f : E3 → ℝ) : Prop :=
  ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x

private lemma EuclideanSpace.single_apply (i : Fin 3) (a : ℝ) (j : Fin 3) :
    (EuclideanSpace.single i a : E3) j = if j = i then a else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num <;> rfl

private lemma dot3_basis (i : Fin 3) (x : E3) :
    dot3 (basisVec i) x = x i := by
  simp [dot3, basisVec, EuclideanSpace.single_apply]

private lemma norm_sq_coords (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs]

private lemma basis_expansion (x : E3) :
    x = x 0 • basisVec 0 + x 1 • basisVec 1 + x 2 • basisVec 2 := by
  ext i
  fin_cases i <;> simp [basisVec, EuclideanSpace.single_apply]

private def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E3 => x i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private lemma dd_coord (i : Fin 3) (v x : E3) :
    dd (fun y => y i) v x = v i := by
  exact congrArg (fun A : E3 →L[ℝ] ℝ => A v)
    ((coordCLM i).hasFDerivAt (x := x)).fderiv

private lemma dd_const (c : ℝ) (v x : E3) :
    dd (fun _ => c) v x = 0 := by
  simp [dd]

private lemma dd_add {f h : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (v : E3) :
    dd (fun y => f y + h y) v x = dd f v x + dd h v x := by
  exact congrArg (fun A : E3 →L[ℝ] ℝ => A v)
    (hf.hasFDerivAt.add hh.hasFDerivAt).fderiv

private lemma dd_sub {f h : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (v : E3) :
    dd (fun y => f y - h y) v x = dd f v x - dd h v x := by
  exact congrArg (fun A : E3 →L[ℝ] ℝ => A v)
    (hf.hasFDerivAt.sub hh.hasFDerivAt).fderiv

private lemma dd_mul {f h : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (v : E3) :
    dd (fun y => f y * h y) v x =
      dd f v x * h x + f x * dd h v x := by
  unfold dd
  have e := congrArg (fun A : E3 →L[ℝ] ℝ => A v)
    (hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  simp [smul_eq_mul] at e
  convert e using 1 <;> ring

private lemma dd_congr {f h : E3 → ℝ} {x : E3}
    (he : f =ᶠ[𝓝 x] h) (v : E3) :
    dd f v x = dd h v x := by
  unfold dd
  rw [he.fderiv_eq]

private lemma vector_diff {f : E3 → E3} {x : E3}
    (h : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) :
    DifferentiableAt ℝ f x := by
  have e : f = fun y =>
      f y 0 • basisVec 0 + f y 1 • basisVec 1 + f y 2 • basisVec 2 :=
    funext fun y => basis_expansion (f y)
  rw [e]
  exact (((h 0).smul (differentiableAt_const _)).add
    ((h 1).smul (differentiableAt_const _))).add
      ((h 2).smul (differentiableAt_const _))

private lemma vector_dd {f : E3 → E3} {x : E3}
    (hf : DifferentiableAt ℝ f x) (v : E3) (i : Fin 3) :
    fderiv ℝ f x v i = dd (fun y => f y i) v x := by
  exact (congrArg (fun A : E3 →L[ℝ] ℝ => A v)
    ((coordCLM i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv).symm

private structure SFDer (f : E3 → ℝ) (g : E3 → E3 → ℝ) : Prop where
  smooth : SmoothOff f
  deriv : ∀ v x, x ≠ 0 → dd f v x = g v x

private structure SFJet (f : E3 → ℝ) (g : E3 → E3 → ℝ) (b : E3 → ℝ)
    extends SFDer f g : Prop where
  regular : ∀ v x, x ≠ 0 → DifferentiableAt ℝ (g v) x
  trace : ∀ x, x ≠ 0 → ∑ j, dd (g (basisVec j)) (basisVec j) x = b x

private lemma SmoothOff.diff {f : E3 → ℝ} (h : SmoothOff f)
    (x : E3) (hx : x ≠ 0) : DifferentiableAt ℝ f x :=
  (h x hx).differentiableAt (by simp)

section Derivatives

variable {f h : E3 → ℝ} {g k : E3 → E3 → ℝ} {b c : E3 → ℝ}

private lemma SFDer.diff (hf : SFDer f g) (x : E3) (hx : x ≠ 0) :
    DifferentiableAt ℝ f x :=
  hf.smooth.diff x hx

private lemma SFDer.adapt (hf : SFDer f g)
    {f' : E3 → ℝ} {g' : E3 → E3 → ℝ}
    (ef : ∀ x, f x = f' x) (eg : ∀ v x, g v x = g' v x) :
    SFDer f' g' := by
  have e₁ : f = f' := funext ef
  have e₂ : g = g' := funext fun v => funext (eg v)
  rw [← e₁, ← e₂]
  exact hf

private lemma SFDer.add (hf : SFDer f g) (hh : SFDer h k) :
    SFDer (fun x => f x + h x) (fun v x => g v x + k v x) := by
  constructor
  · intro x hx
    exact (hf.smooth x hx).add (hh.smooth x hx)
  · intro v x hx
    rw [dd_add (hf.diff x hx) (hh.diff x hx), hf.deriv v x hx, hh.deriv v x hx]

private lemma SFDer.sub (hf : SFDer f g) (hh : SFDer h k) :
    SFDer (fun x => f x - h x) (fun v x => g v x - k v x) := by
  constructor
  · intro x hx
    exact (hf.smooth x hx).sub (hh.smooth x hx)
  · intro v x hx
    rw [dd_sub (hf.diff x hx) (hh.diff x hx), hf.deriv v x hx, hh.deriv v x hx]

private lemma SFDer.mul (hf : SFDer f g) (hh : SFDer h k) :
    SFDer (fun x => f x * h x)
      (fun v x => g v x * h x + f x * k v x) := by
  constructor
  · intro x hx
    exact (hf.smooth x hx).mul (hh.smooth x hx)
  · intro v x hx
    rw [dd_mul (hf.diff x hx) (hh.diff x hx), hf.deriv v x hx, hh.deriv v x hx]

private lemma constDer (a : ℝ) :
    SFDer (fun _ => a) (fun _ _ => 0) := by
  constructor
  · exact fun _ _ => contDiffAt_const
  · exact fun v x _ => dd_const a v x

private lemma coordDer (i : Fin 3) :
    SFDer (fun x => x i) (fun v _ => v i) := by
  constructor
  · intro x _
    exact (coordCLM i).contDiff.contDiffAt
  · exact fun v x _ => dd_coord i v x

private lemma SFDer.scale (hf : SFDer f g) (a : ℝ) :
    SFDer (fun x => a * f x) (fun v x => a * g v x) := by
  exact ((constDer a).mul hf).adapt (fun _ => rfl) (by intros; simp)

private lemma SFJet.adapt (hf : SFJet f g b)
    {f' : E3 → ℝ} {g' : E3 → E3 → ℝ} {b' : E3 → ℝ}
    (ef : ∀ x, f x = f' x) (eg : ∀ v x, g v x = g' v x)
    (eb : ∀ x, b x = b' x) : SFJet f' g' b' := by
  have e₁ : f = f' := funext ef
  have e₂ : g = g' := funext fun v => funext (eg v)
  have e₃ : b = b' := funext eb
  rw [← e₁, ← e₂, ← e₃]
  exact hf

private lemma SFJet.lap_eq (hf : SFJet f g b) (x : E3) (hx : x ≠ 0) :
    lap3 f x = b x := by
  rw [← hf.trace x hx]
  apply Finset.sum_congr rfl
  intro j _
  apply dd_congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact hf.deriv (basisVec j) y hy

private lemma SFJet.add (hf : SFJet f g b) (hh : SFJet h k c) :
    SFJet (fun x => f x + h x) (fun v x => g v x + k v x)
      (fun x => b x + c x) := by
  refine ⟨hf.toSFDer.add hh.toSFDer, ?_, ?_⟩
  · intro v x hx
    exact (hf.regular v x hx).add (hh.regular v x hx)
  · intro x hx
    rw [← hf.trace x hx, ← hh.trace x hx, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact dd_add (hf.regular _ x hx) (hh.regular _ x hx) _

private lemma SFJet.sub (hf : SFJet f g b) (hh : SFJet h k c) :
    SFJet (fun x => f x - h x) (fun v x => g v x - k v x)
      (fun x => b x - c x) := by
  refine ⟨hf.toSFDer.sub hh.toSFDer, ?_, ?_⟩
  · intro v x hx
    exact (hf.regular v x hx).sub (hh.regular v x hx)
  · intro x hx
    rw [← hf.trace x hx, ← hh.trace x hx, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact dd_sub (hf.regular _ x hx) (hh.regular _ x hx) _

private lemma SFJet.mul (hf : SFJet f g b) (hh : SFJet h k c) :
    SFJet (fun x => f x * h x)
      (fun v x => g v x * h x + f x * k v x)
      (fun x => b x * h x + f x * c x +
        2 * ∑ j, g (basisVec j) x * k (basisVec j) x) := by
  refine ⟨hf.toSFDer.mul hh.toSFDer, ?_, ?_⟩
  · intro v x hx
    exact ((hf.regular v x hx).mul (hh.toSFDer.diff x hx)).add
      ((hf.toSFDer.diff x hx).mul (hh.regular v x hx))
  · intro x hx
    have he (v : E3) :
        dd (fun y => g v y * h y + f y * k v y) v x =
          dd (g v) v x * h x + f x * dd (k v) v x +
            2 * (g v x * k v x) := by
      rw [dd_add (f := fun y => g v y * h y) (h := fun y => f y * k v y)
        ((hf.regular v x hx).mul (hh.toSFDer.diff x hx))
        ((hf.toSFDer.diff x hx).mul (hh.regular v x hx)),
        dd_mul (hf.regular v x hx) (hh.toSFDer.diff x hx),
        dd_mul (hf.toSFDer.diff x hx) (hh.regular v x hx),
        hf.deriv v x hx, hh.deriv v x hx]
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hf.trace x hx, hh.trace x hx]

private lemma constJet (a : ℝ) :
    SFJet (fun _ => a) (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨constDer a, ?_, ?_⟩
  · intros
    exact differentiableAt_const _
  · intros
    simp [dd_const]

private lemma coordJet (i : Fin 3) :
    SFJet (fun x => x i) (fun v _ => v i) (fun _ => 0) := by
  refine ⟨coordDer i, ?_, ?_⟩
  · intros
    exact differentiableAt_const _
  · intros
    simp [dd_const]

private lemma SFJet.scale (hf : SFJet f g b) (a : ℝ) :
    SFJet (fun x => a * f x) (fun v x => a * g v x)
      (fun x => a * b x) := by
  refine ((constJet a).mul hf).adapt (fun _ => rfl) ?_ ?_
  · intros
    simp
  · intros
    simp

end Derivatives

private lemma linearDer (v : E3) :
    SFDer (fun x => dot3 v x) (fun w _ => dot3 v w) := by
  have h := (((coordDer 0).scale (v 0)).add
    ((coordDer 1).scale (v 1))).add ((coordDer 2).scale (v 2))
  simpa only [dot3, Fin.sum_univ_three] using h

private lemma norm_smooth_off : SmoothOff (fun x => ‖x‖) := by
  intro x hx
  exact (contDiffAt_id : ContDiffAt ℝ ∞ (fun y : E3 => y) x).norm ℝ hx

private lemma norm_dd (x v : E3) (hx : x ≠ 0) :
    ‖x‖ * dd (fun y => ‖y‖) v x = dot3 v x := by
  have h := (((coordDer 0).mul (coordDer 0)).add
    ((coordDer 1).mul (coordDer 1))).add ((coordDer 2).mul (coordDer 2))
  have hs : SFDer (fun y => ‖y‖ * ‖y‖) (fun w y => 2 * dot3 w y) := by
    refine h.adapt ?_ ?_
    · intro y
      rw [← sq ‖y‖, norm_sq_coords]
      ring
    · intro w y
      simp only [dot3, Fin.sum_univ_three]
      ring
  have e := hs.deriv v x hx
  rw [dd_mul (norm_smooth_off.diff x hx) (norm_smooth_off.diff x hx)] at e
  linear_combination e / 2

private lemma radial_smooth (m : ℤ) :
    SmoothOff (fun x => ‖x‖ ^ m) := by
  intro x hx
  have hn := norm_smooth_off x hx
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  cases m with
  | ofNat n =>
    simpa using hn.pow n
  | negSucc n =>
    have e : (fun y : E3 => ‖y‖ ^ (Int.negSucc n)) =
        (fun y : E3 => (‖y‖ ^ (n + 1))⁻¹) := by
      funext y
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [e]
    exact (hn.pow (n + 1)).inv (pow_ne_zero _ hr)

private lemma radialDer (m : ℤ) :
    SFDer (fun x => ‖x‖ ^ m)
      (fun v x => (m : ℝ) * ‖x‖ ^ (m - 2) * dot3 v x) := by
  refine ⟨radial_smooth m, ?_⟩
  intro v x hx
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hp : HasDerivAt (fun r : ℝ => r ^ m)
      ((m : ℝ) * ‖x‖ ^ (m - 1)) ‖x‖ := by
    apply hasDerivAt_zpow
    exact Or.inl hr
  have h := hp.hasFDerivAt.comp x (norm_smooth_off.diff x hx).hasFDerivAt
  have he : dd (fun y => ‖y‖ ^ m) v x =
      dd (fun y => ‖y‖) v x * ((m : ℝ) * ‖x‖ ^ (m - 1)) := by
    have e := congrArg (fun A : E3 →L[ℝ] ℝ => A v) h.fderiv
    simpa [dd, Function.comp_def, smul_eq_mul] using e
  have hs : ‖x‖ ^ (m - 1) = ‖x‖ ^ (m - 2) * ‖x‖ := by
    rw [show m - 1 = m - 2 + 1 by omega, zpow_add₀ hr, zpow_one]
  rw [he, hs, ← norm_dd x v hx]
  ring

private lemma radialJet (m : ℤ) :
    SFJet (fun x => ‖x‖ ^ m)
      (fun v x => (m : ℝ) * ‖x‖ ^ (m - 2) * dot3 v x)
      (fun x => (m : ℝ) * (m + 1 : ℝ) * ‖x‖ ^ (m - 2)) := by
  have h (v : E3) := ((radialDer (m - 2)).scale (m : ℝ)).mul (linearDer v)
  refine ⟨radialDer m, ?_, ?_⟩
  · intro v x hx
    exact (h v).diff x hx
  · intro x hx
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have he (j : Fin 3) :
        dd (fun y => (m : ℝ) * ‖y‖ ^ (m - 2) * dot3 (basisVec j) y)
          (basisVec j) x =
          (m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (m - 2 - 2) * (x j) ^ 2 +
            (m : ℝ) * ‖x‖ ^ (m - 2) := by
      rw [(h (basisVec j)).deriv (basisVec j) x hx]
      simp only [dot3_basis]
      simp [basisVec, EuclideanSpace.single_apply]
      <;> ring
    have hs : ‖x‖ ^ (m - 2) = ‖x‖ ^ (m - 2 - 2) * ‖x‖ ^ 2 := by
      have e := zpow_add₀ hr (m - 2 - 2) 2
      rw [show m - 2 - 2 + 2 = m - 2 by omega] at e
      simpa using e
    simp only [he, Fin.sum_univ_three]
    rw [hs, norm_sq_coords]
    ring

-- Homogeneous scalar components and their Laplacians.
private def SMode (n : ℝ) (f b : E3 → ℝ) : Prop :=
  ∃ g, SFJet f g b ∧ ∀ x, ∑ j, x j * g (basisVec j) x = n * f x

private lemma mode_of_jet {n : ℝ} {f f' b : E3 → ℝ} {g : E3 → E3 → ℝ}
    (hf : SFJet f g b)
    (ef : ∀ x, f x = f' x)
    (eb : ∀ x, b x = 0)
    (eg : ∀ x, ∑ j, x j * g (basisVec j) x = n * f' x) :
    SMode n f' (fun _ => 0) := by
  exact ⟨g, hf.adapt ef (fun _ _ => rfl) eb, eg⟩

private lemma SMode.term {n : ℝ} {f b : E3 → ℝ}
    (hf : SMode n f b) (m : ℤ) (a : ℝ) :
    ∃ g, SFJet (fun x => a * ‖x‖ ^ m * f x) g
      (fun x => a * (m : ℝ) * ((m : ℝ) + 2 * n + 1) *
        ‖x‖ ^ (m - 2) * f x + a * ‖x‖ ^ m * b x) := by
  obtain ⟨g, hj, he⟩ := hf
  have ht := ((radialJet m).scale a).mul hj
  refine ⟨_, ht.adapt (fun _ => rfl) (fun _ _ => rfl) ?_⟩
  intro x
  have hs :
      (∑ j, a * ((m : ℝ) * ‖x‖ ^ (m - 2) * dot3 (basisVec j) x) *
        g (basisVec j) x) =
        a * ((m : ℝ) * ‖x‖ ^ (m - 2)) * (n * f x) := by
    rw [← he x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [dot3_basis]
    ring
  rw [hs]
  ring

private structure SChannel (l : ℕ) (H : E3 → ℝ) (G : E3 → E3) : Prop where
  base : SFJet H (fun v x => dot3 v (G x)) (fun _ => 0)
  euler : ∀ x, dot3 x (G x) = (l : ℝ) * H x
  grad : ∀ i, SMode ((l : ℝ) - 1) (fun x => G x i) (fun _ => 0)

private lemma SChannel.times_coord {l : ℕ} {H : E3 → ℝ} {G : E3 → E3}
    (hc : SChannel l H G) (i : Fin 3) :
    SMode ((l : ℝ) + 1) (fun x => H x * x i) (fun x => 2 * G x i) := by
  have h := hc.base.mul (coordJet i)
  refine ⟨_, h.adapt (fun _ => rfl) (fun _ _ => rfl) ?_, ?_⟩
  · intro x
    simp only [dot3_basis]
    simp [basisVec, EuclideanSpace.single_apply]
  · intro x
    calc
      _ = dot3 x (G x) * x i + H x * x i := by
        fin_cases i <;>
          simp [dot3, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply] <;>
          ring
      _ = _ := by rw [hc.euler]; ring

private lemma channel20 : SChannel 2 H20 gradH20 := by
  let X := coordJet 0
  let Y := coordJet 1
  let Z := coordJet 2
  constructor
  · refine ((((Z.mul Z).scale 2).sub (X.mul X)).sub (Y.mul Y)).adapt ?_ ?_ ?_
    · intro x
      simp [H20]
      <;> ring
    · intro v x
      simp [dot3, Fin.sum_univ_three, gradH20]
      <;> ring
    · intro x
      norm_num [Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
      <;> ring
  · intro x
    norm_num [dot3, Fin.sum_univ_three, gradH20, H20]
    <;> ring
  · intro i
    fin_cases i
    · refine mode_of_jet (X.scale (-2)) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH20, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring
    · refine mode_of_jet (Y.scale (-2)) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH20, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring
    · refine mode_of_jet (Z.scale 4) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH20, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring

private lemma channel22 : SChannel 2 H22 gradH22 := by
  let X := coordJet 0
  let Y := coordJet 1
  constructor
  · refine ((X.mul X).sub (Y.mul Y)).adapt ?_ ?_ ?_
    · intro x
      simp [H22]
      <;> ring
    · intro v x
      simp [dot3, Fin.sum_univ_three, gradH22]
      <;> ring
    · intro x
      norm_num [Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
      <;> ring
  · intro x
    norm_num [dot3, Fin.sum_univ_three, gradH22, H22]
    <;> ring
  · intro i
    fin_cases i
    · refine mode_of_jet (X.scale 2) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH22, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring
    · refine mode_of_jet (Y.scale (-2)) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH22, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring
    · refine mode_of_jet (constJet 0) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH22, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]

private lemma channel4 : SChannel 4 H4 gradH4 := by
  let X := coordJet 0
  let Y := coordJet 1
  let Z := coordJet 2
  let X2 := X.mul X
  let Y2 := Y.mul Y
  let Z2 := Z.mul Z
  constructor
  · have h₁ := ((X2.mul X2).scale (-4)).add ((X2.mul Y2).scale 27)
    have h₂ := (h₁.sub ((X2.mul Z2).scale 3)).sub ((Y2.mul Y2).scale 4)
    have h₃ := (h₂.sub ((Y2.mul Z2).scale 3)).add (Z2.mul Z2)
    refine (h₃.scale 8).adapt ?_ ?_ ?_
    · intro x
      unfold H4
      ring
    · intro v x
      norm_num [dot3, Fin.sum_univ_three, gradH4]
      <;> ring
    · intro x
      norm_num [Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
      <;> ring
  · intro x
    norm_num [dot3, Fin.sum_univ_three, gradH4, H4]
    <;> ring
  · intro i
    fin_cases i
    · have h := (((X.mul X2).scale (-16)).add
        ((X.mul Y2).scale 54)).sub ((X.mul Z2).scale 6)
      refine mode_of_jet (h.scale 8) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH4, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring
    · have h := (((X2.mul Y).scale 54).sub
        ((Y.mul Y2).scale 16)).sub ((Y.mul Z2).scale 6)
      refine mode_of_jet (h.scale 8) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH4, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring
    · have h := (((X2.mul Z).scale (-6)).sub
        ((Y2.mul Z).scale 6)).add ((Z.mul Z2).scale 4)
      refine mode_of_jet (h.scale 8) ?_ ?_ ?_
      all_goals
        intro x
        norm_num [gradH4, Fin.sum_univ_three, basisVec, EuclideanSpace.single_apply]
        <;> ring

private lemma toroidal_mode (i : Fin 3) :
    SMode 3 (fun x => cross3 (gradH3 x) x i) (fun _ => 0) := by
  let X := coordJet 0
  let Y := coordJet 1
  let Z := coordJet 2
  fin_cases i
  · refine mode_of_jet (((X.mul Z).mul Z).sub ((X.mul Y).mul Y)) ?_ ?_ ?_
    all_goals
      intro x
      norm_num [gradH3, cross3, Fin.sum_univ_three, basisVec,
        EuclideanSpace.single_apply] <;> ring
  · refine mode_of_jet (((X.mul Y).mul X).sub ((Y.mul Z).mul Z)) ?_ ?_ ?_
    all_goals
      intro x
      norm_num [gradH3, cross3, Fin.sum_univ_three, basisVec,
        EuclideanSpace.single_apply] <;> ring
  · refine mode_of_jet (((Y.mul Z).mul Y).sub ((X.mul Z).mul X)) ?_ ?_ ?_
    all_goals
      intro x
      norm_num [gradH3, cross3, Fin.sum_univ_three, basisVec,
        EuclideanSpace.single_apply] <;> ring

-- A scalar component of the Stokes equation.
private structure SEquation (i : Fin 3) (f p b : E3 → ℝ) : Prop where
  jet : ∃ g a, SFJet f g a
  pressure : SmoothOff p
  eqn : ∀ x, x ≠ 0 → -lap3 f x + dd p (basisVec i) x = b x

private lemma SEquation.diff {i : Fin 3} {f p b : E3 → ℝ}
    (h : SEquation i f p b) (x : E3) (hx : x ≠ 0) :
    DifferentiableAt ℝ f x := by
  obtain ⟨_, _, hj⟩ := h.jet
  exact hj.toSFDer.diff x hx

private lemma SEquation.adapt {i : Fin 3} {f p b f' p' b' : E3 → ℝ}
    (h : SEquation i f p b)
    (ef : ∀ x, f x = f' x) (ep : ∀ x, p x = p' x) (eb : ∀ x, b x = b' x) :
    SEquation i f' p' b' := by
  rw [← funext ef, ← funext ep, ← funext eb]
  exact h

private lemma SEquation.add {i : Fin 3} {f p b h q c : E3 → ℝ}
    (hf : SEquation i f p b) (hh : SEquation i h q c) :
    SEquation i (fun x => f x + h x) (fun x => p x + q x)
      (fun x => b x + c x) := by
  obtain ⟨g, a, hj⟩ := hf.jet
  obtain ⟨k, d, hk⟩ := hh.jet
  refine ⟨⟨_, _, hj.add hk⟩, ?_, ?_⟩
  · intro x hx
    exact (hf.pressure x hx).add (hh.pressure x hx)
  · intro x hx
    have e₁ := hf.eqn x hx
    have e₂ := hh.eqn x hx
    rw [hj.lap_eq x hx] at e₁
    rw [hk.lap_eq x hx] at e₂
    rw [(hj.add hk).lap_eq x hx,
      dd_add (hf.pressure.diff x hx) (hh.pressure.diff x hx)]
    linear_combination e₁ + e₂

private lemma zeroEquation (i : Fin 3) :
    SEquation i (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨_, _, constJet 0⟩, (constDer 0).smooth, ?_⟩
  intro x hx
  rw [(constJet 0).lap_eq x hx, dd_const]
  simp

private def pressureCoeff (l m a : ℝ) : ℝ :=
  m * (m + l - 1) * (m + 2 * l + 1) * a

private def forceCoeff (l m a : ℝ) : ℝ :=
  m * (m - 2) * (m + 2 * l + 1) * (m + 2 * l - 1) * a

private def polPressure (l : ℕ) (H : E3 → ℝ) (t : List (ℝ × ℤ)) (x : E3) : ℝ :=
  laurent (t.map fun ck => (pressureCoeff l ck.2 ck.1, ck.2 - 2)) ‖x‖ * H x

private def polForce (l : ℕ) (t : List (ℝ × ℤ)) (r : ℝ) : ℝ :=
  laurent (t.map fun ck => (forceCoeff l ck.2 ck.1, ck.2 - 4)) r

private def torForce (t : List (ℝ × ℤ)) (r : ℝ) : ℝ :=
  laurent (t.map fun ck =>
    (-(ck.2 : ℝ) * ((ck.2 : ℝ) + 7) * ck.1, ck.2 - 2)) r

private lemma pol_term {l : ℕ} {H : E3 → ℝ} {G : E3 → E3}
    (hc : SChannel l H G) (a : ℝ) (m : ℤ) (i : Fin 3) :
    SEquation i
      (fun x => (((l : ℝ) + 1 + m) * a * ‖x‖ ^ m) * G x i +
        (-(l : ℝ) * m * a * ‖x‖ ^ (m - 2)) * (H x * x i))
      (fun x => pressureCoeff l m a * ‖x‖ ^ (m - 2) * H x)
      (fun x => forceCoeff l m a * ‖x‖ ^ (m - 4) * H x * x i) := by
  obtain ⟨g, hg⟩ := (hc.grad i).term m (((l : ℝ) + 1 + m) * a)
  obtain ⟨k, hk⟩ := (hc.times_coord i).term (m - 2) (-(l : ℝ) * m * a)
  have hp := ((radialDer (m - 2)).scale (pressureCoeff l m a)).mul hc.base.toSFDer
  refine ⟨⟨_, _, hg.add hk⟩, hp.smooth, ?_⟩
  intro x hx
  rw [(hg.add hk).lap_eq x hx, hp.deriv (basisVec i) x hx,
    dot3_basis, dot3_basis]
  rw [show m - 2 - 2 = m - 4 by omega]
  simp only [Int.cast_sub, Int.cast_ofNat, pressureCoeff, forceCoeff]
  ring

private lemma tor_term (a : ℝ) (m : ℤ) (i : Fin 3) :
    SEquation i
      (fun x => a * ‖x‖ ^ m * cross3 (gradH3 x) x i)
      (fun _ => 0)
      (fun x => (-(m : ℝ) * ((m : ℝ) + 7) * a) *
        ‖x‖ ^ (m - 2) * cross3 (gradH3 x) x i) := by
  obtain ⟨g, hg⟩ := (toroidal_mode i).term m a
  refine ⟨⟨_, _, hg⟩, (constDer 0).smooth, ?_⟩
  intro x hx
  rw [hg.lap_eq x hx, dd_const]
  ring

private lemma e3_smul (a : ℝ) (x : E3) (i : Fin 3) :
    (a • x) i = a * x i := by
  rfl

private lemma e3_add (x y : E3) (i : Fin 3) :
    (x + y) i = x i + y i := by
  rfl

private lemma e3_sub (x y : E3) (i : Fin 3) :
    (x - y) i = x i - y i := by
  rfl

private lemma pol_equation {l : ℕ} {H : E3 → ℝ} {G : E3 → E3}
    (hc : SChannel l H G) (t : List (ℝ × ℤ)) (i : Fin 3) :
    SEquation i (fun x => poloidal l H G t x i)
      (polPressure l H t) (fun x => polForce l t ‖x‖ * H x * x i) := by
  induction t with
  | nil =>
    refine (zeroEquation i).adapt ?_ ?_ ?_
    all_goals
      intro x
      simp [poloidal, polPressure, polForce, laurent, e3_smul, e3_add]
  | cons ck t ih =>
    obtain ⟨a, m⟩ := ck
    refine ((pol_term hc a m i).add ih).adapt ?_ ?_ ?_
    all_goals
      intro x
      simp only [poloidal, polPressure, polForce, laurent, List.map_cons,
        List.sum_cons, e3_smul, e3_add]
      <;> ring

private lemma tor_equation (t : List (ℝ × ℤ)) (i : Fin 3) :
    SEquation i (fun x => toroidal gradH3 t x i)
      (fun _ => 0) (fun x => torForce t ‖x‖ * cross3 (gradH3 x) x i) := by
  induction t with
  | nil =>
    refine (zeroEquation i).adapt ?_ ?_ ?_
    all_goals
      intro x
      simp [toroidal, torForce, laurent, e3_smul]
  | cons ck t ih =>
    obtain ⟨a, m⟩ := ck
    refine ((tor_term a m i).add ih).adapt ?_ ?_ ?_
    all_goals
      intro x
      simp only [toroidal, torForce, laurent, List.map_cons, List.sum_cons,
        e3_smul, zero_add]
      <;> ring

private def qRad (r : ℝ) : ℝ :=
  5 / 6 * (r ^ (-5 : ℤ) - r ^ (-7 : ℤ))

private def b20Rad (r : ℝ) : ℝ :=
  -5 / 7 * r ^ (-10 : ℤ) + 25 / 42 * r ^ (-8 : ℤ) + 5 / 42 * r ^ (-5 : ℤ)

private def b22Rad (r : ℝ) : ℝ :=
  5 / 6 * r ^ (-5 : ℤ)

private def b4Rad (r : ℝ) : ℝ :=
  5 / 224 * r ^ (-12 : ℤ) - 5 / 112 * r ^ (-10 : ℤ) + 5 / 224 * r ^ (-7 : ℤ)

private lemma tor_force_eq (L r : ℝ) : torForce (tT3 L) r = qRad r := by
  norm_num [torForce, tT3, laurent, qRad]
  <;> ring

private lemma force20_eq (L r : ℝ) : polForce 2 (tP20 L) r = b20Rad r := by
  norm_num [polForce, tP20, laurent, forceCoeff, b20Rad]
  <;> ring

private lemma force22_eq (L r : ℝ) : polForce 2 (tP22 L) r = b22Rad r := by
  norm_num [polForce, tP22, laurent, forceCoeff, b22Rad]
  <;> ring

private lemma force4_eq (L r : ℝ) : polForce 4 (tP4 L) r = b4Rad r := by
  norm_num [polForce, tP4, laurent, forceCoeff, b4Rad]
  <;> ring

private def shellPressurePart (L : ℝ) (x : E3) : ℝ :=
  polPressure 2 H20 (tP20 L) x + polPressure 2 H22 (tP22 L) x +
    polPressure 4 H4 (tP4 L) x

private def shellForcePart (i : Fin 3) (x : E3) : ℝ :=
  qRad ‖x‖ * cross3 (gradH3 x) x i +
    b20Rad ‖x‖ * H20 x * x i + b22Rad ‖x‖ * H22 x * x i +
    b4Rad ‖x‖ * H4 x * x i

private lemma shell_equation (L : ℝ) (i : Fin 3) :
    SEquation i (fun x => wShell L x i) (shellPressurePart L) (shellForcePart i) := by
  have h := (((tor_equation (tT3 L) i).add
    (pol_equation channel20 (tP20 L) i)).add
    (pol_equation channel22 (tP22 L) i)).add
    (pol_equation channel4 (tP4 L) i)
  refine h.adapt ?_ ?_ ?_
  · intro x
    simp only [wShell, e3_add]
  · intro x
    simp [shellPressurePart]
  · intro x
    simp only [shellForcePart, tor_force_eq, force20_eq, force22_eq, force4_eq]

-- The pressure of the convective force in reduced coordinates.
private def freePressure (x : E3) : ℝ :=
  (-5 / 24 * ‖x‖ ^ (-6 : ℤ) + 5 / 24 * ‖x‖ ^ (-4 : ℤ) +
    5 / 12 * ‖x‖ ^ (-1 : ℤ)) +
  (1 / 8 * ‖x‖ ^ (-10 : ℤ) - 1 / 4 * ‖x‖ ^ (-5 : ℤ)) *
    (x 0 * x 0 + x 1 * x 1) +
  (5 / 12 * ‖x‖ ^ (-5 : ℤ) - 5 / 12 * ‖x‖ ^ (-3 : ℤ)) *
    (x 0 * x 0 - x 1 * x 1) +
  (5 / 8 * ‖x‖ ^ (-12 : ℤ) - 15 / 8 * ‖x‖ ^ (-10 : ℤ) +
    5 / 2 * ‖x‖ ^ (-7 : ℤ) - 5 / 4 * ‖x‖ ^ (-5 : ℤ)) *
    (x 0 * x 0 * (x 1 * x 1))

private def velA (r : ℝ) : ℝ := 1 - 1 / 2 * r ^ (-5 : ℤ)

private def velB (r : ℝ) : ℝ := -1 / 2 * r ^ (-5 : ℤ)

private def velC (r : ℝ) : ℝ :=
  5 / 2 * r ^ (-7 : ℤ) - 5 / 2 * r ^ (-5 : ℤ)

private lemma velocity_eq (x : E3) (i : Fin 3) :
    uIso 1 1 x i =
      basisVec 0 i * (velA ‖x‖ * x 1) +
      basisVec 1 i * (velB ‖x‖ * x 0) +
      velC ‖x‖ * (x 0 * x 1) * x i := by
  simp only [uIso, e3_smul, e3_sub, e3_add, velA, velB, velC]
  norm_num [zpow_neg, div_eq_mul_inv]
  <;> ring

private lemma velocity_dot (x : E3) :
    dot3 (uIso 1 1 x) x =
      x 0 * x 1 * (velA ‖x‖ + velB ‖x‖ + velC ‖x‖ * ‖x‖ ^ 2) := by
  rw [norm_sq_coords]
  simp only [dot3, Fin.sum_univ_three, velocity_eq]
  norm_num [basisVec, EuclideanSpace.single_apply]
  <;> ring

private def velocityD (i : Fin 3) (v x : E3) : ℝ :=
  basisVec 0 i * (5 / 2 * ‖x‖ ^ (-7 : ℤ) * dot3 v x * x 1 +
    velA ‖x‖ * v 1) +
  basisVec 1 i * (5 / 2 * ‖x‖ ^ (-7 : ℤ) * dot3 v x * x 0 +
    velB ‖x‖ * v 0) +
  ((-35 / 2 * ‖x‖ ^ (-9 : ℤ) + 25 / 2 * ‖x‖ ^ (-7 : ℤ)) *
    dot3 v x * (x 0 * x 1) + velC ‖x‖ * (v 0 * x 1 + x 0 * v 1)) * x i +
  velC ‖x‖ * (x 0 * x 1) * v i

private lemma velocity_der (i : Fin 3) :
    SFDer (fun x => uIso 1 1 x i) (velocityD i) := by
  have ha := (constDer 1).sub ((radialDer (-5)).scale (1 / 2))
  have hb := (radialDer (-5)).scale (-1 / 2)
  have hc := ((radialDer (-7)).scale (5 / 2)).sub
    ((radialDer (-5)).scale (5 / 2))
  have h₁ := (ha.mul (coordDer 1)).scale (basisVec 0 i)
  have h₂ := (hb.mul (coordDer 0)).scale (basisVec 1 i)
  have h₃ := (hc.mul ((coordDer 0).mul (coordDer 1))).mul (coordDer i)
  refine ((h₁.add h₂).add h₃).adapt ?_ ?_
  · intro x
    exact (velocity_eq x i).symm
  · intro v x
    norm_num [velocityD, velA, velB, velC]
    <;> ring

private lemma convect_eq (x : E3) (hx : x ≠ 0) (i : Fin 3) :
    convect (uIso 1 1) (uIso 1 1) x i =
      velocityD i (uIso 1 1 x) x := by
  have hu : DifferentiableAt ℝ (uIso 1 1) x :=
    vector_diff fun j => (velocity_der j).diff x hx
  unfold convect
  rw [vector_dd hu, (velocity_der i).deriv _ x hx]

private def freePressureD (v x : E3) : ℝ :=
  (5 / 4 * ‖x‖ ^ (-8 : ℤ) - 5 / 6 * ‖x‖ ^ (-6 : ℤ) -
    5 / 12 * ‖x‖ ^ (-3 : ℤ)) * dot3 v x +
  (-5 / 4 * ‖x‖ ^ (-12 : ℤ) + 5 / 4 * ‖x‖ ^ (-7 : ℤ)) *
    dot3 v x * (x 0 * x 0 + x 1 * x 1) +
  (1 / 8 * ‖x‖ ^ (-10 : ℤ) - 1 / 4 * ‖x‖ ^ (-5 : ℤ)) *
    (2 * x 0 * v 0 + 2 * x 1 * v 1) +
  (-25 / 12 * ‖x‖ ^ (-7 : ℤ) + 5 / 4 * ‖x‖ ^ (-5 : ℤ)) *
    dot3 v x * (x 0 * x 0 - x 1 * x 1) +
  (5 / 12 * ‖x‖ ^ (-5 : ℤ) - 5 / 12 * ‖x‖ ^ (-3 : ℤ)) *
    (2 * x 0 * v 0 - 2 * x 1 * v 1) +
  (-15 / 2 * ‖x‖ ^ (-14 : ℤ) + 75 / 4 * ‖x‖ ^ (-12 : ℤ) -
    35 / 2 * ‖x‖ ^ (-9 : ℤ) + 25 / 4 * ‖x‖ ^ (-7 : ℤ)) *
    dot3 v x * (x 0 * x 0 * (x 1 * x 1)) +
  (5 / 8 * ‖x‖ ^ (-12 : ℤ) - 15 / 8 * ‖x‖ ^ (-10 : ℤ) +
    5 / 2 * ‖x‖ ^ (-7 : ℤ) - 5 / 4 * ‖x‖ ^ (-5 : ℤ)) *
    (2 * x 0 * v 0 * (x 1 * x 1) + x 0 * x 0 * (2 * x 1 * v 1))

private lemma freePressure_der : SFDer freePressure freePressureD := by
  have h₀ := (((radialDer (-6)).scale (-5 / 24)).add
    ((radialDer (-4)).scale (5 / 24))).add ((radialDer (-1)).scale (5 / 12))
  have h₁ := ((radialDer (-10)).scale (1 / 8)).sub
    ((radialDer (-5)).scale (1 / 4))
  have h₂ := ((radialDer (-5)).scale (5 / 12)).sub
    ((radialDer (-3)).scale (5 / 12))
  have h₃ := ((((radialDer (-12)).scale (5 / 8)).sub
    ((radialDer (-10)).scale (15 / 8))).add
    ((radialDer (-7)).scale (5 / 2))).sub ((radialDer (-5)).scale (5 / 4))
  have X2 := (coordDer 0).mul (coordDer 0)
  have Y2 := (coordDer 1).mul (coordDer 1)
  have h := ((h₀.add (h₁.mul (X2.add Y2))).add
    (h₂.mul (X2.sub Y2))).add (h₃.mul (X2.mul Y2))
  refine h.adapt (fun _ => rfl) ?_
  intro v x
  norm_num [freePressureD]
  <;> ring

private lemma H20_reduced (x : E3) :
    H20 x = 2 * ‖x‖ ^ 2 - 3 * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [norm_sq_coords]
  unfold H20
  ring

private lemma H4_reduced (x : E3) :
    H4 x = 8 * ((‖x‖ ^ 2) ^ 2 - 5 * ‖x‖ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) +
      35 * x 0 ^ 2 * x 1 ^ 2) := by
  rw [norm_sq_coords]
  unfold H4
  ring

private lemma cross_reduced (x : E3) (i : Fin 3) :
    cross3 (gradH3 x) x i =
      basisVec 0 i * (x 0 * (‖x‖ ^ 2 - 3 * x 1 ^ 2)) +
      basisVec 1 i * (x 1 * (3 * x 0 ^ 2 - ‖x‖ ^ 2)) -
      (x 0 ^ 2 - x 1 ^ 2) * x i := by
  rw [norm_sq_coords]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;>
    norm_num [cross3, gradH3, basisVec, EuclideanSpace.single_apply] <;> ring

private lemma convective_algebra (x : E3) (hx : x ≠ 0) (i : Fin 3) :
    shellForcePart i x + freePressureD (basisVec i) x =
      velocityD i (uIso 1 1 x) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold shellForcePart freePressureD velocityD
  rw [cross_reduced, H20_reduced, H4_reduced]
  simp only [dot3_basis, velocity_dot, velocity_eq]
  fin_cases i <;>
    norm_num [H22, qRad, b20Rad, b22Rad, b4Rad, velA, velB, velC,
      basisVec, EuclideanSpace.single_apply, zpow_neg] <;>
    field_simp <;> ring

private lemma convective_decomposition (x : E3) (hx : x ≠ 0) (i : Fin 3) :
    shellForcePart i x + dd freePressure (basisVec i) x =
      convect (uIso 1 1) (uIso 1 1) x i := by
  rw [freePressure_der.deriv _ x hx, convect_eq x hx]
  exact convective_algebra x hx i

private lemma shell_vector_diff (L : ℝ) (x : E3) (hx : x ≠ 0) :
    DifferentiableAt ℝ (wShell L) x :=
  vector_diff fun i => (shell_equation L i).diff x hx

private lemma shell_lap_eq (L : ℝ) (x : E3) (hx : x ≠ 0) (i : Fin 3) :
    (∑ j, fderiv ℝ (fun y => fderiv ℝ (wShell L) y (basisVec j) i) x (basisVec j)) =
      lap3 (fun y => wShell L y i) x := by
  unfold lap3
  apply Finset.sum_congr rfl
  intro j _
  change dd (fun y => fderiv ℝ (wShell L) y (basisVec j) i) (basisVec j) x = _
  apply dd_congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact vector_dd (shell_vector_diff L y hy) (basisVec j) i

private lemma field_lap_eq {u : E3 → E3} (hu : ∀ i x, x ≠ 0 → DifferentiableAt ℝ (fun y => u y i) x) (x : E3)
    (hx : x ≠ 0) (i : Fin 3) :
    (∑ j, fderiv ℝ (fun y => fderiv ℝ u y (basisVec j) i) x (basisVec j)) = lap3 (fun y => u y i) x := by
  unfold lap3
  apply Finset.sum_congr rfl
  intro j _
  change dd (fun y => fderiv ℝ u y (basisVec j) i) (basisVec j) x = _
  apply dd_congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact vector_dd (vector_diff fun i => hu i y hy) (basisVec j) i

/-- The Stokes equation of a toroidal field of degree 3. -/
theorem toroidal_stokes (t : List (ℝ × ℤ)) (x : E3) (hx : x ≠ 0) (i : Fin 3) :
    -(∑ j, fderiv ℝ (fun y => fderiv ℝ (toroidal gradH3 t) y (basisVec j) i) x (basisVec j)) =
      laurent (t.map fun ck => (-(ck.2 : ℝ) * ((ck.2 : ℝ) + 7) * ck.1, ck.2 - 2)) ‖x‖ *
        cross3 (gradH3 x) x i := by
  rw [field_lap_eq (fun i x hx => (tor_equation t i).diff x hx) x hx i]
  have h := (tor_equation t i).eqn x hx
  rw [dd_const, add_zero] at h
  exact h

/-- The Stokes equation of a poloidal field in one of the three channels. -/
theorem poloidal_stokes {l : ℕ} {H : E3 → ℝ} {G : E3 → E3}
    (hh : (l = 2 ∧ H = H20 ∧ G = gradH20) ∨ (l = 2 ∧ H = H22 ∧ G = gradH22) ∨
      (l = 4 ∧ H = H4 ∧ G = gradH4)) (t : List (ℝ × ℤ)) :
    (∀ x : E3, x ≠ 0 → ContDiffAt ℝ ∞ (fun x : E3 => laurent (t.map fun ck =>
      ((ck.2 : ℝ) * (ck.2 + l - 1) * (ck.2 + 2 * l + 1) * ck.1, ck.2 - 2)) ‖x‖ * H x) x) ∧
    ∀ x : E3, x ≠ 0 → ∀ i,
      -(∑ j, fderiv ℝ (fun y => fderiv ℝ (poloidal l H G t) y (basisVec j) i) x (basisVec j)) +
        fderiv ℝ (fun x : E3 => laurent (t.map fun ck =>
          ((ck.2 : ℝ) * (ck.2 + l - 1) * (ck.2 + 2 * l + 1) * ck.1, ck.2 - 2)) ‖x‖ * H x) x (basisVec i) =
      laurent (t.map fun ck => ((ck.2 : ℝ) * (ck.2 - 2) * (ck.2 + 2 * l + 1) * (ck.2 + 2 * l - 1) * ck.1,
        ck.2 - 4)) ‖x‖ * H x * x i := by
  have hc : SChannel l H G := by
    rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact channel20
    · exact channel22
    · exact channel4
  refine ⟨fun x hx => (pol_equation hc t 0).pressure x hx, fun x hx i => ?_⟩
  rw [field_lap_eq (fun i x hx => (pol_equation hc t i).diff x hx) x hx i]
  exact (pol_equation hc t i).eqn x hx

/-- The Stokes equation holds pointwise away from the origin with a smooth pressure. -/
theorem wShell_stokes {L : ℝ} (hL : 1 < L) :
    ∃ p : E3 → ℝ, (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ p x) ∧ ∀ x, x ≠ 0 → ∀ i,
      -(∑ j, fderiv ℝ (fun y => fderiv ℝ (wShell L) y (basisVec j) i) x (basisVec j))
        + fderiv ℝ p x (basisVec i) = convect (uIso 1 1) (uIso 1 1) x i := by
  refine ⟨fun x => shellPressurePart L x + freePressure x, ?_, ?_⟩
  · intro x hx
    exact ((shell_equation L 0).pressure x hx).add (freePressure_der.smooth x hx)
  · intro x hx i
    have h := shell_equation L i
    rw [shell_lap_eq L x hx i]
    change -lap3 (fun y => wShell L y i) x +
      dd (fun y => shellPressurePart L y + freePressure y) (basisVec i) x = _
    rw [dd_add (h.pressure.diff x hx) (freePressure_der.diff x hx),
      ← add_assoc, h.eqn x hx]
    exact convective_decomposition x hx i

end SuspensionViscosity
