-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# The work of the convective force on the shell flow
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private lemma dot_three (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply] <;> ring

private lemma basisVec_coord (i j : Fin 3) :
    basisVec i j = if j = i then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Ne.symm h]

private lemma dot_e0 (x : E3) : ⟪basisVec 0, x⟫ = x 0 := by
  rw [dot_three]
  simp [basisVec_coord]

private lemma dot_e1 (x : E3) : ⟪basisVec 1, x⟫ = x 1 := by
  rw [dot_three]
  simp [basisVec_coord]

private def va (r : ℝ) := 1 - 1 / (2 * r ^ 5)
private def vb (r : ℝ) := -(1 / (2 * r ^ 5))
private def vc (r : ℝ) := 5 / 2 / r ^ 7 - 5 / 2 / r ^ 5
private def vd (r : ℝ) := 5 / (2 * r ^ 6)
private def ve (r : ℝ) := 5 / 2 * (5 / r ^ 6 - 7 / r ^ 8)
private def flux (r : ℝ) := va r + vb r + vc r * r ^ 2

private def isoFlow (x : E3) : E3 :=
  (va ‖x‖ * x 1) • basisVec 0 + (vb ‖x‖ * x 0) • basisVec 1 +
    (vc ‖x‖ * x 0 * x 1) • x

private lemma isoFlow_eq : uIso 1 1 = isoFlow := by
  funext x
  simp only [uIso, isoFlow, va, vb, vc, one_pow, one_smul, div_eq_mul_inv]
  module

private def forceA (r : ℝ) := va r * vb r
private def forceB (r : ℝ) := vd r * (flux r / r) + 2 * va r * vc r
private def forceC (r : ℝ) := vd r * (flux r / r) + 2 * vb r * vc r
private def forceD (r : ℝ) := vc r * vb r
private def forceE (r : ℝ) := vc r * va r
private def forceF (r : ℝ) := ve r * (flux r / r) + 3 * vc r ^ 2

private def forceAt (r : ℝ) (x : E3) : E3 :=
  ((forceA r + forceB r * x 1 ^ 2) * x 0) • basisVec 0 +
  ((forceA r + forceC r * x 0 ^ 2) * x 1) • basisVec 1 +
  (forceD r * x 0 ^ 2 + forceE r * x 1 ^ 2 +
    forceF r * (x 0 ^ 2 * x 1 ^ 2)) • x

private lemma va_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt va (vd r) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub
    ((hasDerivAt_const r (1 : ℝ)).div
      ((hasDerivAt_id' r).pow 5 |>.const_mul 2) (by simp [hr]))
  convert h using 1
  · rfl
  · simp only [vd, Pi.pow_apply]
    field_simp <;> ring

private lemma vb_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt vb (vd r) r := by
  have h := ((hasDerivAt_const r (1 : ℝ)).div
    ((hasDerivAt_id' r).pow 5 |>.const_mul 2) (by simp [hr])).neg
  convert h using 1
  · rfl
  · simp only [vd, Pi.pow_apply]
    field_simp <;> ring

private lemma vc_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt vc (ve r) r := by
  have h := ((hasDerivAt_const r (5 / 2 : ℝ)).div
    ((hasDerivAt_id' r).pow 7) (by simp [hr])).sub
      ((hasDerivAt_const r (5 / 2 : ℝ)).div
        ((hasDerivAt_id' r).pow 5) (by simp [hr]))
  convert h using 1
  · rfl
  · simp only [ve, Pi.pow_apply]
    field_simp <;> ring

private lemma norm_line_deriv (x v : E3) (hx : ‖x‖ ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x + t • v‖) (⟪x, v⟫ / ‖x‖) 0 := by
  have he : (fun t : ℝ => ‖x + t • v‖) =
      (fun t : ℝ => Real.sqrt
        (‖x‖ ^ 2 + 2 * ⟪x, v⟫ * t + ‖v‖ ^ 2 * t ^ 2)) := by
    funext t
    have hsq : ‖x + t • v‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * ⟪x, v⟫ * t + ‖v‖ ^ 2 * t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm v x]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  have h := ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
    ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ⟪x, v⟫))).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (‖v‖ ^ 2))
  have hs := h.sqrt (by simp [hx])
  convert hs using 1
  · simp [Real.sqrt_sq (norm_nonneg x)]
    field_simp
    <;> ring

private lemma isoFlow_dot (x : E3) :
    ⟪x, isoFlow x⟫ = flux ‖x‖ * x 0 * x 1 := by
  have he (i : Fin 3) : ⟪x, basisVec i⟫ = ⟪basisVec i, x⟫ := by
    apply real_inner_comm
  simp only [isoFlow, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, dot_e0, dot_e1]
  unfold flux
  ring

private lemma isoFlow_zero (x : E3) :
    isoFlow x 0 = va ‖x‖ * x 1 + vc ‖x‖ * x 0 * x 1 * x 0 := by
  simp [isoFlow, basisVec_coord]

private lemma isoFlow_one (x : E3) :
    isoFlow x 1 = vb ‖x‖ * x 0 + vc ‖x‖ * x 0 * x 1 * x 1 := by
  simp [isoFlow, basisVec_coord]

private lemma convect_eq_force (x : E3) (hx : ‖x‖ ≠ 0) :
    convect (uIso 1 1) (uIso 1 1) x = forceAt ‖x‖ x := by
  rw [convect, isoFlow_eq]
  let v := isoFlow x
  let p : ℝ → E3 := fun t => x + t • v
  have hp : HasDerivAt p v 0 := by
    simpa [p] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hp0 : p 0 = x := by simp [p]
  have hr : HasDerivAt (fun t => ‖p t‖) (⟪x, v⟫ / ‖x‖) 0 :=
    norm_line_deriv x v hx
  have hcoord (i : Fin 3) :
      HasDerivAt (fun t => p t i) (v i) 0 := by
    simpa [p] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i))
  have ha : HasDerivAt (fun t => va ‖p t‖)
      (vd ‖x‖ * (⟪x, v⟫ / ‖x‖)) 0 := by
    have h := (va_deriv (r := ‖p 0‖) (by simpa [hp0] using hx)).comp 0 hr
    simpa only [Function.comp_def, hp0] using h
  have hb : HasDerivAt (fun t => vb ‖p t‖)
      (vd ‖x‖ * (⟪x, v⟫ / ‖x‖)) 0 := by
    have h := (vb_deriv (r := ‖p 0‖) (by simpa [hp0] using hx)).comp 0 hr
    simpa only [Function.comp_def, hp0] using h
  have hc : HasDerivAt (fun t => vc ‖p t‖)
      (ve ‖x‖ * (⟪x, v⟫ / ‖x‖)) 0 := by
    have h := (vc_deriv (r := ‖p 0‖) (by simpa [hp0] using hx)).comp 0 hr
    simpa only [Function.comp_def, hp0] using h
  have hd := (((ha.mul (hcoord 1)).smul_const (basisVec 0)).add
    ((hb.mul (hcoord 0)).smul_const (basisVec 1))).add
      (((hc.mul (hcoord 0)).mul (hcoord 1)).smul hp)
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp hx
  have hdiff : DifferentiableAt ℝ isoFlow x := by
    have dn : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x := by
      exact (differentiableAt_id : DifferentiableAt ℝ (fun y : E3 => y) x).norm ℝ hx'
    have dc (i : Fin 3) : DifferentiableAt ℝ (fun y : E3 => y i) x := by
      change DifferentiableAt ℝ (⇑(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) x
      exact ContinuousLinearMap.differentiableAt _
    have de (i : Fin 3) : DifferentiableAt ℝ (fun _ : E3 => basisVec i) x := by
      fun_prop
    have da := (va_deriv hx).differentiableAt.comp x dn
    have db := (vb_deriv hx).differentiableAt.comp x dn
    have dc' := (vc_deriv hx).differentiableAt.comp x dn
    exact (((da.mul (dc 1)).smul (de 0)).add
      ((db.mul (dc 0)).smul (de 1))).add
        (((dc'.mul (dc 0)).mul (dc 1)).smul differentiableAt_id)
  have hdiff' : DifferentiableAt ℝ isoFlow (p 0) := by rwa [hp0]
  have hline : HasDerivAt (fun t => isoFlow (p t))
      (fderiv ℝ isoFlow x v) 0 := by
    simpa only [Function.comp_def, hp0] using
      hdiff'.hasFDerivAt.comp_hasDerivAt 0 hp
  change fderiv ℝ isoFlow x v = _
  rw [hline.unique hd]
  have hv0 : v 0 = va ‖x‖ * x 1 + vc ‖x‖ * x 0 * x 1 * x 0 :=
    isoFlow_zero x
  have hv1 : v 1 = vb ‖x‖ * x 0 + vc ‖x‖ * x 0 * x 1 * x 1 :=
    isoFlow_one x
  have hv : ⟪x, v⟫ = flux ‖x‖ * x 0 * x 1 := isoFlow_dot x
  simp only [Pi.mul_apply, hp0, hv, hv0, hv1]
  unfold v isoFlow forceAt forceA forceB forceC forceD forceE forceF
  simp only [div_eq_mul_inv]
  module

-- Angular moments on a sphere of radius r.

def oddProduct : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (n : ℝ) + 1) * oddProduct n

def moment (i j k : ℕ) : ℝ :=
  oddProduct i * oddProduct j * oddProduct k / oddProduct (i + j + k + 1)

def monomial3 (i j k : ℕ) (x : E3) : ℝ :=
  x 0 ^ (2 * i) * x 1 ^ (2 * j) * x 2 ^ (2 * k)

private def AngMean (μ : Measure E3) (f : E3 → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = a

private lemma AngMean.adjust {μ : Measure E3} {f g : E3 → ℝ} {a b : ℝ}
    (h : AngMean μ f a) (hf : ∀ᵐ x ∂μ, f x = g x) (ha : a = b) :
    AngMean μ g b := by
  exact ⟨h.1.congr hf, (integral_congr_ae hf).symm.trans (h.2.trans ha)⟩

private lemma AngMean.add {μ : Measure E3} {f g : E3 → ℝ} {a b : ℝ}
    (h : AngMean μ f a) (k : AngMean μ g b) :
    AngMean μ (fun x => f x + g x) (a + b) := by
  refine ⟨h.1.add k.1, ?_⟩
  rw [integral_add h.1 k.1, h.2, k.2]

private lemma AngMean.scale {μ : Measure E3} {f : E3 → ℝ} {a : ℝ}
    (h : AngMean μ f a) (c : ℝ) :
    AngMean μ (fun x => c * f x) (c * a) := by
  refine ⟨h.1.const_mul c, ?_⟩
  rw [integral_const_mul, h.2]

private def SphereMoments (μ : Measure E3) (r : ℝ) : Prop :=
  ∀ i j k : ℕ, AngMean μ (monomial3 i j k)
    (moment i j k * r ^ (2 * (i + j + k)))

private structure AngRow (μ : Measure E3) (r : ℝ) (n : ℕ)
    (f : E3 → ℝ) (a b c : ℝ) : Prop where
  mx : AngMean μ (fun x => x 0 ^ 2 * f x) (a * r ^ (n + 2))
  my : AngMean μ (fun x => x 1 ^ 2 * f x) (b * r ^ (n + 2))
  mxy : AngMean μ (fun x => x 0 ^ 2 * x 1 ^ 2 * f x) (c * r ^ (n + 4))

private lemma AngRow.add {μ : Measure E3} {r : ℝ} {n : ℕ}
    {f g : E3 → ℝ} {a b c d e q : ℝ}
    (h : AngRow μ r n f a b c) (k : AngRow μ r n g d e q) :
    AngRow μ r n (fun x => f x + g x) (a + d) (b + e) (c + q) := by
  constructor
  · exact (h.mx.add k.mx).adjust (Eventually.of_forall fun x => by ring) (by ring)
  · exact (h.my.add k.my).adjust (Eventually.of_forall fun x => by ring) (by ring)
  · exact (h.mxy.add k.mxy).adjust (Eventually.of_forall fun x => by ring) (by ring)

private lemma AngRow.scale {μ : Measure E3} {r : ℝ} {n : ℕ}
    {f : E3 → ℝ} {a b c : ℝ}
    (h : AngRow μ r n f a b c) (d : ℝ) :
    AngRow μ r n (fun x => d * f x) (d * a) (d * b) (d * c) := by
  constructor
  · exact (h.mx.scale d).adjust (Eventually.of_forall fun x => by ring) (by ring)
  · exact (h.my.scale d).adjust (Eventually.of_forall fun x => by ring) (by ring)
  · exact (h.mxy.scale d).adjust (Eventually.of_forall fun x => by ring) (by ring)

private lemma row_monomial {μ : Measure E3} {r : ℝ}
    (hm : SphereMoments μ r) (i j k : ℕ) :
    AngRow μ r (2 * (i + j + k)) (monomial3 i j k)
      (moment (i + 1) j k) (moment i (j + 1) k) (moment (i + 1) (j + 1) k) := by
  constructor
  · refine (hm (i + 1) j k).adjust (Eventually.of_forall fun x => ?_) ?_
    · simp only [monomial3]
      ring
    · ring
  · refine (hm i (j + 1) k).adjust (Eventually.of_forall fun x => ?_) ?_
    · simp only [monomial3]
      ring
    · ring
  · refine (hm (i + 1) (j + 1) k).adjust (Eventually.of_forall fun x => ?_) ?_
    · simp only [monomial3]
      ring
    · ring

-- The first two components of g are x₀ h₀ and x₁ h₁.

private def angular (n : ℕ) (l a₀ c₀ b₁ c₁ a b c r u v : ℝ) : ℝ :=
  u * (forceA r * (a₀ * r ^ (n + 2)) + forceB r * (c₀ * r ^ (n + 4)) +
    forceA r * (b₁ * r ^ (n + 2)) + forceC r * (c₁ * r ^ (n + 4))) +
  (v * forceA r + (l * u + r ^ 2 * v) * forceD r) * (a * r ^ (n + 2 + 2)) +
  (v * forceA r + (l * u + r ^ 2 * v) * forceE r) * (b * r ^ (n + 2 + 2)) +
  (v * (forceB r + forceC r) + (l * u + r ^ 2 * v) * forceF r) *
    (c * r ^ (n + 2 + 4))

private lemma angular_mean {μ : Measure E3} {r : ℝ}
    (hr : ∀ᵐ x ∂μ, ‖x‖ = r)
    {n : ℕ} {h₀ h₁ h : E3 → ℝ}
    {a₀ b₀ c₀ a₁ b₁ c₁ a b c : ℝ}
    (g : E3 → E3) (H : E3 → ℝ) (l u v : ℝ)
    (h0 : AngRow μ r n h₀ a₀ b₀ c₀)
    (h1 : AngRow μ r n h₁ a₁ b₁ c₁)
    (hh : AngRow μ r (n + 2) h a b c)
    (hg0 : ∀ x, g x 0 = x 0 * h₀ x)
    (hg1 : ∀ x, g x 1 = x 1 * h₁ x)
    (hg : ∀ x, ⟪x, g x⟫ = l * H x)
    (hH : ∀ x, h x = H x) :
    AngMean μ (fun x => ⟪forceAt r x, u • g x + (v * H x) • x⟫)
      (angular n l a₀ c₀ b₁ c₁ a b c r u v) := by
  have ht := ((((h0.mx.scale (forceA r)).add (h0.mxy.scale (forceB r))).add
    (h1.my.scale (forceA r))).add (h1.mxy.scale (forceC r))).scale u
  have hx := hh.mx.scale (v * forceA r + (l * u + r ^ 2 * v) * forceD r)
  have hy := hh.my.scale (v * forceA r + (l * u + r ^ 2 * v) * forceE r)
  have hxy := hh.mxy.scale
    (v * (forceB r + forceC r) + (l * u + r ^ 2 * v) * forceF r)
  refine (((ht.add hx).add hy).add hxy).adjust ?_ rfl
  filter_upwards [hr] with x hx'
  simp only [forceAt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, dot_e0, dot_e1, real_inner_self_eq_norm_sq,
    hg0 x, hg1 x, hg x, hH x, hx']
  ring

private def angT (r q : ℝ) : ℝ :=
  angular 2 0 0 (-2 / 105) 0 (2 / 105) 0 0 0 r q 0

private def ang20 (r u v : ℝ) : ℝ :=
  angular 0 2 (-2 / 3) (-2 / 15) (-2 / 3) (-2 / 15)
    (-2 / 15) (-2 / 15) (-4 / 105) r u v

private def ang22 (r u v : ℝ) : ℝ :=
  angular 0 2 (2 / 3) (2 / 15) (-2 / 3) (-2 / 15)
    (2 / 15) (-2 / 15) 0 r u v

private def ang4 (r u v : ℝ) : ℝ :=
  angular 2 4 0 (288 / 35) 0 (288 / 35) 0 0 (32 / 35) r u v

private lemma mean_T {μ : Measure E3} {r : ℝ}
    (hr : ∀ᵐ x ∂μ, ‖x‖ = r) (hm : SphereMoments μ r) (q : ℝ) :
    AngMean μ (fun x => ⟪forceAt r x, q • cross3 (gradH3 x) x⟫) (angT r q) := by
  have X := row_monomial hm 1 0 0
  have Y := row_monomial hm 0 1 0
  have Z := row_monomial hm 0 0 1
  have XX := row_monomial hm 2 0 0
  have h := angular_mean hr (fun x => cross3 (gradH3 x) x) (fun _ => 0)
    0 q 0 (Z.add (Y.scale (-1))) (X.add (Z.scale (-1))) (XX.scale 0)
    (by intro x; simp [cross3, gradH3, monomial3]; ring)
    (by intro x; simp [cross3, gradH3, monomial3]; ring)
    (by intro x; simp [dot_three, cross3, gradH3]; ring)
    (by intro x; simp)
  refine h.adjust (Eventually.of_forall fun x => by simp) ?_
  norm_num [angT, angular, moment, oddProduct] <;> ring

private lemma mean_20 {μ : Measure E3} {r : ℝ}
    (hr : ∀ᵐ x ∂μ, ‖x‖ = r) (hm : SphereMoments μ r) (u v : ℝ) :
    AngMean μ (fun x => ⟪forceAt r x, u • gradH20 x + (v * H20 x) • x⟫)
      (ang20 r u v) := by
  have I := row_monomial hm 0 0 0
  have X := row_monomial hm 1 0 0
  have Y := row_monomial hm 0 1 0
  have Z := row_monomial hm 0 0 1
  have h := angular_mean hr gradH20 H20 2 u v
    (I.scale (-2)) (I.scale (-2))
    (((Z.scale 2).add (X.scale (-1))).add (Y.scale (-1)))
    (by intro x; simp [gradH20, monomial3]; ring)
    (by intro x; simp [gradH20, monomial3]; ring)
    (by intro x; simp [dot_three, gradH20, H20]; ring)
    (by intro x; simp [monomial3, H20]; ring)
  refine h.adjust (Eventually.of_forall fun _ => rfl) ?_
  norm_num [ang20, angular, moment, oddProduct] <;> ring

private lemma mean_22 {μ : Measure E3} {r : ℝ}
    (hr : ∀ᵐ x ∂μ, ‖x‖ = r) (hm : SphereMoments μ r) (u v : ℝ) :
    AngMean μ (fun x => ⟪forceAt r x, u • gradH22 x + (v * H22 x) • x⟫)
      (ang22 r u v) := by
  have I := row_monomial hm 0 0 0
  have X := row_monomial hm 1 0 0
  have Y := row_monomial hm 0 1 0
  have h := angular_mean hr gradH22 H22 2 u v
    (I.scale 2) (I.scale (-2)) (X.add (Y.scale (-1)))
    (by intro x; simp [gradH22, monomial3]; ring)
    (by intro x; simp [gradH22, monomial3]; ring)
    (by intro x; simp [dot_three, gradH22, H22]; ring)
    (by intro x; simp [monomial3, H22]; ring)
  refine h.adjust (Eventually.of_forall fun _ => rfl) ?_
  norm_num [ang22, angular, moment, oddProduct] <;> ring

private lemma mean_4 {μ : Measure E3} {r : ℝ}
    (hr : ∀ᵐ x ∂μ, ‖x‖ = r) (hm : SphereMoments μ r) (u v : ℝ) :
    AngMean μ (fun x => ⟪forceAt r x, u • gradH4 x + (v * H4 x) • x⟫)
      (ang4 r u v) := by
  have X := row_monomial hm 1 0 0
  have Y := row_monomial hm 0 1 0
  have Z := row_monomial hm 0 0 1
  have XX := row_monomial hm 2 0 0
  have YY := row_monomial hm 0 2 0
  have ZZ := row_monomial hm 0 0 2
  have XY := row_monomial hm 1 1 0
  have XZ := row_monomial hm 1 0 1
  have YZ := row_monomial hm 0 1 1
  have h0 := (((X.scale (-16)).add (Y.scale 54)).add (Z.scale (-6))).scale 8
  have h1 := (((X.scale 54).add (Y.scale (-16))).add (Z.scale (-6))).scale 8
  have hh := ((((((XX.scale (-4)).add (XY.scale 27)).add (XZ.scale (-3))).add
    (YY.scale (-4))).add (YZ.scale (-3))).add ZZ).scale 8
  have h := angular_mean hr gradH4 H4 4 u v h0 h1 hh
    (by intro x; simp [gradH4, monomial3]; ring)
    (by intro x; simp [gradH4, monomial3]; ring)
    (by intro x; simp [dot_three, gradH4, H4]; ring)
    (by intro x; simp [monomial3, H4]; ring)
  refine h.adjust (Eventually.of_forall fun _ => rfl) ?_
  norm_num [ang4, angular, moment, oddProduct] <;> ring

-- Radial coefficients and their weighted sums.

private def radU (l : ℕ) (t : List (ℝ × ℤ)) (r : ℝ) :=
  laurent (t.map fun ck => (((l : ℝ) + 1 + ck.2) * ck.1, ck.2)) r

private def radV (l : ℕ) (t : List (ℝ × ℤ)) (r : ℝ) :=
  laurent (t.map fun ck => (-(l : ℝ) * ck.2 * ck.1, ck.2 - 2)) r

private def series (w : ℤ → (ℤ → ℝ) → ℝ) (t : List (ℝ × ℤ))
    (p : ℤ → ℝ) : ℝ :=
  (t.map fun ck => ck.1 * w ck.2 p).sum

private def weightT (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  2 / 21 * p (k + 3) + (-2 / 21) * p (k + 1)

private def weight20 (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  (12 / 7 - 12 * (k : ℝ) / 35) * p (k - 6) +
  (-33 / 7 + 3 * (k : ℝ) / 7) * p (k - 4) +
  20 / 7 * p (k - 2) +
  (-6 * (k : ℝ) / 35) * p (k - 1) +
  (8 / 7 + 2 * (k : ℝ) / 7) * p (k + 1)

private def weight22 (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  (2 * (k : ℝ) / 3) * p (k - 1) + (-2 * (k : ℝ) / 3) * p (k + 1)

private def weight4 (k : ℤ) (p : ℤ → ℝ) : ℝ :=
  80 / 7 * (((k : ℝ) - 3) * p (k - 4) +
    (13 - 3 * (k : ℝ)) * p (k - 2) +
    (8 + 4 * (k : ℝ)) * p (k + 1) +
    (2 - 2 * (k : ℝ)) * p (k + 3) + (-20) * p k)

private lemma radial_T {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    r ^ 2 * angT r (laurent t r) =
      series weightT t (fun n => r ^ n) := by
  induction t with
  | nil => simp [laurent, series, angT, angular]
  | cons ck t ih =>
    rcases ck with ⟨c, k⟩
    have hstep : r ^ 2 * angT r (c * r ^ k) =
        c * weightT k (fun n => r ^ n) := by
      simp only [angT, angular, forceA, forceB, forceC, forceD, forceE, forceF,
        flux, va, vb, vc, vd, ve, weightT, zpow_add₀ hr]
      norm_num
      field_simp
      ring
    have hadd (a b : ℝ) : angT r (a + b) = angT r a + angT r b := by
      unfold angT angular
      ring
    change r ^ 2 * angT r (c * r ^ k + laurent t r) =
      c * weightT k (fun n => r ^ n) + series weightT t (fun n => r ^ n)
    rw [hadd, mul_add, hstep, ih]

private lemma radial_mode (l : ℕ) (r : ℝ) (G : ℝ → ℝ → ℝ)
    (w : ℤ → (ℤ → ℝ) → ℝ)
    (hzero : G 0 0 = 0)
    (hadd : ∀ a b c d, G (a + c) (b + d) = G a b + G c d)
    (hstep : ∀ (c : ℝ) (k : ℤ),
      r ^ 2 * G (((l : ℝ) + 1 + (k : ℝ)) * c * r ^ k)
        (-(l : ℝ) * (k : ℝ) * c * r ^ (k - 2)) =
        c * w k (fun n => r ^ n))
    (t : List (ℝ × ℤ)) :
    r ^ 2 * G (radU l t r) (radV l t r) =
      series w t (fun n => r ^ n) := by
  induction t with
  | nil => simp [radU, radV, laurent, series, hzero]
  | cons ck t ih =>
    rcases ck with ⟨c, k⟩
    change r ^ 2 * G
      (((l : ℝ) + 1 + (k : ℝ)) * c * r ^ k + radU l t r)
      (-(l : ℝ) * (k : ℝ) * c * r ^ (k - 2) + radV l t r) =
      c * w k (fun n => r ^ n) + series w t (fun n => r ^ n)
    rw [hadd, mul_add, hstep, ih]

private lemma radial_20 {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    r ^ 2 * ang20 r (radU 2 t r) (radV 2 t r) =
      series weight20 t (fun n => r ^ n) := by
  refine radial_mode 2 r (ang20 r) weight20 ?_ ?_ ?_ t
  · simp [ang20, angular]
  · intros
    unfold ang20 angular
    ring
  · intro c k
    simp only [ang20, angular, forceA, forceB, forceC, forceD, forceE, forceF,
      flux, va, vb, vc, vd, ve, weight20, zpow_sub₀ hr, zpow_add₀ hr]
    norm_num
    field_simp
    ring

private lemma radial_22 {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    r ^ 2 * ang22 r (radU 2 t r) (radV 2 t r) =
      series weight22 t (fun n => r ^ n) := by
  refine radial_mode 2 r (ang22 r) weight22 ?_ ?_ ?_ t
  · simp [ang22, angular]
  · intros
    unfold ang22 angular
    ring
  · intro c k
    simp only [ang22, angular, forceA, forceB, forceC, forceD, forceE, forceF,
      flux, va, vb, vc, vd, ve, weight22, zpow_sub₀ hr, zpow_add₀ hr]
    norm_num
    field_simp
    ring

private lemma radial_4 {r : ℝ} (hr : r ≠ 0) (t : List (ℝ × ℤ)) :
    r ^ 2 * ang4 r (radU 4 t r) (radV 4 t r) =
      series weight4 t (fun n => r ^ n) := by
  refine radial_mode 4 r (ang4 r) weight4 ?_ ?_ ?_ t
  · simp [ang4, angular]
  · intros
    unfold ang4 angular
    ring
  · intro c k
    simp only [ang4, angular, forceA, forceB, forceC, forceD, forceE, forceF,
      flux, va, vb, vc, vd, ve, weight4, zpow_sub₀ hr, zpow_add₀ hr]
    norm_num
    field_simp
    ring

private def radialWork (L : ℝ) (p : ℤ → ℝ) : ℝ :=
  series weightT (tT3 L) p + series weight20 (tP20 L) p +
  series weight22 (tP22 L) p + series weight4 (tP4 L) p

private lemma shell_mean (L : ℝ) {r : ℝ} (hr : r ≠ 0)
    {μ : Measure E3} (hs : ∀ᵐ x ∂μ, ‖x‖ = r) (hm : SphereMoments μ r) :
    AngMean μ (fun x => r ^ 2 * ⟪forceAt ‖x‖ x, wShell L x⟫)
      (radialWork L (fun n => r ^ n)) := by
  have ht := mean_T hs hm (laurent (tT3 L) r)
  have h20 := mean_20 hs hm (radU 2 (tP20 L) r) (radV 2 (tP20 L) r)
  have h22 := mean_22 hs hm (radU 2 (tP22 L) r) (radV 2 (tP22 L) r)
  have h4 := mean_4 hs hm (radU 4 (tP4 L) r) (radV 4 (tP4 L) r)
  refine ((((ht.add h20).add h22).add h4).scale (r ^ 2)).adjust ?_ ?_
  · filter_upwards [hs] with x hx
    simp only [wShell, toroidal, poloidal, radU, radV, hx, inner_add_right]
  · rw [mul_add, mul_add, mul_add, radial_T hr, radial_20 hr,
      radial_22 hr, radial_4 hr]
    rfl

-- Integration of the radial Laurent polynomials.

private def primitive (L : ℝ) (n : ℤ) : ℝ :=
  (L ^ (n + 1) - 1) / ((n : ℝ) + 1)

private def RadValue (L : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  IntervalIntegrable f volume 1 L ∧ (∫ r in (1 : ℝ)..L, f r) = a

private lemma RadValue.add {L : ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RadValue L f a) (hg : RadValue L g b) :
    RadValue L (fun x => f x + g x) (a + b) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [intervalIntegral.integral_add hf.1 hg.1, hf.2, hg.2]

private lemma RadValue.scale {L : ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hf : RadValue L f a) (c : ℝ) :
    RadValue L (fun x => c * f x) (c * a) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [intervalIntegral.integral_const_mul, hf.2]

private lemma rad_zero (L : ℝ) : RadValue L (fun _ => 0) 0 := by
  constructor
  · exact intervalIntegrable_const
  · simp

private lemma interval_pos {L x : ℝ} (hL : 1 < L)
    (hx : x ∈ Set.uIcc 1 L) : 0 < x := by
  rw [Set.uIcc_of_le hL.le] at hx
  exact lt_of_lt_of_le zero_lt_one hx.1

private lemma rad_power {L : ℝ} (hL : 1 < L) (n : ℤ) (hn : n ≠ -1) :
    RadValue L (fun r => r ^ n) (primitive L n) := by
  have hn' : (n : ℝ) + 1 ≠ 0 := by
    have h : (n : ℝ) ≠ -1 := by exact_mod_cast hn
    intro he
    apply h
    linarith
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc 1 L) :
      HasDerivAt (fun r : ℝ => r ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
    apply hasDerivAt_zpow
    exact Or.inl (interval_pos hL hx).ne'
  have hi : IntervalIntegrable (fun r : ℝ => r ^ n) volume 1 L := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  refine ⟨hi, ?_⟩
  have hd (x : ℝ) (hx : x ∈ Set.uIcc 1 L) :
      HasDerivAt (fun r : ℝ => primitive r n) (x ^ n) x := by
    have hp : HasDerivAt (fun r : ℝ => r ^ (n + 1))
        (((n + 1 : ℤ) : ℝ) * x ^ (n + 1 - 1)) x := by
      apply hasDerivAt_zpow
      exact Or.inl (interval_pos hL hx).ne'
    have h := (hp.sub_const 1).div_const ((n : ℝ) + 1)
    convert h using 1
    · rfl
    · simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [primitive]

private lemma rad_term {L : ℝ} (hL : 1 < L) (c : ℝ) (n : ℤ)
    (h : n ≠ -1 ∨ c = 0) :
    RadValue L (fun r => c * r ^ n) (c * primitive L n) := by
  rcases h with hn | hc
  · exact (rad_power hL n hn).scale c
  · subst c
    simpa using rad_zero L

private lemma integrate_T {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => series weightT (tT3 L) (fun n => r ^ n))
      (series weightT (tT3 L) (primitive L)) := by
  simp only [series, tT3, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, weightT]
  repeat' first
    | apply RadValue.add
    | apply rad_term hL
    | apply RadValue.scale
    | exact rad_zero L
  all_goals norm_num

private lemma integrate_20 {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => series weight20 (tP20 L) (fun n => r ^ n))
      (series weight20 (tP20 L) (primitive L)) := by
  simp only [series, tP20, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, weight20]
  repeat' first
    | apply RadValue.add
    | apply rad_term hL
    | apply RadValue.scale
    | exact rad_zero L
  all_goals norm_num

private lemma integrate_22 {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => series weight22 (tP22 L) (fun n => r ^ n))
      (series weight22 (tP22 L) (primitive L)) := by
  simp only [series, tP22, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, weight22]
  repeat' first
    | apply RadValue.add
    | apply rad_term hL
    | apply RadValue.scale
    | exact rad_zero L
  all_goals norm_num

private lemma integrate_4 {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => series weight4 (tP4 L) (fun n => r ^ n))
      (series weight4 (tP4 L) (primitive L)) := by
  simp only [series, tP4, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, weight4]
  repeat' first
    | apply RadValue.add
    | apply rad_term hL
    | apply RadValue.scale
    | exact rad_zero L
  all_goals norm_num

private lemma integral_radial {L : ℝ} (hL : 1 < L) :
    RadValue L (fun r => radialWork L (fun n => r ^ n))
      (radialWork L (primitive L)) := by
  exact (((integrate_T hL).add (integrate_20 hL)).add
    (integrate_22 hL)).add (integrate_4 hL)

private lemma Q6_positive {L : ℝ} (hL : 1 < L) : 0 < Q6 L := by
  have h : 0 < L := by linarith
  unfold Q6
  positivity

private lemma Q14_positive {L : ℝ} (hL : 1 < L) : 0 < Q14 L := by
  have h : 0 < L := by linarith
  unfold Q14
  positivity

private lemma closed_T {L : ℝ} (hL : 1 < L) :
    series weightT (tT3 L) (primitive L) = cT3 L / 3 := by
  have h : 0 < L := by linarith
  have hd : 0 < L ^ 6 + L ^ 5 + L ^ 4 + L ^ 3 + L ^ 2 + L + 1 := by
    positivity
  norm_num [series, weightT, tT3, primitive, cT3, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma closed_20 {L : ℝ} (hL : 1 < L) :
    series weight20 (tP20 L) (primitive L) = cP20 L / 3 := by
  have h : 0 < L := by linarith
  have hq := Q6_positive hL
  norm_num [series, weight20, tP20, primitive, cP20, zpow_neg, zpow_natCast]
  field_simp
  simp only [Q6, P9]
  ring

private lemma closed_22 {L : ℝ} (hL : 1 < L) :
    series weight22 (tP22 L) (primitive L) = cP22 L / 3 := by
  have h : 0 < L := by linarith
  have hq := Q6_positive hL
  norm_num [series, weight22, tP22, primitive, cP22, zpow_neg, zpow_natCast]
  field_simp
  simp only [Q6]
  ring

private lemma closed_4 {L : ℝ} (hL : 1 < L) :
    series weight4 (tP4 L) (primitive L) = cP4 L / 3 := by
  have h : 0 < L := by linarith
  have hq := Q14_positive hL
  norm_num [series, weight4, tP4, primitive, cP4, zpow_neg, zpow_natCast]
  field_simp
  simp only [Q14, P17]
  ring

private lemma radial_closed {L : ℝ} (hL : 1 < L) :
    radialWork L (primitive L) = cInFull L / 3 := by
  unfold radialWork
  rw [closed_T hL, closed_20 hL, closed_22 hL, closed_4 hL]
  unfold cInFull
  ring

private lemma laurent_cont (t : List (ℝ × ℤ)) {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (laurent t) r := by
  induction t with
  | nil =>
    change ContinuousAt (fun _ : ℝ => (0 : ℝ)) r
    exact continuousAt_const
  | cons ck t ih =>
    change ContinuousAt (fun s => ck.1 * s ^ ck.2 + laurent t s) r
    have hp : HasDerivAt (fun s : ℝ => s ^ ck.2)
        ((ck.2 : ℝ) * r ^ (ck.2 - 1)) r := by
      apply hasDerivAt_zpow
      exact Or.inl hr
    exact (continuousAt_const.mul hp.continuousAt).add ih

private lemma shell_work_cont (L : ℝ) :
    ContinuousOn (fun x => ⟪forceAt ‖x‖ x, wShell L x⟫)
      {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ L} := by
  intro x hx
  have hn : ‖x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hn' : x ≠ 0 := norm_ne_zero_iff.mp hn
  have hl (t : List (ℝ × ℤ)) :
      ContinuousAt (fun y : E3 => laurent t ‖y‖) x :=
    (laurent_cont t hn).comp continuousAt_id.norm
  have hcoord (i : Fin 3) : ContinuousAt (fun y : E3 => y i) x :=
    (EuclideanSpace.proj i).continuous.continuousAt
  apply ContinuousAt.continuousWithinAt
  simp only [dot_three, forceAt, wShell, toroidal, poloidal, cross3,
    gradH3, gradH20, gradH22, gradH4, H20, H22, H4, forceA, forceB,
    forceC, forceD, forceE, forceF, flux, va, vb, vc, vd, ve,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_succ]
  fun_prop (disch := simp [hn, hn'])

-- Polar integration with normalized angular moments.

private abbrev ShellDir := ↥(Metric.sphere (0 : E3) 1)

private abbrev shellArea : Measure ShellDir :=
  (volume : Measure E3).toSphere

open Metric in
private lemma polar_integral (F : E3 → ℝ) (hF : Integrable F) :
    (∫ x, F x) =
      ∫ r in Set.Ioi (0 : ℝ),
        ∫ u : ShellDir, r ^ 2 * F (r • (u : E3)) ∂shellArea := by
  let S : Set E3 := {0}ᶜ
  let ν : Measure S := (volume : Measure E3).comap Subtype.val
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have hae : S =ᵐ[volume] (Set.univ : Set E3) := by
    have hn : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    simp [S, hx]
  have heq : (volume : Measure E3).restrict S = volume := by
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
  have hm : MeasurePreserving (Subtype.val : S → E3) ν volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext s hs
    unfold ν
    rw [Measure.map_apply measurable_subtype_coe hs,
      (MeasurableEmbedding.subtype_coe hS).comap_apply,
      Set.image_preimage_eq_inter_range, Subtype.range_coe,
      ← Measure.restrict_apply hs, heq]
  let e := (homeomorphUnitSphereProd E3).toMeasurableEquiv
  have hp : MeasurePreserving e ν
      (shellArea.prod (Measure.volumeIoiPow 2)) := by
    have h := Measure.measurePreserving_homeomorphUnitSphereProd
      (volume : Measure E3)
    rw [show Module.finrank ℝ E3 - 1 = 2 by simp [E3]] at h
    exact h
  have mp := hm.comp hp.symm
  have emb := (MeasurableEmbedding.subtype_coe hS).comp
    e.symm.measurableEmbedding
  let G : ShellDir × Set.Ioi (0 : ℝ) → ℝ :=
    fun z => F (z.2.val • z.1.val)
  have hG : Integrable G (shellArea.prod (Measure.volumeIoiPow 2)) := by
    rw [← mp.integrable_comp_emb emb] at hF
    exact hF
  calc
    _ = ∫ z, G z ∂shellArea.prod (Measure.volumeIoiPow 2) := by
      rw [← mp.integral_comp emb]
      <;> rfl
    _ = ∫ r : Set.Ioi (0 : ℝ), (∫ u : ShellDir, G (u, r) ∂shellArea)
          ∂Measure.volumeIoiPow 2 := integral_prod_symm G hG
    _ = _ := by
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
      · rw [← integral_subtype_comap measurableSet_Ioi]
        apply integral_congr_ae
        filter_upwards with r
        rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
          integral_const_mul]
        <;> rfl
      all_goals first | fun_prop | simp

private lemma coordinate_integral (F : (Fin 3 → ℝ) → ℝ) :
    (∫ x : E3, F (fun i => x i)) = ∫ x : Fin 3 → ℝ, F x := by
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).integral_comp' F

private lemma shellDir_norm (r : ℝ) (hr : 0 ≤ r) (u : ShellDir) :
    ‖r • (u : E3)‖ = r := by
  have hu : ‖(u : E3)‖ = 1 := by
    simpa [Metric.mem_sphere] using u.property
  rw [norm_smul, Real.norm_of_nonneg hr, hu, mul_one]

private lemma monomial3_smul (i j k : ℕ) (r : ℝ) (x : E3) :
    monomial3 i j k (r • x) =
      r ^ (2 * (i + j + k)) * monomial3 i j k x := by
  simp only [monomial3, PiLp.smul_apply, smul_eq_mul, mul_pow]
  ring

private lemma oddProduct_pos (n : ℕ) : 0 < oddProduct n := by
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
    rw [oddProduct]
    exact mul_pos (by positivity) ih

private def gaussMoment (n : ℕ) : ℝ :=
  oddProduct n * Real.sqrt Real.pi / 2 ^ n

private lemma gaussMoment_pos (n : ℕ) : 0 < gaussMoment n := by
  unfold gaussMoment
  have h := oddProduct_pos n
  positivity

private lemma gamma_half (n : ℕ) :
    Real.Gamma ((2 * (n : ℝ) + 1) / 2) = gaussMoment n := by
  induction n with
  | zero =>
    simpa [gaussMoment, oddProduct] using Real.Gamma_one_half_eq
  | succ n ih =>
    rw [Nat.cast_succ, show (2 * ((n : ℝ) + 1) + 1) / 2 =
      (2 * (n : ℝ) + 1) / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity), ih]
    simp only [gaussMoment, oddProduct, pow_succ]
    field_simp <;> ring

open Real in
private lemma gaussian_half (n : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (2 * n) * Real.exp (-(t ^ 2))) =
      gaussMoment n / 2 := by
  have hq : (-1 : ℝ) < ((2 * n : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (by norm_num) hq
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [h]
  push_cast
  rw [gamma_half]
  ring

private lemma integrable_of_positive_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {a : ℝ}
    (h : (∫ x, f x ∂μ) = a) (ha : 0 < a) : Integrable f μ := by
  by_contra hn
  rw [integral_undef hn] at h
  exact ha.ne h

private lemma gaussian_all (n : ℕ) :
    (∫ t : ℝ, t ^ (2 * n) * Real.exp (-(t ^ 2))) = gaussMoment n := by
  let F : ℝ → ℝ := fun t => t ^ (2 * n) * Real.exp (-(t ^ 2))
  let P := (Set.Ioi (0 : ℝ)).indicator F
  have hp : (∫ t, P t) = gaussMoment n / 2 := by
    unfold P
    rw [integral_indicator measurableSet_Ioi]
    exact gaussian_half n
  have hm : (∫ t, P (-t)) = gaussMoment n / 2 := by
    rw [integral_neg_eq_self]
    exact hp
  have hpos := half_pos (gaussMoment_pos n)
  have hip := integrable_of_positive_integral hp hpos
  have him := integrable_of_positive_integral hm hpos
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp [ae_iff]
  have he : F =ᵐ[volume] fun t => P t + P (-t) := by
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with ht | ht
    · have ht' : 0 < -t := neg_pos.mpr ht
      simp [P, F, Set.indicator, ht.not_gt, ht', pow_mul]
    · have ht' : ¬ 0 < -t := not_lt.mpr (neg_nonpos.mpr ht.le)
      simp [P, F, Set.indicator, ht, ht']
  change (∫ t, F t) = _
  rw [integral_congr_ae he, integral_add hip him, hp, hm]
  ring

private lemma gaussian_three (i j k : ℕ) :
    (∫ x : E3, monomial3 i j k x * Real.exp (-(‖x‖ ^ 2))) =
      gaussMoment i * gaussMoment j * gaussMoment k := by
  let ns : Fin 3 → ℕ := ![i, j, k]
  let F : Fin 3 → ℝ → ℝ :=
    fun l t => t ^ (2 * ns l) * Real.exp (-(t ^ 2))
  have he : (fun x : E3 => monomial3 i j k x * Real.exp (-(‖x‖ ^ 2))) =
      (fun x : E3 => ∏ l, F l (x l)) := by
    funext x
    have hn : -(‖x‖ ^ 2) = -(x 0 ^ 2) + -(x 1 ^ 2) + -(x 2 ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, dot_three]
      ring
    rw [hn, Real.exp_add, Real.exp_add]
    simp [monomial3, F, ns, Fin.prod_univ_succ]
    <;> ring
  rw [he, coordinate_integral (fun x => ∏ l, F l (x l)),
    integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ) F]
  simp [F, ns, Fin.prod_univ_succ, gaussian_all, mul_assoc]

private lemma gaussMoment_ratio (i j k : ℕ) :
    gaussMoment i * gaussMoment j * gaussMoment k =
      (4 * Real.pi * moment i j k) * (gaussMoment (i + j + k + 1) / 2) := by
  have hn := (oddProduct_pos (i + j + k + 1)).ne'
  rw [show 4 * Real.pi = 4 * Real.sqrt Real.pi ^ 2 by
    rw [Real.sq_sqrt Real.pi_pos.le]]
  simp only [gaussMoment, moment, pow_add, pow_one]
  field_simp <;> ring

private lemma area_monomial (i j k : ℕ) :
    (∫ u : ShellDir, monomial3 i j k (u : E3) ∂shellArea) =
      4 * Real.pi * moment i j k := by
  let F : E3 → ℝ := fun x => monomial3 i j k x * Real.exp (-(‖x‖ ^ 2))
  let M := ∫ u : ShellDir, monomial3 i j k (u : E3) ∂shellArea
  have hv : (∫ x, F x) = gaussMoment i * gaussMoment j * gaussMoment k :=
    gaussian_three i j k
  have hi := integrable_of_positive_integral hv
    (mul_pos (mul_pos (gaussMoment_pos i) (gaussMoment_pos j)) (gaussMoment_pos k))
  have hs (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      (∫ u : ShellDir, r ^ 2 * F (r • (u : E3)) ∂shellArea) =
        M * (r ^ (2 * (i + j + k + 1)) * Real.exp (-(r ^ 2))) := by
    unfold M
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    simp only [F, shellDir_norm r (le_of_lt hr), monomial3_smul]
    ring
  rw [polar_integral F hi, setIntegral_congr_fun measurableSet_Ioi hs,
    integral_const_mul, gaussian_half, gaussMoment_ratio] at hv
  exact mul_right_cancel₀ (half_pos (gaussMoment_pos (i + j + k + 1))).ne' hv

/-- The even moments of the unit sphere. -/
theorem sphere_monomial (i j k : ℕ) :
    ∫ u : ↥(Metric.sphere (0 : E3) 1), monomial3 i j k (u : E3) ∂((volume : Measure E3).toSphere) =
      4 * Real.pi * moment i j k := area_monomial i j k

private def directionLaw (r : ℝ) : Measure E3 :=
  Measure.map (fun u : ShellDir => r • (u : E3))
    (ENNReal.ofReal (4 * Real.pi)⁻¹ • shellArea)

private lemma direction_cont (r : ℝ) :
    Continuous (fun u : ShellDir => r • (u : E3)) := by
  fun_prop

private lemma direction_radius (r : ℝ) (hr : 0 ≤ r) :
    ∀ᵐ x ∂directionLaw r, ‖x‖ = r := by
  have hm : MeasurableSet {x : E3 | ‖x‖ = r} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  unfold directionLaw
  rw [ae_map_iff (direction_cont r).measurable.aemeasurable hm]
  exact Eventually.of_forall (shellDir_norm r hr)

private lemma direction_integral (r : ℝ) (f : E3 → ℝ)
    (hf : Integrable f (directionLaw r)) :
    (∫ u : ShellDir, f (r • (u : E3)) ∂shellArea) =
      4 * Real.pi * ∫ x, f x ∂directionLaw r := by
  unfold directionLaw at hf ⊢
  rw [integral_map (direction_cont r).measurable.aemeasurable
    hf.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma direction_moments (r : ℝ) :
    SphereMoments (directionLaw r) r := by
  intro i j k
  have hc : Continuous (monomial3 i j k) := by
    unfold monomial3
    fun_prop
  have hm : 0 < moment i j k := by
    unfold moment
    exact div_pos (mul_pos (mul_pos (oddProduct_pos i) (oddProduct_pos j))
      (oddProduct_pos k)) (oddProduct_pos _)
  have hu := integrable_of_positive_integral (area_monomial i j k)
    (mul_pos (by positivity) hm)
  have hi : Integrable (monomial3 i j k) (directionLaw r) := by
    unfold directionLaw
    rw [integrable_map_measure hc.aestronglyMeasurable
      (direction_cont r).measurable.aemeasurable]
    have h := hu.const_mul (r ^ (2 * (i + j + k)))
    have h' : Integrable (fun u : ShellDir =>
        monomial3 i j k (r • (u : E3))) shellArea := by
      simpa only [monomial3_smul] using h
    exact h'.smul_measure (by simp)
  refine ⟨hi, ?_⟩
  apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
  rw [← direction_integral r _ hi]
  simp only [monomial3_smul, integral_const_mul, area_monomial]
  ring

private lemma shell_polar {L : ℝ} (hL : 1 < L) (f : E3 → ℝ) (g : ℝ → ℝ)
    (hf : ContinuousOn f {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ L})
    (hg : IntervalIntegrable g volume 1 L)
    (hm : ∀ r ∈ Set.Icc 1 L, ∀ μ : Measure E3,
      (∀ᵐ x ∂μ, ‖x‖ = r) → SphereMoments μ r →
      AngMean μ (fun x => r ^ 2 * f x) (g r)) :
    (∫ x in shell 1 L, f x) = 4 * Real.pi * ∫ r in (1 : ℝ)..L, g r := by
  have hs : MeasurableSet (shell 1 L) := by
    unfold shell
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hk : IsCompact {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ L} := by
    have he : {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ L} =
        Metric.closedBall (0 : E3) L ∩ {x : E3 | 1 ≤ ‖x‖} := by
      ext x
      simp [Metric.mem_closedBall, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hi : IntegrableOn f (shell 1 L) := by
    apply (hf.integrableOn_compact hk).mono_set
    intro x hx
    exact ⟨hx.1.le, by simpa using hx.2.le⟩
  let F := (shell 1 L).indicator f
  have hF : Integrable F := hi.integrable_indicator hs
  have he (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      (∫ u : ShellDir, r ^ 2 * F (r • (u : E3)) ∂shellArea) =
        (Set.Ioo 1 L).indicator (fun t => 4 * Real.pi * g t) r := by
    have hr' : 0 ≤ r := le_of_lt hr
    have hmem (u : ShellDir) :
        r • (u : E3) ∈ shell 1 L ↔ r ∈ Set.Ioo 1 L := by
      simp [shell, shellDir_norm r hr']
    by_cases hrl : r ∈ Set.Ioo 1 L
    · rw [Set.indicator_of_mem hrl]
      have h := hm r ⟨hrl.1.le, hrl.2.le⟩ (directionLaw r)
        (direction_radius r hr') (direction_moments r)
      have hd := direction_integral r _ h.1
      rw [h.2] at hd
      have hval (u : ShellDir) : F (r • (u : E3)) = f (r • (u : E3)) :=
        Set.indicator_of_mem ((hmem u).mpr hrl) f
      simp only [hval]
      exact hd
    · rw [Set.indicator_of_notMem hrl]
      have hval (u : ShellDir) : F (r • (u : E3)) = 0 :=
        Set.indicator_of_notMem (mt (hmem u).mp hrl) f
      simp [hval]
  have hsub : Set.Ioo (1 : ℝ) L ⊆ Set.Ioi 0 :=
    fun _ hx => lt_trans zero_lt_one hx.1
  rw [← integral_indicator hs]
  change (∫ x, F x) = _
  rw [polar_integral F hF, setIntegral_congr_fun measurableSet_Ioi he,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    integral_const_mul, intervalIntegral.integral_of_le hL.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma work_force (L : ℝ) :
    pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) (wShell L) =
      ∫ x in shell 1 L, ⟪forceAt ‖x‖ x, wShell L x⟫ := by
  unfold pairing
  apply setIntegral_congr_fun
  · unfold shell
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  · intro x hx
    have hn : ‖x‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx.1)
    simp only [convect_eq_force x hn]

/-- The work of the force on the flow is `(4π/3) c_in^full(L)`. -/
theorem wShell_work {L : ℝ} (hL : 1 < L) :
    pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) (wShell L) =
      4 * Real.pi / 3 * cInFull L := by
  have hi := integral_radial hL
  rw [work_force L]
  rw [shell_polar hL _ (fun r => radialWork L (fun n => r ^ n))
    (shell_work_cont L) hi.1]
  · rw [hi.2, radial_closed hL]
    ring
  · intro r hr μ hs hm
    have hr' : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr.1)
    exact shell_mean L hr' hs hm

end SuspensionViscosity
