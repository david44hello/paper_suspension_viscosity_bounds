-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.SlipCell

/-!
# The flow of a shear-free sphere in a shear and Green's formula outside two unit balls

`psi` is a smooth vector potential. Outside the ball of radius `√(1/2)` its curl is the Stokes field
`-(2 x₀ x₁) x / |x|⁵` with the stress `sig`.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Stresslet

/-! ### Derivatives in the coordinate directions -/

/-- The partial derivative. -/
def pd (j : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (basisVec j)

/-- The gradient of a vector field. -/
def grad (u : E3 → E3) (x : E3) : M3 := Matrix.of fun i j => pd j (fun y => u y i) x

/-- The curl of a vector field. -/
def curl (u : E3 → E3) (x : E3) : E3 := axialVec (grad u x)

/-- All components are smooth. -/
def Smooth (u : E3 → E3) : Prop := ∀ k, ContDiff ℝ ∞ (fun x => u x k)

/-- The Kronecker symbol. -/
def dl (i j : Fin 3) : ℝ := if i = j then 1 else 0

variable {f g : E3 → ℝ} {u v : E3 → E3}

theorem pd_smooth (hf : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (pd j f) := contDiff_dirDeriv hf _

theorem diff_at (hf : ContDiff ℝ ∞ f) (x : E3) : DifferentiableAt ℝ f x := hf.differentiable (by simp) x

theorem pd_congr {x : E3} (h : f =ᶠ[𝓝 x] g) (j : Fin 3) : pd j f x = pd j g x := by
  unfold pd; rw [h.fderiv_eq]

theorem pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 3) (x : E3) :
    pd j (fun y => f y + g y) x = pd j f x + pd j g x := by
  unfold pd; rw [fderiv_fun_add (diff_at hf x) (diff_at hg x)]; rfl

theorem pd_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 3) (x : E3) :
    pd j (fun y => f y - g y) x = pd j f x - pd j g x := by
  unfold pd; rw [fderiv_fun_sub (diff_at hf x) (diff_at hg x)]; rfl

theorem pd_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 3) (x : E3) :
    pd j (fun y => f y * g y) x = f x * pd j g x + g x * pd j f x := by
  unfold pd; rw [fderiv_fun_mul (diff_at hf x) (diff_at hg x)]; rfl

theorem pd_const (c : ℝ) (j : Fin 3) (x : E3) : pd j (fun _ => c) x = 0 := by
  unfold pd; simp

theorem pd_const_mul (hf : ContDiff ℝ ∞ f) (c : ℝ) (j : Fin 3) (x : E3) :
    pd j (fun y => c * f y) x = c * pd j f x := by
  rw [pd_mul contDiff_const hf, pd_const, mul_zero, add_zero]

theorem coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) := by fun_prop

theorem pd_coord (i j : Fin 3) (x : E3) : pd j (fun y : E3 => y i) x = dl i j := by
  have h : HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  unfold pd
  rw [h.fderiv]
  simp [basisVec, dl]

theorem pd_two (c : ℝ) (a b j : Fin 3) (x : E3) :
    pd j (fun y : E3 => c * (y a * y b)) x = c * (dl a j * x b + x a * dl b j) := by
  rw [pd_const_mul ((coord_smooth a).mul (coord_smooth b)), pd_mul (coord_smooth a) (coord_smooth b),
    pd_coord, pd_coord]
  ring

theorem pd_three (c : ℝ) (a b i j : Fin 3) (x : E3) :
    pd j (fun y : E3 => c * (y a * y b * y i)) x =
      c * (dl a j * x b * x i + x a * dl b j * x i + x a * x b * dl i j) := by
  have h2 := (coord_smooth a).mul (coord_smooth b)
  rw [pd_const_mul (h2.mul (coord_smooth i)), pd_mul h2 (coord_smooth i),
    pd_mul (coord_smooth a) (coord_smooth b), pd_coord, pd_coord, pd_coord]
  ring

theorem pd_four (c : ℝ) (a b i k j : Fin 3) (x : E3) :
    pd j (fun y : E3 => c * (y a * y b * y i * y k)) x =
      c * (dl a j * x b * x i * x k + x a * dl b j * x i * x k + x a * x b * dl i j * x k +
        x a * x b * x i * dl k j) := by
  have h2 := (coord_smooth a).mul (coord_smooth b)
  have h3 := h2.mul (coord_smooth i)
  rw [pd_const_mul (h3.mul (coord_smooth k)), pd_mul h3 (coord_smooth k), pd_mul h2 (coord_smooth i),
    pd_mul (coord_smooth a) (coord_smooth b), pd_coord, pd_coord, pd_coord, pd_coord]
  ring

theorem pd_affine (hf : ContDiff ℝ ∞ f) (s : ℝ) (c : E3) (j : Fin 3) (x : E3) :
    pd j (fun y => f (s • y + c)) x = s * pd j f (s • x + c) := by
  have h1 : HasFDerivAt (fun y : E3 => s • y + c) (s • ContinuousLinearMap.id ℝ E3) x :=
    ((hasFDerivAt_id x).const_smul s).add_const c
  have h2 := (diff_at hf (s • x + c)).hasFDerivAt.comp x h1
  unfold pd
  rw [show (fun y => f (s • y + c)) = f ∘ fun y => s • y + c from rfl, h2.fderiv]
  simp

theorem grad_smooth (hu : Smooth u) (i j : Fin 3) : ContDiff ℝ ∞ (fun x => grad u x i j) :=
  pd_smooth (hu i) j

theorem curl_apply (u : E3 → E3) (x : E3) : curl u x = WithLp.toLp 2
    ![pd 1 (fun y => u y 2) x - pd 2 (fun y => u y 1) x, pd 2 (fun y => u y 0) x - pd 0 (fun y => u y 2) x,
      pd 0 (fun y => u y 1) x - pd 1 (fun y => u y 0) x] := rfl

theorem curl_smooth (hu : Smooth u) : Smooth (curl u) := by
  intro k
  fin_cases k
  · exact (pd_smooth (hu 2) 1).sub (pd_smooth (hu 1) 2)
  · exact (pd_smooth (hu 0) 2).sub (pd_smooth (hu 2) 0)
  · exact (pd_smooth (hu 1) 0).sub (pd_smooth (hu 0) 1)

theorem grad_congr {x : E3} (h : u =ᶠ[𝓝 x] v) : grad u x = grad v x := by
  ext i j
  exact pd_congr (h.mono fun y hy => by rw [hy]) j

theorem curl_congr {x : E3} (h : u =ᶠ[𝓝 x] v) : curl u =ᶠ[𝓝 x] curl v := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  unfold curl
  rw [grad_congr hy]

theorem grad_add (hu : Smooth u) (hv : Smooth v) (x : E3) :
    grad (fun y => u y + v y) x = grad u x + grad v x := by
  ext i j
  exact pd_add (hu i) (hv i) j x

theorem curl_add (hu : Smooth u) (hv : Smooth v) (x : E3) :
    curl (fun y => u y + v y) x = curl u x + curl v x := by
  unfold curl
  rw [grad_add hu hv]
  ext i
  fin_cases i <;> simp [axialVec] <;> ring

theorem grad_affine (hu : Smooth u) (k s : ℝ) (c x : E3) :
    grad (fun y => k • u (s • y + c)) x = (k * s) • grad u (s • x + c) := by
  ext i j
  change pd j (fun y => k * u (s • y + c) i) x = k * s * pd j (fun y => u y i) (s • x + c)
  have hs : ContDiff ℝ ∞ (fun y => u (s • y + c) i) := (hu i).comp (by fun_prop)
  rw [pd_const_mul hs, pd_affine (hu i)]
  ring

theorem curl_affine (hu : Smooth u) (k s : ℝ) (c x : E3) :
    curl (fun y => k • u (s • y + c)) x = (k * s) • curl u (s • x + c) := by
  unfold curl
  rw [grad_affine hu]
  ext i
  fin_cases i <;> simp [axialVec] <;> ring

theorem grad_curl_affine (hu : Smooth u) (k s : ℝ) (c x : E3) :
    grad (curl (fun y => k • u (s • y + c))) x = (k * s * s) • grad (curl u) (s • x + c) := by
  rw [show curl (fun y => k • u (s • y + c)) = fun y => (k * s) • curl u (s • y + c) from
    funext (curl_affine hu k s c)]
  exact grad_affine (curl_smooth hu) _ _ _ _

/-- The divergence of a curl vanishes. -/
theorem curl_div (hu : Smooth u) (x : E3) : (grad (curl u) x).trace = 0 := by
  have hc (k i j : Fin 3) : pd i (pd j (fun y => u y k)) x = pd j (pd i (fun y => u y k)) x :=
    fderiv_dirDeriv_comm (hu k) x (basisVec j) (basisVec i)
  have hd (k i : Fin 3) := pd_smooth (hu k) i
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply]
  change pd 0 (fun y => pd 1 (fun z => u z 2) y - pd 2 (fun z => u z 1) y) x +
    pd 1 (fun y => pd 2 (fun z => u z 0) y - pd 0 (fun z => u z 2) y) x +
    pd 2 (fun y => pd 0 (fun z => u z 1) y - pd 1 (fun z => u z 0) y) x = 0
  rw [pd_sub (hd 2 1) (hd 1 2), pd_sub (hd 0 2) (hd 2 0), pd_sub (hd 1 0) (hd 0 1)]
  have h1 := hc 2 0 1
  have h2 := hc 1 0 2
  have h3 := hc 0 1 2
  change pd 0 (pd 1 fun y => u y 2) x - pd 0 (pd 2 fun y => u y 1) x +
    (pd 1 (pd 2 fun y => u y 0) x - pd 1 (pd 0 fun y => u y 2) x) +
    (pd 2 (pd 0 fun y => u y 1) x - pd 2 (pd 1 fun y => u y 0) x) = 0
  rw [h1, h2, h3]
  ring

/-! ### Powers of the distance, cut off near the origin -/

/-- Zero near the origin and one for `|x|² ≥ 1/2`. -/
def eta (x : E3) : ℝ := Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)

/-- One for `|x|² ≤ 2 R²` and zero for `|x|² ≥ 3 R²`. -/
def cut (R : ℝ) (x : E3) : ℝ := Real.smoothTransition (3 - ‖x‖ ^ 2 / R ^ 2)

/-- The function `|x|^{-m}`, cut off near the origin. -/
def ker (m : ℕ) (x : E3) : ℝ := eta x * (‖x‖ ^ m)⁻¹

/-- The region where the cutoff near the origin is one. -/
def Far (x : E3) : Prop := 1 / 2 < ‖x‖ ^ 2

theorem far_open : IsOpen {x | Far x} := isOpen_lt continuous_const (continuous_norm.pow 2)

theorem far_of_one_le {x : E3} (h : 1 ≤ ‖x‖) : Far x := by
  unfold Far; nlinarith

theorem Far.pos {x : E3} (h : Far x) : 0 < ‖x‖ := by
  unfold Far at h
  by_contra! h0
  have h1 : ‖x‖ = 0 := le_antisymm h0 (norm_nonneg _)
  rw [h1] at h
  norm_num at h

theorem eta_smooth : ContDiff ℝ ∞ eta :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

theorem cut_smooth (R : ℝ) : ContDiff ℝ ∞ (cut R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

theorem eta_one {x : E3} (h : Far x) : eta x = 1 := by
  unfold Far at h
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem ker_far {x : E3} (h : Far x) (m : ℕ) : ker m x = (‖x‖ ^ m)⁻¹ := by
  rw [ker, eta_one h, one_mul]

theorem ker_smooth (m : ℕ) : ContDiff ℝ ∞ (ker m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : 4 * ‖x‖ ^ 2 < 1
  · have hz : ker m =ᶠ[𝓝 x] fun _ => 0 := by
      have ho : IsOpen {y : E3 | 4 * ‖y‖ ^ 2 < 1} :=
        isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const
      filter_upwards [ho.mem_nhds h] with y hy
      have hy' : 4 * ‖y‖ ^ 2 < 1 := hy
      rw [ker, eta, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hx : x ≠ 0 := by
      rintro rfl
      simp at h
    exact eta_smooth.contDiffAt.mul (((contDiffAt_norm ℝ hx).pow m).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))

theorem norm_sq_three (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem inner_basis (x : E3) (j : Fin 3) : ⟪x, basisVec j⟫ = x j := by
  simp [PiLp.inner_apply, basisVec]

theorem pd_ker {x : E3} (hx : Far x) (n : ℕ) (j : Fin 3) :
    pd j (ker (n + 1)) x = -(((n : ℝ) + 1) * x j * (‖x‖ ^ (n + 3))⁻¹) := by
  have h0 := hx.pos
  have h1 : HasDerivAt (fun t : ℝ => ker (n + 1) (x + t • basisVec j)) (pd j (ker (n + 1)) x) 0 :=
    (diff_at (ker_smooth (n + 1)) x).hasFDerivAt.hasLineDerivAt (basisVec j)
  have h2 := hasDerivAt_norm_line (norm_pos_iff.mp h0) (basisVec j)
  have hz : ‖x + (0 : ℝ) • basisVec j‖ = ‖x‖ := by simp
  have h3 := (h2.fun_pow (n + 1)).fun_inv (by rw [hz]; positivity)
  have hc : Continuous fun t : ℝ => x + t • basisVec j := by fun_prop
  have he : (fun t : ℝ => ker (n + 1) (x + t • basisVec j)) =ᶠ[𝓝 0]
      fun t => (‖x + t • basisVec j‖ ^ (n + 1))⁻¹ := by
    have hm : (fun t : ℝ => x + t • basisVec j) ⁻¹' {y | Far y} ∈ 𝓝 (0 : ℝ) :=
      (far_open.preimage hc).mem_nhds (by simpa using hx)
    filter_upwards [hm] with t ht
    exact ker_far ht _
  rw [h1.unique (h3.congr_of_eventuallyEq he), hz, inner_basis]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem pd_ker_mul {x : E3} (hx : Far x) (n : ℕ) (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    pd j (fun y => ker (n + 1) y * f y) x =
      (‖x‖ ^ (n + 1))⁻¹ * pd j f x - ((n : ℝ) + 1) * x j * (‖x‖ ^ (n + 3))⁻¹ * f x := by
  rw [pd_mul (ker_smooth _) hf, pd_ker hx, ker_far hx]
  ring

/-! ### The Stokes field and its stress -/

/-- The vector potential. -/
def psi (x : E3) : E3 := WithLp.toLp 2
  ![ker 3 x * (-(2 / 3) * (x 0 * x 2)), 0, ker 3 x * (2 / 3 * (x 0 * x 0))]

theorem psi_smooth : Smooth psi := by
  intro k
  fin_cases k
  · exact (ker_smooth 3).mul (by fun_prop)
  · exact contDiff_const
  · exact (ker_smooth 3).mul (by fun_prop)

/-- The flow, extended smoothly through the origin. -/
def wav : E3 → E3 := curl psi

theorem wav_smooth : Smooth wav := curl_smooth psi_smooth

/-- The entries of the flow. -/
def wavE (x : E3) (i : Fin 3) : ℝ := ker 5 x * (-2 * (x 0 * x 1 * x i))

theorem two_smooth (c : ℝ) (a b : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => c * (x a * x b)) :=
  contDiff_const.mul ((coord_smooth a).mul (coord_smooth b))

theorem three_smooth (c : ℝ) (a b i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => c * (x a * x b * x i)) :=
  contDiff_const.mul (((coord_smooth a).mul (coord_smooth b)).mul (coord_smooth i))

theorem four_smooth (c : ℝ) (a b i k : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => c * (x a * x b * x i * x k)) :=
  contDiff_const.mul ((((coord_smooth a).mul (coord_smooth b)).mul (coord_smooth i)).mul (coord_smooth k))

theorem wav_far {x : E3} (hx : Far x) (i : Fin 3) : wav x i = wavE x i := by
  have h0 := hx.pos
  have hN := norm_sq_three x
  have h3 : (‖x‖ ^ 3)⁻¹ = (‖x‖ ^ 5)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    rw [← hN]; field_simp
  have e0 (j : Fin 3) : pd j (fun y => psi y 0) x =
      (‖x‖ ^ 3)⁻¹ * (-(2 / 3) * (dl 0 j * x 2 + x 0 * dl 2 j)) -
        3 * x j * (‖x‖ ^ 5)⁻¹ * (-(2 / 3) * (x 0 * x 2)) := by
    refine (pd_ker_mul hx 2 (two_smooth (-(2 / 3)) 0 2) j).trans ?_
    rw [pd_two]
    norm_num
  have e1 (j : Fin 3) : pd j (fun y => psi y 1) x = 0 := pd_const 0 j x
  have e2 (j : Fin 3) : pd j (fun y => psi y 2) x =
      (‖x‖ ^ 3)⁻¹ * (2 / 3 * (dl 0 j * x 0 + x 0 * dl 0 j)) -
        3 * x j * (‖x‖ ^ 5)⁻¹ * (2 / 3 * (x 0 * x 0)) := by
    refine (pd_ker_mul hx 2 (two_smooth (2 / 3) 0 0) j).trans ?_
    rw [pd_two]
    norm_num
  rw [wav, curl_apply]
  simp only [e0, e1, e2, wavE, ker_far hx, h3]
  fin_cases i <;> simp [dl] <;> ring

theorem wav_far_eventually {x : E3} (hx : Far x) (i : Fin 3) :
    (fun y => wav y i) =ᶠ[𝓝 x] fun y => wavE y i := by
  filter_upwards [far_open.mem_nhds hx] with y hy
  exact wav_far hy i

theorem grad_wav {x : E3} (hx : Far x) (i j : Fin 3) : grad wav x i j =
    (‖x‖ ^ 5)⁻¹ * (-2 * (dl 0 j * x 1 * x i + x 0 * dl 1 j * x i + x 0 * x 1 * dl i j)) +
      10 * x j * (‖x‖ ^ 7)⁻¹ * (x 0 * x 1 * x i) := by
  have h := pd_ker_mul hx 4 (three_smooth (-2) 0 1 i) j
  rw [pd_three] at h
  change pd j (fun y => wav y i) x = _
  rw [pd_congr (wav_far_eventually hx i)]
  unfold wavE
  norm_num at h ⊢
  rw [h]
  ring

/-- The stress of the flow. -/
def sig (x : E3) : M3 := Matrix.of fun i j =>
  ker 5 x * (-2 * dl 0 j * (x 1 * x i) + -2 * dl 1 j * (x 0 * x i) + -2 * dl 0 i * (x 1 * x j) +
    -2 * dl 1 i * (x 0 * x j)) + ker 7 x * (20 * (x 0 * x 1 * x i * x j))

theorem sig_smooth (i j : Fin 3) : ContDiff ℝ ∞ (fun x => sig x i j) :=
  ((ker_smooth 5).mul ((((two_smooth _ 1 i).add (two_smooth _ 0 i)).add (two_smooth _ 1 j)).add
    (two_smooth _ 0 j))).add ((ker_smooth 7).mul (four_smooth 20 0 1 i j))

/-- The stress is divergence free. -/
theorem sig_div {x : E3} (hx : Far x) (i : Fin 3) : ∑ j, pd j (fun y => sig y i j) x = 0 := by
  have h0 := hx.pos
  have hN := norm_sq_three x
  have h7 : (‖x‖ ^ 7)⁻¹ = (‖x‖ ^ 9)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    rw [← hN]; field_simp
  have h5 : (‖x‖ ^ 5)⁻¹ = (‖x‖ ^ 9)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    rw [← hN]; field_simp
  have he (j : Fin 3) : pd j (fun y => sig y i j) x =
      (‖x‖ ^ 5)⁻¹ * (-2 * dl 0 j * (dl 1 j * x i + x 1 * dl i j) + -2 * dl 1 j * (dl 0 j * x i + x 0 * dl i j) +
        -2 * dl 0 i * (dl 1 j * x j + x 1 * dl j j) + -2 * dl 1 i * (dl 0 j * x j + x 0 * dl j j)) -
      5 * x j * (‖x‖ ^ 7)⁻¹ * (-2 * dl 0 j * (x 1 * x i) + -2 * dl 1 j * (x 0 * x i) +
        -2 * dl 0 i * (x 1 * x j) + -2 * dl 1 i * (x 0 * x j)) +
      ((‖x‖ ^ 7)⁻¹ * (20 * (dl 0 j * x 1 * x i * x j + x 0 * dl 1 j * x i * x j + x 0 * x 1 * dl i j * x j +
        x 0 * x 1 * x i * dl j j)) - 7 * x j * (‖x‖ ^ 9)⁻¹ * (20 * (x 0 * x 1 * x i * x j))) := by
    have s1 := two_smooth (-2 * dl 0 j) 1 i
    have s2 := two_smooth (-2 * dl 1 j) 0 i
    have s3 := two_smooth (-2 * dl 0 i) 1 j
    have s4 := two_smooth (-2 * dl 1 i) 0 j
    have a1 := pd_ker_mul hx 4 (((s1.add s2).add s3).add s4) j
    have a2 := pd_ker_mul hx 6 (four_smooth 20 0 1 i j) j
    rw [pd_add ((s1.add s2).add s3) s4, pd_add (s1.add s2) s3, pd_add s1 s2, pd_two, pd_two, pd_two,
      pd_two] at a1
    rw [pd_four] at a2
    have a3 := pd_add ((ker_smooth 5).mul (((s1.add s2).add s3).add s4))
      ((ker_smooth 7).mul (four_smooth 20 0 1 i j)) j x
    refine a3.trans ?_
    norm_num at a1 a2 ⊢
    rw [a1, a2]
  simp only [he, Fin.sum_univ_three, h7, h5]
  fin_cases i <;> simp [dl] <;> ring

/-- Work of the stress on a divergence-free strain. -/
theorem sig_work {x : E3} (hx : Far x) (A : M3) (hA : A.trace = 0) :
    2 * 1 * frob (symPart (grad wav x)) (symPart A) = frob (sig x) A := by
  have ht : A 0 0 + A 1 1 + A 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using hA
  simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
    Fin.sum_univ_three, grad_wav hx, sig, Matrix.of_apply, ker_far hx]
  simp [dl]
  linear_combination (-(4 * x 0 * x 1 * (‖x‖ ^ 5)⁻¹)) * ht

/-! ### Green's formula outside two unit balls -/

/-- The complement of the unit balls about `0` and `a`. -/
def Om (a : E3) : Set E3 := (Metric.closedBall 0 1 ∪ Metric.closedBall a 1)ᶜ

theorem om_measurable (a : E3) : MeasurableSet (Om a) :=
  (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).isOpen_compl.measurableSet

theorem om_far {a x : E3} (h : x ∈ Om a) : 1 < ‖x‖ ∧ 1 < ‖x - a‖ := by
  simp only [Om, mem_compl_iff, mem_union, Metric.mem_closedBall, dist_eq_norm, sub_zero, not_or, not_le] at h
  exact h

theorem unit_cont {f : E3 → ℝ} (hf : Continuous f) : Integrable (fun ν : Dir3 => f ν) surf3 :=
  (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_pd_zero {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (j : Fin 3) :
    ∫ x, pd j F x = 0 := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by simp)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E3)
  let r := max R 0 + 1
  have hr : 0 < r := by positivity
  have hsub : tsupport F ⊆ Metric.ball 0 r := hR.trans (Metric.closedBall_subset_ball (by
    have := le_max_left R 0; simp only [r]; linarith))
  have h1 := ball_gauss hF1 j 0 hr
  have h2 : ∀ u : Dir3, F (0 + r • (u : E3)) = 0 := by
    intro u
    by_contra h
    have h3 := hsub (subset_tsupport F h)
    rw [Metric.mem_ball, dist_zero_right, zero_add, norm_smul_direction hr.le u] at h3
    exact lt_irrefl _ h3
  have h4 : (∫ x in Metric.closedBall (0 : E3) r, pd j F x) = 0 := by
    refine h1.trans ?_
    have : (fun u : Direction => F (0 + r • (u : E3)) * (u : E3) j) = fun _ => 0 := by
      funext u; rw [h2 u, zero_mul]
    rw [this]; simp
  rw [← h4, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have h5 : x ∉ tsupport F := fun h => hx (Metric.ball_subset_closedBall (hsub h))
  have h6 : F =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h5
  rw [pd_congr h6, pd_const]

theorem om_gauss {a : E3} (ha : 2 < ‖a‖) {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (j : Fin 3) : ∫ x in Om a, pd j F x =
      -unitInt (fun n => F n * n j) - unitInt fun n => F (a + n) * n j := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by simp)
  have hi : Integrable (pd j F) volume :=
    (pd_smooth hF j).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dirDeriv hc (basisVec j))
  have hz : ∫ x, pd j F x = 0 := integral_pd_zero hF hc j
  have hd : Disjoint (Metric.closedBall (0 : E3) 1) (Metric.closedBall a 1) :=
    Metric.closedBall_disjoint_closedBall (by rw [dist_zero_left]; linarith)
  have hs := integral_add_compl (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).measurableSet hi
    (s := Metric.closedBall (0 : E3) 1 ∪ Metric.closedBall a 1)
  rw [hz, setIntegral_union hd Metric.isClosed_closedBall.measurableSet hi.integrableOn hi.integrableOn] at hs
  have b1 : (∫ x in Metric.closedBall (0 : E3) 1, pd j F x) = unitInt (fun n => F n * n j) := by
    have h := ball_gauss hF1 j 0 one_pos
    simp only [one_pow, one_mul, one_smul, zero_add] at h
    exact h
  have b2 : (∫ x in Metric.closedBall a 1, pd j F x) = unitInt (fun n => F (a + n) * n j) := by
    have h := ball_gauss hF1 j a one_pos
    simp only [one_pow, one_mul, one_smul] at h
    exact h
  rw [b1, b2] at hs
  change (∫ x in (Metric.closedBall 0 1 ∪ Metric.closedBall a 1)ᶜ, pd j F x) = _
  linarith

/-- Work of the traction of `T` on `v` at the point `c + n` of the unit sphere about `c`. -/
def trac (T : E3 → M3) (v : E3 → E3) (c n : E3) : ℝ := ∑ i, ∑ j, T (c + n) i j * v (c + n) i * n j

theorem om_green {a : E3} (ha : 2 < ‖a‖) {T : E3 → M3} (hT : ∀ i j, ContDiff ℝ ∞ (fun x => T x i j))
    (hv : Smooth v) (hc : ∀ i, HasCompactSupport (fun x => v x i))
    (hd : ∀ x ∈ Om a, ∀ i, ∑ j, pd j (fun y => T y i j) x = 0) :
    IntegrableOn (fun x => frob (T x) (grad v x)) (Om a) volume ∧
    ∫ x in Om a, frob (T x) (grad v x) = -unitInt (trac T v 0) - unitInt (trac T v a) := by
  have hs (i j : Fin 3) : ContDiff ℝ ∞ (fun x => T x i j * v x i) := (hT i j).mul (hv i)
  have hsc (i j : Fin 3) : HasCompactSupport (fun x => T x i j * v x i) := (hc i).mul_left
  have hi (i j : Fin 3) : Integrable (pd j (fun x => T x i j * v x i)) (volume.restrict (Om a)) :=
    ((pd_smooth (hs i j) j).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dirDeriv (hsc i j) (basisVec j))).integrableOn
  have he : ∀ x ∈ Om a, frob (T x) (grad v x) = ∑ i, ∑ j, pd j (fun y => T y i j * v y i) x := by
    intro x hx
    have h1 (i j : Fin 3) : pd j (fun y => T y i j * v y i) x =
        T x i j * grad v x i j + v x i * pd j (fun y => T y i j) x := pd_mul (hT i j) (hv i) j x
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hd x hx, mul_zero, Finset.sum_const_zero,
      add_zero]
    rfl
  have hsum : Integrable (fun x => ∑ i, ∑ j, pd j (fun y => T y i j * v y i) x) (volume.restrict (Om a)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  refine ⟨hsum.congr ((ae_restrict_iff' (om_measurable a)).mpr (ae_of_all _ fun x hx => (he x hx).symm)), ?_⟩
  rw [setIntegral_congr_fun (om_measurable a) he,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, om_gauss ha (hs _ _) (hsc _ _)]
  have hu (c : E3) : unitInt (trac T v c) =
      ∑ i, ∑ j, unitInt fun n => T (c + n) i j * v (c + n) i * n j := by
    have hcont (i j : Fin 3) : Continuous fun n : E3 => T (c + n) i j * v (c + n) i * n j :=
      ((hs i j).continuous.comp (by fun_prop)).mul (by fun_prop)
    unfold unitInt trac
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => unit_cont (hcont i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => unit_cont (hcont i j)
  rw [hu 0, hu a]
  simp only [zero_add, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

end Stresslet

end SuspensionViscosity
