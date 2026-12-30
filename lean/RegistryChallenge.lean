-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

/-!
# Shared objects: vectors, matrices, weak gradients, periodic fields, time averages

Velocity fields are functions on `ℝ³` with a weak gradient `G x i j = ∂ⱼ uᵢ`. A field on a periodic
cell is a function on `ℝ³` that is periodic under the lattice of the cell and square integrable on
one cell, together with its weak gradient. A field in a cell with rigid no-slip particles is
extended into every particle by the rigid motion of the particle, so its strain vanishes there.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real `3 × 3` matrices. -/
abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The coordinate vector `e_i`. -/
def basisVec (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Frobenius product `A : B = tr (Aᵀ B)`. -/
def frob (A B : M3) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Frobenius norm `|A|`. -/
def normF (A : M3) : ℝ := Real.sqrt (frob A A)

/-- Symmetric part of a matrix. -/
def symPart (A : M3) : M3 := (1 / 2 : ℝ) • (A + Aᵀ)

/-- Antisymmetric part of a matrix. -/
def asymPart (A : M3) : M3 := (1 / 2 : ℝ) • (A - Aᵀ)

/-- Deviatoric part of a matrix. -/
def devPart (A : M3) : M3 := A - (A.trace / 3) • (1 : M3)

/-- The dyad `u ⊗ v`. -/
def outer (u v : E3) : M3 := Matrix.of fun i j => u i * v j

/-- The vector `A x`. -/
def mulV (A : M3) (x : E3) : E3 := WithLp.toLp 2 (fun i => ∑ j, A i j * x j)

/-- The quadratic form `v · A v`. -/
def quad (A : M3) (v : E3) : ℝ := ∑ i, ∑ j, v i * A i j * v j

/-- The cross product `u × v`. -/
def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The vector `T` with `T_k = ε_{klm} M_{ml}`. If `M = ∫ (σ n) ⊗ r dS`, this is the torque
`∫ r × (σ n) dS`. -/
def axialVec (M : M3) : E3 :=
  WithLp.toLp 2 ![M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1]

/-- An imposed strain rate: symmetric, traceless and not zero. -/
structure IsStrainRate (E : M3) : Prop where
  symm : Eᵀ = E
  trace_zero : E.trace = 0
  ne_zero : 0 < frob E E

/-- `G` is the weak gradient of `u` on `ℝ³`, with `G x i j = ∂ⱼ uᵢ`. -/
structure IsWeakGrad (u : E3 → E3) (G : E3 → M3) : Prop where
  locInt_u : ∀ i, LocallyIntegrable (fun x => u x i) volume
  locInt_G : ∀ i j, LocallyIntegrable (fun x => G x i j) volume
  parts : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i j,
    ∫ x, u x i * fderiv ℝ φ x (basisVec j) = - ∫ x, G x i j * φ x

/-- The lattice vector `∑ mᵢ bᵢ`. -/
def latticeVec (b : Module.Basis (Fin 3) ℝ E3) (m : Fin 3 → ℤ) : E3 := ∑ i, (m i : ℝ) • b i

/-- One periodic cell, the half-open parallelepiped spanned by the lattice basis. -/
def cell (b : Module.Basis (Fin 3) ℝ E3) : Set E3 := ZSpan.fundamentalDomain b

/-- Periodic under the lattice. -/
def IsPer {X : Type*} (b : Module.Basis (Fin 3) ℝ E3) (f : E3 → X) : Prop :=
  ∀ (m : Fin 3 → ℤ) (x : E3), f (x + latticeVec b m) = f x

/-- `u ∈ H¹_per(Y; ℝ³)` with weak gradient `G`. -/
structure IsH1Per (b : Module.Basis (Fin 3) ℝ E3) (u : E3 → E3) (G : E3 → M3) : Prop where
  weak : IsWeakGrad u G
  per_u : IsPer b u
  per_G : IsPer b G
  l2_u : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict (cell b))
  l2_G : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell b))

/-- Divergence free: the weak gradient has trace zero almost everywhere. -/
def IsSolenoidal (G : E3 → M3) : Prop := ∀ᵐ x, (G x).trace = 0

/-- The volume of a set as a real number. -/
def vol (S : Set E3) : ℝ := (volume S).toReal

/-- The viscous dissipation `∫_S 2μ |sym G|² dx` of a field with gradient `G`. -/
def dissip (μ : ℝ) (S : Set E3) (G : E3 → M3) : ℝ :=
  ∫ x in S, 2 * μ * frob (symPart (G x)) (symPart (G x))

/-- The bilinear form `∫_S 2μ sym G : sym G' dx` of the dissipation. -/
def dissipB (μ : ℝ) (S : Set E3) (G G' : E3 → M3) : ℝ :=
  ∫ x in S, 2 * μ * frob (symPart (G x)) (symPart (G' x))

/-- `m` is the long-time average `lim_{T → ∞} T⁻¹ ∫₀ᵀ f dt`. -/
def HasLongTimeAverage (f : ℝ → ℝ) (m : ℝ) : Prop :=
  Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 m)

/-- The isotropic Hashin--Shtrikman value for rigid spheres, `μ₀ (1 + 5φ / (2 (1 - φ)))`. -/
def muHS (μ₀ φ : ℝ) : ℝ := μ₀ * (1 + 5 * φ / (2 * (1 - φ)))

end SuspensionViscosity

end

noncomputable section

/-!
# Periodic arrangements of rigid spheres and weak Stokes flow around them
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- `N` closed rigid spheres in a periodic cell. All spheres and all their periodic images are
pairwise disjoint, also the images of one and the same sphere. -/
structure SphereCell (N : ℕ) where
  b : Module.Basis (Fin 3) ℝ E3
  c : Fin N → E3
  a : Fin N → ℝ
  a_pos : ∀ i, 0 < a i
  disjoint : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
    a i + a j < ‖c j + latticeVec b m - c i‖

namespace SphereCell

variable {N : ℕ} (S : SphereCell N)

/-- The sphere `B_i`. -/
def ball (i : Fin N) : Set E3 := Metric.closedBall (S.c i) (S.a i)

/-- The union of all spheres and all their periodic images. -/
def solid : Set E3 := ⋃ (i : Fin N) (m : Fin 3 → ℤ), Metric.closedBall (S.c i + latticeVec S.b m) (S.a i)

/-- The fluid part of one periodic cell. -/
def fluid : Set E3 := cell S.b \ S.solid

/-- The volume of the cell. -/
def V : ℝ := vol (cell S.b)

/-- The volume fraction of the spheres. -/
def phi : ℝ := (∑ i, 4 / 3 * Real.pi * S.a i ^ 3) / S.V

/-- The field `w` equals `W_i + A_i (x - x_i)` on every sphere `B_i`. -/
def IsAffineOn (w : E3 → E3) (W : Fin N → E3) (A : Fin N → M3) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume.restrict (S.ball i)), w x = W i + mulV (A i) (x - S.c i)

/-- The field `w` equals the rigid motion `W_i + Ω_i × (x - x_i)` on every sphere `B_i`. -/
def IsRigidOn (w : E3 → E3) (W Om : Fin N → E3) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume.restrict (S.ball i)), w x = W i + cross3 (Om i) (x - S.c i)

/-- Weak form of the Stokes equation `-∇·σ = 0`, `σ = 2μ e(u) - p I`, in the fluid part of the
cell, for a flow `u` with gradient `GU`. The traction `σ n_i` on `∂B_i` (`n_i` points into the
fluid) enters through its force `F_i = ∫ σ n_i dS` and its first moment
`M_i = ∫ (σ n_i) ⊗ (x - x_i) dS`: Green's formula is tested with every divergence-free periodic
field that is affine on every sphere. The pressure drops out because the test fields are
divergence free. -/
def IsStokesFlow (μ : ℝ) (GU : E3 → M3) (F : Fin N → E3) (M : Fin N → M3) : Prop :=
  ∀ (w : E3 → E3) (Gw : E3 → M3) (W : Fin N → E3) (A : Fin N → M3),
    IsH1Per S.b w Gw → IsSolenoidal Gw → S.IsAffineOn w W A →
    - dissipB μ S.fluid GU Gw = ∑ i, (⟪F i, W i⟫ + frob (M i) (A i))

/-- The rate `u = E x + ũ` with `ũ ∈ H¹_per`, `∇·ũ = 0`, `∫_{Ω_f} ũ = 0`, and rigid motions
`V_i + ω_i × (x - x_i)` on the spheres. -/
structure IsNoSlipField (E : M3) (ut : E3 → E3) (Gt : E3 → M3) (Vel om : Fin N → E3) : Prop where
  h1 : IsH1Per S.b ut Gt
  div : IsSolenoidal Gt
  mean : ∀ i, ∫ x in S.fluid, ut x i = 0
  rigid : S.IsRigidOn (fun x => mulV E x + ut x) Vel om

/-- Batchelor's hydrodynamic stress `2μ₀E + V⁻¹ ∑ M_i`. -/
def hydStress (μ : ℝ) (E : M3) (M : Fin N → M3) : M3 := (2 * μ) • E + (S.V)⁻¹ • ∑ i, M i

/-- Mean dissipation per volume `V⁻¹ ∫_{Ω_f} 2μ |e(u)|²` of the flow `u = E x + ũ`. -/
def meanDissip (μ : ℝ) (E : M3) (Gt : E3 → M3) : ℝ :=
  (S.V)⁻¹ * dissip μ S.fluid (fun x => E + Gt x)

end SphereCell

end SuspensionViscosity

end

noncomputable section

/-!
# Law 1: Brownian particles in a sheared periodic cell

The imposed flow is `x ↦ L x` with a traceless matrix `L`. The cell is the image of the box
`[0,Lx) × [0,Ly) × [0,Lz)` under the flow map `F(t)`, `F' = L F`, `det F = 1`. For simple shear,
`L = γ e_x ⊗ e_y` and `F(t) = I + γ t e_x ⊗ e_y`. All fields are written in the comoving coordinates `Q`,
`x_i = F(t) q_i`, in which they are periodic under the box. Derivatives with respect to the physical
positions are taken along the vectors `F(t)⁻¹ e_k`.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- Configurations of `N` particles, with the components `Q (i, k)`. -/
abbrev Cfg (N : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin 3)

variable {N : ℕ}

/-- The comoving direction `F⁻¹ e_k` of particle `i`; `Fi` is the matrix `F⁻¹`. -/
def dirX (Fi : M3) (ik : Fin N × Fin 3) : Cfg N :=
  WithLp.toLp 2 fun jl => if jl.1 = ik.1 then Fi jl.2 ik.2 else 0

/-- The gradient `∇_X f` with respect to the physical positions. -/
def gradX (Fi : M3) (f : Cfg N → ℝ) (Q : Cfg N) : Cfg N :=
  WithLp.toLp 2 fun ik => fderiv ℝ f Q (dirX Fi ik)

/-- The divergence `∇_X · w`. -/
def divX (Fi : M3) (w : Cfg N → Cfg N) (Q : Cfg N) : ℝ :=
  ∑ ik, fderiv ℝ (fun Q' => w Q' ik) Q (dirX Fi ik)

/-- The box of all particles. -/
def boxQ (N : ℕ) (Lb : Fin 3 → ℝ) : Set (Cfg N) := {Q | ∀ ik, 0 ≤ Q ik ∧ Q ik < Lb ik.2}

/-- Periodic under shifts of single particles by the box. -/
def IsBoxPer {X : Type*} (Lb : Fin 3 → ℝ) (f : Cfg N → X) : Prop :=
  ∀ (m : Fin N × Fin 3 → ℤ) Q, f (Q + WithLp.toLp 2 fun ik => (m ik : ℝ) * Lb ik.2) = f Q

/-- The matrix acting on configurations. -/
def mulC (A : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ) (v : Cfg N) : Cfg N :=
  WithLp.toLp 2 fun ik => ∑ jl, A ik jl * v jl

/-- A suspension of `N` Brownian particles in the flow `x ↦ L x`, on the time axis. `F` is the flow map
and `Fi` its inverse.

`dom t` is the set of admissible configurations in one box, `bd t` the surface measure of its boundary
(contact of hard particles), `nout` the outward unit normal in physical coordinates and `vaff` the
normal speed `v_aff` of the affine flow at contact. For soft particles `dom` is the whole box and `bd = 0`.
`gauss` and `reynolds` are the divergence theorem and Reynolds' transport theorem for this moving
domain. `U` is the potential in comoving coordinates, `cE` the drift `C : E`, `Mob` the mobility. The mobility is
positive definite on the admissible set and may degenerate at contact. Values outside the closed admissible set
are a regular extension and enter no integral. -/
structure BrownianState (N : ℕ) where
  Lb : Fin 3 → ℝ
  Lb_pos : ∀ k, 0 < Lb k
  L : M3
  L_trace : L.trace = 0
  L_strain : 0 < frob (symPart L) (symPart L)
  (F Fi : ℝ → M3)
  F_deriv : ∀ t i j, HasDerivAt (fun t' => F t' i j) ((L * F t) i j) t
  F_det : ∀ t, (F t).det = 1
  F_inv : ∀ t, Fi t * F t = 1 ∧ F t * Fi t = 1
  kT : ℝ
  kT_pos : 0 < kT
  dom : ℝ → Set (Cfg N)
  dom_meas : ∀ t, MeasurableSet (dom t)
  dom_sub : ∀ t, dom t ⊆ boxQ N Lb
  bd : ℝ → Measure (Cfg N)
  bd_finite : ∀ t, IsFiniteMeasure (bd t)
  bd_sub : ∀ t, bd t (closure (dom t))ᶜ = 0
  nout : ℝ → Cfg N → Cfg N
  nout_meas : ∀ t, Measurable (nout t)
  nout_unit : ∀ t, ∀ᵐ Q ∂(bd t), ‖nout t Q‖ = 1
  vaff : ℝ → Cfg N → ℝ
  vaff_int : ∀ t, Integrable (vaff t) (bd t)
  (Psi U : ℝ → Cfg N → ℝ)
  cE : ℝ → Cfg N → Cfg N
  Mob : ℝ → Cfg N → Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ
  Psi_smooth : ContDiff ℝ 1 fun tQ : ℝ × Cfg N => Psi tQ.1 tQ.2
  Psi_pos : ∀ t Q, 0 < Psi t Q
  Psi_per : ∀ t, IsBoxPer Lb (Psi t)
  mass : ∀ t, ∫ Q in dom t, Psi t Q = 1
  U_smooth : ContDiff ℝ 1 fun tQ : ℝ × Cfg N => U tQ.1 tQ.2
  U_per : ∀ t, IsBoxPer Lb (U t)
  cE_smooth : ∀ t, ContDiff ℝ 1 (cE t)
  cE_cont : Continuous fun tQ : ℝ × Cfg N => cE tQ.1 tQ.2
  cE_per : ∀ t, IsBoxPer Lb (cE t)
  Mob_cont : Continuous fun tQ : ℝ × Cfg N => Mob tQ.1 tQ.2
  Mob_per : ∀ t, IsBoxPer Lb (Mob t)
  Mob_psd : ∀ t Q, (Mob t Q).PosSemidef
  Mob_pos : ∀ t, ∀ Q ∈ dom t, (Mob t Q).PosDef
  /-- divergence theorem on `dom t` for periodic `C¹` vector fields -/
  gauss : ∀ t (w : Cfg N → Cfg N), ContDiff ℝ 1 w → IsBoxPer Lb w →
    ∫ Q in dom t, divX (Fi t) w Q = ∫ Q, ⟪w Q, nout t Q⟫ ∂(bd t)
  /-- transport theorem on the moving domain for periodic `C¹` functions -/
  reynolds : ∀ f : ℝ → Cfg N → ℝ, ContDiff ℝ 1 (fun tQ : ℝ × Cfg N => f tQ.1 tQ.2) →
    (∀ t, IsBoxPer Lb (f t)) → ∀ t, HasDerivAt (fun t' => ∫ Q in dom t', f t' Q)
      ((∫ Q in dom t, deriv (fun t' => f t' Q) t) - ∫ Q, f t Q * vaff t Q ∂(bd t)) t

namespace BrownianState

variable (S : BrownianState N)

/-- Volume of the cell. -/
def V : ℝ := S.Lb 0 * S.Lb 1 * S.Lb 2

/-- `Φ = k_B T ln Ψ + U`. -/
def Phi (t : ℝ) (Q : Cfg N) : ℝ := S.kT * Real.log (S.Psi t Q) + S.U t Q

/-- `∇_X Φ`. -/
def gradPhi (t : ℝ) (Q : Cfg N) : Cfg N := gradX (S.Fi t) (S.Phi t) Q

/-- `∇_X U`. -/
def gradU (t : ℝ) (Q : Cfg N) : Cfg N := gradX (S.Fi t) (S.U t) Q

/-- The flux relative to the affine flow, `J_rel = Ψ (C:E) - Ψ M ∇Φ`. -/
def flux (t : ℝ) (Q : Cfg N) : Cfg N := S.Psi t Q • (S.cE t Q - mulC (S.Mob t Q) (S.gradPhi t Q))

/-- The Smoluchowski equation `∂ₜΨ + ∇_X · J_rel = 0` with no flux through the moving boundary,
`J_rel · n + Ψ v_aff = 0`, in the weak form with periodic `C¹` test functions. The weak form needs no
second derivatives of the potential. -/
def IsSmoluchowski : Prop :=
  ∀ t (η : Cfg N → ℝ), ContDiff ℝ 1 η → IsBoxPer S.Lb η →
    ∫ Q in S.dom t, deriv (fun t' => S.Psi t' Q) t * η Q =
      (∫ Q in S.dom t, ⟪S.flux t Q, gradX (S.Fi t) η Q⟫)
        + ∫ Q, S.Psi t Q * S.vaff t Q * η Q ∂(S.bd t)

/-- The free energy `ℱ = ∫ Ψ Φ`. -/
def freeEnergy (t : ℝ) : ℝ := ∫ Q in S.dom t, S.Psi t Q * S.Phi t Q

/-- The mean potential energy `𝒰 = ∫ Ψ U`. -/
def meanU (t : ℝ) : ℝ := ∫ Q in S.dom t, S.Psi t Q * S.U t Q

/-- The entropy production `∫ Ψ ∇Φ · M ∇Φ`. -/
def entropyProd (t : ℝ) : ℝ :=
  ∫ Q in S.dom t, S.Psi t Q * ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradPhi t Q)⟫

/-- `⟨∇U · M ∇U⟩_Ψ` at time `t`. -/
def forceSq (t : ℝ) : ℝ :=
  ∫ Q in S.dom t, S.Psi t Q * ⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫

/-- The thermal stress power `V Σ^th : E` by the standard constitutive law, Eq. (3.1) of the paper:
`∫ Ψ ∂ₜU + k_BT ∮ Ψ v_aff + ∫ Ψ (C:E)·∇Φ`. -/
def thermalPower (t : ℝ) : ℝ :=
  (∫ Q in S.dom t, S.Psi t Q * deriv (fun t' => S.U t' Q) t)
    + S.kT * (∫ Q, S.Psi t Q * S.vaff t Q ∂(S.bd t))
    + ∫ Q in S.dom t, S.Psi t Q * ⟪S.cE t Q, S.gradPhi t Q⟫

/-- Soft particles, model (b): the whole box is admissible and there is no contact surface. -/
def IsSoft : Prop := (∀ t, S.dom t = boxQ N S.Lb) ∧ ∀ t, S.bd t = 0

/-- The strain rate `E = sym L`. -/
def E : M3 := symPart S.L

/-- A power per cell as a viscosity: divided by `2V|E|²`. In simple shear `2|E|² = γ²`. -/
def toViscosity (P : ℝ) : ℝ := P / (2 * S.V * frob S.E S.E)

/-- The image separation `r_{ij,m} = F(t)(q_j - q_i + m)`. -/
def sep (t : ℝ) (Q : Cfg N) (i j : Fin N) (m : Fin 3 → ℤ) : E3 :=
  mulV (S.F t) (WithLp.toLp 2 fun k => Q (j, k) - Q (i, k) + m k * S.Lb k)

end BrownianState

end SuspensionViscosity

end

noncomputable section

/-!
# Law 2: the gap between two spheres and the explicit stress field in it

A gap is described by its midpoint `p`, its unit axis `n` (from sphere `i` to sphere `j`), its width
`h` and the two radii. A point `x` has the height `z = (x - p) · n` and the distance `r` from the axis.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- Surface integral over the sphere with center `c` and radius `a`: `a² ∫_{S²} f(c + a ω) dω`. -/
def sphereInt (c : E3) (a : ℝ) (f : E3 → ℝ) : ℝ :=
  a ^ 2 * ∫ om : Metric.sphere (0 : E3) 1, f (c + a • (om : E3)) ∂((volume : Measure E3).toSphere)

/-- The gap between two spheres: midpoint, axis, width, radii and the outer radius `R` of the lens. -/
structure Gap where
  (p n : E3)
  (h ai aj R : ℝ)
  n_unit : ‖n‖ = 1
  h_pos : 0 < h
  ai_pos : 0 < ai
  aj_pos : 0 < aj
  R_pos : 0 < R
  R_lt_ai : R < ai
  R_lt_aj : R < aj

namespace Gap

variable (g : Gap)

/-- Height above the midplane. -/
def z (x : E3) : ℝ := ⟪x - g.p, g.n⟫

/-- The part of `x - p` perpendicular to the axis. -/
def rad (x : E3) : E3 := (x - g.p) - g.z x • g.n

/-- Distance from the axis. -/
def r (x : E3) : ℝ := ‖g.rad x‖

/-- `z_i(r) = h/2 + a_i - √(a_i² - r²)`: the sphere `i` is the surface `z = -z_i(r)`. -/
def zi (s : ℝ) : ℝ := g.h / 2 + g.ai - Real.sqrt (g.ai ^ 2 - s ^ 2)

/-- `z_j(r) = h/2 + a_j - √(a_j² - r²)`. -/
def zj (s : ℝ) : ℝ := g.h / 2 + g.aj - Real.sqrt (g.aj ^ 2 - s ^ 2)

/-- The width `H(r) = z_i(r) + z_j(r)` of the gap. -/
def H (s : ℝ) : ℝ := g.zi s + g.zj s

/-- The surface halfway between the spheres. -/
def zmid (s : ℝ) : ℝ := (g.zj s - g.zi s) / 2

/-- Harmonic mean of the radii, `2 a_i a_j / (a_i + a_j)`. -/
def ahm : ℝ := 2 * g.ai * g.aj / (g.ai + g.aj)

/-- The open lens `{r < R, -z_i(r) < z < z_j(r)}`. -/
def lens : Set E3 := {x | g.r x < g.R ∧ -g.zi (g.r x) < g.z x ∧ g.z x < g.zj (g.r x)}

/-- Center of sphere `i`. -/
def ci : E3 := g.p - (g.h / 2 + g.ai) • g.n

/-- Center of sphere `j`. -/
def cj : E3 := g.p + (g.h / 2 + g.aj) • g.n

/-- The part of sphere `i` that bounds the lens. -/
def capi : Set E3 := {x | g.r x < g.R ∧ g.z x = -g.zi (g.r x)}

/-- The part of sphere `j` that bounds the lens. -/
def capj : Set E3 := {x | g.r x < g.R ∧ g.z x = g.zj (g.r x)}

/-- A pressure profile `P ∈ C²([0,R])` with `P'(0) = 0`, `P(R) = P'(R) = 0` and positive total force,
together with a shift surface `z_m ∈ C¹([0,R])` strictly inside the gap, `z_m'(0) = 0`. -/
structure Profile where
  (P dP ddP zm dzm : ℝ → ℝ)
  hP : ∀ s ∈ Icc 0 g.R, HasDerivWithinAt P (dP s) (Icc 0 g.R) s
  hdP : ∀ s ∈ Icc 0 g.R, HasDerivWithinAt dP (ddP s) (Icc 0 g.R) s
  cont : ContinuousOn ddP (Icc 0 g.R)
  hzm : ∀ s ∈ Icc 0 g.R, HasDerivWithinAt zm (dzm s) (Icc 0 g.R) s
  cont_dzm : ContinuousOn dzm (Icc 0 g.R)
  dP_zero : dP 0 = 0
  P_R : P g.R = 0
  dP_R : dP g.R = 0
  dzm_zero : dzm 0 = 0
  inside : ∀ s ∈ Icc 0 g.R, -g.zi s < zm s ∧ zm s < g.zj s
  force_pos : 0 < ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * P s

namespace Profile

variable {g} (q : g.Profile)

/-- The axial force `F = ∫₀ᴿ 2π r P(r) dr`. -/
def force : ℝ := ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * q.P s

/-- The radial Laplacian `Δ_r P = P'' + P'/r`, with the value `2 P''(0)` on the axis. -/
def lap (s : ℝ) : ℝ := if s = 0 then 2 * q.ddP 0 else q.ddP s + q.dP s / s

/-- `ζ = z - z_m(r)`. -/
def zeta (x : E3) : ℝ := g.z x - q.zm (g.r x)

/-- `σ_zz = -P - (ζ²/2) Δ_r P + ζ z_m' P'`. -/
def szz (x : E3) : ℝ :=
  -q.P (g.r x) - q.zeta x ^ 2 / 2 * q.lap (g.r x) + q.zeta x * q.dzm (g.r x) * q.dP (g.r x)

/-- The stress field (2.11): `σ_rr = σ_θθ = -P`, `σ_rz = ζ P'`, `σ_zz` as above, all other components
zero. It is written without coordinates: `P'(r)/r` times the vector from the axis replaces
`P'(r)` times the radial unit vector. -/
def stress (x : E3) : M3 :=
  (-q.P (g.r x)) • ((1 : M3) - outer g.n g.n)
    + (q.zeta x * (q.dP (g.r x) / g.r x)) • (outer (g.rad x) g.n + outer g.n (g.rad x))
    + q.szz x • outer g.n g.n

/-- Tangential part of the traction `σ ν` at a point with unit normal `ν`. -/
def tanTraction (nu : E3) (x : E3) : E3 :=
  mulV (q.stress x) nu - ⟪mulV (q.stress x) nu, nu⟫ • nu

/-- The compliance (2.12) for slip lengths `b_i`, `b_j` and viscosity `μ`. -/
def compliance (μ bi bj : ℝ) : ℝ :=
  1 / (2 * μ) * (∫ x in g.lens, frob (devPart (q.stress x)) (devPart (q.stress x)))
    + bi / μ * sphereInt g.ci g.ai (g.capi.indicator fun x =>
        ‖q.tanTraction ((g.ai)⁻¹ • (x - g.ci)) x‖ ^ 2)
    + bj / μ * sphereInt g.cj g.aj (g.capj.indicator fun x =>
        ‖q.tanTraction ((g.aj)⁻¹ • (x - g.cj)) x‖ ^ 2)

/-- The lower bound `R_lb = F² / C[P]` for the resistance of the gap. -/
def resistance (μ bi bj : ℝ) : ℝ := q.force ^ 2 / q.compliance μ bi bj

end Profile

end Gap

end SuspensionViscosity

end

noncomputable section

/-!
# Law 2: the pressure profiles for narrow gaps
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- A fixed cutoff `χ ∈ C²([0,1])` with `χ(0) = 1`, `χ'(0) = 0`, `χ(1) = 0`. -/
structure Cutoff where
  (chi dchi ddchi : ℝ → ℝ)
  h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt chi (dchi s) (Icc 0 1) s
  h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt dchi (ddchi s) (Icc 0 1) s
  cont : ContinuousOn ddchi (Icc 0 1)
  zero : chi 0 = 1
  dzero : dchi 0 = 0
  one : chi 1 = 0
  nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ chi s

/-- The simplest cutoff, `1 - s²`. -/
def Cutoff.quadratic : Cutoff where
  chi s := 1 - s ^ 2
  dchi s := -(2 * s)
  ddchi _ := -2
  h1 s _ := by simpa using ((hasDerivAt_pow 2 s).const_sub 1).hasDerivWithinAt
  h2 s _ := by simpa using ((hasDerivAt_id' s).const_mul 2).fun_neg.hasDerivWithinAt
  cont := continuousOn_const
  zero := by simp
  dzero := by simp
  one := by simp
  nonneg s hs := by nlinarith [hs.1, hs.2]

namespace Gap

variable (g : Gap)

/-- The profile `P(r) = (1/H(r) - 1/H(R))²` with the surface halfway between the spheres. -/
def Profile.IsReynolds {g : Gap} (q : g.Profile) : Prop :=
  ∀ s ∈ Icc 0 g.R, q.P s = ((g.H s)⁻¹ - (g.H g.R)⁻¹) ^ 2 ∧ q.zm s = g.zmid s

/-- The profile with `P'(r) ∝ -r χ(r/R) / (H(r)² (H(r) + 6b))` and the surface halfway between the
spheres, for equal slip lengths `b`. -/
def Profile.IsHocking {g : Gap} (q : g.Profile) (X : Cutoff) (b : ℝ) : Prop :=
  ∃ C > 0, ∀ s ∈ Icc 0 g.R, q.dP s = -(C * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + 6 * b)) ∧
    q.zm s = g.zmid s

/-- Vinogradova's permeability `K(H) = (H²/12) (H² + 4H(b_i+b_j) + 12 b_i b_j)/(H + b_i + b_j)`. -/
def permeability (bi bj H : ℝ) : ℝ :=
  H ^ 2 / 12 * ((H ^ 2 + 4 * H * (bi + bj) + 12 * bi * bj) / (H + bi + bj))

/-- The shifted surface `z_eff = z_mid + (H/2) (b_j - b_i)/(H + b_i + b_j)`. -/
def zeff (bi bj s : ℝ) : ℝ := g.zmid s + g.H s / 2 * ((bj - bi) / (g.H s + bi + bj))

/-- The profile with `P'(r) ∝ -r χ(r/R) / K(H(r))` and the surface `z_eff`. -/
def Profile.IsVinogradova {g : Gap} (q : g.Profile) (X : Cutoff) (bi bj : ℝ) : Prop :=
  ∃ C > 0, ∀ s ∈ Icc 0 g.R,
    q.dP s = -(C * s * X.chi (s / g.R)) / permeability bi bj (g.H s) ∧ q.zm s = g.zeff bi bj s

end Gap

end SuspensionViscosity

end

noncomputable section

/-!
# Law 2: flows with Navier slip and networks of gaps

With slip the velocity jumps at the spheres, so the field lives in the fluid only and has boundary
values on the spheres. The boundary values are characterized by Green's formula with smooth test
functions.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- Integral over the unit sphere. -/
def unitInt (f : E3 → ℝ) : ℝ :=
  ∫ om : Metric.sphere (0 : E3) 1, f (om : E3) ∂((volume : Measure E3).toSphere)

namespace SphereCell

variable {N : ℕ} (S : SphereCell N)

/-- `u ∈ H¹_per(Ω_f)` with gradient `G` and boundary values `tr i ω` at the point `x_i + a_i ω` of
sphere `i` (and at all its images). Green's formula characterizes both. The unit normal `ω` points
into the fluid. -/
structure IsFluidField (u : E3 → E3) (G : E3 → M3) (tr : Fin N → E3 → E3) : Prop where
  per_u : IsPer S.b u
  per_G : IsPer S.b G
  l2_u : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict S.fluid)
  l2_G : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S.fluid)
  l2_tr : ∀ i k, MemLp (fun om : Metric.sphere (0 : E3) 1 => tr i (om : E3) k) 2
    ((volume : Measure E3).toSphere)
  green : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k j,
    ∫ x in (S.solid)ᶜ, (u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) =
      -∑ i, ∑' m : Fin 3 → ℤ, S.a i ^ 2 *
        unitInt fun om => φ (S.c i + latticeVec S.b m + S.a i • om) * om j * tr i om k

/-- The slip velocity `u - V_i - ω_i × (x - x_i)` at the point `x_i + a_i ω`, for `u = E x + ũ`. -/
def slipVel (E : M3) (tr : Fin N → E3 → E3) (Vel om : Fin N → E3) (i : Fin N) (nu : E3) : E3 :=
  mulV E (S.c i + S.a i • nu) + tr i nu - Vel i - cross3 (om i) (S.a i • nu)

/-- Admissible flows `u = E x + ũ` for slip lengths `sl i ≥ 0`: solenoidal, with zero mean of `ũ`, no
flow through the spheres, and no slip where `sl i = 0`. -/
structure IsSlipField (sl : Fin N → ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
    (tr : Fin N → E3 → E3) (Vel om : Fin N → E3) : Prop where
  field : S.IsFluidField ut Gt tr
  div : ∀ᵐ x ∂(volume.restrict S.fluid), (Gt x).trace = 0
  mean : ∀ i, ∫ x in S.fluid, ut x i = 0
  impermeable : ∀ i, ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
    ⟪S.slipVel E tr Vel om i (nu : E3), (nu : E3)⟫ = 0
  noslip : ∀ i, sl i = 0 → ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
    S.slipVel E tr Vel om i (nu : E3) = 0

/-- The form of the slip dissipation: `∑_{sl i > 0} (μ / sl i) ∫_{∂B_i} s_i · s'_i dS`. -/
def slipForm (μ : ℝ) (sl : Fin N → ℝ) (s s' : Fin N → E3 → E3) : ℝ :=
  ∑ i, if sl i = 0 then 0 else μ / sl i * (S.a i ^ 2 * unitInt fun nu => ⟪s i nu, s' i nu⟫)

/-- Total dissipation in one cell: viscous part plus slip part. -/
def slipDissip (μ : ℝ) (sl : Fin N → ℝ) (E : M3) (Gt : E3 → M3) (tr : Fin N → E3 → E3)
    (Vel om : Fin N → E3) : ℝ :=
  dissip μ S.fluid (fun x => E + Gt x) +
    S.slipForm μ sl (S.slipVel E tr Vel om) (S.slipVel E tr Vel om)

/-- The Stokes flow with Navier slip, impermeable spheres, and force- and torque-free spheres, in weak
form. -/
structure IsSlipFlow (μ : ℝ) (sl : Fin N → ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
    (tr : Fin N → E3 → E3) (Vel om : Fin N → E3) : Prop where
  admissible : S.IsSlipField sl E ut Gt tr Vel om
  weak : ∀ w Gw trw W Om, S.IsSlipField sl 0 w Gw trw W Om →
    dissipB μ S.fluid (fun x => E + Gt x) Gw +
      S.slipForm μ sl (S.slipVel E tr Vel om) (S.slipVel 0 trw W Om) = 0

/-- The effective viscosity: `2 μ_eff |E|² V` is the total dissipation. -/
def slipViscosity (μ : ℝ) (sl : Fin N → ℝ) (E : M3) (Gt : E3 → M3) (tr : Fin N → E3 → E3)
    (Vel om : Fin N → E3) : ℝ :=
  S.slipDissip μ sl E Gt tr Vel om / (2 * frob E E * S.V)

end SphereCell

/-- A periodic network of gaps: the edge `e` joins sphere `src e` to the image of sphere `tgt e`
shifted by the lattice vector `m e`; `R e` is the radius of its lens. -/
structure Network (N : ℕ) (ι : Type*) [Fintype ι] extends SphereCell N where
  src : ι → Fin N
  tgt : ι → Fin N
  m : ι → Fin 3 → ℤ
  proper : ∀ e, src e ≠ tgt e ∨ m e ≠ 0
  R : ι → ℝ
  R_pos : ∀ e, 0 < R e
  R_lt : ∀ e, R e < a (src e) ∧ R e < a (tgt e)

namespace Network

variable {N : ℕ} {ι : Type*} [Fintype ι] (K : Network N ι)

/-- The vector `ℓ_e = (x_j + L_e) - x_i` between the centers. -/
def branch (e : ι) : E3 := K.c (K.tgt e) + latticeVec K.b (K.m e) - K.c (K.src e)

/-- Its unit vector. -/
def dir (e : ι) : E3 := (‖K.branch e‖)⁻¹ • K.branch e

theorem branch_gt (e : ι) : K.a (K.src e) + K.a (K.tgt e) < ‖K.branch e‖ :=
  K.disjoint (K.src e) (K.tgt e) (K.m e) (K.proper e)

theorem branch_pos (e : ι) : 0 < ‖K.branch e‖ :=
  lt_trans (add_pos (K.a_pos _) (K.a_pos _)) (K.branch_gt e)

/-- The gap of the edge `e`. -/
def gap (e : ι) : Gap where
  h := ‖K.branch e‖ - (K.a (K.src e) + K.a (K.tgt e))
  n := K.dir e
  p := K.c (K.src e) +
    (K.a (K.src e) + (‖K.branch e‖ - (K.a (K.src e) + K.a (K.tgt e))) / 2) • K.dir e
  ai := K.a (K.src e)
  aj := K.a (K.tgt e)
  R := K.R e
  n_unit := by
    rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (K.branch_pos e).ne']
  h_pos := sub_pos.mpr (K.branch_gt e)
  ai_pos := K.a_pos _
  aj_pos := K.a_pos _
  R_pos := K.R_pos e
  R_lt_ai := (K.R_lt e).1
  R_lt_aj := (K.R_lt e).2

/-- (H-disj): all images of all lenses are pairwise disjoint and lie in the fluid. -/
def LensesDisjoint : Prop :=
  (∀ e, (K.gap e).lens ⊆ K.solidᶜ) ∧
  ∀ (e e' : ι) (m : Fin 3 → ℤ), (e ≠ e' ∨ m ≠ 0) →
    Disjoint (K.gap e).lens ((fun x => x + latticeVec K.b m) '' (K.gap e').lens)

/-- The affine elongation rate `d_e(E) = ℓ_e (n · E n)`. -/
def elong (E : M3) (e : ι) : ℝ := ‖K.branch e‖ * quad E (K.dir e)

/-- The signed incidence matrix `B ∈ ℝ^{3N × edges}`: the force on sphere `i` is
`-∑_{src e = i} f_e n_e + ∑_{tgt e = i} f_e n_e`. -/
def inc : Matrix (Fin N × Fin 3) ι ℝ := Matrix.of fun ik e =>
  ((if K.tgt e = ik.1 then 1 else 0) - (if K.src e = ik.1 then 1 else 0)) * K.dir e ik.2

end Network

/-- `X` is the Moore--Penrose inverse of the real matrix `A`. -/
structure IsMoorePenrose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (X : Matrix n m ℝ) : Prop where
  one : A * X * A = A
  two : X * A * X = X
  three : (A * X)ᵀ = A * X
  four : (X * A)ᵀ = X * A

/-- The projected resistance operator `R - R Bᵀ (B R Bᵀ)⁺ B R` for `R = diag ρ`, with `X = (B R Bᵀ)⁺`. -/
def projResistance {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] (B : Matrix m ι ℝ)
    (ρ : ι → ℝ) (X : Matrix m m ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal ρ - Matrix.diagonal ρ * Bᵀ * X * B * Matrix.diagonal ρ

end SuspensionViscosity

end

noncomputable section

/-!
# Law 3: emulsions of drops and bubbles in a periodic cell

The surface of a drop enters through its area measure `area i`, its outward unit normal `n` and its
mean curvature `kap = ∇_Γ · n`. They are characterized by the divergence theorem in the drop and by the
divergence theorem on the closed surface, both with smooth test fields.

Bubbles (`lam = 0`) are included: a flow in the matrix with zero flux through every bubble surface is the
restriction of a divergence-free field on the whole cell, and the part inside the bubbles does not
dissipate.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- The matrix of the classical derivative of a smooth field, `∂ⱼ fᵢ`. -/
def gradMat (f : E3 → E3) (x : E3) : M3 := Matrix.of fun i j => fderiv ℝ f x (basisVec j) i

/-- `N` compact drops with closed `C²` surfaces in a periodic cell. `D i` is a lifted drop in `ℝ³`; the
drops and all their images are pairwise disjoint. -/
structure DropCell (N : ℕ) where
  b : Module.Basis (Fin 3) ℝ E3
  D : Fin N → Set E3
  compact : ∀ i, IsCompact (D i)
  vol_pos : ∀ i, 0 < volume (interior (D i))
  bdry_null : ∀ i, volume (frontier (D i)) = 0
  disjoint : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
    Disjoint (D i) ((fun x => x + latticeVec b m) '' D j)
  area : Fin N → Measure E3
  area_finite : ∀ i, IsFiniteMeasure (area i)
  area_pos : ∀ i, 0 < area i univ
  area_supp : ∀ i, area i (frontier (D i))ᶜ = 0
  n : Fin N → E3 → E3
  n_cont : ∀ i, Continuous (n i)
  n_unit : ∀ i, ∀ᵐ x ∂(area i), ‖n i x‖ = 1
  kap : Fin N → E3 → ℝ
  kap_cont : ∀ i, Continuous (kap i)
  /-- divergence theorem in the drop: it determines the area measure and the normal -/
  gauss : ∀ i (f : E3 → E3), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∫ x in D i, (gradMat f x).trace = ∫ x, ⟪f x, n i x⟫ ∂(area i)
  /-- divergence theorem on the closed surface: it determines the mean curvature -/
  curvature : ∀ i (f : E3 → E3), ContDiff ℝ ∞ f → HasCompactSupport f →
    ∫ x, frob ((1 : M3) - outer (n i x) (n i x)) (gradMat f x) ∂(area i) =
      ∫ x, kap i x * ⟪f x, n i x⟫ ∂(area i)

namespace DropCell

variable {N : ℕ} (S : DropCell N)

/-- Volume of the cell. -/
def V : ℝ := vol (cell S.b)

/-- Volume fraction of the drops. -/
def phi : ℝ := (∑ i, vol (S.D i)) / S.V

/-- All drops and their images. -/
def drops : Set E3 := ⋃ (i : Fin N) (m : Fin 3 → ℤ), (fun x => x + latticeVec S.b m) '' S.D i

/-- The viscosity `μ₀` in the matrix and `lam μ₀` in the drops. -/
def visc (μ lam : ℝ) (x : E3) : ℝ := open Classical in if x ∈ S.drops then lam * μ else μ

/-- The space `V_per`: divergence-free periodic `H¹` fields, with their boundary values `tr i` on the
surface of the drop `i`, characterized by Green's formula. -/
structure IsPerField (v : E3 → E3) (G : E3 → M3) (tr : Fin N → E3 → E3) : Prop where
  h1 : IsH1Per S.b v G
  div : IsSolenoidal G
  l2_tr : ∀ i k, MemLp (fun x => tr i x k) 2 (S.area i)
  green : ∀ i (φ : E3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k j,
    ∫ x in S.D i, (v x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) =
      ∫ x, φ x * S.n i x j * tr i x k ∂(S.area i)

/-- Bilinear form `V⁻¹ ∫_Y 2μ(x) sym G : sym G' dx` of the dissipation per volume. -/
def form (μ lam : ℝ) (G G' : E3 → M3) : ℝ :=
  (S.V)⁻¹ * ∫ x in cell S.b, 2 * S.visc μ lam x * frob (symPart (G x)) (symPart (G' x))

/-- `𝒟(v)`, the dissipation per volume. -/
def diss (μ lam : ℝ) (G : E3 → M3) : ℝ := S.form μ lam G G

/-- `V⁻¹ ∫_Γ kap (v · n) dS` for boundary values `tr`. For a flow this is the rate of change of the
specific area. -/
def areaRate (tr : Fin N → E3 → E3) : ℝ :=
  (S.V)⁻¹ * ∑ i, ∫ x, S.kap i x * ⟪tr i x, S.n i x⟫ ∂(S.area i)

/-- Specific area `Q = |Γ| / V`. -/
def Q : ℝ := (S.V)⁻¹ * ∑ i, (S.area i univ).toReal

/-- The orientation tensor `M_Γ = V⁻¹ ∫_Γ n ⊗ n dS`. -/
def orient : M3 := Matrix.of fun k l => (S.V)⁻¹ * ∑ i, ∫ x, S.n i x k * S.n i x l ∂(S.area i)

/-- The capillary stress `Σ^cap = -γ (M_Γ - (Q/3) I)`. -/
def capStress (ga : ℝ) : M3 := -ga • (S.orient - (S.Q / 3) • (1 : M3))

/-- The flow `u_E = L x + ũ_E` without surface tension, in weak form. -/
def IsAffineFlow (μ lam : ℝ) (L : M3) (ut : E3 → E3) (Gt : E3 → M3) (tr : Fin N → E3 → E3) : Prop :=
  S.IsPerField ut Gt tr ∧
    ∀ v G trv, S.IsPerField v G trv → S.form μ lam (fun x => L + Gt x) G = 0

/-- The relaxation flow `u_γ` driven by the curvature, in weak form: the jump of the traction across the
surface is `γ kap n`. -/
def IsCapillaryFlow (μ lam ga : ℝ) (ug : E3 → E3) (Gg : E3 → M3) (tr : Fin N → E3 → E3) : Prop :=
  S.IsPerField ug Gg tr ∧
    ∀ v G trv, S.IsPerField v G trv → S.form μ lam Gg G = -ga * S.areaRate trv

/-- The flow of the emulsion, `u = L x + ũ`, in weak form. -/
def IsEmulsionFlow (μ lam ga : ℝ) (L : M3) (ut : E3 → E3) (Gt : E3 → M3) (tr : Fin N → E3 → E3) :
    Prop :=
  S.IsPerField ut Gt tr ∧
    ∀ v G trv, S.IsPerField v G trv → S.form μ lam (fun x => L + Gt x) G = -ga * S.areaRate trv

/-- Boundary values of the affine flow `L x` plus those of a periodic field. -/
def withAffine (L : M3) (tr : Fin N → E3 → E3) : Fin N → E3 → E3 := fun i x => mulV L x + tr i x

/-- The excess stress of the drops, `(2 (μ_d - μ₀)/V) ∫_{Ω_d} sym G dx`. For bubbles it equals the
integral over the matrix used in the paper, because the mean of the strain of a periodic field is
zero. -/
def dropStress (μ lam : ℝ) (G : E3 → M3) : M3 := Matrix.of fun k l =>
  2 * (lam * μ - μ) * (S.V)⁻¹ * ∑ i, ∫ x in S.D i, symPart (G x) k l

/-- The deviatoric stress of the emulsion,
`2μ₀E + (2(μ_d - μ₀)/V) ∫_{Ω_d} e(u) + Σ^cap`. -/
def stress (μ lam ga : ℝ) (L : M3) (Gt : E3 → M3) : M3 :=
  (2 * μ) • symPart L + S.dropStress μ lam (fun x => L + Gt x) + S.capStress ga

/-- The capillary part `Σ_γ = (2(μ_d - μ₀)/V) ∫_{Ω_d} e(u_γ) + Σ^cap`. -/
def capillaryStress (μ lam ga : ℝ) (Gg : E3 → M3) : M3 :=
  S.dropStress μ lam Gg + S.capStress ga

end DropCell

/-- The harmonic mean of Reuss, `μ₀/(1 - φ + φ/lam)`, and `0` for bubbles. -/
def muReuss (μ φ lam : ℝ) : ℝ := if lam = 0 then 0 else μ / (1 - φ + φ / lam)

/-- The arithmetic mean of Voigt. -/
def muVoigt (μ φ lam : ℝ) : ℝ := μ * (1 - φ + lam * φ)

/-- The two-phase lower bound of Hashin and Shtrikman. -/
def muHSm (μ φ lam : ℝ) : ℝ :=
  if 1 ≤ lam then μ * (1 + 5 * (lam - 1) * φ / (5 + 2 * (lam - 1) * (1 - φ)))
  else lam * μ * (1 + 5 * (1 - lam) * (1 - φ) / (5 * lam + 2 * (1 - lam) * φ))

/-- Oldroyd's formula for spherical drops. -/
def muOldroyd (μ φ lam : ℝ) : ℝ :=
  μ * (1 + 5 * (5 * lam + 2) * φ / (10 * (lam + 1) - 2 * (5 * lam + 2) * φ))

/-- The constant `β_{λ,φ} = |λ - 1| √(2 μ₀ φ (1-φ) / (λ(1-φ) + φ))`. -/
def betaC (μ φ lam : ℝ) : ℝ :=
  |lam - 1| * Real.sqrt (2 * μ * φ * (1 - φ) / (lam * (1 - φ) + φ))

end SuspensionViscosity

end

noncomputable section

/-!
# Law 4: contact networks, Coulomb friction, Signorini contacts
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- A finite set of contacts that obey Coulomb's law. `n e` is the unit normal, `len e` the
distance of the two centers, `fn e ≥ 0` the normal force, `ft e ⊥ n e` the tangential force with
`|ft e| ≤ μ_p fn e`. `roll` is the contribution of rolling couples to the contact stress, which is
antisymmetric. -/
structure ContactNetwork (ι : Type*) [Fintype ι] where
  V : ℝ
  V_pos : 0 < V
  mup : ℝ
  mup_nonneg : 0 ≤ mup
  len : ι → ℝ
  len_pos : ∀ e, 0 < len e
  n : ι → E3
  n_unit : ∀ e, ‖n e‖ = 1
  fn : ι → ℝ
  fn_nonneg : ∀ e, 0 ≤ fn e
  ft : ι → E3
  ft_perp : ∀ e, ⟪ft e, n e⟫ = 0
  coulomb : ∀ e, ‖ft e‖ ≤ mup * fn e
  roll : M3
  roll_asymm : rollᵀ = -roll

namespace ContactNetwork

variable {ι : Type*} [Fintype ι] (K : ContactNetwork ι)

/-- The force `f_e = -f^n_e n_e + f^t_e` that sphere `j` exerts on sphere `i`. -/
def force (e : ι) : E3 := -(K.fn e) • K.n e + K.ft e

/-- The contact stress `Σ^c = V⁻¹ ∑ f_e ⊗ ℓ_e + Σ^{c,roll}`, not symmetric in general. -/
def stress : M3 := (K.V)⁻¹ • ∑ e, outer (K.force e) (K.len e • K.n e) + K.roll

/-- The symmetric contact stress `A = -Σ^{c,sym}`, compression positive. -/
def A : M3 := -symPart K.stress

/-- The part `A^n = V⁻¹ ∑ ℓ_e f^n_e n_e ⊗ n_e` that comes from the normal forces. -/
def An : M3 := (K.V)⁻¹ • ∑ e, (K.len e * K.fn e) • outer (K.n e) (K.n e)

/-- The contact pressure `Π^c = tr A / 3`. -/
def pressure : ℝ := K.A.trace / 3

/-- The symmetric shear stress `Σ_xy^{c,sym}`. -/
def shear : ℝ := (symPart K.stress) 0 1

/-- The first normal stress difference `N₁^c = A_yy - A_xx`. -/
def N1 : ℝ := K.A 1 1 - K.A 0 0

end ContactNetwork

/-- `lam` is the smallest eigenvalue of the symmetric matrix `A`: the least value of `v · A v` over
unit vectors. -/
def IsMinEigenvalue (A : M3) (lam : ℝ) : Prop :=
  IsLeast {r | ∃ v : E3, ‖v‖ = 1 ∧ r = quad A v} lam

/-- Contacts between rough spheres in a periodic cell: contact `e` joins sphere `src e` to the image
of sphere `tgt e` shifted by the lattice vector `m e`. The contact radii are `(1 + δ_r) a_i`. No
two spheres are closer than their contact radii allow, and each unordered pair is counted once by
the index set. -/
structure RoughCell (N : ℕ) (ι : Type*) [Fintype ι] extends SphereCell N where
  del : ℝ
  del_pos : 0 < del
  sep : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
    (1 + del) * (a i + a j) ≤ ‖c j + latticeVec b m - c i‖
  src : ι → Fin N
  tgt : ι → Fin N
  m : ι → Fin 3 → ℤ
  proper : ∀ e, src e ≠ tgt e ∨ m e ≠ 0
  touch : ∀ e, ‖c (tgt e) + latticeVec b (m e) - c (src e)‖ = (1 + del) * (a (src e) + a (tgt e))

namespace RoughCell

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι)

/-- The distance `ℓ_e` of the centers of contact `e`. -/
def len (e : ι) : ℝ := (1 + R.del) * (R.a (R.src e) + R.a (R.tgt e))

/-- The unit normal of contact `e`, from the source to the target. -/
def nor (e : ι) : E3 :=
  (R.len e)⁻¹ • (R.c (R.tgt e) + latticeVec R.b (R.m e) - R.c (R.src e))

/-- The contact radius `a_i^c = (1 + δ_r) a_i`. -/
def ac (i : Fin N) : ℝ := (1 + R.del) * R.a i

/-- Relative velocity at the contact point,
`v_e = (V_j + E L_e - ω_j × a_j^c n_e) - (V_i + ω_i × a_i^c n_e)`. -/
def relVel (E : M3) (Vel om : Fin N → E3) (e : ι) : E3 :=
  (Vel (R.tgt e) + mulV E (latticeVec R.b (R.m e)) - cross3 (om (R.tgt e)) (R.ac (R.tgt e) • R.nor e))
    - (Vel (R.src e) + cross3 (om (R.src e)) (R.ac (R.src e) • R.nor e))

/-- Normal relative velocity `v^n_e`. -/
def relN (E : M3) (Vel om : Fin N → E3) (e : ι) : ℝ := ⟪R.relVel E Vel om e, R.nor e⟫

/-- Tangential relative velocity `v^t_e`. -/
def relT (E : M3) (Vel om : Fin N → E3) (e : ι) : E3 :=
  R.relVel E Vel om e - R.relN E Vel om e • R.nor e

/-- Contact force on sphere `i`, for the forces `f_e` that the target exerts on the source. -/
def contactForce (f : ι → E3) (i : Fin N) : E3 :=
  ∑ e, ((if R.src e = i then f e else 0) - (if R.tgt e = i then f e else 0))

/-- Contact torque on sphere `i` about its center. Both ends of a contact give `a^c n_e × f_e`. -/
def contactTorque (f : ι → E3) (i : Fin N) : E3 :=
  ∑ e, ((if R.src e = i then cross3 (R.ac i • R.nor e) (f e) else 0)
    + (if R.tgt e = i then cross3 (R.ac i • R.nor e) (f e) else 0))

/-- Contact stress `V⁻¹ ∑ f_e ⊗ ℓ_e` (no rolling couples). -/
def contactStress (f : ι → E3) : M3 := (R.V)⁻¹ • ∑ e, outer (f e) (R.len e • R.nor e)

/-- A coupled solution of the Stokes equation, the force and torque balances of the spheres without
inertia, Signorini's conditions and Coulomb's law, without rolling couples. -/
structure IsCoupledSolution (μ mup : ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
    (Vel om : Fin N → E3) (F : Fin N → E3) (M : Fin N → M3) (fn : ι → ℝ) (ft : ι → E3) : Prop where
  field : R.IsNoSlipField E ut Gt Vel om
  stokes : R.IsStokesFlow μ (fun x => E + Gt x) F M
  fn_nonneg : ∀ e, 0 ≤ fn e
  ft_perp : ∀ e, ⟪ft e, R.nor e⟫ = 0
  coulomb : ∀ e, ‖ft e‖ ≤ mup * fn e
  open_nonneg : ∀ e, 0 ≤ R.relN E Vel om e
  complementary : ∀ e, fn e * R.relN E Vel om e = 0
  sliding : ∀ e, ⟪ft e, R.relT E Vel om e⟫ = mup * fn e * ‖R.relT E Vel om e‖
  force_balance : ∀ i, F i + R.contactForce (fun e => -(fn e) • R.nor e + ft e) i = 0
  torque_balance : ∀ i,
    axialVec (M i) + R.contactTorque (fun e => -(fn e) • R.nor e + ft e) i = 0

/-- The flow of the same arrangement without contact forces: force and torque free spheres. -/
structure IsFreeSolution (μ : ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
    (Vel om : Fin N → E3) (M : Fin N → M3) : Prop where
  field : R.IsNoSlipField E ut Gt Vel om
  stokes : R.IsStokesFlow μ (fun x => E + Gt x) (fun _ => 0) M
  torque_free : ∀ i, axialVec (M i) = 0

/-- The convex set `K_Sig` of admissible flows: rigid motions on the spheres that do not push
touching spheres into each other. -/
def IsSignoriniField (E : M3) (vt : E3 → E3) (Gt : E3 → M3) : Prop :=
  ∃ Vel om : Fin N → E3, R.IsNoSlipField E vt Gt Vel om ∧ ∀ e, 0 ≤ R.relN E Vel om e

/-- Dissipation of the slowest Stokes flow in which all spheres rotate with the same angular
velocity `om` about their fixed centers: the infimum over all divergence-free periodic fields with
`w = om × (x - x_i)` on `B_i`. It is the quadratic form of the collective rotational resistance
tensor `R_ΩΩ^tot`. -/
def rotResistance (μ : ℝ) (om : E3) : ℝ :=
  sInf {D | ∃ (w : E3 → E3) (Gw : E3 → M3), IsH1Per R.b w Gw ∧ IsSolenoidal Gw ∧
    R.IsRigidOn w (fun _ => 0) (fun _ => om) ∧ D = dissip μ R.fluid Gw}

/-- Largest eigenvalue of `R_ΩΩ^tot`. -/
def rotResistanceMax (μ : ℝ) : ℝ := sSup {D | ∃ om : E3, ‖om‖ = 1 ∧ D = R.rotResistance μ om}

/-- The shells `B(x_i, a_i / θ_i) \ B_i` are pairwise disjoint and lie in the fluid, also for all
periodic images. -/
def ShellsDisjoint (th : Fin N → ℝ) : Prop :=
  ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
    R.a i / th i + R.a j / th j ≤ ‖R.c j + latticeVec R.b m - R.c i‖

end RoughCell

end SuspensionViscosity

end

noncomputable section

/-!
# The spherical shell of Theorem 5 (iii) and its closed forms
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- The open shell between the radii `a` and `L a` around the origin. -/
def shell (a L : ℝ) : Set E3 := {x | a < ‖x‖ ∧ ‖x‖ < L * a}

/-- `w ∈ H¹₀,σ(S)`: the extension by zero has the weak gradient `G` on `ℝ³`, both are square
integrable, and the divergence vanishes. -/
structure IsH10Sigma (S : Set E3) (w : E3 → E3) (G : E3 → M3) : Prop where
  weak : IsWeakGrad w G
  zero_off : ∀ᵐ x, x ∉ S → w x = 0
  l2_w : ∀ i, MemLp (fun x => w x i) 2 volume
  l2_G : ∀ i j, MemLp (fun x => G x i j) 2 volume
  div : IsSolenoidal G

/-- The squared `L²` norm of the gradient. -/
def gradSq (G : E3 → M3) : ℝ := ∫ x, frob (G x) (G x)

/-- The pairing `∫ g · w dx`. -/
def pairing (S : Set E3) (g w : E3 → E3) : ℝ := ∫ x in S, ⟪g x, w x⟫

/-- `‖g‖_{H⁻¹_σ(S)} ≤ ε` for the homogeneous solenoidal dual norm. -/
def DualNormLe (S : Set E3) (g : E3 → E3) (ε : ℝ) : Prop :=
  ∀ w G, IsH10Sigma S w G → |pairing S g w| ≤ ε * Real.sqrt (gradSq G)

/-- The convective term `(u · ∇) v` with classical derivatives. -/
def convect (u v : E3 → E3) (x : E3) : E3 := fderiv ℝ v x (u x)

/-- Stokes flow around an isolated, freely rotating sphere of radius `a` in the shear flow
`γ y e_x`, relative to the center:
`γ [y e_x - (5/2) a³ (xy/r⁵) x - a⁵ (E₀ x / r⁵ - (5/2)(xy/r⁷) x)]`, `E₀ = (e_x⊗e_y + e_y⊗e_x)/2`. -/
def uIso (γ a : ℝ) (x : E3) : E3 :=
  γ • (x 1 • basisVec 0 - (5 / 2 * a ^ 3 * (x 0 * x 1) / ‖x‖ ^ 5) • x
    - a ^ 5 • ((1 / (2 * ‖x‖ ^ 5)) • (x 1 • basisVec 0 + x 0 • basisVec 1)
      - (5 / 2 * (x 0 * x 1) / ‖x‖ ^ 7) • x))

/-- `Q₆(L)`. -/
def Q6 (L : ℝ) : ℝ := 4 * L ^ 6 + 16 * L ^ 5 + 40 * L ^ 4 + 55 * L ^ 3 + 40 * L ^ 2 + 16 * L + 4

/-- `Q₁₄(L)`. -/
def Q14 (L : ℝ) : ℝ :=
  4 * L ^ 14 + 16 * L ^ 13 + 40 * L ^ 12 + 80 * L ^ 11 + 140 * L ^ 10 + 224 * L ^ 9 + 336 * L ^ 8
    + 399 * L ^ 7 + 336 * L ^ 6 + 224 * L ^ 5 + 140 * L ^ 4 + 80 * L ^ 3 + 40 * L ^ 2 + 16 * L + 4

/-- `P₉(L)`. -/
def P9 (L : ℝ) : ℝ :=
  63 * L ^ 9 + 453 * L ^ 8 + 1518 * L ^ 7 + 3123 * L ^ 6 + 3868 * L ^ 5 + 3137 * L ^ 4
    + 1497 * L ^ 3 + 432 * L ^ 2 + 77 * L + 7

/-- `P₁₇(L)`. -/
def P17 (L : ℝ) : ℝ :=
  700 * L ^ 17 + 5043 * L ^ 16 + 16973 * L ^ 15 + 36038 * L ^ 14 + 50768 * L ^ 13 + 44513 * L ^ 12
    + 9975 * L ^ 11 - 31010 * L ^ 10 - 45178 * L ^ 9 - 27538 * L ^ 8 - 3108 * L ^ 7 + 7084 * L ^ 6
    + 5569 * L ^ 5 + 3187 * L ^ 4 + 1342 * L ^ 3 + 402 * L ^ 2 + 77 * L + 7

/-- Contribution of the toroidal channel of degree 3. -/
def cT3 (L : ℝ) : ℝ :=
  (L - 1) ^ 5 * (225 * L ^ 5 + 518 * L ^ 4 + 633 * L ^ 3 + 528 * L ^ 2 + 288 * L + 48) /
    (15120 * L ^ 3 * (L ^ 6 + L ^ 5 + L ^ 4 + L ^ 3 + L ^ 2 + L + 1))

/-- Contribution of the axisymmetric poloidal channel of degree 2. -/
def cP20 (L : ℝ) : ℝ := 5 * (L - 1) ^ 7 * P9 L / (24696 * L ^ 9 * Q6 L)

/-- Contribution of the poloidal channel `x² - y²`. -/
def cP22 (L : ℝ) : ℝ := 5 * (L - 1) ^ 5 * (9 * L ^ 2 + 17 * L + 9) / (216 * Q6 L)

/-- Contribution of the poloidal channel of degree 4. -/
def cP4 (L : ℝ) : ℝ := 5 * (L - 1) ^ 7 * P17 L / (65856 * L ^ 9 * Q14 L)

/-- The exact optimum `c_in^full(L)`. -/
def cInFull (L : ℝ) : ℝ := cT3 L + cP20 L + cP22 L + cP4 L

end SuspensionViscosity

end

noncomputable section

/-!
# The explicit Stokes flow in the shell `1 < |x| < L`

The dimensionless convective force of the isolated sphere is a gradient plus four terms: one
toroidal field of degree 3 and three poloidal fields of degrees 2, 2 and 4. The Stokes flow for each
term is explicit. A term `c rᵏ` of the radial function `p` of a poloidal field
`∇×∇×(p H x) = A ∇H + B H x` contributes `(ℓ+1+k) c rᵏ` to `A` and `-ℓ k c rᵏ⁻²` to `B`.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- A Laurent polynomial in `r`, given by its list of coefficients and exponents. -/
def laurent (t : List (ℝ × ℤ)) (r : ℝ) : ℝ := (t.map fun ck => ck.1 * r ^ ck.2).sum

/-- The harmonic polynomials of the four channels, in coordinates. -/
def H3 (x : E3) : ℝ := x 0 * x 1 * x 2
def H20 (x : E3) : ℝ := 2 * x 2 ^ 2 - x 0 ^ 2 - x 1 ^ 2
def H22 (x : E3) : ℝ := x 0 ^ 2 - x 1 ^ 2
def H4 (x : E3) : ℝ :=
  8 * (-4 * x 0 ^ 4 + 27 * x 0 ^ 2 * x 1 ^ 2 - 3 * x 0 ^ 2 * x 2 ^ 2 - 4 * x 1 ^ 4
    - 3 * x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 4)

/-- Their gradients. -/
def gradH3 (x : E3) : E3 := WithLp.toLp 2 ![x 1 * x 2, x 0 * x 2, x 0 * x 1]
def gradH20 (x : E3) : E3 := WithLp.toLp 2 ![-2 * x 0, -2 * x 1, 4 * x 2]
def gradH22 (x : E3) : E3 := WithLp.toLp 2 ![2 * x 0, -2 * x 1, 0]
def gradH4 (x : E3) : E3 := WithLp.toLp 2
  ![8 * (-16 * x 0 ^ 3 + 54 * x 0 * x 1 ^ 2 - 6 * x 0 * x 2 ^ 2),
    8 * (54 * x 0 ^ 2 * x 1 - 16 * x 1 ^ 3 - 6 * x 1 * x 2 ^ 2),
    8 * (-6 * x 0 ^ 2 * x 2 - 6 * x 1 ^ 2 * x 2 + 4 * x 2 ^ 3)]

/-- The toroidal field `∇×(q H x) = q ∇H × x`. -/
def toroidal (gH : E3 → E3) (t : List (ℝ × ℤ)) (x : E3) : E3 :=
  laurent t ‖x‖ • cross3 (gH x) x

/-- The poloidal field `∇×∇×(p H x)` for a harmonic polynomial `H` of degree `l`. -/
def poloidal (l : ℕ) (H : E3 → ℝ) (gH : E3 → E3) (t : List (ℝ × ℤ)) (x : E3) : E3 :=
  laurent (t.map fun ck => (((l : ℝ) + 1 + ck.2) * ck.1, ck.2)) ‖x‖ • gH x +
    (laurent (t.map fun ck => (-(l : ℝ) * ck.2 * ck.1, ck.2 - 2)) ‖x‖ * H x) • x

/-- Radial function of the toroidal channel, divided by `r³`. -/
def tT3 (L : ℝ) : List (ℝ × ℤ) :=
  let D := L ^ 6 + L ^ 5 + L ^ 4 + L ^ 3 + L ^ 2 + L + 1
  [(5 / 72, -3), (-1 / 12, -5), (-((L + 1) * (5 * L ^ 2 - 1)) / (72 * D), 0),
   (L ^ 2 * (L ^ 4 + L ^ 3 + L ^ 2 + 6 * L + 6) / (72 * D), -7)]

/-- Radial function of the channel `H20`, divided by `r²`. -/
def tP20 (L : ℝ) : List (ℝ × ℤ) :=
  [(5 / 1008, -1), (-25 / 1008, -4), (-5 / 1008, -6),
   (-(5 * (6 * L ^ 8 + 24 * L ^ 7 + 60 * L ^ 6 + 60 * L ^ 5 + 40 * L ^ 4 + 14 * L ^ 3 - 4 * L ^ 2
      - 20 * L - 5)) / (1008 * L ^ 3 * Q6 L), 0),
   (5 * (2 * L ^ 6 + 8 * L ^ 5 + 20 * L ^ 4 + 10 * L ^ 3 - 12 * L - 3) / (1008 * L ^ 3 * Q6 L), 2),
   (5 * (15 * L ^ 8 + 60 * L ^ 7 + 143 * L ^ 6 + 122 * L ^ 5 + 30 * L ^ 4 - 10 * L ^ 2 - 8 * L - 2)
      / (1008 * L ^ 3 * Q6 L), -3),
   (5 * (20 * L ^ 7 + 71 * L ^ 6 + 164 * L ^ 5 + 190 * L ^ 4 + 130 * L ^ 3 + 70 * L ^ 2 + 24 * L + 6)
      / (1008 * L * Q6 L), -5)]

/-- Radial function of the channel `H22`, divided by `r²`. -/
def tP22 (L : ℝ) : List (ℝ × ℤ) :=
  [(5 / 144, -1),
   (-(5 * (L + 1) * (3 * L ^ 4 + 9 * L ^ 3 + 11 * L ^ 2 + 9 * L + 3)) / (72 * Q6 L), 0),
   (5 * (L + 1) * (L ^ 2 + 3 * L + 1) / (72 * Q6 L), 2),
   (-(5 * L ^ 2 * (8 * L ^ 4 + 17 * L ^ 3 + 20 * L ^ 2 + 17 * L + 8)) / (144 * Q6 L), -3),
   (5 * L ^ 4 * (4 * L ^ 2 + 7 * L + 4) / (144 * Q6 L), -5)]

/-- Radial function of the channel `H4`, divided by `r⁴`. -/
def tP4 (L : ℝ) : List (ℝ × ℤ) :=
  [(1 / 16128, -3), (-5 / 16128, -6), (-9 / 32256, -8),
   (-(20 * L ^ 12 + 80 * L ^ 11 + 200 * L ^ 10 + 240 * L ^ 9 + 303 * L ^ 8 + 312 * L ^ 7
      + 267 * L ^ 6 + 168 * L ^ 5 + 15 * L ^ 4 - 104 * L ^ 3 - 101 * L ^ 2 + 4 * L + 81)
      / (32256 * L * Q14 L), 0),
   ((4 * L ^ 10 + 16 * L ^ 9 + 40 * L ^ 8 + 40 * L ^ 7 + 43 * L ^ 6 + 28 * L ^ 5 - 5 * L ^ 4
      - 32 * L ^ 3 - 29 * L ^ 2 + 21) / (10752 * L * Q14 L), 2),
   ((9 * L ^ 15 + 36 * L ^ 14 + 90 * L ^ 13 + 195 * L ^ 12 + 375 * L ^ 11 + 643 * L ^ 10
      + 892 * L ^ 9 + 1015 * L ^ 8 + 880 * L ^ 7 + 586 * L ^ 6 + 364 * L ^ 5 + 205 * L ^ 4
      + 100 * L ^ 3 + 40 * L ^ 2 + 12 * L + 3) / (5376 * L * Q14 L), -7),
   (L * (7 * L ^ 13 + 28 * L ^ 12 + 70 * L ^ 11 + 105 * L ^ 10 + 105 * L ^ 9 + 69 * L ^ 8
      + 276 * L ^ 7 + 438 * L ^ 6 + 312 * L ^ 5 + 215 * L ^ 4 + 140 * L ^ 3 + 80 * L ^ 2 + 36 * L + 9)
      / (16128 * Q14 L), -9)]

/-- The Stokes flow in the shell, `-Δw + ∇p = (û⁰·∇)û⁰` for `γ = a = μ = ρ = 1`. -/
def wShell (L : ℝ) (x : E3) : E3 :=
  toroidal gradH3 (tT3 L) x + poloidal 2 H20 gradH20 (tP20 L) x +
    poloidal 2 H22 gradH22 (tP22 L) x + poloidal 4 H4 gradH4 (tP4 L) x

end SuspensionViscosity

end

noncomputable section

/-!
# Law 5: particles in a plane Couette cell, Navier--Stokes flow and its Stokes reference

The cell is `𝕋_{Lx} × (0,H) × 𝕋_{Lz}` with the wall `y = 0` at rest and the wall `y = H` moving with
speed `U = γ H` along `x`. The flow is `u = γ y e_x + ũ`. A fluctuation `ũ` with zero values on both
walls is a function on `ℝ³` that is periodic in `x` and `z`, vanishes outside `0 < y < H` and has a
square integrable weak gradient on `ℝ³`.
-/



namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

/-- A lattice shift along `x` and `z`. -/
def slabShift (Lx Lz : ℝ) (m : Fin 2 → ℤ) : E3 :=
  ((m 0 : ℝ) * Lx) • basisVec 0 + ((m 1 : ℝ) * Lz) • basisVec 2

/-- One cell `[0,Lx) × (0,H) × [0,Lz)`. -/
def slabCell (Lx H Lz : ℝ) : Set E3 :=
  {x | (0 ≤ x 0 ∧ x 0 < Lx) ∧ (0 < x 1 ∧ x 1 < H) ∧ (0 ≤ x 2 ∧ x 2 < Lz)}

/-- An `H¹` field that is periodic in `x` and `z` and vanishes on both walls, with its gradient. -/
structure IsSlabField (Lx H Lz : ℝ) (w : E3 → E3) (G : E3 → M3) : Prop where
  weak : IsWeakGrad w G
  per_w : ∀ (m : Fin 2 → ℤ) x, w (x + slabShift Lx Lz m) = w x
  per_G : ∀ (m : Fin 2 → ℤ) x, G (x + slabShift Lx Lz m) = G x
  zero_off : ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → w x = 0
  l2_w : ∀ i, MemLp (fun x => w x i) 2 (volume.restrict (slabCell Lx H Lz))
  l2_G : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (slabCell Lx H Lz))

/-- `N` rigid bodies of arbitrary shape inside the cell. They and their images under the shifts along
`x` and `z` are pairwise disjoint and do not touch the walls. Their boundaries are null sets, as for
every Lipschitz shape. -/
structure SlabArrangement (Lx H Lz : ℝ) (N : ℕ) where
  B : Fin N → Set E3
  compact : ∀ i, IsCompact (B i)
  inside : ∀ i, ∀ x ∈ B i, 0 < x 1 ∧ x 1 < H
  vol_pos : ∀ i, 0 < volume (interior (B i))
  bdry_null : ∀ i, volume (frontier (B i)) = 0
  disjoint : ∀ (i j : Fin N) (m : Fin 2 → ℤ), (i ≠ j ∨ m ≠ 0) →
    Disjoint (B i) ((fun x => x + slabShift Lx Lz m) '' B j)

namespace SlabArrangement

variable {Lx H Lz : ℝ} {N : ℕ} (S : SlabArrangement Lx H Lz N)

/-- All bodies and their images. -/
def solid : Set E3 := ⋃ (i : Fin N) (m : Fin 2 → ℤ), (fun x => x + slabShift Lx Lz m) '' S.B i

/-- The fluid part of one cell. -/
def fluid : Set E3 := slabCell Lx H Lz \ S.solid

/-- The center of mass of a body of uniform density. -/
def center (i : Fin N) : E3 :=
  WithLp.toLp 2 fun k => (vol (S.B i))⁻¹ * ∫ x in S.B i, x k

/-- The volume fraction. -/
def phi : ℝ := (∑ i, vol (S.B i)) / (Lx * H * Lz)

/-- The inertia tensor `ρ ∫_{B_i} (|r|² I - r ⊗ r) dx` about the center of mass. -/
def inertia (ρ : ℝ) (i : Fin N) : M3 := Matrix.of fun k l =>
  ρ * ∫ x in S.B i, (if k = l then ‖x - S.center i‖ ^ 2 else 0)
    - (x - S.center i) k * (x - S.center i) l

/-- The field equals the rigid motion `W_i + Ω_i × (x - x_i)` on every body. -/
def IsRigidOn (w : E3 → E3) (W Om : Fin N → E3) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume.restrict (S.B i)), w x = W i + cross3 (Om i) (x - S.center i)

/-- The test space `V_rig(Ω_f)`: divergence-free, zero on the walls, rigid on the bodies. -/
def IsRigTest (w : E3 → E3) (G : E3 → M3) (W Om : Fin N → E3) : Prop :=
  IsSlabField Lx H Lz w G ∧ IsSolenoidal G ∧ S.IsRigidOn w W Om

/-- The gradient `γ e_x ⊗ e_y` of the shear flow. -/
def shearGrad (γ : ℝ) : M3 := γ • outer (basisVec 0) (basisVec 1)

/-- The flow `γ y e_x + ũ` satisfies the wall conditions and moves rigidly with the bodies. -/
def IsCouetteField (γ : ℝ) (ut : E3 → E3) (Gt : E3 → M3) (Vel om : Fin N → E3) : Prop :=
  IsSlabField Lx H Lz ut Gt ∧ IsSolenoidal Gt ∧
    S.IsRigidOn (fun x => (γ * x 1) • basisVec 0 + ut x) Vel om

/-- The Stokes flow of the arrangement with force- and torque-free bodies, in weak form. -/
def IsStokesReference (μ γ : ℝ) (us : E3 → E3) (Gs : E3 → M3) : Prop :=
  (∃ Vs oms, S.IsCouetteField γ us Gs Vs oms) ∧
    ∀ w G W Om, S.IsRigTest w G W Om →
      dissipB μ S.fluid (fun x => shearGrad γ + Gs x) G = 0

/-- The inertial functional `F_in` of Theorem 5 (ii): `acc` is the acceleration
`∂ₜu + (u·∇)u` of the fluid, `g` the gravity, `dV` and `dL` the rates of change of the velocities and
of the angular momenta of the bodies, `Fc` and `Tc` the collision forces and torques. -/
def inertial (ρf : ℝ) (ρp : Fin N → ℝ) (acc : E3 → E3) (g : E3) (dV dL Fc Tc : Fin N → E3)
    (w : E3 → E3) (W Om : Fin N → E3) : ℝ :=
  -(∫ x in S.fluid, ρf * ⟪acc x - g, w x⟫)
    - ∑ i, (⟪(ρp i * vol (S.B i)) • (dV i - g) - Fc i, W i⟫ + ⟪dL i - Tc i, Om i⟫)

/-- Weak form of the Navier--Stokes equations coupled to Newton's and Euler's equations of the
bodies, at one instant. -/
def IsNavierStokes (μ γ ρf : ℝ) (ρp : Fin N → ℝ) (Gt : E3 → M3) (acc : E3 → E3) (g : E3)
    (dV dL Fc Tc : Fin N → E3) : Prop :=
  ∀ w G W Om, S.IsRigTest w G W Om →
    dissipB μ S.fluid (fun x => shearGrad γ + Gt x) G =
      S.inertial ρf ρp acc g dV dL Fc Tc w W Om

end SlabArrangement

/-- A solution on the time axis, with the standing hypotheses of Law 5: rigid no-slip bodies, the
integrated balance of energy, collisions with the splitting `D_coll = dU_coll/dt + D_coll^diss`,
`D_coll^diss ≥ 0`, and stored energies that do not grow in the long-time average. `us`, `Gs` is the
Stokes flow of the arrangement at the same instant. The densities may be zero, which is the creeping flow
with `Re_p = 0`. -/
structure CouetteFlow (N : ℕ) where
  (Lx H Lz γ μ ρf grav : ℝ)
  Lx_pos : 0 < Lx
  H_pos : 0 < H
  Lz_pos : 0 < Lz
  γ_pos : 0 < γ
  μ_pos : 0 < μ
  ρf_nonneg : 0 ≤ ρf
  ρp : Fin N → ℝ
  ρp_nonneg : ∀ i, 0 ≤ ρp i
  arr : ℝ → SlabArrangement Lx H Lz N
  vol_const : ∀ t i, vol ((arr t).B i) = vol ((arr 0).B i)
  (ut us : ℝ → E3 → E3)
  (Gt Gs : ℝ → E3 → M3)
  (Vel om : ℝ → Fin N → E3)
  /-- the collision forces and torques, and the force of the top wall in the direction `x` -/
  (Fc Tc : ℝ → Fin N → E3)
  Ftop : ℝ → Fin N → ℝ
  /-- the stress power of the upper wall and the elastic and dissipative part of the collisions -/
  (Pwall Ucoll Ddiss : ℝ → ℝ)
  field : ∀ᵐ t, (arr t).IsCouetteField γ (ut t) (Gt t) (Vel t) (om t)
  stokes : ∀ᵐ t, (arr t).IsStokesReference μ γ (us t) (Gs t)
  diss_nonneg : ∀ᵐ t, 0 ≤ Ddiss t
  int_wall : ∀ T, IntervalIntegrable Pwall volume 0 T
  int_visc : ∀ T, IntervalIntegrable
    (fun t => dissip μ (arr t).fluid (fun x => SlabArrangement.shearGrad γ + Gt t x)) volume 0 T
  int_St : ∀ T, IntervalIntegrable
    (fun t => dissip μ (arr t).fluid (fun x => SlabArrangement.shearGrad γ + Gs t x)) volume 0 T
  int_diss : ∀ T, IntervalIntegrable Ddiss volume 0 T

namespace CouetteFlow

variable {N : ℕ} (F : CouetteFlow N)

/-- The volume of the cell. -/
def V : ℝ := F.Lx * F.H * F.Lz

/-- The volume fraction, constant in time. -/
def phi : ℝ := (F.arr 0).phi

/-- Viscous dissipation of the flow. -/
def visc (t : ℝ) : ℝ :=
  dissip F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gt t x)

/-- Viscous dissipation of the Stokes flow of the same arrangement. -/
def viscSt (t : ℝ) : ℝ :=
  dissip F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gs t x)

/-- Viscous dissipation of the difference `u_in = u - u_St`. -/
def viscIn (t : ℝ) : ℝ := dissip F.μ (F.arr t).fluid (fun x => F.Gt t x - F.Gs t x)

/-- Kinetic energy of the fluid and the bodies. -/
def kinetic (t : ℝ) : ℝ :=
  1 / 2 * (∫ x in (F.arr t).fluid, F.ρf * ‖(F.γ * x 1) • basisVec 0 + F.ut t x‖ ^ 2) +
    1 / 2 * ∑ i, (F.ρp i * vol ((F.arr t).B i) * ‖F.Vel t i‖ ^ 2 +
      quad ((F.arr t).inertia (F.ρp i) i) (F.om t i))

/-- Potential energy of the excess weight of the bodies. -/
def potential (t : ℝ) : ℝ :=
  ∑ i, (F.ρp i - F.ρf) * vol ((F.arr t).B i) * F.grav * (F.arr t).center i 1

/-- The work rate `D_coll = -∑ (F_i·V_i + T_i·ω_i) + U ∑ F^top_{i,x}` of the collisions. -/
def Dcoll (t : ℝ) : ℝ :=
  -(∑ i, (⟪F.Fc t i, F.Vel t i⟫ + ⟪F.Tc t i, F.om t i⟫)) + F.γ * F.H * ∑ i, F.Ftop t i

/-- At almost every instant the flow solves the Navier--Stokes equations with the rigid bodies, and `Fw` is the
force `∫_{y=H} σ_xy dx dz` of the upper wall on the fluid. Both are stated by Green's formula with all
divergence-free test flows `s y e_x + w` that move rigidly with the bodies, rest at the lower wall and have the
velocity `s H e_x` at the upper wall. For `s = 0` this is the weak form `IsNavierStokes`. The fields
`acc = ∂ₜu + (u·∇)u`, `dV`, `dL` are the accelerations of the fluid and of the bodies. The acceleration is
integrable against these test flows. -/
def HasWallForce (acc : ℝ → E3 → E3) (dV dL : ℝ → Fin N → E3) (Fw : ℝ → ℝ) : Prop :=
  ∀ᵐ t, ∀ s w G W Om, (F.arr t).IsCouetteField s w G W Om →
    IntegrableOn (fun x => ⟪acc t x, (s * x 1) • basisVec 0 + w x⟫) (F.arr t).fluid volume ∧
    dissipB F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gt t x)
        (fun x => SlabArrangement.shearGrad s + G x) =
      (F.arr t).inertial F.ρf F.ρp (acc t) (-F.grav • basisVec 1) (dV t) (dL t) (F.Fc t) (F.Tc t)
        (fun x => (s * x 1) • basisVec 0 + w x) W Om + s * F.H * Fw t

/-- The rate of change of the kinetic energy that belongs to the accelerations. -/
def kineticRate (acc : ℝ → E3 → E3) (dV dL : ℝ → Fin N → E3) (t : ℝ) : ℝ :=
  (∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x, (F.γ * x 1) • basisVec 0 + F.ut t x⟫) +
    ∑ i, (F.ρp i * vol ((F.arr t).B i) * ⟪dV t i, F.Vel t i⟫ + ⟪dL t i, F.om t i⟫)

/-- The hypotheses of Section 2.6 on a solution and its energies: the equations of motion with the force of the
upper wall, the stress power of this wall, the storage terms with the rates given by Reynolds' transport theorem
and the rigid motion, the splitting of the collision work into an elastic and a dissipative part, and stored
energies that do not contribute to long-time averages. -/
structure HasStorage (acc : ℝ → E3 → E3) (dV dL : ℝ → Fin N → E3) (Fw : ℝ → ℝ) : Prop where
  motion : F.HasWallForce acc dV dL Fw
  wall : ∀ᵐ t, F.Pwall t = F.γ * F.H * (Fw t + ∑ i, F.Ftop t i)
  transport : ∀ T, 0 ≤ T → F.kinetic T - F.kinetic 0 = ∫ t in (0 : ℝ)..T, F.kineticRate acc dV dL t
  /-- the centers of mass move with the bodies -/
  centers : ∀ i T, 0 ≤ T → (F.arr T).center i 1 - (F.arr 0).center i 1 = ∫ t in (0 : ℝ)..T, F.Vel t i 1
  int_vel : ∀ i T, IntervalIntegrable (fun t => F.Vel t i 1) volume 0 T
  int_coll : ∀ T, IntervalIntegrable F.Dcoll volume 0 T
  collisions : ∀ T, 0 ≤ T →
    ∫ t in (0 : ℝ)..T, F.Dcoll t = F.Ucoll T - F.Ucoll 0 + ∫ t in (0 : ℝ)..T, F.Ddiss t
  storage : Tendsto (fun T => T⁻¹ * ((F.kinetic T + F.potential T + F.Ucoll T) -
    (F.kinetic 0 + F.potential 0 + F.Ucoll 0))) atTop (𝓝 0)
  storage_coll : Tendsto (fun T => T⁻¹ * (F.Ucoll T - F.Ucoll 0)) atTop (𝓝 0)
  /-- the kinetic energy of the fluid is finite at every time -/
  finite_kinetic : ∀ t i, MemLp (fun x => F.ut t x i) 2 (volume.restrict (F.arr t).fluid)

/-- The integrated balance of mechanical energy, the splitting of the collision work, and stored
energies that do not contribute to long-time averages. -/
structure HasEnergyBalance : Prop where
  balance : ∀ T, 0 ≤ T →
    (F.kinetic T + F.potential T + F.Ucoll T) - (F.kinetic 0 + F.potential 0 + F.Ucoll 0) =
      ∫ t in (0 : ℝ)..T, (F.Pwall t - F.visc t - F.Ddiss t)
  int_coll : ∀ T, IntervalIntegrable F.Dcoll volume 0 T
  collisions : ∀ T, 0 ≤ T →
    ∫ t in (0 : ℝ)..T, F.Dcoll t = F.Ucoll T - F.Ucoll 0 + ∫ t in (0 : ℝ)..T, F.Ddiss t
  storage : Tendsto (fun T => T⁻¹ * ((F.kinetic T + F.potential T + F.Ucoll T) -
    (F.kinetic 0 + F.potential 0 + F.Ucoll 0))) atTop (𝓝 0)
  storage_coll : Tendsto (fun T => T⁻¹ * (F.Ucoll T - F.Ucoll 0)) atTop (𝓝 0)
  /-- the kinetic energy of the fluid is finite at every time -/
  finite_kinetic : ∀ t i, MemLp (fun x => F.ut t x i) 2 (volume.restrict (F.arr t).fluid)

/-- `μ` with subscript: a power per cell divided by `γ² V`. -/
def toViscosity (P : ℝ) : ℝ := P / (F.γ ^ 2 * F.V)

end CouetteFlow

end SuspensionViscosity

end

/-!
# Objects that belong to single statements
-/

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The arrangement of one sphere of radius `a` in the cell of side `l` with its center at `c`. -/
def IsMidplane {l : ℝ} (S : SlabArrangement l l l 1) (a : ℝ) (c : E3) : Prop :=
  c 1 = l / 2 ∧ S.B 0 = Metric.closedBall c a

variable {l a : ℝ} {c : E3}

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The convective term relative to the center of the sphere. -/
def midConvect (γ l : ℝ) (c : E3) (ut : E3 → E3) (Gt : E3 → M3) (r : E3) : E3 :=
  mulV (SlabArrangement.shearGrad γ + Gt (c + r))
    ((γ * (c + r) 1) • basisVec 0 + ut (c + r) - (γ * l / 2) • basisVec 0)

section

open scoped Pointwise

end

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- `N` rigid bodies of arbitrary shape in a periodic cell; all images are pairwise disjoint. -/
structure BodyCell (N : ℕ) where
  b : Module.Basis (Fin 3) ℝ E3
  B : Fin N → Set E3
  compact : ∀ i, IsCompact (B i)
  vol_pos : ∀ i, 0 < volume (interior (B i))
  bdry_null : ∀ i, volume (frontier (B i)) = 0
  disjoint : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
    Disjoint (B i) ((fun x => x + latticeVec b m) '' B j)

namespace BodyCell

variable {N : ℕ} (S : BodyCell N)

/-- Volume of the cell. -/
def V : ℝ := vol (cell S.b)

/-- All bodies and their images. -/
def solid : Set E3 := ⋃ (i : Fin N) (m : Fin 3 → ℤ), (fun x => x + latticeVec S.b m) '' S.B i

/-- The fluid part of one cell. -/
def fluid : Set E3 := cell S.b \ S.solid

/-- The volume fraction. -/
def phi : ℝ := (∑ i, vol (S.B i)) / S.V

/-- The center of mass of a body of uniform density. -/
def center (i : Fin N) : E3 := WithLp.toLp 2 fun k => (vol (S.B i))⁻¹ * ∫ x in S.B i, x k

/-- The inertia tensor about the center of mass. -/
def inertia (ρ : ℝ) (i : Fin N) : M3 := Matrix.of fun k l =>
  ρ * ∫ x in S.B i, (if k = l then ‖x - S.center i‖ ^ 2 else 0)
    - (x - S.center i) k * (x - S.center i) l

/-- The field equals `W_i + A_i (x - x_i)` on every body. -/
def IsAffineOn (w : E3 → E3) (W : Fin N → E3) (A : Fin N → M3) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume.restrict (S.B i)), w x = W i + mulV (A i) (x - S.center i)

/-- The flow `L x + ũ` moves rigidly with the bodies. -/
def IsShearField (L : M3) (ut : E3 → E3) (Gt : E3 → M3) (Vel om : Fin N → E3) : Prop :=
  IsH1Per S.b ut Gt ∧ IsSolenoidal Gt ∧
    ∀ i, ∀ᵐ x ∂(volume.restrict (S.B i)), mulV L x + ut x = Vel i + cross3 (om i) (x - S.center i)

/-- The periodic test space `V_rig^per`. -/
def IsRigTest (w : E3 → E3) (G : E3 → M3) (W Om : Fin N → E3) : Prop :=
  IsH1Per S.b w G ∧ IsSolenoidal G ∧
    ∀ i, ∀ᵐ x ∂(volume.restrict (S.B i)), w x = W i + cross3 (Om i) (x - S.center i)

/-- Weak form of the momentum equation of the fluid with acceleration `acc`; `F i` is the force and `M i`
the first moment of the traction on body `i`. -/
def IsFlow (μ ρf : ℝ) (GU : E3 → M3) (acc : E3 → E3) (F : Fin N → E3) (M : Fin N → M3) : Prop :=
  ∀ w G W A, IsH1Per S.b w G → IsSolenoidal G → S.IsAffineOn w W A →
    -dissipB μ S.fluid GU G =
      (∫ x in S.fluid, ρf * ⟪acc x, w x⟫) + ∑ i, (⟪F i, W i⟫ + frob (M i) (A i))

end BodyCell

/-- Contacts between bodies at one instant: contact `e` joins body `src e` to the image of `tgt e` shifted by
the lattice vector `m e`. `f e` is the force of the image on the source, `ri`, `rj` are the contact points
relative to the two centers of mass, and `roll e` is a couple on the source, `-roll e` on the target. -/
structure ContactSet {N : ℕ} (S : BodyCell N) (ι : Type*) [Fintype ι] where
  (src tgt : ι → Fin N)
  m : ι → Fin 3 → ℤ
  (f ri rj roll : ι → E3)
  compatible : ∀ e, ri e - rj e =
    S.center (tgt e) + latticeVec S.b (m e) - S.center (src e)

namespace ContactSet

variable {N : ℕ} {S : BodyCell N} {ι : Type*} [Fintype ι] (K : ContactSet S ι)

/-- The branch vector `ℓ_e` between the centers of mass. -/
def branch (e : ι) : E3 := S.center (K.tgt e) + latticeVec S.b (K.m e) - S.center (K.src e)

/-- Collision force on body `i`. -/
def force (i : Fin N) : E3 :=
  ∑ e, ((if K.src e = i then K.f e else 0) - (if K.tgt e = i then K.f e else 0))

/-- Collision torque on body `i` about its center of mass. -/
def torque (i : Fin N) : E3 :=
  ∑ e, ((if K.src e = i then cross3 (K.ri e) (K.f e) + K.roll e else 0)
    - (if K.tgt e = i then cross3 (K.rj e) (K.f e) + K.roll e else 0))

/-- The work rate `D_coll^LE = -∑ (F_i·V_i + T_i·ω_i) + ∑ f_e · L m_e`. -/
def workRate (L : M3) (Vel om : Fin N → E3) : ℝ :=
  -(∑ i, (⟪K.force i, Vel i⟫ + ⟪K.torque i, om i⟫)) + ∑ e, ⟪K.f e, mulV L (latticeVec S.b (K.m e))⟫

/-- The collision stress `V⁻¹ ∑ f_{e,x} ℓ_{e,y}` of Irving and Kirkwood. -/
def stressIK : ℝ := (S.V)⁻¹ * ∑ e, K.f e 0 * K.branch e 1

end ContactSet

/-- A solution in a sheared periodic cell on the time axis. `dut` is the material derivative
`∂ₜũ + (u·∇)ũ`, `dVt` the rate of change of `Ṽ_i = V_i - L x_i`, `dL` that of the angular momentum. Since
`L² = 0`, the acceleration of the fluid is `dut + L ũ` and that of a body `dVt + L Ṽ`. The densities may be
zero, which is the creeping flow with `Re_p = 0`. -/
structure ShearedCellFlow (N : ℕ) (ι : Type*) [Fintype ι] where
  (γ μ ρf : ℝ)
  γ_pos : 0 < γ
  μ_pos : 0 < μ
  ρf_nonneg : 0 ≤ ρf
  ρp : Fin N → ℝ
  ρp_nonneg : ∀ i, 0 ≤ ρp i
  geo : ℝ → BodyCell N
  V₀ : ℝ
  vol_cell : ∀ t, (geo t).V = V₀
  vol_const : ∀ t i, vol ((geo t).B i) = vol ((geo 0).B i)
  (ut us : ℝ → E3 → E3)
  (Gt Gs : ℝ → E3 → M3)
  (Vel om dVt dL Fh : ℝ → Fin N → E3)
  Mh : ℝ → Fin N → M3
  dut : ℝ → E3 → E3
  contacts : ∀ t, ContactSet (geo t) ι
  (Ucoll Ddiss : ℝ → ℝ)
  field : ∀ᵐ t, (geo t).IsShearField (γ • outer (basisVec 0) (basisVec 1)) (ut t) (Gt t) (Vel t) (om t)
  dut_int : ∀ᵐ t, ∀ w G, IsH1Per (geo t).b w G → IntegrableOn (fun x => ⟪dut t x, w x⟫) (geo t).fluid volume
  momentum : ∀ᵐ t, (geo t).IsFlow μ ρf (fun x => γ • outer (basisVec 0) (basisVec 1) + Gt t x)
    (fun x => dut t x + mulV (γ • outer (basisVec 0) (basisVec 1)) (ut t x)) (Fh t) (Mh t)
  newton : ∀ᵐ t, ∀ i, (ρp i * vol ((geo t).B i)) • (dVt t i + mulV (γ • outer (basisVec 0) (basisVec 1))
      (Vel t i - mulV (γ • outer (basisVec 0) (basisVec 1)) ((geo t).center i))) =
    Fh t i + (contacts t).force i
  euler : ∀ᵐ t, ∀ i, dL t i = axialVec (Mh t i) + (contacts t).torque i
  passive : ∀ᵐ t, 0 ≤ Ddiss t
  /-- the force- and torque-free Stokes flow of the same arrangement -/
  stokes : ∀ᵐ t, (∃ Vs oms, (geo t).IsShearField (γ • outer (basisVec 0) (basisVec 1)) (us t) (Gs t) Vs oms) ∧
    ∀ w G W Om, (geo t).IsRigTest w G W Om →
      dissipB μ (geo t).fluid (fun x => γ • outer (basisVec 0) (basisVec 1) + Gs t x) G = 0

namespace ShearedCellFlow

variable {N : ℕ} {ι : Type*} [Fintype ι] (F : ShearedCellFlow N ι)

/-- The imposed velocity gradient. -/
def L : M3 := F.γ • outer (basisVec 0) (basisVec 1)

/-- `Ṽ_i = V_i - L x_i`. -/
def Vt (t : ℝ) (i : Fin N) : E3 := F.Vel t i - mulV F.L ((F.geo t).center i)

/-- Kinetic energy of the fluctuations. -/
def kinetic (t : ℝ) : ℝ :=
  1 / 2 * (∫ x in (F.geo t).fluid, F.ρf * ‖F.ut t x‖ ^ 2) +
    1 / 2 * ∑ i, (F.ρp i * vol ((F.geo t).B i) * ‖F.Vt t i‖ ^ 2 +
      quad ((F.geo t).inertia (F.ρp i) i) (F.om t i))

/-- `∑ (I_i ω_i)_z`. -/
def spin (t : ℝ) : ℝ := ∑ i, mulV ((F.geo t).inertia (F.ρp i) i) (F.om t i) 2

/-- Viscous dissipation. -/
def visc (t : ℝ) : ℝ := dissip F.μ (F.geo t).fluid (fun x => F.L + F.Gt t x)

/-- Viscous dissipation of the Stokes flow of the same arrangement. -/
def viscSt (t : ℝ) : ℝ := dissip F.μ (F.geo t).fluid (fun x => F.L + F.Gs t x)

/-- Viscous dissipation of the difference. -/
def viscIn (t : ℝ) : ℝ := dissip F.μ (F.geo t).fluid (fun x => F.Gt t x - F.Gs t x)

/-- The total shear stress: viscous part, symmetric particle stresslet, collisions, minus the Reynolds
stress of the fluctuations. -/
def stressTot (t : ℝ) : ℝ :=
  (F.V₀)⁻¹ * (∫ x in (F.geo t).fluid, 2 * F.μ * symPart (F.L + F.Gt t x) 0 1)
    + 1 / (2 * F.V₀) * (∑ i, (F.Mh t i 0 1 + F.Mh t i 1 0))
    + ((F.contacts t).stressIK + 1 / (2 * F.V₀) * ∑ i, (F.contacts t).torque i 2)
    - (F.V₀)⁻¹ * ((∫ x in (F.geo t).fluid, F.ρf * (F.ut t x 0 * F.ut t x 1)) +
        ∑ i, F.ρp i * vol ((F.geo t).B i) * (F.Vt t i 0 * F.Vt t i 1))

/-- The storage terms are absolutely continuous with the rates given by Reynolds' transport theorem and the
rigid motion, the collision work splits into an elastic and a dissipative part, and all rates are
integrable on bounded intervals. -/
structure HasStorage : Prop where
  transport : ∀ T, F.kinetic T - F.kinetic 0 = ∫ t in (0 : ℝ)..T,
    ((∫ x in (F.geo t).fluid, F.ρf * ⟪F.dut t x, F.ut t x⟫) +
      ∑ i, (F.ρp i * vol ((F.geo t).B i) * ⟪F.dVt t i, F.Vt t i⟫ + ⟪F.dL t i, F.om t i⟫))
  angular : ∀ T, F.spin T - F.spin 0 = ∫ t in (0 : ℝ)..T, ∑ i, F.dL t i 2
  collisions : ∀ T, F.Ucoll T - F.Ucoll 0 =
    ∫ t in (0 : ℝ)..T, ((F.contacts t).workRate F.L (F.Vel t) (F.om t) - F.Ddiss t)
  int_dL : ∀ T, IntervalIntegrable (fun t => ∑ i, F.dL t i 2) volume 0 T
  int_coll : ∀ T, IntervalIntegrable
    (fun t => (F.contacts t).workRate F.L (F.Vel t) (F.om t)) volume 0 T
  int_diss : ∀ T, IntervalIntegrable F.Ddiss volume 0 T
  int_visc : ∀ T, IntervalIntegrable F.visc volume 0 T
  int_St : ∀ T, IntervalIntegrable F.viscSt volume 0 T
  int_stress : ∀ T, IntervalIntegrable F.stressTot volume 0 T
  /-- the kinetic energy of the fluid is finite at every time -/
  finite_kinetic : ∀ t i, MemLp (fun x => F.ut t x i) 2 (volume.restrict (F.geo t).fluid)

end ShearedCellFlow

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace CouetteFlow

variable {N : ℕ} (F : CouetteFlow N)

/-- The particle Reynolds number `ρ_f γ a² / μ₀`. -/
def Rep (a : ℝ) : ℝ := F.ρf * F.γ * a ^ 2 / F.μ

/-- The convective term `(u_rel·∇)u_rel` of the velocity `u_rel(r,t) = u(x_i(t)+r,t) - V_i(t)`
relative to the center of sphere `i`. -/
def relConvect (t : ℝ) (i : Fin N) (r : E3) : E3 :=
  mulV (SlabArrangement.shearGrad F.γ + F.Gt t ((F.arr t).center i + r))
    ((F.γ * ((F.arr t).center i + r) 1) • basisVec 0 + F.ut t ((F.arr t).center i + r) - F.Vel t i)

/-- The rate of change `∂ₜ u_rel` at a fixed point `r` of the frame that moves with sphere `i`. By the
chain rule it is `∂ₜu + (u·∇)u - dV_i/dt - (u_rel·∇)u_rel`. -/
def relUnsteady (acc : ℝ → E3 → E3) (dV : ℝ → Fin N → E3) (t : ℝ) (i : Fin N) (r : E3) : E3 :=
  acc t ((F.arr t).center i + r) - dV t i - F.relConvect t i r

/-- At almost every instant the flow solves the Navier--Stokes equations with the rigid bodies. The
fields `acc = ∂ₜu + (u·∇)u`, `dV`, `dL` are the accelerations of the fluid and of the bodies. The
acceleration is integrable against all test fields. -/
def SolvesNavierStokes (acc : ℝ → E3 → E3) (dV dL : ℝ → Fin N → E3) : Prop :=
  ∀ᵐ t, (∀ i, LocallyIntegrable (fun x => acc t x i) volume) ∧
    (∀ (m : Fin 2 → ℤ) x, acc t (x + slabShift F.Lx F.Lz m) = acc t x) ∧
    (∀ w G W Om, (F.arr t).IsRigTest w G W Om →
      IntegrableOn (fun x => ⟪acc t x, w x⟫) (F.arr t).fluid volume) ∧
    (F.arr t).IsNavierStokes F.μ F.γ F.ρf F.ρp (F.Gt t) (acc t) (-F.grav • basisVec 1)
      (dV t) (dL t) (F.Fc t) (F.Tc t)

/-- The bodies are spheres of radius `a`, and the shells up to radius `L a` around them are disjoint
from each other, from all other spheres and from the walls. -/
def HasShells (a L : ℝ) : Prop :=
  ∀ t, (∀ i, (F.arr t).B i = Metric.closedBall ((F.arr t).center i) a) ∧
    (∀ i, L * a ≤ (F.arr t).center i 1 ∧ (F.arr t).center i 1 + L * a ≤ F.H) ∧
    ∀ (i j : Fin N) (m : Fin 2 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * a) ≤ ‖(F.arr t).center j + slabShift F.Lx F.Lz m - (F.arr t).center i‖

/-- In the shell around every sphere, and at almost every instant, the relative convective force
differs from that of the isolated sphere by at most `η γ² a^{7/2}` in the dual norm, and the
unsteady term is at most as large. -/
def IsNearIsolated (acc : ℝ → E3 → E3) (dV : ℝ → Fin N → E3) (a L η : ℝ) : Prop :=
  ∀ᵐ t, ∀ i,
    DualNormLe (shell a L)
      (fun r => F.relConvect t i r - convect (uIso F.γ a) (uIso F.γ a) r)
      (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧
    DualNormLe (shell a L) (F.relUnsteady acc dV t i) (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ)))

end CouetteFlow

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The geometry and the forces at one phase of the cell. `comp Q` names the component of the admissible set
in which `Q` lies and `massC k` is the mass of the density in that component. -/
structure PhaseSlice (N : ℕ) (κ : Type*) [Fintype κ] where
  Lb : Fin 3 → ℝ
  Lb_pos : ∀ k, 0 < Lb k
  Fi : M3
  kT : ℝ
  kT_pos : 0 < kT
  V : ℝ
  V_pos : 0 < V
  /-- `|Ê|²` for the strain rate divided by `γ` -/
  e2 : ℝ
  e2_pos : 0 < e2
  dom : Set (Cfg N)
  dom_meas : MeasurableSet dom
  dom_sub : dom ⊆ boxQ N Lb
  bd : Measure (Cfg N)
  bd_finite : IsFiniteMeasure bd
  bd_sub : bd (closure dom)ᶜ = 0
  comp : Cfg N → κ
  comp_meas : ∀ k, MeasurableSet {Q | comp Q = k}
  massC : κ → ℝ
  massC_pos : ∀ k, 0 < massC k
  massC_sum : ∑ k, massC k = 1
  vol_comp : ∀ k, 0 < volume (dom ∩ {Q | comp Q = k})
  (U Udot vH : Cfg N → ℝ)
  cH : Cfg N → Cfg N
  Mob : Cfg N → Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ
  U_smooth : ContDiff ℝ 1 U
  U_per : IsBoxPer Lb U
  Udot_cont : Continuous Udot
  Udot_per : IsBoxPer Lb Udot
  cH_cont : Continuous cH
  cH_per : IsBoxPer Lb cH
  Mob_cont : Continuous Mob
  Mob_per : IsBoxPer Lb Mob
  Mob_psd : ∀ Q, (Mob Q).PosSemidef
  Mob_pos : ∀ Q ∈ dom, (Mob Q).PosDef
  vH_int : Integrable vH bd

namespace PhaseSlice

variable {N : ℕ} {κ : Type*} [Fintype κ] (S : PhaseSlice N κ)

/-- The part of the admissible set in the component `k`. -/
def domC (k : κ) : Set (Cfg N) := S.dom ∩ {Q | S.comp Q = k}

/-- `Z_k = ∫ e^{-U/(k_BT)}` over the component `k`. -/
def Zc (k : κ) : ℝ := ∫ Q in S.domC k, Real.exp (-S.U Q / S.kT)

/-- The equilibrium density with mass `m_k` in the component `k`. -/
def PsiEq (Q : Cfg N) : ℝ := S.massC (S.comp Q) / S.Zc (S.comp Q) * Real.exp (-S.U Q / S.kT)

/-- The gradient of a test function, taken component by component. -/
def testGrad (f : κ → Cfg N → ℝ) (Q : Cfg N) : Cfg N := gradX S.Fi (f (S.comp Q)) Q

/-- Mean value of a function over its component in equilibrium. -/
def meanC (f : κ → Cfg N → ℝ) (k : κ) : ℝ := (S.massC k)⁻¹ * ∫ Q in S.domC k, S.PsiEq Q * f k Q

/-- The weak shear functional `L_sh(ψ)`, with centering on every component. -/
def shearFun (f : κ → Cfg N → ℝ) : ℝ :=
  (S.V)⁻¹ * (∫ Q in S.dom, S.PsiEq Q * ⟪S.cH Q, S.testGrad f Q⟫)
    + (S.V * S.kT)⁻¹ * (∫ Q in S.dom, S.PsiEq Q * (f (S.comp Q) Q - S.meanC f (S.comp Q)) * S.Udot Q)
    + (S.V)⁻¹ * ∫ Q, S.PsiEq Q * (f (S.comp Q) Q - S.meanC f (S.comp Q)) * S.vH Q ∂S.bd

/-- `‖ψ‖_M² = V⁻¹ ∫ Ψ_eq ∇ψ · M ∇ψ`. -/
def energyM (f : κ → Cfg N → ℝ) : ℝ :=
  (S.V)⁻¹ * ∫ Q in S.dom, S.PsiEq Q * ⟪S.testGrad f Q, mulC (S.Mob Q) (S.testGrad f Q)⟫

/-- Test functions: one smooth periodic function for every component. -/
def IsTestFamily (f : κ → Cfg N → ℝ) : Prop := ∀ k, ContDiff ℝ ∞ (f k) ∧ IsBoxPer S.Lb (f k)

/-- `Ż_k/γ` by Reynolds' transport theorem, and the reversible power `-(k_BT) ∑ m_k Ż_k/Z_k` divided by
`γ`. -/
def ZdotC (k : κ) : ℝ :=
  -(S.kT)⁻¹ * (∫ Q in S.domC k, Real.exp (-S.U Q / S.kT) * S.Udot Q)
    - ∫ Q in {Q | S.comp Q = k}, Real.exp (-S.U Q / S.kT) * S.vH Q ∂S.bd

/-- The reversible part of the stress power, divided by `γ`. -/
def reversible : ℝ := -S.kT * ∑ k, S.massC k * (S.ZdotC k / S.Zc k)

/-- `∂ₜΨ_eq/γ` at fixed comoving position: the density of the changing equilibrium. -/
def eqDot (Q : Cfg N) : ℝ :=
  -S.PsiEq Q * (S.Udot Q / S.kT + S.ZdotC (S.comp Q) / S.Zc (S.comp Q))

/-- A family of densities at this phase for shear rates `gd n → 0`: `Psi n` is the density and `dtPsi n`
its time derivative at fixed comoving position. The Smoluchowski equation holds weakly, also with test
functions that are constant on components. -/
structure WeakShearFamily (gd : ℕ → ℝ) (Psi dtPsi : ℕ → Cfg N → ℝ) : Prop where
  gd_pos : ∀ n, 0 < gd n
  gd_zero : Tendsto gd atTop (𝓝 0)
  smooth : ∀ n, ContDiff ℝ 1 (Psi n)
  per : ∀ n, IsBoxPer S.Lb (Psi n)
  pos : ∀ n Q, 0 < Psi n Q
  dt_cont : ∀ n, Continuous (dtPsi n)
  dt_per : ∀ n, IsBoxPer S.Lb (dtPsi n)
  mass : ∀ n k, ∫ Q in S.domC k, Psi n Q = S.massC k
  weak : ∀ n f, S.IsTestFamily f →
    ∫ Q in S.dom, dtPsi n Q * f (S.comp Q) Q =
      (∫ Q in S.dom, ⟪Psi n Q • (gd n • S.cH Q - mulC (S.Mob Q)
          (gradX S.Fi (fun Q' => S.kT * Real.log (Psi n Q') + S.U Q') Q)), S.testGrad f Q⟫)
        + ∫ Q, Psi n Q * (gd n * S.vH Q) * f (S.comp Q) Q ∂S.bd

/-- `∇ r_γ/γ` for `r_γ = Ψ/Ψ_eq`, taken inside the components. -/
def ratioGrad (gd : ℝ) (Psi : Cfg N → ℝ) (Q : Cfg N) : Cfg N :=
  gd⁻¹ • gradX S.Fi (fun Q' => Psi Q' * (S.Zc (S.comp Q) / S.massC (S.comp Q)) *
    Real.exp (S.U Q' / S.kT)) Q

/-- Thermal stress power at this phase for one density, by the constitutive law. -/
def power (gd : ℝ) (Psi : Cfg N → ℝ) : ℝ :=
  (∫ Q in S.dom, Psi Q * (gd * S.Udot Q)) + S.kT * (∫ Q, Psi Q * (gd * S.vH Q) ∂S.bd)
    + ∫ Q in S.dom, Psi Q * ⟪gd • S.cH Q, gradX S.Fi (fun Q' => S.kT * Real.log (Psi Q') + S.U Q') Q⟫

/-- Entropy production at this phase for one density. -/
def production (Psi : Cfg N → ℝ) : ℝ :=
  ∫ Q in S.dom, Psi Q * ⟪gradX S.Fi (fun Q' => S.kT * Real.log (Psi Q') + S.U Q') Q,
    mulC (S.Mob Q) (gradX S.Fi (fun Q' => S.kT * Real.log (Psi Q') + S.U Q') Q)⟫

end PhaseSlice

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix

/-- The space `𝕊₀³` of traceless symmetric matrices. -/
def TracelessSym : Submodule ℝ M3 where
  carrier := {A | Aᵀ = A ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    exact ⟨by rw [Matrix.transpose_add, hA, hB], by rw [Matrix.trace_add, hA', hB', add_zero]⟩
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  smul_mem' := by
    rintro r A ⟨hA, hA'⟩
    exact ⟨by rw [Matrix.transpose_smul, hA], by rw [Matrix.trace_smul, hA', smul_zero]⟩

/-- An effective viscosity tensor with its five principal viscosities: `B k` is a basis of `𝕊₀³` that is
orthonormal for the Frobenius product, and `E : C E = 2 ∑ mu k (E : B k)²`. -/
structure PrincipalViscosities (C : M3 → ℝ) (mu : Fin 5 → ℝ) where
  B : Fin 5 → M3
  mem : ∀ k, B k ∈ TracelessSym
  orth : ∀ k l, frob (B k) (B l) = if k = l then 1 else 0
  complete : ∀ E ∈ TracelessSym, E = ∑ k, frob E (B k) • B k
  form : ∀ E ∈ TracelessSym, C E = 2 * ∑ k, mu k * frob E (B k) ^ 2

/-- A probability measure on the orthogonal matrices that is invariant under multiplication by rotations
from both sides, such as the Haar measure of `SO(3)`. -/
structure IsRotationInvariant (nu : Measure M3) : Prop where
  prob : IsProbabilityMeasure nu
  orth : ∀ᵐ R ∂nu, Rᵀ * R = 1
  inv : ∀ R₀ : M3, R₀ᵀ * R₀ = 1 → R₀.det = 1 → Measure.map (fun R => R₀ * R) nu = nu
  inv_right : ∀ R₀ : M3, R₀ᵀ * R₀ = 1 → R₀.det = 1 → Measure.map (fun R => R * R₀) nu = nu

/-- The published trace bound of Milton and Kohn for the principal viscosities `mu` of a mixture, stated
with the smaller viscosity `m` and the bound `h` of Hashin and Shtrikman. -/
def MiltonKohnBound (mu : Fin 5 → ℝ) (m h : ℝ) : Prop :=
  (∀ k, m < mu k) ∧ ∑ k, (mu k - m)⁻¹ ≤ 5 / (h - m)

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- A steady co-moving flow with fluid density `ρ`: a Couette field with the velocity `(γ l/2) e_x` of the
sphere, odd about the center in the moving frame, that solves the Navier--Stokes equations with
`∂ₜu_rel = 0`, so that the acceleration is `(u_rel·∇)u_rel`, without gravity, collisions, or changes of
the velocity and the spin of the sphere. -/
structure IsSteadyMidplaneFlow {l : ℝ} (S : SlabArrangement l l l 1) (c : E3) (μ γ ρ : ℝ)
    (ut : E3 → E3) (Gt : E3 → M3) (om : E3) : Prop where
  field : S.IsCouetteField γ ut Gt (fun _ => (γ * l / 2) • basisVec 0) (fun _ => om)
  odd : ∀ᵐ r, ut (c - r) = -ut (c + r)
  navier : S.IsNavierStokes μ γ ρ (fun _ => ρ) Gt
    (fun x => mulV (SlabArrangement.shearGrad γ + Gt x)
      ((γ * x 1) • basisVec 0 + ut x - (γ * l / 2) • basisVec 0)) 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace ShearedCellFlow

variable {N : ℕ} {ι : Type*} [Fintype ι] (F : ShearedCellFlow N ι)

/-- The particle Reynolds number `ρ_f γ a² / μ₀`. -/
def Rep (a : ℝ) : ℝ := F.ρf * F.γ * a ^ 2 / F.μ

/-- The acceleration of the fluid, `∂ₜũ + (u·∇)ũ + L ũ`. -/
def acc (t : ℝ) (x : E3) : E3 := F.dut t x + mulV F.L (F.ut t x)

/-- The convective term `(u_rel·∇)u_rel` of the velocity relative to the center of sphere `i`. -/
def relConvect (t : ℝ) (i : Fin N) (r : E3) : E3 :=
  mulV (F.L + F.Gt t ((F.geo t).center i + r))
    (mulV F.L ((F.geo t).center i + r) + F.ut t ((F.geo t).center i + r) - F.Vel t i)

/-- The rate of change of the relative velocity at a fixed point of the frame that moves with sphere `i`,
by the chain rule. The acceleration of the sphere is `dṼ_i/dt + L Ṽ_i`. -/
def relUnsteady (t : ℝ) (i : Fin N) (r : E3) : E3 :=
  F.acc t ((F.geo t).center i + r) - (F.dVt t i + mulV F.L (F.Vt t i)) - F.relConvect t i r

/-- The bodies are spheres of radius `a` whose shells up to the radius `L a` are disjoint, also for all
images. -/
def HasShells (a L : ℝ) : Prop :=
  ∀ t, (∀ i, (F.geo t).B i = Metric.closedBall ((F.geo t).center i) a) ∧
    ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * a) ≤ ‖(F.geo t).center j + latticeVec (F.geo t).b m - (F.geo t).center i‖

/-- The material derivative is periodic and locally integrable at almost every instant. -/
def IsPeriodicSolution : Prop :=
  ∀ᵐ t, (∀ i, LocallyIntegrable (fun x => F.dut t x i) volume) ∧ IsPer (F.geo t).b (F.dut t)

/-- In the shell around every sphere, at almost every instant, the relative convective force differs from that of
the isolated sphere by at most `η γ² a^{7/2}` in the dual norm, and the unsteady term is at most as large. -/
def IsNearIsolated (a L η : ℝ) : Prop :=
  ∀ᵐ t, ∀ i,
    DualNormLe (shell a L) (fun r => F.relConvect t i r - convect (uIso F.γ a) (uIso F.γ a) r)
      (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧
    DualNormLe (shell a L) (F.relUnsteady t i) (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ)))

end ShearedCellFlow

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace SphereCell

/-- The force- and torque-free Stokes flow of the arrangement with the mean strain rate `E`. -/
def IsFreeFlow {N : ℕ} (S : SphereCell N) (μ : ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3) : Prop :=
  ∃ (Vel om : Fin N → E3) (M : Fin N → M3), S.IsNoSlipField E ut Gt Vel om ∧
    S.IsStokesFlow μ (fun x => E + Gt x) (fun _ => 0) M ∧ ∀ i, axialVec (M i) = 0

end SphereCell

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The scaled pair flux `J = Pe L̂ r g - 2 (∇g + g ∇ũ)` without hydrodynamic interactions. -/
def pairFlux (Pe : ℝ) (Lh : M3) (g ut : E3 → ℝ) (r : E3) : E3 :=
  (Pe * g r) • mulV Lh r - (2 : ℝ) • (gradient g r + g r • gradient ut r)

/-- A stationary pair distribution for a soft radial potential `ũ(r) = v(|r|)`: a positive solution of
`∇·J = 0` that tends to 1, with finite entropy production, bounded by `gmax`, and with boundary terms on
large spheres that vanish in the limit. -/
structure IsPairState (Pe : ℝ) (Lh : M3) (v dv : ℝ → ℝ) (g : E3 → ℝ) (gmax : ℝ) : Prop where
  Lh_trace : Lh.trace = 0
  potential_smooth : ContDiff ℝ 1 fun r : E3 => v ‖r‖
  potential_deriv : ∀ s > 0, HasDerivAt v (dv s) s
  smooth : ContDiff ℝ 1 g
  flux_smooth : ContDiff ℝ 1 (pairFlux Pe Lh g fun r => v ‖r‖)
  pos : ∀ r, 0 < g r
  le_max : ∀ r, g r ≤ gmax
  tendsto_one : Tendsto g (cocompact E3) (𝓝 1)
  stationary : ∀ r, (∑ i, fderiv ℝ (pairFlux Pe Lh g fun r => v ‖r‖) r (basisVec i) i) = 0
  sq_int : IntegrableOn (fun s => s ^ 2 * dv s ^ 2) (Ioi 0) volume
  cube_int : IntegrableOn (fun s => s ^ 3 * dv s) (Ioi 0) volume
  finite_entropy : Integrable (fun r => g r *
    ‖gradient (fun r' => Real.log (g r') + v ‖r'‖) r‖ ^ 2) volume
  boundary_entropy : Tendsto (fun R => sphereInt 0 R fun x =>
    ⟪(Real.log (g x) + v ‖x‖) • pairFlux Pe Lh g (fun r => v ‖r‖) x - (g x * Pe) • mulV Lh x,
      R⁻¹ • x⟫) atTop (𝓝 0)
  boundary_energy : Tendsto (fun R => sphereInt 0 R fun x =>
    ⟪v ‖x‖ • pairFlux Pe Lh g (fun r => v ‖r‖) x, R⁻¹ • x⟫) atTop (𝓝 0)

/-- `Δμ_therm/(μ₀ φ²) = 27/(16π |Ê|² Pe²) ∫ g |∇(ln g + ũ)|² dr` for a dilute pair. -/
def pairExcess (Pe : ℝ) (Lh : M3) (v : ℝ → ℝ) (g : E3 → ℝ) : ℝ :=
  27 / (16 * Real.pi * frob (symPart Lh) (symPart Lh) * Pe ^ 2) *
    ∫ r, g r * ‖gradient (fun r' => Real.log (g r') + v ‖r'‖) r‖ ^ 2

/-- Test potentials outside the contact sphere `|r| = d`: continuously differentiable near the closed
exterior and decaying like `1/r`, with gradient like `1/r²`. -/
def IsExteriorPotential (d : ℝ) (ψ : E3 → ℝ) : Prop :=
  (∃ U : Set E3, IsOpen U ∧ {r | d ≤ ‖r‖} ⊆ U ∧ ContDiffOn ℝ 1 ψ U) ∧
    ∃ C, ∀ r, d ≤ ‖r‖ → |ψ r| ≤ C / ‖r‖ ∧ ‖gradient ψ r‖ ≤ C / ‖r‖ ^ 2

/-- The shear functional of a pair, per volume: `(n²/2) ∮_{|r|=d} ψ v dS` with the normal speed
`v = -(r·E r)/|r|` of approach at contact. -/
def pairShear (n d : ℝ) (E : M3) (ψ : E3 → ℝ) : ℝ :=
  n ^ 2 / 2 * sphereInt 0 d fun r => ψ r * (-(quad E r / ‖r‖))

/-- `(n²/2) ∫_{|r|>d} ∇ψ · 2M₀ ∇ψ dr`. -/
def pairMobility (n d M0 : ℝ) (ψ : E3 → ℝ) : ℝ :=
  n ^ 2 / 2 * ∫ r in {r : E3 | d < ‖r‖}, 2 * M0 * ‖gradient ψ r‖ ^ 2

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- `P` consists of the data of the solution `S` at the time `t`, with rates divided by `γ`. -/
structure IsPhaseOf {N : ℕ} {κ : Type*} [Fintype κ] (P : PhaseSlice N κ) (S : BrownianState N) (t γ : ℝ) :
    Prop where
  Lb : P.Lb = S.Lb
  Fi : P.Fi = S.Fi t
  kT : P.kT = S.kT
  V : P.V = S.V
  e2 : γ ^ 2 * P.e2 = frob S.E S.E
  dom : P.dom = S.dom t
  bd : P.bd = S.bd t
  U : P.U = S.U t
  Udot : ∀ Q, γ * P.Udot Q = deriv (fun t' => S.U t' Q) t
  vH : ∀ Q, γ * P.vH Q = S.vaff t Q
  cH : ∀ Q, γ • P.cH Q = S.cE t Q
  Mob : P.Mob = S.Mob t

/-- The equilibrium free energy `ℱ_eq = k_BT ∑ m_k ln (m_k / Z_k)` for partition functions `Z k`. -/
def eqFreeEnergy {κ : Type*} [Fintype κ] (kT : ℝ) (m : κ → ℝ) (Z : κ → ℝ → ℝ) (t : ℝ) : ℝ :=
  kT * ∑ k, m k * Real.log (m k / Z k t)

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace BrownianState

variable {N : ℕ} (S : BrownianState N)

/-- A pair potential, summed over all pairs and all images (`i = j` with a nonzero image included, each
pair counted twice and halved). The lattice sums of the potential and of the virial converge. -/
structure IsPairPotential (u du : ℝ → ℝ) : Prop where
  hasDeriv : ∀ r > 0, HasDerivAt u (du r) r
  formula : ∀ t Q, S.U t Q = 1 / 2 * ∑ i, ∑ j, ∑' m : Fin 3 → ℤ,
    if i = j ∧ m = 0 then 0 else u ‖S.sep t Q i j m‖
  summable_u : ∀ t Q i j, Summable fun m : Fin 3 → ℤ =>
    if i = j ∧ m = 0 then 0 else u ‖S.sep t Q i j m‖
  summable : ∀ t Q i j, Summable fun m : Fin 3 → ℤ =>
    if i = j ∧ m = 0 then 0 else |‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖|

/-- The lattice sum of a pair potential may be differentiated in time term by term. -/
def IsTermwise (u : ℝ → ℝ) : Prop :=
  ∀ t Q i j, HasDerivAt
    (fun t' => ∑' m : Fin 3 → ℤ, if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖)
    (∑' m : Fin 3 → ℤ, deriv (fun t' => if i = j ∧ m = 0 then 0 else u ‖S.sep t' Q i j m‖) t) t

/-- The virial `½ ∑' |r u'(r)|`. -/
def virial (du : ℝ → ℝ) (t : ℝ) (Q : Cfg N) : ℝ :=
  1 / 2 * ∑ i, ∑ j, ∑' m : Fin 3 → ℤ,
    if i = j ∧ m = 0 then 0 else |‖S.sep t Q i j m‖ * du ‖S.sep t Q i j m‖|

/-- The number of interacting pairs, `#{i < j, m : |r_{ij,m}| ≤ rc}`. -/
def pairCount (rc t : ℝ) (Q : Cfg N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (Set.ncard {m : Fin 3 → ℤ | ‖S.sep t Q i j m‖ ≤ rc} : ℝ)

end BrownianState

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace SphereCell

/-- Clusters of spheres: `cl i` is the cluster of sphere `i`, and `s i` a lattice shift that puts the
spheres of one cluster next to each other. Every cluster has diameter at most `D`, and spheres of
different clusters or of different images of one cluster have distance at least `d`. -/
structure IsClustered {N : ℕ} (S : SphereCell N) {κ : Type*} (cl : Fin N → κ)
    (s : Fin N → Fin 3 → ℤ) (D d : ℝ) : Prop where
  diam : ∀ i j, cl i = cl j →
    ‖(S.c i + latticeVec S.b (s i)) - (S.c j + latticeVec S.b (s j))‖ + S.a i + S.a j ≤ D
  sep : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (cl i ≠ cl j ∨ m ≠ 0) →
    d + S.a i + S.a j ≤
      ‖(S.c i + latticeVec S.b (s i)) - (S.c j + latticeVec S.b (s j) + latticeVec S.b m)‖

end SphereCell

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace Gap

variable (g : Gap)

/-- The fluid around the two spheres of the gap, in the whole space. -/
def exterior : Set E3 := (Metric.closedBall g.ci g.ai ∪ Metric.closedBall g.cj g.aj)ᶜ

/-- An admissible flow around the two spheres: sphere `i` is at rest and sphere `j` moves towards it
with unit speed along the line of centers. `tri ω` and `trj ω` are the boundary values at `c_i + a_i ω`
and `c_j + a_j ω`, characterized by Green's formula. No fluid passes through the spheres, slip is
allowed. -/
structure IsSqueezeFlow (u : E3 → E3) (G : E3 → M3) (tri trj : E3 → E3) : Prop where
  l2_u : ∀ K : Set E3, IsCompact K → ∀ k, MemLp (fun x => u x k) 2 (volume.restrict (g.exterior ∩ K))
  l2_G : ∀ k j, MemLp (fun x => G x k j) 2 (volume.restrict g.exterior)
  l2_tri : ∀ k, MemLp (fun om : Metric.sphere (0 : E3) 1 => tri (om : E3) k) 2
    ((volume : Measure E3).toSphere)
  l2_trj : ∀ k, MemLp (fun om : Metric.sphere (0 : E3) 1 => trj (om : E3) k) 2
    ((volume : Measure E3).toSphere)
  green : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k j,
    ∫ x in g.exterior, (u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) =
      -(sphereInt g.ci g.ai fun x => φ x * ((g.ai)⁻¹ • (x - g.ci)) j * tri ((g.ai)⁻¹ • (x - g.ci)) k)
      - sphereInt g.cj g.aj fun x => φ x * ((g.aj)⁻¹ • (x - g.cj)) j * trj ((g.aj)⁻¹ • (x - g.cj)) k
  div : ∀ᵐ x ∂(volume.restrict g.exterior), (G x).trace = 0
  imperm_i : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
    ⟪tri (nu : E3), (nu : E3)⟫ = 0
  imperm_j : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
    ⟪trj (nu : E3) + g.n, (nu : E3)⟫ = 0

/-- Dissipation of such a flow: viscous part and slip part, for equal slip lengths `b`. -/
def squeezeDissip (μ b : ℝ) (G : E3 → M3) (tri trj : E3 → E3) : ℝ :=
  dissip μ g.exterior G + μ / b *
    (sphereInt g.ci g.ai (fun x => ‖tri ((g.ai)⁻¹ • (x - g.ci))‖ ^ 2) +
      sphereInt g.cj g.aj fun x => ‖trj ((g.aj)⁻¹ • (x - g.cj)) + g.n‖ ^ 2)

/-- The exact resistance (force divided by speed) against approach along the line of centers: the least
dissipation at unit speed. -/
def IsExactResistance (μ b Rex : ℝ) : Prop :=
  IsGLB {D | ∃ u G tri trj, g.IsSqueezeFlow u G tri trj ∧ D = g.squeezeDissip μ b G tri trj} Rex

end Gap

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- A divergence-free field `u ∈ H¹(B_a)` with gradient `G` and boundary values `tr ω` at `a ω`,
characterized by Green's formula. -/
structure IsBallField (a : ℝ) (u : E3 → E3) (G : E3 → M3) (tr : E3 → E3) : Prop where
  l2_u : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict (Metric.ball (0 : E3) a))
  l2_G : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (Metric.ball (0 : E3) a))
  l2_tr : ∀ k, MemLp (fun om : Metric.sphere (0 : E3) 1 => tr (om : E3) k) 2
    ((volume : Measure E3).toSphere)
  green : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k j,
    ∫ x in Metric.ball (0 : E3) a, (u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) =
      sphereInt 0 a fun x => φ x * (a⁻¹ • x) j * tr (a⁻¹ • x) k
  div : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), (G x).trace = 0

/-- The mean strain `E_d = |B_a|⁻¹ ∫ e(u) dx`. -/
def meanStrain (a : ℝ) (G : E3 → M3) : M3 := Matrix.of fun i j =>
  (vol (Metric.ball (0 : E3) a))⁻¹ * ∫ x in Metric.ball (0 : E3) a, symPart (G x) i j

/-- Taylor's flow inside a spherical drop,
`-(5/2) [E x - (5/(3a²)) (r² E x - (2/5) (x·E x) x)]`. -/
def taylorFlow (a : ℝ) (E : M3) (x : E3) : E3 :=
  -(5 / 2 : ℝ) • (mulV E x - (5 / (3 * a ^ 2)) • (‖x‖ ^ 2 • mulV E x - (2 / 5 * quad E x) • x))

/-- The periodic sheared layers: the drop phase fills `0 < y < φ Ly` (and its translates by `Ly`), the
velocity is `(u_x(y), 0, 0)` with the piecewise constant slope `μ_Reuss γ / μ(y)`. `layerSlope` is the
slope of the flow. -/
def layerSlope (μ φ lam gd Ly : ℝ) (y : ℝ) : ℝ :=
  if Int.fract (y / Ly) < φ then muReuss μ φ lam * gd / (lam * μ) else muReuss μ φ lam * gd / μ

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The unit cube as a periodic cell. -/
def cubeBasis : Module.Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The viscosity of flat layers: the drop phase fills `0 ≤ y < φ` and its translates by `1`. -/
def sheetVisc (μ φ lam : ℝ) (x : E3) : ℝ := if Int.fract (x 1) < φ then lam * μ else μ

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- An emulsion on the time axis: at almost every instant the two flows of the splitting. -/
structure EmulsionHistory (N : ℕ) where
  cellAt : ℝ → DropCell N
  (μ lam ga : ℝ)
  L : M3
  μ_pos : 0 < μ
  lam_nonneg : 0 ≤ lam
  ga_pos : 0 < ga
  strain : IsStrainRate (symPart L)
  (ue ug : ℝ → E3 → E3)
  (Ge Gg : ℝ → E3 → M3)
  (tre trg : ℝ → Fin N → E3 → E3)
  affine : ∀ᵐ t, (cellAt t).IsAffineFlow μ lam L (ue t) (Ge t) (tre t)
  capillary : ∀ᵐ t, (cellAt t).IsCapillaryFlow μ lam ga (ug t) (Gg t) (trg t)
  phi : ℝ
  phi_const : ∀ t, (cellAt t).phi = phi

namespace EmulsionHistory

variable {N : ℕ} (H : EmulsionHistory N)

/-- Stress power `Σ : E` of the emulsion. -/
def power (t : ℝ) : ℝ :=
  frob ((H.cellAt t).stress H.μ H.lam H.ga H.L (fun x => H.Ge t x + H.Gg t x)) (symPart H.L)

/-- Dissipation of the flow without surface tension. -/
def dissE (t : ℝ) : ℝ := (H.cellAt t).diss H.μ H.lam (fun x => H.L + H.Ge t x)

/-- Dissipation of the relaxation flow. -/
def dissG (t : ℝ) : ℝ := (H.cellAt t).diss H.μ H.lam (H.Gg t)

/-- Rate of change of the specific area. -/
def Qdot (t : ℝ) : ℝ :=
  (H.cellAt t).areaRate (DropCell.withAffine H.L (H.tre t)) + (H.cellAt t).areaRate (H.trg t)

/-- A dissipation per volume as a viscosity. -/
def toViscosity (P : ℝ) : ℝ := P / (2 * frob (symPart H.L) (symPart H.L))

end EmulsionHistory

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

section Flow

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι) {μ mup : ℝ} {E : M3}
  {ut : E3 → E3} {Gt : E3 → M3} {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft : ι → E3}

/-- The total stress `Σ = Σ^hyd + Σ^c` for contact forces `f_e = -f^n_e n_e + f^t_e`. -/
def RoughCell.totalStress (R : RoughCell N ι) (μ : ℝ) (E : M3) (M : Fin N → M3) (fn : ι → ℝ)
    (ft : ι → E3) : M3 :=
  R.hydStress μ E M + R.contactStress (fun e => -(fn e) • R.nor e + ft e)

end Flow

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

section Rolling

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι)

/-- A coupled solution with rolling couples: contact `e` exerts the couple `roll e` on its source and
`-roll e` on its target. The balance of torques contains them, all other conditions are as before. -/
structure RoughCell.IsRollingSolution (μ mup : ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
    (Vel om F : Fin N → E3) (M : Fin N → M3) (fn : ι → ℝ) (ft roll : ι → E3) : Prop where
  field : R.IsNoSlipField E ut Gt Vel om
  stokes : R.IsStokesFlow μ (fun x => E + Gt x) F M
  fn_nonneg : ∀ e, 0 ≤ fn e
  ft_perp : ∀ e, ⟪ft e, R.nor e⟫ = 0
  coulomb : ∀ e, ‖ft e‖ ≤ mup * fn e
  open_nonneg : ∀ e, 0 ≤ R.relN E Vel om e
  complementary : ∀ e, fn e * R.relN E Vel om e = 0
  sliding : ∀ e, ⟪ft e, R.relT E Vel om e⟫ = mup * fn e * ‖R.relT E Vel om e‖
  force_balance : ∀ i, F i + R.contactForce (fun e => -(fn e) • R.nor e + ft e) i = 0
  torque_balance : ∀ i, axialVec (M i) + R.contactTorque (fun e => -(fn e) • R.nor e + ft e) i +
    ∑ e, ((if R.src e = i then roll e else 0) - (if R.tgt e = i then roll e else 0)) = 0

end Rolling

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The four parts of the shell flow, extended by zero. -/
def shellChannel (L : ℝ) : Fin 4 → E3 → E3 := fun c x => open Classical in
  if x ∈ shell 1 L then
    ![toroidal gradH3 (tT3 L) x, poloidal 2 H20 gradH20 (tP20 L) x, poloidal 2 H22 gradH22 (tP22 L) x,
      poloidal 4 H4 gradH4 (tP4 L) x] c
  else 0

/-- Their contributions to the optimum. -/
def channelValue (L : ℝ) : Fin 4 → ℝ := ![cT3 L, cP20 L, cP22 L, cP4 L]

end SuspensionViscosity

end

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace ENNReal

/-- The viscosity of an arrangement with contacts without friction at the strain rate `E`, as an extended
number: the least mean dissipation of a flow that does not push touching spheres into each other, divided by
`2|E|²`, and `∞` if there is no such flow. -/
def RoughCell.contactViscosity {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι) (μ : ℝ) (E : M3) : ℝ≥0∞ :=
  ⨅ (vt : E3 → E3) (Gt : E3 → M3) (_ : R.IsSignoriniField E vt Gt),
    ENNReal.ofReal (R.meanDissip μ E Gt / (2 * frob E E))

end SuspensionViscosity

end

/-!
# The compared statements

Their proofs are open in this file on purpose. The library proves the same statements.
-/

noncomputable section

/-!
# Corollary 6 to Theorem 5: dilute spheres in a sheared periodic cell

Eq. (2.34) for the sheared periodic cell. The spheres have pairwise disjoint shells, also for all periodic
images, and near every sphere the relative convective force is close to that of an isolated sphere.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace ShearedCellFlow

variable {N : ℕ} {ι : Type*} [Fintype ι] (F : ShearedCellFlow N ι)

/-- The bound for one flow with an error `η` in both dual norms. -/
theorem cor5_one_flow (hN : 0 < N) (hρ : 0 < F.ρf) {a L η DIn : ℝ} (ha : 0 < a) (hL : 1 < L) (hη : 0 ≤ η)
    (hper : F.IsPeriodicSolution) (hsh : F.HasShells a L) (hnear : F.IsNearIsolated a L η)
    (hIn : HasLongTimeAverage F.viscIn DIn) (iIn : ∀ T, IntervalIntegrable F.viscIn volume 0 T) :
    max (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 ≤
      DIn / (F.γ ^ 2 * F.V₀) / (F.μ * (F.geo 0).phi * F.Rep a ^ 2) := by
  sorry

end ShearedCellFlow

/-- Eq. (2.34) in the periodic cell: `Re_p → 0` first (index `n`), distances between all spheres and images to
infinity afterwards (index `k`). -/
theorem cor5_dilute {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ} {ι : κ → ν → Type*}
    [∀ k n, Fintype (ι k n)] (F : ∀ k n, ShearedCellFlow (N k n) (ι k n)) (hN : ∀ k n, 0 < N k n)
    (hρ : ∀ k n, 0 < (F k n).ρf) (a DIn : κ → ν → ℝ) {L : ℝ} (hL : 1 < L) (ha : ∀ k n, 0 < a k n)
    (hper : ∀ k n, (F k n).IsPeriodicSolution) (hsh : ∀ k n, (F k n).HasShells (a k n) L)
    (hnear : ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).IsNearIsolated (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n))
    (iIn : ∀ k n T, IntervalIntegrable (F k n).viscIn volume 0 T) :
    0 < cInFull L ∧ ∀ ε > 0, ∀ᶠ k in l, ∀ᶠ n in l',
      cInFull L - ε ≤ DIn k n / ((F k n).γ ^ 2 * (F k n).V₀) /
        ((F k n).μ * ((F k n).geo 0).phi * (F k n).Rep (a k n) ^ 2) := by
  sorry

/-- The divergence in the periodic cell, if the hypotheses hold for every shell radius. -/
theorem cor5_divergence {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ} {ι : κ → ν → Type*}
    [∀ k n, Fintype (ι k n)] (F : ∀ k n, ShearedCellFlow (N k n) (ι k n)) (hN : ∀ k n, 0 < N k n)
    (hρ : ∀ k n, 0 < (F k n).ρf) (a DIn : κ → ν → ℝ) (ha : ∀ k n, 0 < a k n) (hper : ∀ k n, (F k n).IsPeriodicSolution)
    (hsh : ∀ L > 1, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).HasShells (a k n) L)
    (hnear : ∀ L > 1, ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).IsNearIsolated (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n))
    (iIn : ∀ k n T, IntervalIntegrable (F k n).viscIn volume 0 T) :
    ∀ C : ℝ, ∀ᶠ k in l, ∀ᶠ n in l',
      C ≤ DIn k n / ((F k n).γ ^ 2 * (F k n).V₀) /
        ((F k n).μ * ((F k n).geo 0).phi * (F k n).Rep (a k n) ^ 2) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Corollary 6 to Theorem 5: particles in a sheared periodic cell

The flow is `u = L x + ũ` with `L = γ e_x ⊗ e_y`, and `ũ` is periodic under the lattice of the cell at that
instant. There is no body force. The traction on a body enters through its force and its first moment.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace ShearedCellFlow

variable {N : ℕ} {ι : Type*} [Fintype ι] (F : ShearedCellFlow N ι)

/-- Internal forces and couples: the total collision torque is `∑ ℓ_e × f_e`, so the stress of Irving and
Kirkwood plus half the torque is the symmetric collision stress. -/
theorem cor5_collision_stress {S : BodyCell N} (K : ContactSet S ι) :
    ∑ i, K.torque i = ∑ e, cross3 (K.branch e) (K.f e) ∧
    K.stressIK + 1 / (2 * S.V) * ∑ i, K.torque i 2 =
      (S.V)⁻¹ * ∑ e, (K.f e 0 * K.branch e 1 + K.f e 1 * K.branch e 0) / 2 := by
  sorry

/-- The balance of power at almost every instant. -/
theorem cor5_power : ∀ᵐ t,
    ((∫ x in (F.geo t).fluid, F.ρf * ⟪F.dut t x, F.ut t x⟫) +
      ∑ i, (F.ρp i * vol ((F.geo t).B i) * ⟪F.dVt t i, F.Vt t i⟫ + ⟪F.dL t i, F.om t i⟫)) =
    F.V₀ * F.stressTot t * F.γ - F.γ / 2 * (∑ i, F.dL t i 2) - F.visc t
      - (F.contacts t).workRate F.L (F.Vel t) (F.om t) := by
  sorry

/-- The integrated balance of energy on every interval. -/
theorem cor5_energy (hs : F.HasStorage) (T : ℝ) :
    (F.kinetic T + F.Ucoll T + F.γ / 2 * F.spin T) - (F.kinetic 0 + F.Ucoll 0 + F.γ / 2 * F.spin 0) =
      ∫ t in (0 : ℝ)..T, (F.V₀ * F.stressTot t * F.γ - F.visc t - F.Ddiss t) := by
  sorry

/-- Orthogonality of the Stokes flow and the difference, at almost every instant. -/
theorem cor5_orthogonal : ∀ᵐ t,
    dissipB F.μ (F.geo t).fluid (fun x => F.L + F.Gs t x) (fun x => F.Gt t x - F.Gs t x) = 0 ∧
      F.visc t = F.viscSt t + F.viscIn t := by
  sorry

/-- Eq. (2.32) in the periodic cell: if the stored energies and the angular momentum stay bounded, the mean
shear stress divided by the shear rate is the mean Stokes viscosity plus the inertial and the collision
part, both nonnegative, and it is at least `μ₀ (1 - φ)⁻¹`. -/
theorem cor5_pythagoras (hs : F.HasStorage) {C P DSt DIn DC : ℝ}
    (hbK : ∀ t, |F.kinetic t| ≤ C) (hbU : ∀ t, |F.Ucoll t| ≤ C) (hbS : ∀ t, |F.spin t| ≤ C)
    (hP : HasLongTimeAverage F.stressTot P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC) :
    P / F.γ = DSt / (F.γ ^ 2 * F.V₀) + DIn / (F.γ ^ 2 * F.V₀) + DC / (F.γ ^ 2 * F.V₀) ∧
    0 ≤ DIn / (F.γ ^ 2 * F.V₀) ∧ 0 ≤ DC / (F.γ ^ 2 * F.V₀) ∧
    HasLongTimeAverage (fun t => (F.contacts t).workRate F.L (F.Vel t) (F.om t)) DC ∧
    DSt / (F.γ ^ 2 * F.V₀) ≤ P / F.γ ∧ F.μ * (1 - (F.geo 0).phi)⁻¹ ≤ P / F.γ := by
  sorry

/-- Corollary 6, the bound of Hashin and Shtrikman: if at almost every instant the effective Stokes tensor `T` of
the frozen arrangement is isotropic, so that its five principal viscosities are equal, and obeys the published trace
bound of Milton and Kohn, then the effective viscosity is at least `μ_HS(φ)`. -/
theorem cor5_hashin_shtrikman (hs : F.HasStorage) {C P DSt DIn DC : ℝ}
    (hbK : ∀ t, |F.kinetic t| ≤ C) (hbU : ∀ t, |F.Ucoll t| ≤ C) (hbS : ∀ t, |F.spin t| ≤ C)
    (hP : HasLongTimeAverage F.stressTot P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC)
    (hiso : ∀ᵐ t, ∃ (T : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities T mu) ∧
      (∀ k l, mu k = mu l) ∧ F.viscSt t = F.V₀ * T (symPart F.L) ∧
      MiltonKohnBound mu F.μ (muHS F.μ (F.geo 0).phi)) :
    muHS F.μ (F.geo 0).phi ≤ P / F.γ := by
  sorry

/-- Eq. (2.33) in the periodic cell, at almost every instant: the dissipation of the difference is the largest
value of `F_in(w)²/∫2μ|e(w)|²` over test fields modulo constant translations, on which `F_in` vanishes. -/
theorem cor5_dual : ∀ᵐ t,
    let Fin' := fun (w : E3 → E3) (W Om : Fin N → E3) =>
      -(∫ x in (F.geo t).fluid, F.ρf * ⟪F.dut t x + mulV F.L (F.ut t x), w x⟫)
        - ∑ i, (⟪(F.ρp i * vol ((F.geo t).B i)) • (F.dVt t i + mulV F.L (F.Vt t i))
            - (F.contacts t).force i, W i⟫ + ⟪F.dL t i - (F.contacts t).torque i, Om i⟫)
    (∀ c : E3, Fin' (fun _ => c) (fun _ => c) (fun _ => 0) = 0) ∧
    (∀ w G W Om, (F.geo t).IsRigTest w G W Om →
      Fin' w W Om ^ 2 ≤ F.viscIn t * dissip F.μ (F.geo t).fluid G) ∧
    (F.viscIn t ≠ 0 → IsGreatest {q | ∃ w G W Om, (F.geo t).IsRigTest w G W Om ∧
      0 < dissip F.μ (F.geo t).fluid G ∧ q = Fin' w W Om ^ 2 / dissip F.μ (F.geo t).fluid G}
        (F.viscIn t)) := by
  sorry

end ShearedCellFlow

/-- Corollary 6, the bound of Hashin and Shtrikman under a rotation-invariant distribution of the periodic geometry.
`F om` are the flows of an ensemble with the probability `Pr`, with the same shear rate, viscosity, cell volume and
volume fraction. At almost every instant the effective Stokes tensors `T om` of the frozen arrangements obey the
published trace bound of Milton and Kohn, and their mean does not change if the strain rate is rotated, as for a
distribution of the geometry that is invariant under rotations. The mean over the ensemble and the average over time
of the Stokes dissipation may be exchanged (`hSt'`). Then the mean effective viscosity is at least `μ_HS(φ)`. -/
theorem cor5_hashin_shtrikman_invariant {Om : Type*} [MeasurableSpace Om] {Pr : Measure Om}
    [IsProbabilityMeasure Pr] {N : ℕ} {ι : Type*} [Fintype ι] (F : Om → ShearedCellFlow N ι) {γ μ V φ : ℝ}
    (hγ : ∀ om, (F om).γ = γ) (_hμ : ∀ om, (F om).μ = μ) (hV : ∀ om, (F om).V₀ = V)
    (_hφ : ∀ om, ((F om).geo 0).phi = φ) (hs : ∀ om, (F om).HasStorage) {C P DSt DIn DC : Om → ℝ}
    (hbK : ∀ om t, |(F om).kinetic t| ≤ C om) (hbU : ∀ om t, |(F om).Ucoll t| ≤ C om)
    (hbS : ∀ om t, |(F om).spin t| ≤ C om) (hP : ∀ om, HasLongTimeAverage (F om).stressTot (P om))
    (hSt : ∀ om, HasLongTimeAverage (F om).viscSt (DSt om))
    (hIn : ∀ om, HasLongTimeAverage (F om).viscIn (DIn om))
    (hC : ∀ om, HasLongTimeAverage (F om).Ddiss (DC om)) (iP : Integrable P Pr) (iSt : Integrable DSt Pr)
    (hSt' : HasLongTimeAverage (fun t => ∫ om, (F om).viscSt t ∂Pr) (∫ om, DSt om ∂Pr))
    (iSt' : ∀ T, IntervalIntegrable (fun t => ∫ om, (F om).viscSt t ∂Pr) volume 0 T)
    (hinv : ∀ᵐ t, ∃ (T : Om → M3 → ℝ) (mu : Om → Fin 5 → ℝ),
      (∀ om, Nonempty (PrincipalViscosities (T om) (mu om)) ∧ MiltonKohnBound (mu om) μ (muHS μ φ) ∧
        (F om).viscSt t = V * T om (symPart (F om).L)) ∧
      (∀ A ∈ TracelessSym, Integrable (fun om => T om A) Pr) ∧
      ∀ Q : M3, Qᵀ * Q = 1 → Q.det = 1 → ∀ A ∈ TracelessSym,
        ∫ om, T om (Q * A * Qᵀ) ∂Pr = ∫ om, T om A ∂Pr) :
    muHS μ φ ≤ ∫ om, P om / γ ∂Pr := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 3 (i): the effective viscosity tensor of an emulsion and its five principal viscosities
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace DropCell

/-- The flows without surface tension define a quadratic form on the traceless symmetric matrices. Its five
principal viscosities are at least the Reuss value, and larger than the smaller of the two viscosities if
these differ and the drops are not bubbles. For equal viscosities all five are equal to `μ`. The existence of the flows (Lax and Milgram) is
the hypothesis `flows`. -/
theorem thm3_i_effective_tensor {N : ℕ} (S : DropCell N) (hN : 0 < N) {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 ≤ lam)
    (flows : ∀ E ∈ TracelessSym, ∃ u G tr, S.IsAffineFlow μ lam E u G tr) :
    ∃ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) ∧
      (∀ E ∈ TracelessSym, ∀ u G tr, S.IsAffineFlow μ lam E u G tr →
        S.diss μ lam (fun x => E + G x) = C E) ∧
      (∀ k, muReuss μ S.phi lam ≤ mu k) ∧
      (0 < lam → lam ≠ 1 → ∀ k, min μ (lam * μ) < mu k) ∧
      (lam = 1 → ∀ k, mu k = μ) := by
  sorry

/-- The bound of Hashin and Shtrikman for the average over the orientations of the loading, for an arbitrary
periodic emulsion. The only published input is the inequality `trace` of Milton and Kohn, for unequal positive
viscosities. For bubbles the bound is zero. `D R` is the
dissipation of the flow with the rotated strain rate `R E Rᵀ`. -/
theorem thm3_i_orientation_drops {N : ℕ} (S : DropCell N) (hN : 0 < N) {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 ≤ lam)
    (flows : ∀ E ∈ TracelessSym, ∃ u G tr, S.IsAffineFlow μ lam E u G tr)
    (trace : 0 < lam → lam ≠ 1 → ∀ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) →
      (∀ E ∈ TracelessSym, ∀ u G tr, S.IsAffineFlow μ lam E u G tr →
        S.diss μ lam (fun x => E + G x) = C E) →
      ∑ k, (mu k - min μ (lam * μ))⁻¹ ≤ 5 / (muHSm μ S.phi lam - min μ (lam * μ)))
    {nu : Measure M3} (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) {D : M3 → ℝ}
    (hD : ∀ R : M3, Rᵀ * R = 1 → ∀ u G tr, S.IsAffineFlow μ lam (R * E * Rᵀ) u G tr →
      D R = S.diss μ lam (fun x => R * E * Rᵀ + G x)) :
    muHSm μ S.phi lam ≤ ∫ R, D R / (2 * frob E E) ∂nu := by
  sorry

end DropCell

end SuspensionViscosity

end

noncomputable section

/-!
# Theorems 1 (i) and 4 (i): the effective viscosity tensor of an arrangement of rigid spheres
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace SphereCell

/-- The free flows define a quadratic form on the traceless symmetric matrices, and its five principal
viscosities are at least `μ (1 - φ)⁻¹`. The existence of the flows (Lax and Milgram) is the hypothesis
`flows`. -/
theorem effective_tensor {N : ℕ} (S : SphereCell N) (hN : 0 < N) {μ : ℝ} (hμ : 0 < μ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, S.IsFreeFlow μ E u G) :
    ∃ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) ∧
      (∀ E ∈ TracelessSym, ∀ u G, S.IsFreeFlow μ E u G → S.meanDissip μ E G = C E) ∧
      (∀ k, μ * (1 - S.phi)⁻¹ ≤ mu k) ∧ ∀ k, μ < mu k := by
  sorry

/-- The bound of Hashin and Shtrikman for the average over the orientations of the loading, for an arbitrary
periodic arrangement of rigid spheres. The only published input is the inequality `trace` of Milton and
Kohn. `D R` is the mean dissipation of the free flow with the rotated strain rate. -/
theorem orientation_spheres {N : ℕ} (S : SphereCell N) (hN : 0 < N) {μ : ℝ} (hμ : 0 < μ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, S.IsFreeFlow μ E u G)
    (trace : ∀ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) →
      (∀ E ∈ TracelessSym, ∀ u G, S.IsFreeFlow μ E u G → S.meanDissip μ E G = C E) →
      ∑ k, (mu k - μ)⁻¹ ≤ 5 / (muHS μ S.phi - μ))
    {nu : Measure M3} (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) {D : M3 → ℝ}
    (hD : ∀ R : M3, Rᵀ * R = 1 → ∀ u G, S.IsFreeFlow μ (R * E * Rᵀ) u G →
      D R = S.meanDissip μ (R * E * Rᵀ) G) :
    muHS μ S.phi ≤ ∫ R, D R / (2 * frob E E) ∂nu := by
  sorry

end SphereCell

end SuspensionViscosity

end

noncomputable section

/-!
# Lemma 7.1 to Theorem 5: the hypotheses of part (iii) can be satisfied
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The hypotheses of the divergence statement are satisfied: there is a family of flows with one neutrally
buoyant sphere, cell size growing with `k` and Reynolds number tending to zero with `n`, that satisfies
all hypotheses of Theorem 5 (iii) for every `L > 1`. So along it `Δμ_in/(μ₀ φ Re_p²) → ∞`. -/
theorem lem5_nonvacuous :
    ∃ (F : ℕ → ℕ → CouetteFlow 1) (acc : ℕ → ℕ → ℝ → E3 → E3) (dV dL : ℕ → ℕ → ℝ → Fin 1 → E3)
      (DIn : ℕ → ℕ → ℝ),
      (∀ k n, (F k n).HasEnergyBalance ∧ 0 < (F k n).ρf ∧ (F k n).ρp = (fun _ => (F k n).ρf) ∧
        (F k n).SolvesNavierStokes (acc k n) (dV k n) (dL k n) ∧
        HasLongTimeAverage (F k n).viscIn (DIn k n)) ∧
      (∀ k, Tendsto (fun n => (F k n).Rep 1) atTop (𝓝[>] 0)) ∧
      (∀ L > 1, ∀ᶠ k in atTop, ∀ n, (F k n).HasShells 1 L) ∧
      (∀ L > 1, ∀ η > 0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        (F k n).IsNearIsolated (acc k n) (dV k n) 1 L η) ∧
      ∀ C : ℝ, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        C ≤ (F k n).toViscosity (DIn k n) / ((F k n).μ * (F k n).phi * (F k n).Rep 1 ^ 2) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Lemma 7.1 to Theorem 5: one neutrally buoyant sphere in the middle of the cell

The cell is `𝕋_ℓ × (0,ℓ) × 𝕋_ℓ`. The sphere moves with the constant velocity `(γℓ/2) e_x` in the midplane.
In the frame that moves with it the flow is steady.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- For every `L > 1` there is a constant `C` such that for every cell with `ℓ > 4La` and all small
Reynolds numbers there is a steady co-moving flow. It is the only one near the Stokes flow. As
`Re_p → 0` the relative convective force tends to that of the Stokes flow in the cell, which differs from
that of the isolated sphere by at most `C (a/ℓ)^{3/2} γ² a^{7/2}` in the dual norm of the shell, and the
spin of the Stokes flow differs from `-γ/2` by at most `C γ (a/ℓ)^{3/2}`. -/
theorem lem5_midplane {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a γ μ l : ℝ) (S : SlabArrangement l l l 1) (c : E3), 0 < a → 0 < γ → 0 < μ →
      4 * L * a < l → IsMidplane S a c →
      ∃ Re0 > 0, ∃ (ut : ℝ → E3 → E3) (Gt : ℝ → E3 → M3) (om : ℝ → E3),
        (∀ ρ, 0 ≤ ρ → ρ * γ * a ^ 2 / μ < Re0 → IsSteadyMidplaneFlow S c μ γ ρ (ut ρ) (Gt ρ) (om ρ)) ∧
        (∃ δ > 0, ∀ ρ, 0 ≤ ρ → ρ * γ * a ^ 2 / μ < Re0 → ∀ vt Gv ov,
          IsSteadyMidplaneFlow S c μ γ ρ vt Gv ov →
          dissip μ S.fluid (fun x => Gv x - Gt 0 x) < δ → vt =ᵐ[volume] ut ρ) ∧
        S.IsStokesReference μ γ (ut 0) (Gt 0) ∧
        ‖om 0 + (γ / 2) • basisVec 2‖ ≤ C * γ * (a / l) ^ (3 / 2 : ℝ) ∧
        DualNormLe (shell a L)
          (fun r => midConvect γ l c (ut 0) (Gt 0) r - convect (uIso γ a) (uIso γ a) r)
          (C * (a / l) ^ (3 / 2 : ℝ) * (γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧
        ∀ ε > 0, ∃ Re1 > 0, ∀ ρ, 0 ≤ ρ → ρ * γ * a ^ 2 / μ < Re1 →
          DualNormLe (shell a L)
            (fun r => midConvect γ l c (ut ρ) (Gt ρ) r - midConvect γ l c (ut 0) (Gt 0) r)
            (ε * (γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧ ‖om ρ - om 0‖ ≤ ε * γ := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorems 1 (i), 3 (i), 4 (i): averages over the orientation of the strain rate

The quadratic form `E ↦ E : C E` of an effective viscosity tensor lives on the five-dimensional space of
traceless symmetric matrices. The published input is the trace bound of Milton and Kohn (1988) for its
eigenvalues. What follows from it is proved here.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix

/-- The average of the viscosity over rotated strain rates is the mean of the five principal
viscosities. -/
theorem orientation_average {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu)
    {nu : Measure M3} (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu = (∑ k, mu k) / 5 := by
  sorry

/-- The step from the trace bound to the average, by the inequality between the arithmetic and the
harmonic mean: if `∑ (mu k - m)⁻¹ ≤ 5/(h - m)` with `mu k > m` and `h > m`, the mean of the `mu k` is at
least `h`. -/
theorem mean_ge_of_trace_bound {mu : Fin 5 → ℝ} {m h : ℝ} (hmu : ∀ k, m < mu k) (hh : m < h)
    (htrace : ∑ k, (mu k - m)⁻¹ ≤ 5 / (h - m)) : h ≤ (∑ k, mu k) / 5 := by
  sorry

/-- Theorem 3 (i), emulsions of two different viscosities: by the trace bound, the average over the
orientations is at least `μ_HS⁻(φ, lam)`, and so is an isotropic effective viscosity. For equal
viscosities the bound is the common viscosity, for bubbles it is zero. -/
theorem thm3_i_orientation {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) {μ φ lam : ℝ}
    (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam) (hne : lam ≠ 1)
    (hMK : MiltonKohnBound mu (min μ (lam * μ)) (muHSm μ φ lam)) {nu : Measure M3}
    (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    muHSm μ φ lam ≤ ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu ∧
    (∀ mi, (∀ k, mu k = mi) → muHSm μ φ lam ≤ C E / (2 * frob E E)) := by
  sorry

/-- Theorems 1 (i) and 4 (i), rigid spheres: the same with `μ_HS(φ) = μ₀ (1 + 5φ/(2(1-φ)))`. The last part
is for contacts without friction: their stress power `T` is at least that of the free arrangement at
every orientation, so its average obeys the same bound. -/
theorem thm4_i_orientation {C : M3 → ℝ} {mu : Fin 5 → ℝ} (hC : PrincipalViscosities C mu) {μ φ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hMK : MiltonKohnBound mu μ (muHS μ φ)) {nu : Measure M3}
    (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    muHS μ φ ≤ ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu ∧
    (∀ mi, (∀ k, mu k = mi) → muHS μ φ ≤ C E / (2 * frob E E)) ∧
    (∀ T : M3 → ℝ, Integrable T nu → (∀ᵐ R ∂nu, C (R * E * Rᵀ) ≤ T R) →
      muHS μ φ ≤ ∫ R, T R / (2 * frob E E) ∂nu) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 1 (i): the viscosity and the entropy production
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

variable {N : ℕ}

namespace BrownianState

variable (S : BrownianState N)

/-- Eq. (2.2): at every instant the free energy changes by the thermal stress power minus the entropy
production. -/
theorem thm1_i_freeEnergy (h : S.IsSmoluchowski) (t : ℝ) :
    HasDerivAt S.freeEnergy (S.thermalPower t - S.entropyProd t) t := by
  sorry

/-- Eq. (2.3): if the free energy does not grow on average, the effective viscosity is the mean
high-frequency viscosity plus the thermal part, which is nonnegative. `muInf t Q` is the viscosity of the
frozen arrangement in Stokes flow, and `Pw` the average of the stress power
`2|E|² V ⟨μ_∞⟩_Ψ + V Σ^th : E`. -/
theorem thm1_i_partition (h : S.IsSmoluchowski) (muInf : ℝ → Cfg N → ℝ) {Minf Pw D : ℝ}
    (hMuInt : ∀ t, IntegrableOn (fun Q => S.Psi t Q * muInf t Q) (S.dom t) volume)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hMinf : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q * muInf t Q) Minf)
    (iMinf : ∀ T, IntervalIntegrable (fun t => ∫ Q in S.dom t, S.Psi t Q * muInf t Q) volume 0 T)
    (hPw : HasLongTimeAverage (fun t => 2 * S.V * frob S.E S.E * (∫ Q in S.dom t, S.Psi t Q * muInf t Q)
      + S.thermalPower t) Pw)
    (iD : ∀ T, IntervalIntegrable S.entropyProd volume 0 T)
    (iP : ∀ T, IntervalIntegrable S.thermalPower volume 0 T)
    (hD : HasLongTimeAverage S.entropyProd D) :
    S.toViscosity Pw = Minf + S.toViscosity D ∧ 0 ≤ S.toViscosity D ∧ Minf ≤ S.toViscosity Pw := by
  sorry

/-- For a solution that is periodic in time the thermal part vanishes exactly if `∇Φ = 0` everywhere on
the admissible set. -/
theorem thm1_i_zero {Tp D : ℝ} (hTp : 0 < Tp) (hper : ∀ t, S.entropyProd (t + Tp) = S.entropyProd t)
    (hcont : Continuous S.entropyProd) (hD : HasLongTimeAverage S.entropyProd D) :
    D = 0 ↔ ∀ t, ∀ᵐ Q ∂(volume.restrict (S.dom t)), S.gradPhi t Q = 0 := by
  sorry

/-- For rigid no-slip spheres the high-frequency viscosity of every arrangement is at least
`μ₀ (1 - φ)⁻¹`: the frozen spheres are force and torque free. -/
theorem thm1_i_highFrequency {n : ℕ} (C : SphereCell n) {μ : ℝ} (hμ : 0 < μ) {E : M3}
    (hE : IsStrainRate E) {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin n → E3} {M : Fin n → M3}
    (hu : C.IsNoSlipField E ut Gt Vel om)
    (hs : C.IsStokesFlow μ (fun x => E + Gt x) (fun _ => 0) M) (ht : ∀ i, axialVec (M i) = 0) :
    μ * (1 - C.phi)⁻¹ ≤ frob (C.hydStress μ E M) E / (2 * frob E E) := by
  sorry

/-- The thermal power after one integration by parts:
`∫ Ψ (∂ₜU + (C:E)·∇U) - k_BT ∫ Ψ ∇·(C:E) + k_BT ∮ Ψ u_sh`, with the normal contact speed
`u_sh = v_aff + (C:E)·n`. -/
theorem thm1_ii_split (t : ℝ) :
    S.thermalPower t =
      (∫ Q in S.dom t, S.Psi t Q * (deriv (fun t' => S.U t' Q) t + ⟪S.cE t Q, S.gradU t Q⟫))
        - S.kT * (∫ Q in S.dom t, S.Psi t Q * divX (S.Fi t) (S.cE t) Q)
        + S.kT * ∫ Q, S.Psi t Q * (S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) ∂(S.bd t) := by
  sorry

/-- Eq. (2.9), simple shear with rate `γ`: the contribution of the contact layer is `(k_BT/(V γ)) Î` with
`Î = ⟨∮ Ψ u_sh/γ⟩`. It vanishes if `u_sh = 0` at contact, as model (a) assumes. For hard particles without
other interactions and without hydrodynamic drift it is the whole thermal part. -/
theorem thm1_ii_contact (h : S.IsSmoluchowski) {γ D Ih : ℝ} (hγ : 0 < γ)
    (hL : S.L = γ • outer (basisVec 0) (basisVec 1))
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hI : HasLongTimeAverage (fun t =>
      ∫ Q, S.Psi t Q * ((S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) / γ) ∂(S.bd t)) Ih)
    (_iI : ∀ T, IntervalIntegrable (fun t =>
      ∫ Q, S.Psi t Q * ((S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫) / γ) ∂(S.bd t)) volume 0 T)
    (iD : ∀ T, IntervalIntegrable S.entropyProd volume 0 T)
    (iP : ∀ T, IntervalIntegrable S.thermalPower volume 0 T) :
    ((∀ t Q, S.U t Q = 0) → (∀ t Q, S.cE t Q = 0) → S.toViscosity D = S.kT / (S.V * γ) * Ih) ∧
    ((∀ t, ∀ᵐ Q ∂(S.bd t), S.vaff t Q + ⟪S.cE t Q, S.nout t Q⟫ = 0) → Ih = 0) := by
  sorry

end BrownianState

/-- Reynolds' theorem and the divergence theorem hold for the whole box, so for smooth periodic data soft
particles satisfy all assumptions on the domain. -/
theorem soft_domain_facts {N : ℕ} (Lb : Fin 3 → ℝ) (hLb : ∀ k, 0 < Lb k) (Fi : M3) :
    (∀ w : Cfg N → Cfg N, ContDiff ℝ 1 w → IsBoxPer Lb w → ∫ Q in boxQ N Lb, divX Fi w Q = 0) ∧
    ∀ f : ℝ → Cfg N → ℝ, ContDiff ℝ 1 (fun tQ : ℝ × Cfg N => f tQ.1 tQ.2) →
      ∀ t, HasDerivAt (fun t' => ∫ Q in boxQ N Lb, f t' Q)
        (∫ Q in boxQ N Lb, deriv (fun t' => f t' Q) t) t := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 1 (ii) and (iii): one pair of particles in the whole space

Lengths are scaled with the radius `a`, energies with `k_BT`. `g` is the pair distribution function.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The constant: with `n²/2` pairs per volume, `n = 3φ/(4πa³)`, relative mobility `2M₀`,
`M₀ = 1/(6πμ₀a)`, and `Pe = 6πμ₀a³γ/(k_BT)`, the entropy production per volume divided by `2|E|²`,
`|E|² = γ² |Ê|²`, is `μ₀ φ²` times the expression above. `Is` is the scaled integral; one length `a` remains
from the volume element and the two gradients. -/
theorem thm1_ii_pair_constant {μ a γ kT φ e2 Is : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hγ : 0 < γ) (hkT : 0 < kT)
    (he : 0 < e2) :
    (1 / 2 * (3 * φ / (4 * Real.pi * a ^ 3)) ^ 2 * (2 * (6 * Real.pi * μ * a)⁻¹) * kT ^ 2 * (a * Is)) /
        (2 * (γ ^ 2 * e2)) =
      μ * φ ^ 2 * (27 / (16 * Real.pi * e2 * (6 * Real.pi * μ * a ^ 3 * γ / kT) ^ 2) * Is) := by
  sorry

/-- Eq. (2.8), the two ceilings: the first needs `ũ ∈ C¹` only, the second is the weaker one with the positive
part of `ũ'² - Δũ` for `ũ ∈ C²`. -/
theorem thm1_ii_pair_ceiling {Pe gmax : ℝ} (hPe : 0 < Pe) {Lh : M3} (hE : 0 < frob (symPart Lh) (symPart Lh))
    {v dv : ℝ → ℝ} {g : E3 → ℝ} (h : IsPairState Pe Lh v dv g gmax) :
    0 ≤ pairExcess Pe Lh v g ∧
    pairExcess Pe Lh v g ≤ 27 * gmax / (4 * frob (symPart Lh) (symPart Lh) * Pe ^ 2) *
      ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2 ∧
    ∀ ddv : ℝ → ℝ, ContDiff ℝ 2 (fun r : E3 => v ‖r‖) → (∀ s > 0, HasDerivAt dv (ddv s) s) →
      Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0) →
      IntegrableOn (fun s => s ^ 2 * (ddv s + 2 / s * dv s)) (Ioi 0) volume →
      27 * gmax / (4 * frob (symPart Lh) (symPart Lh) * Pe ^ 2) * (∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2) ≤
        27 * gmax / (4 * frob (symPart Lh) (symPart Lh) * Pe ^ 2) *
          ∫ s in Ioi (0 : ℝ), s ^ 2 * max (dv s ^ 2 - (ddv s + 2 / s * dv s)) 0 := by
  sorry

/-- Eq. (2.8), the limit of strong shear, under the condition that `g → 1` almost everywhere:
`Pe² Δμ_therm/(μ₀φ²) → 27/(4|Ê|²) ∫ s² ũ'(s)² ds`. -/
theorem thm1_ii_pair_limit {gmax : ℝ} {Lh : M3} (hE : 0 < frob (symPart Lh) (symPart Lh)) {v dv ddv : ℝ → ℝ}
    {Pe : ℕ → ℝ} (hPe : ∀ n, 0 < Pe n) (hPe' : Tendsto Pe atTop atTop) {g : ℕ → E3 → ℝ}
    (h : ∀ n, IsPairState (Pe n) Lh v dv (g n) gmax) (hC2 : ContDiff ℝ 2 fun r : E3 => v ‖r‖)
    (hddv : ∀ s > 0, HasDerivAt dv (ddv s) s) (hdec : Tendsto (fun s => s ^ 2 * dv s) atTop (𝓝 0))
    (hlap : IntegrableOn (fun s => s ^ 2 * (ddv s + 2 / s * dv s)) (Ioi 0) volume)
    (hg : ∀ᵐ r, Tendsto (fun n => g n r) atTop (𝓝 1)) :
    Tendsto (fun n => Pe n ^ 2 * pairExcess (Pe n) Lh v (g n)) atTop
      (𝓝 (27 / (4 * frob (symPart Lh) (symPart Lh)) * ∫ s in Ioi (0 : ℝ), s ^ 2 * dv s ^ 2)) := by
  sorry

/-! ## Hard spheres in weak shear -/

/-- Free-draining hard spheres of radius `a` with contact distance `2 b`, `b ≥ a`, in weak shear. The maximum
principle and the dual minimum principle give the same value `(12/5) μ₀ φ² (b/a)⁵`. The maximum is attained
at `ψ = (r̂·E r̂)/r³`, the minimum at the flux of a multiple of its gradient. -/
theorem thm1_iii_hard_spheres {μ a b φ : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a ≤ b) (hφ : 0 < φ) {E : M3}
    (hE : IsStrainRate E) :
    let n := 3 * φ / (4 * Real.pi * a ^ 3)
    let M0 := (6 * Real.pi * μ * a)⁻¹
    let ψ₀ : E3 → ℝ := fun r => quad E r / ‖r‖ ^ 5
    let val := 12 / 5 * μ * φ ^ 2 * (b / a) ^ 5
    IsExteriorPotential (2 * b) ψ₀ ∧ 0 < pairMobility n (2 * b) M0 ψ₀ ∧
    pairShear n (2 * b) E ψ₀ ^ 2 / (2 * frob E E * pairMobility n (2 * b) M0 ψ₀) = val ∧
    (∀ ψ, IsExteriorPotential (2 * b) ψ → 0 < pairMobility n (2 * b) M0 ψ →
      pairShear n (2 * b) E ψ ^ 2 / (2 * frob E E * pairMobility n (2 * b) M0 ψ) ≤ val) ∧
    IsLeast {I | ∃ q : E3 → E3, (∀ i, MemLp (fun r => q r i) 2 (volume.restrict {r | 2 * b < ‖r‖})) ∧
      (∀ ψ, IsExteriorPotential (2 * b) ψ →
        n ^ 2 / 2 * ∫ r in {r : E3 | 2 * b < ‖r‖}, ⟪q r, gradient ψ r⟫ = pairShear n (2 * b) E ψ) ∧
      I = (n ^ 2 / 2 * ∫ r in {r : E3 | 2 * b < ‖r‖}, ‖q r‖ ^ 2 / (2 * M0)) / (2 * frob E E)} val := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 1 (iii): the phase of the cell and the free energy

The variational principle is stated at one phase of the cell. Here its data are taken from a solution on the time
axis. Hypothesis (d) of the principle is then what the paper says: `γ⁻² d(ℱ - ℱ_eq)/dt → 0`.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The stress power, the entropy production and the reversible power of the phase are those of the solution. If the
partition functions `Z k` of the components obey Reynolds' transport theorem at the time `t` (`hZ'`), the difference
in hypothesis (d) of the variational principle is the rate of change of `ℱ - ℱ_eq`. -/
theorem thm1_iii_freeEnergy {N : ℕ} {κ : Type*} [Fintype κ] {P : PhaseSlice N κ} {S : BrownianState N} {t γ : ℝ}
    (hγ : 0 < γ) (hS : S.IsSmoluchowski) (h : IsPhaseOf P S t γ) (Z : κ → ℝ → ℝ) (hZ : ∀ k, Z k t = P.Zc k)
    (hZ' : ∀ k, HasDerivAt (Z k)
      ((∫ Q in P.domC k, -(S.kT)⁻¹ * Real.exp (-S.U t Q / S.kT) * deriv (fun t' => S.U t' Q) t)
        - ∫ Q in {Q | P.comp Q = k}, Real.exp (-S.U t Q / S.kT) * S.vaff t Q ∂(S.bd t)) t) :
    P.power γ (S.Psi t) = S.thermalPower t ∧ P.production (S.Psi t) = S.entropyProd t ∧
    (∀ k, HasDerivAt (Z k) (γ * P.ZdotC k) t) ∧
    HasDerivAt (eqFreeEnergy S.kT P.massC Z) (γ * P.reversible) t ∧
    HasDerivAt (fun t' => S.freeEnergy t' - eqFreeEnergy S.kT P.massC Z t')
      ((P.power γ (S.Psi t) - P.production (S.Psi t)) - γ * P.reversible) t := by
  sorry

/-- For the invariant law of a stationary process: the expected entropy production vanishes exactly if
`∇Φ = 0` almost everywhere, almost surely. -/
theorem thm1_i_zero_invariant {N : ℕ} {Om : Type*} [MeasurableSpace Om] (P : Measure Om)
    [IsProbabilityMeasure P] (S : Om → BrownianState N)
    (hi : Integrable (fun om => (S om).entropyProd 0) P) :
    ∫ om, (S om).entropyProd 0 ∂P = 0 ↔
      ∀ᵐ om ∂P, ∀ᵐ Q ∂(volume.restrict ((S om).dom 0)), (S om).gradPhi 0 Q = 0 := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 1 (ii): the ceilings for soft particles
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace BrownianState

variable {N : ℕ} (S : BrownianState N)

/-- Eq. (2.4): the ceiling of order `Pe⁻¹` for soft particles with an arbitrary drift. `CU` and `CH` bound
`|∂ₜU + (C:E)·∇U|/|E|` and `|∇·(C:E)|/|E|`. -/
theorem thm1_ii_soft_general (h : S.IsSmoluchowski) (hs : S.IsSoft) {D CU CH : ℝ}
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hCU : ∀ t Q, |deriv (fun t' => S.U t' Q) t + ⟪S.cE t Q, S.gradU t Q⟫| ≤ CU * normF S.E)
    (hCH : ∀ t Q, |divX (S.Fi t) (S.cE t) Q| ≤ CH * normF S.E) :
    0 ≤ S.toViscosity D ∧ S.toViscosity D ≤ (CU + S.kT * CH) / (2 * S.V * normF S.E) := by
  sorry

/-- The same ceiling written with the Péclet number `Pe = 6π μ₀ ā³ γ/(k_BT)` of simple shear, where
`|E| = γ/√2`. -/
theorem thm1_ii_peclet_form {C V kT μ ab γ : ℝ} (hV : 0 < V) (hkT : 0 < kT) (hμ : 0 < μ) (hab : 0 < ab)
    (hγ : 0 < γ) :
    normF (symPart (γ • outer (basisVec 0) (basisVec 1))) = γ / Real.sqrt 2 ∧
    C / (2 * V * (γ / Real.sqrt 2)) =
      3 * Real.sqrt 2 * Real.pi * μ * ab ^ 3 * C / (V * kT) * (6 * Real.pi * μ * ab ^ 3 * γ / kT)⁻¹ := by
  sorry

/-- The rate of change of the potential energy: `∫ Ψ (∂ₜU + (C:E)·∇U) - ∫ Ψ ∇Φ · M ∇U`, for soft
particles. -/
theorem thm1_ii_meanU (h : S.IsSmoluchowski) (hs : S.IsSoft) (t : ℝ) :
    HasDerivAt S.meanU
      ((∫ Q in S.dom t, S.Psi t Q * (deriv (fun t' => S.U t' Q) t + ⟪S.cE t Q, S.gradU t Q⟫))
        - ∫ Q in S.dom t, S.Psi t Q * ⟪S.gradPhi t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫) t := by
  sorry

/-- The ceiling of order `Pe⁻²` for soft particles with divergence-free drift and `U ∈ C¹`:
`Δμ_therm ≤ ⟨∇U · M ∇U⟩_Ψ / (2V|E|²)`. -/
theorem thm1_ii_soft_square (h : S.IsSmoluchowski) (hs : S.IsSoft) {D K : ℝ}
    (hdiv : ∀ t Q, divX (S.Fi t) (S.cE t) Q = 0)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hU : Tendsto (fun T => T⁻¹ * (S.meanU T - S.meanU 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D) (hK : HasLongTimeAverage S.forceSq K) :
    0 ≤ S.toViscosity D ∧ S.toViscosity D ≤ S.toViscosity K := by
  sorry

/-- Eq. (2.7): the exact identity for `U ∈ C²` and `M ∈ C¹`, with an arbitrary drift, and the ceiling that
does not depend on the density if the drift is divergence free. -/
theorem thm1_ii_exact (h : S.IsSmoluchowski) (hs : S.IsSoft) {D K : ℝ}
    (hMU : ∀ t, ContDiff ℝ 1 fun Q => mulC (S.Mob t Q) (S.gradU t Q))
    (hMUc : Continuous fun tQ : ℝ × Cfg N =>
      divX (S.Fi tQ.1) (fun Q => mulC (S.Mob tQ.1 Q) (S.gradU tQ.1 Q)) tQ.2)
    (hdivc : Continuous fun tQ : ℝ × Cfg N => divX (S.Fi tQ.1) (S.cE tQ.1) tQ.2)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hU : Tendsto (fun T => T⁻¹ * (S.meanU T - S.meanU 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hK : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q *
      (⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫
        - S.kT * divX (S.Fi t) (fun Q' => mulC (S.Mob t Q') (S.gradU t Q')) Q
        - S.kT * divX (S.Fi t) (S.cE t) Q)) K) :
    S.toViscosity D = S.toViscosity K ∧
    ∀ Km : ℝ, (∀ t Q, divX (S.Fi t) (S.cE t) Q = 0) →
      (∀ t Q, ⟪S.gradU t Q, mulC (S.Mob t Q) (S.gradU t Q)⟫
        - S.kT * divX (S.Fi t) (fun Q' => mulC (S.Mob t Q') (S.gradU t Q')) Q ≤ Km) →
      S.toViscosity D ≤ S.toViscosity Km := by
  sorry

/-- Section 3, Step 2: the normal speed of a contact face `g = |r|² - d² = 0`, `r = r_{ij,m}`, with `g > 0` on the
admissible side. In comoving coordinates the face moves outwards with the speed `∂ₜg/|∇_X g|`. It is the negative of
`v_aff = (L r)·(-r/|r|)/√2`, the speed in the transport theorem of `BrownianState`. -/
theorem thm1_contact_speed (t : ℝ) (Q : Cfg N) {i j : Fin N} (hij : i ≠ j) (m : Fin 3 → ℤ)
    (h0 : S.sep t Q i j m ≠ 0) :
    HasDerivAt (fun t' => ‖S.sep t' Q i j m‖ ^ 2) (2 * ⟪mulV S.L (S.sep t Q i j m), S.sep t Q i j m⟫) t ∧
    ‖gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q‖ = 2 * Real.sqrt 2 * ‖S.sep t Q i j m‖ ∧
    2 * ⟪mulV S.L (S.sep t Q i j m), S.sep t Q i j m⟫ /
        ‖gradX (S.Fi t) (fun Q' => ‖S.sep t Q' i j m‖ ^ 2) Q‖ =
      -(⟪mulV S.L (S.sep t Q i j m), -(‖S.sep t Q i j m‖⁻¹ • S.sep t Q i j m)⟫ / Real.sqrt 2) := by
  sorry

/-- Eq. (2.5): pair potentials without hydrodynamic drift, for every imposed flow. The stress power is at
every instant at most `‖E‖_op` times the mean virial, and on average this bounds the thermal part. The lattice
sum may be differentiated term by term (`hu'`). -/
theorem thm1_ii_virial (h : S.IsSmoluchowski) (hs : S.IsSoft) (hc : ∀ t Q, S.cE t Q = 0)
    {u du : ℝ → ℝ} {nE D Vir : ℝ} (hu : S.IsPairPotential u du) (hu' : S.IsTermwise u)
    (hnE : ∀ v : E3, |quad S.E v| ≤ nE * ‖v‖ ^ 2)
    (hvi : ∀ t, IntegrableOn (fun Q => S.Psi t Q * S.virial du t Q) (S.dom t) volume)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hVir : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q) Vir)
    (iVir : ∀ T, IntervalIntegrable (fun t => ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q) volume 0 T) :
    (∀ t, |S.thermalPower t| ≤ nE * ∫ Q in S.dom t, S.Psi t Q * S.virial du t Q) ∧
    0 ≤ S.toViscosity D ∧ S.toViscosity D ≤ nE / (2 * S.V * frob S.E S.E) * Vir := by
  sorry

/-- Eq. (2.6): simple shear with rate `γ` and a pair potential of finite range `rc < min(Lx,Ly,Lz)/2` with
`|r u'(r)| ≤ W`: the thermal part is at most `n z W/(4γ)`, with `n = N/V` and the mean coordination
number `z = (2/N) ⟨#pairs⟩`. The last part is the same bound written with the Péclet number. -/
theorem thm1_ii_pair (h : S.IsSmoluchowski) (hs : S.IsSoft) (hN : 0 < N) (hc : ∀ t Q, S.cE t Q = 0)
    {γ : ℝ} (hγ : 0 < γ) (hL : S.L = γ • outer (basisVec 0) (basisVec 1))
    (hFt : ∀ t, S.F t = 1 + (γ * t) • outer (basisVec 0) (basisVec 1))
    {u du : ℝ → ℝ} {rc W D Zp : ℝ} (hu : S.IsPairPotential u du) (hrc : 0 < rc)
    (hrange : ∀ r, rc < r → du r = 0) (hrcL : ∀ k, 2 * rc < S.Lb k) (hW : ∀ r > 0, |r * du r| ≤ W)
    (hF : Tendsto (fun T => T⁻¹ * (S.freeEnergy T - S.freeEnergy 0)) atTop (𝓝 0))
    (hD : HasLongTimeAverage S.entropyProd D)
    (hZ : HasLongTimeAverage (fun t => ∫ Q in S.dom t, S.Psi t Q * S.pairCount rc t Q) Zp)
    (iZ : ∀ T, IntervalIntegrable (fun t => ∫ Q in S.dom t, S.Psi t Q * S.pairCount rc t Q) volume 0 T) :
    0 ≤ S.toViscosity D ∧
    S.toViscosity D ≤ (N / S.V) * (2 / N * Zp) * W / (4 * γ) ∧
    ∀ μ ab : ℝ, 0 < μ → 0 < ab → (N / S.V) * (2 / N * Zp) * W / (4 * γ) =
      3 * Real.pi * μ * (N / S.V) * ab ^ 3 * (2 / N * Zp) * (W / S.kT) /
        (2 * (6 * Real.pi * μ * ab ^ 3 * γ / S.kT)) := by
  sorry

end BrownianState

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 1 (iii): the variational principle for weak shear

Everything is at one phase `s` of the cell. Rates are divided by the shear rate `γ`: `cH` is `C : Ê`,
`Udot` is `∂ₜU/γ` and `vH` is `v_aff/γ`. The admissible set may have several components that persist and
carry fixed masses.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace PhaseSlice

variable {N : ℕ} {κ : Type*} [Fintype κ] (S : PhaseSlice N κ)

/-- Eq. (2.10). Let `L_sh` be bounded in the norm `‖·‖_M`, and let the densities satisfy the hypotheses
(a) uniform convergence of `Ψ/Ψ_eq` to 1, (b) convergence of `∇(Ψ/Ψ_eq)/γ` in the weighted `L²` space to a
limit of gradients, (c) `γ⁻¹ ∫ ψ ∂ₜ(Ψ - Ψ_eq) → 0` for every test function, (d) `γ⁻² d(ℱ - ℱ_eq)/dt → 0`, where
`dℱ/dt` is the stress power minus the entropy production and `dℱ_eq/dt` the reversible power. Then the
excess of the stress power over the reversible power, divided by `2V|E|²`, converges, and its limit is the
supremum of the primal quotient over test functions and the minimum of the dual problem over fields. -/
theorem thm1_iii_principle {gd : ℕ → ℝ} {Psi dtPsi : ℕ → Cfg N → ℝ} (h : S.WeakShearFamily gd Psi dtPsi)
    {CL : ℝ} (hL : ∀ f, S.IsTestFamily f → S.shearFun f ^ 2 ≤ CL * S.energyM f)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q ∈ closure S.dom, |Psi n Q / S.PsiEq Q - 1| ≤ ε)
    (hb : ∃ gh : Cfg N → Cfg N, Measurable gh ∧
      IntegrableOn (fun Q => S.PsiEq Q * ⟪gh Q, mulC (S.Mob Q) (gh Q)⟫) S.dom volume ∧
      Tendsto (fun n => ∫ Q in S.dom, S.PsiEq Q * ⟪S.ratioGrad (gd n) (Psi n) Q - gh Q,
        mulC (S.Mob Q) (S.ratioGrad (gd n) (Psi n) Q - gh Q)⟫) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ f, S.IsTestFamily f ∧ ∫ Q in S.dom, S.PsiEq Q * ⟪S.testGrad f Q - gh Q,
        mulC (S.Mob Q) (S.testGrad f Q - gh Q)⟫ ≤ ε)
    (hc : ∀ f, S.IsTestFamily f → Tendsto (fun n => (gd n)⁻¹ *
      ∫ Q in S.dom, f (S.comp Q) Q * (dtPsi n Q - gd n * S.eqDot Q)) atTop (𝓝 0))
    (hd : Tendsto (fun n => (gd n)⁻¹ ^ 2 *
      ((S.power (gd n) (Psi n) - S.production (Psi n)) - gd n * S.reversible)) atTop (𝓝 0)) :
    ∃ val : ℝ,
      Tendsto (fun n => (S.power (gd n) (Psi n) - gd n * S.reversible) /
        (2 * S.V * (gd n ^ 2 * S.e2))) atTop (𝓝 val) ∧
      Tendsto (fun n => S.production (Psi n) / (2 * S.V * (gd n ^ 2 * S.e2))) atTop (𝓝 val) ∧
      IsLUB (insert 0 {q | ∃ f, S.IsTestFamily f ∧ 0 < S.energyM f ∧
        q = S.shearFun f ^ 2 / (2 * S.e2 * S.energyM f)}) val ∧
      IsLeast {I | ∃ q : Cfg N → Cfg N, Measurable q ∧
        IntegrableOn (fun Q => S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫) S.dom volume ∧
        (∀ f, S.IsTestFamily f →
          (S.V)⁻¹ * ∫ Q in S.dom, S.PsiEq Q * ⟪q Q, S.testGrad f Q⟫ = S.shearFun f) ∧
        I = (2 * S.V * S.e2)⁻¹ * ∫ Q in S.dom, S.PsiEq Q * ⟪q Q, mulC (S.Mob Q)⁻¹ (q Q)⟫} val := by
  sorry

end PhaseSlice

/-- The reversible stress has no mean over a period: `∫₀¹ ∑ m_α Z_α'/Z_α ds = 0`, if the shift of the cell after
one period permutes the components, `Z_{π α}(1) = Z_α(0)`, and keeps their masses. -/
theorem thm1_iii_reversible_mean {κ : Type*} [Fintype κ] (Z dZ : κ → ℝ → ℝ) (m : κ → ℝ)
    (perm : Equiv.Perm κ) (hZ : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, 0 < Z k s)
    (hd : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Z k) (dZ k s) (Icc 0 1) s)
    (hc : ∀ k, ContinuousOn (dZ k) (Icc 0 1)) (hper : ∀ k, Z (perm k) 1 = Z k 0)
    (hm : ∀ k, m (perm k) = m k) :
    ∫ s in (0 : ℝ)..1, ∑ k, m k * (dZ k s / Z k s) = 0 := by
  sorry

/-- The period average: under uniform integrability in the phase the limit `γ → 0` of the averaged excess is
the average of the limits. -/
theorem thm1_iii_period_average {X : ℕ → ℝ → ℝ} {val : ℝ → ℝ}
    (hlim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), Tendsto (fun n => X n s) atTop (𝓝 (val s)))
    (hmeas : ∀ n, AEStronglyMeasurable (X n) (volume.restrict (Icc (0 : ℝ) 1)))
    (hui : UnifIntegrable X 1 (volume.restrict (Icc (0 : ℝ) 1)))
    (hbd : ∃ C, ∀ n, eLpNorm (X n) 1 (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal C) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..1, X n s) atTop (𝓝 (∫ s in (0 : ℝ)..1, val s)) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (iv): separated clusters of spheres
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The viscosity of separated clusters stays bounded: with one universal constant,
`μ_eff ≤ C₀ (1 + D/d)⁴ μ₀`, for all numbers of spheres, all gaps inside the clusters, all radii and all
slip lengths. -/
theorem thm2_iv_clusters :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {N : ℕ} (S : SphereCell N) {κ : Type} (cl : Fin N → κ)
      (s : Fin N → Fin 3 → ℤ) (D d μ : ℝ) (sl : Fin N → ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
      (tr : Fin N → E3 → E3) (Vel om : Fin N → E3),
      0 ≤ D → 0 < d → 0 < μ → (∀ i, 0 ≤ sl i) → IsStrainRate E → S.IsClustered cl s D d →
      S.IsSlipFlow μ sl E ut Gt tr Vel om →
      S.slipViscosity μ sl E Gt tr Vel om ≤ C₀ * (1 + D / d) ^ 4 * μ := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (ii): the edge count has no converse in periodic networks
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- A winding triangle: three spheres with six gaps, two between each pair (one of them shifted by a lattice
vector). No set of spheres carries more than `3|T| - 3` gaps, and still there is a one-dimensional space of
balanced forces, and the force bound is positive for the strain rate `diag(1, -1/2, -1/2)`. All lenses are
disjoint. -/
theorem thm2_ii_no_converse : ∃ K : Network 3 (Fin 6), K.LensesDisjoint ∧
    (∀ T : Finset (Fin 3), T.Nonempty →
      (Finset.univ.filter fun e => K.src e ∈ T ∧ K.tgt e ∈ T).card ≤ 3 * T.card - 3) ∧
    Module.finrank ℝ (LinearMap.ker (K.inc).mulVecLin) = 1 ∧
    ∃ f : Fin 6 → ℝ, (K.inc) *ᵥ f = 0 ∧
      0 < f ⬝ᵥ K.elong (Matrix.diagonal ![1, -1 / 2, -1 / 2]) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (iii): the exact resistance of two spheres with fixed slip
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace Gap

variable (g : Gap)

/-- The hoop strain: whatever the slip, the fluid that leaves the gap stretches around the axis. The
diagonal part of the strain in cylindrical directions dissipates at least
`(3π/2) μ ∫₀ᴿ r/H(r) dr`. -/
theorem hoop_floor {μ : ℝ} (hμ : 0 < μ) {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) :
    3 * Real.pi * μ / 2 * ∫ s in (0 : ℝ)..g.R, s / g.H s ≤ dissip μ g.lens G := by
  sorry

end Gap

/-- The exact resistance at fixed equal slip `b > 0`: its lower limit divided by `ln (a_hm/h)` is at
least `π μ a_hm²/(2b) + 3π μ a_hm/4`. -/
theorem thm2_iii_exact {ai aj μ b : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : Gap) (Rex : ℝ), g.ai = ai → g.aj = aj → g.h ≤ δ → g.h < g.ahm →
      g.IsExactResistance μ b Rex →
      Real.pi * μ * g.ahm ^ 2 / (2 * b) + 3 * Real.pi * μ * g.ahm / 4 - ε ≤
        Rex / Real.log (g.ahm / g.h) := by
  sorry

/-- The capture ceiling: at fixed equal slip the family of stress fields reaches in the limit at most
the fraction `(1 + 3b/(2 a_hm))⁻¹ < 1` of the exact resistance. -/
theorem thm2_iii_capture {ai aj μ b rho R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b)
    (h0 : 0 < rho) (h1 : rho < 1) (hR0 : 0 < R0) (X : Cutoff) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : Gap) (q : g.Profile) (Rex : ℝ), g.ai = ai → g.aj = aj → g.h ≤ δ →
      R0 ≤ g.R → g.R ≤ (1 - rho) * min ai aj → q.IsHocking X b → g.IsExactResistance μ b Rex →
      q.resistance μ b b / Rex ≤ (1 + 3 * b / (2 * g.ahm))⁻¹ + ε ∧ (1 + 3 * b / (2 * g.ahm))⁻¹ < 1 := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (ii) and (iv): the linear algebra of the network bound
-/

namespace SuspensionViscosity

open Set

open scoped Matrix

section LinearAlgebra

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [DecidableEq m]

/-- Every real matrix has exactly one Moore--Penrose inverse. -/
theorem existsUnique_moorePenrose (A : Matrix m ι ℝ) : ∃! X, IsMoorePenrose A X := by
  sorry

/-- The projected resistance is symmetric and positive semidefinite, and its quadratic form is the
largest value of `2 f·d - ∑ f_e²/ρ_e` over the balanced forces `B f = 0`. It is positive exactly if
`d` is not in the range of `Bᵀ`. -/
theorem projResistance_max (B : Matrix m ι ℝ) (ρ : ι → ℝ) (hρ : ∀ e, 0 < ρ e) (X : Matrix m m ℝ)
    (hX : IsMoorePenrose (B * Matrix.diagonal ρ * Bᵀ) X) (d : ι → ℝ) :
    (projResistance B ρ X).PosSemidef ∧
    IsGreatest {q | ∃ f : ι → ℝ, B *ᵥ f = 0 ∧ q = 2 * (f ⬝ᵥ d) - ∑ e, f e ^ 2 / ρ e}
      (d ⬝ᵥ (projResistance B ρ X *ᵥ d)) ∧
    0 ≤ d ⬝ᵥ (projResistance B ρ X *ᵥ d) ∧
    (0 < d ⬝ᵥ (projResistance B ρ X *ᵥ d) ↔ d ∉ range (Bᵀ).mulVec) ∧
    (d ∉ range (Bᵀ).mulVec ↔ ∃ f : ι → ℝ, B *ᵥ f = 0 ∧ f ⬝ᵥ d ≠ 0) := by
  sorry

end LinearAlgebra

namespace Network

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Network N ι)

/-- One-sided Maxwell count: if a nonempty set `T` of spheres carries more than `3|T| - 3` edges,
there are balanced forces, at least `|E(T)| - (3|T| - 3)` independent ones. -/
theorem thm2_ii_maxwell (T : Finset (Fin N)) (hT : T.Nonempty) :
    ((Finset.univ.filter fun e => K.src e ∈ T ∧ K.tgt e ∈ T).card : ℤ) - (3 * T.card - 3) ≤
      Module.finrank ℝ (LinearMap.ker (K.inc).mulVecLin) := by
  sorry

/-- A single shifted self-edge is balanced by itself. -/
theorem thm2_ii_selfEdge (e : ι) (h : K.src e = K.tgt e) :
    (K.inc) *ᵥ (Pi.single e 1) = 0 := by
  sorry

/-- For a network without winding, `n_e ℓ_e = y_{tgt e} - y_{src e}` for some lifted positions `y` of the
spheres, the elongations lie in the range of `Bᵀ`, so the bound vanishes. This covers every union of
finite clusters that do not wind around the cell. -/
theorem thm2_iv_nonwinding (E : M3) (hE : Eᵀ = E) (y : Fin N → E3)
    (hy : ∀ e, K.branch e = y (K.tgt e) - y (K.src e)) :
    K.elong E ∈ range ((K.inc)ᵀ).mulVec := by
  sorry

/-- For a forest there are no balanced forces at all. A forest is given by an order of its edges in
which every edge has an endpoint that no later edge and not the edge itself twice uses. -/
theorem thm2_iv_forest (ord : ι → ℕ) (hinj : Function.Injective ord) (leaf : ι → Fin N)
    (hleaf : ∀ e, (leaf e = K.src e ∧ leaf e ≠ K.tgt e) ∨ (leaf e = K.tgt e ∧ leaf e ≠ K.src e))
    (hlater : ∀ e e', ord e < ord e' → leaf e ≠ K.src e' ∧ leaf e ≠ K.tgt e') :
    (∀ f : ι → ℝ, (K.inc) *ᵥ f = 0 → f = 0) ∧ ∀ d : ι → ℝ, d ∈ range ((K.inc)ᵀ).mulVec := by
  sorry

/-- The kinked chain: two spheres joined to a periodic chain by two edges. If the two directions are
linearly independent, there are no balanced forces and the bound vanishes for every strain rate,
although the chain winds around the cell. If the chain is straight, `n_1 = n_2`, equal forces are
balanced. -/
theorem thm2_iv_chain (K : Network 2 (Fin 2)) (hs : ∀ e, K.src e = e) (ht : ∀ e, K.tgt e = 1 - e) :
    (LinearIndependent ℝ (K.dir) → (∀ f : Fin 2 → ℝ, (K.inc) *ᵥ f = 0 → f = 0) ∧
      ∀ d : Fin 2 → ℝ, d ∈ range ((K.inc)ᵀ).mulVec) ∧
    (K.dir 0 = K.dir 1 → (K.inc) *ᵥ (fun _ => 1) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (K.inc).mulVecLin) = 1) := by
  sorry

end Network

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (iii): narrow gaps, with and without slip
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace HockingAux

/- Uniform bounds for scalar functions on an arbitrary index set. -/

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
  sorry

/-- Fixed equal slip lengths `b > 0` on a lens of fixed size:
`R_lb = (π μ a_hm² / (2b)) (ln (6b/h) + O(1))`. -/
theorem thm2_iii_fixed_slip {ai aj μ rho b R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < rho) (h1 : rho < 1) (hb : 0 < b) (hR0 : 0 < R0) (X : Cutoff) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj → g.h ≤ δ → R0 ≤ g.R →
      g.R ≤ (1 - rho) * min ai aj → q.IsHocking X b →
      |q.resistance μ b b - Real.pi * μ * g.ahm ^ 2 / (2 * b) * Real.log (6 * b / g.h)| ≤ C := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (i): the explicit stress field in the gap between two spheres
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

variable {g : Gap} (q : g.Profile)

/-- The field is symmetric, bounded and square integrable on the lens, and its compliance is finite
and positive for all slip lengths. -/
theorem thm2_i_regular :
    (∀ x, (q.stress x)ᵀ = q.stress x) ∧
    (∃ C, ∀ x, g.r x ≤ g.R → |g.z x| ≤ g.h + g.ai + g.aj → ∀ i j, |q.stress x i j| ≤ C) ∧
    MeasurableSet g.lens ∧ volume g.lens < ⊤ ∧
    (∀ i j, MemLp (fun x => q.stress x i j) 2 (volume.restrict g.lens)) ∧
    ∀ μ bi bj, 0 < μ → 0 ≤ bi → 0 ≤ bj → 0 < q.compliance μ bi bj := by
  sorry

/-- Exact equilibrium: `∇·σ = 0` at every point of the lens, also on the axis. The divergence is taken in
an orthonormal frame whose last vector is the axis `n`, because `σ_zz` contains `P''` and is
differentiated along the axis only. -/
theorem thm2_i_equilibrium {x : E3} (hx : x ∈ g.lens)
    (v : OrthonormalBasis (Fin 3) ℝ E3) (hv : v 2 = g.n) :
    (∀ j, LineDifferentiableAt ℝ (fun y => mulV (q.stress y) (v j)) x (v j)) ∧
    ∑ j, lineDeriv ℝ (fun y => mulV (q.stress y) (v j)) x (v j) = 0 := by
  sorry

/-- No traction on the rim `r = R`. -/
theorem thm2_i_rim {x : E3} (hx : g.r x = g.R) :
    mulV (q.stress x) ((g.r x)⁻¹ • g.rad x) = 0 := by
  sorry

/-- The pressure `-P(r)` cancels from the tangential traction on every surface: only
`σ + P I` contributes. -/
theorem thm2_i_cancellation (nu : E3) (hnu : ‖nu‖ = 1) (x : E3) :
    q.tanTraction nu x =
      mulV (q.stress x + q.P (g.r x) • (1 : M3)) nu
        - ⟪mulV (q.stress x + q.P (g.r x) • (1 : M3)) nu, nu⟫ • nu := by
  sorry

/-- The exact energy per area for the canonical surface halfway between the spheres: the term that is
odd in `ζ` drops out. -/
theorem thm2_i_energy_density {s : ℝ} (hs : s ∈ Ioo 0 g.R) (hz : ∀ t ∈ Icc 0 g.R, q.zm t = g.zmid t) :
    ∫ zt in (-(g.H s / 2))..(g.H s / 2),
        (2 * zt ^ 2 * q.dP s ^ 2 +
          1 / 6 * (zt ^ 2 * q.lap s - 2 * zt * q.dzm s * q.dP s) ^ 2) =
      1 / 6 * g.H s ^ 3 * (1 + 1 / 3 * q.dzm s ^ 2) * q.dP s ^ 2
        + 1 / 480 * g.H s ^ 5 * q.lap s ^ 2 ∧
    ∀ x : E3, g.r x = s → frob (devPart (q.stress x)) (devPart (q.stress x)) =
      2 * q.zeta x ^ 2 * q.dP s ^ 2 +
        1 / 6 * (q.zeta x ^ 2 * q.lap s - 2 * q.zeta x * q.dzm s * q.dP s) ^ 2 := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (i): forces and torques of the stress field on the two spheres
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

variable {g : Gap} (q : g.Profile)

/-- The forces on the two spheres are `-F n` and `+F n`, along the line of centers. The unit normals
point out of the spheres. -/
theorem thm2_i_force (k : Fin 3) :
    sphereInt g.ci g.ai (g.capi.indicator fun x => mulV (q.stress x) ((g.ai)⁻¹ • (x - g.ci)) k) =
      -q.force * g.n k ∧
    sphereInt g.cj g.aj (g.capj.indicator fun x => mulV (q.stress x) ((g.aj)⁻¹ • (x - g.cj)) k) =
      q.force * g.n k := by
  sorry

/-- The torques about both centers vanish. -/
theorem thm2_i_torque (k : Fin 3) :
    sphereInt g.ci g.ai (g.capi.indicator fun x =>
      cross3 (x - g.ci) (mulV (q.stress x) ((g.ai)⁻¹ • (x - g.ci))) k) = 0 ∧
    sphereInt g.cj g.aj (g.capj.indicator fun x =>
      cross3 (x - g.cj) (mulV (q.stress x) ((g.aj)⁻¹ • (x - g.cj))) k) = 0 := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (ii): the lower bound for the viscosity by force chains
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace Network

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Network N ι)

/-- Eq. (2.13): for every choice of admissible profiles the balanced forces bound the viscosity from
below, at every finite gap width and all slip lengths. `X` is the Moore--Penrose inverse of
`B R Bᵀ`. -/
theorem thm2_ii_network (hd : K.LensesDisjoint) (q : ∀ e, (K.gap e).Profile) {μ : ℝ} (hμ : 0 < μ)
    {sl : Fin N → ℝ} (hsl : ∀ i, 0 ≤ sl i) {E : M3} (hE : IsStrainRate E) {ut : E3 → E3}
    {Gt : E3 → M3} {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsSlipFlow μ sl E ut Gt tr Vel om) (X : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ)
    (hX : IsMoorePenrose (K.inc * Matrix.diagonal
      (fun e => (q e).resistance μ (sl (K.src e)) (sl (K.tgt e))) * (K.inc)ᵀ) X) :
    let ρ := fun e => (q e).resistance μ (sl (K.src e)) (sl (K.tgt e))
    let bound := K.elong E ⬝ᵥ (projResistance K.inc ρ X *ᵥ K.elong E)
    (∀ e, 0 < ρ e) ∧
    IsGreatest {s | ∃ f : ι → ℝ, K.inc *ᵥ f = 0 ∧
      s = 2 * (f ⬝ᵥ K.elong E) - ∑ e, f e ^ 2 / ρ e} bound ∧
    0 ≤ bound ∧ (0 < bound ↔ K.elong E ∉ range ((K.inc)ᵀ).mulVec) ∧
    bound ≤ 2 * K.V * K.slipViscosity μ sl E Gt tr Vel om * frob E E := by
  sorry

/-- Without slip the bound combines with the harmonic bound `μ₀ (1 - φ)⁻¹`. -/
theorem thm2_ii_noslip_floor {μ : ℝ} (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) {ut : E3 → E3}
    {Gt : E3 → M3} {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsSlipFlow μ (fun _ => 0) E ut Gt tr Vel om) :
    μ * (1 - K.phi)⁻¹ ≤ K.slipViscosity μ (fun _ => 0) E Gt tr Vel om := by
  sorry

end Network

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (iii): narrow gaps, with and without slip

The radii are fixed and the width `h` of the gap tends to zero. Limits are written with `ε` and `δ`,
uniformly in the position of the gap and in the radius `R` of the lens within the stated range.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace Gap

variable (g : Gap)

/-- The three profiles exist for every gap. -/
theorem thm2_iii_profiles_exist (X : Cutoff) :
    (∃ q : g.Profile, q.IsReynolds) ∧ (∀ b, 0 ≤ b → ∃ q : g.Profile, q.IsHocking X b) ∧
    ∀ bi bj, 0 ≤ bi → 0 ≤ bj → ∃ q : g.Profile, q.IsVinogradova X bi bj := by
  sorry

end Gap

/-- Eq. (2.14), no slip: `h R_lb → (3π/2) μ a_hm²`, Reynolds' law, if `R / √(a_hm h) → ∞` and `R` keeps
a fixed margin from the smaller radius. -/
theorem thm2_iii_reynolds {ai aj μ rho : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (h0 : 0 < rho)
    (h1 : rho < 1) : ∀ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj →
      g.h ≤ δ → M * Real.sqrt (g.ahm * g.h) ≤ g.R → g.R ≤ (1 - rho) * min ai aj → q.IsReynolds →
      |g.h * q.resistance μ 0 0 / (3 * Real.pi / 2 * μ * g.ahm ^ 2) - 1| ≤ ε := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (ii): with slip the viscosity can lie below the harmonic bound
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace Pointwise

/-! ### Periodic images -/

/-! ### Integrals over the fluid part of the cell -/

/-! ### The mean value -/

/-! ### The trial flow -/

/-- With positive slip the bound `μ₀ (1 - φ)⁻¹` can fail: for all large `d` there are two unit spheres
at distance `d` in a cubic cell of side `4d²`, with slip length `d⁵`, and an admissible flow whose
dissipation is below that of the bound. So every Stokes flow with slip in this cell has a viscosity
below `μ₀ (1 - φ)⁻¹`. -/
theorem thm2_ii_slip_counterexample :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ S : SphereCell 2, (∀ i, S.a i = 1) ∧ S.V = 64 * d ^ 6 ∧
      ‖S.c 1 - S.c 0‖ = d ∧ ∃ E : M3, IsStrainRate E ∧
      (∃ ut Gt tr Vel om, S.IsSlipField (fun _ => d ^ 5) E ut Gt tr Vel om ∧
        S.slipViscosity 1 (fun _ => d ^ 5) E Gt tr Vel om < (1 - S.phi)⁻¹) ∧
      ∀ μ > 0, ∀ ut Gt tr Vel om, S.IsSlipFlow μ (fun _ => d ^ 5) E ut Gt tr Vel om →
        S.slipViscosity μ (fun _ => d ^ 5) E Gt tr Vel om < μ * (1 - S.phi)⁻¹ := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 2 (iii): narrow gaps, with and without slip

The radii are fixed and the width `h` of the gap tends to zero. Limits are written with `ε` and `δ`,
uniformly in the position of the gap and in the radius `R` of the lens within the stated range.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- Unequal slip lengths: the shifted surface minimizes the leading quadratic form pointwise, and its
minimum is Vinogradova's permeability. -/
theorem thm2_iii_permeability {bi bj H : ℝ} (hbi : 0 ≤ bi) (hbj : 0 ≤ bj) (hH : 0 < H) :
    IsLeast {k | ∃ t : ℝ, k = (∫ zt in (-(H / 2) - t)..(H / 2 - t), zt ^ 2)
        + bi * (-(H / 2) - t) ^ 2 + bj * (H / 2 - t) ^ 2} (Gap.permeability bi bj H) ∧
      (∫ zt in (-(H / 2) - H / 2 * ((bj - bi) / (H + bi + bj)))..(H / 2 -
          H / 2 * ((bj - bi) / (H + bi + bj))), zt ^ 2)
        + bi * (-(H / 2) - H / 2 * ((bj - bi) / (H + bi + bj))) ^ 2
        + bj * (H / 2 - H / 2 * ((bj - bi) / (H + bi + bj))) ^ 2 = Gap.permeability bi bj H := by
  sorry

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
  sorry

/-- Two fixed positive slip lengths: the bound grows only like a logarithm,
`R_lb = (π μ a_hm² (b_i + b_j) / (4 b_i b_j)) ln (1/h) + O(1)`. -/
theorem thm2_iii_two_slip {ai aj μ rho bi bj R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ)
    (h0 : 0 < rho) (h1 : rho < 1) (hbi : 0 < bi) (hbj : 0 < bj) (hR0 : 0 < R0) (X : Cutoff) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj → g.h ≤ δ → R0 ≤ g.R →
      g.R ≤ (1 - rho) * min ai aj → q.IsVinogradova X bi bj →
      |q.resistance μ bi bj -
        Real.pi * μ * g.ahm ^ 2 * (bi + bj) / (4 * bi * bj) * Real.log (1 / g.h)| ≤ C := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 3 (iii): the flow inside a sphere, steady drops, and flat layers
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- Eq. (2.22): inside a sphere without flow through its surface (up to a translation `Vb`) the mean
dissipation is at least `2 (25/6) μ_d |E_d|²`, with equality exactly for Taylor's flow plus a rigid
motion. -/
theorem thm3_iii_ball {a mud : ℝ} (ha : 0 < a) (hmu : 0 < mud) {u : E3 → E3} {G : E3 → M3}
    {tr : E3 → E3} (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0) :
    2 * (25 / 6 * mud) * frob (meanStrain a G) (meanStrain a G) ≤
      (vol (Metric.ball (0 : E3) a))⁻¹ * dissip mud (Metric.ball (0 : E3) a) G ∧
    (2 * (25 / 6 * mud) * frob (meanStrain a G) (meanStrain a G) =
        (vol (Metric.ball (0 : E3) a))⁻¹ * dissip mud (Metric.ball (0 : E3) a) G ↔
      ∃ om : E3, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)),
        u x = Vb + cross3 om x + taylorFlow a (meanStrain a G) x) := by
  sorry

/-- Taylor's flow is itself admissible with mean strain `E`, so the constant `25/6` is attained for
every traceless symmetric `E`. -/
theorem thm3_iii_ball_attained {a mud : ℝ} (ha : 0 < a) (hmu : 0 < mud) {E : M3} (hs : Eᵀ = E)
    (ht : E.trace = 0) :
    ∃ G tr, IsBallField a (taylorFlow a E) G tr ∧
      (∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
        ⟪tr (nu : E3), (nu : E3)⟫ = 0) ∧ meanStrain a G = E ∧
      (vol (Metric.ball (0 : E3) a))⁻¹ * dissip mud (Metric.ball (0 : E3) a) G =
        2 * (25 / 6 * mud) * frob E E := by
  sorry

/-- Steady drops that keep their shape: the normal velocity of the flow on every drop is that of a rigid
motion. The flow has the least dissipation among all fields with this property, and it is the only
minimizer up to fields without strain in the viscous region. -/
theorem thm3_iii_steady {N : ℕ} (S : DropCell N) {μ lam ga : ℝ} (hμ : 0 < μ) (hl : 0 ≤ lam) {L : M3}
    {ut vt : E3 → E3} {Gt Gv : E3 → M3} {tr trv : Fin N → E3 → E3} {W Om W' Om' : Fin N → E3}
    (hu : S.IsEmulsionFlow μ lam ga L ut Gt tr)
    (hsu : ∀ i, ∀ᵐ x ∂(S.area i), ⟪mulV L x + tr i x - W i - cross3 (Om i) x, S.n i x⟫ = 0)
    (hv : S.IsPerField vt Gv trv)
    (hsv : ∀ i, ∀ᵐ x ∂(S.area i), ⟪mulV L x + trv i x - W' i - cross3 (Om' i) x, S.n i x⟫ = 0) :
    S.diss μ lam (fun x => L + Gv x) =
      S.diss μ lam (fun x => L + Gt x) + S.diss μ lam (fun x => Gv x - Gt x) ∧
    S.diss μ lam (fun x => L + Gt x) ≤ S.diss μ lam (fun x => L + Gv x) := by
  sorry

/-! ## Flat layers -/

/-- Eq. (2.23): the flow of the layers. The velocity `w(y) = ∫₀ʸ slope` is `γ y` plus a periodic function,
the shear stress `μ(y) w'(y)` is the same constant `μ_Reuss γ` in both phases, and the mean dissipation
per volume is `μ_Reuss γ²`. So the layers attain the floor of Reuss. -/
theorem thm3_iii_layers {μ φ lam gd Ly : ℝ} (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam)
    (hgd : 0 < gd) (hLy : 0 < Ly) :
    (∀ y, (∫ s in (0 : ℝ)..(y + Ly), layerSlope μ φ lam gd Ly s) - gd * (y + Ly) =
      (∫ s in (0 : ℝ)..y, layerSlope μ φ lam gd Ly s) - gd * y) ∧
    (∀ y, (if Int.fract (y / Ly) < φ then lam * μ else μ) * layerSlope μ φ lam gd Ly y =
      muReuss μ φ lam * gd) ∧
    Ly⁻¹ * (∫ y in (0 : ℝ)..Ly, (if Int.fract (y / Ly) < φ then lam * μ else μ) *
      layerSlope μ φ lam gd Ly y ^ 2) = muReuss μ φ lam * gd ^ 2 := by
  sorry

/-- The floor of Reuss lies strictly below Oldroyd's formula for all viscosity ratios, and strictly below
the two-phase bound of Hashin and Shtrikman if the viscosities differ; for `lam < 1` it lies below
`μ₀`. -/
theorem thm3_iii_compare {μ φ lam : ℝ} (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam) :
    muReuss μ φ lam < muOldroyd μ φ lam ∧
    (lam ≠ 1 → muReuss μ φ lam < muHSm μ φ lam) ∧ (lam < 1 → muReuss μ φ lam < μ) ∧
    muOldroyd μ φ lam = muHSm μ φ (25 / 6 * lam + 8 / 3) ∧
    muHSm μ φ 1 = μ ∧ muHSm μ φ 0 = 0 ∧
    betaC μ φ lam ^ 2 = 2 * (muVoigt μ φ lam - muReuss μ φ lam) ∧
    betaC μ φ 1 = 0 ∧ betaC μ φ 0 = Real.sqrt (2 * μ * (1 - φ)) := by
  sorry

/-- The two limits of the constant do not commute: first `lam → 0`, then `φ → 0` gives `√(2μ₀)`, the
other order gives `0`. -/
theorem thm3_ii_beta_limits {μ : ℝ} (hμ : 0 < μ) :
    (∀ φ ∈ Ioo (0 : ℝ) 1, Tendsto (fun lam => betaC μ φ lam) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * μ * (1 - φ))))) ∧
    Tendsto (fun φ => Real.sqrt (2 * μ * (1 - φ))) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * μ))) ∧
    ∀ lam > 0, Tendsto (fun φ => betaC μ φ lam) (𝓝[>] 0) (𝓝 0) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 3 (iii): flat layers in three dimensions attain the floor of Reuss
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- Layers parallel to the flow plane in simple shear `γ y e_x`: a periodic Lipschitz fluctuation solves the
Stokes equation of the two-phase medium weakly, does not cross the flat interfaces, and its mean dissipation
per volume is `2 μ_Reuss |E|²`. So the floor of Reuss is attained. -/
theorem thm3_iii_sheet {μ φ lam gd : ℝ} (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam)
    (hgd : 0 < gd) :
    let L : M3 := gd • outer (basisVec 0) (basisVec 1)
    ∃ (ut : E3 → E3) (Gt : E3 → M3), IsH1Per cubeBasis ut Gt ∧ IsSolenoidal Gt ∧ Continuous ut ∧
      (∀ x, (mulV L x + ut x) 1 = 0) ∧
      (∀ v G, IsH1Per cubeBasis v G → IsSolenoidal G →
        ∫ x in cell cubeBasis, 2 * sheetVisc μ φ lam x * frob (symPart (L + Gt x)) (symPart (G x)) = 0) ∧
      (vol (cell cubeBasis))⁻¹ * (∫ x in cell cubeBasis,
          2 * sheetVisc μ φ lam x * frob (symPart (L + Gt x)) (symPart (L + Gt x))) =
        2 * muReuss μ φ lam * frob (symPart L) (symPart L) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 3 (i) and (ii): the splitting of the dissipation and the ceiling for surface tension
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

namespace DropCell

variable {N : ℕ} (S : DropCell N) {μ lam ga : ℝ} {L : M3} {ue ug : E3 → E3} {Ge Gg : E3 → M3}
  {tre trg : Fin N → E3 → E3}

/-- The flow of the emulsion is the sum of the flow without surface tension and the relaxation flow. -/
theorem thm3_i_superposition (hμ : 0 < μ) (hl : 0 ≤ lam) (he : S.IsAffineFlow μ lam L ue Ge tre)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) :
    S.IsEmulsionFlow μ lam ga L (fun x => ue x + ug x) (fun x => Ge x + Gg x)
      (fun i x => tre i x + trg i x) ∧
    ∀ ut Gt tr, S.IsEmulsionFlow μ lam ga L ut Gt tr →
      ∀ᵐ x ∂(volume.restrict (cell S.b)), S.visc μ lam x ≠ 0 →
        symPart (Gt x) = symPart (Ge x + Gg x) := by
  sorry

/-- Eq. (2.16): orthogonality and the energy identities, at one instant. -/
theorem thm3_i_energy (hμ : 0 < μ) (hl : 0 ≤ lam) (hL : L.trace = 0)
    (he : S.IsAffineFlow μ lam L ue Ge tre) (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) :
    let QE := S.areaRate (withAffine L tre)
    let Qg := S.areaRate trg
    S.form μ lam (fun x => L + Ge x) Gg = 0 ∧
    frob (S.stress μ lam ga L (fun x => Ge x + Gg x)) (symPart L) =
      S.diss μ lam (fun x => L + Ge x) + S.diss μ lam Gg + ga * (QE + Qg) ∧
    frob (S.capillaryStress μ lam ga Gg) (symPart L) = S.diss μ lam Gg + ga * (QE + Qg) ∧
    frob (S.capillaryStress μ lam ga Gg) (symPart L) = ga * QE ∧
    S.diss μ lam Gg = -ga * Qg ∧ 0 ≤ S.diss μ lam Gg := by
  sorry

/-- The floor of Reuss for the flow without surface tension. -/
theorem thm3_i_reuss (_hN : 0 < N) (hμ : 0 < μ) (hl : 0 ≤ lam) (hE : IsStrainRate (symPart L))
    (he : S.IsAffineFlow μ lam L ue Ge tre) :
    2 * muReuss μ S.phi lam * frob (symPart L) (symPart L) ≤ S.diss μ lam (fun x => L + Ge x) := by
  sorry

/-- Eq. (2.18): the dissipation of the relaxation flow is the largest value of (work of the curvature on
a test field)² divided by its dissipation. Only the deviation of the curvature from its mean over each
drop counts. The first part is the inequality without a quotient, so it also covers test fields without
dissipation and the case `𝒟(u_γ) = 0`. -/
theorem thm3_i_curvature (hμ : 0 < μ) (hl : 0 ≤ lam) (hga : 0 < ga)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) :
    (∀ v G tr, S.IsPerField v G tr →
      (ga * (S.V)⁻¹ * ∑ i, ∫ x, (S.kap i x -
          ((S.area i univ).toReal)⁻¹ * ∫ y, S.kap i y ∂(S.area i)) * ⟪tr i x, S.n i x⟫ ∂(S.area i)) ^ 2 ≤
        S.diss μ lam Gg * S.diss μ lam G) ∧
    (S.diss μ lam Gg ≠ 0 → IsGreatest {q | ∃ v G tr, S.IsPerField v G tr ∧ S.diss μ lam G ≠ 0 ∧
      q = (ga * (S.V)⁻¹ * ∑ i, ∫ x, (S.kap i x -
          ((S.area i univ).toReal)⁻¹ * ∫ y, S.kap i y ∂(S.area i)) * ⟪tr i x, S.n i x⟫ ∂(S.area i)) ^ 2 /
        S.diss μ lam G} (S.diss μ lam Gg)) := by
  sorry

/-- The relaxation flow has no dissipation exactly if the curvature is constant on every drop. The
direction from left to right uses the classical lifting of a normal velocity: every smooth function with
mean zero on the surface of one drop is the normal velocity of a divergence-free periodic field that has
no normal velocity on the other drops (Bogovskii's operator, Galdi 2011). -/
theorem thm3_i_rest (hμ : 0 < μ) (hl : 0 ≤ lam) (hga : 0 < ga)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg)
    (lifting : ∀ (i : Fin N) (φ : E3 → ℝ), ContDiff ℝ ∞ φ → ∫ x, φ x ∂(S.area i) = 0 →
      ∃ v G tr, S.IsPerField v G tr ∧ (∀ᵐ x ∂(S.area i), ⟪tr i x, S.n i x⟫ = φ x) ∧
        ∀ j ≠ i, ∀ᵐ x ∂(S.area j), ⟪tr j x, S.n j x⟫ = 0) :
    S.diss μ lam Gg = 0 ↔ ∀ i, ∃ k : ℝ, ∀ᵐ x ∂(S.area i), S.kap i x = k := by
  sorry

/-- At fixed geometry the dissipation of the relaxation flow is quadratic in the surface tension, so
`Δμ_γ = O(Ca⁻²)`. -/
theorem thm3_i_quadratic (hμ : 0 < μ) (hl : 0 ≤ lam) (hga : ga ≠ 0) (ga' : ℝ)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) {ug' : E3 → E3} {Gg' : E3 → M3}
    {trg' : Fin N → E3 → E3} (hg' : S.IsCapillaryFlow μ lam ga' ug' Gg' trg') :
    S.diss μ lam Gg' = (ga' / ga) ^ 2 * S.diss μ lam Gg := by
  sorry

/-- Eq. (2.20): both phases together bound the viscous part of the capillary stress. -/
theorem thm3_ii_beta (hμ : 0 < μ) (hl : 0 ≤ lam) (hN : 0 < N)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) :
    normF (S.capillaryStress μ lam ga Gg - S.capStress ga) ≤
      betaC μ S.phi lam * Real.sqrt (S.diss μ lam Gg) := by
  sorry

/-- The orientation tensor is positive semidefinite with trace `Q`. This gives the two inequalities for
the capillary shear stress and the normal stress differences. -/
theorem thm3_ii_elliptope (_hN : 0 < N) (hga : 0 < ga) :
    (S.orient).PosSemidef ∧ S.orient.trace = S.Q ∧
    (let C := S.capStress ga
     let N1 := C 0 0 - C 1 1
     let N2 := C 1 1 - C 2 2
     (C 0 1) ^ 2 ≤ (ga * S.Q / 3 - (2 * N1 + N2) / 3) * (ga * S.Q / 3 + (N1 - N2) / 3) ∧
     -(ga * S.Q) ≤ N1 + 2 * N2 ∧
     (2 * C 0 1 / (ga * S.Q)) ^ 2 + (N1 / (ga * S.Q)) ^ 2 ≤ (1 - S.orient 2 2 / S.Q) ^ 2 ∧
     (1 - S.orient 2 2 / S.Q) ^ 2 ≤ 1) := by
  sorry

/-- Eq. (2.19), equal viscosities in simple shear `L = γ e_x ⊗ e_y` at an instant without change of the
area: the capillary shear stress is the dissipation divided by the shear rate, so it obeys the same
inequalities, and `Δμ_γ ≤ γ_s Q / (2γ)`. -/
theorem thm3_ii_equal_viscosity (hμ : 0 < μ) (hga : 0 < ga) {gd : ℝ} (hgd : 0 < gd)
    (he : S.IsAffineFlow μ 1 (gd • outer (basisVec 0) (basisVec 1)) ue Ge tre)
    (hg : S.IsCapillaryFlow μ 1 ga ug Gg trg)
    (hQ : S.areaRate (withAffine (gd • outer (basisVec 0) (basisVec 1)) tre) + S.areaRate trg = 0) :
    S.diss μ 1 Gg / gd = S.capStress ga 0 1 ∧
    S.diss μ 1 Gg / gd ^ 2 ≤ ga * S.Q / (2 * gd) := by
  sorry

end DropCell

namespace EmulsionHistory

variable {N : ℕ} (H : EmulsionHistory N)

/-- Eq. (2.17): if the area does not change on average, `μ_eff = ⟨μ_visc⟩ + Δμ_γ` with `Δμ_γ ≥ 0`, and
`μ_eff ≥ ⟨μ_visc⟩ ≥ μ_Reuss`. -/
theorem thm3_i_partition (hN : 0 < N) {P DE DG : ℝ} (hP : HasLongTimeAverage H.power P)
    (hE : HasLongTimeAverage H.dissE DE) (hG : HasLongTimeAverage H.dissG DG)
    (hQ : HasLongTimeAverage H.Qdot 0)
    (iE : ∀ T, IntervalIntegrable H.dissE volume 0 T) (iG : ∀ T, IntervalIntegrable H.dissG volume 0 T)
    (iQ : ∀ T, IntervalIntegrable H.Qdot volume 0 T) :
    H.toViscosity P = H.toViscosity DE + H.toViscosity DG ∧ 0 ≤ H.toViscosity DG ∧
    H.toViscosity DE ≤ H.toViscosity P ∧ muReuss H.μ H.phi H.lam ≤ H.toViscosity DE := by
  sorry

/-- Eq. (2.21): the ceiling for the effect of surface tension at every viscosity ratio, bubbles included,
in terms of the mean power `S_cap = ⟨Σ^cap : E⟩`, and `S_cap ≤ γ ⟨Q⟩ ‖E‖_op`. -/
theorem thm3_ii_ceiling (hN : 0 < N) {DG Scap Qm nE : ℝ} (hG : HasLongTimeAverage H.dissG DG)
    (hQ : HasLongTimeAverage H.Qdot 0)
    (hS : HasLongTimeAverage (fun t => frob ((H.cellAt t).capStress H.ga) (symPart H.L)) Scap)
    (hQm : HasLongTimeAverage (fun t => (H.cellAt t).Q) Qm)
    (iG : ∀ T, IntervalIntegrable H.dissG volume 0 T) (iQ : ∀ T, IntervalIntegrable H.Qdot volume 0 T)
    (iS : ∀ T, IntervalIntegrable
      (fun t => frob ((H.cellAt t).capStress H.ga) (symPart H.L)) volume 0 T)
    (iQm : ∀ T, IntervalIntegrable (fun t => (H.cellAt t).Q) volume 0 T)
    (hn : ∀ v : E3, |quad (symPart H.L) v| ≤ nE * ‖v‖ ^ 2) :
    H.toViscosity DG ≤ 1 / (8 * frob (symPart H.L) (symPart H.L)) *
      (betaC H.μ H.phi H.lam * normF (symPart H.L) +
        Real.sqrt (betaC H.μ H.phi H.lam ^ 2 * normF (symPart H.L) ^ 2 + 4 * max Scap 0)) ^ 2 ∧
    Scap ≤ H.ga * Qm * nE := by
  sorry

end EmulsionHistory

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 3 (i) and (iii): the splitting exists and is unique, the steady flow is the only minimizer
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace Pointwise

namespace DropCell

variable {N : ℕ} (S : DropCell N) {μ lam ga : ℝ} {L : M3}

/-- The splitting exists: the flow of the emulsion minus the flow without surface tension is the relaxation
flow. -/
theorem thm3_i_splitting (hμ : 0 < μ) (hl : 0 ≤ lam) {ut ue : E3 → E3} {Gt Ge : E3 → M3}
    {tr tre : Fin N → E3 → E3} (hu : S.IsEmulsionFlow μ lam ga L ut Gt tr)
    (he : S.IsAffineFlow μ lam L ue Ge tre) :
    S.IsCapillaryFlow μ lam ga (fun x => ut x - ue x) (fun x => Gt x - Ge x)
      (fun i x => tr i x - tre i x) := by
  sorry

/-- For drops with positive viscosity the splitting is unique up to one constant velocity, and unique for
fields with the same mean over the cell. -/
theorem thm3_i_unique (hμ : 0 < μ) (hl : 0 < lam) {ue ue' ug ug' : E3 → E3} {Ge Ge' Gg Gg' : E3 → M3}
    {tre tre' trg trg' : Fin N → E3 → E3} (he : S.IsAffineFlow μ lam L ue Ge tre)
    (he' : S.IsAffineFlow μ lam L ue' Ge' tre') (hg : S.IsCapillaryFlow μ lam ga ug Gg trg)
    (hg' : S.IsCapillaryFlow μ lam ga ug' Gg' trg') :
    (∃ W : E3, ue' =ᵐ[volume] fun x => ue x + W) ∧ (∃ W : E3, ug' =ᵐ[volume] fun x => ug x + W) ∧
    ((∀ i, ∫ x in cell S.b, ue x i = ∫ x in cell S.b, ue' x i) → ue' =ᵐ[volume] ue) ∧
    ((∀ i, ∫ x in cell S.b, ug x i = ∫ x in cell S.b, ug' x i) → ug' =ᵐ[volume] ug) := by
  sorry

/-- For bubbles in a connected matrix the splitting is unique in the matrix up to one constant velocity, and
unique for fields with the same mean over the matrix. `hconn` says that the matrix together with all its images
is connected. -/
theorem thm3_i_unique_bubbles (hμ : 0 < μ) (hconn : IsPreconnected S.dropsᶜ) {ue ue' ug ug' : E3 → E3}
    {Ge Ge' Gg Gg' : E3 → M3} {tre tre' trg trg' : Fin N → E3 → E3} (he : S.IsAffineFlow μ 0 L ue Ge tre)
    (he' : S.IsAffineFlow μ 0 L ue' Ge' tre') (hg : S.IsCapillaryFlow μ 0 ga ug Gg trg)
    (hg' : S.IsCapillaryFlow μ 0 ga ug' Gg' trg') :
    (∃ W : E3, ∀ᵐ x, x ∉ S.drops → ue' x = ue x + W) ∧ (∃ W : E3, ∀ᵐ x, x ∉ S.drops → ug' x = ug x + W) ∧
    ((∀ i, ∫ x in cell S.b \ S.drops, ue x i = ∫ x in cell S.b \ S.drops, ue' x i) →
      ∀ᵐ x, x ∉ S.drops → ue' x = ue x) ∧
    ((∀ i, ∫ x in cell S.b \ S.drops, ug x i = ∫ x in cell S.b \ S.drops, ug' x i) →
      ∀ᵐ x, x ∉ S.drops → ug' x = ug x) := by
  sorry

/-- A field that has the same dissipation as the steady flow differs from it by a constant velocity. `hpyth` is
the identity of Pythagoras of part (iii). -/
theorem thm3_iii_steady_unique (hμ : 0 < μ) (hl : 0 < lam) {ut vt : E3 → E3} {Gt Gv : E3 → M3}
    {tr trv : Fin N → E3 → E3} (hu : S.IsPerField ut Gt tr) (hv : S.IsPerField vt Gv trv)
    (hpyth : S.diss μ lam (fun x => L + Gv x) =
      S.diss μ lam (fun x => L + Gt x) + S.diss μ lam (fun x => Gv x - Gt x))
    (heq : S.diss μ lam (fun x => L + Gv x) = S.diss μ lam (fun x => L + Gt x)) :
    ∃ W : E3, vt =ᵐ[volume] fun x => ut x + W := by
  sorry

/-- The same for bubbles in a connected matrix: the two fields differ in the matrix by a constant velocity. -/
theorem thm3_iii_steady_unique_bubbles (hμ : 0 < μ) (hconn : IsPreconnected S.dropsᶜ) {ut vt : E3 → E3}
    {Gt Gv : E3 → M3} {tr trv : Fin N → E3 → E3} (hu : S.IsPerField ut Gt tr) (hv : S.IsPerField vt Gv trv)
    (hpyth : S.diss μ 0 (fun x => L + Gv x) =
      S.diss μ 0 (fun x => L + Gt x) + S.diss μ 0 (fun x => Gv x - Gt x))
    (heq : S.diss μ 0 (fun x => L + Gv x) = S.diss μ 0 (fun x => L + Gt x)) :
    ∃ W : E3, ∀ᵐ x, x ∉ S.drops → vt x = ut x + W := by
  sorry

end DropCell

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 4 (ii): the bounds over the Coulomb cone
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

section Cone

variable {ι : Type*} [Fintype ι] (K : ContactNetwork ι)

/-- The contact pressure is nonnegative, and `A = 0` if it vanishes. -/
theorem thm4_ii_pressure : 0 ≤ K.pressure ∧ (K.pressure = 0 → K.A = 0) := by
  sorry

/-- Eq. (2.25): the two spectral bounds. -/
theorem thm4_ii_spectral :
    (K.A - ((1 - Real.sqrt (1 + K.mup ^ 2)) / 2 * (3 * K.pressure)) • (1 : M3)).PosSemidef ∧
    (((1 + Real.sqrt (1 + K.mup ^ 2)) / 2 * (3 * K.pressure)) • (1 : M3) - K.A).PosSemidef := by
  sorry

/-- Eq. (2.26): the two bounds in the Frobenius norm. -/
theorem thm4_ii_frobenius :
    normF K.A ≤ Real.sqrt (1 + K.mup ^ 2 / 2) * (3 * K.pressure) ∧
    normF (devPart (symPart K.stress)) ≤ Real.sqrt (2 / 3 + K.mup ^ 2 / 2) * (3 * K.pressure) := by
  sorry

/-- Eq. (2.27): the bound for the shear stress and the first normal stress difference. -/
theorem thm4_ii_disk :
    Real.sqrt (K.shear ^ 2 + K.N1 ^ 2 / 4) ≤ 3 / 2 * Real.sqrt (1 + K.mup ^ 2) * K.pressure := by
  sorry

/-- The bounds (2.25) to (2.27) are attained, for every friction coefficient, by one contact with
`|f^t| = μ_p f^n`. -/
theorem thm4_ii_sharp (mup : ℝ) (h : 0 ≤ mup) :
    (∃ K : ContactNetwork (Fin 1), K.mup = mup ∧ 0 < K.pressure ∧
      ‖K.ft 0‖ = mup * K.fn 0 ∧
      IsMinEigenvalue K.A ((1 - Real.sqrt (1 + mup ^ 2)) / 2 * (3 * K.pressure)) ∧
      (∃ v : E3, ‖v‖ = 1 ∧ quad K.A v = (1 + Real.sqrt (1 + mup ^ 2)) / 2 * (3 * K.pressure)) ∧
      normF K.A = Real.sqrt (1 + mup ^ 2 / 2) * (3 * K.pressure) ∧
      normF (devPart (symPart K.stress)) = Real.sqrt (2 / 3 + mup ^ 2 / 2) * (3 * K.pressure) ∧
      Real.sqrt (K.shear ^ 2 + K.N1 ^ 2 / 4) = 3 / 2 * Real.sqrt (1 + mup ^ 2) * K.pressure) := by
  sorry

/-- Eq. (2.28): a negative eigenvalue of the contact stress certifies friction. -/
theorem thm4_ii_certificate (lam : ℝ) (hlam : IsMinEigenvalue K.A lam) (hP : 0 < K.pressure)
    (hneg : lam < 0) :
    2 * Real.sqrt (-lam / (3 * K.pressure) * (1 + -lam / (3 * K.pressure))) ≤ K.mup ∧
    0 < 2 * Real.sqrt (-lam / (3 * K.pressure) * (1 + -lam / (3 * K.pressure))) := by
  sorry

/-- Eq. (2.29): the bound for the shear stress if the part of the normal forces is known. -/
theorem thm4_ii_fabric :
    4 * (K.shear + K.An 0 1) ^ 2 ≤
      K.mup ^ 2 * (3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2) := by
  sorry

/-- The friction certificate that follows from (2.29). -/
theorem thm4_ii_fabric_certificate
    (hden : 0 < 3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2) :
    2 * |K.shear + K.An 0 1| /
      Real.sqrt (3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2) ≤ K.mup := by
  sorry

/-- For an isotropic normal part, `A^n = Π^c I`, the shear stress is at most `√(3/2) μ_p Π^c`. -/
theorem thm4_ii_isotropic (hiso : K.An = K.pressure • (1 : M3)) :
    |K.shear| ≤ Real.sqrt (3 / 2) * K.mup * K.pressure := by
  sorry

/-- The isotropic bound is attained by four contacts of equal weight with the normals
`(±√(2/3), 0, 1/√3)`, `(0, ±√(2/3), 1/√3)` and `|f^t| = μ_p f^n`. The normals add up to
`(0, 0, 4/√3)`, so this network is not in equilibrium. -/
theorem thm4_ii_isotropic_sharp (mup : ℝ) (h : 0 ≤ mup) :
    ∃ K : ContactNetwork (Fin 4), K.mup = mup ∧
      (∀ e, K.len e * K.fn e = K.len 0 * K.fn 0) ∧ 0 < K.fn 0 ∧
      K.n 0 = WithLp.toLp 2 ![Real.sqrt (2 / 3), 0, 1 / Real.sqrt 3] ∧
      K.n 1 = WithLp.toLp 2 ![-Real.sqrt (2 / 3), 0, 1 / Real.sqrt 3] ∧
      K.n 2 = WithLp.toLp 2 ![0, Real.sqrt (2 / 3), 1 / Real.sqrt 3] ∧
      K.n 3 = WithLp.toLp 2 ![0, -Real.sqrt (2 / 3), 1 / Real.sqrt 3] ∧
      ∑ e, K.n e = WithLp.toLp 2 ![0, 0, 4 / Real.sqrt 3] ∧
      (∀ e, ‖K.ft e‖ = mup * K.fn e) ∧
      K.An = K.pressure • (1 : M3) ∧ 0 < K.pressure ∧
      |K.shear| = Real.sqrt (3 / 2) * mup * K.pressure := by
  sorry

/-- The two degenerate families: for normals along `e_z`, and for normals along one fixed diagonal
of the shear plane, both sides of (2.29) vanish. -/
theorem thm4_ii_degenerate :
    ((∀ e, K.n e = basisVec 2) →
      K.An 0 0 = 0 ∧ K.An 1 1 = 0 ∧ K.An 0 1 = 0 ∧ K.shear + K.An 0 1 = 0) ∧
    (∀ s : ℝ, (s = 1 ∨ s = -1) →
      (∀ e, K.n e = (1 / Real.sqrt 2) • (basisVec 0 + s • basisVec 1)) →
      K.An 0 0 = 3 / 2 * K.pressure ∧ K.An 1 1 = 3 / 2 * K.pressure ∧
      |K.An 0 1| = 3 / 2 * K.pressure ∧ K.shear + K.An 0 1 = 0 ∧
      3 * K.pressure * (K.An 0 0 + K.An 1 1) - 4 * (K.An 0 1) ^ 2 = 0) := by
  sorry

end Cone

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 4 (i) and (iii): flows with contacts
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

section Flow

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι) {μ mup : ℝ} {E : M3}
  {ut : E3 → E3} {Gt : E3 → M3} {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft : ι → E3}

/-- Eq. (2.30): the stress power is the viscous dissipation plus the dissipation by friction. -/
theorem thm4_iii_partition (hμ : 0 < μ) (hE : IsStrainRate E) (hmup : 0 ≤ mup)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    frob (R.totalStress μ E M fn ft) E =
      R.meanDissip μ E Gt + (R.V)⁻¹ * ∑ e, mup * fn e * ‖R.relT E Vel om e‖ ∧
    0 ≤ R.meanDissip μ E Gt ∧ 0 ≤ (R.V)⁻¹ * ∑ e, mup * fn e * ‖R.relT E Vel om e‖ := by
  sorry

/-- The antisymmetric parts of the contact stress and of the hydrodynamic stress cancel, and the
latter is `-(2V)⁻¹ ε_{klm} T_m` with the total hydrodynamic torque `T`. -/
theorem thm4_iii_asymmetry (hE : IsStrainRate E)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    asymPart (R.contactStress (fun e => -(fn e) • R.nor e + ft e)) =
      -asymPart (R.hydStress μ E M) ∧
    (∀ x : E3, mulV (asymPart (R.hydStress μ E M)) x =
      (2 * R.V)⁻¹ • cross3 (∑ i, axialVec (M i)) x) := by
  sorry

/-- The roughness guarantees the shells with `θ_i = (1 + δ_r)⁻¹`. -/
theorem thm4_iii_roughness : R.ShellsDisjoint (fun _ => (1 + R.del)⁻¹) := by
  sorry

/-- Eq. (2.31), first inequality: the antisymmetric stress is bounded by the rotational resistance of
the arrangement. -/
theorem thm4_iii_torque (hμ : 0 < μ) (hE : IsStrainRate E) (hmup : 0 ≤ mup)
    (h : R.IsCoupledSolution μ mup E ut Gt Vel om F M fn ft) :
    normF (asymPart (R.contactStress (fun e => -(fn e) • R.nor e + ft e))) ^ 2 ≤
      R.rotResistanceMax μ / (2 * R.V) * R.meanDissip μ E Gt := by
  sorry

/-- Eq. (2.31), second inequality: disjoint shells around the spheres bound the rotational
resistance. -/
theorem thm4_iii_shells (hμ : 0 < μ) (th : Fin N → ℝ) (thmax : ℝ) (h0 : ∀ i, 0 < th i)
    (hth : ∀ i, th i ≤ thmax) (h1 : thmax < 1) (hd : R.ShellsDisjoint th) :
    R.rotResistanceMax μ / (2 * R.V) ≤ 3 * μ * R.phi / (1 - thmax ^ 3) := by
  sorry

/-- Part (i), Eq. (2.24): without friction the flow has the least dissipation among all flows that do
not push touching spheres into each other, it is the only one, and contacts never lower the
viscosity of a given arrangement. The last part is the harmonic floor. -/
theorem thm4_i_signorini (hμ : 0 < μ) (hE : IsStrainRate E)
    (h : R.IsCoupledSolution μ 0 E ut Gt Vel om F M fn ft) :
    IsLeast {D | ∃ vt Gv, R.IsSignoriniField E vt Gv ∧ D = R.meanDissip μ E Gv}
      (frob (R.totalStress μ E M fn ft) E) ∧
    (∀ vt Gv, R.IsSignoriniField E vt Gv →
      R.meanDissip μ E Gv = frob (R.totalStress μ E M fn ft) E → vt =ᵐ[volume] ut) ∧
    (∀ (uf : E3 → E3) (Gf : E3 → M3) (Vf omf : Fin N → E3) (Mf : Fin N → M3),
      R.IsFreeSolution μ E uf Gf Vf omf Mf →
        frob (R.hydStress μ E Mf) E ≤ frob (R.totalStress μ E M fn ft) E ∧
        2 * μ * (1 - R.phi)⁻¹ * frob E E ≤ frob (R.hydStress μ E Mf) E) ∧
    2 * μ * (1 - R.phi)⁻¹ * frob E E ≤ frob (R.totalStress μ E M fn ft) E := by
  sorry

end Flow

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 4 (i): the average over the orientation for spheres in contact
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace ENNReal

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι) {μ : ℝ}

/-- For a coupled solution without friction the extended viscosity is the stress power divided by `2|E|²`. -/
theorem thm4_i_contactViscosity (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) {ut : E3 → E3} {Gt : E3 → M3}
    {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft : ι → E3}
    (h : R.IsCoupledSolution μ 0 E ut Gt Vel om F M fn ft) :
    R.contactViscosity μ E = ENNReal.ofReal (frob (R.totalStress μ E M fn ft) E / (2 * frob E E)) := by
  sorry

/-- The bound of Hashin and Shtrikman for the viscosity with contacts, averaged over the orientations of the
loading. An orientation at which touching spheres are pushed into each other counts as `∞`. The published input
is the inequality `trace` of Milton and Kohn for the arrangement without contact forces, and `flows` is the
existence of its Stokes flows. -/
theorem thm4_i_orientation_contacts (hN : 0 < N) (hμ : 0 < μ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, R.IsFreeFlow μ E u G)
    (trace : ∀ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) →
      (∀ E ∈ TracelessSym, ∀ u G, R.IsFreeFlow μ E u G → R.meanDissip μ E G = C E) →
      ∑ k, (mu k - μ)⁻¹ ≤ 5 / (muHS μ R.phi - μ))
    {nu : Measure M3} (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    ENNReal.ofReal (muHS μ R.phi) ≤ ∫⁻ Q, R.contactViscosity μ (Q * E * Qᵀ) ∂nu := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 4 (iii): the partition with rolling couples
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

section Rolling

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι)

/-- With rolling couples the stress power contains the additional term `V⁻¹ ∑ M_e · (ω_j - ω_i)`. It is
nonnegative for a passive law, the couples drop out of the total torque on the spheres, and the antisymmetric
parts of the contact stress and of the hydrodynamic stress cancel as before. -/
theorem thm4_iii_rolling {μ mup : ℝ} (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) (hmup : 0 ≤ mup)
    {ut : E3 → E3} {Gt : E3 → M3} {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft roll : ι → E3}
    (h : R.IsRollingSolution μ mup E ut Gt Vel om F M fn ft roll) :
    frob (R.totalStress μ E M fn ft) E =
      R.meanDissip μ E Gt + (R.V)⁻¹ * (∑ e, mup * fn e * ‖R.relT E Vel om e‖) +
        (R.V)⁻¹ * ∑ e, ⟪roll e, om (R.tgt e) - om (R.src e)⟫ ∧
    ((∀ e, 0 ≤ ⟪roll e, om (R.tgt e) - om (R.src e)⟫) →
      R.meanDissip μ E Gt ≤ frob (R.totalStress μ E M fn ft) E) ∧
    (∑ i, ∑ e, ((if R.src e = i then roll e else 0) - (if R.tgt e = i then roll e else 0))) = 0 ∧
    asymPart (R.contactStress (fun e => -(fn e) • R.nor e + ft e)) = -asymPart (R.hydStress μ E M) := by
  sorry

end Rolling

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 5 (iii): the four channels of the convective force
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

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
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 5 (iii): the closed form of the shell optimum, its values and its growth
-/

namespace SuspensionViscosity

open Filter Topology Asymptotics

/-- Each channel contributes a positive amount for `L > 1`. -/
theorem thm5_iii_channels_pos {L : ℝ} (hL : 1 < L) :
    0 < cT3 L ∧ 0 < cP20 L ∧ 0 < cP22 L ∧ 0 < cP4 L ∧ 0 < cInFull L := by
  sorry

/-- The printed values at `L = 2, 4, 8, 20`, correct to all printed digits. -/
theorem thm5_iii_values :
    |cInFull 2 - 2.883320e-3| ≤ 5e-10 ∧ |cInFull 4 - 6.077178e-2| ≤ 5e-9 ∧
    |cInFull 8 - 3.030204e-1| ≤ 5e-8 ∧ |cInFull 20 - 1.233864| ≤ 5e-7 := by
  sorry

/-- The expansion for large shells, with remainder `O(L⁻²)`. -/
theorem thm5_iii_asymptote :
    (fun L : ℝ => cInFull L - (785 / 9408 * L - 275453 / 564480 + 185 / (168 * L)))
      =O[atTop] fun L : ℝ => L ^ (-2 : ℤ) := by
  sorry

/-- The optimum has no upper limit as the shell grows. -/
theorem thm5_iii_unbounded : Tendsto cInFull atTop atTop := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 5 (iii): the inertial viscosity of dilute spheres
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

/-- The bound for one flow: with an error `η` in both dual norms the normalized inertial viscosity
is at least `(√c_in^full(L) - 2 √(3/(4π)) η)₊²`. -/
theorem thm5_iii_one_flow {N : ℕ} (hN : 0 < N) (F : CouetteFlow N) (hρ : 0 < F.ρf) {acc : ℝ → E3 → E3}
    {dV dL : ℝ → Fin N → E3} {a L η DIn : ℝ} (ha : 0 < a) (hL : 1 < L) (hη : 0 ≤ η)
    (hNS : F.SolvesNavierStokes acc dV dL) (hsh : F.HasShells a L)
    (hnear : F.IsNearIsolated acc dV a L η) (hIn : HasLongTimeAverage F.viscIn DIn) :
    max (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 ≤
      F.toViscosity DIn / (F.μ * F.phi * F.Rep a ^ 2) := by
  sorry

/-- Eq. (2.34): along a family of dilute flows, `Re_p → 0` first (index `n`) and distances between
the spheres and to the walls to infinity afterwards (index `k`), the inertial viscosity divided by
`μ₀ φ Re_p²` is in the limit at least `c_in^full(L) > 0`. The hypothesis `hnear` says that both dual
norms have upper limits for `n → ∞` that tend to zero with `k`. -/
theorem thm5_iii_dilute {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ}
    (F : ∀ k n, CouetteFlow (N k n)) (hN : ∀ k n, 0 < N k n) (hρ : ∀ k n, 0 < (F k n).ρf)
    (acc : κ → ν → ℝ → E3 → E3) (dV dL : ∀ k n, ℝ → Fin (N k n) → E3) (a : κ → ν → ℝ)
    (DIn : κ → ν → ℝ) {L : ℝ} (hL : 1 < L) (ha : ∀ k n, 0 < a k n)
    (hNS : ∀ k n, (F k n).SolvesNavierStokes (acc k n) (dV k n) (dL k n))
    (hsh : ∀ k n, (F k n).HasShells (a k n) L)
    (hnear : ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).IsNearIsolated (acc k n) (dV k n) (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n)) :
    0 < cInFull L ∧ ∀ ε > 0, ∀ᶠ k in l, ∀ᶠ n in l',
      cInFull L - ε ≤ (F k n).toViscosity (DIn k n) /
        ((F k n).μ * (F k n).phi * (F k n).Rep (a k n) ^ 2) := by
  sorry

/-- The divergence: if the hypotheses hold for every shell radius `L > 1` (for each `L` from some `k`
on), the normalized inertial viscosity tends to infinity in the ordered limit. No finite coefficient
of `φ Re_p²` survives. -/
theorem thm5_iii_divergence {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ}
    (F : ∀ k n, CouetteFlow (N k n)) (hN : ∀ k n, 0 < N k n) (hρ : ∀ k n, 0 < (F k n).ρf)
    (acc : κ → ν → ℝ → E3 → E3) (dV dL : ∀ k n, ℝ → Fin (N k n) → E3) (a : κ → ν → ℝ)
    (DIn : κ → ν → ℝ) (ha : ∀ k n, 0 < a k n)
    (hNS : ∀ k n, (F k n).SolvesNavierStokes (acc k n) (dV k n) (dL k n))
    (hsh : ∀ L > 1, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).HasShells (a k n) L)
    (hnear : ∀ L > 1, ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l',
      (F k n).IsNearIsolated (acc k n) (dV k n) (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n)) :
    ∀ C : ℝ, ∀ᶠ k in l, ∀ᶠ n in l',
      C ≤ (F k n).toViscosity (DIn k n) /
        ((F k n).μ * (F k n).phi * (F k n).Rep (a k n) ^ 2) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 5 (i): the balance of energy between two walls

The flow itself is a test flow with the velocity `γ H e_x` at the upper wall. Green's formula then gives the
power of the wall. The weight of the fluid enters through the mean vertical velocity of the bodies.
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

variable {N : ℕ}

/-- Section 7, Step 1: the balance of energy. At almost every instant the kinetic energy changes by the power of the
upper wall minus the viscous dissipation, the work rate of the collisions and the power against the excess weight
of the bodies. Integrated over time this is the balance of the mechanical energy on every interval `[0,T]`. -/
theorem thm5_i_energy (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3} {Fw : ℝ → ℝ}
    (hS : F.HasStorage acc dV dL Fw) :
    (∀ᵐ t, F.kineticRate acc dV dL t = F.Pwall t - F.visc t - F.Dcoll t
      - F.grav * ∑ i, (F.ρp i - F.ρf) * vol ((F.arr t).B i) * F.Vel t i 1) ∧
    F.HasEnergyBalance := by
  sorry

/-- Green's formula with the upper wall holds for every solution of the weak form: one test flow with `s ≠ 0`, the
flow itself, determines the force, and all others differ from a multiple of it by a test field that vanishes at the
walls. So `HasWallForce` asks for no more than the weak form and the integrability of the acceleration. -/
theorem thm5_i_wallForce (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3}
    (hNS : ∀ᵐ t, (F.arr t).IsNavierStokes F.μ F.γ F.ρf F.ρp (F.Gt t) (acc t) (-F.grav • basisVec 1)
      (dV t) (dL t) (F.Fc t) (F.Tc t))
    (hacc : ∀ᵐ t, ∀ s w G W Om, (F.arr t).IsCouetteField s w G W Om →
      IntegrableOn (fun x => ⟪acc t x, (s * x 1) • basisVec 0 + w x⟫) (F.arr t).fluid volume) :
    ∃ Fw : ℝ → ℝ, F.HasWallForce acc dV dL Fw := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 5 (i) and (ii): the splitting of the dissipation and the dual formula
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace

variable {N : ℕ}

/-- Orthogonality at almost every instant, and the splitting of the viscous dissipation. -/
theorem thm5_i_orthogonal (F : CouetteFlow N) :
    ∀ᵐ t, dissipB F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gs t x)
        (fun x => F.Gt t x - F.Gs t x) = 0 ∧
      F.visc t = F.viscSt t + F.viscIn t := by
  sorry

/-- Eq. (2.32): `μ_eff = ⟨μ_St⟩ + Δμ_in + Δμ_coll` with nonnegative excess terms, the equality
`⟨D_coll⟩ = ⟨D_coll^diss⟩`, and the floor `μ₀ (1 - φ)⁻¹`. -/
theorem thm5_i_pythagoras (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3} {Fw : ℝ → ℝ}
    (hS : F.HasStorage acc dV dL Fw) {P DSt DIn DC : ℝ}
    (hP : HasLongTimeAverage F.Pwall P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC) :
    F.toViscosity P = F.toViscosity DSt + F.toViscosity DIn + F.toViscosity DC ∧
    0 ≤ F.toViscosity DIn ∧ 0 ≤ F.toViscosity DC ∧
    HasLongTimeAverage F.Dcoll DC ∧
    F.toViscosity DSt ≤ F.toViscosity P ∧
    F.μ * (1 - F.phi)⁻¹ ≤ F.toViscosity P := by
  sorry

/-- Inertia lowers the viscosity below that of a reference state without excess terms only if the
mean Stokes viscosity of the arrangements is lower. -/
theorem thm5_i_reduction (F F₀ : CouetteFlow N) {acc acc₀ : ℝ → E3 → E3} {dV dL dV₀ dL₀ : ℝ → Fin N → E3}
    {Fw Fw₀ : ℝ → ℝ} (hS : F.HasStorage acc dV dL Fw) (hS₀ : F₀.HasStorage acc₀ dV₀ dL₀ Fw₀)
    {P DSt DIn DC P₀ DSt₀ : ℝ}
    (hP : HasLongTimeAverage F.Pwall P) (hSt : HasLongTimeAverage F.viscSt DSt)
    (hIn : HasLongTimeAverage F.viscIn DIn) (hC : HasLongTimeAverage F.Ddiss DC)
    (hP₀ : HasLongTimeAverage F₀.Pwall P₀) (hSt₀ : HasLongTimeAverage F₀.viscSt DSt₀)
    (hIn₀ : HasLongTimeAverage F₀.viscIn 0) (hC₀ : HasLongTimeAverage F₀.Ddiss 0)
    (hlt : F.toViscosity P < F₀.toViscosity P₀) :
    F.toViscosity DSt < F₀.toViscosity DSt₀ := by
  sorry

/-- The Hashin--Shtrikman floor in the bulk limit. The number of bodies, the cell, the viscosity and the
volume fraction may change along the family. The published bound for isotropic media enters as the
hypothesis `hHS`: the mean Stokes viscosities of the arrangements are at least `μ_HS(φ)` up to an error that
tends to zero. -/
theorem thm5_i_hashin_shtrikman {κ : Type*} (l : Filter κ) {Nb : κ → ℕ} (F : ∀ k, CouetteFlow (Nb k))
    {acc : κ → ℝ → E3 → E3} {dV dL : ∀ k, ℝ → Fin (Nb k) → E3} {Fw : κ → ℝ → ℝ}
    (hS : ∀ k, (F k).HasStorage (acc k) (dV k) (dL k) (Fw k)) {P DSt DIn DC : κ → ℝ}
    (hP : ∀ k, HasLongTimeAverage (F k).Pwall (P k))
    (hSt : ∀ k, HasLongTimeAverage (F k).viscSt (DSt k))
    (hIn : ∀ k, HasLongTimeAverage (F k).viscIn (DIn k))
    (hC : ∀ k, HasLongTimeAverage (F k).Ddiss (DC k))
    (hHS : ∀ ε > 0, ∀ᶠ k in l, muHS (F k).μ (F k).phi - ε ≤ (F k).toViscosity (DSt k)) :
    ∀ ε > 0, ∀ᶠ k in l, muHS (F k).μ (F k).phi - ε ≤ (F k).toViscosity (P k) := by
  sorry

/-- Eq. (2.33), at one instant: the dissipation of `u_in` is the largest value of
`F_in(w)² / ∫ 2μ|e(w)|²` over the nonzero test fields. It is attained at `u_in` if `F_in ≠ 0`, and then
only at the nonzero multiples of `u_in`. -/
theorem thm5_ii_dual {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (S : SlabArrangement Lx H Lz N) {μ γ ρf : ℝ} (hμ : 0 < μ) {ρp : Fin N → ℝ}
    {ut us acc : E3 → E3} {Gt Gs : E3 → M3} {g : E3} {Vel om dV dL Fc Tc : Fin N → E3}
    (hu : S.IsCouetteField γ ut Gt Vel om) (hs : S.IsStokesReference μ γ us Gs)
    (_hacc : ∀ w G W Om, S.IsRigTest w G W Om → IntegrableOn (fun x => ⟪acc x, w x⟫) S.fluid volume)
    (hNS : S.IsNavierStokes μ γ ρf ρp Gt acc g dV dL Fc Tc) :
    IsLUB {q | ∃ w G W Om, S.IsRigTest w G W Om ∧ ¬ w =ᵐ[volume] (fun _ => 0) ∧
        q = S.inertial ρf ρp acc g dV dL Fc Tc w W Om ^ 2 / dissip μ S.fluid G}
      (dissip μ S.fluid (fun x => Gt x - Gs x)) ∧
    ((∃ w G W Om, S.IsRigTest w G W Om ∧ S.inertial ρf ρp acc g dV dL Fc Tc w W Om ≠ 0) →
      ∀ w G W Om, S.IsRigTest w G W Om → ¬ w =ᵐ[volume] (fun _ => 0) →
        (S.inertial ρf ρp acc g dV dL Fc Tc w W Om ^ 2 / dissip μ S.fluid G =
          dissip μ S.fluid (fun x => Gt x - Gs x) ↔
        ∃ r : ℝ, r ≠ 0 ∧ w =ᵐ[volume] fun x => r • (ut x - us x))) := by
  sorry

/-- For a test field that vanishes on all bodies, the accelerations of the bodies, gravity and
collisions drop out of `F_in`. -/
theorem thm5_ii_vanishing_trace {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (S : SlabArrangement Lx H Lz N) {ρf : ℝ} {ρp : Fin N → ℝ} {acc : E3 → E3} {g : E3}
    (hg : g 0 = 0 ∧ g 2 = 0) {dV dL Fc Tc : Fin N → E3} {w : E3 → E3} {G : E3 → M3}
    (hacc : IntegrableOn (fun x => ⟪acc x, w x⟫) S.fluid volume)
    (hw : S.IsRigTest w G (fun _ => 0) (fun _ => 0)) :
    S.inertial ρf ρp acc g dV dL Fc Tc w (fun _ => 0) (fun _ => 0) =
      -(∫ x in S.fluid, ρf * ⟪acc x, w x⟫) := by
  sorry

end SuspensionViscosity

end

noncomputable section

/-!
# Theorem 5 (iii): the exact optimum over all test flows in a shell
-/

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology

open scoped Matrix ContDiff RealInnerProductSpace ENNReal

/-- The exact optimum. For the convective force `f = ρ (u⁰·∇)u⁰` of the isolated sphere there is a
flow `w ∈ H¹₀,σ` of the shell that solves the Stokes problem with force `f` weakly, and
`⟨f, v⟩² / (μ ‖∇v‖²)` over all `v ∈ H¹₀,σ`, `v ≠ 0`, has the maximum
`(4π/3) a³ μ γ² Re² c_in^full(L)` with `Re = ρ γ a² / μ`. The maximum is attained exactly at the
nonzero multiples of `w`. -/
theorem thm5_iii_shell_optimum {ρ γ a μ L : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hμ : 0 < μ)
    (hL : 1 < L) :
    ∃ w G, IsH10Sigma (shell a L) w G ∧ 0 < gradSq G ∧
      (∀ v Gv, IsH10Sigma (shell a L) v Gv →
        μ * ∫ x, frob (G x) (Gv x) =
          pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v) ∧
      IsGreatest {q | ∃ v Gv, IsH10Sigma (shell a L) v Gv ∧ 0 < gradSq Gv ∧
          q = pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v ^ 2 /
            (μ * gradSq Gv)}
        (4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L) ∧
      (∀ v Gv, IsH10Sigma (shell a L) v Gv → 0 < gradSq Gv →
        (pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v ^ 2 /
            (μ * gradSq Gv) =
          4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L ↔
        ∃ r : ℝ, r ≠ 0 ∧ v =ᵐ[volume] fun x => r • w x)) := by
  sorry

end SuspensionViscosity

end
