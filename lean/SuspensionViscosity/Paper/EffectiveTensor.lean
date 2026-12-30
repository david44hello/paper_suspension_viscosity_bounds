-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.Orientation
public import SuspensionViscosity.Paper.Thm3Split

/-!
# Theorem 3 (i): the effective viscosity tensor of an emulsion and its five principal viscosities
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace DropCell

private abbrev Five := EuclideanSpace ℝ (Fin 5)

private def d2 : ℝ := Real.sqrt 2 / 2

private def d6 : ℝ := Real.sqrt 6 / 6

private lemma d2_sq : d2 ^ 2 = 1 / 2 := by
  unfold d2
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma d6_sq : d6 ^ 2 = 1 / 6 := by
  unfold d6
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

-- The five orthonormal strain coordinates.
private def rawStrain (x : Five) : M3 :=
  !![d2 * x 0 + d6 * x 1, d2 * x 2, d2 * x 3;
     d2 * x 2, d6 * x 1 - d2 * x 0, d2 * x 4;
     d2 * x 3, d2 * x 4, -2 * (d6 * x 1)]

set_option maxHeartbeats 1000000 in
private def strain5 : Five →ₗ[ℝ] M3 where
  toFun := rawStrain
  map_add' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rawStrain, PiLp.add_apply] <;> ring
  map_smul' := by
    intro r x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rawStrain, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma strain5_mem (x : Five) : strain5 x ∈ TracelessSym := by
  change (rawStrain x)ᵀ = rawStrain x ∧ (rawStrain x).trace = 0
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [rawStrain, Matrix.trace, Fin.sum_univ_succ] <;> ring

private lemma inner5 (x y : Five) :
    ⟪x, y⟫ = ∑ i, y i * x i := by
  calc
    _ = ∑ i, ⟪x i, y i⟫ := by rw [PiLp.inner_apply]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      first | rfl | exact mul_comm _ _

set_option maxHeartbeats 2000000 in
private lemma strain5_inner (x y : Five) :
    frob (strain5 x) (strain5 y) = ⟪x, y⟫ := by
  change frob (rawStrain x) (rawStrain y) = ⟪x, y⟫
  rw [inner5]
  simp [frob, rawStrain, Fin.sum_univ_succ]
  linear_combination
    (2 * (x 0 * y 0 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4)) * d2_sq +
    (6 * x 1 * y 1) * d6_sq

set_option maxHeartbeats 2000000 in
private lemma strain5_surj (A : M3) (hA : A ∈ TracelessSym) :
    ∃ x : Five, strain5 x = A := by
  change Aᵀ = A ∧ A.trace = 0 at hA
  have h10 : A 1 0 = A 0 1 :=
    congrArg (fun B : M3 => B 0 1) hA.1
  have h20 : A 2 0 = A 0 2 :=
    congrArg (fun B : M3 => B 0 2) hA.1
  have h21 : A 2 1 = A 1 2 :=
    congrArg (fun B : M3 => B 1 2) hA.1
  have ht : A 0 0 + (A 1 1 + A 2 2) = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_succ] using hA.2
  let x : Five := WithLp.toLp 2
    ![d2 * (A 0 0 - A 1 1), d6 * (-3 * A 2 2),
      d2 * (2 * A 0 1), d2 * (2 * A 0 2), d2 * (2 * A 1 2)]
  refine ⟨x, ?_⟩
  change rawStrain x = A
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawStrain, x, h10, h20, h21] <;>
    ring_nf <;> simp only [d2_sq, d6_sq] <;> linarith

private lemma eval5 (f : Five →ₗ[ℝ] ℝ) (x : Five) :
    f x = ∑ i, x i * f (EuclideanSpace.basisFun (Fin 5) ℝ i) := by
  have hx : (∑ i, x i • EuclideanSpace.basisFun (Fin 5) ℝ i) = x :=
    (EuclideanSpace.basisFun (Fin 5) ℝ).sum_repr x
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (congrArg (fun y => f y) hx).symm

-- Diagonalize the matrix of a symmetric bilinear form.
set_option maxHeartbeats 3000000 in
private lemma diagonal5 (b : Five → Five →ₗ[ℝ] ℝ)
    (hb : ∀ x y, b x y = b y x) :
    ∃ (e : OrthonormalBasis (Fin 5) ℝ Five) (v : Fin 5 → ℝ),
      ∀ x : Five, b x x = ∑ k, v k * (e.repr x k) ^ 2 := by
  let a := EuclideanSpace.basisFun (Fin 5) ℝ
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j => b (a i) (a j)
  have hM : M.IsHermitian := by
    change Mᴴ = M
    ext i j
    simpa [M] using hb (a j) (a i)
  let e := hM.eigenvectorBasis
  let v := hM.eigenvalues
  have hcol (k i : Fin 5) : b (e k) (a i) = v k * e k i := by
    rw [hb (e k) (a i), eval5]
    have h := congrFun (hM.mulVec_eigenvectorBasis k) i
    change (∑ j, M i j * e k j) = v k * e k i at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl ?_
    intro j _
    change e k j * b (a i) (a j) = b (a i) (a j) * e k j
    exact mul_comm _ _
  have he (k : Fin 5) (x : Five) : b (e k) x = v k * e.repr x k := by
    rw [eval5, OrthonormalBasis.repr_apply_apply, inner5, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change x i * b (e k) (a i) = v k * (x i * e k i)
    rw [hcol]
    ring
  refine ⟨e, v, ?_⟩
  intro x
  calc
    b x x = b x (∑ k, e.repr x k • e k) := by rw [e.sum_repr]
    _ = ∑ k, v k * (e.repr x k) ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_smul, smul_eq_mul, hb x (e k), he]
      ring

private lemma principal_of_bilinear (b : Five → Five →ₗ[ℝ] ℝ)
    (hb : ∀ x y, b x y = b y x) :
    ∃ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) ∧
      ∀ x : Five, C (strain5 x) = b x x := by
  obtain ⟨e, v, hv⟩ := diagonal5 b hb
  let B : Fin 5 → M3 := fun k => strain5 (e k)
  let mu : Fin 5 → ℝ := fun k => v k / 2
  let C : M3 → ℝ := fun A => 2 * ∑ k, mu k * frob A (B k) ^ 2
  have coord (x : Five) (k : Fin 5) :
      frob (strain5 x) (B k) = e.repr x k := by
    change frob (strain5 x) (strain5 (e k)) = e.repr x k
    rw [strain5_inner, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have orth (k l : Fin 5) : frob (B k) (B l) = if k = l then 1 else 0 := by
    change frob (strain5 (e k)) (strain5 (e l)) = _
    rw [strain5_inner]
    exact (orthonormal_iff_ite.mp e.orthonormal) k l
  have complete (A : M3) (hA : A ∈ TracelessSym) :
      A = ∑ k, frob A (B k) • B k := by
    obtain ⟨x, rfl⟩ := strain5_surj A hA
    simp only [coord]
    simpa only [B, map_sum, map_smul] using
      (congrArg (fun y => strain5 y) (e.sum_repr x)).symm
  refine ⟨C, mu, ⟨{
    B := B
    mem := fun k => strain5_mem (e k)
    orth := orth
    complete := complete
    form := fun _ _ => rfl
  }⟩, ?_⟩
  intro x
  dsimp only [C]
  rw [hv, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [coord]
  dsimp only [mu]
  ring

section Flow

variable {N : ℕ} (S : DropCell N) {μ lam : ℝ}

private def cellSq (G : E3 → M3) : Prop :=
  ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b))

private lemma cellSq_const (A : M3) : S.cellSq (fun _ => A) := by
  haveI : IsFiniteMeasure (volume.restrict (cell S.b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact volume_cell_lt_top
  intro i j
  exact memLp_const (A i j)

private lemma cellSq_full (A : M3) {u : E3 → E3} {G : E3 → M3}
    {tr : Fin N → E3 → E3} (hu : S.IsPerField u G tr) :
    S.cellSq (fun x => A + G x) := by
  intro i j
  exact (S.cellSq_const A i j).add (hu.h1.l2_G i j)

private lemma pair_comm (hμ : 0 < μ) (hl : 0 ≤ lam) {G K : E3 → M3}
    (hG : S.cellSq G) (hK : S.cellSq K) :
    S.form μ lam G K = S.form μ lam K G :=
  (S.form_props (G := G) (K := K) (M := G) hμ hl hG hK hG 1).1

private lemma pair_add (hμ : 0 < μ) (hl : 0 ≤ lam) {G K M : E3 → M3}
    (hG : S.cellSq G) (hK : S.cellSq K) (hM : S.cellSq M) :
    S.form μ lam (fun x => G x + M x) K =
      S.form μ lam G K + S.form μ lam M K :=
  (S.form_props (G := G) (K := K) (M := M) hμ hl hG hK hM 1).2.1

private def against (hμ : 0 < μ) (hl : 0 ≤ lam) {K : E3 → M3}
    (hK : S.cellSq K) : M3 →ₗ[ℝ] ℝ where
  toFun := fun A => S.form μ lam (fun _ => A) K
  map_add' := by
    intro A B
    exact S.pair_add hμ hl (S.cellSq_const A) hK (S.cellSq_const B)
  map_smul' := by
    intro r A
    change S.form μ lam (fun _ => r • A) K = r * S.form μ lam (fun _ => A) K
    exact (S.form_props (G := fun _ => A) (K := K) (M := fun _ => A)
      hμ hl (S.cellSq_const A) hK (S.cellSq_const A) r).2.2.1

-- The periodic part does no work against an affine flow.
private lemma remove_periodic (hμ : 0 < μ) (hl : 0 ≤ lam) (A : M3)
    {B : M3} {u v : E3 → E3} {G K : E3 → M3}
    {tr ts : Fin N → E3 → E3} (hu : S.IsPerField u G tr)
    (hv : S.IsAffineFlow μ lam B v K ts) :
    S.form μ lam (fun x => A + G x) (fun x => B + K x) =
      S.form μ lam (fun _ => A) (fun x => B + K x) := by
  have hG : S.cellSq G := hu.h1.l2_G
  have hK := S.cellSq_full B hv.1
  rw [S.pair_add hμ hl (S.cellSq_const A) hK hG,
    S.pair_comm hμ hl hG hK, hv.2 u G tr hu, add_zero]

private lemma reciprocity (hμ : 0 < μ) (hl : 0 ≤ lam)
    {A B : M3} {u v : E3 → E3} {G K : E3 → M3}
    {tr ts : Fin N → E3 → E3} (hu : S.IsAffineFlow μ lam A u G tr)
    (hv : S.IsAffineFlow μ lam B v K ts) :
    S.form μ lam (fun _ => A) (fun x => B + K x) =
      S.form μ lam (fun _ => B) (fun x => A + G x) := by
  rw [← S.remove_periodic hμ hl A hu.1 hv,
    ← S.remove_periodic hμ hl B hv.1 hu]
  exact S.pair_comm hμ hl (S.cellSq_full A hu.1) (S.cellSq_full B hv.1)

private lemma effective_form (hμ : 0 < μ) (hl : 0 ≤ lam)
    (flows : ∀ E ∈ TracelessSym, ∃ u G tr, S.IsAffineFlow μ lam E u G tr) :
    ∃ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) ∧
      ∀ E ∈ TracelessSym, ∀ u G tr, S.IsAffineFlow μ lam E u G tr →
        S.diss μ lam (fun x => E + G x) = C E := by
  classical
  have hex : ∀ x : Five, ∃ u G tr, S.IsAffineFlow μ lam (strain5 x) u G tr :=
    fun x => flows _ (strain5_mem x)
  choose u G tr hf using hex
  let b : Five → Five →ₗ[ℝ] ℝ := fun x =>
    (S.against hμ hl (S.cellSq_full (strain5 x) (hf x).1)).comp strain5
  have hb (x y : Five) : b x y = b y x := by
    exact S.reciprocity hμ hl (hf y) (hf x)
  obtain ⟨C, mu, hC, he⟩ := principal_of_bilinear b hb
  refine ⟨C, mu, hC, ?_⟩
  intro E hE v K ts hv
  obtain ⟨x, rfl⟩ := strain5_surj E hE
  rw [he x]
  unfold diss
  rw [S.remove_periodic hμ hl (strain5 x) hv.1 hv]
  exact S.reciprocity hμ hl (hf x) hv

private lemma sym_eq_self {A : M3} (hA : Aᵀ = A) : symPart A = A := by
  rw [symPart, hA, ← two_smul ℝ A, smul_smul]
  norm_num

private lemma equal_diss (hμ : 0 < μ) {A : M3} (hA : Aᵀ = A)
    {u : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hu : S.IsAffineFlow μ 1 A u G tr) :
    S.diss μ 1 (fun x => A + G x) = 2 * μ * frob A A := by
  have hl : (0 : ℝ) ≤ 1 := zero_le_one
  have hc := S.cellSq_const A
  have hg : S.cellSq G := hu.1.h1.l2_G
  have ht := S.cellSq_full A hu.1
  have hzero : S.form μ 1 G (fun _ => A) = 0 := by
    rw [S.pair_comm hμ hl hg hc, S.form_const A hu.1]
    simp [dropStress, frob]
  unfold diss
  rw [S.remove_periodic hμ hl A hu.1 hu,
    S.pair_comm hμ hl hc ht, S.pair_add hμ hl hc hc hg, hzero, add_zero]
  have hvis (x : E3) : S.visc μ 1 x = μ := by
    simp [visc]
  rw [form]
  simp only [hvis, sym_eq_self hA, setIntegral_const, smul_eq_mul]
  change S.V⁻¹ * (S.V * (2 * μ * frob A A)) = _
  rw [← mul_assoc, inv_mul_cancel₀ S.V_pos.ne', one_mul]

end Flow

private lemma reuss_strict {μ φ lam : ℝ} (hμ : 0 < μ)
    (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam) (hne : lam ≠ 1) :
    min μ (lam * μ) < muReuss μ φ lam := by
  rw [muReuss, if_neg hl.ne']
  have hd : 0 < 1 - φ + φ / lam :=
    add_pos (sub_pos.mpr h1) (div_pos h0 hl)
  rcases lt_or_gt_of_ne hne with h | h
  · refine lt_of_le_of_lt (min_le_right _ _) ((lt_div_iff₀ hd).2 ?_)
    have he : lam * μ * (1 - φ + φ / lam) =
        μ * (lam * (1 - φ) + φ) := by
      field_simp <;> ring
    rw [he]
    have ht : lam * (1 - φ) + φ < 1 := by
      nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h1)]
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht hμ
  · refine lt_of_le_of_lt (min_le_left _ _) ((lt_div_iff₀ hd).2 ?_)
    have ht : φ / lam < φ := by
      rw [div_lt_iff₀ hl]
      nlinarith
    have ht' : 1 - φ + φ / lam < 1 := by linarith
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht' hμ

private lemma principal_value {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (P : PrincipalViscosities C mu) (k : Fin 5) :
    C (P.B k) = 2 * mu k := by
  rw [P.form _ (P.mem k), Finset.sum_eq_single k]
  · rw [P.orth, if_pos rfl]
    ring
  · intro j _ hj
    rw [P.orth, if_neg (Ne.symm hj)]
    ring
  · simp

private lemma principal_strain {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (P : PrincipalViscosities C mu) (k : Fin 5) :
    IsStrainRate (P.B k) := by
  have hm := P.mem k
  change (P.B k)ᵀ = P.B k ∧ (P.B k).trace = 0 at hm
  refine ⟨hm.1, hm.2, ?_⟩
  rw [P.orth, if_pos rfl]
  norm_num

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
  obtain ⟨C, mu, ⟨P⟩, hC⟩ := S.effective_form hμ hl flows
  have hnorm (k : Fin 5) : frob (P.B k) (P.B k) = 1 := by
    rw [P.orth, if_pos rfl]
  have lower (k : Fin 5) : muReuss μ S.phi lam ≤ mu k := by
    obtain ⟨u, G, tr, hu⟩ := flows _ (P.mem k)
    have hs := sym_eq_self (principal_strain P k).symm
    have he : IsStrainRate (symPart (P.B k)) := by
      rw [hs]
      exact principal_strain P k
    have hr := S.thm3_i_reuss hN hμ hl he hu
    rw [hs, hnorm k, mul_one, hC _ (P.mem k) u G tr hu, principal_value P k] at hr
    linarith
  refine ⟨C, mu, ⟨P⟩, hC, lower, ?_, ?_⟩
  · intro hl hne k
    have hb := S.phi_bounds
    exact lt_of_lt_of_le (reuss_strict hμ (hb.2.2 hN) hb.2.1 hl hne) (lower k)
  · intro heq k
    subst lam
    obtain ⟨u, G, tr, hu⟩ := flows _ (P.mem k)
    have hd := S.equal_diss hμ (principal_strain P k).symm hu
    rw [hC _ (P.mem k) u G tr hu, principal_value P k, hnorm k, mul_one] at hd
    linarith

private lemma diss_nonneg_zero {N : ℕ} (S : DropCell N) {μ : ℝ} (hμ : 0 < μ) {E : M3} (_hE : E ∈ TracelessSym)
    {u : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3} (hu : S.IsAffineFlow μ 0 E u G tr) :
    0 ≤ S.diss μ 0 (fun x => E + G x) := by
  have hG := S.cellSq_full E hu.1
  exact (S.form_props hμ (le_refl 0) hG hG hG 1).2.2.2.1

private lemma rotated_strain_mem (R E : M3) (hR : Rᵀ * R = 1)
    (hE : IsStrainRate E) : R * E * Rᵀ ∈ TracelessSym := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hE.symm, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, one_mul, hE.trace_zero]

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
  rcases hl.eq_or_lt with h0 | hl'
  · subst h0
    have hz : muHSm μ S.phi 0 = 0 := by simp [muHSm]
    rw [hz]
    apply integral_nonneg_of_ae
    filter_upwards [hnu.orth] with R hR
    have hm := rotated_strain_mem R E hR hE
    obtain ⟨u, G, tr, hu⟩ := flows _ hm
    rw [hD R hR u G tr hu]
    exact div_nonneg (S.diss_nonneg_zero hμ hm hu) (mul_nonneg (by norm_num) hE.ne_zero.le)
  obtain ⟨C, mu, ⟨P⟩, hC, _, hstrict, hequal⟩ :=
    S.thm3_i_effective_tensor hN hμ hl flows
  have hint : (∫ R, D R / (2 * frob E E) ∂nu) =
      ∫ R, C (R * E * Rᵀ) / (2 * frob E E) ∂nu := by
    apply integral_congr_ae
    filter_upwards [hnu.orth] with R hR
    have hm := rotated_strain_mem R E hR hE
    obtain ⟨u, G, tr, hu⟩ := flows _ hm
    rw [hD R hR u G tr hu, hC _ hm u G tr hu]
  rw [hint]
  by_cases h : lam = 1
  · rw [orientation_average P hnu hE]
    have hm := hequal h
    simp [muHSm, h, hm] <;> linarith
  · have hb := S.phi_bounds
    have hMK : MiltonKohnBound mu (min μ (lam * μ)) (muHSm μ S.phi lam) :=
      ⟨hstrict hl' h, trace hl' h C mu ⟨P⟩ hC⟩
    exact (thm3_i_orientation P hμ (hb.2.2 hN) hb.2.1 hl' h hMK hnu hE).1

end DropCell

end SuspensionViscosity
