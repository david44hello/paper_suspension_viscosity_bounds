-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Theorem 2 (ii) and (iv): the linear algebra of the network bound
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open Set
open scoped Matrix

set_option maxHeartbeats 800000

section LinearAlgebra

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [DecidableEq m]

private theorem dot_transpose_mulVec (B : Matrix m ι ℝ) (x : ι → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (Bᵀ *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

private theorem real_dot_comm (x y : ι → ℝ) : x ⬝ᵥ y = y ⬝ᵥ x := by
  simp [dotProduct, mul_comm]

private theorem diagonal_mulVec_entry (ρ x : ι → ℝ) (i : ι) :
    (Matrix.diagonal ρ *ᵥ x) i = ρ i * x i := by
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal, ite_mul]

private theorem weighted_sq_zero (w v : ι → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∑ i, w i * v i ^ 2 = 0) : v = 0 := by
  have hn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * v i ^ 2 :=
    fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  funext i
  change v i = 0
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h i (Finset.mem_univ i)
  by_contra hne
  exact (mul_pos (hw i) (sq_pos_of_ne_zero hne)).ne' hi

private theorem gram_ker (B : Matrix m ι ℝ) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) :
    LinearMap.ker (B * Matrix.diagonal ρ * Bᵀ).mulVecLin =
      LinearMap.ker (Bᵀ).mulVecLin := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (B * Matrix.diagonal ρ * Bᵀ) *ᵥ x = 0 ↔ Bᵀ *ᵥ x = 0
  simp only [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply weighted_sq_zero ρ _ hρ
    calc
      ∑ i, ρ i * (Bᵀ *ᵥ x) i ^ 2 =
          (Matrix.diagonal ρ *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ x) := by
            unfold dotProduct
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [diagonal_mulVec_entry]
            ring
      _ = 0 := by
        rw [dot_transpose_mulVec, h]
        simp [dotProduct]
  · intro h
    rw [h]
    simp [Matrix.mulVec, dotProduct]

private theorem gram_range_le (B : Matrix m ι ℝ) (ρ : ι → ℝ) :
    LinearMap.range (B * Matrix.diagonal ρ * Bᵀ).mulVecLin ≤
      LinearMap.range B.mulVecLin := by
  rintro z ⟨x, rfl⟩
  refine ⟨Matrix.diagonal ρ *ᵥ (Bᵀ *ᵥ x), ?_⟩
  change B *ᵥ (Matrix.diagonal ρ *ᵥ (Bᵀ *ᵥ x)) =
    (B * Matrix.diagonal ρ * Bᵀ) *ᵥ x
  simp only [← Matrix.mulVec_mulVec]

private theorem gram_finrank (B : Matrix m ι ℝ) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) :
    Module.finrank ℝ (LinearMap.range (B * Matrix.diagonal ρ * Bᵀ).mulVecLin) =
      Module.finrank ℝ (LinearMap.range (Bᵀ).mulVecLin) := by
  have h := (B * Matrix.diagonal ρ * Bᵀ).mulVecLin.finrank_range_add_finrank_ker
  rw [gram_ker B ρ hρ] at h
  exact Nat.add_right_cancel
    (h.trans ((Bᵀ).mulVecLin.finrank_range_add_finrank_ker).symm)

private theorem gram_range (B : Matrix m ι ℝ) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) :
    LinearMap.range (B * Matrix.diagonal ρ * Bᵀ).mulVecLin =
      LinearMap.range B.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le (gram_range_le B ρ) ?_
  rw [gram_finrank B ρ hρ]
  have h := Submodule.finrank_mono (gram_range_le Bᵀ (fun _ => 1))
  rw [gram_finrank Bᵀ (fun _ => 1) (fun _ => zero_lt_one),
    Matrix.transpose_transpose] at h
  exact h

-- Solve the normal equations one column at a time.
private theorem exists_symmetric_projection (A : Matrix m ι ℝ) :
    ∃ Y : Matrix ι m ℝ, A * Y * A = A ∧ (A * Y)ᵀ = A * Y := by
  have hr : LinearMap.range (Aᵀ * A).mulVecLin =
      LinearMap.range (Aᵀ).mulVecLin := by
    have h := gram_range Aᵀ (fun _ => 1) (fun _ => zero_lt_one)
    have hd : Matrix.diagonal (fun _ : m => (1 : ℝ)) = (1 : Matrix m m ℝ) := by
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply]
    simpa only [hd, Matrix.mul_one, Matrix.transpose_transpose] using h
  have hc : ∀ j : m, ∃ y : ι → ℝ, (Aᵀ * A) *ᵥ y = (fun i => Aᵀ i j) := by
    intro j
    change (fun i => Aᵀ i j) ∈ LinearMap.range (Aᵀ * A).mulVecLin
    rw [hr]
    refine ⟨Pi.single j 1, ?_⟩
    change Aᵀ *ᵥ (Pi.single j 1) = (fun i => Aᵀ i j)
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  choose y hy using hc
  let Y : Matrix ι m ℝ := Matrix.of fun i j => y j i
  have hn : Aᵀ * (A * Y) = Aᵀ := by
    rw [← Matrix.mul_assoc]
    ext i j
    exact congrFun (hy j) i
  have ht : (A * Y)ᵀ * A = A := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg (fun C : Matrix ι m ℝ => Cᵀ) hn
  have hs : (A * Y)ᵀ = A * Y := by
    calc
      (A * Y)ᵀ = (A * Y)ᵀ * (A * Y) := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, hn]
      _ = A * Y := by rw [← Matrix.mul_assoc, ht]
  refine ⟨Y, ?_, hs⟩
  rw [hs] at ht
  exact ht

private theorem mp_transpose {A : Matrix m ι ℝ} {X : Matrix ι m ℝ}
    (h : IsMoorePenrose A X) : IsMoorePenrose Aᵀ Xᵀ := by
  constructor
  · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg (fun C : Matrix m ι ℝ => Cᵀ) h.one
  · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg (fun C : Matrix ι m ℝ => Cᵀ) h.two
  · rw [← Matrix.transpose_mul, Matrix.transpose_transpose, h.four]
  · rw [← Matrix.transpose_mul, Matrix.transpose_transpose, h.three]

private theorem mp_same_projection {A : Matrix m ι ℝ} {X Y : Matrix ι m ℝ}
    (hx : IsMoorePenrose A X) (hy : IsMoorePenrose A Y) :
    A * X = A * Y := by
  have h : A * X * (A * Y) = A * Y := by
    rw [← Matrix.mul_assoc, hx.one]
  have ht : (A * X * (A * Y))ᵀ = (A * Y)ᵀ :=
    congrArg (fun C : Matrix m m ℝ => Cᵀ) h
  rw [Matrix.transpose_mul, hy.three, hx.three, ← Matrix.mul_assoc, hy.one] at ht
  exact ht

private theorem mp_unique {A : Matrix m ι ℝ} {X Y : Matrix ι m ℝ}
    (hx : IsMoorePenrose A X) (hy : IsMoorePenrose A Y) : X = Y := by
  have hp := mp_same_projection hx hy
  have hq : X * A = Y * A := by
    have h := mp_same_projection (mp_transpose hx) (mp_transpose hy)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg (fun C : Matrix ι ι ℝ => Cᵀ) h
  calc
    X = X * A * X := hx.two.symm
    _ = Y * A * X := by rw [hq]
    _ = Y * A * Y := by rw [Matrix.mul_assoc, hp, ← Matrix.mul_assoc]
    _ = Y := hy.two

/-- Every real matrix has exactly one Moore--Penrose inverse. -/
theorem existsUnique_moorePenrose (A : Matrix m ι ℝ) : ∃! X, IsMoorePenrose A X := by
  obtain ⟨Y, hy, hys⟩ := exists_symmetric_projection A
  obtain ⟨W, hw, hws⟩ := exists_symmetric_projection Aᵀ
  let Z := Wᵀ
  have hz : A * Z * A = A := by
    simpa only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg (fun C : Matrix ι m ℝ => Cᵀ) hw
  have hzs : (Z * A)ᵀ = Z * A := by
    simpa only [Z, Matrix.transpose_mul, Matrix.transpose_transpose] using hws.symm
  let X := Z * A * Y
  have hax : A * X = A * Y := by
    change A * (Z * A * Y) = A * Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz]
  have hxa : X * A = Z * A := by
    change Z * A * Y * A = Z * A
    rw [Matrix.mul_assoc Z A Y, Matrix.mul_assoc Z (A * Y) A, hy]
  have hx : IsMoorePenrose A X := by
    constructor
    · rw [hax, hy]
    · rw [hxa, Matrix.mul_assoc, hax, ← Matrix.mul_assoc]
    · rw [hax, hys]
    · rw [hxa, hzs]
  exact ⟨X, hx, fun _ h => mp_unique h hx⟩

private theorem real_posSemidef_of_quadratic (P : Matrix ι ι ℝ)
    (hs : Pᵀ = P) (hn : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (P *ᵥ v)) :
    P.PosSemidef := by
  have hh : P.IsHermitian := by
    change Pᴴ = P
    ext i j
    have h := congrArg (fun C : Matrix ι ι ℝ => C i j) hs
    simpa [Matrix.conjTranspose_apply] using h
  have hv : ∀ v : ι → ℝ, 0 ≤ star v ⬝ᵥ (P *ᵥ v) := by
    intro v
    have h : star v = v := by
      funext i
      simp
    rw [h]
    exact hn v
  first
  | exact ⟨hh, hv⟩
  | rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨hh, hv⟩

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
  let D := Matrix.diagonal ρ
  let M := B * D * Bᵀ
  let P := projResistance B ρ X
  let u : (ι → ℝ) → (m → ℝ) := fun v => X *ᵥ (B *ᵥ (D *ᵥ v))
  let F : (ι → ℝ) → (ι → ℝ) := fun v => P *ᵥ v
  change IsMoorePenrose M X at hX
  have hD : Dᵀ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [D, Matrix.diagonal, h, Ne.symm h]
  have hM : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hD, Matrix.mul_assoc]
  have hXs : Xᵀ = X := by
    have ht := mp_transpose hX
    rw [hM] at ht
    exact mp_unique ht hX
  have hP : Pᵀ = P := by
    change (D - D * Bᵀ * X * B * D)ᵀ = D - D * Bᵀ * X * B * D
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hD, hXs, Matrix.mul_assoc]
  have hfix (x : ι → ℝ) : M *ᵥ (X *ᵥ (B *ᵥ x)) = B *ᵥ x := by
    have hr : LinearMap.range M.mulVecLin = LinearMap.range B.mulVecLin :=
      gram_range B ρ hρ
    have hm : B *ᵥ x ∈ LinearMap.range M.mulVecLin := by
      rw [hr]
      exact ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hm
    change M *ᵥ z = B *ᵥ x at hz
    rw [← hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX.one]
  have hF (v : ι → ℝ) : F v = D *ᵥ v - D *ᵥ (Bᵀ *ᵥ u v) := by
    change (D - D * Bᵀ * X * B * D) *ᵥ v = _
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, u]
  have bal (v : ι → ℝ) : B *ᵥ F v = 0 := by
    rw [hF, Matrix.mulVec_sub, sub_eq_zero]
    have h : (B * D * Bᵀ) *ᵥ (u v) = B *ᵥ (D *ᵥ v) := hfix (D *ᵥ v)
    simpa only [← Matrix.mulVec_mulVec] using h.symm
  have formula (v : ι → ℝ) (i : ι) :
      F v i = ρ i * (v i - (Bᵀ *ᵥ u v) i) := by
    rw [hF, Pi.sub_apply]
    change (Matrix.diagonal ρ *ᵥ v) i -
      (Matrix.diagonal ρ *ᵥ (Bᵀ *ᵥ u v)) i = _
    rw [diagonal_mulVec_entry, diagonal_mulVec_entry, mul_sub]
  have pair (v f : ι → ℝ) (hf : B *ᵥ f = 0) :
      f ⬝ᵥ v = ∑ i, f i * F v i / ρ i := by
    calc
      f ⬝ᵥ v = f ⬝ᵥ v - f ⬝ᵥ (Bᵀ *ᵥ u v) := by
        rw [dot_transpose_mulVec, hf]
        simp [dotProduct]
      _ = ∑ i, f i * F v i / ρ i := by
        unfold dotProduct
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [formula, eq_div_iff (hρ i).ne']
        ring
  have energy (v : ι → ℝ) : v ⬝ᵥ F v = ∑ i, F v i ^ 2 / ρ i := by
    rw [real_dot_comm, pair v (F v) (bal v)]
    simp only [sq]
  have nn (v : ι → ℝ) : 0 ≤ v ⬝ᵥ F v := by
    rw [energy]
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hρ i).le
  have hpsd : P.PosSemidef := real_posSemidef_of_quadratic P hP nn
  have hpos (hout : d ∉ range (Bᵀ).mulVec) : 0 < d ⬝ᵥ F d := by
    refine lt_of_le_of_ne (nn d) ?_
    intro hz
    have hz' := hz.symm
    rw [energy] at hz'
    have hf : F d = 0 := by
      apply weighted_sq_zero (fun i => (ρ i)⁻¹) _ (fun i => inv_pos.mpr (hρ i))
      simpa only [div_eq_mul_inv, mul_comm] using hz'
    apply hout
    refine ⟨u d, ?_⟩
    funext i
    have hi : F d i = 0 := congrFun hf i
    rw [formula] at hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hρ i).ne')).symm
  have witness (h : 0 < d ⬝ᵥ F d) :
      ∃ f : ι → ℝ, B *ᵥ f = 0 ∧ f ⬝ᵥ d ≠ 0 := by
    refine ⟨F d, bal d, ?_⟩
    rw [real_dot_comm]
    exact h.ne'
  have outside (h : ∃ f : ι → ℝ, B *ᵥ f = 0 ∧ f ⬝ᵥ d ≠ 0) :
      d ∉ range (Bᵀ).mulVec := by
    obtain ⟨f, hf, hne⟩ := h
    rintro ⟨v, hv⟩
    apply hne
    rw [← hv, dot_transpose_mulVec, hf]
    simp [dotProduct]
  refine ⟨hpsd, ?_, nn d, ⟨fun h => outside (witness h), hpos⟩,
    ⟨fun h => witness (hpos h), outside⟩⟩
  constructor
  · refine ⟨F d, bal d, ?_⟩
    change d ⬝ᵥ F d = 2 * (F d ⬝ᵥ d) - ∑ i, F d i ^ 2 / ρ i
    rw [real_dot_comm (F d) d, ← energy d]
    ring
  · rintro q ⟨f, hf, rfl⟩
    change 2 * (f ⬝ᵥ d) - ∑ i, f i ^ 2 / ρ i ≤ d ⬝ᵥ F d
    rw [pair d f hf, energy d, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← sub_nonneg]
    convert div_nonneg (sq_nonneg (f i - F d i)) (hρ i).le using 1
    ring

private theorem transpose_range_of_trivial_ker (B : Matrix m ι ℝ)
    (hB : ∀ f : ι → ℝ, B *ᵥ f = 0 → f = 0) :
    ∀ d : ι → ℝ, d ∈ range (Bᵀ).mulVec := by
  intro d
  let ρ : ι → ℝ := fun _ => 1
  obtain ⟨X, hX, _⟩ := existsUnique_moorePenrose (B * Matrix.diagonal ρ * Bᵀ)
  have h := (projResistance_max B ρ (fun _ => zero_lt_one) X hX d).2.2.2.2
  by_contra hout
  obtain ⟨f, hf, hne⟩ := h.mp hout
  apply hne
  rw [hB f hf]
  simp [dotProduct]

end LinearAlgebra

namespace Network

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Network N ι)

private theorem direction_ne_zero (e : ι) : K.dir e ≠ 0 := by
  have hu : ‖K.dir e‖ = 1 := (K.gap e).n_unit
  intro h
  rw [h, norm_zero] at hu
  exact zero_ne_one hu

private theorem inc_sum_zero (f : ι → ℝ) (k : Fin 3) :
    ∑ i : Fin N, (K.inc *ᵥ f) (i, k) = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro e _
  simp [inc, sub_mul, ite_mul, Finset.sum_sub_distrib]

private theorem inc_transpose_apply (x : Fin N × Fin 3 → ℝ) (e : ι) :
    (K.incᵀ *ᵥ x) e =
      ∑ k, K.dir e k * (x (K.tgt e, k) - x (K.src e, k)) := by
  change (∑ ik : Fin N × Fin 3, K.inc ik e * x ik) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [inc, sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

/-- One-sided Maxwell count: if a nonempty set `T` of spheres carries more than `3|T| - 3` edges,
there are balanced forces, at least `|E(T)| - (3|T| - 3)` independent ones. -/
theorem thm2_ii_maxwell (T : Finset (Fin N)) (hT : T.Nonempty) :
    ((Finset.univ.filter fun e => K.src e ∈ T ∧ K.tgt e ∈ T).card : ℤ) - (3 * T.card - 3) ≤
      Module.finrank ℝ (LinearMap.ker (K.inc).mulVecLin) := by
  obtain ⟨a, ha⟩ := hT
  let E := Finset.univ.filter fun e => K.src e ∈ T ∧ K.tgt e ∈ T
  let U := T.erase a
  -- Record exterior forces and all but one of the interior balances.
  let L : (ι → ℝ) →ₗ[ℝ]
      ((↥(Eᶜ : Finset ι) → ℝ) × ((↥U × Fin 3) → ℝ)) :=
    { toFun := fun f =>
        (fun e => f e.1, fun ik => K.inc.mulVecLin f (ik.1.1, ik.2))
      map_add' := by
        intro f g
        simp only [map_add] <;> rfl
      map_smul' := by
        intro c f
        simp only [map_smul] <;> rfl }
  have hker : LinearMap.ker L ≤ LinearMap.ker K.inc.mulVecLin := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have ho (e : ι) (he : e ∉ E) : f e = 0 := by
      exact congrFun (congrArg Prod.fst hf) ⟨e, Finset.mem_compl.mpr he⟩
    have hb (i : Fin N) (k : Fin 3) (hi : i ≠ a) :
        (K.inc *ᵥ f) (i, k) = 0 := by
      by_cases hit : i ∈ T
      · exact congrFun (congrArg Prod.snd hf)
          (⟨i, Finset.mem_erase.mpr ⟨hi, hit⟩⟩, k)
      · change (∑ e, K.inc (i, k) e * f e) = 0
        refine Finset.sum_eq_zero ?_
        intro e _
        by_cases he : e ∈ E
        · have hends : K.src e ∈ T ∧ K.tgt e ∈ T := (Finset.mem_filter.mp he).2
          have hs : K.src e ≠ i := by
            intro h
            exact hit (h ▸ hends.1)
          have ht : K.tgt e ≠ i := by
            intro h
            exact hit (h ▸ hends.2)
          simp [inc, hs, ht]
        · rw [ho e he, mul_zero]
    funext ik
    obtain ⟨i, k⟩ := ik
    change (K.inc *ᵥ f) (i, k) = 0
    by_cases hi : i = a
    · subst i
      have hs := K.inc_sum_zero f k
      rw [Finset.sum_eq_single a] at hs
      · exact hs
      · intro j _ hj
        exact hb j k hj
      · simp
    · exact hb i k hi
  have hk := Submodule.finrank_mono hker
  have hd := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hd
  have hr : Module.finrank ℝ (LinearMap.range L) ≤
      (Eᶜ : Finset ι).card + U.card * 3 := by
    simpa only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fin] using (LinearMap.range L).finrank_le
  have hu : U.card = T.card - 1 := Finset.card_erase_of_mem ha
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hc : (Eᶜ : Finset ι).card = Fintype.card ι - E.card := by
    exact Finset.card_compl E
  have he := Finset.card_le_univ E
  change (E.card : ℤ) - (3 * T.card - 3) ≤
    Module.finrank ℝ (LinearMap.ker K.inc.mulVecLin)
  omega

/-- A single shifted self-edge is balanced by itself. -/
theorem thm2_ii_selfEdge (e : ι) (h : K.src e = K.tgt e) :
    (K.inc) *ᵥ (Pi.single e 1) = 0 := by
  funext ik
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, inc, h]

/-- For a network without winding, `n_e ℓ_e = y_{tgt e} - y_{src e}` for some lifted positions `y` of the
spheres, the elongations lie in the range of `Bᵀ`, so the bound vanishes. This covers every union of
finite clusters that do not wind around the cell. -/
theorem thm2_iv_nonwinding (E : M3) (hE : Eᵀ = E) (y : Fin N → E3)
    (hy : ∀ e, K.branch e = y (K.tgt e) - y (K.src e)) :
    K.elong E ∈ range ((K.inc)ᵀ).mulVec := by
  refine ⟨fun ik => ∑ j, E ik.2 j * y ik.1 j, ?_⟩
  funext e
  have hb : y (K.tgt e) - y (K.src e) = ‖K.branch e‖ • K.dir e := by
    rw [← hy e, dir, smul_smul, mul_inv_cancel₀ (K.branch_pos e).ne', one_smul]
  have hc (j : Fin 3) :
      y (K.tgt e) j - y (K.src e) j = ‖K.branch e‖ * K.dir e j := by
    exact congrArg (fun v : E3 => v j) hb
  rw [K.inc_transpose_apply]
  unfold elong quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change K.dir e i * ((∑ j, E i j * y (K.tgt e) j) -
      (∑ j, E i j * y (K.src e) j)) =
    ‖K.branch e‖ * ∑ j, K.dir e i * E i j * K.dir e j
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← mul_sub, hc]
  ring

/-- For a forest there are no balanced forces at all. A forest is given by an order of its edges in
which every edge has an endpoint that no later edge and not the edge itself twice uses. -/
theorem thm2_iv_forest (ord : ι → ℕ) (hinj : Function.Injective ord) (leaf : ι → Fin N)
    (hleaf : ∀ e, (leaf e = K.src e ∧ leaf e ≠ K.tgt e) ∨ (leaf e = K.tgt e ∧ leaf e ≠ K.src e))
    (hlater : ∀ e e', ord e < ord e' → leaf e ≠ K.src e' ∧ leaf e ≠ K.tgt e') :
    (∀ f : ι → ℝ, (K.inc) *ᵥ f = 0 → f = 0) ∧ ∀ d : ι → ℝ, d ∈ range ((K.inc)ᵀ).mulVec := by
  have hker : ∀ f : ι → ℝ, K.inc *ᵥ f = 0 → f = 0 := by
    intro f hf
    by_contra hn
    let S := Finset.univ.filter fun e => f e ≠ 0
    have hS : S.Nonempty := by
      by_contra hempty
      apply hn
      funext e
      change f e = 0
      by_contra hne
      exact hempty ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image S ord hS
    have hne : f e ≠ 0 := (Finset.mem_filter.mp he).2
    apply K.direction_ne_zero e
    ext k
    have hk := congrFun hf (leaf e, k)
    change (∑ j, K.inc (leaf e, k) j * f j) = 0 at hk
    rw [Finset.sum_eq_single e] at hk
    · rcases hleaf e with ⟨hs, ht⟩ | ⟨ht, hs⟩
      · simp [inc, hs.symm, ht.symm, hne] at hk
        exact hk
      · simp [inc, ht.symm, hs.symm, hne] at hk
        exact hk
    · intro j _ hje
      by_cases hj : f j = 0
      · rw [hj, mul_zero]
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hlt : ord e < ord j :=
        lt_of_le_of_ne (hmin j hjS) (fun h => hje (hinj h).symm)
      obtain ⟨hs, ht⟩ := hlater e j hlt
      simp [inc, hs.symm, ht.symm]
    · simp
  exact ⟨hker, transpose_range_of_trivial_ker K.inc hker⟩

/-- The kinked chain: two spheres joined to a periodic chain by two edges. If the two directions are
linearly independent, there are no balanced forces and the bound vanishes for every strain rate,
although the chain winds around the cell. If the chain is straight, `n_1 = n_2`, equal forces are
balanced. -/
theorem thm2_iv_chain (K : Network 2 (Fin 2)) (hs : ∀ e, K.src e = e) (ht : ∀ e, K.tgt e = 1 - e) :
    (LinearIndependent ℝ (K.dir) → (∀ f : Fin 2 → ℝ, (K.inc) *ᵥ f = 0 → f = 0) ∧
      ∀ d : Fin 2 → ℝ, d ∈ range ((K.inc)ᵀ).mulVec) ∧
    (K.dir 0 = K.dir 1 → (K.inc) *ᵥ (fun _ => 1) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (K.inc).mulVecLin) = 1) := by
  have hrow (f : Fin 2 → ℝ) (hf : K.inc *ᵥ f = 0) :
      (-f 0) • K.dir 0 + f 1 • K.dir 1 = 0 := by
    ext k
    have hk := congrFun hf (0, k)
    change (-f 0) * K.dir 0 k + f 1 * K.dir 1 k = 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inc, hs, ht, mul_comm] using hk
  constructor
  · intro hli
    have hker : ∀ f : Fin 2 → ℝ, K.inc *ᵥ f = 0 → f = 0 := by
      intro f hf
      let c : Fin 2 → ℝ := fun i => if i = 0 then -f 0 else f 1
      have hc : ∑ i, c i • K.dir i = 0 := by
        simpa [c, Fin.sum_univ_two] using hrow f hf
      have hz := Fintype.linearIndependent_iff.mp hli c hc
      funext i
      fin_cases i
      · simpa [c] using hz 0
      · simpa [c] using hz 1
    exact ⟨hker, transpose_range_of_trivial_ker K.inc hker⟩
  · intro hdir
    have hconst (c : ℝ) : K.inc *ᵥ (fun _ => c) = 0 := by
      funext ik
      obtain ⟨i, k⟩ := ik
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inc, hs, ht, hdir] <;>
        ring
    refine ⟨hconst 1, ?_⟩
    let H := LinearMap.ker K.inc.mulVecLin
    have heq (f : H) : f.val 0 = f.val 1 := by
      have hf : K.inc *ᵥ f.val = 0 := f.property
      have h := hrow f.val hf
      rw [hdir, ← add_smul] at h
      have hc := (smul_eq_zero.mp h).resolve_right (K.direction_ne_zero 1)
      linarith
    let L : H →ₗ[ℝ] ℝ :=
      { toFun := fun f => f.val 0
        map_add' := by
          intro f g
          rfl
        map_smul' := by
          intro c f
          rfl }
    have hbij : Function.Bijective L := by
      constructor
      · intro f g hfg
        change f.val 0 = g.val 0 at hfg
        apply Subtype.ext
        funext i
        fin_cases i
        · exact hfg
        · exact (heq f).symm.trans (hfg.trans (heq g))
      · intro c
        have hm : (fun _ : Fin 2 => c) ∈ H := by
          change (fun _ : Fin 2 => c) ∈ LinearMap.ker K.inc.mulVecLin
          rw [LinearMap.mem_ker]
          exact hconst c
        exact ⟨⟨_, hm⟩, rfl⟩
    change Module.finrank ℝ H = 1
    simpa only [Module.finrank_self] using (LinearEquiv.ofBijective L hbij).finrank_eq

end Network

end SuspensionViscosity
