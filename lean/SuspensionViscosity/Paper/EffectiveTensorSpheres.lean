-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Orientation
public import SuspensionViscosity.Proofs.Fields
/-!
# Theorems 1 (i) and 4 (i): the effective viscosity tensor of an arrangement of rigid spheres
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
namespace SphereCell
private lemma efThree (f : Fin 3 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ] <;> rfl
private lemma efFive (f : Fin 5 → M3) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Fin.sum_univ_succ] <;> rfl
private lemma efFComm (A B : M3) : frob A B = frob B A := by
  unfold frob
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _
private lemma efFAdd (A B C : M3) :
    frob A (B + C) = frob A B + frob A C := by
  simp [frob, mul_add, Finset.sum_add_distrib]
private lemma efFSub (A B C : M3) :
    frob A (B - C) = frob A B - frob A C := by
  simp [frob, mul_sub, Finset.sum_sub_distrib]
private lemma efFScale (A B : M3) (r : ℝ) :
    frob A (r • B) = r * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
private lemma efFScaleLeft (A B : M3) (r : ℝ) :
    frob (r • A) B = r * frob A B := by
  rw [efFComm, efFScale, efFComm B A]
private lemma efFSum (A : M3) (f : Fin 5 → M3) :
    frob A (∑ i, f i) = ∑ i, frob A (f i) := by
  let l : M3 →ₗ[ℝ] ℝ :=
    { toFun := fun B => frob A B
      map_add' := efFAdd A
      map_smul' := fun r B => efFScale A B r }
  exact map_sum l f Finset.univ
private def efSpin (w : E3) : M3 :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]
private lemma efSpinMul (w x : E3) :
    mulV (efSpin w) x = cross3 w x := by
  ext i
  fin_cases i <;> simp [mulV, efSpin, cross3, efThree] <;> ring
private lemma efTorque {M : M3} (h : axialVec M = 0) (w : E3) :
    frob M (efSpin w) = 0 := by
  have h0 : M 2 1 - M 1 2 = 0 := congrArg (fun z : E3 => z 0) h
  have h1 : M 0 2 - M 2 0 = 0 := congrArg (fun z : E3 => z 1) h
  have h2 : M 1 0 - M 0 1 = 0 := congrArg (fun z : E3 => z 2) h
  simp [frob, efSpin, efThree, sub_eq_zero.mp h0, sub_eq_zero.mp h1,
    sub_eq_zero.mp h2] <;> ring
private lemma efMulSub (A B : M3) (x : E3) :
    mulV (A - B) x = mulV A x - mulV B x := by
  ext i
  simp [mulV, sub_mul, Finset.sum_sub_distrib]
section Flows
variable {N : ℕ} {S : SphereCell N} {μ : ℝ}
-- The periodic part is an admissible test field.
private lemma efAffine {E : M3} {u : E3 → E3} {G : E3 → M3}
    {Vel om : Fin N → E3} (h : S.IsNoSlipField E u G Vel om) :
    S.IsAffineOn u (fun i => Vel i - mulV E (S.c i))
      (fun i => efSpin (om i) - E) := by
  intro i
  filter_upwards [h.rigid i] with x hx
  change mulV E x + u x = Vel i + cross3 (om i) (x - S.c i) at hx
  have hl : mulV E (x - S.c i) = mulV E x - mulV E (S.c i) :=
    map_sub (mulVL E) x (S.c i)
  rw [efMulSub, efSpinMul, hl]
  calc
    u x = (mulV E x + u x) - mulV E x := by abel
    _ = _ := by rw [hx]; abel
private def efL2 (S : SphereCell N) (G : E3 → M3) : Prop :=
  ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S.fluid)
private lemma efConst (S : SphereCell N) (A : M3) :
    S.efL2 (fun _ => A) := by
  have hsub : S.fluid ⊆ cell S.b := fun _ hx => hx.1
  letI : IsFiniteMeasure (volume.restrict S.fluid) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hsub) volume_cell_lt_top⟩
  intro i j
  exact memLp_const _
private lemma efRestr {u : E3 → E3} {G : E3 → M3}
    (h : IsH1Per S.b u G) : S.efL2 G := by
  have hsub : S.fluid ⊆ cell S.b := fun _ hx => hx.1
  intro i j
  exact (h.l2_G i j).mono_measure (Measure.restrict_mono_set volume hsub)
private lemma efTotal {E : M3} {u : E3 → E3} {G : E3 → M3}
    (h : IsH1Per S.b u G) : S.efL2 (fun x => E + G x) := by
  intro i j
  exact (efConst S E i j).add (efRestr (S := S) h i j)
private lemma efDAdd {G H K : E3 → M3}
    (hG : S.efL2 G) (hH : S.efL2 H) (hK : S.efL2 K) :
    dissipB μ S.fluid G (fun x => H x + K x) =
      dissipB μ S.fluid G H + dissipB μ S.fluid G K := by
  have hs (A B : M3) : symPart (A + B) = symPart A + symPart B := by
    unfold symPart
    rw [Matrix.transpose_add, add_add_add_comm A B Aᵀ Bᵀ, smul_add]
  have hiH : Integrable (fun x => frob (symPart (G x)) (symPart (H x)))
      (volume.restrict S.fluid) :=
    integrableOn_frob_symPart (G := G) (H := H) hG hH
  have hiK : Integrable (fun x => frob (symPart (G x)) (symPart (K x)))
      (volume.restrict S.fluid) :=
    integrableOn_frob_symPart (G := G) (H := K) hG hK
  unfold dissipB
  simp only [hs, efFAdd, mul_add]
  exact integral_add (hiH.const_mul (2 * μ)) (hiK.const_mul (2 * μ))
private lemma efDScale (S : SphereCell N) (μ : ℝ) (G H : E3 → M3) (r : ℝ) :
    dissipB μ S.fluid G (fun x => r • H x) =
      r * dissipB μ S.fluid G H := by
  have hs (A : M3) : symPart (r • A) = r • symPart A := by
    unfold symPart
    rw [Matrix.transpose_smul, ← smul_add, smul_comm]
  unfold dissipB
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [hs, efFScale]
  ring
private def efPair (S : SphereCell N) (μ : ℝ) (E : M3) (G : E3 → M3)
    (F : M3) (H : E3 → M3) : ℝ :=
  S.V⁻¹ * dissipB μ S.fluid (fun x => E + G x) (fun x => F + H x)
private lemma efPairSymm (S : SphereCell N) (μ : ℝ) (E : M3) (G : E3 → M3)
    (F : M3) (H : E3 → M3) :
    S.efPair μ E G F H = S.efPair μ F H E G := by
  unfold efPair dissipB
  apply congrArg (fun t : ℝ => S.V⁻¹ * t)
  apply integral_congr_ae
  filter_upwards with x
  rw [efFComm]
-- Testing against a second flow gives a linear functional of its mean strain.
private lemma efPairLinear {E : M3} {u : E3 → E3} {G : E3 → M3}
    (h : S.IsFreeFlow μ E u G) :
    ∃ l : M3 →ₗ[ℝ] ℝ, ∀ F v H, S.IsFreeFlow μ F v H →
      S.efPair μ E G F H = l F := by
  obtain ⟨Vel, om, M, hn, hs, hm⟩ := h
  let P : E3 → M3 := fun x => E + G x
  have hP : S.efL2 P := efTotal (S := S) (E := E) hn.h1
  let l : M3 →ₗ[ℝ] ℝ :=
    { toFun := fun F =>
        S.V⁻¹ * (dissipB μ S.fluid P (fun _ => F) + ∑ i, frob (M i) F)
      map_add' := by
        intro A B
        rw [efDAdd hP (efConst S A) (efConst S B)]
        simp only [efFAdd, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro r A
        rw [efDScale S μ P (fun _ => A) r]
        simp only [efFScale, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨l, ?_⟩
  intro F v H hf
  obtain ⟨W, om', M', hn', _, _⟩ := hf
  have ht := hs v H (fun i => W i - mulV F (S.c i))
    (fun i => efSpin (om' i) - F) hn'.h1 hn'.div (efAffine hn')
  have hz (i : Fin N) : frob (M i) (efSpin (om' i)) = 0 :=
    efTorque (hm i) (om' i)
  have hw : dissipB μ S.fluid P H = ∑ i, frob (M i) F := by
    simp only [inner_zero_left, zero_add, efFSub, hz, zero_sub,
      Finset.sum_neg_distrib] at ht
    simpa only [neg_neg] using congrArg (fun t : ℝ => -t) ht
  change S.V⁻¹ * dissipB μ S.fluid P (fun x => F + H x) =
    S.V⁻¹ * (dissipB μ S.fluid P (fun _ => F) + ∑ i, frob (M i) F)
  rw [efDAdd hP (efConst S F) (efRestr (S := S) hn'.h1), hw]
-- Reciprocity also makes the value independent of the chosen flow.
private lemma efSelect (S : SphereCell N) (μ : ℝ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, S.IsFreeFlow μ E u G) :
    ∃ L : M3 → M3 →ₗ[ℝ] ℝ,
      (∀ E ∈ TracelessSym, ∀ F ∈ TracelessSym, L E F = L F E) ∧
      ∀ E ∈ TracelessSym, ∀ u G, S.IsFreeFlow μ E u G →
        S.meanDissip μ E G = L E E := by
  classical
  have hex : ∀ E : M3, ∃ l : M3 →ₗ[ℝ] ℝ, E ∈ TracelessSym →
      ∃ u G, S.IsFreeFlow μ E u G ∧
        ∀ F v H, S.IsFreeFlow μ F v H → S.efPair μ E G F H = l F := by
    intro E
    by_cases hE : E ∈ TracelessSym
    · obtain ⟨u, G, hu⟩ := flows E hE
      obtain ⟨l, hl⟩ := efPairLinear hu
      exact ⟨l, fun _ => ⟨u, G, hu, hl⟩⟩
    · exact ⟨0, fun he => (hE he).elim⟩
  choose L hL using hex
  refine ⟨L, ?_, ?_⟩
  · intro E hE F hF
    obtain ⟨u, G, hu, hl⟩ := hL E hE
    obtain ⟨v, H, hv, hl'⟩ := hL F hF
    calc
      L E F = S.efPair μ E G F H := (hl F v H hv).symm
      _ = S.efPair μ F H E G := efPairSymm S μ E G F H
      _ = L F E := hl' E u G hu
  · intro E hE u G hu
    obtain ⟨v, H, hv, hl⟩ := hL E hE
    obtain ⟨l, hl'⟩ := efPairLinear hu
    calc
      S.meanDissip μ E G = S.efPair μ E G E G := rfl
      _ = l E := hl' E u G hu
      _ = S.efPair μ E G E H := (hl' E v H hv).symm
      _ = S.efPair μ E H E G := efPairSymm S μ E G E H
      _ = L E E := hl E u G hu
end Flows
-- An explicit Frobenius orthonormal basis.
private def efRaw : Fin 5 → M3 :=
  ![!![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![1, 0, 0; 0, 1, 0; 0, 0, -2],
    !![0, 1, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 1, 0]]
private def efMass (i : Fin 5) : ℝ := if i = 1 then 6 else 2
private def efBase (i : Fin 5) : M3 :=
  (Real.sqrt (efMass i))⁻¹ • efRaw i
private lemma efMassPos (i : Fin 5) : 0 < efMass i := by
  unfold efMass
  split <;> norm_num
private lemma efNorm (i : Fin 5) :
    (Real.sqrt (efMass i))⁻¹ * (Real.sqrt (efMass i))⁻¹ = (efMass i)⁻¹ := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (efMassPos i).le]
set_option maxHeartbeats 2000000 in
private lemma efRawMem (i : Fin 5) : efRaw i ∈ TracelessSym := by
  constructor
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [efRaw]
  · fin_cases i <;> norm_num [efRaw, Matrix.trace, efThree]
private lemma efMem (i : Fin 5) : efBase i ∈ TracelessSym :=
  TracelessSym.smul_mem _ (efRawMem i)
set_option maxHeartbeats 3000000 in
private lemma efRawOrth (i j : Fin 5) :
    frob (efRaw i) (efRaw j) = if i = j then efMass i else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [frob, efThree, efRaw, efMass]
private lemma efOrth (i j : Fin 5) :
    frob (efBase i) (efBase j) = if i = j then 1 else 0 := by
  unfold efBase
  rw [efFScaleLeft, efFScale, efRawOrth]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, ← mul_assoc, efNorm, inv_mul_cancel₀ (efMassPos i).ne']
  · simp [hij]
set_option maxHeartbeats 4000000 in
private lemma efExpand (E : M3) (hE : E ∈ TracelessSym) :
    E = ∑ i, frob E (efBase i) • efBase i := by
  have ht (i : Fin 5) :
      frob E (efBase i) • efBase i =
        ((efMass i)⁻¹ * frob E (efRaw i)) • efRaw i := by
    unfold efBase
    rw [efFScale, smul_smul, mul_right_comm, efNorm]
  rcases hE with ⟨hs, htr⟩
  have he (i j : Fin 3) : E j i = E i j :=
    congrArg (fun A : M3 => A i j) hs
  have hdiag : E 0 0 + (E 1 1 + E 2 2) = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, efThree] using htr
  have hz : E 2 2 = -(E 0 0 + E 1 1) := by linarith
  simp_rw [ht]
  rw [efFive]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frob, efThree, efMass, efRaw, he 0 1, he 0 2, he 1 2, hz] <;>
    ring
private def efSynth : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] M3 where
  toFun x := ∑ i, x i • efBase i
  map_add' x y := by
    simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [PiLp.smul_apply, Finset.smul_sum, smul_smul]
private lemma efSynthMem (x : EuclideanSpace ℝ (Fin 5)) :
    efSynth x ∈ TracelessSym := by
  change (∑ i, x i • efBase i) ∈ TracelessSym
  exact TracelessSym.sum_mem fun i _ => TracelessSym.smul_mem _ (efMem i)
private lemma efCoord (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    frob (efBase i) (efSynth x) = x i := by
  change frob (efBase i) (∑ j, x j • efBase j) = x i
  rw [efFSum, Finset.sum_eq_single i]
  · rw [efFScale, efOrth, if_pos rfl, mul_one]
  · intro j _ hj
    rw [efFScale, efOrth, if_neg (Ne.symm hj), mul_zero]
  · simp
private lemma efDot (x y : EuclideanSpace ℝ (Fin 5)) :
    frob (efSynth x) (efSynth y) = ⟪x, y⟫ := by
  have hx (i : Fin 5) : frob (efSynth x) (efBase i) = x i := by
    rw [efFComm, efCoord]
  change frob (efSynth x) (∑ i, y i • efBase i) = _
  rw [efFSum]
  simp_rw [efFScale, hx]
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
private lemma efBasisExpand
    (v : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)))
    (E : M3) (hE : E ∈ TracelessSym) :
    E = ∑ k, frob E (efSynth (v k)) • efSynth (v k) := by
  let x : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (fun i => frob E (efBase i))
  have hx : efSynth x = E := (efExpand E hE).symm
  rw [← hx]
  calc
    efSynth x = efSynth (∑ k, v.repr x k • v k) :=
      congrArg efSynth (v.sum_repr x).symm
    _ = ∑ k, frob (efSynth x) (efSynth (v k)) • efSynth (v k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, v.repr_apply_apply, efDot, real_inner_comm]
-- Diagonalize the symmetric matrix of the dissipation form.
set_option maxHeartbeats 2000000 in
private lemma efPrincipal (L : M3 → M3 →ₗ[ℝ] ℝ)
    (hs : ∀ E ∈ TracelessSym, ∀ F ∈ TracelessSym, L E F = L F E) :
    ∃ mu : Fin 5 → ℝ, Nonempty (PrincipalViscosities (fun E => L E E) mu) := by
  classical
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j => L (efBase i) (efBase j)
  have hA : A.IsHermitian := by
    change Aᴴ = A
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact hs (efBase j) (efMem j) (efBase i) (efMem i)
  let v := hA.eigenvectorBasis
  let B : Fin 5 → M3 := fun k => efSynth (v k)
  let mu : Fin 5 → ℝ := fun k => hA.eigenvalues k / 2
  have hb (k : Fin 5) : B k ∈ TracelessSym := efSynthMem (v k)
  have ho (k l : Fin 5) : frob (B k) (B l) = if k = l then 1 else 0 := by
    change frob (efSynth (v k)) (efSynth (v l)) = _
    rw [efDot]
    exact orthonormal_iff_ite.mp v.orthonormal k l
  have hc (E : M3) (hE : E ∈ TracelessSym) :
      E = ∑ k, frob E (B k) • B k :=
    efBasisExpand v E hE
  have hcol (k i : Fin 5) :
      L (efBase i) (B k) = hA.eigenvalues k * frob (efBase i) (B k) := by
    have hev : ∑ j, A i j * v k j = hA.eigenvalues k * v k i := by
      simpa [Matrix.mulVec, dotProduct, v] using
        congrFun (hA.mulVec_eigenvectorBasis k) i
    change L (efBase i) (∑ j, v k j • efBase j) =
      hA.eigenvalues k * frob (efBase i) (efSynth (v k))
    rw [efCoord, ← hev, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hd (E : M3) (hE : E ∈ TracelessSym) (k : Fin 5) :
      L E (B k) = hA.eigenvalues k * frob E (B k) := by
    rw [hs E hE (B k) (hb k), efFComm E (B k), efExpand E hE]
    rw [map_sum, efFSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, efFScale,
      hs (B k) (hb k) (efBase i) (efMem i), hcol k i,
      efFComm (B k) (efBase i)]
    ring
  refine ⟨mu, ⟨{
    B := B
    mem := hb
    orth := ho
    complete := hc
    form := ?_ }⟩⟩
  intro E hE
  change L E E = 2 * ∑ k, mu k * frob E (B k) ^ 2
  calc
    L E E = L E (∑ k, frob E (B k) • B k) := congrArg (L E) (hc E hE)
    _ = 2 * ∑ k, mu k * frob E (B k) ^ 2 := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul, hd E hE k]
      dsimp [mu]
      ring
private lemma efPhiPos {N : ℕ} (S : SphereCell N) (hN : 0 < N) :
    0 < S.phi := by
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold phi
  apply div_pos _ S.V_pos
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  have ha := S.a_pos i
  positivity
private lemma efBasisValue {C : M3 → ℝ} {mu : Fin 5 → ℝ}
    (p : PrincipalViscosities C mu) (k : Fin 5) :
    C (p.B k) = 2 * mu k := by
  rw [p.form (p.B k) (p.mem k), Finset.sum_eq_single k]
  · simp [p.orth]
  · intro j _ hj
    simp [p.orth, Ne.symm hj]
  · simp
private lemma efLower {N : ℕ} (S : SphereCell N) {μ : ℝ} (hμ : 0 < μ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, S.IsFreeFlow μ E u G)
    {C : M3 → ℝ} {mu : Fin 5 → ℝ} (p : PrincipalViscosities C mu)
    (hc : ∀ E ∈ TracelessSym, ∀ u G, S.IsFreeFlow μ E u G →
      S.meanDissip μ E G = C E) (k : Fin 5) :
    μ * (1 - S.phi)⁻¹ ≤ mu k := by
  have hmem := p.mem k
  have hnorm : frob (p.B k) (p.B k) = 1 := by
    rw [p.orth, if_pos rfl]
  have hE : IsStrainRate (p.B k) := by
    rcases hmem with ⟨hs, ht⟩
    exact ⟨hs, ht, by rw [hnorm]; norm_num⟩
  obtain ⟨u, G, hf⟩ := flows (p.B k) (p.mem k)
  have heq := hc (p.B k) (p.mem k) u G hf
  obtain ⟨Vel, om, M, hn, _, _⟩ := hf
  have hl := S.harmonic_bound hμ hE hn
  rw [heq, efBasisValue p k, hnorm, mul_one] at hl
  linarith
/-- The free flows define a quadratic form on the traceless symmetric matrices, and its five principal
viscosities are at least `μ (1 - φ)⁻¹`. The existence of the flows (Lax and Milgram) is the hypothesis
`flows`. -/
theorem effective_tensor {N : ℕ} (S : SphereCell N) (hN : 0 < N) {μ : ℝ} (hμ : 0 < μ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, S.IsFreeFlow μ E u G) :
    ∃ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) ∧
      (∀ E ∈ TracelessSym, ∀ u G, S.IsFreeFlow μ E u G → S.meanDissip μ E G = C E) ∧
      (∀ k, μ * (1 - S.phi)⁻¹ ≤ mu k) ∧ ∀ k, μ < mu k := by
  obtain ⟨L, hs, hc⟩ := efSelect S μ flows
  obtain ⟨mu, ⟨p⟩⟩ := efPrincipal L hs
  have hl : ∀ k, μ * (1 - S.phi)⁻¹ ≤ mu k :=
    efLower S hμ flows p hc
  have hstrict : μ < μ * (1 - S.phi)⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ (sub_pos.mpr S.phi_lt_one)]
    nlinarith only [mul_pos hμ (efPhiPos S hN)]
  exact ⟨fun E => L E E, mu, ⟨p⟩, hc, hl, fun k => hstrict.trans_le (hl k)⟩
private lemma efRotMem {E R : M3} (hE : IsStrainRate E) (hR : Rᵀ * R = 1) :
    R * E * Rᵀ ∈ TracelessSym := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hE.symm, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, one_mul, hE.trace_zero]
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
  obtain ⟨C, mu, hp, hc, _, hgt⟩ := effective_tensor S hN hμ flows
  have hMK : MiltonKohnBound mu μ (muHS μ S.phi) :=
    ⟨hgt, trace C mu hp hc⟩
  obtain ⟨p⟩ := hp
  have hb := (thm4_i_orientation p hμ (efPhiPos S hN) S.phi_lt_one hMK hnu hE).1
  refine le_trans hb (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards [hnu.orth] with R hR
  have hr := efRotMem hE hR
  obtain ⟨u, G, hf⟩ := flows (R * E * Rᵀ) hr
  rw [hD R hR u G hf, hc (R * E * Rᵀ) hr u G hf]
end SphereCell
end SuspensionViscosity