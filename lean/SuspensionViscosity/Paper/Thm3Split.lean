-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.DropFields
/-!
# Theorem 3 (i) and (ii): the splitting of the dissipation and the ceiling for surface tension
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
private theorem sym_add (A B : M3) :
    symPart (A + B) = symPart A + symPart B := by
  ext i j
  simp [symPart]
  ring
private theorem sym_smul (r : ℝ) (A : M3) :
    symPart (r • A) = r • symPart A := by
  ext i j
  simp [symPart]
  ring
private theorem sym_sub (A B : M3) :
    symPart (A - B) = symPart A - symPart B := by
  ext i j
  simp [symPart]
  ring
private theorem sym_trace (A : M3) : (symPart A).trace = A.trace := by
  simp [symPart, Matrix.trace, Fin.sum_univ_succ]
  ring
private theorem frob_comm' (A B : M3) : frob A B = frob B A := by
  unfold frob
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
private theorem frob_add' (A B C : M3) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]
private theorem frob_sub' (A B C : M3) :
    frob (A - B) C = frob A C - frob B C := by
  simp [frob, sub_mul, Finset.sum_sub_distrib]
private theorem frob_smul' (r : ℝ) (A B : M3) :
    frob (r • A) B = r * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]
private theorem frob_one' (A : M3) : frob 1 A = A.trace := by
  simp [frob, Matrix.one_apply, Matrix.trace]
private theorem frob_nonneg' (A : M3) : 0 ≤ frob A A := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
private theorem frob_eq_zero' (A : M3) (h : frob A A = 0) : A = 0 := by
  ext i j
  have h₁ : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  have h₂ : (∑ k, A i k * A i k) ≤ frob A A :=
    Finset.single_le_sum
      (fun l _ => Finset.sum_nonneg fun k _ => mul_self_nonneg (A l k))
      (Finset.mem_univ i)
  change A i j = 0
  nlinarith [h₁.trans h₂]
private theorem frob_le_norm' (A B : M3) (hB : 0 < frob B B) :
    frob A B ≤ normF A * normF B := by
  have h := frob_nonneg' (frob B B • A - frob A B • B)
  rw [frob_sub', frob_smul', frob_smul',
    frob_comm' A, frob_comm' B (frob B B • A - frob A B • B),
    frob_sub', frob_sub', frob_smul', frob_smul', frob_smul', frob_smul',
    frob_comm' B A] at h
  have hs : frob A B ^ 2 ≤ frob A A * frob B B := by
    apply (mul_le_mul_iff_right₀ hB).mp
    nlinarith only [h]
  unfold normF
  rw [← Real.sqrt_mul (frob_nonneg' A)]
  exact Real.le_sqrt_of_sq_le hs
private theorem inner_coords (u v : E3) :
    ⟪u, v⟫ = ∑ k, v k * u k := by
  simp [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ]
  <;> ring
private theorem quad_sym' (A : M3) (v : E3) :
    quad (symPart A) v = quad A v := by
  simp [quad, symPart, Fin.sum_univ_succ]
  ring
private theorem frob_outer' (v : E3) (A : M3) :
    frob (outer v v) A = quad A v := by
  unfold frob outer quad
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply]
  ring
private theorem quad_one' (v : E3) : quad 1 v = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  simp [quad, Matrix.one_apply]
namespace DropCell
variable {N : ℕ} (S : DropCell N) {μ lam ga : ℝ} {L : M3} {ue ug : E3 → E3} {Ge Gg : E3 → M3}
  {tre trg : Fin N → E3 → E3}
private def SqCell (G : E3 → M3) : Prop :=
  ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b))
private theorem sq_const (A : M3) : S.SqCell (fun _ => A) := by
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cell_lt_top⟩
  intro i j
  exact memLp_const _
private theorem sq_add {G K : E3 → M3} (hG : S.SqCell G) (hK : S.SqCell K) :
    S.SqCell (fun x => G x + K x) := by
  intro i j
  exact (hG i j).add (hK i j)
private theorem sq_sym {G : E3 → M3} (hG : S.SqCell G) (i j : Fin 3) :
    MemLp (fun x => symPart (G x) i j) 2 (volume.restrict (cell S.b)) := by
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  exact ((hG i j).add (hG j i)).const_mul _
private theorem diss_nonneg (hμ : 0 < μ) (hl : 0 ≤ lam)
    {G : E3 → M3} (hG : S.SqCell G) : 0 ≤ S.diss μ lam G :=
  (S.form_props hμ hl hG hG hG 1).2.2.2.1
private theorem form_symm (hμ : 0 < μ) (hl : 0 ≤ lam) {G K : E3 → M3}
    (hG : S.SqCell G) (hK : S.SqCell K) :
    S.form μ lam G K = S.form μ lam K G :=
  (S.form_props hμ hl hG hK hG 1).1
private theorem form_add_left (hμ : 0 < μ) (hl : 0 ≤ lam) {G K M : E3 → M3}
    (hG : S.SqCell G) (hK : S.SqCell K) (hM : S.SqCell M) :
    S.form μ lam (fun x => G x + M x) K = S.form μ lam G K + S.form μ lam M K :=
  (S.form_props hμ hl hG hK hM 1).2.1
private theorem form_add_right (hμ : 0 < μ) (hl : 0 ≤ lam) {G K M : E3 → M3}
    (hG : S.SqCell G) (hK : S.SqCell K) (hM : S.SqCell M) :
    S.form μ lam G (fun x => K x + M x) = S.form μ lam G K + S.form μ lam G M := by
  rw [S.form_symm hμ hl hG (S.sq_add hK hM), S.form_add_left hμ hl hK hG hM,
    S.form_symm hμ hl hK hG, S.form_symm hμ hl hM hG]
private theorem form_cs (hμ : 0 < μ) (hl : 0 ≤ lam) {G K : E3 → M3}
    (hG : S.SqCell G) (hK : S.SqCell K) :
    S.form μ lam G K ^ 2 ≤ S.diss μ lam G * S.diss μ lam K :=
  (S.form_props hμ hl hG hK hG 1).2.2.2.2
private theorem diss_zero_strain (hμ : 0 < μ) (hl : 0 ≤ lam)
    {G : E3 → M3} (hG : S.SqCell G) (hd : S.diss μ lam G = 0) :
    ∀ᵐ x ∂(volume.restrict (cell S.b)), S.visc μ lam x ≠ 0 → symPart (G x) = 0 := by
  classical
  let ν := volume.restrict (cell S.b)
  let f := fun x => frob (symPart (G x)) (symPart (G x))
  have hi : Integrable f ν := by
    unfold f frob
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (S.sq_sym hG i j).integrable_mul (S.sq_sym hG i j)
  have hi' : Integrable (fun x => 2 * S.visc μ lam x * f x) ν := by
    have heq : (fun x => 2 * S.visc μ lam x * f x) =
        (fun x => 2 * μ * f x) +
          S.drops.indicator (fun x => (2 * lam * μ - 2 * μ) * f x) := by
      funext x
      by_cases hx : x ∈ S.drops
      · simp [visc, hx]
        ring
      · simp [visc, hx]
    rw [heq]
    exact (hi.const_mul _).add ((hi.const_mul _).indicator S.measurableSet_drops)
  have hn : ∀ᵐ x ∂ν, 0 ≤ 2 * S.visc μ lam x * f x := by
    filter_upwards with x
    have hv : 0 ≤ S.visc μ lam x := by
      unfold visc
      split <;> positivity
    exact mul_nonneg (by positivity) (frob_nonneg' _)
  have hz : ∫ x, 2 * S.visc μ lam x * f x ∂ν = 0 := by
    unfold diss form at hd
    exact (mul_eq_zero.mp hd).resolve_left (inv_ne_zero S.V_pos.ne')
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi').mp hz
  filter_upwards [ha] with x hx
  intro hv
  apply frob_eq_zero'
  exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) hv)
private theorem surface_lp (i : Fin N) {f : E3 → ℝ} (hf : Continuous f) :
    MemLp f 2 (S.area i) := by
  letI := S.area_finite i
  obtain ⟨C, hC⟩ := ((S.compact i).image hf.norm).bddAbove
  apply MemLp.of_bound hf.aestronglyMeasurable C
  have hs : ∀ᵐ x ∂(S.area i), x ∈ frontier (S.D i) := ae_iff.mpr (S.area_supp i)
  filter_upwards [hs] with x hx
  have hx' : x ∈ closure (S.D i) := frontier_subset_closure hx
  rw [(S.compact i).isClosed.closure_eq] at hx'
  exact hC ⟨x, hx', rfl⟩
private theorem surface_int (i : Fin N) {f : E3 → ℝ} (hf : Continuous f) :
    Integrable f (S.area i) := by
  letI := S.area_finite i
  exact (S.surface_lp i hf).integrable (by norm_num)
private theorem trace_int {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) (i : Fin N) (f : E3 → ℝ) (hf : Continuous f) :
    Integrable (fun x => f x * ⟪tr i x, S.n i x⟫) (S.area i) := by
  simp only [inner_coords, Finset.mul_sum, ← mul_assoc]
  apply integrable_finsetSum
  intro k _
  have hn := S.n_cont i
  exact (S.surface_lp i (f := fun x => f x * S.n i x k) (by fun_prop)).integrable_mul
    (hv.l2_tr i k)
private theorem orient_pair (A : M3) :
    frob S.orient A = S.V⁻¹ * ∑ i, ∫ x, quad A (S.n i x) ∂(S.area i) := by
  have hi (i : Fin N) (k l : Fin 3) :
      Integrable (fun x => S.n i x k * S.n i x l * A k l) (S.area i) := by
    have hn := S.n_cont i
    apply S.surface_int
    fun_prop
  have hh (i : Fin N) :
      (∫ x, quad A (S.n i x) ∂(S.area i)) =
        ∑ k, ∑ l, (∫ x, S.n i x k * S.n i x l ∂(S.area i)) * A k l := by
    have heq : (fun x => quad A (S.n i x)) =
        fun x => ∑ k, ∑ l, S.n i x k * S.n i x l * A k l := by
      funext x
      unfold quad
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [heq, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [integral_finsetSum]
      · simp only [integral_mul_const]
      · exact fun l _ => hi i k l
    · intro k _
      apply integrable_finsetSum
      exact fun l _ => hi i k l
  simp only [frob, orient, Matrix.of_apply, hh, mul_assoc, Finset.sum_mul]
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : Fin N) (k : Fin 3) =>
      ∑ l, (∫ x, S.n i x k * S.n i x l ∂(S.area i)) * A k l)]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm
private theorem orient_symm (k l : Fin 3) : S.orient k l = S.orient l k := by
  simp only [orient, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _
private theorem orient_trace : S.orient.trace = S.Q := by
  rw [← frob_one', frob_comm', S.orient_pair]
  unfold Q
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫ _ : E3, (1 : ℝ) ∂(S.area i) := by
      apply integral_congr_ae
      filter_upwards [S.n_unit i] with x hx
      rw [quad_one', hx, one_pow]
    _ = _ := by simp [Measure.real]
private theorem orient_diag (k : Fin 3) : 0 ≤ S.orient k k := by
  simp only [orient, Matrix.of_apply]
  apply mul_nonneg (inv_nonneg.mpr S.V_pos.le)
  apply Finset.sum_nonneg
  intro i _
  exact integral_nonneg fun x => mul_self_nonneg _
private theorem orient_quad (v : E3) : 0 ≤ quad S.orient v := by
  rw [← frob_outer', frob_comm', S.orient_pair]
  apply mul_nonneg (inv_nonneg.mpr S.V_pos.le)
  apply Finset.sum_nonneg
  intro i _
  apply integral_nonneg
  intro x
  have heq : quad (outer v v) (S.n i x) =
      (∑ k, S.n i x k * v k) ^ 2 := by
    simp [quad, outer, Fin.sum_univ_succ]
    ring
  change 0 ≤ quad (outer v v) (S.n i x)
  rw [heq]
  exact sq_nonneg _
private theorem cap_pair (ga : ℝ) (A : M3) (hA : A.trace = 0) :
    frob (S.capStress ga) A = -ga * frob S.orient A := by
  rw [capStress, frob_smul', frob_sub', frob_smul', frob_one', hA]
  ring
private theorem affine_rate (hL : L.trace = 0)
    {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) :
    S.areaRate (withAffine L tr) = S.areaRate tr - frob S.orient (symPart L) := by
  have hA (i : Fin N) :
      Integrable (fun x => S.kap i x * ⟪mulV L x, S.n i x⟫) (S.area i) := by
    have hk := S.kap_cont i
    have hn := S.n_cont i
    apply S.surface_int
    simp only [inner_coords, mulV, WithLp.ofLp_toLp]
    fun_prop
  have hh (i : Fin N) :
      (∫ x, S.kap i x * ⟪withAffine L tr i x, S.n i x⟫ ∂(S.area i)) =
      (∫ x, S.kap i x * ⟪tr i x, S.n i x⟫ ∂(S.area i)) -
        ∫ x, quad (symPart L) (S.n i x) ∂(S.area i) := by
    simp only [withAffine, inner_add_left, mul_add]
    rw [integral_add (hA i) (S.trace_int hv i _ (S.kap_cont i)),
      (S.curvature_affine i L 0).2]
    simp only [frob_sub', frob_one', hL, zero_sub, frob_outer', quad_sym',
      integral_neg]
    ring
  unfold areaRate
  rw [S.orient_pair]
  simp only [hh, Finset.sum_sub_distrib]
  ring
private theorem drop_one (μ : ℝ) (G : E3 → M3) : S.dropStress μ 1 G = 0 := by
  ext i j
  simp [dropStress]
private theorem drop_sym (μ lam : ℝ) (G : E3 → M3) :
    symPart (S.dropStress μ lam G) = S.dropStress μ lam G := by
  have hs (i j : Fin 3) : S.dropStress μ lam G i j = S.dropStress μ lam G j i := by
    simp only [dropStress, Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply integral_congr_ae
    filter_upwards with x
    simp [symPart, add_comm]
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, hs j i]
  ring
private theorem drop_add_affine
    (he : S.IsPerField ue Ge tre) (hg : S.IsPerField ug Gg trg) (L : M3) (μ lam : ℝ) :
    S.dropStress μ lam (fun x => L + (Ge x + Gg x)) =
      (2 * (lam * μ - μ) * S.phi) • symPart L +
        S.dropStress μ lam Ge + S.dropStress μ lam Gg := by
  have hi {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
      (hv : S.IsPerField v G tr) (i : Fin N) (k l : Fin 3) :
      IntegrableOn (fun x => symPart (G x) k l) (S.D i) volume := by
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    exact (((hv.h1.weak.locInt_G k l).integrableOn_isCompact (S.compact i)).add
      ((hv.h1.weak.locInt_G l k).integrableOn_isCompact (S.compact i))).const_mul _
  ext k l
  have hh (i : Fin N) :
      (∫ x in S.D i, symPart (L + (Ge x + Gg x)) k l) =
        vol (S.D i) * symPart L k l +
          ((∫ x in S.D i, symPart (Ge x) k l) +
           (∫ x in S.D i, symPart (Gg x) k l)) := by
    letI : IsFiniteMeasure (volume.restrict (S.D i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (S.compact i).measure_lt_top⟩
    have hsum : Integrable
        (fun x => symPart (Ge x) k l + symPart (Gg x) k l)
        (volume.restrict (S.D i)) :=
      (hi he i k l).add (hi hg i k l)
    simp only [sym_add, Matrix.add_apply]
    rw [integral_add (integrable_const (symPart L k l)) hsum,
      integral_add (hi he i k l) (hi hg i k l)]
    simp [vol, Measure.real]
  simp only [dropStress, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, hh, Finset.sum_add_distrib, ← Finset.sum_mul, phi]
  ring
-- A constant strain with different multipliers in the two phases.
private def phaseTest (a b : ℝ) (A : M3) (x : E3) : M3 :=
  open Classical in if x ∈ S.drops then a • A else b • A
private theorem phase_sq (a b : ℝ) (A : M3) : S.SqCell (S.phaseTest a b A) := by
  classical
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cell_lt_top⟩
  intro i j
  have heq : (fun x => S.phaseTest a b A x i j) =
      (fun _ : E3 => b * A i j) +
        S.drops.indicator (fun _ => (a - b) * A i j) := by
    funext x
    by_cases hx : x ∈ S.drops
    · simp [phaseTest, hx]
      ring
    · simp [phaseTest, hx]
  rw [heq]
  exact (memLp_const _).add
    ((memLp_const _).indicator S.measurableSet_drops.nullMeasurableSet)
private theorem phase_pair (a b : ℝ) (hb : b ≠ 0) (A : M3) (G : E3 → M3)
    (μ lam : ℝ) :
    S.form μ lam (S.phaseTest a b A) G =
      b * S.form μ (lam * a / b) (fun _ => A) G := by
  classical
  unfold form
  rw [mul_left_comm b]
  apply congrArg (fun z : ℝ => S.V⁻¹ * z)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S.drops
  · simp only [phaseTest, visc, if_pos hx, sym_smul, frob_smul']
    field_simp
    <;> ring
  · simp only [phaseTest, visc, if_neg hx, sym_smul, frob_smul']
    ring
private theorem phase_self (a b : ℝ) (A : M3) (μ lam : ℝ) :
    S.diss μ lam (S.phaseTest a b A) =
      2 * μ * ((1 - S.phi) * b ^ 2 + lam * S.phi * a ^ 2) *
        frob (symPart A) (symPart A) := by
  classical
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cell_lt_top⟩
  have hv : vol (cell S.b ∩ S.drops) = ∑ i, vol (S.D i) := by
    have hp : IsPer S.b (fun _ => (1 : ℝ)) := fun _ _ => rfl
    have hi (i : Fin N) : IntegrableOn (fun _ => (1 : ℝ)) (S.D i) volume := by
      letI : IsFiniteMeasure (volume.restrict (S.D i)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (S.compact i).measure_lt_top⟩
      exact integrable_const _
    simpa [vol, Measure.real] using S.setIntegral_drops hp hi
  let F := frob (symPart A) (symPart A)
  let c := 2 * μ * b ^ 2 * F
  let d := 2 * lam * μ * a ^ 2 * F - c
  have heq :
      (fun x => 2 * S.visc μ lam x *
        frob (symPart (S.phaseTest a b A x)) (symPart (S.phaseTest a b A x))) =
      (fun x : E3 => c + S.drops.indicator (fun _ => d) x) := by
    funext x
    by_cases hx : x ∈ S.drops
    · simp only [Set.indicator_of_mem hx, phaseTest, visc, if_pos hx,
        sym_smul, frob_smul', frob_comm' (symPart A) (a • symPart A)]
      unfold d c F
      ring
    · simp only [Set.indicator_of_notMem hx, phaseTest, visc, if_neg hx,
        sym_smul, frob_smul', frob_comm' (symPart A) (b • symPart A)]
      unfold c F
      ring
  have hi : Integrable (fun _ : E3 => d) (volume.restrict (cell S.b)) :=
    integrable_const _
  unfold diss form
  rw [heq, integral_add (integrable_const c) (hi.indicator S.measurableSet_drops),
    integral_indicator S.measurableSet_drops, Measure.restrict_restrict S.measurableSet_drops,
    inter_comm S.drops]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  change S.V⁻¹ * (S.V * c + vol (cell S.b ∩ S.drops) * d) = _
  rw [hv]
  unfold d c F phi
  have hV := S.V_pos.ne'
  field_simp
  <;> ring
private theorem const_self (A : M3) (μ lam : ℝ) :
    S.form μ lam (fun _ => A) (fun _ => A) =
      2 * μ * (1 - S.phi + lam * S.phi) * frob (symPart A) (symPart A) := by
  have h := S.phase_self 1 1 A μ lam
  have heq : S.phaseTest 1 1 A = fun _ => A := by
    funext x
    simp [phaseTest]
  rw [heq] at h
  simpa [diss] using h
/-- The flow of the emulsion is the sum of the flow without surface tension and the relaxation flow. -/
theorem thm3_i_superposition (hμ : 0 < μ) (hl : 0 ≤ lam) (he : S.IsAffineFlow μ lam L ue Ge tre)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) :
    S.IsEmulsionFlow μ lam ga L (fun x => ue x + ug x) (fun x => Ge x + Gg x)
      (fun i x => tre i x + trg i x) ∧
    ∀ ut Gt tr, S.IsEmulsionFlow μ lam ga L ut Gt tr →
      ∀ᵐ x ∂(volume.restrict (cell S.b)), S.visc μ lam x ≠ 0 →
        symPart (Gt x) = symPart (Ge x + Gg x) := by
  have hs : S.IsEmulsionFlow μ lam ga L (fun x => ue x + ug x)
      (fun x => Ge x + Gg x) (fun i x => tre i x + trg i x) := by
    refine ⟨IsPerField.add S he.1 hg.1, ?_⟩
    intro v G trv hv
    simp only [← add_assoc]
    rw [S.form_add_left hμ hl (S.sq_add (S.sq_const L) he.1.h1.l2_G)
      hv.h1.l2_G hg.1.h1.l2_G, he.2 v G trv hv, hg.2 v G trv hv, zero_add]
  refine ⟨hs, ?_⟩
  intro ut Gt tr ht
  have hn := IsPerField.smul S (-1) hs.1
  have hd := IsPerField.add S ht.1 hn
  let K := fun x => Ge x + Gg x
  let D := fun x => Gt x + (-1 : ℝ) • K x
  have hD : S.SqCell D := hd.h1.l2_G
  have hK : S.SqCell K := hs.1.h1.l2_G
  have ht' := ht.2 _ _ _ hd
  have hs' := hs.2 _ _ _ hd
  change S.form μ lam (fun x => L + Gt x) D = _ at ht'
  change S.form μ lam (fun x => L + K x) D = _ at hs'
  rw [S.form_add_left hμ hl (S.sq_const L) hD ht.1.h1.l2_G] at ht'
  rw [S.form_add_left hμ hl (S.sq_const L) hD hK] at hs'
  have hz : S.diss μ lam D = 0 := by
    change S.form μ lam (fun x => Gt x + (-1 : ℝ) • K x) D = 0
    rw [S.form_add_left hμ hl ht.1.h1.l2_G hD hn.h1.l2_G,
      (S.form_props hμ hl hK hD hK (-1)).2.2.1]
    linarith only [ht', hs']
  filter_upwards [S.diss_zero_strain hμ hl hD hz] with x hx
  intro hv
  have hh := hx hv
  change symPart (Gt x + (-1 : ℝ) • K x) = 0 at hh
  rw [sym_add, sym_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hh
  exact hh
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
  dsimp only
  have hc := S.sq_const L
  have hge : S.SqCell Ge := he.1.h1.l2_G
  have hgg : S.SqCell Gg := hg.1.h1.l2_G
  have ha := S.sq_add hc hge
  have ho := he.2 _ _ _ hg.1
  have hee := he.2 _ _ _ he.1
  have hge' := hg.2 _ _ _ he.1
  have hgg' : S.diss μ lam Gg = -ga * S.areaRate trg := hg.2 _ _ _ hg.1
  have hd : frob (S.dropStress μ lam Gg) (symPart L) = ga * S.areaRate tre := by
    have hh := ho
    rw [S.form_add_left hμ hl hc hgg hge, S.form_const L hg.1,
      S.form_symm hμ hl hge hgg, hge'] at hh
    linarith
  have hcap : frob (S.capillaryStress μ lam ga Gg) (symPart L) =
      ga * S.areaRate (withAffine L tre) := by
    rw [capillaryStress, frob_add', hd,
      S.cap_pair ga _ ((sym_trace L).trans hL), S.affine_rate hL he.1]
    ring
  have hcap' : frob (S.capillaryStress μ lam ga Gg) (symPart L) =
      S.diss μ lam Gg + ga * (S.areaRate (withAffine L tre) + S.areaRate trg) := by
    rw [hcap, hgg']
    ring
  have hde : S.diss μ lam (fun x => L + Ge x) =
      2 * μ * (1 - S.phi + lam * S.phi) * frob (symPart L) (symPart L) +
        frob (S.dropStress μ lam Ge) (symPart L) := by
    unfold diss
    rw [S.form_add_right hμ hl ha hc hge, hee, add_zero,
      S.form_symm hμ hl ha hc, S.form_add_right hμ hl hc hc hge,
      S.const_self, S.form_const L he.1]
  refine ⟨ho, ?_, hcap', hcap, hgg', S.diss_nonneg hμ hl hgg⟩
  rw [show S.diss μ lam (fun x => L + Ge x) + S.diss μ lam Gg +
      ga * (S.areaRate (withAffine L tre) + S.areaRate trg) =
      S.diss μ lam (fun x => L + Ge x) +
        frob (S.capillaryStress μ lam ga Gg) (symPart L) by rw [hcap']; ring]
  rw [stress, S.drop_add_affine he.1 hg.1, hde, capillaryStress]
  simp only [frob_add', frob_smul']
  ring
/-- The floor of Reuss for the flow without surface tension. -/
theorem thm3_i_reuss (_hN : 0 < N) (hμ : 0 < μ) (hl : 0 ≤ lam) (hE : IsStrainRate (symPart L))
    (he : S.IsAffineFlow μ lam L ue Ge tre) :
    2 * muReuss μ S.phi lam * frob (symPart L) (symPart L) ≤ S.diss μ lam (fun x => L + Ge x) := by
  have hG := S.sq_add (S.sq_const L) he.1.h1.l2_G
  by_cases hz : lam = 0
  · simpa [muReuss, hz] using S.diss_nonneg hμ hl hG
  have hp : 0 < lam := lt_of_le_of_ne hl (Ne.symm hz)
  let F := frob (symPart L) (symPart L)
  let d := 1 - S.phi + S.phi / lam
  have hF : 0 < F := hE.ne_zero
  have hd : 0 < d :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr S.phi_bounds.2.1)
      (div_nonneg S.phi_bounds.1 hl)
  have hc := S.form_cs hμ hl (S.phase_sq (1 / lam) 1 L) hG
  have hpair : S.form μ lam (S.phaseTest (1 / lam) 1 L) (fun x => L + Ge x) =
      2 * μ * F := by
    rw [S.phase_pair _ _ one_ne_zero, show lam * (1 / lam) / 1 = 1 by field_simp,
      one_mul, S.form_add_right hμ (by norm_num : (0 : ℝ) ≤ 1)
        (S.sq_const L) (S.sq_const L) he.1.h1.l2_G,
      S.const_self, S.form_const L he.1, S.drop_one]
    simp [frob, F]
    <;> ring
  have hself : S.diss μ lam (S.phaseTest (1 / lam) 1 L) = 2 * μ * d * F := by
    rw [S.phase_self]
    unfold d F
    field_simp
    <;> ring
  rw [hpair, hself] at hc
  rw [muReuss, if_neg hz]
  change 2 * (μ / d) * F ≤ _
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * μ * d * F by positivity)).mp
  calc
    _ = (2 * μ * F) ^ 2 := by field_simp
    _ ≤ _ := hc
private theorem centered_work {v : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (hv : S.IsPerField v G tr) (ga : ℝ) :
    ga * (S.V)⁻¹ * ∑ i, ∫ x, (S.kap i x -
        ((S.area i univ).toReal)⁻¹ * ∫ y, S.kap i y ∂(S.area i)) *
          ⟪tr i x, S.n i x⟫ ∂(S.area i) =
      ga * S.areaRate tr := by
  unfold areaRate
  rw [mul_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let c := ((S.area i univ).toReal)⁻¹ * ∫ y, S.kap i y ∂(S.area i)
  have hi := S.trace_int hv i (fun _ => c) continuous_const
  simp only [sub_mul]
  rw [integral_sub (S.trace_int hv i _ (S.kap_cont i)) hi,
    integral_const_mul, IsPerField.flux_eq_zero S hv i, mul_zero, sub_zero]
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
  have hw (v G tr) (hv : S.IsPerField v G tr) :
      (ga * S.V⁻¹ * ∑ i, ∫ x, (S.kap i x -
          ((S.area i univ).toReal)⁻¹ * ∫ y, S.kap i y ∂(S.area i)) *
            ⟪tr i x, S.n i x⟫ ∂(S.area i)) ^ 2 =
        S.form μ lam Gg G ^ 2 := by
    rw [S.centered_work hv, hg.2 v G tr hv]
    ring
  constructor
  · intro v G tr hv
    rw [hw v G tr hv]
    exact S.form_cs hμ hl hg.1.h1.l2_G hv.h1.l2_G
  · intro hd
    constructor
    · refine ⟨ug, Gg, trg, hg.1, hd, ?_⟩
      rw [hw ug Gg trg hg.1]
      change S.diss μ lam Gg = S.diss μ lam Gg ^ 2 / S.diss μ lam Gg
      field_simp
    · rintro q ⟨v, G, tr, hv, hn, rfl⟩
      rw [hw v G tr hv]
      exact (div_le_iff₀ (lt_of_le_of_ne (S.diss_nonneg hμ hl hv.h1.l2_G)
        (Ne.symm hn))).mpr (S.form_cs hμ hl hg.1.h1.l2_G hv.h1.l2_G)
private theorem surface_constant (i : Fin N)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → ∫ x, φ x ∂(S.area i) = 0 →
      ∫ x, S.kap i x * φ x ∂(S.area i) = 0) :
    ∃ k : ℝ, ∀ᵐ x ∂(S.area i), S.kap i x = k := by
  letI := S.area_finite i
  let m := (S.area i univ).toReal
  have hm : 0 < m := ENNReal.toReal_pos (S.area_pos i).ne' (measure_ne_top _ _)
  let c := (∫ x, S.kap i x ∂(S.area i)) / m
  refine ⟨c, ?_⟩
  have hz : (fun x => S.kap i x - c) =ᵐ[S.area i] (fun _ => (0 : ℝ)) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact ((S.surface_int i (S.kap_cont i)).sub (integrable_const c)).locallyIntegrable
    · intro φ hφ _
      let d := (∫ x, φ x ∂(S.area i)) / m
      have hi := S.surface_int i hφ.continuous
      have hk := S.surface_int i (S.kap_cont i)
      have hki : Integrable (fun x => S.kap i x * φ x) (S.area i) :=
        S.surface_int i ((S.kap_cont i).mul hφ.continuous)
      have hd : (∫ x, φ x - d ∂(S.area i)) = 0 := by
        rw [integral_sub hi (integrable_const d), integral_const]
        change (∫ x, φ x ∂(S.area i)) - m * d = 0
        unfold d
        field_simp
        <;> ring
      have he := h (fun x => φ x - d) (hφ.sub contDiff_const) hd
      simp only [mul_sub] at he
      rw [integral_sub hki (hk.mul_const d), integral_mul_const] at he
      have heq : (fun x => φ x • (S.kap i x - c)) =
          fun x => S.kap i x * φ x - φ x * c := by
        funext x
        simp only [smul_eq_mul]
        ring
      rw [heq, integral_sub hki (hi.mul_const c), integral_mul_const]
      unfold d at he
      unfold c
      field_simp at he ⊢
      <;> linarith
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx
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
  constructor
  · intro hd i
    apply S.surface_constant i
    intro φ hφ hzero
    obtain ⟨v, G, tr, hv, hi, hj⟩ := lifting i φ hφ hzero
    have hc := S.form_cs hμ hl hg.1.h1.l2_G hv.h1.l2_G
    rw [hd, zero_mul] at hc
    have hf : S.form μ lam Gg G = 0 := by nlinarith
    rw [hg.2 _ _ _ hv] at hf
    have hr := (mul_eq_zero.mp hf).resolve_left (neg_ne_zero.mpr hga.ne')
    unfold areaRate at hr
    have hs := (mul_eq_zero.mp hr).resolve_left (inv_ne_zero S.V_pos.ne')
    rw [Finset.sum_eq_single i] at hs
    · calc
        _ = ∫ x, S.kap i x * ⟪tr i x, S.n i x⟫ ∂(S.area i) := by
          apply integral_congr_ae
          filter_upwards [hi] with x hx
          rw [hx]
        _ = 0 := hs
    · intro j _ hji
      calc
        _ = ∫ _ : E3, (0 : ℝ) ∂(S.area j) := by
          apply integral_congr_ae
          filter_upwards [hj j hji] with x hx
          rw [hx, mul_zero]
        _ = 0 := integral_zero _ _
    · simp
  · intro h
    have hr : S.areaRate trg = 0 := by
      unfold areaRate
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨k, hk⟩ := h i
      calc
        _ = ∫ x, k * ⟪trg i x, S.n i x⟫ ∂(S.area i) := by
          apply integral_congr_ae
          filter_upwards [hk] with x hx
          rw [hx]
        _ = 0 := by
          rw [integral_const_mul, IsPerField.flux_eq_zero S hg.1 i, mul_zero]
    unfold diss
    rw [hg.2 _ _ _ hg.1, hr, mul_zero]
/-- At fixed geometry the dissipation of the relaxation flow is quadratic in the surface tension, so
`Δμ_γ = O(Ca⁻²)`. -/
theorem thm3_i_quadratic (hμ : 0 < μ) (hl : 0 ≤ lam) (hga : ga ≠ 0) (ga' : ℝ)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) {ug' : E3 → E3} {Gg' : E3 → M3}
    {trg' : Fin N → E3 → E3} (hg' : S.IsCapillaryFlow μ lam ga' ug' Gg' trg') :
    S.diss μ lam Gg' = (ga' / ga) ^ 2 * S.diss μ lam Gg := by
  have hs := S.form_symm hμ hl hg.1.h1.l2_G hg'.1.h1.l2_G
  rw [hg.2 _ _ _ hg'.1, hg'.2 _ _ _ hg.1] at hs
  unfold diss
  rw [hg'.2 _ _ _ hg'.1, hg.2 _ _ _ hg.1]
  field_simp
  <;> nlinarith [congrArg (fun x : ℝ => ga' * x) hs]
private theorem beta_algebra {p F D w : ℝ}
    (hμ : 0 < μ) (hl : 0 ≤ lam) (hp : 0 < p) (hp' : p < 1)
    (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hw : (lam - 1) * w = -(lam * (1 - p) + p) * F)
    (hc : w ^ 2 ≤ 2 * μ * ((1 - p) * p ^ 2 + lam * p * (p - 1) ^ 2) * F * D) :
    Real.sqrt F ≤ betaC μ p lam * Real.sqrt D := by
  let q := lam * (1 - p) + p
  have hq : 0 < q := add_pos_of_nonneg_of_pos
    (mul_nonneg hl (sub_nonneg.mpr hp'.le)) hp
  have hn : 0 ≤ 2 * μ * p * (1 - p) / q := by
    have := sub_pos.mpr hp'
    positivity
  have hs : F ≤ (lam - 1) ^ 2 * (2 * μ * p * (1 - p) / q) * D := by
    rcases hF.eq_or_lt with he | hf
    · rw [← he]
      positivity
    have h₁ := mul_le_mul_of_nonneg_left hc (sq_nonneg (lam - 1))
    rw [← mul_pow, hw] at h₁
    apply (mul_le_mul_iff_right₀ (show 0 < q ^ 2 * F by positivity)).mp
    calc
      _ = (-(lam * (1 - p) + p) * F) ^ 2 := by unfold q; ring
      _ ≤ _ := h₁
      _ = _ := by
        field_simp
        unfold q
        ring
  have ht := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hn),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at ht
  exact ht
/-- Eq. (2.20): both phases together bound the viscous part of the capillary stress. -/
theorem thm3_ii_beta (hμ : 0 < μ) (hl : 0 ≤ lam) (hN : 0 < N)
    (hg : S.IsCapillaryFlow μ lam ga ug Gg trg) :
    normF (S.capillaryStress μ lam ga Gg - S.capStress ga) ≤
      betaC μ S.phi lam * Real.sqrt (S.diss μ lam Gg) := by
  let p := S.phi
  let A := S.dropStress μ lam Gg
  have hp : 0 < p := S.phi_bounds.2.2 hN
  have ha : symPart A = A := S.drop_sym μ lam Gg
  have hc := S.form_cs hμ hl (S.phase_sq (p - 1) p A) hg.1.h1.l2_G
  rw [S.phase_self, ha] at hc
  have hw : (lam - 1) * S.form μ lam (S.phaseTest (p - 1) p A) Gg =
      -(lam * (1 - p) + p) * frob A A := by
    rw [S.phase_pair _ _ hp.ne', S.form_const A hg.1, ha]
    have heq : ((lam - 1) * p) • S.dropStress μ (lam * (p - 1) / p) Gg =
        (-(lam * (1 - p) + p)) • A := by
      ext k l
      simp only [A, dropStress, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      <;> ring
    rw [← mul_assoc, ← frob_smul', heq, frob_smul']
  rw [capillaryStress, add_sub_cancel_right]
  exact beta_algebra hμ hl hp S.phi_bounds.2.1 (frob_nonneg' A)
    (S.diss_nonneg hμ hl hg.1.h1.l2_G) hw hc
private theorem orient_minor :
    S.orient 0 1 ^ 2 ≤ S.orient 0 0 * S.orient 1 1 := by
  let a := S.orient 0 0
  let b := S.orient 0 1
  let c := S.orient 1 1
  have ha : 0 ≤ a := S.orient_diag 0
  have hc : 0 ≤ c := S.orient_diag 1
  have h (x y : ℝ) : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    have hv := S.orient_quad (WithLp.toLp 2 ![x, y, 0])
    simp [quad, Fin.sum_univ_succ, S.orient_symm 1 0] at hv
    unfold a b c
    nlinarith only [hv]
  change b ^ 2 ≤ a * c
  rcases ha.eq_or_lt with ha' | ha'
  · rcases hc.eq_or_lt with hc' | hc'
    · have h₁ := h 1 1
      have h₂ := h 1 (-1)
      have hb : b = 0 := by linarith
      rw [hb, ← ha', ← hc']
      norm_num
    · apply (mul_le_mul_iff_right₀ hc').mp
      nlinarith only [h c (-b)]
  · apply (mul_le_mul_iff_right₀ ha').mp
    nlinarith only [h b (-a)]
private theorem orient_psd : S.orient.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, S.orient_symm j i]
  · intro v
    have h := S.orient_quad (WithLp.toLp 2 v)
    simpa [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
private theorem ellipse_algebra {a b c d Q g : ℝ}
    (hg : 0 < g) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + (c + d) = Q) (hb : b ^ 2 ≤ a * c) :
    (-g * b) ^ 2 ≤
        (g * Q / 3 - (2 * (g * (c - a)) + g * (d - c)) / 3) *
        (g * Q / 3 + (g * (c - a) - g * (d - c)) / 3) ∧
    -(g * Q) ≤ g * (c - a) + 2 * (g * (d - c)) ∧
    (2 * (-g * b) / (g * Q)) ^ 2 + (g * (c - a) / (g * Q)) ^ 2 ≤
      (1 - d / Q) ^ 2 ∧
    (1 - d / Q) ^ 2 ≤ 1 := by
  have hQ : 0 ≤ Q := by linarith
  have h₁ : g * Q / 3 - (2 * (g * (c - a)) + g * (d - c)) / 3 = g * a := by
    rw [← hs]
    ring
  have h₂ : g * Q / 3 + (g * (c - a) - g * (d - c)) / 3 = g * c := by
    rw [← hs]
    ring
  rw [h₁, h₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg g)]
  · rw [← hs]
    nlinarith only [mul_nonneg hg.le hd]
  · rcases hQ.eq_or_lt with hz | hp
    · rw [← hz]
      simp
    · have heq : (2 * (-g * b) / (g * Q)) ^ 2 +
          (g * (c - a) / (g * Q)) ^ 2 =
          (4 * b ^ 2 + (c - a) ^ 2) / Q ^ 2 := by
        field_simp
        <;> ring
      have heq' : (1 - d / Q) ^ 2 = (a + c) ^ 2 / Q ^ 2 := by
        have hx : Q - d = a + c := by linarith
        rw [← hx]
        field_simp
        <;> ring
      rw [heq, heq']
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · rcases hQ.eq_or_lt with hz | hp
    · rw [← hz]
      simp
    · have hu : d / Q ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      have h₀ : 0 ≤ d / Q := div_nonneg hd hp.le
      nlinarith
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
  refine ⟨S.orient_psd, S.orient_trace, ?_⟩
  dsimp only
  have hs : S.orient 0 0 + (S.orient 1 1 + S.orient 2 2) = S.Q := by
    simpa [Matrix.trace, Fin.sum_univ_succ] using S.orient_trace
  have h₁ : S.capStress ga 0 1 = -ga * S.orient 0 1 := by
    simp [capStress, Matrix.one_apply]
  have h₂ : S.capStress ga 0 0 - S.capStress ga 1 1 =
      ga * (S.orient 1 1 - S.orient 0 0) := by
    simp [capStress]
    ring
  have h₃ : S.capStress ga 1 1 - S.capStress ga 2 2 =
      ga * (S.orient 2 2 - S.orient 1 1) := by
    simp [capStress]
    ring
  rw [h₁, h₂, h₃]
  exact ellipse_algebra hga (S.orient_diag 0) (S.orient_diag 1) (S.orient_diag 2)
    hs S.orient_minor
/-- Eq. (2.19), equal viscosities in simple shear `L = γ e_x ⊗ e_y` at an instant without change of the
area: the capillary shear stress is the dissipation divided by the shear rate, so it obeys the same
inequalities, and `Δμ_γ ≤ γ_s Q / (2γ)`. -/
theorem thm3_ii_equal_viscosity (hμ : 0 < μ) (hga : 0 < ga) {gd : ℝ} (hgd : 0 < gd)
    (he : S.IsAffineFlow μ 1 (gd • outer (basisVec 0) (basisVec 1)) ue Ge tre)
    (hg : S.IsCapillaryFlow μ 1 ga ug Gg trg)
    (hQ : S.areaRate (withAffine (gd • outer (basisVec 0) (basisVec 1)) tre) + S.areaRate trg = 0) :
    S.diss μ 1 Gg / gd = S.capStress ga 0 1 ∧
    S.diss μ 1 Gg / gd ^ 2 ≤ ga * S.Q / (2 * gd) := by
  have hL : (gd • outer (basisVec 0) (basisVec 1)).trace = 0 := by
    norm_num [Matrix.trace, Fin.sum_univ_succ, outer, basisVec]
  have hen := (S.thm3_i_energy hμ (by norm_num) hL he hg).2.2.1
  rw [hQ, mul_zero, add_zero, capillaryStress, S.drop_one, zero_add] at hen
  have hsym : S.capStress ga 1 0 = S.capStress ga 0 1 := by
    simp [capStress, Matrix.one_apply, S.orient_symm 1 0]
  have hpair : frob (S.capStress ga) (symPart (gd • outer (basisVec 0) (basisVec 1))) =
      S.capStress ga 0 1 * gd := by
    simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    norm_num [outer, basisVec, Fin.sum_univ_succ, hsym, Function.swap]
    <;> ring
  rw [hpair] at hen
  have hb : 2 * S.capStress ga 0 1 ≤ ga * S.Q := by
    have hv := S.orient_quad (WithLp.toLp 2 ![(1 : ℝ), 1, 0])
    simp [quad, Fin.sum_univ_succ, S.orient_symm 1 0] at hv
    have ht := S.orient_trace
    simp [Matrix.trace, Fin.sum_univ_succ] at ht
    have hh : -2 * S.orient 0 1 ≤ S.Q := by linarith [S.orient_diag 2]
    have hc : S.capStress ga 0 1 = -ga * S.orient 0 1 := by
      simp [capStress, Matrix.one_apply]
    rw [hc]
    nlinarith only [mul_le_mul_of_nonneg_left hh hga.le]
  constructor
  · exact (div_eq_iff hgd.ne').mpr hen.symm
  · rw [← hen]
    apply (div_le_div_iff₀ (by positivity : 0 < gd ^ 2)
      (by positivity : 0 < 2 * gd)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg gd)]
private theorem cap_upper (ga nE : ℝ) (hga : 0 < ga) (A : M3) (hA : A.trace = 0)
    (hn : ∀ v : E3, |quad A v| ≤ nE * ‖v‖ ^ 2) :
    frob (S.capStress ga) A ≤ ga * S.Q * nE := by
  rw [S.cap_pair ga A hA, S.orient_pair, Q]
  have hh (i : Fin N) :
      -(∫ x, quad A (S.n i x) ∂(S.area i)) ≤ (S.area i univ).toReal * nE := by
    letI := S.area_finite i
    have hi : Integrable (fun x => quad A (S.n i x)) (S.area i) := by
      have hc := S.n_cont i
      apply S.surface_int
      unfold quad
      fun_prop
    rw [← integral_neg]
    calc
      _ ≤ ∫ _ : E3, nE ∂(S.area i) := by
        apply integral_mono_ae hi.neg (integrable_const _)
        filter_upwards [S.n_unit i] with x hx
        have h := hn (S.n i x)
        rw [hx, one_pow, mul_one] at h
        exact (neg_le_abs _).trans h
      _ = _ := by simp [Measure.real]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hs
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ ga * S.V⁻¹ from mul_nonneg hga.le (inv_nonneg.mpr S.V_pos.le))
  linarith only [hm]
end DropCell
namespace EmulsionHistory
variable {N : ℕ} (H : EmulsionHistory N)
private structure Mean (f : ℝ → ℝ) (m : ℝ) : Prop where
  lim : HasLongTimeAverage f m
  int : ∀ T, IntervalIntegrable f volume 0 T
private theorem Mean.const (c : ℝ) : Mean (fun _ => c) c := by
  constructor
  · unfold HasLongTimeAverage
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    field_simp
  · intro T
    exact intervalIntegrable_const
private theorem Mean.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Mean f a) (hg : Mean g b) :
    Mean (fun t => f t + g t) (a + b) := by
  constructor
  · have hf' := hf.lim
    have hg' := hg.lim
    unfold HasLongTimeAverage at *
    apply (hf'.add hg').congr'
    filter_upwards with T
    rw [intervalIntegral.integral_add (hf.int T) (hg.int T), mul_add]
  · intro T
    exact (hf.int T).add (hg.int T)
private theorem Mean.scale {f : ℝ → ℝ} {a : ℝ} (hf : Mean f a) (c : ℝ) :
    Mean (fun t => c * f t) (c * a) := by
  constructor
  · have hf' := hf.lim
    unfold HasLongTimeAverage at *
    apply (tendsto_const_nhds.mul hf').congr'
    filter_upwards with T
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro T
    exact (hf.int T).const_mul c
private theorem Mean.le {f g : ℝ → ℝ} {a b : ℝ} (hf : Mean f a) (hg : Mean g b)
    (h : ∀ᵐ t, f t ≤ g t) : a ≤ b := by
  apply le_of_tendsto_of_tendsto hf.lim hg.lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  exact integral_mono_ae (hf.int T).1 (hg.int T).1 (ae_restrict_of_ae h)
private theorem Mean.eq_of_ae {f g : ℝ → ℝ} {a b : ℝ} (hf : Mean f a)
    (hg : HasLongTimeAverage g b) (h : f =ᵐ[volume] g) : a = b := by
  have ha := hf.lim
  unfold HasLongTimeAverage at ha hg
  apply tendsto_nhds_unique _ hg
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  exact congrArg (fun z : ℝ => T⁻¹ * z) (integral_congr_ae (ae_restrict_of_ae h))
private theorem trace_L : H.L.trace = 0 :=
  (sym_trace H.L).symm.trans H.strain.trace_zero
private theorem dissG_nonneg : ∀ᵐ t, 0 ≤ H.dissG t := by
  filter_upwards [H.capillary] with t ht
  exact (H.cellAt t).diss_nonneg H.μ_pos H.lam_nonneg ht.1.h1.l2_G
private theorem power_eq :
    ∀ᵐ t, H.power t = H.dissE t + H.dissG t + H.ga * H.Qdot t := by
  filter_upwards [H.affine, H.capillary] with t he hg
  exact ((H.cellAt t).thm3_i_energy H.μ_pos H.lam_nonneg H.trace_L he hg).2.1
/-- Eq. (2.17): if the area does not change on average, `μ_eff = ⟨μ_visc⟩ + Δμ_γ` with `Δμ_γ ≥ 0`, and
`μ_eff ≥ ⟨μ_visc⟩ ≥ μ_Reuss`. -/
theorem thm3_i_partition (hN : 0 < N) {P DE DG : ℝ} (hP : HasLongTimeAverage H.power P)
    (hE : HasLongTimeAverage H.dissE DE) (hG : HasLongTimeAverage H.dissG DG)
    (hQ : HasLongTimeAverage H.Qdot 0)
    (iE : ∀ T, IntervalIntegrable H.dissE volume 0 T) (iG : ∀ T, IntervalIntegrable H.dissG volume 0 T)
    (iQ : ∀ T, IntervalIntegrable H.Qdot volume 0 T) :
    H.toViscosity P = H.toViscosity DE + H.toViscosity DG ∧ 0 ≤ H.toViscosity DG ∧
    H.toViscosity DE ≤ H.toViscosity P ∧ muReuss H.μ H.phi H.lam ≤ H.toViscosity DE := by
  have me : Mean H.dissE DE := ⟨hE, iE⟩
  have mg : Mean H.dissG DG := ⟨hG, iG⟩
  have mq : Mean H.Qdot 0 := ⟨hQ, iQ⟩
  have heq := ((me.add mg).add (mq.scale H.ga)).eq_of_ae hP (by
    filter_upwards [H.power_eq] with t ht
    exact ht.symm)
  simp only [mul_zero, add_zero] at heq
  have hg : 0 ≤ DG := (Mean.const 0).le mg H.dissG_nonneg
  have hr : 2 * muReuss H.μ H.phi H.lam * frob (symPart H.L) (symPart H.L) ≤ DE := by
    apply (Mean.const _).le me
    filter_upwards [H.affine] with t ht
    have h := (H.cellAt t).thm3_i_reuss hN H.μ_pos H.lam_nonneg H.strain ht
    rw [H.phi_const t] at h
    exact h
  have hd : 0 < 2 * frob (symPart H.L) (symPart H.L) :=
    mul_pos (by norm_num) H.strain.ne_zero
  unfold toViscosity
  refine ⟨?_, div_nonneg hg hd.le, ?_, ?_⟩
  · rw [← heq, add_div]
  · exact div_le_div_of_nonneg_right (by linarith) hd.le
  · apply (le_div_iff₀ hd).mpr
    linarith only [hr]
private theorem beta_nonneg (hN : 0 < N) : 0 ≤ betaC H.μ H.phi H.lam := by
  unfold betaC
  exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
private theorem instantaneous_bound (hN : 0 < N) :
    ∀ᵐ t, H.dissG t + H.ga * H.Qdot t ≤
      frob ((H.cellAt t).capStress H.ga) (symPart H.L) +
      (betaC H.μ H.phi H.lam * normF (symPart H.L)) * Real.sqrt (H.dissG t) := by
  filter_upwards [H.affine, H.capillary] with t he hg
  let S := H.cellAt t
  let A := S.capillaryStress H.μ H.lam H.ga (H.Gg t) - S.capStress H.ga
  have hb := S.thm3_ii_beta H.μ_pos H.lam_nonneg hN hg
  change normF A ≤ betaC H.μ (H.cellAt t).phi H.lam * Real.sqrt (H.dissG t) at hb
  rw [H.phi_const t] at hb
  have hf := frob_le_norm' A (symPart H.L) H.strain.ne_zero
  have hm := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ normF (symPart H.L) from Real.sqrt_nonneg _)
  have hen := (S.thm3_i_energy H.μ_pos H.lam_nonneg H.trace_L he hg).2.2.1
  change frob (S.capillaryStress H.μ H.lam H.ga (H.Gg t)) (symPart H.L) =
    H.dissG t + H.ga * H.Qdot t at hen
  unfold A at hf hm
  rw [frob_sub', hen] at hf
  change H.dissG t + H.ga * H.Qdot t ≤ frob (S.capStress H.ga) (symPart H.L) + _
  linarith only [hf, hm]
private theorem mean_sqrt_bound {f s q : ℝ → ℝ} {D C b g : ℝ}
    (mf : Mean f D) (ms : Mean s C) (mq : Mean q 0)
    (h0 : ∀ᵐ t, 0 ≤ f t) (hb : 0 ≤ b)
    (h : ∀ᵐ t, f t + g * q t ≤ s t + b * Real.sqrt (f t)) :
    D ≤ max C 0 + b * Real.sqrt D := by
  have hd : 0 ≤ D := (Mean.const 0).le mf h0
  rcases hd.eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero, mul_zero, add_zero]
    exact le_max_right _ _
  let r := Real.sqrt D
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r ^ 2 = D := Real.sq_sqrt hd
  have hm : 2 * r * (D + g * 0) ≤ 2 * r * C + b * (D + r ^ 2) := by
    apply ((mf.add (mq.scale g)).scale (2 * r)).le
      ((ms.scale (2 * r)).add ((mf.add (Mean.const (r ^ 2))).scale b))
    filter_upwards [h0, h] with t ht hft
    have hy : 2 * r * Real.sqrt (f t) ≤ f t + r ^ 2 := by
      nlinarith only [sq_nonneg (Real.sqrt (f t) - r), Real.sq_sqrt ht]
    have h₁ := mul_le_mul_of_nonneg_left hft (show 0 ≤ 2 * r by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hy hb
    nlinarith only [h₁, h₂]
  have he : D ≤ C + b * r := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * r by positivity)).mp
    rw [hr2, mul_zero, add_zero] at hm
    nlinarith only [hm, congrArg (fun x : ℝ => b * x) hr2]
  exact he.trans (add_le_add_left (le_max_left C 0) _)
private theorem solve_ceiling {D C b F : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ b) (hf : 0 < F)
    (h : D ≤ max C 0 + b * Real.sqrt D) :
    D / (2 * F) ≤ 1 / (8 * F) * (b + Real.sqrt (b ^ 2 + 4 * max C 0)) ^ 2 := by
  let r := Real.sqrt D
  let z := Real.sqrt (b ^ 2 + 4 * max C 0)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = D := Real.sq_sqrt hd
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = b ^ 2 + 4 * max C 0 :=
    Real.sq_sqrt (by positivity)
  have hu : 2 * r ≤ b + z := by
    by_contra! hbad
    have hh : z < 2 * r - b := by linarith
    have hs := mul_self_lt_mul_self hz hh
    change D ≤ max C 0 + b * r at h
    nlinarith only [hs, hz2, hr2, h]
  have hs : 4 * D ≤ (b + z) ^ 2 := by
    nlinarith only [mul_self_le_mul_self (show 0 ≤ 2 * r by positivity) hu, hr2]
  change D / (2 * F) ≤ 1 / (8 * F) * (b + z) ^ 2
  field_simp
  <;> linarith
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
  have mg : Mean H.dissG DG := ⟨hG, iG⟩
  have mq : Mean H.Qdot 0 := ⟨hQ, iQ⟩
  have ms : Mean (fun t => frob ((H.cellAt t).capStress H.ga) (symPart H.L)) Scap :=
    ⟨hS, iS⟩
  have ma : Mean (fun t => (H.cellAt t).Q) Qm := ⟨hQm, iQm⟩
  have hd : 0 ≤ DG := (Mean.const 0).le mg H.dissG_nonneg
  have hb : 0 ≤ betaC H.μ H.phi H.lam * normF (symPart H.L) :=
    mul_nonneg (H.beta_nonneg hN) (Real.sqrt_nonneg _)
  constructor
  · have h := mean_sqrt_bound mg ms mq H.dissG_nonneg hb (H.instantaneous_bound hN)
    have hs := solve_ceiling hd hb H.strain.ne_zero h
    rw [mul_pow] at hs
    exact hs
  · have hh : Scap ≤ (H.ga * nE) * Qm := by
      apply ms.le (ma.scale (H.ga * nE))
      filter_upwards with t
      have hu := (H.cellAt t).cap_upper H.ga nE H.ga_pos (symPart H.L)
        H.strain.trace_zero hn
      linarith only [hu]
    linarith only [hh]
end EmulsionHistory
end SuspensionViscosity