-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.BallGauss
public import SuspensionViscosity.Proofs.LensWork
public import SuspensionViscosity.Paper.Thm2Graph
public import SuspensionViscosity.Proofs.Fields
public import SuspensionViscosity.Proofs.Traction
public import SuspensionViscosity.Paper.Thm2Clusters

/-!
# Theorem 2 (ii): the lower bound for the viscosity by force chains
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Network

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Network N ι)

private theorem inner_coords (u v : E3) :
    ⟪u, v⟫ = ∑ k, u k * v k := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem mulV_add' (A : M3) (u v : E3) :
    mulV A (u + v) = mulV A u + mulV A v := by
  ext i
  simp [mulV, mul_add, Finset.sum_add_distrib]

private theorem mulV_sub' (A : M3) (u v : E3) :
    mulV A (u - v) = mulV A u - mulV A v := by
  ext i
  simp [mulV, mul_sub, Finset.sum_sub_distrib]

private theorem mulV_smul' (A : M3) (t : ℝ) (u : E3) :
    mulV A (t • u) = t • mulV A u := by
  ext i
  simp [mulV, Finset.mul_sum, mul_left_comm]

private theorem inner_mulV_quad (A : M3) (u : E3) :
    ⟪u, mulV A u⟫ = quad A u := by
  rw [inner_coords]
  simp [mulV, quad, Finset.mul_sum, mul_assoc]

private theorem branch_eq_smul (e : ι) :
    K.branch e = ‖K.branch e‖ • K.dir e := by
  rw [dir, smul_inv_smul₀ (K.branch_pos e).ne']

private theorem inner_branch (e : ι) (E : M3) :
    ⟪K.dir e, mulV E (K.branch e)⟫ = K.elong E e := by
  calc
    _ = ⟪K.dir e, mulV E (‖K.branch e‖ • K.dir e)⟫ :=
      congrArg (fun x => ⟪K.dir e, mulV E x⟫) (K.branch_eq_smul e)
    _ = K.elong E e := by
      rw [mulV_smul', real_inner_smul_right, inner_mulV_quad]
      rfl

private theorem balance_at_vertex (f : ι → ℝ) (hf : K.inc *ᵥ f = 0)
    (W : Fin N → E3) (i : Fin N) :
    ∑ e, f e *
      (((if K.tgt e = i then (1 : ℝ) else 0) -
        (if K.src e = i then (1 : ℝ) else 0)) * ⟪K.dir e, W i⟫) = 0 := by
  have hk (k : Fin 3) :
      ∑ e, ((if K.tgt e = i then (1 : ℝ) else 0) -
        (if K.src e = i then (1 : ℝ) else 0)) * K.dir e k * f e = 0 := by
    have hh := congrFun hf (i, k)
    simpa [Matrix.mulVec, dotProduct, inc] using hh
  simp only [inner_coords, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  calc
    _ = (∑ e, ((if K.tgt e = i then (1 : ℝ) else 0) -
          (if K.src e = i then (1 : ℝ) else 0)) * K.dir e k * f e) * W i k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := by rw [hk, zero_mul]

private theorem balanced_work (f : ι → ℝ) (hf : K.inc *ᵥ f = 0)
    (W : Fin N → E3) :
    ∑ e, f e * ⟪K.dir e, W (K.tgt e) - W (K.src e)⟫ = 0 := by
  calc
    _ = ∑ e, ∑ i, f e *
        (((if K.tgt e = i then (1 : ℝ) else 0) -
          (if K.src e = i then (1 : ℝ) else 0)) * ⟪K.dir e, W i⟫) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.mul_sum]
      simp [sub_mul, ite_mul, Finset.sum_sub_distrib, inner_sub_right]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => K.balance_at_vertex f hf W i

private theorem balanced_elong (f : ι → ℝ) (hf : K.inc *ᵥ f = 0)
    (E : M3) (Vel : Fin N → E3) :
    (∑ e, f e * ⟪K.dir e,
      Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e)) - Vel (K.src e)⟫) =
      f ⬝ᵥ K.elong E := by
  let W : Fin N → E3 := fun i => Vel i - mulV E (K.c i)
  have he (e : ι) :
      Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e)) - Vel (K.src e) =
        mulV E (K.branch e) + (W (K.tgt e) - W (K.src e)) := by
    rw [branch, mulV_sub', mulV_add']
    dsimp [W]
    abel
  simp only [he, inner_add_right, K.inner_branch, mul_add, Finset.sum_add_distrib]
  rw [K.balanced_work f hf W, add_zero]
  rfl

private theorem frob_nonneg' (A : M3) : 0 ≤ frob A A := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

private theorem symPart_eq_self {A : M3} (ha : Aᵀ = A) :
    symPart A = A := by
  rw [symPart, ha]
  ext i j
  simp
  <;> ring

private theorem dev_frob (A B : M3) :
    frob (devPart A) B = frob A B - A.trace / 3 * B.trace := by
  simp [frob, devPart, Matrix.trace, Matrix.one_apply, sub_mul,
    mul_ite, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem trace_sym_zero {E G : M3} (hE : IsStrainRate E)
    (hG : G.trace = 0) : (symPart (E + G)).trace = 0 := by
  simp [symPart, Matrix.trace_add, Matrix.trace_smul, hE.trace_zero, hG]

private theorem scalar_square {μ : ℝ} (hμ : 0 < μ) (t a b : ℝ) :
    2 * t * (a * b) ≤ 2 * μ * (b * b) + t ^ 2 * (1 / (2 * μ)) * (a * a) := by
  have hs := sq_nonneg (2 * μ * b - t * a)
  field_simp
  nlinarith

private theorem matrix_square {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (A B : M3)
    (hb : B.trace = 0) :
    2 * t * frob A B ≤ 2 * μ * frob B B +
      t ^ 2 * (1 / (2 * μ) * frob (devPart A) (devPart A)) := by
  have he : frob (devPart A) B = frob A B := by
    rw [dev_frob, hb, mul_zero, sub_zero]
  rw [← he, ← mul_assoc (t ^ 2)]
  simp only [frob, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => scalar_square hμ t (devPart A i j) (B i j)

private theorem surface_square {μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b)
    (t : ℝ) (v s n : E3) (hs : ⟪s, n⟫ = 0) (hz : b = 0 → s = 0) :
    2 * t * ⟪v, s⟫ ≤ μ / b * ⟪s, s⟫ +
      t ^ 2 * (b / μ * ‖v - ⟪v, n⟫ • n‖ ^ 2) := by
  by_cases hb0 : b = 0
  · simp [hb0, hz hb0]
  have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
  let z := v - ⟪v, n⟫ • n
  have hzs : ⟪s, z⟫ = ⟪v, s⟫ := by
    dsimp [z]
    rw [inner_sub_right, real_inner_smul_right, hs, mul_zero, sub_zero,
      real_inner_comm]
  have hn := sq_nonneg ‖μ • s - (t * b) • z‖
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hzs,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at hn
  change 2 * t * ⟪v, s⟫ ≤ μ / b * ⟪s, s⟫ + t ^ 2 * (b / μ * ‖z‖ ^ 2)
  rw [real_inner_self_eq_norm_sq]
  field_simp
  nlinarith

private theorem integrated_square {α : Type*} [MeasurableSpace α] {m : Measure α}
    {w p c : α → ℝ} (t : ℝ) (hp : Integrable p m) (hc : Integrable c m)
    (hp0 : ∀ᵐ x ∂m, 0 ≤ p x) (hc0 : ∀ᵐ x ∂m, 0 ≤ c x)
    (h : ∀ᵐ x ∂m, 2 * t * w x ≤ p x + t ^ 2 * c x) :
    2 * t * (∫ x, w x ∂m) ≤ (∫ x, p x ∂m) + t ^ 2 * (∫ x, c x ∂m) := by
  by_cases hw : Integrable w m
  · have hi := integral_mono_ae (hw.const_mul (2 * t))
      (hp.add (hc.const_mul (t ^ 2))) h
    simp only [Pi.add_apply] at hi
    rw [integral_const_mul, integral_add hp (hc.const_mul (t ^ 2)),
      integral_const_mul] at hi
    exact hi
  · rw [integral_undef hw, mul_zero]
    exact add_nonneg (integral_nonneg_of_ae hp0)
      (mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae hc0))

private theorem stress_cost_integrable {g : Gap} (q : g.Profile) :
    IntegrableOn (fun x => frob (devPart (q.stress x)) (devPart (q.stress x)))
      g.lens volume := by
  have hreg := thm2_i_regular q
  have hσ := hreg.2.2.2.2.1
  have htrace : MemLp (fun x => (q.stress x).trace) 2 (volume.restrict g.lens) := by
    simp [Matrix.trace, Fin.sum_univ_three, add_assoc]
    exact (hσ 0 0).add ((hσ 1 1).add (hσ 2 2))
  have hd (i j : Fin 3) :
      MemLp (fun x => devPart (q.stress x) i j) 2 (volume.restrict g.lens) := by
    simp [devPart, div_eq_mul_inv, mul_assoc]
    exact (hσ i j).sub (htrace.mul_const ((3 : ℝ)⁻¹ * (1 : M3) i j))
  have hs (x : E3) : (devPart (q.stress x))ᵀ = devPart (q.stress x) := by
    simp [devPart, hreg.1 x]
  have hi := integrableOn_frob_symPart
    (G := fun x => devPart (q.stress x)) (H := fun x => devPart (q.stress x))
    hd hd
  simpa only [symPart_eq_self (hs _)] using hi

private def bulkDensity (μ : ℝ) (E : M3) (Gt : E3 → M3) (x : E3) :=
  2 * μ * frob (symPart (E + Gt x)) (symPart (E + Gt x))

private theorem bulk_nonneg {μ : ℝ} (hμ : 0 < μ) (E : M3) (Gt : E3 → M3)
    (x : E3) : 0 ≤ bulkDensity μ E Gt x :=
  mul_nonneg (by positivity) (frob_nonneg' _)

private theorem bulk_integrable {μ : ℝ} {sl : Fin N → ℝ} {E : M3}
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    {Vel om : Fin N → E3} (h : K.IsSlipField sl E ut Gt tr Vel om) :
    IntegrableOn (bulkDensity μ E Gt) K.fluid volume := by
  have hfin : volume K.fluid < ⊤ :=
    lt_of_le_of_lt (measure_mono (show K.fluid ⊆ cell K.b from fun _ hx => hx.1))
      volume_cell_lt_top
  letI : IsFiniteMeasure (volume.restrict K.fluid) :=
    ⟨by simpa using hfin⟩
  have hG (i j : Fin 3) :
      MemLp (fun x => (E + Gt x) i j) 2 (volume.restrict K.fluid) := by
    exact (memLp_const (μ := volume.restrict K.fluid) (p := 2) (E i j)).add
      (h.field.l2_G i j)
  exact (integrableOn_frob_symPart (G := fun x => E + Gt x)
    (H := fun x => E + Gt x) hG hG).const_mul (2 * μ)

private theorem bulk_square {g : Gap} (q : g.Profile) {μ : ℝ} (hμ : 0 < μ)
    {E : M3} (hE : IsStrainRate E) {Gt : E3 → M3}
    (hp : IntegrableOn (bulkDensity μ E Gt) g.lens volume)
    (ht : ∀ᵐ x ∂(volume.restrict g.lens), (Gt x).trace = 0) (t : ℝ) :
    2 * t * (∫ x in g.lens, frob (q.stress x) (symPart (E + Gt x))) ≤
      (∫ x in g.lens, bulkDensity μ E Gt x) +
      t ^ 2 * (1 / (2 * μ) *
        (∫ x in g.lens, frob (devPart (q.stress x)) (devPart (q.stress x)))) := by
  have hc := (stress_cost_integrable q).const_mul (1 / (2 * μ))
  have hh := integrated_square
    (w := fun x => frob (q.stress x) (symPart (E + Gt x)))
    (p := bulkDensity μ E Gt)
    (c := fun x => 1 / (2 * μ) * frob (devPart (q.stress x)) (devPart (q.stress x)))
    t hp hc
    (Eventually.of_forall (bulk_nonneg hμ E Gt))
    (Eventually.of_forall fun x => mul_nonneg (by positivity) (frob_nonneg' _))
    (by
      filter_upwards [ht] with x hx
      exact matrix_square hμ t (q.stress x) (symPart (E + Gt x))
        (trace_sym_zero hE hx))
  rw [integral_const_mul] at hh
  exact hh

private abbrev UnitDir := ↥(Metric.sphere (0 : E3) 1)

private abbrev dirMeasure : Measure UnitDir :=
  (volume : Measure E3).toSphere

private def slipDensity (μ b : ℝ) (s : E3 → E3) (v : UnitDir) :=
  μ / b * ⟪s (v : E3), s (v : E3)⟫

private theorem slipDensity_nonneg {μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b)
    (s : E3 → E3) (v : UnitDir) :
    0 ≤ slipDensity μ b s v := by
  rw [slipDensity, real_inner_self_eq_norm_sq]
  exact mul_nonneg (div_nonneg hμ.le hb) (sq_nonneg _)

private theorem slip_memLp {sl : Fin N → ℝ} {E : M3}
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    {Vel om : Fin N → E3} (h : K.IsSlipField sl E ut Gt tr Vel om)
    (i : Fin N) (k : Fin 3) :
    MemLp (fun v : UnitDir => K.slipVel E tr Vel om i (v : E3) k) 2 dirMeasure := by
  let r : UnitDir → ℝ := fun v =>
    (mulV E (K.c i + K.a i • (v : E3)) - Vel i -
      cross3 (om i) (K.a i • (v : E3))) k
  have hr : Continuous r := by
    dsimp [r]
    fin_cases k <;> simp [mulV, cross3, Fin.sum_univ_three] <;> fun_prop
  haveI : CompactSpace UnitDir :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  have hr2 : MemLp r 2 dirMeasure :=
    MemLp.of_bound hr.aestronglyMeasurable C
      (Eventually.of_forall fun v => hC v (mem_univ v))
  have he :
      (fun v : UnitDir => K.slipVel E tr Vel om i (v : E3) k) =
      (fun v : UnitDir => r v + tr i (v : E3) k) := by
    funext v
    simp [SphereCell.slipVel, r]
    <;> ring
  rw [he]
  exact hr2.add (h.field.l2_tr i k)

private theorem slip_integrable {μ : ℝ} {sl : Fin N → ℝ} {E : M3}
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    {Vel om : Fin N → E3} (h : K.IsSlipField sl E ut Gt tr Vel om)
    (i : Fin N) :
    Integrable (slipDensity μ (sl i) (K.slipVel E tr Vel om i)) dirMeasure := by
  have hi (k : Fin 3) := (K.slip_memLp h i k).integrable_mul (K.slip_memLp h i k)
  unfold slipDensity
  simp only [inner_coords, Fin.sum_univ_three, add_assoc]
  exact ((hi 0).add ((hi 1).add (hi 2))).const_mul (μ / sl i)

private def normalPatch (c : E3) (a : ℝ) (D : Set E3) : Set UnitDir :=
  (fun v : UnitDir => c + a • (v : E3)) ⁻¹' D

private theorem measurable_normalPatch {c : E3} {a : ℝ} {D : Set E3}
    (hd : MeasurableSet D) : MeasurableSet (normalPatch c a D) :=
  hd.preimage (show Continuous (fun v : UnitDir => c + a • (v : E3)) by
    fun_prop).measurable

private theorem cap_cost_integrable {g : Gap} (q : g.Profile)
    (c : E3) (a : ℝ) (D : Set E3) (ha : 0 < a) (hd : MeasurableSet D)
    (hD : ∀ x ∈ D, g.r x ≤ g.R ∧ |g.z x| ≤ g.h + g.ai + g.aj) :
    Integrable (fun v : UnitDir =>
      (D.indicator fun x => ‖q.tanTraction (a⁻¹ • (x - c)) x‖ ^ 2)
        (c + a • (v : E3))) dirMeasure :=
  tanTraction_sq_integrable q c ha hd hD

private theorem cap_square {g : Gap} (q : g.Profile)
    (c : E3) (a : ℝ) (D : Set E3) (ha : 0 < a) (hd : MeasurableSet D)
    (hD : ∀ x ∈ D, g.r x ≤ g.R ∧ |g.z x| ≤ g.h + g.ai + g.aj)
    {μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (s : E3 → E3)
    (hi : Integrable (slipDensity μ b s) dirMeasure)
    (hs : ∀ᵐ (v : UnitDir) ∂dirMeasure, ⟪s (v : E3), (v : E3)⟫ = 0)
    (hz : b = 0 → ∀ᵐ (v : UnitDir) ∂dirMeasure, s (v : E3) = 0) (t : ℝ) :
    2 * t * sphereInt c a (D.indicator fun x =>
      ⟪mulV (q.stress x) (a⁻¹ • (x - c)), s (a⁻¹ • (x - c))⟫) ≤
      a ^ 2 * (∫ v, (normalPatch c a D).indicator (slipDensity μ b s) v ∂dirMeasure) +
      t ^ 2 * (b / μ * sphereInt c a (D.indicator fun x =>
        ‖q.tanTraction (a⁻¹ • (x - c)) x‖ ^ 2)) := by
  let w : UnitDir → ℝ := fun v =>
    (D.indicator fun x =>
      ⟪mulV (q.stress x) (a⁻¹ • (x - c)), s (a⁻¹ • (x - c))⟫)
      (c + a • (v : E3))
  let C : UnitDir → ℝ := fun v =>
    (D.indicator fun x => ‖q.tanTraction (a⁻¹ • (x - c)) x‖ ^ 2)
      (c + a • (v : E3))
  let p := (normalPatch c a D).indicator (slipDensity μ b s)
  have hp : Integrable p dirMeasure := hi.indicator (measurable_normalPatch hd)
  have hc : Integrable C dirMeasure := cap_cost_integrable q c a D ha hd hD
  have hp0 (v : UnitDir) : 0 ≤ p v := by
    by_cases hv : v ∈ normalPatch c a D
    · simpa [p, hv] using slipDensity_nonneg hμ hb s v
    · simp [p, hv]
  have hc0 (v : UnitDir) : 0 ≤ C v := by
    by_cases hv : c + a • (v : E3) ∈ D
    · simp only [C, indicator_of_mem hv]
      exact sq_nonneg _
    · simp [C, hv]
  have hz' : ∀ᵐ (v : UnitDir) ∂dirMeasure, b = 0 → s (v : E3) = 0 := by
    by_cases h0 : b = 0
    · filter_upwards [hz h0] with v hv
      exact fun _ => hv
    · exact Eventually.of_forall fun _ h => (h0 h).elim
  have hpoint : ∀ᵐ v ∂dirMeasure, 2 * t * w v ≤ p v + t ^ 2 * (b / μ * C v) := by
    filter_upwards [hs, hz'] with v hv hv0
    have hn : a⁻¹ • (c + a • (v : E3) - c) = (v : E3) := by
      rw [add_sub_cancel_left, inv_smul_smul₀ ha.ne']
    by_cases hm : c + a • (v : E3) ∈ D
    · have hm' : v ∈ normalPatch c a D := hm
      simp only [w, p, C, indicator_of_mem hm, indicator_of_mem hm', hn, slipDensity,
        Gap.Profile.tanTraction]
      exact surface_square hμ hb t (mulV (q.stress (c + a • (v : E3))) (v : E3))
        (s (v : E3)) (v : E3) hv hv0
    · have hm' : v ∉ normalPatch c a D := hm
      simp [w, p, C, hm, hm']
  have hh := integrated_square (w := w) (p := p) (c := fun v => b / μ * C v)
    t hp (hc.const_mul (b / μ)) (Eventually.of_forall hp0)
    (Eventually.of_forall fun v => mul_nonneg (div_nonneg hb hμ.le) (hc0 v)) hpoint
  rw [integral_const_mul] at hh
  change 2 * t * (a ^ 2 * ∫ v, w v ∂dirMeasure) ≤
    a ^ 2 * (∫ v, p v ∂dirMeasure) +
      t ^ 2 * (b / μ * (a ^ 2 * ∫ v, C v ∂dirMeasure))
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

private theorem gap_r_cont (g : Gap) : Continuous g.r := by
  unfold Gap.r Gap.rad Gap.z
  fun_prop

private theorem gap_z_cont (g : Gap) : Continuous g.z := by
  unfold Gap.z
  fun_prop

private theorem gap_zi_cont (g : Gap) : Continuous (fun x => g.zi (g.r x)) := by
  have hr := gap_r_cont g
  unfold Gap.zi
  fun_prop

private theorem gap_zj_cont (g : Gap) : Continuous (fun x => g.zj (g.r x)) := by
  have hr := gap_r_cont g
  unfold Gap.zj
  fun_prop

private theorem capi_measurable (g : Gap) : MeasurableSet g.capi := by
  exact (isOpen_lt (gap_r_cont g) continuous_const).measurableSet.inter
    (isClosed_eq (gap_z_cont g) (gap_zi_cont g).neg).measurableSet

private theorem capj_measurable (g : Gap) : MeasurableSet g.capj := by
  exact (isOpen_lt (gap_r_cont g) continuous_const).measurableSet.inter
    (isClosed_eq (gap_z_cont g) (gap_zj_cont g)).measurableSet

private theorem gap_height_bounds (g : Gap) (s : ℝ) :
    0 < g.zi s ∧ g.zi s ≤ g.h / 2 + g.ai ∧
    0 < g.zj s ∧ g.zj s ≤ g.h / 2 + g.aj := by
  have hi : Real.sqrt (g.ai ^ 2 - s ^ 2) ≤ g.ai := by
    calc
      _ ≤ Real.sqrt (g.ai ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = g.ai := Real.sqrt_sq g.ai_pos.le
  have hj : Real.sqrt (g.aj ^ 2 - s ^ 2) ≤ g.aj := by
    calc
      _ ≤ Real.sqrt (g.aj ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = g.aj := Real.sqrt_sq g.aj_pos.le
  unfold Gap.zi Gap.zj
  have hh := g.h_pos
  have hi0 := Real.sqrt_nonneg (g.ai ^ 2 - s ^ 2)
  have hj0 := Real.sqrt_nonneg (g.aj ^ 2 - s ^ 2)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem capi_bounds (g : Gap) :
    ∀ x ∈ g.capi, g.r x ≤ g.R ∧ |g.z x| ≤ g.h + g.ai + g.aj := by
  intro x hx
  obtain ⟨hi, hi', _, _⟩ := gap_height_bounds g (g.r x)
  refine ⟨hx.1.le, ?_⟩
  rw [hx.2, abs_neg, abs_of_pos hi]
  linarith [g.h_pos, g.aj_pos]

private theorem capj_bounds (g : Gap) :
    ∀ x ∈ g.capj, g.r x ≤ g.R ∧ |g.z x| ≤ g.h + g.ai + g.aj := by
  intro x hx
  obtain ⟨_, _, hj, hj'⟩ := gap_height_bounds g (g.r x)
  refine ⟨hx.1.le, ?_⟩
  rw [hx.2, abs_of_pos hj]
  linarith [g.h_pos, g.ai_pos]

private def faceIndex (d : ι × Bool) : Fin N :=
  if d.2 then K.src d.1 else K.tgt d.1

private def faceCenter (d : ι × Bool) : E3 :=
  if d.2 then (K.gap d.1).ci else (K.gap d.1).cj

private def faceCap (d : ι × Bool) : Set E3 :=
  if d.2 then (K.gap d.1).capi else (K.gap d.1).capj

private def facePatch (d : ι × Bool) : Set UnitDir :=
  normalPatch (K.faceCenter d) (K.a (K.faceIndex d)) (K.faceCap d)

private def faceEnergy (μ : ℝ) (sl : Fin N → ℝ) (s : Fin N → E3 → E3)
    (d : ι × Bool) : ℝ :=
  K.a (K.faceIndex d) ^ 2 *
    ∫ v, (K.facePatch d).indicator
      (slipDensity μ (sl (K.faceIndex d)) (s (K.faceIndex d))) v ∂dirMeasure

private theorem facePatch_measurable (d : ι × Bool) : MeasurableSet (K.facePatch d) := by
  apply measurable_normalPatch
  unfold faceCap
  split
  · exact capi_measurable _
  · exact capj_measurable _

private theorem gap_ci (e : ι) : (K.gap e).ci = K.c (K.src e) := by
  change K.c (K.src e) +
    (K.a (K.src e) + (K.gap e).h / 2) • K.dir e -
      ((K.gap e).h / 2 + K.a (K.src e)) • K.dir e = _
  rw [add_comm (K.a (K.src e)), add_sub_cancel_right]

private theorem gap_cj (e : ι) :
    (K.gap e).cj = K.c (K.tgt e) + latticeVec K.b (K.m e) := by
  change K.c (K.src e) +
    (K.a (K.src e) + (K.gap e).h / 2) • K.dir e +
      ((K.gap e).h / 2 + K.a (K.tgt e)) • K.dir e = _
  have hlen :
      K.a (K.src e) + (K.gap e).h / 2 + ((K.gap e).h / 2 + K.a (K.tgt e)) =
        ‖K.branch e‖ := by
    change K.a (K.src e) +
      (‖K.branch e‖ - (K.a (K.src e) + K.a (K.tgt e))) / 2 +
      ((‖K.branch e‖ - (K.a (K.src e) + K.a (K.tgt e))) / 2 +
        K.a (K.tgt e)) = _
    ring
  rw [add_assoc, ← add_smul, hlen, ← K.branch_eq_smul, branch]
  abel

private def faceShift (d : ι × Bool) : Fin 3 → ℤ :=
  if d.2 then 0 else K.m d.1

private theorem faceCenter_eq (d : ι × Bool) :
    K.faceCenter d = K.c (K.faceIndex d) + latticeVec K.b (K.faceShift d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact K.gap_cj e
  · simp [faceCenter, faceIndex, faceShift, K.gap_ci, latticeVec]

private theorem face_injective (d d' : ι × Bool)
    (he : d.1 = d'.1) (hi : K.faceIndex d = K.faceIndex d')
    (hm : K.faceShift d = K.faceShift d') : d = d' := by
  rcases d with ⟨e, b⟩
  rcases d' with ⟨e', b'⟩
  change e = e' at he
  subst e'
  have hp := K.proper e
  cases b <;> cases b' <;> simp [faceIndex, faceShift] at hi hm ⊢ <;> grind

private theorem latticeVec_sub' (m m' : Fin 3 → ℤ) :
    latticeVec K.b (m - m') = latticeVec K.b m - latticeVec K.b m' := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]

private theorem gap_distance (g : Gap) (x : E3) (s : ℝ) :
    ‖x - (g.p + s • g.n)‖ ^ 2 = g.r x ^ 2 + (g.z x - s) ^ 2 := by
  have horth : ⟪g.rad x, g.n⟫ = 0 := by
    rw [Gap.rad, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, g.n_unit]
    simp [Gap.z]
  have he : x - (g.p + s • g.n) = g.rad x + (g.z x - s) • g.n := by
    rw [Gap.rad, sub_smul]
    abel
  rw [he, norm_add_sq_real, real_inner_smul_right, horth, norm_smul,
    g.n_unit, Real.norm_eq_abs]
  simp [Gap.r, sq_abs]

private theorem sqrt_lt_of_pos_sq {x y : ℝ} (hy : 0 < y) (hx : x < y ^ 2) :
    Real.sqrt x < y := by
  by_cases h : 0 ≤ x
  · by_contra! hle
    have hs := pow_le_pow_left₀ hy.le hle 2
    rw [Real.sq_sqrt h] at hs
    exact (not_le.mpr hx) hs
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
    exact hy

private theorem exterior_near_capi (g : Gap) {x : E3} (hx : x ∈ g.capi) :
    ∀ᶠ y in 𝓝 x, g.ai < ‖y - g.ci‖ → y ∈ g.lens := by
  have hr : ∀ᶠ y in 𝓝 x, g.r y < g.R :=
    (isOpen_lt (gap_r_cont g) continuous_const).mem_nhds hx.1
  have hxr : g.r x < g.ai := hx.1.trans g.R_lt_ai
  have hxr0 : 0 ≤ g.r x := norm_nonneg _
  have hpos : 0 < Real.sqrt (g.ai ^ 2 - g.r x ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith
  have hz : ∀ᶠ y in 𝓝 x, -(g.h / 2 + g.ai) < g.z y := by
    apply (isOpen_lt continuous_const (gap_z_cont g)).mem_nhds
    change -(g.h / 2 + g.ai) < g.z x
    rw [hx.2, Gap.zi]
    linarith
  have hj : ∀ᶠ y in 𝓝 x, g.z y < g.zj (g.r y) := by
    apply (isOpen_lt (gap_z_cont g) (gap_zj_cont g)).mem_nhds
    change g.z x < g.zj (g.r x)
    rw [hx.2]
    obtain ⟨hi, _, hj, _⟩ := gap_height_bounds g (g.r x)
    linarith
  filter_upwards [hr, hz, hj] with y hyr hyz hyj
  intro hy
  have hd : ‖y - g.ci‖ ^ 2 = g.r y ^ 2 + (g.z y + (g.h / 2 + g.ai)) ^ 2 := by
    have hh := gap_distance g y (-(g.h / 2 + g.ai))
    rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at hh
    exact hh
  have hs : g.ai ^ 2 < ‖y - g.ci‖ ^ 2 := by
    nlinarith [g.ai_pos]
  have hroot : Real.sqrt (g.ai ^ 2 - g.r y ^ 2) < g.z y + (g.h / 2 + g.ai) := by
    exact sqrt_lt_of_pos_sq (by linarith) (by linarith)
  exact ⟨hyr, by unfold Gap.zi; linarith, hyj⟩

private theorem exterior_near_capj (g : Gap) {x : E3} (hx : x ∈ g.capj) :
    ∀ᶠ y in 𝓝 x, g.aj < ‖y - g.cj‖ → y ∈ g.lens := by
  have hr : ∀ᶠ y in 𝓝 x, g.r y < g.R :=
    (isOpen_lt (gap_r_cont g) continuous_const).mem_nhds hx.1
  have hxr : g.r x < g.aj := hx.1.trans g.R_lt_aj
  have hxr0 : 0 ≤ g.r x := norm_nonneg _
  have hpos : 0 < Real.sqrt (g.aj ^ 2 - g.r x ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith
  have hz : ∀ᶠ y in 𝓝 x, g.z y < g.h / 2 + g.aj := by
    apply (isOpen_lt (gap_z_cont g) continuous_const).mem_nhds
    change g.z x < g.h / 2 + g.aj
    rw [hx.2, Gap.zj]
    linarith
  have hi : ∀ᶠ y in 𝓝 x, -g.zi (g.r y) < g.z y := by
    apply (isOpen_lt (gap_zi_cont g).neg (gap_z_cont g)).mem_nhds
    change -g.zi (g.r x) < g.z x
    rw [hx.2]
    obtain ⟨hi, _, hj, _⟩ := gap_height_bounds g (g.r x)
    linarith
  filter_upwards [hr, hz, hi] with y hyr hyz hyi
  intro hy
  have hd : ‖y - g.cj‖ ^ 2 = g.r y ^ 2 + (g.z y - (g.h / 2 + g.aj)) ^ 2 :=
    gap_distance g y (g.h / 2 + g.aj)
  have hs : g.aj ^ 2 < ‖y - g.cj‖ ^ 2 := by
    nlinarith [g.aj_pos]
  have hroot : Real.sqrt (g.aj ^ 2 - g.r y ^ 2) < g.h / 2 + g.aj - g.z y := by
    exact sqrt_lt_of_pos_sq (by linarith) (by nlinarith)
  exact ⟨hyr, hyi, by unfold Gap.zj; linarith⟩

private theorem face_ray (d : ι × Bool) (v : UnitDir) (hv : v ∈ K.facePatch d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      K.faceCenter d + (K.a (K.faceIndex d) + t) • (v : E3) ∈ (K.gap d.1).lens := by
  let c := K.faceCenter d
  let a := K.a (K.faceIndex d)
  have ha : 0 < a := K.a_pos _
  have hn : ‖(v : E3)‖ = 1 := by
    simpa [Metric.mem_sphere] using v.property
  have he : ∀ᶠ y in 𝓝 (c + a • (v : E3)), a < ‖y - c‖ → y ∈ (K.gap d.1).lens := by
    dsimp [c, a]
    rcases d with ⟨e, b⟩
    cases b
    · exact exterior_near_capj (K.gap e) hv
    · exact exterior_near_capi (K.gap e) hv
  have ht : Tendsto (fun t : ℝ => c + (a + t) • (v : E3))
      (𝓝[>] (0 : ℝ)) (𝓝 (c + a • (v : E3))) := by
    have hc : Continuous (fun t : ℝ => c + (a + t) • (v : E3)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t hyt ht0
  change 0 < t at ht0
  apply hyt
  rw [add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs,
    abs_of_pos (add_pos ha ht0)]
  linarith

private theorem facePatch_unique (hd : K.LensesDisjoint) (d d' : ι × Bool)
    (hi : K.faceIndex d = K.faceIndex d') (v : UnitDir)
    (hv : v ∈ K.facePatch d) (hv' : v ∈ K.facePatch d') : d = d' := by
  by_contra hne
  have hdiff : d.1 ≠ d'.1 ∨ K.faceShift d - K.faceShift d' ≠ 0 := by
    by_cases he : d.1 = d'.1
    · right
      intro hm
      exact hne (K.face_injective d d' he hi (sub_eq_zero.mp hm))
    · exact Or.inl he
  obtain ⟨t, ht, ht'⟩ := ((K.face_ray d v hv).and (K.face_ray d' v hv')).exists
  have hdis := hd.2 d.1 d'.1 (K.faceShift d - K.faceShift d') hdiff
  apply Set.disjoint_left.mp hdis ht
  refine ⟨_, ht', ?_⟩
  rw [K.faceCenter_eq, K.faceCenter_eq, K.latticeVec_sub', hi]
  abel

private theorem pack_integrals {α δ : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset δ) (D : δ → Set α) (hm : ∀ d, MeasurableSet (D d))
    (hu : ∀ d ∈ s, ∀ d' ∈ s, ∀ x, x ∈ D d → x ∈ D d' → d = d')
    (p : α → ℝ) (hp : Integrable p m) (hp0 : ∀ x, 0 ≤ p x) :
    (∑ d ∈ s, ∫ x, (D d).indicator p x ∂m) ≤ ∫ x, p x ∂m := by
  classical
  have hi (d : δ) (_ : d ∈ s) : Integrable ((D d).indicator p) m :=
    hp.indicator (hm d)
  rw [← integral_finsetSum s hi]
  apply integral_mono (integrable_finsetSum s hi) hp
  intro x
  change (∑ d ∈ s, (D d).indicator p x) ≤ p x
  by_cases hx : ∃ d ∈ s, x ∈ D d
  · obtain ⟨d, hd, hxd⟩ := hx
    rw [Finset.sum_eq_single d]
    · rw [indicator_of_mem hxd]
    · intro d' hd' hne
      exact indicator_of_notMem (fun hx' => hne (hu d' hd' d hd x hx' hxd)) _
    · exact fun h => (h hd).elim
  · have hz : ∀ d ∈ s, (D d).indicator p x = 0 := by
      intro d hd
      exact indicator_of_notMem (fun h => hx ⟨d, hd, h⟩) _
    rw [Finset.sum_eq_zero hz]
    exact hp0 x

private theorem pack_face_energy (hd : K.LensesDisjoint) {μ : ℝ} (hμ : 0 < μ)
    {sl : Fin N → ℝ} (hsl : ∀ i, 0 ≤ sl i) (s : Fin N → E3 → E3)
    (hi : ∀ i, Integrable (slipDensity μ (sl i) (s i)) dirMeasure) :
    (∑ e, (K.faceEnergy μ sl s (e, true) + K.faceEnergy μ sl s (e, false))) ≤
      K.slipForm μ sl s s := by
  classical
  let S := fun i => Finset.univ.filter fun d : ι × Bool => K.faceIndex d = i
  have hsingle (i : Fin N) :
      (∑ d ∈ S i, K.faceEnergy μ sl s d) ≤
        if sl i = 0 then 0 else
          μ / sl i * (K.a i ^ 2 * unitInt fun v => ⟪s i v, s i v⟫) := by
    have hu : ∀ d ∈ S i, ∀ d' ∈ S i, ∀ v,
        v ∈ K.facePatch d → v ∈ K.facePatch d' → d = d' := by
      intro d hd' d' hd'' v hv hv'
      have hdi := (Finset.mem_filter.mp hd').2
      have hd'i := (Finset.mem_filter.mp hd'').2
      exact K.facePatch_unique hd d d' (hdi.trans hd'i.symm) v hv hv'
    have hp := pack_integrals (m := dirMeasure) (S i) K.facePatch
      K.facePatch_measurable hu (slipDensity μ (sl i) (s i)) (hi i)
      (slipDensity_nonneg hμ (hsl i) (s i))
    calc
      _ = K.a i ^ 2 * ∑ d ∈ S i, ∫ v,
          (K.facePatch d).indicator (slipDensity μ (sl i) (s i)) v ∂dirMeasure := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd'
        have he : K.faceIndex d = i := (Finset.mem_filter.mp hd').2
        simp only [faceEnergy, he]
      _ ≤ K.a i ^ 2 * ∫ v, slipDensity μ (sl i) (s i) v ∂dirMeasure :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by
        unfold slipDensity
        rw [integral_const_mul]
        by_cases hz : sl i = 0
        · simp [hz]
        · rw [if_neg hz]
          unfold unitInt
          change K.a i ^ 2 * (μ / sl i * _) = μ / sl i * (K.a i ^ 2 * _)
          ring
  calc
    _ = ∑ d : ι × Bool, K.faceEnergy μ sl s d := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      simp [Fintype.sum_bool, add_comm]
    _ = ∑ i, ∑ d ∈ S i, K.faceEnergy μ sl s d := by
      simp only [S, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hsingle i

private theorem latticeVec_add' (m n : Fin 3 → ℤ) :
    latticeVec K.b (m + n) = latticeVec K.b m + latticeVec K.b n := by
  simp [latticeVec, add_smul, Finset.sum_add_distrib]

private theorem cell_floor (x : E3) (m : Fin 3 → ℤ) :
    x - latticeVec K.b m ∈ cell K.b ↔
      (fun i => ⌊K.b.repr x i⌋) = m := by
  have hc (i : Fin 3) : K.b.repr (latticeVec K.b m) i = (m i : ℝ) := by
    change K.b.coord i (latticeVec K.b m) = _
    rw [latticeVec, map_sum]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  change (∀ i, K.b.repr (x - latticeVec K.b m) i ∈ Ico (0 : ℝ) 1) ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [map_sub, Finsupp.sub_apply, hc, Set.mem_Ico, Int.floor_eq_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

private theorem shift_to_fluid {x : E3} (hx : x ∉ K.solid) :
    ∃ m, x - latticeVec K.b m ∈ K.fluid := by
  let m : Fin 3 → ℤ := fun i => ⌊K.b.repr x i⌋
  refine ⟨m, (K.cell_floor x m).mpr rfl, ?_⟩
  intro hs
  unfold SphereCell.solid at hs
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  obtain ⟨n, hn⟩ := mem_iUnion.mp hi
  apply hx
  unfold SphereCell.solid
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n + m, ?_⟩⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hn ⊢
  rw [K.latticeVec_add', show
    x - (K.c i + (latticeVec K.b n + latticeVec K.b m)) =
      x - latticeVec K.b m - (K.c i + latticeVec K.b n) by abel]
  exact hn

private theorem shift_preserving (m : Fin 3 → ℤ) :
    MeasurePreserving (fun x => x - latticeVec K.b m)
      (volume : Measure E3) volume := by
  simp only [sub_eq_add_neg]
  apply measurePreserving_add_right

private theorem ae_exterior {P : E3 → Prop}
    (hP : ∀ m x, P (x + latticeVec K.b m) ↔ P x)
    (ha : ∀ᵐ x ∂(volume.restrict K.fluid), P x) :
    ∀ᵐ x ∂(volume : Measure E3), x ∉ K.solid → P x := by
  have h₀ := (ae_restrict_iff' K.toSphereCell.measurableSet_fluid).mp ha
  have hm (m : Fin 3 → ℤ) :
      ∀ᵐ x ∂(volume : Measure E3),
        x - latticeVec K.b m ∈ K.fluid → P (x - latticeVec K.b m) :=
    (K.shift_preserving m).quasiMeasurePreserving.ae h₀
  filter_upwards [ae_all_iff.mpr hm] with x hx
  intro hs
  obtain ⟨m, hmem⟩ := K.shift_to_fluid hs
  have hh := (hP m (x - latticeVec K.b m)).mpr (hx m hmem)
  simpa only [sub_add_cancel] using hh

private theorem lens_measurable (g : Gap) : MeasurableSet g.lens :=
  ((isOpen_lt (gap_r_cont g) continuous_const).inter
    ((isOpen_lt (gap_zi_cont g).neg (gap_z_cont g)).inter
      (isOpen_lt (gap_z_cont g) (gap_zj_cont g)))).measurableSet

/-- Unfold the periodic cell and count each lens at most once. -/
private theorem lens_packing (hd : K.LensesDisjoint)
    {p : E3 → ℝ} (hp : IsPer K.b p) (hp0 : ∀ x, 0 ≤ p x)
    (hi : IntegrableOn p K.fluid volume)
    {P : E3 → Prop} (hP : ∀ m x, P (x + latticeVec K.b m) ↔ P x)
    (ha : ∀ᵐ x ∂(volume.restrict K.fluid), P x) :
    (∀ e, IntegrableOn p (K.gap e).lens volume) ∧
    (∀ e, ∀ᵐ x ∂(volume.restrict (K.gap e).lens), P x) ∧
    (∑ e, ∫ x in (K.gap e).lens, p x) ≤ ∫ x in K.fluid, p x := by
  classical
  let S := ⋃ e, (K.gap e).lens
  have hmS : MeasurableSet S := MeasurableSet.iUnion fun e => lens_measurable _
  have hS : S ⊆ K.solidᶜ := iUnion_subset fun e => hd.1 e
  have hpair : Pairwise (fun e e' => Disjoint (K.gap e).lens (K.gap e').lens) := by
    intro e e' hne
    simpa [latticeVec] using hd.2 e e' 0 (Or.inl hne)
  have hsep (m : Fin 3 → ℤ) (hm : m ≠ 0) {x : E3}
      (hx : x ∈ S) (hy : x + latticeVec K.b m ∈ S) : False := by
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    obtain ⟨e', he'⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hd.2 e' e m (Or.inr hm)) he' ⟨x, he, rfl⟩
  let D : (Fin 3 → ℤ) → Set E3 := fun m =>
    K.fluid ∩ (fun x => x + latticeVec K.b m) ⁻¹' S
  let U : (Fin 3 → ℤ) → Set E3 := fun m =>
    (fun x => x - latticeVec K.b m) ⁻¹' D m
  have hmD (m) : MeasurableSet (D m) :=
    K.toSphereCell.measurableSet_fluid.inter
      (hmS.preimage (measurable_id.add measurable_const))
  have hmU (m) : MeasurableSet (U m) :=
    (hmD m).preimage (K.shift_preserving m).measurable
  have hsub (m) : D m ⊆ K.fluid := fun _ hx => hx.1
  have hsub' : (⋃ m, D m) ⊆ K.fluid := iUnion_subset hsub
  have hdD : Pairwise (fun m n => Disjoint (D m) (D n)) := by
    intro m n hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x + latticeVec K.b m ∈ S := hx.2
    have hy' : x + latticeVec K.b n ∈ S := hy.2
    apply hsep (m - n) (sub_ne_zero.mpr hne) hy'
    rw [K.latticeVec_sub', show
      x + latticeVec K.b n + (latticeVec K.b m - latticeVec K.b n) =
        x + latticeVec K.b m by abel]
    exact hx'
  have hdU : Pairwise (fun m n => Disjoint (U m) (U n)) := by
    intro m n hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x - latticeVec K.b m ∈ D m := hx
    have hy' : x - latticeVec K.b n ∈ D n := hy
    exact hne (((K.cell_floor x m).mp hx'.1.1).symm.trans
      ((K.cell_floor x n).mp hy'.1.1))
  have hcover : S = ⋃ m, U m := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := K.shift_to_fluid (hS hx)
      refine mem_iUnion.mpr ⟨m, hm, ?_⟩
      change x - latticeVec K.b m + latticeVec K.b m ∈ S
      simpa only [sub_add_cancel] using hx
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      have hm' : x - latticeVec K.b m ∈ D m := hm
      have hh : x - latticeVec K.b m + latticeVec K.b m ∈ S := hm'.2
      simpa only [sub_add_cancel] using hh
  have hind (m) : (U m).indicator p =
      (D m).indicator p ∘ (fun x => x - latticeVec K.b m) := by
    funext x
    have he : p (x - latticeVec K.b m) = p x := by
      simpa only [sub_add_cancel] using (hp m (x - latticeVec K.b m)).symm
    by_cases hx : x - latticeVec K.b m ∈ D m
    · have hu : x ∈ U m := hx
      simp only [Function.comp_apply, indicator_of_mem hx, indicator_of_mem hu, he]
    · have hu : x ∉ U m := hx
      simp only [Function.comp_apply, indicator_of_notMem hx, indicator_of_notMem hu]
  have hiD (m) : IntegrableOn p (D m) volume := hi.mono_set (hsub m)
  have hiU (m) : IntegrableOn p (U m) volume := by
    rw [← integrable_indicator_iff (hmU m), hind m]
    exact (K.shift_preserving m).integrable_comp_of_integrable ((integrable_indicator_iff (hmD m)).mpr (hiD m))
  have heq (m) : (∫ x in U m, p x) = ∫ x in D m, p x := by
    rw [← integral_indicator (hmU m), ← integral_indicator (hmD m), hind m]
    simp only [Function.comp_apply, sub_eq_add_neg]
    apply integral_add_right_eq_self
  have hiD' := hi.mono_set hsub'
  have hsum := hasSum_integral_iUnion hmD hdD hiD'
  have hsumNorm : Summable (fun m => ∫ x in U m, ‖p x‖) := by
    have he (x : E3) : ‖p x‖ = p x := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 x)]
    simp only [he, heq]
    exact hsum.summable
  have hiU' : IntegrableOn p (⋃ m, U m) volume := by
    apply integrableOn_iUnion_of_summable_integral_norm <;> assumption
  have hiS : IntegrableOn p S volume := by
    rw [hcover]
    exact hiU'
  refine ⟨fun e => hiS.mono_set (subset_iUnion (fun e => (K.gap e).lens) e), ?_, ?_⟩
  · intro e
    apply (ae_restrict_iff' (lens_measurable (K.gap e))).mpr
    filter_upwards [K.ae_exterior hP ha] with x hx
    exact fun hm => hx (hd.1 e hm)
  · calc
      _ = ∫ x in S, p x := by
        have hh := (hasSum_integral_iUnion
          (fun e => lens_measurable (K.gap e)) hpair hiS).tsum_eq
        rw [tsum_fintype] at hh
        exact hh
      _ = ∫ x in ⋃ m, U m, p x := by rw [hcover]
      _ = ∑' m, ∫ x in U m, p x :=
        (hasSum_integral_iUnion hmU hdU hiU').tsum_eq.symm
      _ = ∑' m, ∫ x in D m, p x := by simp only [heq]
      _ = ∫ x in ⋃ m, D m, p x := hsum.tsum_eq
      _ ≤ ∫ x in K.fluid, p x :=
        setIntegral_mono_set hi (Eventually.of_forall hp0)
          (Eventually.of_forall fun _ hx => hsub' hx)

private theorem combine_square {F w u v d B I J C D H : ℝ}
    (hF : 0 < F) (r : ℝ) (hw : w + u + v = -F * d)
    (hb : 2 * (-r / F) * w ≤ B + (-r / F) ^ 2 * C)
    (hi : 2 * (-r / F) * u ≤ I + (-r / F) ^ 2 * D)
    (hj : 2 * (-r / F) * v ≤ J + (-r / F) ^ 2 * H) :
    2 * r * d - r ^ 2 / (F ^ 2 / (C + D + H)) ≤ B + (I + J) := by
  have he : 2 * (-r / F) * (w + u + v) = 2 * r * d := by
    rw [hw]
    field_simp
  have hc : r ^ 2 / (F ^ 2 / (C + D + H)) =
      (-r / F) ^ 2 * (C + D + H) := by
    rw [div_div_eq_mul_div, div_pow, neg_sq]
    ring
  rw [hc, ← he]
  linarith only [hb, hi, hj]

private theorem edge_square (hd : K.LensesDisjoint) (e : ι) (q : (K.gap e).Profile)
    {μ : ℝ} (hμ : 0 < μ) {sl : Fin N → ℝ} (hsl : ∀ i, 0 ≤ sl i)
    {E : M3} (hE : IsStrainRate E) {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsSlipField sl E ut Gt tr Vel om)
    (hp : IntegrableOn (bulkDensity μ E Gt) (K.gap e).lens volume)
    (ht : ∀ᵐ x ∂(volume.restrict (K.gap e).lens), (Gt x).trace = 0) (r : ℝ) :
    2 * r * ⟪K.dir e, Vel (K.tgt e) + mulV E (latticeVec K.b (K.m e)) - Vel (K.src e)⟫ -
      r ^ 2 / q.resistance μ (sl (K.src e)) (sl (K.tgt e)) ≤
      (∫ x in (K.gap e).lens, bulkDensity μ E Gt x) +
      (K.faceEnergy μ sl (K.slipVel E tr Vel om) (e, true) +
        K.faceEnergy μ sl (K.slipVel E tr Vel om) (e, false)) := by
  let t := -r / q.force
  have hb := bulk_square q hμ hE hp ht t
  have hi := cap_square q (K.gap e).ci (K.gap e).ai (K.gap e).capi
    (K.gap e).ai_pos (capi_measurable _) (capi_bounds _)
    hμ (hsl (K.src e)) (K.slipVel E tr Vel om (K.src e))
    (K.slip_integrable (μ := μ) h (K.src e))
    (h.impermeable (K.src e)) (h.noslip (K.src e)) t
  have hj := cap_square q (K.gap e).cj (K.gap e).aj (K.gap e).capj
    (K.gap e).aj_pos (capj_measurable _) (capj_bounds _)
    hμ (hsl (K.tgt e)) (K.slipVel E tr Vel om (K.tgt e))
    (K.slip_integrable (μ := μ) h (K.tgt e))
    (h.impermeable (K.tgt e)) (h.noslip (K.tgt e)) t
  exact combine_square (F := q.force) q.force_pos r (K.lens_work hd e q h) hb hi hj

private theorem complementary_bound (hd : K.LensesDisjoint)
    (q : ∀ e, (K.gap e).Profile) {μ : ℝ} (hμ : 0 < μ)
    {sl : Fin N → ℝ} (hsl : ∀ i, 0 ≤ sl i) {E : M3} (hE : IsStrainRate E)
    {ut : E3 → E3} {Gt : E3 → M3} {tr : Fin N → E3 → E3}
    {Vel om : Fin N → E3} (h : K.IsSlipField sl E ut Gt tr Vel om)
    (f : ι → ℝ) (hf : K.inc *ᵥ f = 0) :
    2 * (f ⬝ᵥ K.elong E) -
      (∑ e, f e ^ 2 / (q e).resistance μ (sl (K.src e)) (sl (K.tgt e))) ≤
        K.slipDissip μ sl E Gt tr Vel om := by
  have hper : IsPer K.b (bulkDensity μ E Gt) := by
    intro m x
    simp only [bulkDensity, h.field.per_G m x]
  have htrace : ∀ m x, (Gt (x + latticeVec K.b m)).trace = 0 ↔ (Gt x).trace = 0 := by
    intro m x
    rw [h.field.per_G m x]
  obtain ⟨hi, ht, hsum⟩ := K.lens_packing hd hper (bulk_nonneg hμ E Gt)
    (K.bulk_integrable h) (P := fun x => (Gt x).trace = 0) htrace h.div
  have hs := K.pack_face_energy hd hμ hsl (K.slipVel E tr Vel om)
    (fun i => K.slip_integrable (μ := μ) h i)
  have he := Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    K.edge_square hd e (q e) hμ hsl hE h (hi e) (ht e) (f e)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
  rw [← K.balanced_elong f hf E Vel, Finset.mul_sum]
  simp only [← mul_assoc] at he ⊢
  exact he.trans (add_le_add hsum hs)

private theorem resistance_pos {g : Gap} (q : g.Profile)
    {μ bi bj : ℝ} (hμ : 0 < μ) (hi : 0 ≤ bi) (hj : 0 ≤ bj) :
    0 < q.resistance μ bi bj := by
  have hc : 0 < q.compliance μ bi bj :=
    (thm2_i_regular q).2.2.2.2.2 μ bi bj hμ hi hj
  have hf : 0 < q.force := q.force_pos
  exact div_pos (pow_pos hf 2) hc

private theorem viscosity_identity {μ : ℝ} {sl : Fin N → ℝ} {E : M3}
    (hE : IsStrainRate E) (Gt : E3 → M3) (tr : Fin N → E3 → E3)
    (Vel om : Fin N → E3) :
    2 * K.V * K.slipViscosity μ sl E Gt tr Vel om * frob E E =
      K.slipDissip μ sl E Gt tr Vel om := by
  have hv : 0 < K.V := K.toSphereCell.V_pos
  have he := hE.ne_zero
  unfold SphereCell.slipViscosity
  field_simp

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
  let ρ := fun e => (q e).resistance μ (sl (K.src e)) (sl (K.tgt e))
  have hρ (e : ι) : 0 < ρ e :=
    resistance_pos (q e) hμ (hsl (K.src e)) (hsl (K.tgt e))
  obtain ⟨_, hmax, hnonneg, hpos, _⟩ := projResistance_max K.inc ρ hρ X hX (K.elong E)
  refine ⟨hρ, hmax, hnonneg, hpos, ?_⟩
  obtain ⟨f, hf, heq⟩ := hmax.1
  rw [heq, K.viscosity_identity hE]
  exact K.complementary_bound hd q hμ hsl hE h.admissible f hf

private def spinMatrix (v : E3) : M3 :=
  Matrix.of ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]

private theorem spinMatrix_mul (v x : E3) :
    mulV (spinMatrix v) x = cross3 v x := by
  ext i
  fin_cases i <;> simp [spinMatrix, mulV, cross3, Fin.sum_univ_three] <;> ring

private theorem spinMatrix_trace (v : E3) : (spinMatrix v).trace = 0 := by
  simp [spinMatrix, Matrix.trace, Fin.sum_univ_three]

private def rigidValue (E : M3) (Vel om : Fin N → E3) (i : Fin N) (r : E3) : E3 :=
  Vel i + cross3 (om i) r - mulV E (K.c i + r)

private theorem fill_memLp {f g : E3 → ℝ} {C : ℝ} (hg : MemLp g 2 (volume.restrict K.fluid))
    (hf : ∀ x, x ∉ K.solid → f x = g x)
    (hb : ∀ i m, ∃ h : E3 → ℝ, Continuous h ∧ ∀ x, ‖x - (K.c i + latticeVec K.b m)‖ ≤ K.a i → f x = h x)
    (hC : ∀ i m x, ‖x - (K.c i + latticeVec K.b m)‖ ≤ K.a i → |f x| ≤ C) :
    MemLp f 2 (volume.restrict (cell K.b)) := by
  have hms := K.toSphereCell.measurableSet_solid
  have hmf := K.toSphereCell.measurableSet_fluid
  have hmc : MeasurableSet (cell K.b) := measurableSet_cell
  have h1 : MemLp f 2 (volume.restrict K.fluid) := by
    refine (memLp_congr_ae ?_).mp hg
    filter_upwards [ae_restrict_mem hmf] with x hx
    exact (hf x hx.2).symm
  have hmeas : AEStronglyMeasurable f (volume.restrict K.solid) := by
    unfold SphereCell.solid
    refine aestronglyMeasurable_iUnion_iff.mpr fun i => aestronglyMeasurable_iUnion_iff.mpr fun m => ?_
    obtain ⟨h, hc, he⟩ := hb i m
    refine hc.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact (he x (by simpa [dist_eq_norm] using hx)).symm
  have hfin : IsFiniteMeasure (volume.restrict (cell K.b ∩ K.solid)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt volume_cell_lt_top⟩
  have h2 : MemLp f 2 (volume.restrict (cell K.b ∩ K.solid)) := by
    refine MemLp.of_bound (hmeas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) C ?_
    filter_upwards [ae_restrict_mem (hmc.inter hms)] with x hx
    have h3 := hx.2
    simp only [SphereCell.solid, mem_iUnion, Metric.mem_closedBall, dist_eq_norm] at h3
    obtain ⟨i, m, h4⟩ := h3
    exact hC i m x h4
  have h3 := ((memLp_indicator_iff_restrict hmf.nullMeasurableSet).mpr h1).add
    ((memLp_indicator_iff_restrict (hmc.inter hms).nullMeasurableSet).mpr h2)
  refine (memLp_indicator_iff_restrict hmc.nullMeasurableSet).mp ((memLp_congr_ae ?_).mp h3)
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ cell K.b <;> by_cases hs : x ∈ K.solid <;>
    simp [indicator, SphereCell.fluid, hx, hs]

private theorem filled_h1 {E : M3} {ut : E3 → E3} {Gt : E3 → M3}
    {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsFluidField ut Gt tr)
    (ht : ∀ i, ∀ᵐ (v : UnitDir) ∂dirMeasure,
      tr i (v : E3) = K.rigidValue E Vel om i (K.a i • (v : E3)))
    (u : E3 → E3) (G : E3 → M3) (hu : IsPer K.b u) (hG : IsPer K.b G)
    (hf : ∀ x, x ∉ K.solid → u x = ut x ∧ G x = Gt x)
    (hb : ∀ i m x, ‖x - (K.c i + latticeVec K.b m)‖ ≤ K.a i →
      u x = K.rigidValue E Vel om i (x - (K.c i + latticeVec K.b m)) ∧
      G x = spinMatrix (om i) - E) :
    IsH1Per K.b u G := by
  classical
  let C (i : Fin N) (m : Fin 3 → ℤ) : E3 := K.c i + latticeVec K.b m
  let A (i : Fin N) : M3 := spinMatrix (om i) - E
  let W (i : Fin N) : E3 := Vel i - mulV E (K.c i)
  have hrig (i : Fin N) (r : E3) : K.rigidValue E Vel om i r = W i + mulV (A i) r := by
    have h1 : mulV (A i) r = cross3 (om i) r - mulV E r := by
      rw [← spinMatrix_mul]
      ext k
      simp [A, mulV, sub_mul, Finset.sum_sub_distrib]
    rw [h1, rigidValue, mulV_add']
    simp only [W]
    abel
  have hbu (i m x) (hx : ‖x - C i m‖ ≤ K.a i) : u x = W i + mulV (A i) (x - C i m) := by
    rw [← hrig]
    exact (hb i m x hx).1
  have hbG (i m x) (hx : ‖x - C i m‖ ≤ K.a i) : G x = A i := (hb i m x hx).2
  have hrc (i : Fin N) (k : Fin 3) : ContDiff ℝ ∞ fun r : E3 => (W i + mulV (A i) r) k := by
    have h1 : ContDiff ℝ ∞ fun r : E3 => W i + mulV (A i) r := contDiff_const.add (mulVL (A i)).contDiff
    exact (contDiff_euclidean.mp h1) k
  have hu2 (k : Fin 3) : MemLp (fun x => u x k) 2 (volume.restrict (cell K.b)) := by
    choose M hM using fun i => (isCompact_closedBall (0 : E3) (K.a i)).exists_bound_of_continuousOn
      (hrc i k).continuous.continuousOn
    refine K.fill_memLp (C := ∑ i, |M i|) (h.l2_u k) (fun x hx => by rw [(hf x hx).1])
      (fun i m => ⟨fun x => (W i + mulV (A i) (x - C i m)) k,
        (hrc i k).continuous.comp (continuous_id.sub continuous_const), fun x hx => by rw [hbu i m x hx]⟩) ?_
    intro i m x hx
    rw [hbu i m x hx]
    exact ((hM i (x - C i m) (by simpa using hx)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hG2 (k j : Fin 3) : MemLp (fun x => G x k j) 2 (volume.restrict (cell K.b)) := by
    refine K.fill_memLp (C := ∑ i, |A i k j|) (h.l2_G k j) (fun x hx => by rw [(hf x hx).2])
      (fun i m => ⟨fun _ => A i k j, continuous_const, fun x hx => by rw [hbG i m x hx]⟩) ?_
    intro i m x hx
    rw [hbG i m x hx]
    exact Finset.single_le_sum (f := fun i => |A i k j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hp1 (k : Fin 3) : IsPer K.b fun x => u x k := fun m x => congrArg (fun z : E3 => z k) (hu m x)
  have hp2 (k j : Fin 3) : IsPer K.b fun x => G x k j := fun m x => congrArg (fun A : M3 => A k j) (hG m x)
  refine ⟨⟨fun k => ?_, fun k j => ?_, fun φ hφ hc k j => ?_⟩, hu, hG, hu2, hG2⟩
  · exact locallyIntegrable_iff.mpr fun D hD => periodic_integrableOn_compact K.b (hp1 k) (hu2 k) hD
  · exact locallyIntegrable_iff.mpr fun D hD => periodic_integrableOn_compact K.b (hp2 k j) (hG2 k j) hD
  have hi1 := periodic_mul_integrable K.b (hp1 k) (hu2 k) (continuous_dirDeriv hφ (basisVec j))
    (hasCompactSupport_dirDeriv hc _)
  have hi2 := periodic_mul_integrable K.b (hp2 k j) (hG2 k j) hφ.continuous hc
  let f : E3 → ℝ := fun x => u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x
  have hi : Integrable f volume := hi1.add hi2
  have hball (i : Fin N) (m : Fin 3 → ℤ) : (∫ x in Metric.closedBall (C i m) (K.a i), f x) =
      K.a i ^ 2 * unitInt fun nu => φ (C i m + K.a i • nu) * nu j * tr i nu k := by
    have hU : ContDiff ℝ 1 fun x => (W i + mulV (A i) (x - C i m)) k :=
      ((hrc i k).comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    have hd (x : E3) : fderiv ℝ (fun x => (W i + mulV (A i) (x - C i m)) k) x (basisVec j) = A i k j := by
      have h1 : HasFDerivAt (fun x => W i + mulV (A i) (x - C i m)) (mulVL (A i)) x := by
        have h2 := ((mulVL (A i)).hasFDerivAt (x := x - C i m)).comp x ((hasFDerivAt_id x).sub_const (C i m))
        exact h2.const_add (W i)
      have h3 : fderiv ℝ (fun x => (W i + mulV (A i) (x - C i m)) k) x = _ :=
        ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp x h1).fderiv
      rw [h3]
      exact mulV_basisVec (A i) k j
    have h1 := ball_gauss_mul hU (hφ.of_le (by simp)) j (C i m) (K.a_pos i)
    simp only [hd] at h1
    have h2 : (∫ x in Metric.closedBall (C i m) (K.a i), f x) = ∫ x in Metric.closedBall (C i m) (K.a i),
        ((W i + mulV (A i) (x - C i m)) k * fderiv ℝ φ x (basisVec j) + A i k j * φ x) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      have hx' : ‖x - C i m‖ ≤ K.a i := by simpa [dist_eq_norm] using hx
      simp only [f, hbu i m x hx', hbG i m x hx']
    rw [h2, h1]
    unfold unitInt
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ht i] with nu hnu
    rw [hnu, hrig, add_sub_cancel_left]
    ring
  have hsolid : (∫ x in K.solid, f x) = ∑ i, ∑' m : Fin 3 → ℤ,
      K.a i ^ 2 * unitInt fun nu => φ (C i m + K.a i • nu) * nu j * tr i nu k := by
    rw [K.toSphereCell.integral_all_balls hi]
    exact Finset.sum_congr rfl fun i _ => tsum_congr (hball i)
  have hext : (∫ x in K.solidᶜ, f x) = -∑ i, ∑' m : Fin 3 → ℤ,
      K.a i ^ 2 * unitInt fun nu => φ (C i m + K.a i • nu) * nu j * tr i nu k := by
    rw [← h.green φ hφ hc k j]
    refine setIntegral_congr_fun K.toSphereCell.measurableSet_solid.compl fun x hx => ?_
    simp only [f, (hf x hx).1, (hf x hx).2]
  have hsum := integral_add_compl K.toSphereCell.measurableSet_solid hi
  rw [hsolid, hext, add_neg_cancel] at hsum
  have h0 : (∫ x, f x) = _ := integral_add hi1 hi2
  linarith

private theorem solid_mem_iff (x : E3) :
    x ∈ K.solid ↔ ∃ i m, ‖x - (K.c i + latticeVec K.b m)‖ ≤ K.a i := by
  simp [SphereCell.solid, Metric.mem_closedBall, dist_eq_norm]

private theorem image_unique {x : E3} {i j : Fin N} {m n : Fin 3 → ℤ}
    (hi : ‖x - (K.c i + latticeVec K.b m)‖ ≤ K.a i)
    (hj : ‖x - (K.c j + latticeVec K.b n)‖ ≤ K.a j) :
    i = j ∧ m = n := by
  have hn : ¬(i ≠ j ∨ n - m ≠ 0) := by
    intro hd
    have hlt := K.disjoint i j (n - m) hd
    rw [K.latticeVec_sub'] at hlt
    have he :
        K.c j + (latticeVec K.b n - latticeVec K.b m) - K.c i =
          (x - (K.c i + latticeVec K.b m)) -
            (x - (K.c j + latticeVec K.b n)) := by abel
    rw [he] at hlt
    exact hlt.not_ge ((norm_sub_le _ _).trans (add_le_add hi hj))
  have hi' : i = j := by
    by_contra hne
    exact hn (Or.inl hne)
  have hm : n - m = 0 := by
    by_contra hne
    exact hn (Or.inr hne)
  exact ⟨hi', (sub_eq_zero.mp hm).symm⟩

/-- Fill the balls by the rigid motions prescribed by the traces. -/
private theorem rigid_extension {E : M3} (hE : IsStrainRate E) {ut : E3 → E3}
    {Gt : E3 → M3} {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsSlipField (fun _ => 0) E ut Gt tr Vel om) :
    ∃ u' : E3 → E3, ∃ G' : E3 → M3,
      K.IsNoSlipField E u' G' Vel om ∧
      G' =ᵐ[volume.restrict K.fluid] Gt := by
  classical
  let C (i : Fin N) (m : Fin 3 → ℤ) := K.c i + latticeVec K.b m
  let R (x : E3) (z : E3 × M3) : Prop :=
    (x ∉ K.solid → z = (ut x, Gt x)) ∧
    ∀ i m, ‖x - C i m‖ ≤ K.a i →
      z = (K.rigidValue E Vel om i (x - C i m), spinMatrix (om i) - E)
  have hex (x : E3) : ∃ z, R x z := by
    by_cases hx : x ∈ K.solid
    · obtain ⟨i, m, hm⟩ := (K.solid_mem_iff x).mp hx
      refine ⟨(K.rigidValue E Vel om i (x - C i m), spinMatrix (om i) - E),
        fun hno => (hno hx).elim, ?_⟩
      intro j n hn
      obtain ⟨rfl, rfl⟩ := K.image_unique hm hn
      rfl
    · refine ⟨(ut x, Gt x), fun _ => rfl, ?_⟩
      intro i m hm
      exact (hx ((K.solid_mem_iff x).mpr ⟨i, m, hm⟩)).elim
  choose F hF using hex
  let u : E3 → E3 := fun x => (F x).1
  let G : E3 → M3 := fun x => (F x).2
  have hf (x : E3) (hx : x ∉ K.solid) : u x = ut x ∧ G x = Gt x :=
    ⟨congrArg Prod.fst ((hF x).1 hx), congrArg Prod.snd ((hF x).1 hx)⟩
  have hb (i : Fin N) (m : Fin 3 → ℤ) (x : E3) (hx : ‖x - C i m‖ ≤ K.a i) :
      u x = K.rigidValue E Vel om i (x - C i m) ∧ G x = spinMatrix (om i) - E :=
    ⟨congrArg Prod.fst ((hF x).2 i m hx), congrArg Prod.snd ((hF x).2 i m hx)⟩
  have hshift (i : Fin N) (m n : Fin 3 → ℤ) (x : E3) :
      x + latticeVec K.b n - C i m = x - C i (m - n) := by
    unfold C
    rw [K.latticeVec_sub']
    abel
  have hper : IsPer K.b F := by
    intro n x
    by_cases hx : x ∈ K.solid
    · obtain ⟨i, m, hm⟩ := (K.solid_mem_iff x).mp hx
      have he : x + latticeVec K.b n - C i (m + n) = x - C i m := by
        rw [hshift, add_sub_cancel_right]
      have hm' : ‖x + latticeVec K.b n - C i (m + n)‖ ≤ K.a i := by
        rw [he]
        exact hm
      rw [(hF _).2 i (m + n) hm', (hF x).2 i m hm, he]
    · have hx' : x + latticeVec K.b n ∉ K.solid := by
        intro hy
        obtain ⟨i, m, hm⟩ := (K.solid_mem_iff _).mp hy
        change ‖x + latticeVec K.b n - C i m‖ ≤ K.a i at hm
        rw [hshift] at hm
        exact hx ((K.solid_mem_iff x).mpr ⟨i, m - n, hm⟩)
      rw [(hF _).1 hx', (hF x).1 hx, h.field.per_u n x, h.field.per_G n x]
  have hu : IsPer K.b u := fun n x => congrArg Prod.fst (hper n x)
  have hG : IsPer K.b G := fun n x => congrArg Prod.snd (hper n x)
  have ht (i : Fin N) : ∀ᵐ (v : UnitDir) ∂dirMeasure,
      tr i (v : E3) = K.rigidValue E Vel om i (K.a i • (v : E3)) := by
    filter_upwards [h.noslip i rfl] with v hv
    unfold SphereCell.slipVel at hv
    unfold rigidValue
    rw [sub_eq_zero, sub_eq_iff_eq_add] at hv
    rw [eq_sub_iff_add_eq, add_comm, hv, add_comm]
  have h1 := K.filled_h1 h.field ht u G hu hG hf hb
  have hfluid : ∀ᵐ x ∂(volume.restrict K.fluid), u x = ut x ∧ G x = Gt x := by
    filter_upwards [ae_restrict_mem K.toSphereCell.measurableSet_fluid] with x hx
    exact hf x hx.2
  have hdiv : IsSolenoidal G := by
    have hp : ∀ m x, (Gt (x + latticeVec K.b m)).trace = 0 ↔ (Gt x).trace = 0 := by
      intro m x
      rw [h.field.per_G m x]
    have he := K.ae_exterior (P := fun x => (Gt x).trace = 0) hp h.div
    filter_upwards [he] with x hx
    by_cases hs : x ∈ K.solid
    · obtain ⟨i, m, hm⟩ := (K.solid_mem_iff x).mp hs
      rw [(hb i m x hm).2, Matrix.trace_sub, spinMatrix_trace, hE.trace_zero, sub_zero]
    · rw [(hf x hs).2]
      exact hx hs
  have hmean (i : Fin 3) : ∫ x in K.fluid, u x i = 0 := by
    rw [← h.mean i]
    apply integral_congr_ae
    filter_upwards [hfluid] with x hx
    rw [hx.1]
  have hrigid : K.IsRigidOn (fun x => mulV E x + u x) Vel om := by
    intro i
    filter_upwards [ae_restrict_mem
      (show MeasurableSet (K.ball i) from Metric.isClosed_closedBall.measurableSet)]
      with x hx
    have h0 : C i 0 = K.c i := by simp [C, latticeVec]
    have hm : ‖x - C i 0‖ ≤ K.a i := by
      rw [h0, ← dist_eq_norm]
      exact hx
    change mulV E x + u x = _
    rw [(hb i 0 x hm).1, h0, rigidValue, add_sub_cancel]
    abel
  refine ⟨u, G, ⟨h1, hdiv, hmean, hrigid⟩, ?_⟩
  filter_upwards [hfluid] with x hx
  exact hx.2

private theorem zero_slip_dissip (μ : ℝ) (E : M3) (Gt : E3 → M3)
    (tr : Fin N → E3 → E3) (Vel om : Fin N → E3) :
    K.slipDissip μ (fun _ => 0) E Gt tr Vel om =
      dissip μ K.fluid (fun x => E + Gt x) := by
  simp [SphereCell.slipDissip, SphereCell.slipForm]

private theorem meanDissip_congr (μ : ℝ) (E : M3) {G G' : E3 → M3}
    (he : G =ᵐ[volume.restrict K.fluid] G') :
    K.meanDissip μ E G = K.meanDissip μ E G' := by
  unfold SphereCell.meanDissip dissip
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

private theorem zero_slip_viscosity (μ : ℝ) {E : M3} (hE : IsStrainRate E)
    (Gt : E3 → M3) (tr : Fin N → E3 → E3) (Vel om : Fin N → E3) :
    K.slipViscosity μ (fun _ => 0) E Gt tr Vel om =
      K.meanDissip μ E Gt / (2 * frob E E) := by
  have hv : 0 < K.V := K.toSphereCell.V_pos
  have he := hE.ne_zero
  rw [SphereCell.slipViscosity, K.zero_slip_dissip, SphereCell.meanDissip]
  field_simp

/-- Without slip the bound combines with the harmonic bound `μ₀ (1 - φ)⁻¹`. -/
theorem thm2_ii_noslip_floor {μ : ℝ} (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) {ut : E3 → E3}
    {Gt : E3 → M3} {tr : Fin N → E3 → E3} {Vel om : Fin N → E3}
    (h : K.IsSlipFlow μ (fun _ => 0) E ut Gt tr Vel om) :
    μ * (1 - K.phi)⁻¹ ≤ K.slipViscosity μ (fun _ => 0) E Gt tr Vel om := by
  obtain ⟨u', G', hu', he⟩ := K.rigid_extension hE h.admissible
  have hb := K.toSphereCell.harmonic_bound hμ hE hu'
  rw [K.meanDissip_congr μ E he] at hb
  rw [K.zero_slip_viscosity μ hE]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hE.ne_zero)).mpr
  linarith only [hb]

end Network

end SuspensionViscosity
