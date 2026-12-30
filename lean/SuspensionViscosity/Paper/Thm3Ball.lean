-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Proofs.BallGauss
public import SuspensionViscosity.Proofs.Moll
public import SuspensionViscosity.Defs
/-!
# Theorem 3 (iii): the flow inside a sphere, steady drops, and flat layers
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
private lemma symPart_entry (A : M3) (i j : Fin 3) :
    symPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  simp [symPart]
private lemma symPart_sub (A B : M3) :
    symPart (A - B) = symPart A - symPart B := by
  ext i j
  simp only [symPart_entry, Matrix.sub_apply]
  ring
private lemma symPart_symm (A : M3) : (symPart A)ᵀ = symPart A := by
  ext i j
  simp [symPart_entry, add_comm]
private lemma frob_nonneg (A : M3) : 0 ≤ frob A A := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)
private lemma frob_zero_iff (A : M3) : frob A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j))).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (A i j))).mp (hrow i (Finset.mem_univ i))
    simpa using hij j (Finset.mem_univ j)
  · rintro rfl
    simp [frob]
private lemma frob_sub_right (A B C : M3) :
    frob A (B - C) = frob A B - frob A C := by
  simp [frob, mul_sub, Finset.sum_sub_distrib]
private lemma frob_energy (A B : M3) :
    frob (symPart A) (symPart A) =
      frob (symPart B) (symPart B) +
      frob (symPart (A - B)) (symPart (A - B)) +
      2 * frob (symPart B) (symPart (A - B)) := by
  rw [symPart_sub]
  simp only [frob, Matrix.sub_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
private lemma symPart_memLp {ν : Measure E3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 ν) (i j : Fin 3) :
    MemLp (fun x => symPart (G x) i j) 2 ν := by
  simp only [symPart_entry]
  exact ((hG i j).add (hG j i)).const_mul (1 / 2 : ℝ)
private lemma frob_integrable {ν : Measure E3} {G H : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 ν)
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 ν) :
    Integrable (fun x => frob (symPart (G x)) (symPart (H x))) ν := by
  unfold frob
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (symPart_memLp hG i j).integrable_mul (symPart_memLp hH i j)
private lemma mat_sub_memLp {ν : Measure E3} {G H : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 ν)
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 ν) :
    ∀ i j, MemLp (fun x => (G x - H x) i j) 2 ν := by
  intro i j
  simp only [Matrix.sub_apply]
  exact (hG i j).sub (hH i j)
private lemma weighted_energy_split (ν : Measure E3) (w : E3 → ℝ)
    (A B C : E3 → M3) (hC : ∀ x, C x = A x - B x)
    (hBB : Integrable (fun x => w x * frob (symPart (B x)) (symPart (B x))) ν)
    (hCC : Integrable (fun x => w x * frob (symPart (C x)) (symPart (C x))) ν)
    (hBC : Integrable (fun x => w x * frob (symPart (B x)) (symPart (C x))) ν) :
    (∫ x, w x * frob (symPart (A x)) (symPart (A x)) ∂ν) =
      (∫ x, w x * frob (symPart (B x)) (symPart (B x)) ∂ν) +
      (∫ x, w x * frob (symPart (C x)) (symPart (C x)) ∂ν) +
      2 * (∫ x, w x * frob (symPart (B x)) (symPart (C x)) ∂ν) := by
  have hadd : Integrable (fun x =>
      w x * frob (symPart (B x)) (symPart (B x)) +
      w x * frob (symPart (C x)) (symPart (C x))) ν := hBB.add hCC
  rw [← integral_add hBB hCC, ← integral_const_mul,
    ← integral_add hadd (hBC.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hC x, frob_energy (A x) (B x)]
  ring
private lemma ball_vol_pos {a : ℝ} (ha : 0 < a) :
    0 < vol (Metric.ball (0 : E3) a) := by
  apply ENNReal.toReal_pos
  · exact (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self ha⟩).ne'
  · exact ne_of_lt (lt_of_le_of_lt
      (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E3) a).measure_lt_top)
private lemma ball_mean_symm (a : ℝ) (G : E3 → M3) :
    (meanStrain a G)ᵀ = meanStrain a G := by
  ext i j
  simp only [Matrix.transpose_apply, meanStrain, Matrix.of_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp [symPart_entry, add_comm]
private lemma ball_mean_trace {a : ℝ} {u : E3 → E3} {G : E3 → M3}
    {tr : E3 → E3} (hu : IsBallField a u G tr) :
    (meanStrain a G).trace = 0 := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) a)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : E3) a).measure_lt_top⟩
  have hi : ∀ i, Integrable (fun x => symPart (G x) i i)
      (volume.restrict (Metric.ball (0 : E3) a)) :=
    fun i => (symPart_memLp hu.l2_G i i).integrable (by norm_num)
  simp only [Matrix.trace, Matrix.diag_apply, meanStrain, Matrix.of_apply,
    ← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hz : (∫ x in Metric.ball (0 : E3) a, ∑ i, symPart (G x) i i) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu.div] with x hx
    have he : ∀ i, symPart (G x) i i = G x i i := by
      intro i
      rw [symPart_entry]
      ring
    simp only [he]
    exact hx
  rw [hz, mul_zero]
private lemma inner_coords (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply] <;> ring
private lemma norm_sq_coords (x : E3) :
    ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
private lemma mulV_entry (E : M3) (x : E3) (i : Fin 3) :
    mulV E x i = ∑ j, E i j * x j := rfl
private lemma inner_mulV_quad (E : M3) (x : E3) :
    ⟪mulV E x, x⟫ = quad E x := by
  simp only [inner_coords, mulV_entry, quad, Fin.sum_univ_three]
  ring
private lemma taylor_tangent {a : ℝ} (ha : 0 < a) (E : M3)
    (n : E3) (hn : ‖n‖ = 1) :
    ⟪taylorFlow a E (a • n), n⟫ = 0 := by
  have hm : mulV E (a • n) = a • mulV E n := by
    ext i
    simp only [mulV_entry, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq : quad E (a • n) = a ^ 2 * quad E n := by
    simp only [quad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr : ‖a • n‖ = a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn, mul_one]
  unfold taylorFlow
  rw [hm, hq, hr]
  simp only [real_inner_smul_left, inner_sub_left, inner_mulV_quad,
    real_inner_self_eq_norm_sq, hn]
  field_simp
  <;> ring
private def taylorGrad (a : ℝ) (E : M3) (x : E3) : M3 :=
  Matrix.of fun i j =>
    ((50 * ‖x‖ ^ 2 - 30 * a ^ 2) * E i j +
      100 * mulV E x i * x j - 40 * x i * mulV E x j -
      20 * quad E x * (if i = j then 1 else 0)) / (12 * a ^ 2)
private lemma taylorGrad_trace (a : ℝ) (E : M3) (ht : E.trace = 0)
    (x : E3) : (taylorGrad a E x).trace = 0 := by
  have hq := inner_mulV_quad E x
  rw [inner_coords] at hq
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  simp only [Matrix.trace, Matrix.diag_apply, taylorGrad, Matrix.of_apply,
    Fin.sum_univ_three, if_true]
  rw [← hq]
  rw [show E 2 2 = -(E 0 0 + E 1 1) by linarith]
  ring
private lemma taylorGrad_continuous (a : ℝ) (E : M3) (i j : Fin 3) :
    Continuous (fun x => taylorGrad a E x i j) := by
  simp only [taylorGrad, Matrix.of_apply, mulV_entry, quad, Fin.sum_univ_three]
  fun_prop
private lemma taylorFlow_continuous (a : ℝ) (E : M3) (i : Fin 3) :
    Continuous (fun x => taylorFlow a E x i) := by
  simp only [taylorFlow, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    mulV_entry, quad, Fin.sum_univ_three]
  fun_prop
private lemma continuous_ball_memLp (a : ℝ) {f : E3 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Metric.ball (0 : E3) a)) := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) a)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : E3) a).measure_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) a).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)
private lemma continuous_sphere_memLp {f : E3 → ℝ} (hf : Continuous f) :
    MemLp (fun n : Metric.sphere (0 : E3) 1 => f n) 2
      ((volume : Measure E3).toSphere) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound (hf.comp continuous_subtype_val).aestronglyMeasurable C
  filter_upwards with n
  exact hC n n.property
private lemma three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide
private lemma finite_ball_measure (a : ℝ) :
    IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) a)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E3) a).measure_lt_top⟩
private lemma scaled_sphere_norm {a : ℝ} (ha : 0 < a)
    (n : Metric.sphere (0 : E3) 1) : ‖a • (n : E3)‖ = a := by
  have hn : ‖(n : E3)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using n.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hn, mul_one]
private lemma ball_gauss_open {a : ℝ} (ha : 0 < a) {f : E3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    (∫ x in Metric.ball (0 : E3) a, fderiv ℝ f x (basisVec j)) =
      a ^ 2 * ∫ n : Metric.sphere (0 : E3) 1,
        f (a • (n : E3)) * (n : E3) j ∂((volume : Measure E3).toSphere) := by
  have hr : (volume : Measure E3).restrict (Metric.ball 0 a) = volume.restrict (Metric.closedBall 0 a) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [ae_norm_ne a] with x hx
    change x ∈ Metric.ball (0 : E3) a ↔ x ∈ Metric.closedBall (0 : E3) a
    simp [lt_iff_le_and_ne, hx]
  rw [hr, ball_gauss (hf.of_le (by simp)) j 0 ha]
  simp only [zero_add]
private structure BallD (x : E3) (j : Fin 3) (f : E3 → ℝ) (d : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  deriv : fderiv ℝ f x (basisVec j) = d
private lemma BallD.revalue {x : E3} {j : Fin 3} {f : E3 → ℝ} {d e : ℝ}
    (hf : BallD x j f d) (h : d = e) : BallD x j f e := by
  subst e
  exact hf
private lemma ballD_const (x : E3) (j : Fin 3) (c : ℝ) :
    BallD x j (fun _ => c) 0 := by
  exact ⟨contDiff_const, by simp⟩
private lemma BallD.add {x : E3} {j : Fin 3} {f g : E3 → ℝ} {d e : ℝ}
    (hf : BallD x j f d) (hg : BallD x j g e) :
    BallD x j (fun y => f y + g y) (d + e) := by
  refine ⟨hf.smooth.add hg.smooth, ?_⟩
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L (basisVec j))
    ((((hf.smooth.differentiable (by simp)) x).hasFDerivAt.add
      ((hg.smooth.differentiable (by simp)) x).hasFDerivAt).fderiv)
  refine h.trans ?_
  change fderiv ℝ f x (basisVec j) + fderiv ℝ g x (basisVec j) = d + e
  rw [hf.deriv, hg.deriv]
private lemma BallD.sub {x : E3} {j : Fin 3} {f g : E3 → ℝ} {d e : ℝ}
    (hf : BallD x j f d) (hg : BallD x j g e) :
    BallD x j (fun y => f y - g y) (d - e) := by
  refine ⟨hf.smooth.sub hg.smooth, ?_⟩
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L (basisVec j))
    ((((hf.smooth.differentiable (by simp)) x).hasFDerivAt.sub
      ((hg.smooth.differentiable (by simp)) x).hasFDerivAt).fderiv)
  refine h.trans ?_
  change fderiv ℝ f x (basisVec j) - fderiv ℝ g x (basisVec j) = d - e
  rw [hf.deriv, hg.deriv]
private lemma BallD.mul {x : E3} {j : Fin 3} {f g : E3 → ℝ} {d e : ℝ}
    (hf : BallD x j f d) (hg : BallD x j g e) :
    BallD x j (fun y => f y * g y) (d * g x + f x * e) := by
  refine ⟨hf.smooth.mul hg.smooth, ?_⟩
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L (basisVec j))
    ((((hf.smooth.differentiable (by simp)) x).hasFDerivAt.mul
      ((hg.smooth.differentiable (by simp)) x).hasFDerivAt).fderiv)
  refine h.trans ?_
  first
  | change f x * fderiv ℝ g x (basisVec j) +
      g x * fderiv ℝ f x (basisVec j) = _
  | change g x * fderiv ℝ f x (basisVec j) +
      f x * fderiv ℝ g x (basisVec j) = _
  rw [hf.deriv, hg.deriv]
  <;> ring
private lemma BallD.scale {x : E3} {j : Fin 3} {f : E3 → ℝ} {d : ℝ}
    (hf : BallD x j f d) (c : ℝ) :
    BallD x j (fun y => c * f y) (c * d) := by
  simpa only [zero_mul, zero_add] using (ballD_const x j c).mul hf
private lemma ballD_sum {x : E3} {j : Fin 3} {f : Fin 3 → E3 → ℝ}
    {d : Fin 3 → ℝ} (h : ∀ i, BallD x j (f i) (d i)) :
    BallD x j (fun y => ∑ i, f i y) (∑ i, d i) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)
private def ballCoord (i : Fin 3) : E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
private lemma ballD_coord (x : E3) (j i : Fin 3) :
    BallD x j (fun y => y i) (if i = j then 1 else 0) := by
  refine ⟨(ballCoord i).contDiff, ?_⟩
  have hd : fderiv ℝ (fun y : E3 => y i) x = ballCoord i :=
    (ballCoord i).hasFDerivAt.fderiv
  rw [hd]
  change basisVec j i = _
  simp [basisVec, eq_comm]
private lemma ballD_mulV (x : E3) (j : Fin 3) (E : M3) (i : Fin 3) :
    BallD x j (fun y => mulV E y i) (E i j) := by
  have h := ballD_sum (x := x) (j := j)
    (f := fun k y => E i k * y k)
    (d := fun k => E i k * (if k = j then 1 else 0))
    (fun k => (ballD_coord x j k).scale (E i k))
  refine h.revalue ?_
  simp [mul_ite]
private lemma ballD_norm (x : E3) (j : Fin 3) :
    BallD x j (fun y => ‖y‖ ^ 2) (2 * x j) := by
  have he : (fun y : E3 => ‖y‖ ^ 2) = fun y => ∑ k, y k * y k := by
    funext y
    rw [norm_sq_coords, Fin.sum_univ_three]
  rw [he]
  have h := ballD_sum (x := x) (j := j)
    (f := fun k y => y k * y k)
    (d := fun k => (if k = j then 1 else 0) * x k +
      x k * (if k = j then 1 else 0))
    (fun k => (ballD_coord x j k).mul (ballD_coord x j k))
  refine h.revalue ?_
  simp [Finset.sum_add_distrib, ite_mul, mul_ite, two_mul]
private lemma ballD_quad (x : E3) (j : Fin 3) {E : M3} (hs : Eᵀ = E) :
    BallD x j (quad E) (2 * mulV E x j) := by
  have he : quad E = fun y => ∑ k, mulV E y k * y k := by
    funext y
    rw [← inner_mulV_quad, inner_coords, Fin.sum_univ_three]
  rw [he]
  have h := ballD_sum (x := x) (j := j)
    (f := fun k y => mulV E y k * y k)
    (d := fun k => E k j * x k + mulV E x k * (if k = j then 1 else 0))
    (fun k => (ballD_mulV x j E k).mul (ballD_coord x j k))
  refine h.revalue ?_
  have hs' : ∀ k, E k j = E j k :=
    fun k => congrArg (fun A : M3 => A j k) hs
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k, E k j * x k) = mulV E x j := by
    rw [mulV_entry]
    exact Finset.sum_congr rfl fun k _ => by rw [hs' k]
  rw [h1]
  simp [mul_ite, two_mul]
set_option maxHeartbeats 600000 in
private lemma ballD_taylor {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (x : E3) (j k : Fin 3) :
    BallD x j (fun y => taylorFlow a E y k) (taylorGrad a E x k j) := by
  have hm := ballD_mulV x j E k
  have hq := (ballD_quad x j hs).scale (2 / 5)
  have hr := (ballD_norm x j).mul hm
  have hx := hq.mul (ballD_coord x j k)
  have h := (hm.sub ((hr.sub hx).scale (5 / (3 * a ^ 2)))).scale (-(5 / 2 : ℝ))
  simp only [taylorFlow, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine h.revalue ?_
  simp only [taylorGrad, Matrix.of_apply]
  field_simp
  <;> ring
private lemma taylor_green {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (k j : Fin 3) :
    ∫ x in Metric.ball (0 : E3) a,
      (taylorFlow a E x k * fderiv ℝ φ x (basisVec j) + taylorGrad a E x k j * φ x) =
      sphereInt 0 a fun x =>
        φ x * (a⁻¹ • x) j * taylorFlow a E (a • (a⁻¹ • x)) k := by
  have hd (x : E3) := (ballD_taylor ha hs x j k).mul
    (show BallD x j φ (fderiv ℝ φ x (basisVec j)) from ⟨hφ, rfl⟩)
  calc
    _ = ∫ x in Metric.ball (0 : E3) a,
        fderiv ℝ (fun y => taylorFlow a E y k * φ y) x (basisVec j) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [(hd x).deriv, add_comm]
    _ = _ := by
      rw [ball_gauss_open ha (hd 0).smooth j]
      unfold sphereInt
      apply congrArg (fun t : ℝ => a ^ 2 * t)
      apply integral_congr_ae
      filter_upwards with n
      simp only [zero_add, inv_smul_smul₀ ha.ne']
      ring
set_option maxHeartbeats 800000 in
private lemma taylor_field {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (ht : E.trace = 0) :
    IsBallField a (taylorFlow a E) (taylorGrad a E)
      (fun n => taylorFlow a E (a • n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact continuous_ball_memLp a (taylorFlow_continuous a E i)
  · intro i j
    exact continuous_ball_memLp a (taylorGrad_continuous a E i j)
  · intro i
    have hscale : Continuous (fun n : E3 => a • n) := by
      fun_prop
    exact continuous_sphere_memLp
      (f := fun n : E3 => taylorFlow a E (a • n) i)
      ((taylorFlow_continuous a E i).comp hscale)
  · intro φ hφ hc k j
    exact taylor_green ha hs φ hφ hc k j
  · filter_upwards with x
    exact taylorGrad_trace a E ht x
private lemma ball_zero_flux {a : ℝ} (ha : 0 < a) (f : Fin 3 → E3 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ i x, ‖x‖ = a → f i x = 0) :
    (∫ x in Metric.ball (0 : E3) a, ∑ i, fderiv ℝ (f i) x (basisVec i)) = 0 := by
  letI := finite_ball_measure a
  have hi : ∀ i, Integrable (fun x => fderiv ℝ (f i) x (basisVec i))
      (volume.restrict (Metric.ball (0 : E3) a)) := by
    intro i
    have hc : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
      ((hf i).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_ball_memLp a hc).integrable (by norm_num)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [ball_gauss_open ha (hf i) i]
  have hz : (∫ n : Metric.sphere (0 : E3) 1,
      f i (a • (n : E3)) * (n : E3) i ∂((volume : Measure E3).toSphere)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with n
    simp [hb i _ (scaled_sphere_norm ha n)]
  rw [hz, mul_zero]
set_option maxHeartbeats 800000 in
private lemma ball_quadratic_average {a : ℝ} (ha : 0 < a) (c : ℝ) (A : M3) :
    (vol (Metric.ball (0 : E3) a))⁻¹ *
      (∫ x in Metric.ball (0 : E3) a, c + quad A x) =
      c + a ^ 2 / 5 * A.trace := by
  letI := finite_ball_measure a
  let f : Fin 3 → E3 → ℝ := fun i x =>
    (a ^ 2 - ‖x‖ ^ 2) * (mulV A x i - A.trace / 5 * x i)
  have hd (i : Fin 3) (x : E3) :
      BallD x i (f i)
        (-2 * x i * (mulV A x i - A.trace / 5 * x i) +
          (a ^ 2 - ‖x‖ ^ 2) * (A i i - A.trace / 5)) := by
    have h := ((ballD_const x i (a ^ 2)).sub (ballD_norm x i)).mul
      ((ballD_mulV x i A i).sub ((ballD_coord x i i).scale (A.trace / 5)))
    refine h.revalue ?_
    simp only [if_true]
    ring
  have hz := ball_zero_flux ha f (fun i => (hd i 0).smooth)
    (by intro i x hx; simp [f, hx])
  have he (x : E3) :
      (∑ i, fderiv ℝ (f i) x (basisVec i)) =
        2 * (a ^ 2 / 5 * A.trace - quad A x) := by
    have hd' (i : Fin 3) := (hd i x).deriv
    simp only [hd', Fin.sum_univ_three]
    rw [← inner_mulV_quad, inner_coords, norm_sq_coords]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    ring
  have hc : Continuous (quad A) := by
    unfold quad
    simp only [Fin.sum_univ_three]
    fun_prop
  have hq := (continuous_ball_memLp a hc).integrable (by norm_num)
  have hv (r : ℝ) :
      (∫ _ in Metric.ball (0 : E3) a, r) = vol (Metric.ball (0 : E3) a) * r := by
    rw [integral_const, smul_eq_mul]
    simp [Measure.real, vol]
  simp only [he] at hz
  rw [integral_const_mul, integral_sub (integrable_const _) hq, hv] at hz
  have hq' : (∫ x in Metric.ball (0 : E3) a, quad A x) =
      vol (Metric.ball (0 : E3) a) * (a ^ 2 / 5 * A.trace) := by
    linarith only [hz]
  rw [integral_add (integrable_const _) hq, hv, hq', ← mul_add,
    inv_mul_cancel_left₀ (ball_vol_pos ha).ne']
private def taylorMoment (E : M3) (i j : Fin 3) : M3 :=
  Matrix.of fun k l =>
    50 * (if k = l then 1 else 0) * E i j +
    30 * (E i k * (if j = l then 1 else 0) +
      (if i = k then 1 else 0) * E j l) -
    20 * E k l * (if i = j then 1 else 0)
set_option maxHeartbeats 800000 in
private lemma taylorMoment_quad (E : M3) (i j : Fin 3) (x : E3) :
    quad (taylorMoment E i j) x =
      50 * ‖x‖ ^ 2 * E i j +
      30 * (mulV E x i * x j + x i * mulV E x j) -
      20 * quad E x * (if i = j then 1 else 0) := by
  rw [norm_sq_coords]
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    norm_num [taylorMoment, quad, mulV_entry, Fin.sum_univ_three] <;> ring
private lemma symm_entry {E : M3} (hs : Eᵀ = E) (i j : Fin 3) :
    E j i = E i j := by
  exact congrArg (fun A : M3 => A i j) hs
set_option maxHeartbeats 500000 in
private lemma taylorMoment_trace {E : M3} (hs : Eᵀ = E) (ht : E.trace = 0)
    (i j : Fin 3) : (taylorMoment E i j).trace = 210 * E i j := by
  have h01 := symm_entry hs 0 1
  have h02 := symm_entry hs 0 2
  have h12 := symm_entry hs 1 2
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    norm_num [taylorMoment, Matrix.trace, Fin.sum_univ_three] <;> linarith
private lemma taylorGrad_sym_entry (a : ℝ) {E : M3} (hs : Eᵀ = E)
    (x : E3) (i j : Fin 3) :
    symPart (taylorGrad a E x) i j =
      (-30 * a ^ 2 * E i j + quad (taylorMoment E i j) x) / (12 * a ^ 2) := by
  rw [symPart_entry, taylorMoment_quad]
  simp only [taylorGrad, Matrix.of_apply, symm_entry hs i j]
  rw [show (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) by
    simp [eq_comm]]
  ring
private lemma taylor_mean {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (ht : E.trace = 0) : meanStrain a (taylorGrad a E) = E := by
  ext i j
  simp only [meanStrain, Matrix.of_apply, taylorGrad_sym_entry a hs]
  rw [integral_div, ← mul_div_assoc, ball_quadratic_average ha,
    taylorMoment_trace hs ht]
  field_simp
  <;> ring
private def taylorStress (a : ℝ) (E : M3) (x : E3) : M3 :=
  Matrix.of fun i j =>
    (50 * ‖x‖ ^ 2 - 80 * a ^ 2) * E i j +
    30 * (mulV E x i * x j + x i * mulV E x j) -
    125 * quad E x * (if i = j then 1 else 0)
private lemma taylorStress_entry {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (x : E3) (i j : Fin 3) :
    taylorStress a E x i j =
      12 * a ^ 2 * symPart (taylorGrad a E x) i j -
      50 * a ^ 2 * E i j - 105 * quad E x * (if i = j then 1 else 0) := by
  rw [taylorGrad_sym_entry a hs, taylorMoment_quad]
  simp only [taylorStress, Matrix.of_apply]
  field_simp
  <;> ring
private lemma frob_symm_right {A : M3} (hs : Aᵀ = A) (B : M3) :
    frob A (symPart B) = frob A B := by
  have h01 := symm_entry hs 0 1
  have h02 := symm_entry hs 0 2
  have h12 := symm_entry hs 1 2
  simp only [frob, symPart_entry, Fin.sum_univ_three, h01, h02, h12]
  ring
private lemma taylorStress_frob {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (x : E3) (A : M3) (ht : A.trace = 0) :
    frob (taylorStress a E x) A =
      12 * a ^ 2 * frob (symPart (taylorGrad a E x)) (symPart A) -
      50 * a ^ 2 * frob E (symPart A) := by
  rw [frob_symm_right (symPart_symm _), frob_symm_right hs]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  simp only [frob, taylorStress_entry ha hs, Fin.sum_univ_three]
  norm_num
  linear_combination -105 * quad E x * ht
private lemma taylorStress_normal (a : ℝ) (E : M3) (x : E3) (hx : ‖x‖ = a)
    (i : Fin 3) :
    ∑ j, taylorStress a E x i j * x j = -95 * quad E x * x i := by
  have hr := norm_sq_coords x
  rw [hx] at hr
  have hq := inner_mulV_quad E x
  rw [inner_coords] at hq
  have hm := mulV_entry E x i
  rw [Fin.sum_univ_three] at hm
  simp only [taylorStress, Matrix.of_apply, Fin.sum_univ_three, hx]
  rw [← hq]
  rcases three_cases i with rfl | rfl | rfl
  · norm_num
    linear_combination -30 * mulV E x 0 * hr + 30 * a ^ 2 * hm
  · norm_num
    linear_combination -30 * mulV E x 1 * hr + 30 * a ^ 2 * hm
  · norm_num
    linear_combination -30 * mulV E x 2 * hr + 30 * a ^ 2 * hm
private lemma compact_cutoff (K : Set E3) (hK : IsCompact K) :
    ∃ f : E3 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let b : ContDiffBump (0 : E3) :=
    ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  intro x hx
  have hdist : dist x (0 : E3) ≤ R := Metric.mem_closedBall.mp (hR hx)
  have hx' : x ∈ Metric.ball (0 : E3) b.rIn := by
    rw [Metric.mem_ball]
    change dist x 0 < max R 0 + 1
    linarith [le_max_left R (0 : ℝ)]
  filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
private lemma ball_green_smooth {a : ℝ} (ha : 0 < a)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin 3) :
    (∫ x in Metric.ball (0 : E3) a,
      u x i * fderiv ℝ φ x (basisVec j) + G x i j * φ x) =
      a ^ 2 * ∫ n : Metric.sphere (0 : E3) 1,
        φ (a • (n : E3)) * (n : E3) j * tr (n : E3) i
          ∂((volume : Measure E3).toSphere) := by
  obtain ⟨b, hb, hbc, hb1⟩ := compact_cutoff _ (isCompact_closedBall (0 : E3) a)
  let ψ := fun x => b x * φ x
  have hψ : ContDiff ℝ ∞ ψ := hb.mul hφ
  have hc : HasCompactSupport ψ := by
    apply IsCompact.of_isClosed_subset hbc isClosed_closure
    apply closure_mono
    intro x hx
    by_contra hn
    have hz : b x = 0 := not_not.mp hn
    exact hx (by simp [ψ, hz])
  have he : ∀ x ∈ Metric.closedBall (0 : E3) a, ψ =ᶠ[𝓝 x] φ := by
    intro x hx
    filter_upwards [hb1 x hx] with y hy
    simp [ψ, hy]
  calc
    _ = ∫ x in Metric.ball (0 : E3) a,
        u x i * fderiv ℝ ψ x (basisVec j) + G x i j * ψ x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx' := he x (Metric.ball_subset_closedBall hx)
      rw [hx'.fderiv_eq, hx'.eq_of_nhds]
    _ = _ := by
      rw [hu.green ψ hψ hc i j]
      unfold sphereInt
      apply congrArg (fun t : ℝ => a ^ 2 * t)
      apply integral_congr_ae
      filter_upwards with n
      have hn : a • (n : E3) ∈ Metric.closedBall (0 : E3) a := by
        rw [Metric.mem_closedBall, dist_zero_right, scaled_sphere_norm ha n]
      simp only [zero_add, inv_smul_smul₀ ha.ne', (he _ hn).eq_of_nhds]
private lemma ball_boundary_memLp (a : ℝ) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    MemLp (fun n : Metric.sphere (0 : E3) 1 =>
      φ (a • (n : E3)) * (n : E3) j) 2 ((volume : Measure E3).toSphere) := by
  have hc := hφ.continuous
  apply continuous_sphere_memLp (f := fun n : E3 => φ (a • n) * n j)
  fun_prop
set_option maxHeartbeats 600000 in
private lemma ball_green_shift {a : ℝ} (ha : 0 < a)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i j : Fin 3) (c : ℝ) :
    (∫ x in Metric.ball (0 : E3) a,
      (u x i - c) * fderiv ℝ φ x (basisVec j) + G x i j * φ x) =
      a ^ 2 * ∫ n : Metric.sphere (0 : E3) 1,
        φ (a • (n : E3)) * (n : E3) j * (tr (n : E3) i - c)
          ∂((volume : Measure E3).toSphere) := by
  letI := finite_ball_measure a
  let d : E3 → ℝ := fun x => fderiv ℝ φ x (basisVec j)
  let p : Metric.sphere (0 : E3) 1 → ℝ :=
    fun n => φ (a • (n : E3)) * (n : E3) j
  let ν := volume.restrict (Metric.ball (0 : E3) a)
  let σ := (volume : Measure E3).toSphere
  have hd : Continuous d :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd2 := continuous_ball_memLp a hd
  have hp : MemLp p 2 σ := ball_boundary_memLp a hφ j
  have hi : Integrable (fun x => u x i * d x + G x i j * φ x) ν :=
    ((hu.l2_u i).integrable_mul hd2).add
      ((hu.l2_G i j).integrable_mul (continuous_ball_memLp a hφ.continuous))
  have hi' : Integrable (fun x => d x * c) ν :=
    (hd2.integrable (by norm_num)).mul_const c
  have ht : Integrable (fun n => p n * tr (n : E3) i) σ :=
    hp.integrable_mul (hu.l2_tr i)
  have ht' : Integrable (fun n => p n * c) σ :=
    (hp.integrable (by norm_num)).mul_const c
  have hg : (∫ x, u x i * d x + G x i j * φ x ∂ν) =
      a ^ 2 * ∫ n, p n * tr (n : E3) i ∂σ :=
    ball_green_smooth ha hu hφ i j
  have hg' : (∫ x, d x * c ∂ν) = a ^ 2 * ∫ n, p n * c ∂σ := by
    have h : (∫ x, d x ∂ν) = a ^ 2 * ∫ n, p n ∂σ := ball_gauss_open ha hφ j
    rw [integral_mul_const, integral_mul_const, h, mul_assoc]
  calc
    _ = (∫ x, u x i * d x + G x i j * φ x ∂ν) - (∫ x, d x * c ∂ν) := by
      rw [← integral_sub hi hi']
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [d]
      ring
    _ = a ^ 2 * ((∫ n, p n * tr (n : E3) i ∂σ) - (∫ n, p n * c ∂σ)) := by
      rw [hg, hg', mul_sub]
    _ = _ := by
      rw [← integral_sub ht ht']
      apply congrArg (fun t : ℝ => a ^ 2 * t)
      apply integral_congr_ae
      filter_upwards with n
      dsimp only [p]
      ring
private lemma ballD_stress (a : ℝ) {E : M3} (hs : Eᵀ = E)
    (x : E3) (i j : Fin 3) :
    BallD x j (fun y => taylorStress a E y i j)
      (100 * x j * E i j +
        30 * (E i j * x j + mulV E x i +
          ((if i = j then 1 else 0) * mulV E x j + x i * E j j)) -
        250 * mulV E x j * (if i = j then 1 else 0)) := by
  have h1 := (((ballD_norm x j).scale 50).sub
    (ballD_const x j (80 * a ^ 2))).mul (ballD_const x j (E i j))
  have h2 := ((ballD_mulV x j E i).mul (ballD_coord x j j)).add
    ((ballD_coord x j i).mul (ballD_mulV x j E j))
  have h3 := ((ballD_quad x j hs).scale 125).mul
    (ballD_const x j (if i = j then 1 else 0))
  have h := (h1.add (h2.scale 30)).sub h3
  refine h.revalue ?_
  simp only [if_true]
  ring
set_option maxHeartbeats 600000 in
private lemma taylorStress_div (a : ℝ) {E : M3} (hs : Eᵀ = E)
    (ht : E.trace = 0) (x : E3) (i : Fin 3) :
    (∑ j, fderiv ℝ (fun y => taylorStress a E y i j) x (basisVec j)) = 0 := by
  have hd (j : Fin 3) := (ballD_stress a hs x i j).deriv
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  have ht' : E 2 2 = -(E 0 0 + E 1 1) := by linarith
  simp only [hd, mulV_entry, Fin.sum_univ_three]
  rcases three_cases i with rfl | rfl | rfl <;>
    norm_num [ht'] <;> ring
private lemma integral_matrix_sum {X : Type} [MeasurableSpace X] {ν : Measure X}
    (f : Fin 3 → Fin 3 → X → ℝ) (hf : ∀ i j, Integrable (f i j) ν) :
    (∫ x, ∑ i, ∑ j, f i j x ∂ν) = ∑ i, ∑ j, ∫ x, f i j x ∂ν := by
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hf i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hf i j)]
set_option maxHeartbeats 1000000 in
private lemma ball_stress_green {a : ℝ} (ha : 0 < a) {E : M3} (hs : Eᵀ = E)
    (ht : E.trace = 0) {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0)
    (hboundary : ∀ x : E3, ‖x‖ = a → ∀ i,
      ∑ j, taylorStress a E x i j * x j = -95 * quad E x * x i) :
    ∫ x in Metric.ball (0 : E3) a, frob (taylorStress a E x) (G x) = 0 := by
  letI := finite_ball_measure a
  let ν := volume.restrict (Metric.ball (0 : E3) a)
  let σ := (volume : Measure E3).toSphere
  let F : Fin 3 → Fin 3 → E3 → ℝ :=
    fun i j x => taylorStress a E x i j
  let P : Fin 3 → Fin 3 → E3 → ℝ := fun i j x =>
    (u x i - Vb i) * fderiv ℝ (F i j) x (basisVec j) + G x i j * F i j x
  let R : Fin 3 → Fin 3 → Metric.sphere (0 : E3) 1 → ℝ := fun i j n =>
    F i j (a • (n : E3)) * (n : E3) j * (tr (n : E3) i - Vb i)
  have hf (i j : Fin 3) : ContDiff ℝ ∞ (F i j) :=
    (ballD_stress a hs 0 i j).smooth
  have hp : ∀ i j, Integrable (P i j) ν := by
    intro i j
    have hd : Continuous (fun x => fderiv ℝ (F i j) x (basisVec j)) :=
      ((hf i j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hu' : MemLp (fun x => u x i - Vb i) 2 ν :=
      (hu.l2_u i).sub (memLp_const (Vb i))
    exact (hu'.integrable_mul (continuous_ball_memLp a hd)).add
      ((hu.l2_G i j).integrable_mul (continuous_ball_memLp a (hf i j).continuous))
  have hr : ∀ i j, Integrable (R i j) σ := by
    intro i j
    have ht' : MemLp (fun n : Metric.sphere (0 : E3) 1 =>
        tr (n : E3) i - Vb i) 2 σ :=
      (hu.l2_tr i).sub (memLp_const (Vb i))
    exact (ball_boundary_memLp a (hf i j) j).integrable_mul ht'
  have hg (i j : Fin 3) :
      (∫ x, P i j x ∂ν) = a ^ 2 * ∫ n, R i j n ∂σ :=
    ball_green_shift ha hu (hf i j) i j (Vb i)
  have hsum (x : E3) :
      (∑ i, ∑ j, P i j x) = frob (taylorStress a E x) (G x) := by
    unfold frob
    apply Finset.sum_congr rfl
    intro i _
    have hd : (∑ j, fderiv ℝ (F i j) x (basisVec j)) = 0 :=
      taylorStress_div a hs ht x i
    simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hrow (n : Metric.sphere (0 : E3) 1) (i : Fin 3) :
      (∑ j, F i j (a • (n : E3)) * (n : E3) j) =
        -95 * quad E (a • (n : E3)) * (n : E3) i := by
    have h := hboundary _ (scaled_sphere_norm ha n) i
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h
    apply mul_left_cancel₀ ha.ne'
    simp only [F, Fin.sum_univ_three]
    linear_combination h
  have hz : (∫ n, ∑ i, ∑ j, R i j n ∂σ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hn] with n hn'
    simp only [R, ← Finset.sum_mul, hrow, Pi.zero_apply]
    simp only [inner_coords, PiLp.sub_apply] at hn'
    rw [Fin.sum_univ_three]
    linear_combination (-95 * quad E (a • (n : E3))) * hn'
  calc
    _ = ∫ x, ∑ i, ∑ j, P i j x ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      exact (hsum x).symm
    _ = a ^ 2 * ∫ n, ∑ i, ∑ j, R i j n ∂σ := by
      rw [integral_matrix_sum P hp, integral_matrix_sum R hr]
      simp only [hg, Finset.mul_sum]
    _ = 0 := by rw [hz, mul_zero]
private lemma ball_constant_frob {a : ℝ} (ha : 0 < a) (E : M3)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3} (hu : IsBallField a u G tr) :
    (∫ x in Metric.ball (0 : E3) a, frob E (symPart (G x))) =
      vol (Metric.ball (0 : E3) a) * frob E (meanStrain a G) := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) a)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : E3) a).measure_lt_top⟩
  have hi : ∀ i j, Integrable (fun x => E i j * symPart (G x) i j)
      (volume.restrict (Metric.ball (0 : E3) a)) := by
    intro i j
    exact ((symPart_memLp hu.l2_G i j).integrable (by norm_num)).const_mul _
  have hv := (ball_vol_pos ha).ne'
  unfold frob
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => hi i j)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  simp only [meanStrain, Matrix.of_apply]
  field_simp
private lemma taylor_work {a : ℝ} (ha : 0 < a) (mud : ℝ)
    {E : M3} (hs : Eᵀ = E) (ht : E.trace = 0)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0) :
    dissipB mud (Metric.ball (0 : E3) a) (taylorGrad a E) G =
      vol (Metric.ball (0 : E3) a) * (2 * (25 / 6 * mud) * frob E (meanStrain a G)) := by
  letI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E3) a)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : E3) a).measure_lt_top⟩
  have hT := taylor_field ha hs ht
  have hi := frob_integrable hT.l2_G hu.l2_G
  have hj : Integrable (fun x => frob E (symPart (G x)))
      (volume.restrict (Metric.ball (0 : E3) a)) := by
    unfold frob
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact ((symPart_memLp hu.l2_G i j).integrable (by norm_num)).const_mul _
  have hw := ball_stress_green ha hs ht hu Vb hn (taylorStress_normal a E)
  have he :
      (∫ x in Metric.ball (0 : E3) a, frob (taylorStress a E x) (G x)) =
      ∫ x in Metric.ball (0 : E3) a,
        12 * a ^ 2 * frob (symPart (taylorGrad a E x)) (symPart (G x)) -
        50 * a ^ 2 * frob E (symPart (G x)) := by
    apply integral_congr_ae
    filter_upwards [hu.div] with x hx
    exact taylorStress_frob ha hs x (G x) hx
  rw [he, integral_sub (hi.const_mul _) (hj.const_mul _),
    integral_const_mul, integral_const_mul, ball_constant_frob ha E hu] at hw
  unfold dissipB
  rw [integral_const_mul]
  apply mul_left_cancel₀ (show 12 * a ^ 2 ≠ 0 by positivity)
  linear_combination 2 * mud * hw
private lemma taylor_trace_zero {a : ℝ} (ha : 0 < a) (E : M3) :
    ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪taylorFlow a E (a • (nu : E3)), (nu : E3)⟫ = 0 := by
  filter_upwards with nu
  apply taylor_tangent ha
  simpa [Metric.mem_sphere, dist_zero_right] using nu.property
private lemma taylor_dissip {a : ℝ} (ha : 0 < a) (mud : ℝ)
    {E : M3} (hs : Eᵀ = E) (ht : E.trace = 0) :
    dissip mud (Metric.ball (0 : E3) a) (taylorGrad a E) =
      vol (Metric.ball (0 : E3) a) * (2 * (25 / 6 * mud) * frob E E) := by
  have hw := taylor_work ha mud hs ht (taylor_field ha hs ht) 0
    (by simpa using taylor_trace_zero ha E)
  rw [taylor_mean ha hs ht] at hw
  exact hw
private lemma dissip_nonneg (μ : ℝ) (hμ : 0 ≤ μ) (D : Set E3) (G : E3 → M3) :
    0 ≤ dissip μ D G := by
  apply integral_nonneg
  intro x
  exact mul_nonneg (by positivity) (frob_nonneg _)
private lemma dissip_zero_iff {μ : ℝ} (hμ : 0 < μ) (D : Set E3)
    {G : E3 → M3} (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict D)) :
    dissip μ D G = 0 ↔ ∀ᵐ x ∂(volume.restrict D), symPart (G x) = 0 := by
  have hi := (frob_integrable hG hG).const_mul (2 * μ)
  have hn : 0 ≤ᵐ[volume.restrict D]
      (fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))) :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (by positivity) (frob_nonneg _)
  unfold dissip
  rw [integral_eq_zero_iff_of_nonneg_ae hn hi]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change 2 * μ * frob (symPart (G x)) (symPart (G x)) = 0 at hx
    exact (frob_zero_iff _).mp ((mul_eq_zero.mp hx).resolve_left (by positivity))
  · intro h
    filter_upwards [h] with x hx
    simp [hx, frob]
private def ballPartial (j : Fin 3) (φ : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ φ x (basisVec j)
private def BallTest (a : ℝ) (φ : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ x, ‖x‖ = a → φ x = 0
private def BallSecondTest (a : ℝ) (φ : E3 → ℝ) : Prop :=
  BallTest a φ ∧ (∀ j, BallTest a (ballPartial j φ)) ∧
    ∀ j k, ballPartial j (ballPartial k φ) = ballPartial k (ballPartial j φ)
private lemma ext_basisVec_clm {A B : E3 →L[ℝ] ℝ} (h : ∀ j, A (basisVec j) = B (basisVec j)) : A = B := by
  ext x
  have hx : x = ∑ j, x j • basisVec j := by
    ext i
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [basisVec]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, h]
private lemma second_test_of_zero {a b : ℝ} {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hb : b < a)
    (h : ∀ y, b < ‖y‖ → φ y = 0) : BallSecondTest a φ := by
  refine ⟨⟨hφ, fun x hx => h x (by rw [hx]; exact hb)⟩, fun j => ⟨?_, fun x hx => ?_⟩, fun j k => ?_⟩
  · exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · have he : φ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show b < ‖x‖ by rw [hx]; exact hb)]
        with y hy
      exact h y hy
    rw [ballPartial, he.fderiv_eq]
    simp
  · funext x
    exact fderiv_fderiv_comm hφ (basisVec k) (basisVec j) x
private lemma ball_constant_of_zero_partials {a : ℝ} (ha : 0 < a)
    {f : E3 → ℝ} (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : E3) a)))
    (hz : ∀ φ, BallSecondTest a φ → ∀ j,
      (∫ x in Metric.ball (0 : E3) a, f x * ballPartial j φ x) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), f x = c := by
  let F : E3 → ℝ := (Metric.ball (0 : E3) a).indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf
  have hl : LocallyIntegrable F volume := hF.locallyIntegrable (by norm_num)
  -- the mollified function has no derivative inside
  have hzero {ε : ℝ} (hε : 0 < ε) {x : E3} (hx : ‖x‖ + ε < a) : fderiv ℝ (moll ε F) x = 0 := by
    refine ext_basisVec_clm fun j => ?_
    let ρ : E3 → ℝ := (bumpAt ε hε).normed volume
    have hρ : ContDiff ℝ ∞ ρ := (bumpAt ε hε).contDiff_normed
    have hφ : ContDiff ℝ ∞ fun y => ρ (x - y) := hρ.comp (contDiff_const.sub contDiff_id)
    have hs : ∀ y, ‖x‖ + ε < ‖y‖ → ρ (x - y) = 0 := by
      intro y hy
      by_contra h
      have h1 : x - y ∈ Function.support ((bumpAt ε hε).normed volume) := h
      rw [ContDiffBump.support_normed_eq] at h1
      have h2 : ‖x - y‖ < ε := by simpa [bumpAt] using h1
      have h3 := norm_sub_norm_le y x
      rw [norm_sub_rev] at h3
      linarith
    have h := hz _ (second_test_of_zero hφ hx hs) j
    rw [moll_fderiv_eq hε hl]
    have he : (fun y => F y * fderiv ℝ ρ (x - y) (basisVec j)) =
        (Metric.ball (0 : E3) a).indicator fun y => -(f y * ballPartial j (fun y => ρ (x - y)) y) := by
      funext y
      by_cases hy : y ∈ Metric.ball (0 : E3) a
      · simp only [F, indicator_of_mem hy, ballPartial]
        rw [fderiv_reflect hρ]
        ring
      · simp only [F, indicator_of_notMem hy, zero_mul]
    rw [he, integral_indicator measurableSet_ball, integral_neg, h, neg_zero]
    simp
  have hconst {ε : ℝ} (hε : 0 < ε) {x : E3} (hx : ‖x‖ + ε < a) : moll ε F x = moll ε F 0 := by
    have h0 : ‖(0 : E3)‖ + ε < a := by
      rw [norm_zero]
      linarith [norm_nonneg x]
    refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (s := Metric.ball (0 : E3) (a - ε))
      (convex_ball _ _).isPreconnected ((moll_contDiff hε hl).differentiable (by simp)).differentiableOn ?_ ?_ ?_
    · intro y hy
      refine hzero hε ?_
      have : ‖y‖ < a - ε := by simpa using hy
      linarith
    · simpa using (by linarith : ‖x‖ < a - ε)
    · simpa using (by linarith [norm_nonneg x] : 0 < a - ε)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by simp only [e]; positivity
  have ht0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto e atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall he⟩
  have hm : TendstoInMeasure volume (fun n => moll (e n) F) atTop F := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2)
    all_goals
      first
      | exact (moll_tendsto hF).comp ht
      | exact hF.aestronglyMeasurable
      | exact fun n => (moll_contDiff (he n) hl).continuous.aestronglyMeasurable
      | exact Eventually.of_forall (fun n => (moll_contDiff (he n) hl).continuous.aestronglyMeasurable)
      | norm_num
  obtain ⟨k, hk, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨limUnder atTop fun n => moll (e (k n)) F 0, ?_⟩
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with x hx hxa
  have hx' : ‖x‖ < a := by simpa using hxa
  have h1 : Tendsto (fun n => moll (e (k n)) F 0) atTop (𝓝 (F x)) := by
    refine hx.congr' ?_
    have h2 : ∀ᶠ n in atTop, e (k n) < a - ‖x‖ :=
      (ht0.comp hk.tendsto_atTop).eventually (gt_mem_nhds (by linarith))
    filter_upwards [h2] with n hn
    exact hconst (he _) (by linarith)
  rw [h1.limUnder_eq]
  exact (indicator_of_mem hxa f).symm
private lemma ball_test_separates {a : ℝ} (ha : 0 < a)
    {f : E3 → ℝ} (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : E3) a)))
    (hz : ∀ φ, BallTest a φ →
      (∫ x in Metric.ball (0 : E3) a, f x * φ x) = 0) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), f x = 0 := by
  obtain ⟨c, hc⟩ := ball_constant_of_zero_partials ha hf
    (fun φ hφ j => hz _ (hφ.2.1 j))
  let q : E3 → ℝ := fun x => a ^ 2 - ‖x‖ ^ 2
  have hq : BallTest a q := by
    refine ⟨contDiff_const.sub (ballD_norm 0 0).smooth, ?_⟩
    intro x hx
    simp [q, hx]
  have hmean := ball_quadratic_average ha (a ^ 2) (-1)
  have he : (fun x : E3 => a ^ 2 + quad (-1) x) = q := by
    funext x
    simp [q, quad, Fin.sum_univ_three, Matrix.one_apply, norm_sq_coords]
    <;> ring
  have ht : (-1 : M3).trace = -3 := by
    norm_num [Matrix.trace, Fin.sum_univ_three]
  rw [he, ht] at hmean
  have hne : (∫ x in Metric.ball (0 : E3) a, q x) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmean
    nlinarith [sq_pos_of_pos ha]
  have hmul : c * (∫ x in Metric.ball (0 : E3) a, q x) = 0 := by
    rw [← integral_const_mul, ← hz q hq]
    apply integral_congr_ae
    filter_upwards [hc] with x hx
    rw [hx]
  have hc0 := (mul_eq_zero.mp hmul).resolve_right hne
  simpa only [hc0] using hc
private structure BallResidual (a : ℝ) (w : E3 → E3) (H : E3 → M3) : Prop where
  l2_w : ∀ i, MemLp (fun x => w x i) 2 (volume.restrict (Metric.ball (0 : E3) a))
  l2_H : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (Metric.ball (0 : E3) a))
  mean : ∀ i, (∫ x in Metric.ball (0 : E3) a, w x i) = 0
  parts : ∀ i j φ, BallTest a φ →
    (∫ x in Metric.ball (0 : E3) a, w x i * ballPartial j φ x) =
      -∫ x in Metric.ball (0 : E3) a, H x i j * φ x
private lemma ballPartial_cont {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    Continuous (ballPartial j φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
private lemma BallResidual.sub {a : ℝ} {w v : E3 → E3} {H K : E3 → M3}
    (hw : BallResidual a w H) (hv : BallResidual a v K) :
    BallResidual a (fun x => w x - v x) (fun x => H x - K x) := by
  letI := finite_ball_measure a
  refine ⟨?_, mat_sub_memLp hw.l2_H hv.l2_H, ?_, ?_⟩
  · intro i
    simp only [PiLp.sub_apply]
    exact (hw.l2_w i).sub (hv.l2_w i)
  · intro i
    simp only [PiLp.sub_apply]
    rw [integral_sub ((hw.l2_w i).integrable (by norm_num))
      ((hv.l2_w i).integrable (by norm_num)), hw.mean, hv.mean, sub_zero]
  · intro i j φ hφ
    have hd := continuous_ball_memLp a (ballPartial_cont hφ.1 j)
    have hp := continuous_ball_memLp a hφ.1.continuous
    simp only [PiLp.sub_apply, Matrix.sub_apply, sub_mul]
    have i1 : Integrable (fun x => w x i * ballPartial j φ x) (volume.restrict (Metric.ball (0 : E3) a)) :=
      (hw.l2_w i).integrable_mul hd
    have i2 : Integrable (fun x => v x i * ballPartial j φ x) (volume.restrict (Metric.ball (0 : E3) a)) :=
      (hv.l2_w i).integrable_mul hd
    have i3 : Integrable (fun x => H x i j * φ x) (volume.restrict (Metric.ball (0 : E3) a)) :=
      (hw.l2_H i j).integrable_mul hp
    have i4 : Integrable (fun x => K x i j * φ x) (volume.restrict (Metric.ball (0 : E3) a)) :=
      (hv.l2_H i j).integrable_mul hp
    rw [integral_sub i1 i2, integral_sub i3 i4, hw.parts i j φ hφ, hv.parts i j φ hφ]
    ring
private lemma ball_shift_mean {a : ℝ} (ha : 0 < a)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0) (k : Fin 3) :
    (∫ x in Metric.ball (0 : E3) a, u x k - Vb k) = 0 := by
  letI := finite_ball_measure a
  let ν := volume.restrict (Metric.ball (0 : E3) a)
  let σ := (volume : Measure E3).toSphere
  let φ : E3 → ℝ := fun x => x k
  let P : Fin 3 → E3 → ℝ := fun i x =>
    (u x i - Vb i) * ballPartial i φ x + G x i i * φ x
  let R : Fin 3 → Metric.sphere (0 : E3) 1 → ℝ := fun i n =>
    φ (a • (n : E3)) * (n : E3) i * (tr (n : E3) i - Vb i)
  have hφ : ContDiff ℝ ∞ φ := (ballD_coord 0 0 k).smooth
  have hp : ∀ i, Integrable (P i) ν := by
    intro i
    have hw : MemLp (fun x => u x i - Vb i) 2 ν :=
      (hu.l2_u i).sub (memLp_const (Vb i))
    exact (hw.integrable_mul (continuous_ball_memLp a (ballPartial_cont hφ i))).add
      ((hu.l2_G i i).integrable_mul (continuous_ball_memLp a hφ.continuous))
  have hr : ∀ i, Integrable (R i) σ := by
    intro i
    have hw : MemLp (fun n : Metric.sphere (0 : E3) 1 =>
        tr (n : E3) i - Vb i) 2 σ :=
      (hu.l2_tr i).sub (memLp_const (Vb i))
    exact (ball_boundary_memLp a hφ i).integrable_mul hw
  have hg (i : Fin 3) : (∫ x, P i x ∂ν) = a ^ 2 * ∫ n, R i n ∂σ :=
    ball_green_shift ha hu hφ i i (Vb i)
  have hz : (∫ n, ∑ i, R i n ∂σ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hn] with n hn'
    simp only [inner_coords, PiLp.sub_apply] at hn'
    simp only [R, Fin.sum_univ_three, Pi.zero_apply]
    linear_combination φ (a • (n : E3)) * hn'
  calc
    _ = ∫ x, ∑ i, P i x ∂ν := by
      apply integral_congr_ae
      filter_upwards [hu.div] with x hx
      have hd (i : Fin 3) :
          ballPartial i φ x = (if k = i then 1 else 0) :=
        (ballD_coord x i k).deriv
      have ht : (∑ i, G x i i) = 0 := hx
      simp [P, hd, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite, ht]
    _ = a ^ 2 * ∫ n, ∑ i, R i n ∂σ := by
      rw [integral_finsetSum _ (fun i _ => hp i),
        integral_finsetSum _ (fun i _ => hr i)]
      simp only [hg, Finset.mul_sum]
    _ = 0 := by rw [hz, mul_zero]
private lemma ball_shift_residual {a : ℝ} (ha : 0 < a)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0) :
    BallResidual a (fun x => u x - Vb) G := by
  letI := finite_ball_measure a
  have hw (i : Fin 3) : MemLp (fun x => u x i - Vb i) 2
      (volume.restrict (Metric.ball (0 : E3) a)) :=
    (hu.l2_u i).sub (memLp_const (Vb i))
  refine ⟨hw, hu.l2_G, ball_shift_mean ha hu Vb hn, ?_⟩
  intro i j φ hφ
  have hg := ball_green_shift ha hu hφ.1 i j (Vb i)
  have hz : (∫ n : Metric.sphere (0 : E3) 1,
      φ (a • (n : E3)) * (n : E3) j * (tr (n : E3) i - Vb i)
        ∂((volume : Measure E3).toSphere)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with n
    simp [hφ.2 _ (scaled_sphere_norm ha n)]
  have hd : Integrable (fun x => (u x i - Vb i) * fderiv ℝ φ x (basisVec j))
      (volume.restrict (Metric.ball (0 : E3) a)) :=
    (hw i).integrable_mul (continuous_ball_memLp a (ballPartial_cont hφ.1 j))
  have hp : Integrable (fun x => G x i j * φ x) (volume.restrict (Metric.ball (0 : E3) a)) :=
    (hu.l2_G i j).integrable_mul (continuous_ball_memLp a hφ.1.continuous)
  rw [hz, mul_zero, integral_add hd hp] at hg
  exact eq_neg_of_add_eq_zero_left hg
private lemma ball_linear_mean {a : ℝ} (ha : 0 < a) (A : M3) (i : Fin 3) :
    (∫ x in Metric.ball (0 : E3) a, mulV A x i) = 0 := by
  let f : Fin 3 → E3 → ℝ := fun j x => A i j * (a ^ 2 - ‖x‖ ^ 2)
  have hd (j : Fin 3) (x : E3) :
      BallD x j (f j) (A i j * (0 - 2 * x j)) :=
    ((ballD_const x j (a ^ 2)).sub (ballD_norm x j)).scale (A i j)
  have hz := ball_zero_flux ha f (fun j => (hd j 0).smooth)
    (by intro j x hx; simp [f, hx])
  have he (x : E3) :
      (∑ j, fderiv ℝ (f j) x (basisVec j)) = -2 * mulV A x i := by
    rw [mulV_entry, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hd j x).deriv]
    ring
  simp only [he] at hz
  rw [integral_const_mul] at hz
  linarith
private lemma ball_linear_residual {a : ℝ} (ha : 0 < a) (A : M3) :
    BallResidual a (mulV A) (fun _ => A) := by
  letI := finite_ball_measure a
  have hw (i : Fin 3) := continuous_ball_memLp a (ballD_mulV 0 0 A i).smooth.continuous
  refine ⟨hw, fun i j => memLp_const (A i j), ball_linear_mean ha A, ?_⟩
  intro i j φ hφ
  have hd (x : E3) := (ballD_mulV x j A i).mul
    (show BallD x j φ (ballPartial j φ x) from ⟨hφ.1, rfl⟩)
  have hg := ball_gauss_open ha (hd 0).smooth j
  have hz : (∫ n : Metric.sphere (0 : E3) 1,
      mulV A (a • (n : E3)) i * φ (a • (n : E3)) * (n : E3) j
        ∂((volume : Measure E3).toSphere)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with n
    simp [hφ.2 _ (scaled_sphere_norm ha n)]
  have he (x : E3) := (hd x).deriv
  simp only [he] at hg
  have hi : Integrable (fun x => mulV A x i * ballPartial j φ x) (volume.restrict (Metric.ball (0 : E3) a)) :=
    (hw i).integrable_mul (continuous_ball_memLp a (ballPartial_cont hφ.1 j))
  have hp := ((continuous_ball_memLp a hφ.1.continuous).integrable
    (by norm_num)).const_mul (A i j)
  rw [hz, mul_zero, integral_add hp hi] at hg
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hg)
private lemma BallResidual.zero_iff {a : ℝ} (ha : 0 < a)
    {w : E3 → E3} {H : E3 → M3} (hw : BallResidual a w H) :
    (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), H x = 0) ↔
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), w x = 0 := by
  constructor
  · intro hH
    have hzero (i : Fin 3) :
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), w x i = 0 := by
      have hd (φ : E3 → ℝ) (hφ : BallSecondTest a φ) (j : Fin 3) :
          (∫ x in Metric.ball (0 : E3) a, w x i * ballPartial j φ x) = 0 := by
        rw [hw.parts i j φ hφ.1, neg_eq_zero]
        apply integral_eq_zero_of_ae
        filter_upwards [hH] with x hx
        simp [hx]
      obtain ⟨c, hc⟩ := ball_constant_of_zero_partials ha (hw.l2_w i) hd
      have hm := hw.mean i
      have he : (∫ x in Metric.ball (0 : E3) a, w x i) =
          ∫ _ in Metric.ball (0 : E3) a, c := integral_congr_ae hc
      rw [he, integral_const, smul_eq_mul] at hm
      have hv : (volume.restrict (Metric.ball (0 : E3) a)).real univ ≠ 0 := by
        simpa [Measure.real, vol] using (ball_vol_pos ha).ne'
      have hc0 := (mul_eq_zero.mp hm).resolve_left hv
      simpa only [hc0] using hc
    filter_upwards [ae_all_iff.mpr hzero] with x hx
    ext i
    exact hx i
  · intro h
    have hzero (i j : Fin 3) :
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), H x i j = 0 := by
      apply ball_test_separates ha (hw.l2_H i j)
      intro φ hφ
      have hp := hw.parts i j φ hφ
      have hz : (∫ x in Metric.ball (0 : E3) a, w x i * ballPartial j φ x) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [h] with x hx
        simp [hx]
      rw [hz, eq_comm, neg_eq_zero] at hp
      exact hp
    have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hzero i))
    filter_upwards [hall] with x hx
    ext i j
    exact hx i j
private lemma BallResidual.skew_constant {a : ℝ} (ha : 0 < a)
    {w : E3 → E3} {H : E3 → M3} (hw : BallResidual a w H)
    (hs : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), symPart (H x) = 0) :
    ∃ A : M3, symPart A = 0 ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), H x = A := by
  have hc (i j : Fin 3) : ∃ c : ℝ,
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), H x i j = c := by
    apply ball_constant_of_zero_partials ha (hw.l2_H i j)
    intro φ hφ k
    let t : Fin 3 → Fin 3 → Fin 3 → ℝ := fun p q r =>
      ∫ x in Metric.ball (0 : E3) a, H x p q * ballPartial r φ x
    have hsym (p q r : Fin 3) : t p q r = t p r q := by
      have h1 := hw.parts p q _ (hφ.2.1 r)
      have h2 := hw.parts p r _ (hφ.2.1 q)
      rw [hφ.2.2 q r] at h1
      exact neg_injective (h1.symm.trans h2)
    have hanti (p q r : Fin 3) : t p q r = -t q p r := by
      unfold t
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      have he : symPart (H x) p q = 0 := by rw [hx]; rfl
      rw [symPart_entry] at he
      linear_combination 2 * ballPartial r φ x * he
    change t i j k = 0
    linarith only [hsym i j k, hanti i k j, hsym k i j,
      hanti k j i, hsym j k i, hanti j i k]
  choose c hc using hc
  let A : M3 := Matrix.of c
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hc i))
  have he : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), H x = A := by
    filter_upwards [hall] with x hx
    ext i j
    exact hx i j
  refine ⟨A, ?_, he⟩
  by_contra hn
  have hf : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)), False := by
    filter_upwards [hs, he] with x hx hy
    exact hn (hy ▸ hx)
  have hz : volume (Metric.ball (0 : E3) a) = 0 := by
    simpa [ae_iff] using hf
  have hv := ball_vol_pos ha
  simp [vol, hz] at hv
private def spinMatrix (om : E3) : M3 :=
  !![0, -om 2, om 1; om 2, 0, -om 0; -om 1, om 0, 0]
private lemma spinMatrix_mulV (om x : E3) :
    mulV (spinMatrix om) x = cross3 om x := by
  ext i
  rcases three_cases i with rfl | rfl | rfl <;>
    simp [mulV_entry, spinMatrix, cross3, Fin.sum_univ_three] <;> ring
private lemma spinMatrix_sym (om : E3) : symPart (spinMatrix om) = 0 := by
  ext i j
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    simp [symPart_entry, spinMatrix] <;> ring
private lemma skew_spinMatrix {A : M3} (hA : symPart A = 0) :
    ∃ om : E3, A = spinMatrix om := by
  refine ⟨WithLp.toLp 2 ![A 2 1, A 0 2, A 1 0], ?_⟩
  ext i j
  have h : symPart A i j = 0 := by rw [hA]; rfl
  rw [symPart_entry] at h
  rcases three_cases i with rfl | rfl | rfl <;>
    rcases three_cases j with rfl | rfl | rfl <;>
    norm_num [spinMatrix] at h ⊢ <;> linarith
private lemma ball_rigidity {a : ℝ} (ha : 0 < a)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0)
    {E : M3} (hs : Eᵀ = E) (ht : E.trace = 0) :
    (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)),
      symPart (G x - taylorGrad a E x) = 0) ↔
    ∃ om : E3, ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E3) a)),
      u x = Vb + cross3 om x + taylorFlow a E x := by
  let w : E3 → E3 := fun x => u x - Vb - taylorFlow a E x
  let H : E3 → M3 := fun x => G x - taylorGrad a E x
  let ν := volume.restrict (Metric.ball (0 : E3) a)
  have hT : BallResidual a (taylorFlow a E) (taylorGrad a E) := by
    have h := ball_shift_residual ha (taylor_field ha hs ht) 0
      (by simpa using taylor_trace_zero ha E)
    simpa only [sub_zero] using h
  have hw : BallResidual a w H :=
    (ball_shift_residual ha hu Vb hn).sub hT
  have hiff (om : E3) :
      (∀ᵐ x ∂ν, H x = spinMatrix om) ↔
      (∀ᵐ x ∂ν, u x = Vb + cross3 om x + taylorFlow a E x) := by
    have hr := (hw.sub (ball_linear_residual ha (spinMatrix om))).zero_iff ha
    constructor
    · intro h
      have hz : ∀ᵐ x ∂ν, H x - spinMatrix om = 0 := by
        filter_upwards [h] with x hx
        exact sub_eq_zero.mpr hx
      filter_upwards [hr.mp hz] with x hx
      change u x - Vb - taylorFlow a E x - mulV (spinMatrix om) x = 0 at hx
      rw [spinMatrix_mulV] at hx
      exact sub_eq_zero.mp (by
        calc
          u x - (Vb + cross3 om x + taylorFlow a E x) =
              u x - Vb - taylorFlow a E x - cross3 om x := by abel
          _ = 0 := hx)
    · intro h
      have hz : ∀ᵐ x ∂ν, w x - mulV (spinMatrix om) x = 0 := by
        filter_upwards [h] with x hx
        simp only [w, hx, spinMatrix_mulV]
        abel
      filter_upwards [hr.mpr hz] with x hx
      exact sub_eq_zero.mp hx
  constructor
  · intro h
    obtain ⟨A, hA, he⟩ := hw.skew_constant ha h
    obtain ⟨om, rfl⟩ := skew_spinMatrix hA
    exact ⟨om, (hiff om).mp he⟩
  · rintro ⟨om, hom⟩
    filter_upwards [(hiff om).mpr hom] with x hx
    change symPart (H x) = 0
    rw [hx, spinMatrix_sym]
private lemma ball_energy_split {a : ℝ} (ha : 0 < a) (mud : ℝ)
    {u : E3 → E3} {G : E3 → M3} {tr : E3 → E3}
    (hu : IsBallField a u G tr) (Vb : E3)
    (hn : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
      ⟪tr (nu : E3) - Vb, (nu : E3)⟫ = 0) :
    dissip mud (Metric.ball (0 : E3) a) G =
      vol (Metric.ball (0 : E3) a) *
        (2 * (25 / 6 * mud) * frob (meanStrain a G) (meanStrain a G)) +
      dissip mud (Metric.ball (0 : E3) a)
        (fun x => G x - taylorGrad a (meanStrain a G) x) := by
  let E := meanStrain a G
  let T := taylorGrad a E
  let C : E3 → M3 := fun x => G x - T x
  let B := Metric.ball (0 : E3) a
  have hs : Eᵀ = E := ball_mean_symm a G
  have ht : E.trace = 0 := ball_mean_trace hu
  have hT := taylor_field ha hs ht
  have hC : ∀ i j, MemLp (fun x => C x i j) 2 (volume.restrict B) :=
    mat_sub_memLp hu.l2_G hT.l2_G
  have hTT := (frob_integrable hT.l2_G hT.l2_G).const_mul (2 * mud)
  have hCC := (frob_integrable hC hC).const_mul (2 * mud)
  have hTC := (frob_integrable hT.l2_G hC).const_mul (2 * mud)
  have hTG := (frob_integrable hT.l2_G hu.l2_G).const_mul (2 * mud)
  have hcross : dissipB mud B T C = 0 := by
    have he : dissipB mud B T C = dissipB mud B T G - dissip mud B T := by
      unfold dissipB dissip
      rw [← integral_sub hTG hTT]
      apply integral_congr_ae
      filter_upwards with x
      simp only [C, T, symPart_sub, frob_sub_right, mul_sub]
    rw [he]
    have hw : dissipB mud B T G =
        vol B * (2 * (25 / 6 * mud) * frob E E) :=
      taylor_work ha mud hs ht hu Vb hn
    have hd : dissip mud B T =
        vol B * (2 * (25 / 6 * mud) * frob E E) :=
      taylor_dissip ha mud hs ht
    rw [hw, hd, sub_self]
  have he : dissip mud B G = dissip mud B T + dissip mud B C +
      2 * dissipB mud B T C :=
    weighted_energy_split (volume.restrict B) (fun _ => 2 * mud)
      G T C (fun _ => rfl) hTT hCC hTC
  have hd : dissip mud B T =
      vol B * (2 * (25 / 6 * mud) * frob E E) :=
    taylor_dissip ha mud hs ht
  rw [hcross, mul_zero, add_zero, hd] at he
  exact he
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
  let E := meanStrain a G
  let B := Metric.ball (0 : E3) a
  let C : E3 → M3 := fun x => G x - taylorGrad a E x
  let q := 2 * (25 / 6 * mud) * frob E E
  have hv : 0 < vol B := ball_vol_pos ha
  have hs : Eᵀ = E := ball_mean_symm a G
  have ht : E.trace = 0 := ball_mean_trace hu
  have hC : ∀ i j, MemLp (fun x => C x i j) 2 (volume.restrict B) :=
    mat_sub_memLp hu.l2_G (taylor_field ha hs ht).l2_G
  have he : dissip mud B G = vol B * q + dissip mud B C :=
    ball_energy_split ha mud hu Vb hn
  have he' : (vol B)⁻¹ * dissip mud B G = q + (vol B)⁻¹ * dissip mud B C := by
    rw [he, mul_add, inv_mul_cancel_left₀ hv.ne']
  change q ≤ (vol B)⁻¹ * dissip mud B G ∧
    (q = (vol B)⁻¹ * dissip mud B G ↔ _)
  rw [he']
  constructor
  · exact le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hv.le) (dissip_nonneg mud hmu.le B C))
  · have hz : q = q + (vol B)⁻¹ * dissip mud B C ↔ dissip mud B C = 0 := by
      constructor
      · intro h
        have hz' : (vol B)⁻¹ * dissip mud B C = 0 := by linarith
        exact (mul_eq_zero.mp hz').resolve_left (inv_ne_zero hv.ne')
      · intro h
        rw [h, mul_zero, add_zero]
    rw [hz, dissip_zero_iff hmu B hC]
    exact ball_rigidity ha hu Vb hn hs ht
/-- Taylor's flow is itself admissible with mean strain `E`, so the constant `25/6` is attained for
every traceless symmetric `E`. -/
theorem thm3_iii_ball_attained {a mud : ℝ} (ha : 0 < a) (hmu : 0 < mud) {E : M3} (hs : Eᵀ = E)
    (ht : E.trace = 0) :
    ∃ G tr, IsBallField a (taylorFlow a E) G tr ∧
      (∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere),
        ⟪tr (nu : E3), (nu : E3)⟫ = 0) ∧ meanStrain a G = E ∧
      (vol (Metric.ball (0 : E3) a))⁻¹ * dissip mud (Metric.ball (0 : E3) a) G =
        2 * (25 / 6 * mud) * frob E E := by
  refine ⟨taylorGrad a E, fun n => taylorFlow a E (a • n),
    taylor_field ha hs ht, taylor_trace_zero ha E, taylor_mean ha hs ht, ?_⟩
  rw [taylor_dissip ha mud hs ht, inv_mul_cancel_left₀ (ball_vol_pos ha).ne']
private lemma cell_finite (b : Module.Basis (Fin 3) ℝ E3) :
    volume (cell b) < ⊤ := by
  let K := Icc (0 : Fin 3 → ℝ) (fun _ => 1)
  let f : (Fin 3 → ℝ) → E3 := fun y => ∑ i, y i • b i
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hK : IsCompact K := isCompact_Icc
  have hsub : cell b ⊆ f '' K := by
    intro x hx
    refine ⟨fun i => b.repr x i, ?_, ?_⟩
    · constructor
      · intro i
        exact (hx i).1
      · intro i
        exact (hx i).2.le
    · exact b.sum_repr x
  exact lt_of_le_of_lt (measure_mono hsub) (hK.image hf).measure_lt_top
private lemma loc_mul_compact {f g : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) volume := by
  let K := tsupport g
  have hK : IsCompact K := hc
  have hi : Integrable f (volume.restrict K) := hf.integrableOn_isCompact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hprod : IntegrableOn (fun x => f x * g x) K volume := by
    apply (hi.norm.const_mul C).mono'
      (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change ‖f x * g x‖ ≤ C * ‖f x‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  rw [← integrable_indicator_iff hK.measurableSet] at hprod
  have he : K.indicator (fun x => f x * g x) = fun x => f x * g x := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hz : g x = 0 := by
        by_contra h
        exact hx (subset_tsupport g h)
      simp [hx, hz]
  rwa [he] at hprod
private lemma test_derivative_cont {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    Continuous (fun x => fderiv ℝ φ x (basisVec j)) := by
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
private lemma test_derivative_compact {φ : E3 → ℝ} (hc : HasCompactSupport φ)
    (j : Fin 3) : HasCompactSupport (fun x => fderiv ℝ φ x (basisVec j)) := by
  exact hc.fderiv_apply (𝕜 := ℝ) (basisVec j)
private lemma weak_sub {u v : E3 → E3} {G H : E3 → M3}
    (hu : IsWeakGrad u G) (hv : IsWeakGrad v H) :
    IsWeakGrad (fun x => u x - v x) (fun x => G x - H x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [PiLp.sub_apply]
    exact (hu.locInt_u i).sub (hv.locInt_u i)
  · intro i j
    simp only [Matrix.sub_apply]
    exact (hu.locInt_G i j).sub (hv.locInt_G i j)
  · intro φ hφ hc i j
    have hu' := loc_mul_compact (hu.locInt_u i) (test_derivative_cont hφ j)
      (test_derivative_compact hc j)
    have hv' := loc_mul_compact (hv.locInt_u i) (test_derivative_cont hφ j)
      (test_derivative_compact hc j)
    have hG' := loc_mul_compact (hu.locInt_G i j) hφ.continuous hc
    have hH' := loc_mul_compact (hv.locInt_G i j) hφ.continuous hc
    simp only [PiLp.sub_apply, Matrix.sub_apply, sub_mul]
    rw [integral_sub hu' hv', integral_sub hG' hH',
      hu.parts φ hφ hc i j, hv.parts φ hφ hc i j]
    ring
private lemma h1_sub {b : Module.Basis (Fin 3) ℝ E3}
    {u v : E3 → E3} {G H : E3 → M3} (hu : IsH1Per b u G) (hv : IsH1Per b v H) :
    IsH1Per b (fun x => u x - v x) (fun x => G x - H x) := by
  refine ⟨weak_sub hu.weak hv.weak, ?_, ?_, ?_, mat_sub_memLp hu.l2_G hv.l2_G⟩
  · intro m x
    simp only [hu.per_u m x, hv.per_u m x]
  · intro m x
    simp only [hu.per_G m x, hv.per_G m x]
  · intro i
    simp only [PiLp.sub_apply]
    exact (hu.l2_u i).sub (hv.l2_u i)
private lemma drop_frontier_compact {N : ℕ} (S : DropCell N) (i : Fin N) :
    IsCompact (frontier (S.D i)) := by
  apply (S.compact i).of_isClosed_subset isClosed_frontier
  intro x hx
  have hx' : x ∈ closure (S.D i) := hx.1
  rwa [(S.compact i).isClosed.closure_eq] at hx'
private lemma area_mul_integrable {N : ℕ} (S : DropCell N) (i : Fin N)
    {f g : E3 → ℝ} (hf : Continuous f) (hg : MemLp g 2 (S.area i)) :
    Integrable (fun x => f x * g x) (S.area i) := by
  letI := S.area_finite i
  have hK := drop_frontier_compact S i
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hs : ∀ᵐ x ∂(S.area i), x ∈ frontier (S.D i) := S.area_supp i
  have hmem : MemLp f 2 (S.area i) := by
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [hs] with x hx
    exact hC x hx
  exact hmem.integrable_mul hg
private lemma per_field_sub {N : ℕ} {S : DropCell N}
    {u v : E3 → E3} {G H : E3 → M3} {tr tr' : Fin N → E3 → E3}
    (hu : S.IsPerField u G tr) (hv : S.IsPerField v H tr') :
    S.IsPerField (fun x => u x - v x) (fun x => G x - H x)
      (fun i x => tr i x - tr' i x) := by
  refine ⟨h1_sub hu.h1 hv.h1, ?_, ?_, ?_⟩
  · filter_upwards [hu.div, hv.div] with x hx hy
    rw [Matrix.trace_sub, hx, hy, sub_zero]
  · intro i k
    simp only [PiLp.sub_apply]
    exact (hu.l2_tr i k).sub (hv.l2_tr i k)
  · intro i φ hφ hc k j
    have hiu := (loc_mul_compact (hu.h1.weak.locInt_u k) (test_derivative_cont hφ j)
      (test_derivative_compact hc j)).add
      (loc_mul_compact (hu.h1.weak.locInt_G k j) hφ.continuous hc)
    have hiv := (loc_mul_compact (hv.h1.weak.locInt_u k) (test_derivative_cont hφ j)
      (test_derivative_compact hc j)).add
      (loc_mul_compact (hv.h1.weak.locInt_G k j) hφ.continuous hc)
    have hn : Continuous (fun x => φ x * S.n i x j) := by
      have hn' := S.n_cont i
      have hp := hφ.continuous
      fun_prop
    have hit := area_mul_integrable S i hn (hu.l2_tr i k)
    have hit' := area_mul_integrable S i hn (hv.l2_tr i k)
    have hiu' : Integrable
        (fun x => u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x)
        (volume.restrict (S.D i)) := hiu.integrableOn
    have hiv' : Integrable
        (fun x => v x k * fderiv ℝ φ x (basisVec j) + H x k j * φ x)
        (volume.restrict (S.D i)) := hiv.integrableOn
    simp only [PiLp.sub_apply, Matrix.sub_apply, mul_sub]
    rw [integral_sub hit hit', ← hu.green i φ hφ hc k j, ← hv.green i φ hφ hc k j,
      ← integral_sub hiu' hiv']
    apply integral_congr_ae
    filter_upwards with x
    ring
private def rotationMap (om : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => cross3 om x
      map_add' := by
        intro x y
        ext i
        rcases three_cases i with rfl | rfl | rfl <;> simp [cross3] <;> ring
      map_smul' := by
        intro c x
        ext i
        rcases three_cases i with rfl | rfl | rfl <;> simp [cross3] <;> ring }
private lemma rotationMap_apply (om x : E3) : rotationMap om x = cross3 om x := rfl
private lemma cross3_sub_left (om om' x : E3) :
    cross3 (om - om') x = cross3 om x - cross3 om' x := by
  ext i
  rcases three_cases i with rfl | rfl | rfl <;> simp [cross3] <;> ring
private lemma rotation_surface_zero (om n : E3) :
    frob ((1 : M3) - outer n n)
      (Matrix.of fun i j => rotationMap om (basisVec j) i) = 0 := by
  simp [frob, Fin.sum_univ_three, outer, rotationMap_apply, basisVec,
    cross3, Matrix.one_apply]
  <;> ring
private lemma rigid_curvature {N : ℕ} (S : DropCell N) (i : Fin N) (W om : E3) :
    ∫ x, S.kap i x * ⟪W + cross3 om x, S.n i x⟫ ∂(S.area i) = 0 := by
  obtain ⟨b, hb, hbc, hb1⟩ := compact_cutoff _ (drop_frontier_compact S i)
  let r : E3 → E3 := fun x => W + rotationMap om x
  let f : E3 → E3 := fun x => b x • r x
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (rotationMap om).contDiff
  have hf : ContDiff ℝ ∞ f := hb.smul hr
  have hfc : HasCompactSupport f := by
    apply IsCompact.of_isClosed_subset hbc isClosed_closure
    apply closure_mono
    intro x hx
    by_contra hn
    have hz : b x = 0 := not_not.mp hn
    exact hx (by simp [f, hz])
  have hs : ∀ᵐ x ∂(S.area i), x ∈ frontier (S.D i) := S.area_supp i
  have he : ∀ x ∈ frontier (S.D i), f =ᶠ[𝓝 x] r := by
    intro x hx
    filter_upwards [hb1 x hx] with y hy
    simp [f, hy]
  have hg : ∀ x ∈ frontier (S.D i),
      gradMat f x = Matrix.of fun k j => rotationMap om (basisVec j) k := by
    intro x hx
    have hd : fderiv ℝ f x = rotationMap om := by
      rw [(he x hx).fderiv_eq]
      exact ((rotationMap om).hasFDerivAt.const_add W).fderiv
    simp only [gradMat, hd]
  calc
    _ = ∫ x, S.kap i x * ⟪f x, S.n i x⟫ ∂(S.area i) := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [(he x hx).eq_of_nhds]
      rfl
    _ = ∫ x, frob ((1 : M3) - outer (S.n i x) (S.n i x))
        (gradMat f x) ∂(S.area i) := (S.curvature i f hf hfc).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with x hx
      rw [hg x hx]
      exact rotation_surface_zero om (S.n i x)
private lemma steady_area_zero {N : ℕ} (S : DropCell N) (L : M3)
    {tr trv : Fin N → E3 → E3} {W Om W' Om' : Fin N → E3}
    (hsu : ∀ i, ∀ᵐ x ∂(S.area i), ⟪mulV L x + tr i x - W i - cross3 (Om i) x, S.n i x⟫ = 0)
    (hsv : ∀ i, ∀ᵐ x ∂(S.area i), ⟪mulV L x + trv i x - W' i - cross3 (Om' i) x, S.n i x⟫ = 0) :
    S.areaRate (fun i x => trv i x - tr i x) = 0 := by
  unfold DropCell.areaRate
  have h : ∀ i, (∫ x, S.kap i x * ⟪trv i x - tr i x, S.n i x⟫ ∂(S.area i)) = 0 := by
    intro i
    rw [← rigid_curvature S i (W' i - W i) (Om' i - Om i)]
    apply integral_congr_ae
    filter_upwards [hsu i, hsv i] with x hx hy
    rw [cross3_sub_left]
    congr 1
    simp only [inner_sub_left, inner_add_left] at hx hy ⊢
    linarith
  simp [h]
private lemma drops_measurable {N : ℕ} (S : DropCell N) : MeasurableSet S.drops := by
  unfold DropCell.drops
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro m
  exact ((S.compact i).image (continuous_id.add continuous_const)).measurableSet
private lemma visc_integrable {N : ℕ} (S : DropCell N) (μ lam : ℝ)
    {G H : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (cell S.b)))
    (hH : ∀ i j, MemLp (fun x => H x i j) 2 (volume.restrict (cell S.b))) :
    Integrable (fun x => 2 * S.visc μ lam x * frob (symPart (G x)) (symPart (H x)))
      (volume.restrict (cell S.b)) := by
  classical
  have hi := frob_integrable hG hH
  have hp := (hi.const_mul (2 * (lam * μ))).indicator (drops_measurable S)
  have hq := (hi.const_mul (2 * μ)).indicator (drops_measurable S).compl
  apply (hp.add hq).congr
  filter_upwards with x
  by_cases hx : x ∈ S.drops <;> simp [Set.indicator, DropCell.visc, hx]
private lemma diss_nonneg {N : ℕ} (S : DropCell N) {μ lam : ℝ}
    (hμ : 0 < μ) (hl : 0 ≤ lam) (G : E3 → M3) : 0 ≤ S.diss μ lam G := by
  unfold DropCell.diss DropCell.form
  apply mul_nonneg
  · exact inv_nonneg.mpr ENNReal.toReal_nonneg
  · apply integral_nonneg
    intro x
    have hv : 0 ≤ S.visc μ lam x := by
      unfold DropCell.visc
      split <;> positivity
    exact mul_nonneg (by positivity) (frob_nonneg _)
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
  let A : E3 → M3 := fun x => L + Gv x
  let B : E3 → M3 := fun x => L + Gt x
  let C : E3 → M3 := fun x => Gv x - Gt x
  letI : IsFiniteMeasure (volume.restrict (cell S.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact cell_finite S.b⟩
  have hw := per_field_sub hv hu.1
  have harea := steady_area_zero S L hsu hsv
  have horth : S.form μ lam B C = 0 := by
    have h := hu.2 _ _ _ hw
    rw [harea, mul_zero] at h
    exact h
  have hB : ∀ i j, MemLp (fun x => B x i j) 2 (volume.restrict (cell S.b)) := by
    intro i j
    simp only [B, Matrix.add_apply]
    exact (memLp_const (L i j)).add (hu.1.h1.l2_G i j)
  have hC : ∀ i j, MemLp (fun x => C x i j) 2 (volume.restrict (cell S.b)) :=
    hw.h1.l2_G
  have hdiff : ∀ x, C x = A x - B x := by
    intro x
    simp only [A, B, C, add_sub_add_left_eq_sub]
  have he := weighted_energy_split (volume.restrict (cell S.b))
    (fun x => 2 * S.visc μ lam x) A B C hdiff
    (visc_integrable S μ lam hB hB) (visc_integrable S μ lam hC hC)
    (visc_integrable S μ lam hB hC)
  have hsplit : S.diss μ lam A = S.diss μ lam B + S.diss μ lam C := by
    unfold DropCell.diss DropCell.form at *
    rw [he]
    linear_combination 2 * horth
  refine ⟨hsplit, ?_⟩
  change S.diss μ lam B ≤ S.diss μ lam A
  rw [hsplit]
  exact le_add_of_nonneg_right (diss_nonneg S hμ hl C)
/-! ## Flat layers -/
private lemma layer_integrable (μ φ lam gd Ly a b : ℝ) :
    IntervalIntegrable (layerSlope μ φ lam gd Ly) volume a b := by
  have hmeas : MeasurableSet {y : ℝ | Int.fract (y / Ly) < φ} := by
    apply measurableSet_lt _ measurable_const
    unfold Int.fract
    fun_prop
  have h₁ : IntervalIntegrable
      (fun _ : ℝ => muReuss μ φ lam * gd / (lam * μ)) volume a b :=
    intervalIntegrable_const
  have h₂ : IntervalIntegrable
      (fun _ : ℝ => muReuss μ φ lam * gd / μ) volume a b :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff] at h₁ h₂ ⊢
  unfold IntegrableOn at h₁ h₂ ⊢
  apply ((h₁.indicator hmeas).add (h₂.indicator hmeas.compl)).congr
  filter_upwards with x
  by_cases hx : Int.fract (x / Ly) < φ <;>
    simp [Set.indicator, layerSlope, hx]
private lemma layer_period {Ly : ℝ} (hLy : 0 < Ly) (μ φ lam gd y : ℝ) :
    layerSlope μ φ lam gd Ly (y + Ly) = layerSlope μ φ lam gd Ly y := by
  have he : Int.fract ((y + Ly) / Ly) = Int.fract (y / Ly) := by
    rw [add_div, div_self hLy.ne']
    unfold Int.fract
    rw [Int.floor_add_one]
    push_cast
    ring
  simp only [layerSlope, he]
private lemma layer_fract {Ly s : ℝ} (hLy : 0 < Ly) (hs : 0 ≤ s) (hs' : s < Ly) :
    Int.fract (s / Ly) = s / Ly := by
  have hfloor : ⌊s / Ly⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hs hLy.le, (div_lt_one hLy).mpr hs'⟩
  simp [Int.fract, hfloor]
private lemma interval_integral_const_Ioo {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, f x = c) :
    (∫ x in a..b, f x) = (b - a) * c := by
  have hne : ∀ᵐ x : ℝ, x ≠ b := by
    simp [ae_iff]
  calc
    _ = ∫ _ in a..b, c := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne]
        with x hx hxb
      exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    _ = (b - a) * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
private lemma reuss_formula {μ φ lam : ℝ} (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam) :
    muReuss μ φ lam = μ * lam / (lam * (1 - φ) + φ) := by
  have hp : 0 < 1 - φ := sub_pos.mpr h1
  have hd : 0 < lam * (1 - φ) + φ := by positivity
  have hd' : 0 < 1 - φ + φ / lam := by positivity
  rw [muReuss, if_neg hl.ne']
  apply (div_eq_div_iff hd'.ne' hd.ne').mpr
  field_simp
  <;> ring
private lemma layer_mean {μ φ lam gd Ly : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) (hLy : 0 < Ly) :
    (∫ x in (0 : ℝ)..Ly, layerSlope μ φ lam gd Ly x) = gd * Ly := by
  have hm : 0 < φ * Ly := mul_pos h0 hLy
  have hm' : φ * Ly < Ly := by nlinarith
  have hleft : (∫ x in (0 : ℝ)..φ * Ly, layerSlope μ φ lam gd Ly x) =
      (φ * Ly - 0) * (muReuss μ φ lam * gd / (lam * μ)) := by
    apply interval_integral_const_Ioo hm.le
    intro x hx
    rw [layerSlope, layer_fract hLy hx.1.le (hx.2.trans hm')]
    exact if_pos ((div_lt_iff₀ hLy).mpr hx.2)
  have hright : (∫ x in φ * Ly..Ly, layerSlope μ φ lam gd Ly x) =
      (Ly - φ * Ly) * (muReuss μ φ lam * gd / μ) := by
    apply interval_integral_const_Ioo hm'.le
    intro x hx
    rw [layerSlope, layer_fract hLy (hm.trans hx.1).le hx.2]
    exact if_neg (not_lt.mpr ((le_div_iff₀ hLy).mpr hx.1.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (layer_integrable μ φ lam gd Ly 0 (φ * Ly))
    (layer_integrable μ φ lam gd Ly (φ * Ly) Ly), hleft, hright,
    reuss_formula h0 h1 hl]
  have hp : 0 < 1 - φ := sub_pos.mpr h1
  have hd : 0 < lam * (1 - φ) + φ := by positivity
  field_simp
  <;> ring
private lemma layer_stress {μ lam : ℝ} (hμ : 0 < μ) (hl : 0 < lam)
    (φ gd Ly y : ℝ) :
    (if Int.fract (y / Ly) < φ then lam * μ else μ) * layerSlope μ φ lam gd Ly y =
      muReuss μ φ lam * gd := by
  unfold layerSlope
  split <;> field_simp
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
  have hm := layer_mean (gd := gd) hμ h0 h1 hl hLy
  have hs := layer_stress hμ hl φ gd Ly
  refine ⟨?_, hs, ?_⟩
  · intro y
    have hp : (∫ s in (0 : ℝ)..y, layerSlope μ φ lam gd Ly (s + Ly)) =
        ∫ s in (0 : ℝ)..y, layerSlope μ φ lam gd Ly s := by
      simp only [layer_period hLy]
    rw [intervalIntegral.integral_comp_add_right, zero_add] at hp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (layer_integrable μ φ lam gd Ly 0 Ly)
      (layer_integrable μ φ lam gd Ly Ly (y + Ly)), hm, hp]
    ring
  · have he : (fun y => (if Int.fract (y / Ly) < φ then lam * μ else μ) *
        layerSlope μ φ lam gd Ly y ^ 2) =
        fun y => (muReuss μ φ lam * gd) * layerSlope μ φ lam gd Ly y := by
      funext y
      rw [sq, ← mul_assoc, hs]
    rw [he, intervalIntegral.integral_const_mul, hm]
    field_simp
    <;> ring
private lemma viscosity_fraction (m x d : ℝ) (hd : 0 < d) :
    m * (1 + x / d) = m * (d + x) / d := by
  field_simp
  <;> ring
private lemma oldroyd_den_pos {φ lam : ℝ} (h1 : φ < 1) (hl : 0 < lam) :
    0 < 10 * (lam + 1) - 2 * (5 * lam + 2) * φ := by
  have hp := sub_pos.mpr h1
  have h : 0 < 6 + 2 * (5 * lam + 2) * (1 - φ) := by positivity
  convert h using 1 <;> ring
private lemma reuss_lt_oldroyd {μ φ lam : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) :
    muReuss μ φ lam < muOldroyd μ φ lam := by
  have hp := sub_pos.mpr h1
  have hr : 0 < lam * (1 - φ) + φ := by positivity
  have hd := oldroyd_den_pos h1 hl
  rw [reuss_formula h0 h1 hl, muOldroyd, viscosity_fraction _ _ _ hd,
    div_lt_div_iff₀ hr hd]
  have h : 0 < μ * φ *
      (10 + 10 * lam + 15 * lam ^ 2 * (1 - φ) + (9 * lam + 6) * φ) := by
    positivity
  rw [← sub_pos]
  convert h using 1 <;> ring
private lemma reuss_lt_HSm {μ φ lam : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) (hne : lam ≠ 1) :
    muReuss μ φ lam < muHSm μ φ lam := by
  have hp := sub_pos.mpr h1
  have hr : 0 < lam * (1 - φ) + φ := by positivity
  rw [reuss_formula h0 h1 hl, muHSm]
  split
  · rename_i h
    have hx : 0 < lam - 1 := sub_pos.mpr (lt_of_le_of_ne h (Ne.symm hne))
    have hd : 0 < 5 + 2 * (lam - 1) * (1 - φ) := by positivity
    rw [viscosity_fraction _ _ _ hd, div_lt_div_iff₀ hr hd]
    have hpos : 0 < 3 * μ * φ * (1 - φ) * (lam - 1) ^ 2 := by positivity
    rw [← sub_pos]
    convert hpos using 1 <;> ring
  · rename_i h
    have hx : 0 < 1 - lam := sub_pos.mpr (lt_of_not_ge h)
    have hd : 0 < 5 * lam + 2 * (1 - lam) * φ := by positivity
    rw [viscosity_fraction _ _ _ hd, div_lt_div_iff₀ hr hd]
    have hpos : 0 < 3 * lam * μ * φ * (1 - φ) * (1 - lam) ^ 2 := by positivity
    rw [← sub_pos]
    convert hpos using 1 <;> ring
private lemma reuss_lt_matrix {μ φ lam : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) (hlt : lam < 1) :
    muReuss μ φ lam < μ := by
  have hp := sub_pos.mpr h1
  have hr : 0 < lam * (1 - φ) + φ := by positivity
  rw [reuss_formula h0 h1 hl, div_lt_iff₀ hr]
  have hpos : 0 < μ * φ * (1 - lam) :=
    mul_pos (mul_pos hμ h0) (sub_pos.mpr hlt)
  rw [← sub_pos]
  convert hpos using 1 <;> ring
private lemma oldroyd_HSm {μ φ lam : ℝ} (h1 : φ < 1) (hl : 0 < lam) :
    muOldroyd μ φ lam = muHSm μ φ (25 / 6 * lam + 8 / 3) := by
  have hp := sub_pos.mpr h1
  have ht : 1 < 25 / 6 * lam + 8 / 3 := by linarith
  have hx := sub_pos.mpr ht
  have hd := oldroyd_den_pos h1 hl
  have hd' : 0 < 5 + 2 * (25 / 6 * lam + 8 / 3 - 1) * (1 - φ) := by positivity
  rw [muOldroyd, muHSm, if_pos ht.le]
  congr 2
  apply (div_eq_div_iff hd.ne' hd'.ne').mpr
  ring
private lemma beta_sq {μ φ lam : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) :
    betaC μ φ lam ^ 2 = 2 * (muVoigt μ φ lam - muReuss μ φ lam) := by
  have hp := sub_pos.mpr h1
  have hd : 0 < lam * (1 - φ) + φ := by positivity
  have hs : 0 ≤ 2 * μ * φ * (1 - φ) / (lam * (1 - φ) + φ) := by positivity
  rw [betaC, mul_pow, sq_abs, Real.sq_sqrt hs, muVoigt, reuss_formula h0 h1 hl]
  field_simp
  <;> ring
private lemma beta_zero {μ φ : ℝ} (h0 : 0 < φ) :
    betaC μ φ 0 = Real.sqrt (2 * μ * (1 - φ)) := by
  have he : 2 * μ * φ * (1 - φ) / φ = 2 * μ * (1 - φ) := by
    field_simp
  simp [betaC, he]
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
  refine ⟨reuss_lt_oldroyd hμ h0 h1 hl, reuss_lt_HSm hμ h0 h1 hl,
    reuss_lt_matrix hμ h0 h1 hl, oldroyd_HSm h1 hl, ?_, ?_,
    beta_sq hμ h0 h1 hl, ?_, beta_zero h0⟩
  · simp [muHSm]
  · norm_num [muHSm]
  · simp [betaC]
/-- The two limits of the constant do not commute: first `lam → 0`, then `φ → 0` gives `√(2μ₀)`, the
other order gives `0`. -/
theorem thm3_ii_beta_limits {μ : ℝ} (hμ : 0 < μ) :
    (∀ φ ∈ Ioo (0 : ℝ) 1, Tendsto (fun lam => betaC μ φ lam) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * μ * (1 - φ))))) ∧
    Tendsto (fun φ => Real.sqrt (2 * μ * (1 - φ))) (𝓝[>] 0) (𝓝 (Real.sqrt (2 * μ))) ∧
    ∀ lam > 0, Tendsto (fun φ => betaC μ φ lam) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    have h0 : 0 < φ := hφ.1
    have hc : ContinuousAt (fun lam => betaC μ φ lam) (0 : ℝ) := by
      unfold betaC
      fun_prop (disch := simp [h0.ne'])
    have ht : Tendsto (fun lam => betaC μ φ lam) (𝓝[>] 0) (𝓝 (betaC μ φ 0)) :=
      hc.continuousWithinAt
    rwa [beta_zero h0] at ht
  · have hc : Continuous (fun φ : ℝ => Real.sqrt (2 * μ * (1 - φ))) := by
      fun_prop
    have ht : Tendsto (fun φ : ℝ => Real.sqrt (2 * μ * (1 - φ)))
        (𝓝[>] 0) (𝓝 (Real.sqrt (2 * μ * (1 - 0)))) :=
      hc.continuousAt.continuousWithinAt
    simpa using ht
  · intro lam hl
    have hc : ContinuousAt (fun φ => betaC μ φ lam) (0 : ℝ) := by
      unfold betaC
      fun_prop (disch := simp [hl.ne'])
    have ht : Tendsto (fun φ => betaC μ φ lam) (𝓝[>] 0) (𝓝 (betaC μ 0 lam)) :=
      hc.continuousWithinAt
    simpa [betaC] using ht
end SuspensionViscosity