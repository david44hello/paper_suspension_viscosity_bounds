-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Theorem 2 (i): the explicit stress field in the gap between two spheres
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {g : Gap} (q : g.Profile)

private lemma axis_inner (g : Gap) : ⟪g.n, g.n⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, g.n_unit, one_pow]

private lemma rad_inner (g : Gap) (x : E3) : ⟪g.rad x, g.n⟫ = 0 := by
  rw [Gap.rad, inner_sub_left, real_inner_smul_left, axis_inner, mul_one]
  exact sub_self _

private lemma inner_rad (g : Gap) (x : E3) : ⟪g.n, g.rad x⟫ = 0 := by
  rw [real_inner_comm, rad_inner]

private lemma coord_inner (u v : E3) : (∑ i, u i * v i) = ⟪u, v⟫ := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change u i * v i = v i * u i
  exact mul_comm _ _

private lemma act_add (A B : M3) (u : E3) :
    mulV (A + B) u = mulV A u + mulV B u := by
  ext i
  change (∑ j, (A i j + B i j) * u j) =
    (∑ j, A i j * u j) + ∑ j, B i j * u j
  simp only [add_mul, Finset.sum_add_distrib]

private lemma act_sub (A B : M3) (u : E3) :
    mulV (A - B) u = mulV A u - mulV B u := by
  ext i
  change (∑ j, (A i j - B i j) * u j) =
    (∑ j, A i j * u j) - ∑ j, B i j * u j
  simp only [sub_mul, Finset.sum_sub_distrib]

private lemma act_smul (a : ℝ) (A : M3) (u : E3) :
    mulV (a • A) u = a • mulV A u := by
  ext i
  change (∑ j, a * A i j * u j) = a * ∑ j, A i j * u j
  simp only [mul_assoc, Finset.mul_sum]

private lemma act_one (u : E3) : mulV (1 : M3) u = u := by
  ext i
  change (∑ j, (1 : M3) i j * u j) = u i
  simp [Matrix.one_apply, ite_mul]

private lemma act_outer (u v w : E3) :
    mulV (outer u v) w = ⟪v, w⟫ • u := by
  rw [← coord_inner]
  ext i
  change (∑ j, u i * v j * w j) = (∑ j, v j * w j) * u i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma stress_action (x w : E3) :
    mulV (q.stress x) w =
      (-q.P (g.r x)) • (w - ⟪g.n, w⟫ • g.n) +
      (q.zeta x * (q.dP (g.r x) / g.r x)) •
        (⟪g.n, w⟫ • g.rad x + ⟪g.rad x, w⟫ • g.n) +
      q.szz x • (⟪g.n, w⟫ • g.n) := by
  simp only [Gap.Profile.stress, act_add, act_sub, act_smul, act_one, act_outer]

private lemma stress_symm (x : E3) : (q.stress x)ᵀ = q.stress x := by
  ext i j
  simp only [Matrix.transpose_apply, Gap.Profile.stress, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, outer, Matrix.of_apply,
    Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [if_neg h, if_neg (Ne.symm h)]
    ring

private lemma trace_outer (u v : E3) : (outer u v).trace = ⟪u, v⟫ := by
  exact coord_inner u v

private lemma trace_identity : (1 : M3).trace = (3 : ℝ) := by
  norm_num [Matrix.trace, Fin.sum_univ_three]

private lemma frob_flip (A B : M3) : frob A B = frob B A := by
  simp [frob, mul_comm]

private lemma frob_add_left (A B C : M3) :
    frob (A + B) C = frob A C + frob B C := by
  simp only [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frob_add_right (A B C : M3) :
    frob A (B + C) = frob A B + frob A C := by
  rw [frob_flip, frob_add_left, frob_flip B, frob_flip C]

private lemma frob_smul_left (a : ℝ) (A B : M3) :
    frob (a • A) B = a * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma frob_smul_right (a : ℝ) (A B : M3) :
    frob A (a • B) = a * frob A B := by
  rw [frob_flip, frob_smul_left, frob_flip B]

private lemma frob_one_left (A : M3) : frob 1 A = A.trace := by
  simp [frob, Matrix.trace, Matrix.one_apply, ite_mul]

private lemma frob_one_right (A : M3) : frob A 1 = A.trace := by
  rw [frob_flip, frob_one_left]

private lemma frob_outer (u v w t : E3) :
    frob (outer u v) (outer w t) = ⟪u, w⟫ * ⟪v, t⟫ := by
  rw [← coord_inner, ← coord_inner, frob, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [outer, Matrix.of_apply]
  ring

private lemma dev_energy (u v : E3) (a b c : ℝ)
    (huv : ⟪u, v⟫ = 0) (hv : ⟪v, v⟫ = 1) :
    frob
      (devPart (a • (1 : M3) + b • (outer u v + outer v u) + c • outer v v))
      (devPart (a • (1 : M3) + b • (outer u v + outer v u) + c • outer v v)) =
    2 * b ^ 2 * ‖u‖ ^ 2 + 2 / 3 * c ^ 2 := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have ht :
      (a • (1 : M3) + b • (outer u v + outer v u) + c • outer v v).trace =
        3 * a + c := by
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_identity,
      trace_outer, huv, hvu, hv]
    ring
  have hd :
      devPart (a • (1 : M3) + b • (outer u v + outer v u) + c • outer v v) =
        b • (outer u v + outer v u) + c • outer v v + (-(c / 3)) • (1 : M3) := by
    rw [devPart, ht]
    module
  rw [hd]
  simp only [frob_add_left, frob_add_right, frob_smul_left, frob_smul_right,
    frob_outer, frob_one_left, frob_one_right, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, trace_identity, trace_outer, huv, hvu, hv,
    real_inner_self_eq_norm_sq]
  ring

private lemma stress_energy (x : E3) :
    frob (devPart (q.stress x)) (devPart (q.stress x)) =
      2 * q.zeta x ^ 2 * q.dP (g.r x) ^ 2 +
        1 / 6 * (q.zeta x ^ 2 * q.lap (g.r x) -
          2 * q.zeta x * q.dzm (g.r x) * q.dP (g.r x)) ^ 2 := by
  have he :
      q.stress x =
        (-q.P (g.r x)) • (1 : M3) +
        (q.zeta x * (q.dP (g.r x) / g.r x)) •
          (outer (g.rad x) g.n + outer g.n (g.rad x)) +
        (q.szz x + q.P (g.r x)) • outer g.n g.n := by
    unfold Gap.Profile.stress
    module
  rw [he, dev_energy (g.rad x) g.n _ _ _ (rad_inner g x) (axis_inner g)]
  rw [← show g.r x = ‖g.rad x‖ from rfl, Gap.Profile.szz]
  by_cases h : g.r x = 0
  · simp only [h, q.dP_zero, div_zero]
    ring
  · field_simp
    <;> ring

private lemma z_cont (g : Gap) : Continuous g.z := by
  unfold Gap.z
  fun_prop

private lemma rad_cont (g : Gap) : Continuous g.rad := by
  unfold Gap.rad Gap.z
  fun_prop

private lemma r_cont (g : Gap) : Continuous g.r :=
  (rad_cont g).norm

private lemma lens_open (g : Gap) : IsOpen g.lens := by
  have hi : Continuous (fun x => -g.zi (g.r x)) := by
    have hr := r_cont g
    unfold Gap.zi
    fun_prop
  have hj : Continuous (fun x => g.zj (g.r x)) := by
    have hr := r_cont g
    unfold Gap.zj
    fun_prop
  exact (isOpen_lt (r_cont g) continuous_const).inter
    ((isOpen_lt hi (z_cont g)).inter (isOpen_lt (z_cont g) hj))

def stressBox (g : Gap) : Set E3 :=
  Metric.closedBall g.p (g.R + (g.h + g.ai + g.aj)) ∩ {x | g.r x ≤ g.R}

theorem stressBox_compact (g : Gap) : IsCompact (stressBox g) :=
  (isCompact_closedBall g.p _).inter_right (isClosed_le (r_cont g) continuous_const)

theorem mem_stressBox {x : E3} (hr : g.r x ≤ g.R)
    (hz : |g.z x| ≤ g.h + g.ai + g.aj) : x ∈ stressBox g := by
  refine ⟨?_, hr⟩
  have he : g.rad x + g.z x • g.n = x - g.p := by
    rw [Gap.rad, sub_add_cancel]
  rw [Metric.mem_closedBall, dist_eq_norm, ← he]
  refine (norm_add_le _ _).trans (add_le_add hr ?_)
  rw [norm_smul, Real.norm_eq_abs, g.n_unit, mul_one]
  exact hz

private lemma lens_in_box (g : Gap) : g.lens ⊆ stressBox g := by
  intro x hx
  obtain ⟨hr, hlo, hhi⟩ := hx
  apply mem_stressBox hr.le
  rw [abs_le]
  unfold Gap.zi at hlo
  unfold Gap.zj at hhi
  constructor
  · linarith [g.h_pos, g.aj_pos, Real.sqrt_nonneg (g.ai ^ 2 - g.r x ^ 2)]
  · linarith [g.h_pos, g.ai_pos, Real.sqrt_nonneg (g.aj ^ 2 - g.r x ^ 2)]

private lemma lift_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 g.R)) :
    ContinuousOn (fun x => f (g.r x)) (stressBox g) := by
  exact hf.comp (r_cont g).continuousOn (fun x hx => ⟨norm_nonneg _, hx.2⟩)

private lemma pressure_cont : ContinuousOn q.P (Icc 0 g.R) :=
  fun s hs => (q.hP s hs).continuousWithinAt

private lemma dpressure_cont : ContinuousOn q.dP (Icc 0 g.R) :=
  fun s hs => (q.hdP s hs).continuousWithinAt

private def radialRatio (s : ℝ) : ℝ :=
  if s = 0 then q.ddP 0 else q.dP s / s

private lemma ratio_cont : ContinuousOn (radialRatio q) (Icc 0 g.R) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    have ht : Tendsto (slope q.dP 0) (𝓝[Icc 0 g.R \ {0}] 0) (𝓝 (q.ddP 0)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (q.hdP 0 hs)
    change Tendsto (radialRatio q) (𝓝[Icc 0 g.R] 0) (𝓝 (radialRatio q 0))
    rw [show radialRatio q 0 = q.ddP 0 by simp [radialRatio]]
    apply tendsto_def.mpr
    intro U hU
    have hu : ∀ᶠ y in 𝓝[Icc 0 g.R \ {0}] (0 : ℝ), slope q.dP 0 y ∈ U :=
      ht.eventually (show ∀ᶠ y in 𝓝 (q.ddP 0), y ∈ U from hU)
    rw [eventually_nhdsWithin_iff] at hu
    change ∀ᶠ y in 𝓝[Icc 0 g.R] (0 : ℝ), radialRatio q y ∈ U
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hu] with y hy hy'
    by_cases hy0 : y = 0
    · subst y
      simp only [radialRatio, if_true]
      exact mem_of_mem_nhds hU
    · have hmem := hy ⟨hy', hy0⟩
      simpa [radialRatio, hy0, slope_def_field, q.dP_zero] using hmem
  · have hd := (q.hdP s hs).continuousWithinAt.div continuousWithinAt_id h
    change Tendsto (radialRatio q) (𝓝[Icc 0 g.R] s) (𝓝 (radialRatio q s))
    rw [show radialRatio q s = q.dP s / s by simp [radialRatio, h]]
    apply hd.tendsto.congr'
    have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
    have he : ∀ᶠ y in 𝓝[Icc 0 g.R] s, 0 < y :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)
    filter_upwards [he] with y hy
    simp [radialRatio, hy.ne']

private lemma lap_cont : ContinuousOn q.lap (Icc 0 g.R) := by
  have he : q.lap = fun s => q.ddP s + radialRatio q s := by
    funext s
    by_cases h : s = 0
    · subst s
      simp [Gap.Profile.lap, radialRatio, two_mul]
    · simp [Gap.Profile.lap, radialRatio, h]
  rw [he]
  exact q.cont.add (ratio_cont q)

private lemma zeta_cont : ContinuousOn q.zeta (stressBox g) := by
  have hm : ContinuousOn q.zm (Icc 0 g.R) :=
    fun s hs => (q.hzm s hs).continuousWithinAt
  exact (z_cont g).continuousOn.sub (lift_cont hm)

private lemma szz_cont : ContinuousOn q.szz (stressBox g) := by
  have hp := lift_cont (pressure_cont q)
  have hd := lift_cont (dpressure_cont q)
  have hz := zeta_cont q
  have hl := lift_cont (lap_cont q)
  have hm := lift_cont q.cont_dzm
  exact (hp.neg.sub (((hz.pow 2).div_const 2).mul hl)).add ((hz.mul hm).mul hd)

theorem stress_continuousOn (i j : Fin 3) :
    ContinuousOn (fun x => q.stress x i j) (stressBox g) := by
  have hp := lift_cont (pressure_cont q)
  have hz := zeta_cont q
  have hd := lift_cont (ratio_cont q)
  have hr : ∀ k : Fin 3, ContinuousOn (fun x => g.rad x k) (stressBox g) := by
    intro k
    exact ((show E3 →L[ℝ] ℝ from EuclideanSpace.proj k).continuous.comp
      (rad_cont g)).continuousOn
  have hm : ContinuousOn (fun x =>
      q.zeta x * (q.dP (g.r x) / g.r x) *
        (g.rad x i * g.n j + g.n i * g.rad x j)) (stressBox g) := by
    have hc : ContinuousOn (fun x =>
        q.zeta x * radialRatio q (g.r x) *
          (g.rad x i * g.n j + g.n i * g.rad x j)) (stressBox g) :=
      (hz.mul hd).mul (((hr i).mul continuousOn_const).add
        (continuousOn_const.mul (hr j)))
    apply hc.congr
    intro x _
    by_cases h : g.r x = 0
    · have hrad : g.rad x = 0 := norm_eq_zero.mp h
      simp [hrad]
    · simp [radialRatio, h]
  simp only [Gap.Profile.stress, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, outer, Matrix.of_apply]
  exact ((hp.neg.mul continuousOn_const).add hm).add
    ((szz_cont q).mul continuousOn_const)

private lemma stress_bound :
    ∃ C : ℝ, ∀ x ∈ stressBox g, ∀ i j, |q.stress x i j| ≤ C := by
  have hb : ∀ i j, ∃ c : ℝ, ∀ x ∈ stressBox g, ‖q.stress x i j‖ ≤ c := by
    intro i j
    exact (stressBox_compact g).exists_bound_of_continuousOn (stress_continuousOn q i j)
  choose c hc using hb
  refine ⟨∑ i, ∑ j, |c i j|, ?_⟩
  intro x hx i j
  calc
    |q.stress x i j| = ‖q.stress x i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ c i j := hc i j x hx
    _ ≤ |c i j| := le_abs_self _
    _ ≤ ∑ k, |c i k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (c i k)) (Finset.mem_univ j)
    _ ≤ ∑ k, ∑ l, |c k l| :=
      Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg (c k l))
        (Finset.mem_univ i)

private lemma energy_cont :
    ContinuousOn (fun x => frob (devPart (q.stress x)) (devPart (q.stress x)))
      (stressBox g) := by
  simp only [stress_energy]
  have hz := zeta_cont q
  have hd := lift_cont (dpressure_cont q)
  have hl := lift_cont (lap_cont q)
  have hm := lift_cont q.cont_dzm
  exact ((continuousOn_const.mul (hz.pow 2)).mul (hd.pow 2)).add
    (continuousOn_const.mul
      ((((hz.pow 2).mul hl).sub
        (((continuousOn_const.mul hz).mul hm).mul hd)).pow 2))

private lemma interior_deriv {f : ℝ → ℝ} {s a : ℝ}
    (hs : s ∈ Ioo 0 g.R) (hd : HasDerivWithinAt f a (Icc 0 g.R) s) :
    HasDerivAt f a s :=
  hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

private lemma exists_dpressure_ne :
    ∃ s ∈ Ioo 0 g.R, q.dP s ≠ 0 := by
  by_contra h
  have hpzero : ∀ s ∈ Icc 0 g.R, q.P s = 0 := by
    intro s hs
    rcases hs.2.eq_or_lt with he | hlt
    · rw [he, q.P_R]
    have hc : ContinuousOn q.P (Icc s g.R) :=
      (pressure_cont q).mono (fun _ hx => ⟨hs.1.trans hx.1, hx.2⟩)
    have hd : ∀ t ∈ Ioo s g.R, HasDerivAt q.P (q.dP t) t := by
      intro t ht
      have ht' : t ∈ Ioo 0 g.R := ⟨hs.1.trans_lt ht.1, ht.2⟩
      exact interior_deriv ht' (q.hP t ⟨ht'.1.le, ht'.2.le⟩)
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope q.P q.dP hlt hc hd
    have hz : q.dP t = 0 := by
      by_contra hn
      exact h ⟨t, ⟨hs.1.trans_lt ht.1, ht.2⟩, hn⟩
    have he' : (q.P g.R - q.P s) / (g.R - s) = 0 := by
      simpa only [slope_def_field] using he.symm.trans hz
    have hn := (div_eq_zero_iff.mp he').resolve_right (sub_ne_zero.mpr hlt.ne')
    simpa [q.P_R] using hn
  have he :
      (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * q.P s) =
        ∫ _s in (0 : ℝ)..g.R, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le g.R_pos.le]
    intro s hs
    simp [hpzero s hs]
  have hf := q.force_pos
  rw [he] at hf
  simp at hf

private lemma exists_perp (g : Gap) :
    ∃ w : E3, w ≠ 0 ∧ ⟪w, g.n⟫ = 0 := by
  by_cases h : g.n 0 = 0
  · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], ?_, ?_⟩
    · intro he
      have hh := congrArg (fun u : E3 => u 0) he
      change (1 : ℝ) = 0 at hh
      exact one_ne_zero hh
    · rw [← coord_inner, Fin.sum_univ_three]
      change 1 * g.n 0 + 0 * g.n 1 + 0 * g.n 2 = 0
      simp [h]
  · refine ⟨WithLp.toLp 2 ![-g.n 1, g.n 0, 0], ?_, ?_⟩
    · intro he
      have hh := congrArg (fun u : E3 => u 1) he
      change g.n 0 = 0 at hh
      exact h hh
    · rw [← coord_inner, Fin.sum_univ_three]
      change -g.n 1 * g.n 0 + g.n 0 * g.n 1 + 0 * g.n 2 = 0
      ring

private lemma exists_cyl_point (g : Gap) (s t : ℝ) (hs : 0 < s) :
    ∃ x : E3, g.r x = s ∧ g.z x = t := by
  obtain ⟨w, hw, horth⟩ := exists_perp g
  let u := (s / ‖w‖) • w
  have hw' := norm_pos_iff.mpr hw
  have hu : ‖u‖ = s := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hw'),
      div_mul_cancel₀ _ hw'.ne']
  have huo : ⟪u, g.n⟫ = 0 := by
    unfold u
    rw [real_inner_smul_left, horth, mul_zero]
  let x := u + t • g.n + g.p
  have hz : g.z x = t := by
    unfold x Gap.z
    rw [add_sub_cancel_right, inner_add_left, huo, real_inner_smul_left,
      axis_inner, mul_one, zero_add]
  refine ⟨x, ?_, hz⟩
  rw [Gap.r, Gap.rad, hz]
  unfold x
  rw [add_sub_cancel_right, add_sub_cancel_right, hu]

private lemma exists_energy_pos :
    ∃ x ∈ g.lens, 0 < frob (devPart (q.stress x)) (devPart (q.stress x)) := by
  obtain ⟨s, hs, hd⟩ := exists_dpressure_ne q
  have hins := q.inside s ⟨hs.1.le, hs.2.le⟩
  let t := (q.zm s + g.zj s) / 2
  have ht : q.zm s < t := by
    unfold t
    linarith [hins.2]
  have ht' : t < g.zj s := by
    unfold t
    linarith [hins.2]
  obtain ⟨x, hr, hz⟩ := exists_cyl_point g s t hs.1
  have hx : x ∈ g.lens := by
    change g.r x < g.R ∧ -g.zi (g.r x) < g.z x ∧ g.z x < g.zj (g.r x)
    rw [hr, hz]
    exact ⟨hs.2, hins.1.trans ht, ht'⟩
  have hζ : 0 < q.zeta x := by
    rw [Gap.Profile.zeta, hz, hr]
    exact sub_pos.mpr ht
  refine ⟨x, hx, ?_⟩
  rw [stress_energy q, hr]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hζ)) (sq_pos_of_ne_zero hd))
    (mul_nonneg (by norm_num) (sq_nonneg _))

private lemma integral_pos_on_lens {f : E3 → ℝ}
    (hc : ContinuousOn f (stressBox g)) (hn : ∀ x, 0 ≤ f x)
    (hp : ∃ x ∈ g.lens, 0 < f x) :
    0 < ∫ x in g.lens, f x := by
  have hi : IntegrableOn f g.lens :=
    (hc.integrableOn_compact (stressBox_compact g)).mono_set (lens_in_box g)
  rw [integral_pos_iff_support_of_nonneg hn hi]
  obtain ⟨x, hx, hfx⟩ := hp
  have hl := (lens_open g).mem_nhds hx
  have hcx : ContinuousAt f x :=
    hc.continuousAt (mem_of_superset hl (lens_in_box g))
  have hm : g.lens ∩ {y | 0 < f y} ∈ 𝓝 x :=
    inter_mem hl (hcx (Ioi_mem_nhds hfx))
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp hm
  have hbl : Metric.ball x ε ⊆ g.lens := fun y hy => (hb hy).1
  have hbs : Metric.ball x ε ⊆ Function.support f :=
    fun y hy => (hb hy).2.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hbs)
  rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hbl]
  exact Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self he⟩

private lemma bulk_energy_pos :
    0 < ∫ x in g.lens, frob (devPart (q.stress x)) (devPart (q.stress x)) := by
  apply integral_pos_on_lens (energy_cont q) _ (exists_energy_pos q)
  intro x
  rw [stress_energy q]
  positivity

private lemma sphere_indicator_nonneg (c : E3) (a : ℝ) (S : Set E3)
    (f : E3 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ sphereInt c a (S.indicator f) := by
  unfold sphereInt
  refine mul_nonneg (sq_nonneg _) (integral_nonneg ?_)
  intro w
  change (0 : ℝ) ≤ S.indicator f (c + a • (w : E3))
  by_cases h : c + a • (w : E3) ∈ S
  · rw [Set.indicator_of_mem h]
    exact hf _
  · rw [Set.indicator_of_notMem h]

private lemma compliance_pos (μ bi bj : ℝ)
    (hμ : 0 < μ) (hi : 0 ≤ bi) (hj : 0 ≤ bj) :
    0 < q.compliance μ bi bj := by
  unfold Gap.Profile.compliance
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_ ?_) ?_
  · exact mul_pos (div_pos one_pos (mul_pos (by norm_num) hμ)) (bulk_energy_pos q)
  · refine mul_nonneg (div_nonneg hi hμ.le) ?_
    exact sphere_indicator_nonneg _ _ _ _ (fun _ => sq_nonneg _)
  · refine mul_nonneg (div_nonneg hj hμ.le) ?_
    exact sphere_indicator_nonneg _ _ _ _ (fun _ => sq_nonneg _)

/-- The field is symmetric, bounded and square integrable on the lens, and its compliance is finite
and positive for all slip lengths. -/
theorem thm2_i_regular :
    (∀ x, (q.stress x)ᵀ = q.stress x) ∧
    (∃ C, ∀ x, g.r x ≤ g.R → |g.z x| ≤ g.h + g.ai + g.aj → ∀ i j, |q.stress x i j| ≤ C) ∧
    MeasurableSet g.lens ∧ volume g.lens < ⊤ ∧
    (∀ i j, MemLp (fun x => q.stress x i j) 2 (volume.restrict g.lens)) ∧
    ∀ μ bi bj, 0 < μ → 0 ≤ bi → 0 ≤ bj → 0 < q.compliance μ bi bj := by
  obtain ⟨C, hC⟩ := stress_bound q
  have hl := (lens_open g).measurableSet
  have hfin : volume g.lens < ⊤ :=
    lt_of_le_of_lt (measure_mono (lens_in_box g)) (stressBox_compact g).measure_lt_top
  refine ⟨stress_symm q, ⟨C, fun x hr hz => hC x (mem_stressBox hr hz)⟩,
    hl, hfin, ?_, compliance_pos q⟩
  intro i j
  letI : IsFiniteMeasure (volume.restrict g.lens) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hm : AEStronglyMeasurable (fun x => q.stress x i j) (volume.restrict g.lens) :=
    ((stress_continuousOn q i j).mono (lens_in_box g)).aestronglyMeasurable hl
  apply MemLp.of_bound hm C
  filter_upwards [ae_restrict_mem hl] with x hx
  rw [Real.norm_eq_abs]
  exact hC x (lens_in_box g hx) i j

private lemma norm_along (u v : E3) (hu : 0 < ‖u‖) (hv : ⟪v, v⟫ = 1) :
    HasDerivAt (fun t : ℝ => ‖u + t • v‖) (⟪u, v⟫ / ‖u‖) 0 := by
  have hvu : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  have he : (fun t : ℝ => ‖u + t • v‖) =
      fun t : ℝ => Real.sqrt (‖u‖ ^ 2 + 2 * ⟪u, v⟫ * t + t ^ 2) := by
    funext t
    rw [← Real.sqrt_sq (norm_nonneg (u + t • v))]
    congr 1
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hvu, hv]
    ring
  rw [he]
  have ht := hasDerivAt_id' (0 : ℝ)
  have hd : HasDerivAt
      (fun t : ℝ => ‖u‖ ^ 2 + 2 * ⟪u, v⟫ * t + t ^ 2)
      (2 * ⟪u, v⟫) 0 := by
    convert (((ht.const_mul (2 * ⟪u, v⟫)).const_add (‖u‖ ^ 2)).add
      (ht.pow 2)) using 1 <;> ring
  have hn : ‖u‖ ^ 2 + 2 * ⟪u, v⟫ * 0 + (0 : ℝ) ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 hu.ne'
  convert hd.sqrt hn using 1
  simp [Real.sqrt_sq hu.le]
  <;> field_simp
  <;> ring

private def sideCoeff (x : E3) : ℝ :=
  (-q.dzm (g.r x) * q.dP (g.r x) +
    q.zeta x * (q.ddP (g.r x) - q.dP (g.r x) / g.r x)) / g.r x ^ 2

private def sideDerivative (x v : E3) : E3 :=
  (-(q.dP (g.r x) / g.r x) * ⟪g.rad x, v⟫) • v +
    (sideCoeff q x * ⟪g.rad x, v⟫ ^ 2 +
      q.zeta x * (q.dP (g.r x) / g.r x)) • g.n

private def axisDerivative (x : E3) : E3 :=
  (q.dP (g.r x) / g.r x) • g.rad x +
    (-q.zeta x * q.lap (g.r x) + q.dzm (g.r x) * q.dP (g.r x)) • g.n

private lemma side_action (y v : E3) (hv : ⟪v, g.n⟫ = 0) :
    mulV (q.stress y) v =
      (-q.P (g.r y)) • v +
        (q.zeta y * (q.dP (g.r y) / g.r y) * ⟪g.rad y, v⟫) • g.n := by
  have hn : ⟪g.n, v⟫ = 0 := by rw [real_inner_comm, hv]
  rw [stress_action]
  simp only [hn, zero_smul, sub_zero, zero_add, smul_zero, add_zero, ← mul_smul]

private lemma axis_action (y : E3) :
    mulV (q.stress y) g.n =
      (q.zeta y * (q.dP (g.r y) / g.r y)) • g.rad y + q.szz y • g.n := by
  rw [stress_action]
  simp only [axis_inner, rad_inner, one_smul, sub_self, smul_zero, zero_add,
    zero_smul, add_zero]

private lemma side_hasDeriv {x v : E3} (hx : x ∈ g.lens) (h0 : 0 < g.r x)
    (hv : ⟪v, g.n⟫ = 0) (hvv : ⟪v, v⟫ = 1) :
    HasDerivAt (fun t : ℝ => mulV (q.stress (x + t • v)) v)
      (sideDerivative q x v) 0 := by
  let X : ℝ → E3 := fun t => x + t • v
  have hX : X 0 = x := by simp [X]
  have hz : ∀ t, g.z (X t) = g.z x := by
    intro t
    unfold X Gap.z
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, hv,
      mul_zero, add_zero]
  have hr : ∀ t, g.rad (X t) = g.rad x + t • v := by
    intro t
    rw [Gap.rad, hz, Gap.rad]
    unfold X
    abel
  have hdR : HasDerivAt (fun t => g.r (X t)) (⟪g.rad x, v⟫ / g.r x) 0 := by
    simp only [Gap.r, hr]
    exact norm_along (g.rad x) v h0 hvv
  have hdZ : HasDerivAt (fun t => g.z (X t)) 0 0 := by
    simp only [hz]
    exact hasDerivAt_const _ _
  have hdA : HasDerivAt (fun t => ⟪g.rad (X t), v⟫) 1 0 := by
    simp only [hr, inner_add_left, real_inner_smul_left, hvv, mul_one]
    exact (hasDerivAt_id' (0 : ℝ)).const_add _
  have hs : g.r x ∈ Ioo 0 g.R := ⟨h0, hx.1⟩
  have hsc : g.r x ∈ Icc 0 g.R := ⟨h0.le, hx.1.le⟩
  have hp : HasDerivAt q.P (q.dP (g.r x)) (g.r (X 0)) := by
    rw [hX]
    exact interior_deriv hs (q.hP _ hsc)
  have hdp : HasDerivAt q.dP (q.ddP (g.r x)) (g.r (X 0)) := by
    rw [hX]
    exact interior_deriv hs (q.hdP _ hsc)
  have hm : HasDerivAt q.zm (q.dzm (g.r x)) (g.r (X 0)) := by
    rw [hX]
    exact interior_deriv hs (q.hzm _ hsc)
  have hζ : HasDerivAt (fun t => q.zeta (X t))
      (0 - q.dzm (g.r x) * (⟪g.rad x, v⟫ / g.r x)) 0 :=
    hdZ.sub (hm.comp 0 hdR)
  have hne : g.r (X 0) ≠ 0 := by rw [hX]; exact h0.ne'
  have hratio := (hdp.comp 0 hdR).div hdR hne
  have hd := ((hp.comp 0 hdR).neg.smul_const v).add
    (((hζ.mul hratio).mul hdA).smul_const g.n)
  simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, hX] at hd
  change HasDerivAt (fun t => mulV (q.stress (X t)) v) (sideDerivative q x v) 0
  simp only [side_action q _ v hv]
  convert hd using 1 <;> try rfl
  unfold sideDerivative sideCoeff
  apply congrArg₂ (· + ·)
  · apply congrArg (fun a : ℝ => a • v)
    field_simp
    <;> ring
  · apply congrArg (fun a : ℝ => a • g.n)
    field_simp
    <;> ring

private lemma axis_hasDeriv (x : E3) :
    HasDerivAt (fun t : ℝ => mulV (q.stress (x + t • g.n)) g.n)
      (axisDerivative q x) 0 := by
  have hz : ∀ t : ℝ, g.z (x + t • g.n) = g.z x + t := by
    intro t
    unfold Gap.z
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, axis_inner, mul_one]
  have hrad : ∀ t : ℝ, g.rad (x + t • g.n) = g.rad x := by
    intro t
    rw [Gap.rad, hz, Gap.rad, add_smul]
    abel
  have hr : ∀ t : ℝ, g.r (x + t • g.n) = g.r x := by
    intro t
    rw [Gap.r, hrad, Gap.r]
  have hζ : ∀ t : ℝ, q.zeta (x + t • g.n) = q.zeta x + t := by
    intro t
    rw [Gap.Profile.zeta, hz, hr, Gap.Profile.zeta]
    ring
  have hdζ := (hasDerivAt_id' (0 : ℝ)).const_add (q.zeta x)
  have hzz :=
    ((hasDerivAt_const (0 : ℝ) (-q.P (g.r x))).sub
      (((hdζ.pow 2).div_const 2).mul_const (q.lap (g.r x)))).add
        ((hdζ.mul_const (q.dzm (g.r x))).mul_const (q.dP (g.r x)))
  have hd := ((hdζ.mul_const (q.dP (g.r x) / g.r x)).smul_const (g.rad x)).add
    (hzz.smul_const g.n)
  simp only [axis_action, Gap.Profile.szz, hζ, hr, hrad]
  convert hd using 1 <;> try rfl
  unfold axisDerivative
  norm_num
  <;> module

private lemma frame_decomposition (x : E3)
    (v : OrthonormalBasis (Fin 3) ℝ E3) (hv : v 2 = g.n) :
    ⟪g.rad x, v 0⟫ • v 0 + ⟪g.rad x, v 1⟫ • v 1 = g.rad x ∧
    ⟪g.rad x, v 0⟫ ^ 2 + ⟪g.rad x, v 1⟫ ^ 2 = g.r x ^ 2 := by
  have hrep : ∀ i, v.repr (g.rad x) i = ⟪g.rad x, v i⟫ := by
    intro i
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have he : ⟪g.rad x, v 0⟫ • v 0 + ⟪g.rad x, v 1⟫ • v 1 = g.rad x := by
    have hh := v.sum_repr (g.rad x)
    rw [Fin.sum_univ_three] at hh
    simpa only [hrep, hv, rad_inner, zero_smul, add_zero] using hh
  refine ⟨he, ?_⟩
  have hh := congrArg (fun y => ⟪g.rad x, y⟫) he
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  simpa only [Gap.r, sq] using hh

private lemma derivative_sum {x : E3} (h0 : 0 < g.r x)
    (v : OrthonormalBasis (Fin 3) ℝ E3) (hv : v 2 = g.n) :
    sideDerivative q x (v 0) + sideDerivative q x (v 1) + axisDerivative q x = 0 := by
  obtain ⟨he, hs⟩ := frame_decomposition x v hv
  have hc :
      (sideCoeff q x * ⟪g.rad x, v 0⟫ ^ 2 +
        q.zeta x * (q.dP (g.r x) / g.r x)) +
      (sideCoeff q x * ⟪g.rad x, v 1⟫ ^ 2 +
        q.zeta x * (q.dP (g.r x) / g.r x)) +
      (-q.zeta x * q.lap (g.r x) + q.dzm (g.r x) * q.dP (g.r x)) = 0 := by
    calc
      _ = sideCoeff q x * (⟪g.rad x, v 0⟫ ^ 2 + ⟪g.rad x, v 1⟫ ^ 2) +
          2 * q.zeta x * (q.dP (g.r x) / g.r x) +
          (-q.zeta x * q.lap (g.r x) + q.dzm (g.r x) * q.dP (g.r x)) := by ring
      _ = 0 := by
        rw [hs, Gap.Profile.lap, if_neg h0.ne']
        unfold sideCoeff
        field_simp
        <;> ring
  unfold sideDerivative axisDerivative
  calc
    _ = (q.dP (g.r x) / g.r x) •
          (g.rad x - (⟪g.rad x, v 0⟫ • v 0 + ⟪g.rad x, v 1⟫ • v 1)) +
        ((sideCoeff q x * ⟪g.rad x, v 0⟫ ^ 2 +
          q.zeta x * (q.dP (g.r x) / g.r x)) +
        (sideCoeff q x * ⟪g.rad x, v 1⟫ ^ 2 +
          q.zeta x * (q.dP (g.r x) / g.r x)) +
        (-q.zeta x * q.lap (g.r x) + q.dzm (g.r x) * q.dP (g.r x))) • g.n := by
          module
    _ = 0 := by simp only [he, hc, sub_self, smul_zero, zero_smul, add_zero]

/-- On the axis the pressure term has derivative zero, because `P'(0) = 0`, and the shear term has the
derivative `ζ P''(0)`. -/
private lemma side_hasDeriv_axis {x v : E3} (hx : x ∈ g.lens) (h0 : g.r x = 0)
    (hv : ⟪v, g.n⟫ = 0) (hvv : ⟪v, v⟫ = 1) :
    HasDerivAt (fun t : ℝ => mulV (q.stress (x + t • v)) v) ((q.zeta x * q.ddP 0) • g.n) 0 := by
  let X : ℝ → E3 := fun t => x + t • v
  have hvn : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hvv
    nlinarith [norm_nonneg v]
  have hz : ∀ t, g.z (X t) = g.z x := by
    intro t
    unfold X Gap.z
    rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, hv, mul_zero, add_zero]
  have hrad0 : g.rad x = 0 := norm_eq_zero.mp h0
  have hrad : ∀ t, g.rad (X t) = t • v := by
    intro t
    have h1 : g.rad (X t) = g.rad x + t • v := by
      rw [Gap.rad, hz, Gap.rad]
      unfold X
      abel
    rw [h1, hrad0, zero_add]
  have hr : ∀ t, g.r (X t) = |t| := by
    intro t
    rw [Gap.r, hrad, norm_smul, hvn, mul_one, Real.norm_eq_abs]
  have hR := g.R_pos
  have habs : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝[Icc 0 g.R] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_abs.tendsto (0 : ℝ)), ?_⟩
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, |t| < g.R := by
      have h2 : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
      exact h2.eventually (gt_mem_nhds hR)
    filter_upwards [h1] with t ht
    exact ⟨abs_nonneg t, ht.le⟩
  have hmem0 : (0 : ℝ) ∈ Icc 0 g.R := ⟨le_rfl, hR.le⟩
  -- the pressure has no slope on the axis
  have hP : HasDerivAt (fun t : ℝ => q.P |t|) 0 0 := by
    have h1 := (q.hP 0 hmem0).hasFDerivWithinAt.isLittleO
    rw [q.dP_zero] at h1
    have h2 := h1.comp_tendsto habs
    rw [hasDerivAt_iff_isLittleO]
    refine (h2.congr_left ?_).trans_isBigO ?_
    · intro t
      simp
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      simp
  -- the shear coefficient is continuous on the axis
  have hc : Tendsto (fun t : ℝ => (g.z x - q.zm |t|) * radialRatio q |t|) (𝓝 0)
      (𝓝 (q.zeta x * q.ddP 0)) := by
    have hm : Tendsto (fun t : ℝ => q.zm |t|) (𝓝 0) (𝓝 (q.zm 0)) :=
      ((q.hzm 0 hmem0).continuousWithinAt.tendsto).comp habs
    have hq : Tendsto (fun t : ℝ => radialRatio q |t|) (𝓝 0) (𝓝 (q.ddP 0)) := by
      have := ((ratio_cont q 0 hmem0).tendsto).comp habs
      have h0' : radialRatio q 0 = q.ddP 0 := by simp [radialRatio]
      rw [h0'] at this
      exact this
    have hζ : q.zeta x = g.z x - q.zm 0 := by rw [Gap.Profile.zeta, h0]
    rw [hζ]
    exact (tendsto_const_nhds.sub hm).mul hq
  have hS : HasDerivAt (fun t : ℝ => t * ((g.z x - q.zm |t|) * radialRatio q |t|)) (q.zeta x * q.ddP 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [slope_def_field]
    field_simp
    simp
  have hd := (hP.neg.smul_const v).add (hS.smul_const g.n)
  have he : (fun t : ℝ => mulV (q.stress (X t)) v) =
      fun t : ℝ => (-q.P |t|) • v + (t * ((g.z x - q.zm |t|) * radialRatio q |t|)) • g.n := by
    funext t
    rw [side_action q _ v hv, hr, hrad, real_inner_smul_left, hvv, mul_one, Gap.Profile.zeta, hz, hr]
    congr 2
    by_cases ht : t = 0
    · simp [ht]
    · have ha : |t| ≠ 0 := abs_ne_zero.mpr ht
      simp only [radialRatio, if_neg ha]
      ring
  change HasDerivAt (fun t : ℝ => mulV (q.stress (X t)) v) _ 0
  rw [he]
  convert hd using 1
  simp

/-- Exact equilibrium: `∇·σ = 0` at every point of the lens, also on the axis. The divergence is taken in
an orthonormal frame whose last vector is the axis `n`, because `σ_zz` contains `P''` and is
differentiated along the axis only. -/
theorem thm2_i_equilibrium {x : E3} (hx : x ∈ g.lens)
    (v : OrthonormalBasis (Fin 3) ℝ E3) (hv : v 2 = g.n) :
    (∀ j, LineDifferentiableAt ℝ (fun y => mulV (q.stress y) (v j)) x (v j)) ∧
    ∑ j, lineDeriv ℝ (fun y => mulV (q.stress y) (v j)) x (v j) = 0 := by
  have ho0 : ⟪v 0, g.n⟫ = 0 := by
    rw [← hv]
    exact v.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
  have ho1 : ⟪v 1, g.n⟫ = 0 := by
    rw [← hv]
    exact v.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have hu : ∀ j, ⟪v j, v j⟫ = 1 := by
    intro j
    rw [real_inner_self_eq_norm_sq, v.orthonormal.1 j, one_pow]
  have hd2 := axis_hasDeriv q x
  rcases (norm_nonneg (g.rad x)).eq_or_lt with hzero | h0
  · have hr0 : g.r x = 0 := hzero.symm
    have hrad0 : g.rad x = 0 := norm_eq_zero.mp hr0
    have hd0 := side_hasDeriv_axis q hx hr0 ho0 (hu 0)
    have hd1 := side_hasDeriv_axis q hx hr0 ho1 (hu 1)
    constructor
    · intro j
      fin_cases j
      · exact hd0.differentiableAt
      · exact hd1.differentiableAt
      · change LineDifferentiableAt ℝ (fun y => mulV (q.stress y) (v 2)) x (v 2)
        rw [hv]
        exact hd2.differentiableAt
    · have h0' : lineDeriv ℝ (fun y => mulV (q.stress y) (v 0)) x (v 0) = (q.zeta x * q.ddP 0) • g.n := hd0.deriv
      have h1' : lineDeriv ℝ (fun y => mulV (q.stress y) (v 1)) x (v 1) = (q.zeta x * q.ddP 0) • g.n := hd1.deriv
      have h2' : lineDeriv ℝ (fun y => mulV (q.stress y) g.n) x g.n = axisDerivative q x := hd2.deriv
      rw [Fin.sum_univ_three, h0', h1', hv, h2', axisDerivative, hrad0, hr0, q.dP_zero, Gap.Profile.lap,
        if_pos rfl]
      module
  replace h0 : 0 < g.r x := h0
  have hd0 := side_hasDeriv q hx h0 ho0 (hu 0)
  have hd1 := side_hasDeriv q hx h0 ho1 (hu 1)
  constructor
  · intro j
    fin_cases j
    · first
      | exact hd0.differentiableAt
      | exact ⟨_, hd0⟩
    · first
      | exact hd1.differentiableAt
      | exact ⟨_, hd1⟩
    · change LineDifferentiableAt ℝ (fun y => mulV (q.stress y) (v 2)) x (v 2)
      rw [hv]
      first
      | exact hd2.differentiableAt
      | exact ⟨_, hd2⟩
  · have h0' : lineDeriv ℝ (fun y => mulV (q.stress y) (v 0)) x (v 0) =
        sideDerivative q x (v 0) := hd0.deriv
    have h1' : lineDeriv ℝ (fun y => mulV (q.stress y) (v 1)) x (v 1) =
        sideDerivative q x (v 1) := hd1.deriv
    have h2' : lineDeriv ℝ (fun y => mulV (q.stress y) g.n) x g.n =
        axisDerivative q x := hd2.deriv
    rw [Fin.sum_univ_three, h0', h1', hv, h2']
    exact derivative_sum q h0 v hv

/-- No traction on the rim `r = R`. -/
theorem thm2_i_rim {x : E3} (hx : g.r x = g.R) :
    mulV (q.stress x) ((g.r x)⁻¹ • g.rad x) = 0 := by
  rw [stress_action]
  simp [real_inner_smul_right, inner_rad, hx, q.P_R, q.dP_R]

/-- The pressure `-P(r)` cancels from the tangential traction on every surface: only
`σ + P I` contributes. -/
theorem thm2_i_cancellation (nu : E3) (hnu : ‖nu‖ = 1) (x : E3) :
    q.tanTraction nu x =
      mulV (q.stress x + q.P (g.r x) • (1 : M3)) nu
        - ⟪mulV (q.stress x + q.P (g.r x) • (1 : M3)) nu, nu⟫ • nu := by
  rw [Gap.Profile.tanTraction, act_add, act_smul, act_one, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hnu]
  module

private lemma energy_integral (H D L M : ℝ) :
    ∫ t in (-(H / 2))..(H / 2),
        (2 * t ^ 2 * D ^ 2 + 1 / 6 * (t ^ 2 * L - 2 * t * M * D) ^ 2) =
      1 / 6 * H ^ 3 * (1 + 1 / 3 * M ^ 2) * D ^ 2 +
        1 / 480 * H ^ 5 * L ^ 2 := by
  let F : ℝ → ℝ := fun t =>
    (2 / 3 * D ^ 2 + 2 / 9 * M ^ 2 * D ^ 2) * t ^ 3 -
      (1 / 6 * L * M * D) * t ^ 4 + (L ^ 2 / 30) * t ^ 5
  have hd : ∀ t : ℝ, HasDerivAt F
      (2 * t ^ 2 * D ^ 2 + 1 / 6 * (t ^ 2 * L - 2 * t * M * D) ^ 2) t := by
    intro t
    have ht := hasDerivAt_id' t
    unfold F
    convert ((((ht.pow 3).const_mul
      (2 / 3 * D ^ 2 + 2 / 9 * M ^ 2 * D ^ 2)).sub
      ((ht.pow 4).const_mul (1 / 6 * L * M * D))).add
      ((ht.pow 5).const_mul (L ^ 2 / 30))) using 1 <;> ring
  have hc : Continuous (fun t : ℝ =>
      2 * t ^ 2 * D ^ 2 + 1 / 6 * (t ^ 2 * L - 2 * t * M * D) ^ 2) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  unfold F
  ring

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
  constructor
  · exact energy_integral (g.H s) (q.dP s) (q.lap s) (q.dzm s)
  · intro x hx
    rw [stress_energy q, hx]

end SuspensionViscosity
