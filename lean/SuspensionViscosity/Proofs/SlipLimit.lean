-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.SlipTrial

/-!
# The energies of the trial flow for a large distance

The boundary integrals have the form `d⁻³ F(1/d)` with a continuous `F`. The values at zero are moments of the
unit sphere.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Stresslet

/-- The flow of the distant sphere, scaled. -/
def Wv (ε : ℝ) (n : E3) : E3 := WithLp.toLp 2 fun i =>
  ker 5 (ax + ε • n) * (-2 * (n 0 * (ax + ε • n) 1 * (ax + ε • n) i))

theorem wav_scaled {t : ℝ} (ht : 8 ≤ |t|) {n : E3} (hn : ‖n‖ = 1) :
    wav (n + t • ax) = (|t| ^ 3)⁻¹ • Wv t⁻¹ n := by
  have h0 : t ≠ 0 := by rintro rfl; norm_num at ht
  obtain ⟨f1, f2⟩ := far_axis ht (by rw [hn]; norm_num : ‖n‖ ≤ 2)
  have hp := f1.pos
  have ha : 0 < |t| := abs_pos.mpr h0
  have hnn : ‖n + t • ax‖ = |t| * ‖ax + t⁻¹ • n‖ := by rw [scaled_point h0, norm_smul, Real.norm_eq_abs]
  have c0 : (n + t • ax) 0 = n 0 := by simp [ax_apply, dl]
  have c (i : Fin 3) : (n + t • ax) i = t * (ax + t⁻¹ • n) i := by
    rw [scaled_point h0, PiLp.smul_apply, smul_eq_mul]
  have htt : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  ext i
  rw [wav_far f2]
  simp only [wavE, Wv, PiLp.smul_apply, smul_eq_mul, ker_far f1, ker_far f2, hnn, c0]
  rw [c 1, c i, show -2 * (n 0 * (t * (ax + t⁻¹ • n) 1) * (t * (ax + t⁻¹ • n) i)) =
    (t * t) * (-2 * (n 0 * (ax + t⁻¹ • n) 1 * (ax + t⁻¹ • n) i)) by ring, htt]
  field_simp

theorem sig_scaled {t : ℝ} (ht : 8 ≤ |t|) {n : E3} (hn : ‖n‖ = 1) :
    sig (n + t • ax) = (|t| ^ 3)⁻¹ • sig (ax + t⁻¹ • n) := by
  have h0 : t ≠ 0 := by rintro rfl; norm_num at ht
  obtain ⟨f1, f2⟩ := far_axis ht (by rw [hn]; norm_num : ‖n‖ ≤ 2)
  have hp := f1.pos
  have ha : 0 < |t| := abs_pos.mpr h0
  have hnn : ‖n + t • ax‖ = |t| * ‖ax + t⁻¹ • n‖ := by rw [scaled_point h0, norm_smul, Real.norm_eq_abs]
  have c (i : Fin 3) : (n + t • ax) i = t * (ax + t⁻¹ • n) i := by
    rw [scaled_point h0, PiLp.smul_apply, smul_eq_mul]
  have h2 (a b : ℝ) : t * a * (t * b) = |t| ^ 2 * (a * b) := by
    rw [sq_abs]; ring
  have h4 (a b c d : ℝ) : t * a * (t * b) * (t * c) * (t * d) = |t| ^ 4 * (a * b * c * d) := by
    rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
  ext i j
  simp only [sig, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ker_far f1, ker_far f2, hnn, c, h2, h4]
  field_simp
  simp only [sq_abs]
  ring

theorem sph_smul (T : M3) (c : ℝ) (u n : E3) : sph T (c • u) n = c * sph T u n := by
  simp only [sph, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sph_smul_left (T : M3) (c : ℝ) (u n : E3) : sph (c • T) u n = c * sph T u n := by
  simp only [sph, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def Jh (ε : ℝ) : ℝ := unitInt fun n => sph (sig n) (Wv ε n) n
def Kh (ε : ℝ) : ℝ := unitInt fun n => sph (sig (ax + ε • n)) (wav n) n
def Mh (ε : ℝ) : ℝ := unitInt fun n => sph (sig (ax + ε • n)) (Wv ε n) n

theorem Jt_eq {t : ℝ} (ht : 8 ≤ |t|) : Jt t = (|t| ^ 3)⁻¹ * Jh t⁻¹ := by
  unfold Jt Jh
  rw [← unitInt_mul]
  exact unit_congr fun n hn => by rw [wav_scaled ht hn, sph_smul]

theorem Kt_eq {t : ℝ} (ht : 8 ≤ |t|) : Kt t = (|t| ^ 3)⁻¹ * Kh t⁻¹ := by
  unfold Kt Kh
  rw [← unitInt_mul]
  exact unit_congr fun n hn => by rw [sig_scaled ht hn, sph_smul_left]

theorem Mt_eq {t : ℝ} (ht : 8 ≤ |t|) : Mt t = (|t| ^ 3)⁻¹ * ((|t| ^ 3)⁻¹ * Mh t⁻¹) := by
  unfold Mt Mh
  rw [← unitInt_mul, ← unitInt_mul]
  exact unit_congr fun n hn => by rw [wav_scaled ht hn, sig_scaled ht hn, sph_smul, sph_smul_left]

theorem param_sph {T : ℝ → E3 → M3} {w : ℝ → E3 → E3}
    (hT : ∀ i j, Continuous fun p : ℝ × E3 => T p.1 p.2 i j) (hw : ∀ i, Continuous fun p : ℝ × E3 => w p.1 p.2 i) :
    Continuous fun ε => unitInt fun n => sph (T ε n) (w ε n) n := by
  have h1 : Continuous fun p : ℝ × E3 => sph (T p.1 p.2) (w p.1 p.2) p.2 := by
    unfold sph
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hT i j).mul (hw i)).mul (by fun_prop)
  have h2 : Continuous (Function.uncurry fun (ε : ℝ) (ν : Dir3) => sph (T ε ν) (w ε ν) ν) :=
    h1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h3 := continuous_parametric_integral_of_continuous (μ := surf3) h2 isCompact_univ
  simp only [Measure.restrict_univ] at h3
  exact h3

theorem axis_cont : Continuous fun p : ℝ × E3 => ax + p.1 • p.2 := by fun_prop

theorem Wv_cont (i : Fin 3) : Continuous fun p : ℝ × E3 => Wv p.1 p.2 i := by
  have h1 : Continuous fun p : ℝ × E3 => ker 5 (ax + p.1 • p.2) := (ker_smooth 5).continuous.comp axis_cont
  have h2 (k : Fin 3) : Continuous fun p : ℝ × E3 => (ax + p.1 • p.2) k := by fun_prop
  exact h1.mul (continuous_const.mul (((by fun_prop : Continuous fun p : ℝ × E3 => p.2 0).mul (h2 1)).mul (h2 i)))

theorem sig_axis_cont (i j : Fin 3) : Continuous fun p : ℝ × E3 => sig (ax + p.1 • p.2) i j :=
  (sig_smooth i j).continuous.comp axis_cont

theorem sig_snd_cont (i j : Fin 3) : Continuous fun p : ℝ × E3 => sig p.2 i j :=
  (sig_smooth i j).continuous.comp continuous_snd

theorem wav_snd_cont (i : Fin 3) : Continuous fun p : ℝ × E3 => wav p.2 i :=
  (wav_smooth i).continuous.comp continuous_snd

theorem Jh_cont : Continuous Jh := param_sph (T := fun _ n => sig n) (w := Wv) sig_snd_cont Wv_cont

theorem Kh_cont : Continuous Kh :=
  param_sph (T := fun ε n => sig (ax + ε • n)) (w := fun _ n => wav n) sig_axis_cont wav_snd_cont

theorem Mh_cont : Continuous Mh :=
  param_sph (T := fun ε n => sig (ax + ε • n)) (w := Wv) sig_axis_cont Wv_cont

/-! ### Values -/

theorem sphere_eq {n : E3} (hn : ‖n‖ = 1) : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  rw [← norm_sq_three, hn, one_pow]

theorem ker_unit {n : E3} (hn : ‖n‖ = 1) (m : ℕ) : ker m n = 1 := by
  rw [ker_far (far_of_one_le hn.ge), hn, one_pow, inv_one]

theorem unitInt_xy (c : ℝ) : unitInt (fun n => c * (n 0 ^ 2 * n 1 ^ 2)) = c * (4 * Real.pi / 15) := by
  rw [unitInt_mul, sphere_xy_square]

theorem S0_value : S0 = -(32 * Real.pi / 5) := by
  have h : S0 = unitInt fun n => -24 * (n 0 ^ 2 * n 1 ^ 2) := by
    refine unit_congr fun n hn => ?_
    have hN := sphere_eq hn
    simp only [sph, sig, Matrix.of_apply, wav_far (far_of_one_le hn.ge), wavE, ker_unit hn, Fin.sum_univ_three]
    simp [dl]
    linear_combination (-2 * n 0 ^ 2 * n 1 ^ 2 * (12 + 20 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2))) * hN
  rw [h, unitInt_xy]
  ring

theorem Jh_zero : Jh 0 = -(16 * Real.pi / 5) := by
  have h : Jh 0 = unitInt fun n => 4 * n 0 ^ 2 + -32 * (n 0 ^ 2 * n 1 ^ 2) := by
    refine unit_congr fun n hn => ?_
    have hN := sphere_eq hn
    simp only [sph, sig, Matrix.of_apply, Wv, zero_smul, add_zero, ker_unit hn, ker_unit ax_norm, ax_apply,
      Fin.sum_univ_three]
    simp [dl]
    linear_combination (4 * n 0 ^ 2 - 40 * n 0 ^ 2 * n 1 ^ 2) * hN
  rw [h, unitInt_add (f := fun n : E3 => 4 * n 0 ^ 2) (g := fun n : E3 => -32 * (n 0 ^ 2 * n 1 ^ 2))
    (by fun_prop) (by fun_prop), unitInt_mul, sphere_x_square, unitInt_xy]
  ring

theorem Kh_zero : Kh 0 = 32 * Real.pi / 15 := by
  have h : Kh 0 = unitInt fun n => 8 * (n 0 ^ 2 * n 1 ^ 2) := by
    refine unit_congr fun n hn => ?_
    simp only [sph, sig, Matrix.of_apply, zero_smul, add_zero, wav_far (far_of_one_le hn.ge), wavE, ker_unit hn,
      ker_unit ax_norm, ax_apply, Fin.sum_univ_three]
    simp [dl]
    ring
  rw [h, unitInt_xy]
  ring

theorem lim_inv {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun d : ℝ => F d⁻¹) atTop (𝓝 (F 0)) ∧ Tendsto (fun d : ℝ => F (-d)⁻¹) atTop (𝓝 (F 0)) := by
  have h1 : Tendsto (fun d : ℝ => d⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine ⟨(hF.tendsto 0).comp h1, ?_⟩
  have h2 : Tendsto (fun d : ℝ => (-d)⁻¹) atTop (𝓝 0) := by
    have := h1.neg
    rw [neg_zero] at this
    exact this.congr fun d => inv_neg.symm
  exact (hF.tendsto 0).comp h2

theorem pair_near {d : ℝ} (hd : 8 ≤ d) (x : E3) :
    bil (grad (Ub d) x) (grad (Uh d) x) = bil (grad (Wd d) x) (grad (Uh d) x) := by
  have h0 : 0 < d := by linarith
  obtain ⟨s1, s2⟩ := shift_norm h0.le x
  have h4 : (d + 2) ^ 2 < 2 * d ^ 4 := by
    have : (d + 2) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
    nlinarith [sq_nonneg (d ^ 2)]
  have hsm {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ d + 2) : y ^ 2 < 2 * d ^ 4 :=
    (pow_le_pow_left₀ hy0 hy 2).trans_lt h4
  by_cases h : 3 < ‖x + (-d) • ax‖ ^ 2 ∧ 3 < ‖x‖ ^ 2
  · rw [(Uh_far d h.1 h.2).2, bil_zero_right, bil_zero_right]
  · have hc : ‖x + (-d) • ax‖ ≤ d + 2 ∧ ‖x‖ ≤ d + 2 := by
      by_cases h1 : 3 < ‖x‖ ^ 2
      · have h2 : ‖x + (-d) • ax‖ ^ 2 ≤ 3 := not_lt.mp fun h2 => h ⟨h2, h1⟩
        have h3 : ‖x + (-d) • ax‖ ≤ 2 := by nlinarith [norm_nonneg (x + (-d) • ax)]
        exact ⟨by linarith, by linarith⟩
      · have h3 : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x, not_lt.mp h1]
        exact ⟨by linarith, by linarith⟩
    rw [grad_congr (Ub_near h0 (hsm (norm_nonneg _) hc.2) (hsm (norm_nonneg _) hc.1))]

/-- The three energies of the trial flow for a large distance. -/
theorem trial_energies : ∃ D : ℝ, 8 ≤ D ∧ ∀ d ≥ D,
    (∫ x in Om (ctr d), bil (grad (Ub d) x) (grad (Ub d) x)) ≤
      particleEnergy shear * (6 / 5 + 3 / 10 * (1 / d ^ 3)) ∧
    (∫ x in Om (ctr d), bil (grad (Ub d) x) (grad (Uh d) x)) ≤ particleEnergy shear * (-(1 / 2) * (1 / d ^ 3)) ∧
    (∫ x in Om (ctr d), bil (grad (Uh d) x) (grad (Uh d) x)) ≤ particleEnergy shear * (1 / 10 * (1 / d ^ 3)) := by
  obtain ⟨C1, h1, hC1⟩ := corr_energy
  obtain ⟨C2, h2, hC2⟩ := cut_energy
  have hpi := Real.pi_pos
  have hc3 : Tendsto (fun d : ℝ => (d ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  obtain ⟨j1, j2⟩ := lim_inv Jh_cont
  obtain ⟨k1, k2⟩ := lim_inv Kh_cont
  obtain ⟨m1, m2⟩ := lim_inv Mh_cont
  have hM := hc3.mul (m1.add m2)
  have t1 := ((((j1.add j2).add (k1.add k2)).add hM).neg).add (hc3.const_mul C2)
  have t2 := (j1.add j2).add hM
  have t3 := hc3.const_mul C1
  rw [Jh_zero, Kh_zero, zero_mul, mul_zero] at t1
  rw [Jh_zero, zero_mul] at t2
  rw [mul_zero] at t3
  have u1 : ∀ᶠ d : ℝ in atTop, _ < 16 * Real.pi / 5 := Filter.Tendsto.eventually_lt_const (by linarith) t1
  have u2 : ∀ᶠ d : ℝ in atTop, _ < -(16 * Real.pi / 3) := Filter.Tendsto.eventually_lt_const (by linarith) t2
  have u3 : ∀ᶠ d : ℝ in atTop, _ < 16 * Real.pi / 15 := Filter.Tendsto.eventually_lt_const (by linarith) t3
  obtain ⟨D, hD⟩ := eventually_atTop.mp (u1.and (u2.and u3))
  refine ⟨max D 8, le_max_right _ _, fun d hd => ?_⟩
  have hd8 : 8 ≤ d := (le_max_right _ _).trans hd
  have h0 : 0 < d := by linarith
  obtain ⟨v1, v2, v3⟩ := hD d ((le_max_left _ _).trans hd)
  have e0 : |d| = d := abs_of_pos h0
  have e0' : |-d| = d := by rw [abs_neg, e0]
  have hj := Jt_eq (t := d) (by rw [e0]; exact hd8)
  have hj' := Jt_eq (t := -d) (by rw [e0']; exact hd8)
  have hk := Kt_eq (t := d) (by rw [e0]; exact hd8)
  have hk' := Kt_eq (t := -d) (by rw [e0']; exact hd8)
  have hm := Mt_eq (t := d) (by rw [e0]; exact hd8)
  have hm' := Mt_eq (t := -d) (by rw [e0']; exact hd8)
  rw [e0] at hj hk hm
  rw [e0'] at hj' hk' hm'
  have hp3 : 0 < (d ^ 3)⁻¹ := by positivity
  have h6 (C : ℝ) : C / d ^ 6 = (d ^ 3)⁻¹ * (C * (d ^ 3)⁻¹) := by field_simp
  have hE : particleEnergy shear = 32 * Real.pi / 3 := by rw [particleEnergy_shear]; ring
  have hcU (i j : Fin 3) : Continuous fun x => grad (Ub d) x i j := (grad_smooth (Ub_smooth d) i j).continuous
  have hcW (i j : Fin 3) : Continuous fun x => grad (Wd d) x i j := (grad_smooth (Wd_smooth d) i j).continuous
  have hoU : ∀ x, 15 / 8 * d ^ 2 < ‖x‖ → grad (Ub d) x = 0 := fun x hx => (Ub_outside hd8 hx).2
  rw [hE, one_div]
  refine ⟨?_, ?_, ?_⟩
  · have hs : (∫ x in Om (ctr d), bil (grad (Ub d) x) (grad (Ub d) x)) =
        (∫ x in Om (ctr d), bil (grad (Wd d) x) (grad (Ub d) x)) -
          ∫ x in Om (ctr d), bil (grad (Wd d) x - grad (Ub d) x) (grad (Ub d) x) := by
      rw [← integral_sub (bil_int hcW hcU hoU _)
        (bil_int (G := fun x => grad (Wd d) x - grad (Ub d) x) (fun i j => (hcW i j).sub (hcU i j)) hcU hoU _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [bil_sub_left]
      ring
    have hb := (abs_le.mp (hC2 d hd8)).1
    rw [h6] at hb
    rw [hs, base_work hd8, hj, hj', hk, hk', hm, hm', S0_value]
    have := mul_lt_mul_of_pos_left v1 hp3
    nlinarith only [this, hb]
  · rw [integral_congr_ae (Eventually.of_forall fun x => pair_near hd8 x), corr_work hd8, hj, hj', hm, hm']
    have := mul_lt_mul_of_pos_left v2 hp3
    nlinarith only [this]
  · have hb := (abs_le.mp (hC1 d hd8)).2
    rw [h6] at hb
    have := mul_lt_mul_of_pos_left v3 hp3
    nlinarith only [this, hb]

end Stresslet

end SuspensionViscosity
