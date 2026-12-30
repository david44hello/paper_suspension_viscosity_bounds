-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.Moll

/-!
# Products of weakly differentiable functions and Sobolev's inequality
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace ENNReal

private theorem local_mul_continuous {f η : E3 → ℝ}
    (hf : LocallyIntegrable f volume) (hη : Continuous η) :
    LocallyIntegrable (fun x => f x * η x) volume := by
  intro x
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi : Integrable f (volume.restrict K) := hf.integrableOn_isCompact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hη.continuousOn
  refine ⟨K, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  refine (hi.norm.mul_const C).mono'
    (hi.aestronglyMeasurable.mul hη.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)

private theorem compact_mul_test {η φ : E3 → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (fun x => η x * φ x) := by
  change IsCompact (tsupport φ) at hc
  refine hc.of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_mono
  intro x hx
  change η x * φ x ≠ 0 at hx
  change φ x ≠ 0
  exact fun h => hx (by rw [h, mul_zero])

private theorem local_mul_L2 {f g : E3 → ℝ} (hf : L2loc f) (hg : L2loc g) :
    LocallyIntegrable (fun x => f x * g x) volume := by
  intro x
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨K, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  exact (hf K hK).integrable_mul (hg K hK)

/-- The product rule with a smooth factor. -/
theorem IsWeakD.mul_smooth {j : Fin 3} {f f' η : E3 → ℝ} (hf : IsWeakD j f f') (hη : ContDiff ℝ ∞ η) :
    IsWeakD j (fun x => f x * η x) (fun x => f' x * η x + f x * fderiv ℝ η x (basisVec j)) := by
  have h₁ := local_mul_continuous hf.locInt_f hη.continuous
  have h₂ := local_mul_continuous hf.locInt_g hη.continuous
  have h₃ := local_mul_continuous hf.locInt_f (continuous_dirDeriv hη (basisVec j))
  refine ⟨h₁, h₂.add h₃, ?_⟩
  intro φ hφ hc
  have ha := integrable_mul_test h₁ (continuous_dirDeriv hφ (basisVec j))
    (hasCompactSupport_dirDeriv hc (basisVec j))
  have hb := integrable_mul_test h₃ hφ.continuous hc
  have hd := integrable_mul_test h₂ hφ.continuous hc
  have hp := hf.parts (fun x => η x * φ x) (hη.mul hφ) (compact_mul_test hc)
  have hprod :
      (fun x => f x * fderiv ℝ (fun y => η y * φ y) x (basisVec j)) =
      (fun x => f x * η x * fderiv ℝ φ x (basisVec j) +
        f x * fderiv ℝ η x (basisVec j) * φ x) := by
    funext x
    have he := ((hη.differentiable (by simp) x).hasFDerivAt.mul
      (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => η y * φ y) x = _ at he
    rw [he]
    simp [smul_eq_mul] <;> ring
  rw [hprod, integral_add ha hb] at hp
  simp only [add_mul]
  rw [integral_add hd hb]
  simp only [mul_assoc] at hp ⊢
  linarith only [hp]

private theorem memLp_continuous_compact {u : E3 → ℝ} (hu : Continuous u)
    {K : Set E3} (hK : IsCompact K) :
    MemLp u 2 (volume.restrict K) := by
  have hfin : volume K < ⊤ := hK.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hfin⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  have hconst : MemLp (fun _ : E3 => C) 2 (volume.restrict K) := memLp_const C
  refine hconst.mono' hu.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hC x hx

private theorem memLp_mul_continuous_compact {f ψ : E3 → ℝ} {K : Set E3}
    (hf : MemLp f 2 (volume.restrict K)) (hψ : Continuous ψ) (hK : IsCompact K) :
    MemLp (fun x => f x * ψ x) 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  refine (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)

private theorem tendsto_toLp_two {ι : Type*} {l : Filter ι} {μ : Measure E3}
    {u : ι → E3 → ℝ} {f : E3 → ℝ}
    (hu : ∀ i, MemLp (u i) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun i => eLpNorm (fun x => u i x - f x) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => (hu i).toLp (u i)) l (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h
  simp only [Function.comp_def, ENNReal.toReal_zero] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro i
  beta_reduce
  rw [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub ((hu i).toLp (u i)) (hf.toLp f),
    (hu i).coeFn_toLp, hf.coeFn_toLp] with x hx hy hz
  rw [hx]
  simp only [Pi.sub_apply, hy, hz]

private theorem inner_toLp_two {μ : Measure E3} {f g : E3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

private theorem tendsto_moll_mul_test {f g ψ : E3 → ℝ}
    (hf : L2loc f) (hg : L2loc g) (hgi : LocallyIntegrable g volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun ε => ∫ x, f x * moll ε g x * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, f x * g x * ψ x)) := by
  let K := tsupport ψ
  have hK : IsCompact K := hc
  have hw := memLp_mul_continuous_compact (hf K hK) hψ hK
  have hm : ∀ ε : ℝ, MemLp (moll ε g) 2 (volume.restrict K) := by
    intro ε
    by_cases hε : 0 < ε
    · exact memLp_continuous_compact (moll_contDiff hε hgi).continuous hK
    · have h0 : moll ε g = g := by funext x; simp [moll, hε]
      rw [h0]
      exact hg K hK
  have ht := tendsto_toLp_two hm (hg K hK) (moll_tendsto_on hg hK)
  have hp : Tendsto
      (fun ε => ⟪(hm ε).toLp (moll ε g), hw.toLp (fun x => f x * ψ x)⟫)
      (𝓝[>] 0)
      (𝓝 ⟪(hg K hK).toLp g, hw.toLp (fun x => f x * ψ x)⟫) :=
    ht.inner tendsto_const_nhds
  have heq (a : E3 → ℝ) :
      (∫ x in K, a x * (f x * ψ x)) = ∫ x, f x * a x * ψ x := by
    calc
      _ = ∫ x, a x * (f x * ψ x) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hz : ψ x = 0 := by
          by_contra hn
          exact hx (subset_closure (show x ∈ Function.support ψ from hn))
        rw [hz, mul_zero, mul_zero]
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
  simpa only [inner_toLp_two, heq] using hp

/-- The product rule for functions that are locally square integrable together with their weak
derivatives. -/
theorem IsWeakD.mul {j : Fin 3} {f g f' g' : E3 → ℝ} (hf : IsWeakD j f f') (hg : IsWeakD j g g')
    (hf2 : L2loc f) (hf2' : L2loc f') (hg2 : L2loc g) (hg2' : L2loc g') :
    IsWeakD j (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) := by
  have hfg := local_mul_L2 hf2 hg2
  have h₁ := local_mul_L2 hf2' hg2
  have h₂ := local_mul_L2 hf2 hg2'
  refine ⟨hfg, h₁.add h₂, ?_⟩
  intro φ hφ hc
  have ht := tendsto_moll_mul_test hf2 hg2 hg.locInt_f
    (continuous_dirDeriv hφ (basisVec j)) (hasCompactSupport_dirDeriv hc (basisVec j))
  have ht₁ := tendsto_moll_mul_test hf2' hg2 hg.locInt_f hφ.continuous hc
  have ht₂ := tendsto_moll_mul_test hf2 hg2' hg.locInt_g hφ.continuous hc
  simp only [add_mul]
  rw [integral_add (integrable_mul_test h₁ hφ.continuous hc)
    (integrable_mul_test h₂ hφ.continuous hc)]
  refine tendsto_nhds_unique_of_eventuallyEq ht (ht₁.add ht₂).neg ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hm := moll_contDiff he hg.locInt_f
  have hm' := moll_contDiff he hg.locInt_g
  have hp := (hf.mul_smooth hm).parts φ hφ hc
  have hi₁ := integrable_mul_test
    (local_mul_continuous hf.locInt_g hm.continuous) hφ.continuous hc
  have hi₂ := integrable_mul_test
    (local_mul_continuous hf.locInt_f hm'.continuous) hφ.continuous hc
  simp only [moll_fderiv he hg, add_mul] at hp
  rw [integral_add hi₁ hi₂] at hp
  exact hp

private theorem compact_moll {f : E3 → ℝ} {R ε : ℝ} (hε : 0 < ε)
    (hR : ∀ᵐ x, R ≤ ‖x‖ → f x = 0) :
    HasCompactSupport (moll ε f) := by
  refine (isCompact_closedBall (0 : E3) (R + ε)).of_isClosed_subset
    (isClosed_tsupport _) ?_
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change moll ε f x ≠ 0 at hx
  by_contra hn
  rw [Metric.mem_closedBall, dist_zero_right] at hn
  apply hx
  apply moll_zero hε
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet,
    ae_restrict_of_ae hR] with y hy hfy
  apply hfy
  rw [Metric.mem_closedBall, dist_comm] at hy
  have ht := dist_triangle x y (0 : E3)
  rw [dist_zero_right, dist_zero_right] at ht
  linarith

private theorem opNorm_sq_le_three (A : E3 →L[ℝ] ℝ) :
    ‖A‖ ^ 2 ≤ 3 * ∑ j, (A (basisVec j)) ^ 2 := by
  have hb : ‖A‖ ≤ ∑ j, ‖A (basisVec j)‖ := by
    refine A.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) ?_
    intro v
    calc
      ‖A v‖ = ‖A (∑ j, v j • basisVec j)‖ := by rw [sum_smul_basisVec]
      _ ≤ (∑ j, ‖A (basisVec j)‖) * ‖v‖ := by
        rw [map_sum, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
        intro j _
        rw [map_smul, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  have hs (a b c : ℝ) :
      (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using
    hs ‖A (basisVec 0)‖ ‖A (basisVec 1)‖ ‖A (basisVec 2)‖

private theorem integrable_six_smooth {u : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x => |u x| ^ 6) volume := by
  have hi := integrable_mul_test (hu.continuous.pow 5).locallyIntegrable
    hu.continuous hc
  have he (a : ℝ) : |a| ^ 6 = a ^ 5 * a := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, sq_abs]
    ring
  simp only [he]
  exact hi

private theorem deriv_energy {u : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume ∧
      (∫ x, ‖fderiv ℝ u x‖ ^ 2) ≤
        3 * ∑ j, ∫ x, (fderiv ℝ u x (basisVec j)) ^ 2 := by
  let d : Fin 3 → E3 → ℝ := fun j x => fderiv ℝ u x (basisVec j)
  have hd (j : Fin 3) : Integrable (fun x => d j x ^ 2) volume := by
    have h := continuous_dirDeriv hu (basisVec j)
    simpa only [d, sq] using integrable_mul_test h.locallyIntegrable h
      (hasCompactSupport_dirDeriv hc (basisVec j))
  have h01 : Integrable (fun x => d 0 x ^ 2 + d 1 x ^ 2) volume :=
    (hd 0).add (hd 1)
  have hsum : Integrable (fun x => ∑ j, d j x ^ 2) volume := by
    simp only [Fin.sum_univ_three]
    exact h01.add (hd 2)
  have hbound : Integrable (fun x => 3 * ∑ j, d j x ^ 2) volume :=
    hsum.const_mul 3
  have hmeas : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu.continuous_fderiv (by simp)).norm.pow 2
  have hi : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume := by
    refine hbound.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact opNorm_sq_le_three _
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, 3 * ∑ j, d j x ^ 2 :=
      integral_mono hi hbound (fun x => opNorm_sq_le_three _)
    _ = _ := by
      rw [integral_const_mul]
      simp only [Fin.sum_univ_three]
      rw [integral_add h01 (hd 2), integral_add (hd 0) (hd 1)]

private theorem eLpNorm_nat_power {F : Type*} [NormedAddCommGroup F]
    {u : E3 → F} (hu : AEStronglyMeasurable u volume) (n : ℕ) (hn : n ≠ 0)
    (hi : Integrable (fun x => ‖u x‖ ^ n) volume) :
    eLpNorm u (n : ℝ≥0∞) volume ^ n =
      ENNReal.ofReal (∫ x, ‖u x‖ ^ n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast hn) (by simp) hu, eLpNorm',
    ENNReal.toReal_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hn', ENNReal.rpow_one]
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => pow_nonneg (norm_nonneg _) _)]
  simp only [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem gns_six_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E3 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm u 6 volume ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ u) 2 volume := by
  let K : NNReal := SNormLESNormFDerivOfEqConst ℝ (volume : Measure E3) 2
  refine ⟨(K : ℝ) + 1, by positivity, fun u hu hc => ?_⟩
  have hr : Module.finrank ℝ E3 = 3 := by simp
  have h : eLpNorm u ((6 : NNReal) : ℝ≥0∞) volume ≤ (K : ℝ≥0∞) * eLpNorm (fderiv ℝ u) ((2 : NNReal) : ℝ≥0∞) volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq (p := 2) (p' := 6) (volume : Measure E3) (hu.of_le (by simp)) hc
      (by norm_num) (by rw [hr]; norm_num) (by rw [hr]; norm_num)
  have h6 : ((6 : NNReal) : ℝ≥0∞) = 6 := by norm_num
  have h2 : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
  rw [h6, h2] at h
  refine h.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem sobolev_six_smooth :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E3 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ x, |u x| ^ 6) ≤ C * (∑ j, ∫ x, (fderiv ℝ u x (basisVec j)) ^ 2) ^ 3 := by
  obtain ⟨C, hC, hgns⟩ := gns_six_smooth
  refine ⟨C ^ 6 * 3 ^ 3, by positivity, ?_⟩
  intro u hu hc
  obtain ⟨hdi, hdb⟩ := deriv_energy hu hc
  have hd0 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg _)
  have hiu : Integrable (fun x => ‖u x‖ ^ 6) volume := by
    simpa only [Real.norm_eq_abs] using integrable_six_smooth hu hc
  have h6 : eLpNorm u 6 volume ^ (6 : ℕ) = ENNReal.ofReal (∫ x, |u x| ^ 6) := by
    simpa [Real.norm_eq_abs] using eLpNorm_nat_power hu.continuous.aestronglyMeasurable 6 (by norm_num) hiu
  have h2 : eLpNorm (fderiv ℝ u) 2 volume ^ (2 : ℕ) =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
    simpa using eLpNorm_nat_power
      (hu.continuous_fderiv (by simp)).aestronglyMeasurable 2 (by norm_num) hdi
  have hb := pow_le_pow_left₀ zero_le (hgns u hu hc) 6
  have he (a : ℝ≥0∞) : a ^ (6 : ℕ) = (a ^ (2 : ℕ)) ^ (3 : ℕ) := by
    rw [← pow_mul]
  rw [h6, mul_pow, he (eLpNorm (fderiv ℝ u) 2 volume), h2,
    ← ENNReal.ofReal_pow hC.le, ← ENNReal.ofReal_pow hd0,
    ← ENNReal.ofReal_mul (pow_nonneg hC.le 6)] at hb
  have hb' : (∫ x, |u x| ^ 6) ≤ C ^ 6 * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  calc
    _ ≤ C ^ 6 * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3 := hb'
    _ ≤ C ^ 6 * (3 * ∑ j, ∫ x, (fderiv ℝ u x (basisVec j)) ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hdb 3) (by positivity)
    _ = _ := by ring

private theorem fatou_six {u : ℕ → E3 → ℝ} {f : E3 → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hu : ∀ n, Continuous (u n))
    (hi : ∀ n, Integrable (fun x => |u n x| ^ 6) volume)
    (hf : MemLp f 2 volume)
    (hae : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hB : Tendsto B atTop (𝓝 b)) (hb : 0 ≤ b)
    (hle : ∀ n, (∫ x, |u n x| ^ 6) ≤ B n) :
    Integrable (fun x => |f x| ^ 6) volume ∧ (∫ x, |f x| ^ 6) ≤ b := by
  have hpow : Continuous (fun a : ℝ => |a| ^ 6) := by fun_prop
  have hlim : (∫⁻ x, ENNReal.ofReal (|f x| ^ 6)) ≤ ENNReal.ofReal b := by
    calc
      _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (|u n x| ^ 6)) atTop := by
        apply lintegral_mono_ae
        filter_upwards [hae] with x hx
        have ht : Tendsto (fun n => ENNReal.ofReal (|u n x| ^ 6)) atTop
            (𝓝 (ENNReal.ofReal (|f x| ^ 6))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp ((hpow.tendsto _).comp hx)
        exact ht.liminf_eq.ge
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (|u n x| ^ 6)) atTop := by
        apply lintegral_liminf_le
        intro n
        have hm := ENNReal.continuous_ofReal.comp (hpow.comp (hu n))
        first
        | exact hm.measurable
        | exact hm.aemeasurable
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall ?_)
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
          (ae_of_all _ fun x => pow_nonneg (abs_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal (hle n)
      _ = _ := ((ENNReal.continuous_ofReal.tendsto _).comp hB).liminf_eq
  have hfi : Integrable (fun x => |f x| ^ 6) volume := by
    refine ⟨hpow.comp_aestronglyMeasurable hf.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    exact lt_of_eq_of_lt (lintegral_congr fun x => Real.enorm_eq_ofReal (by positivity))
      (hlim.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    (ae_of_all _ fun x => pow_nonneg (abs_nonneg _) _)] at hlim
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hlim

private theorem tendsto_integral_sq {u : ℕ → E3 → ℝ} {f : E3 → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (h : Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u n x ^ 2) atTop (𝓝 (∫ x, f x ^ 2)) := by
  have ht := tendsto_toLp_two hu hf h
  have hp : Tendsto (fun n => ⟪(hu n).toLp (u n), (hu n).toLp (u n)⟫)
      atTop (𝓝 ⟪hf.toLp f, hf.toLp f⟫) := ht.inner ht
  simpa only [inner_toLp_two, sq] using hp

/-- The Sobolev inequality `‖f‖_{L⁶(ℝ³)} ≤ C ‖∇f‖_{L²(ℝ³)}` for functions with bounded support. -/
theorem sobolev_six : ∃ C : ℝ, 0 < C ∧ ∀ (f : E3 → ℝ) (g : Fin 3 → E3 → ℝ),
    (∀ j, IsWeakD j f (g j)) → MemLp f 2 volume → (∀ j, MemLp (g j) 2 volume) →
    (∃ R : ℝ, ∀ᵐ x, R ≤ ‖x‖ → f x = 0) →
    Integrable (fun x => |f x| ^ 6) volume ∧
      ∫ x, |f x| ^ 6 ≤ C * (∑ j, ∫ x, g j x ^ 2) ^ 3 := by
  obtain ⟨C, hC, hs⟩ := sobolev_six_smooth
  refine ⟨C, hC, ?_⟩
  intro f g hw hf hg hsupport
  obtain ⟨R, hR⟩ := hsupport
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    positivity
  have ht : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall hε)⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let v : ℕ → E3 → ℝ := fun n => moll (ε n) f
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    moll_contDiff (hε n) (hw 0).locInt_f
  have hvc (n : ℕ) : HasCompactSupport (v n) := compact_moll (hε n) hR
  have hconv : Tendsto (fun n => eLpNorm (fun x => v n x - f x) 2 volume)
      atTop (𝓝 0) := (moll_tendsto hf).comp ht
  have hmeasure : TendstoInMeasure volume v atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2)
    all_goals
      first
      | exact hconv
      | exact hf.aestronglyMeasurable
      | exact fun n => (hv n).continuous.aestronglyMeasurable
      | exact Eventually.of_forall (fun n => (hv n).continuous.aestronglyMeasurable)
      | norm_num
  obtain ⟨k, hk, hae⟩ := hmeasure.exists_seq_tendsto_ae
  let u : ℕ → E3 → ℝ := fun n => v (k n)
  have hu (n : ℕ) : ContDiff ℝ ∞ (u n) := hv (k n)
  have huc (n : ℕ) : HasCompactSupport (u n) := hvc (k n)
  let d : Fin 3 → ℕ → E3 → ℝ := fun j n x => fderiv ℝ (u n) x (basisVec j)
  have hd (j : Fin 3) (n : ℕ) : MemLp (d j n) 2 volume := by
    apply (continuous_dirDeriv (hu n) (basisVec j)).memLp_of_hasCompactSupport
    exact hasCompactSupport_dirDeriv (huc n) (basisVec j)
  have hdlim (j : Fin 3) :
      Tendsto (fun n => ∫ x, d j n x ^ 2) atTop (𝓝 (∫ x, g j x ^ 2)) := by
    apply tendsto_integral_sq (hd j) (hg j)
    have heq (n : ℕ) : d j n = moll (ε (k n)) (g j) := by
      funext x
      exact moll_fderiv (hε (k n)) (hw j) x
    simp only [heq]
    exact (moll_tendsto (hg j)).comp (ht.comp hk.tendsto_atTop)
  have hsum : Tendsto (fun n => ∑ j, ∫ x, d j n x ^ 2) atTop
      (𝓝 (∑ j, ∫ x, g j x ^ 2)) := by
    simp only [Fin.sum_univ_three]
    exact ((hdlim 0).add (hdlim 1)).add (hdlim 2)
  have hbound : Tendsto (fun n => C * (∑ j, ∫ x, d j n x ^ 2) ^ 3) atTop
      (𝓝 (C * (∑ j, ∫ x, g j x ^ 2) ^ 3)) :=
    tendsto_const_nhds.mul (hsum.pow 3)
  have hnonneg : 0 ≤ ∑ j, ∫ x, g j x ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  refine fatou_six (u := u) (fun n => (hu n).continuous)
    (fun n => integrable_six_smooth (hu n) (huc n)) hf hae hbound
    (mul_nonneg hC.le (pow_nonneg hnonneg 3)) ?_
  intro n
  exact hs (u n) (hu n) (huc n)

end SuspensionViscosity
