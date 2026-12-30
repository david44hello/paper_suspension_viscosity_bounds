-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MidSpace

/-!
# Tools for the steady flow: the convective term, the lift of the shear, a fixed point
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {l a : ℝ} {c : E3}

private lemma mid_sq (x : E3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma mid_coord (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← mid_sq]
    exact Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_abs (x i), norm_nonneg x, abs_nonneg (x i)]

private lemma mid_inner (A : M3) (x y : E3) :
    ⟪mulV A x, y⟫ = ∑ i, ∑ j, A i j * x j * y i := by
  simp [PiLp.inner_apply, Real.inner_apply, mulV, Finset.mul_sum, Finset.sum_mul,
    mul_comm, mul_left_comm, mul_assoc]

private lemma mid_young (x y : ℝ) :
    x ^ 2 * y ^ 2 ≤ x ^ 6 + y ^ 6 + 1 := by
  have h (z : ℝ) : z ^ 4 ≤ z ^ 6 + 1 := by
    nlinarith [sq_nonneg (z ^ 3 - z), sq_nonneg (z ^ 2 - 1)]
  nlinarith [h x, h y, sq_nonneg (x ^ 2 - y ^ 2),
    sq_nonneg (x ^ 3), sq_nonneg (y ^ 3)]

private lemma mid_pointwise (A : M3) (x y : E3) (s t r : ℝ) :
    s * t * r * |⟪mulV A x, y⟫| ≤
      s ^ 2 * frob A A + (t ^ 6 * ‖x‖ ^ 6 + r ^ 6 * ‖y‖ ^ 6 + 1) := by
  have aux (d : ℝ) :
      d * t * r * ⟪mulV A x, y⟫ ≤
        d ^ 2 * frob A A + (t * ‖x‖) ^ 2 * (r * ‖y‖) ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ j, (d ^ 2 * (A i j * A i j) +
          (t ^ 2 * x j ^ 2) * (r ^ 2 * y i ^ 2)) := by
        rw [mid_inner, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        nlinarith only [sq_nonneg (d * A i j - t * x j * (r * y i)),
          sq_nonneg (d * A i j), sq_nonneg (t * x j * (r * y i))]
      _ = _ := by
        simp only [frob, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, mid_sq, mul_pow]
  have h : s * t * r * |⟪mulV A x, y⟫| ≤
      s ^ 2 * frob A A + (t * ‖x‖) ^ 2 * (r * ‖y‖) ^ 2 := by
    rcases le_total 0 ⟪mulV A x, y⟫ with hp | hn
    · rw [abs_of_nonneg hp]
      exact aux s
    · rw [abs_of_nonpos hn]
      simpa only [neg_mul, mul_neg, neg_sq] using aux (-s)
  refine h.trans (add_le_add le_rfl ?_)
  simpa only [mul_pow] using mid_young (t * ‖x‖) (r * ‖y‖)

private lemma mid_meas_sum {μ : Measure E3} (f : Fin 3 → E3 → ℝ)
    (h : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i, f i x) μ := by
  rw [show (fun x => ∑ i, f i x) = f 0 + f 1 + f 2 by
    funext x
    simp [Fin.sum_univ_three, add_assoc]]
  exact ((h 0).add (h 1)).add (h 2)

private lemma mid_int_sum {μ : Measure E3} (f : Fin 3 → E3 → ℝ)
    (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => ∑ i, f i x) μ := by
  rw [show (fun x => ∑ i, f i x) = f 0 + f 1 + f 2 by
    funext x
    simp [Fin.sum_univ_three, add_assoc]]
  exact ((h 0).add (h 1)).add (h 2)

private lemma mid_int_frob {μ : Measure E3} {G : E3 → M3}
    (h : ∀ i j, MemLp (fun x => G x i j) 2 μ) :
    Integrable (fun x => frob (G x) (G x)) μ := by
  refine mid_int_sum (fun i x => ∑ j, G x i j * G x i j) fun i => ?_
  refine mid_int_sum (fun j x => G x i j * G x i j) fun j => ?_
  simpa only [sq] using (h i j).integrable_sq

private lemma mid_frob_nonneg (μ : Measure E3) (G : E3 → M3) :
    0 ≤ ∫ x, frob (G x) (G x) ∂μ := by
  apply integral_nonneg
  intro x
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma mid_integrated {μ : Measure E3} [IsFiniteMeasure μ]
    {f g h p : E3 → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hp : AEStronglyMeasurable p μ)
    (hb : ∀ s t r : ℝ, ∀ x, s * t * r * |p x| ≤
      s ^ 2 * f x + (t ^ 6 * g x + r ^ 6 * h x + 1)) :
    Integrable p μ ∧ ∀ s t r : ℝ,
      s * t * r * (∫ x, |p x| ∂μ) ≤
        s ^ 2 * (∫ x, f x ∂μ) +
          (t ^ 6 * (∫ x, g x ∂μ) + r ^ 6 * (∫ x, h x ∂μ) +
            ∫ _ : E3, (1 : ℝ) ∂μ) := by
  have hone : Integrable (fun _ : E3 => (1 : ℝ)) μ := integrable_const _
  have hi (s t r : ℝ) : Integrable (fun x =>
      s ^ 2 * f x + (t ^ 6 * g x + r ^ 6 * h x + 1)) μ :=
    (hf.const_mul _).add (((hg.const_mul _).add (hh.const_mul _)).add hone)
  have hpi : Integrable p μ := by
    refine (hi 1 1 1).mono' hp (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using hb 1 1 1 x
  refine ⟨hpi, ?_⟩
  intro s t r
  rw [← integral_const_mul]
  refine (integral_mono (hpi.abs.const_mul (s * t * r)) (hi s t r)
    (fun x => hb s t r x)).trans_eq ?_
  rw [integral_add (hf.const_mul _) (show Integrable (fun x => t ^ 6 * g x + r ^ 6 * h x + 1) μ from
      ((hg.const_mul _).add (hh.const_mul _)).add hone),
    integral_add (show Integrable (fun x => t ^ 6 * g x + r ^ 6 * h x) μ from
      (hg.const_mul _).add (hh.const_mul _)) hone,
    integral_add (hg.const_mul _) (hh.const_mul _)]
  simp only [integral_const_mul]

private lemma mid_normalize {C L F G H U W I : ℝ}
    (hC : 0 < C) (hF : 0 ≤ F) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hU : U ≤ C * G ^ 3) (hW : W ≤ C * H ^ 3)
    (hb : ∀ s t r : ℝ, s * t * r * I ≤
      s ^ 2 * F + (t ^ 6 * U + r ^ 6 * W + L)) :
    I ≤ (1 + (C + C + L)) * Real.sqrt F * Real.sqrt G * Real.sqrt H := by
  let D := 1 + (C + C + L)
  have hc : Continuous (fun ε : ℝ =>
      D * (Real.sqrt F + ε) * (Real.sqrt G + ε) * (Real.sqrt H + ε)) := by
    fun_prop
  have ht := (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hs (z : ℝ) (hz : 0 ≤ z) : z ≤ (Real.sqrt z + ε) ^ 2 := by
    nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg z,
      mul_nonneg (Real.sqrt_nonneg z) hε.le]
  have h₂ : (Real.sqrt F + ε)⁻¹ ^ 2 * F ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hs F hF
  have h₆ (z q : ℝ) (hz : 0 ≤ z) (hq : q ≤ C * z ^ 3) :
      (Real.sqrt z + ε)⁻¹ ^ 6 * q ≤ C := by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc
      q ≤ C * z ^ 3 := hq
      _ ≤ C * ((Real.sqrt z + ε) ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz (hs z hz) 3) hC.le
      _ = _ := by ring
  let b := Real.sqrt F + ε
  let d := Real.sqrt G + ε
  let e := Real.sqrt H + ε
  have hb' : b⁻¹ * d⁻¹ * e⁻¹ * I ≤ D :=
    (hb b⁻¹ d⁻¹ e⁻¹).trans
      (add_le_add h₂ (add_le_add (add_le_add (h₆ G U hG hU) (h₆ H W hH hW)) le_rfl))
  have hbpos : 0 < b := by unfold b; positivity
  have hdpos : 0 < d := by unfold d; positivity
  have hepos : 0 < e := by unfold e; positivity
  calc
    I = b * d * e * (b⁻¹ * d⁻¹ * e⁻¹ * I) := by
      field_simp
    _ ≤ b * d * e * D := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = D * b * d * e := by ring

/-- The convective term is integrable against all test fields, and it is bounded by the product of the three
gradient norms. -/
theorem slab_convect_bound (hl : 0 < l) : ∃ C : ℝ, 0 < C ∧ ∀ (v w u : E3 → E3) (V W U : E3 → M3),
    IsSlabField l l l v V → IsSlabField l l l w W → IsSlabField l l l u U →
      IntegrableOn (fun x => ⟪mulV (V x) (u x), w x⟫) (slabCell l l l) volume ∧
      (∫ x in slabCell l l l, |⟪mulV (V x) (u x), w x⟫|) ≤
        C * Real.sqrt (∫ x in slabCell l l l, frob (V x) (V x)) *
          Real.sqrt (∫ x in slabCell l l l, frob (U x) (U x)) *
          Real.sqrt (∫ x in slabCell l l l, frob (W x) (W x)) := by
  obtain ⟨C, hC, hS⟩ := slab_sobolev
  let μ := (volume : Measure E3).restrict (slabCell l l l)
  letI : IsFiniteMeasure μ := ⟨by
    simpa [μ] using (vol_slabCell hl hl hl).2.2⟩
  let L := ∫ _ : E3, (1 : ℝ) ∂μ
  have hL : 0 ≤ L := integral_nonneg fun _ => zero_le_one
  refine ⟨1 + (C + C + L), by positivity, ?_⟩
  intro v w u V W U hv hw hu
  obtain ⟨hui, hub⟩ := hS l hl u U hu
  obtain ⟨hwi, hwb⟩ := hS l hl w W hw
  have hvi : Integrable (fun x => frob (V x) (V x)) μ :=
    mid_int_frob hv.l2_G
  have hm : AEStronglyMeasurable (fun x => ⟪mulV (V x) (u x), w x⟫) μ := by
    simp only [mid_inner]
    refine mid_meas_sum (fun i x => ∑ j, V x i j * u x j * w x i) fun i => ?_
    refine mid_meas_sum (fun j x => V x i j * u x j * w x i) fun j => ?_
    exact ((hv.l2_G i j).aestronglyMeasurable.mul
      (hu.l2_w j).aestronglyMeasurable).mul (hw.l2_w i).aestronglyMeasurable
  change Integrable (fun x => ‖u x‖ ^ 6) μ at hui
  change Integrable (fun x => ‖w x‖ ^ 6) μ at hwi
  obtain ⟨hi, hb⟩ := mid_integrated hvi hui hwi hm
    (fun s t r x => mid_pointwise (V x) (u x) (w x) s t r)
  exact ⟨hi, mid_normalize hC (mid_frob_nonneg μ V) (mid_frob_nonneg μ U)
    (mid_frob_nonneg μ W) hub hwb hb⟩

private lemma mid_profile (ha : 0 < a) (hl : 4 * a < l) (γ : ℝ) :
    ∃ (f : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 f ∧ Continuous (deriv f) ∧
      (∀ t, f (-t) = -f t) ∧
      (∀ t, |t| ≤ a → f t = -(γ * t)) ∧
      (∀ t, 3 * l / 8 ≤ |t| → f t = 0) ∧
      ∀ t, |f t| ≤ C ∧ |deriv f t| ≤ C := by
  let R := 3 * l / 8
  have haR : a < R := by unfold R; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨a, R, ha, haR⟩
  let f : ℝ → ℝ := fun t => -(γ * t) * (b t * b (-t))
  have hb : ContDiff ℝ ∞ (fun t : ℝ => b t) := b.contDiff
  have hb' : ContDiff ℝ 1 (fun t : ℝ => b t) := hb.of_le (by simp)
  have hf : ContDiff ℝ 1 f := by
    exact ((contDiff_const.mul contDiff_id).neg).mul
      (hb'.mul (hb'.comp contDiff_id.neg))
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hone (t : ℝ) (ht : |t| ≤ a) : b t = 1 := by
    apply b.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq, b] using ht
  have hzero (t : ℝ) (ht : R ≤ |t|) : f t = 0 := by
    have hz : b t = 0 := by
      apply b.zero_of_le_dist
      simpa [Real.dist_eq, b] using ht
    simp [f, hz]
  have hcompact := (isCompact_Icc : IsCompact (Set.Icc (-R) R)).image
    (hf.continuous.abs.add hd.abs)
  obtain ⟨K, hK⟩ := hcompact.bddAbove
  refine ⟨f, max K 0, hf, hd, ?_, ?_, hzero, ?_⟩
  · intro t
    simp only [f, neg_neg]
    ring
  · intro t ht
    have ht' : |-t| ≤ a := by simpa using ht
    simp [f, hone t ht, hone (-t) ht']
  · intro t
    by_cases ht : |t| ≤ R
    · have hk : |f t| + |deriv f t| ≤ K := by
        apply hK
        exact ⟨t, abs_le.mp ht, rfl⟩
      constructor
      · exact (by linarith [abs_nonneg (deriv f t)] : |f t| ≤ K).trans (le_max_left _ _)
      · exact (by linarith [abs_nonneg (f t)] : |deriv f t| ≤ K).trans (le_max_left _ _)
    · have ht' : R < |t| := lt_of_not_ge ht
      have hnear : ∀ᶠ s in 𝓝 t, R < |s| := by
        exact (isOpen_lt continuous_const
          (continuous_id : Continuous (fun s : ℝ => s)).abs).mem_nhds ht'
      have heq : f =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [hnear] with s hs
        exact hzero s hs.le
      have hd0 : deriv f t = 0 := by
        rw [heq.deriv_eq]
        simp
      rw [hzero t ht'.le, hd0, abs_zero]
      exact ⟨le_max_right _ _, le_max_right _ _⟩

private def mid_proj : E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma mid_weak {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (l : ℝ) :
    IsWeakGrad (fun x : E3 => f (x 1 - l / 2) • basisVec 0)
      (fun x => Matrix.of fun i j =>
        (basisVec j 1 * deriv f (x 1 - l / 2)) * basisVec 0 i) := by
  let q : E3 → ℝ := fun x => mid_proj x - l / 2
  let L : ℝ →L[ℝ] E3 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec 0)
  let u : E3 → E3 := fun x => f (q x) • basisVec 0
  have hq : ContDiff ℝ 1 q := mid_proj.contDiff.sub contDiff_const
  have hu : ContDiff ℝ 1 u := (hf.comp hq).smul contDiff_const
  have hder (t z : ℝ) : fderiv ℝ f t z = z * deriv f t := by
    change fderiv ℝ f t z = z * fderiv ℝ f t 1
    simpa only [smul_eq_mul, mul_one] using
      (fderiv ℝ f t).map_smul z (1 : ℝ)
  have heq : (fun x => Matrix.of fun i j => fderiv ℝ u x (basisVec j) i) =
      (fun x => Matrix.of fun i j =>
        (basisVec j 1 * deriv f (x 1 - l / 2)) * basisVec 0 i) := by
    funext x
    apply Matrix.ext
    intro i j
    have h₁ : HasFDerivAt q mid_proj x := mid_proj.hasFDerivAt.sub_const (l / 2)
    have h₂ := ((hf.differentiable one_ne_zero) (q x)).hasFDerivAt.comp x h₁
    have h₃ := L.hasFDerivAt.comp x h₂
    change fderiv ℝ (L ∘ (f ∘ q)) x (basisVec j) i = _
    rw [h₃.fderiv]
    change fderiv ℝ f (q x) (basisVec j 1) * basisVec 0 i =
      (basisVec j 1 * deriv f (q x)) * basisVec 0 i
    rw [hder]
  have hw := isWeakGrad_of_contDiff hu
  rw [heq] at hw
  exact hw

/-- A smooth shear field that cancels the shear flow near the sphere and vanishes near the walls. -/
theorem exists_midLift (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2) (γ : ℝ) :
    ∃ (u : E3 → E3) (U : E3 → M3), IsSlabField l l l u U ∧ IsSolenoidal U ∧ (∀ r, u (c - r) = -u (c + r)) ∧
      (∀ x, ‖x - c‖ ≤ a → u x = -(γ * (x 1 - l / 2)) • basisVec 0) ∧
      ∃ C, ∀ x, ‖u x‖ ≤ C ∧ ∀ i j, |U x i j| ≤ C := by
  obtain ⟨f, C, hf, hd, hodd, hone, hzero, hbound⟩ := mid_profile ha hl γ
  let q : E3 → ℝ := fun x => x 1 - l / 2
  let u : E3 → E3 := fun x => f (q x) • basisVec 0
  let U : E3 → M3 := fun x => Matrix.of fun i j =>
    (basisVec j 1 * deriv f (q x)) * basisVec 0 i
  have hl' : 0 < l := by linarith
  let μ := (volume : Measure E3).restrict (slabCell l l l)
  letI : IsFiniteMeasure μ := ⟨by
    simpa [μ] using (vol_slabCell hl' hl' hl').2.2⟩
  have hq : Continuous q := mid_proj.continuous.sub continuous_const
  have hshift (m : Fin 2 → ℤ) (x : E3) :
      q (x + slabShift l l m) = q x := by
    simp [q, slabShift, basisVec]
  have hnorm (i : Fin 3) : ‖basisVec i‖ = 1 := by
    simp [basisVec]
  have hunit (i j : Fin 3) : |basisVec i j| ≤ 1 := by
    simpa only [hnorm] using mid_coord (basisVec i) j
  have hu (x : E3) : ‖u x‖ ≤ C := by
    simpa only [u, norm_smul, Real.norm_eq_abs, hnorm, mul_one] using
      (hbound (q x)).1
  have hU (x : E3) (i j : Fin 3) : |U x i j| ≤ C := by
    change |(basisVec j 1 * deriv f (q x)) * basisVec 0 i| ≤ C
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 1 * |deriv f (q x)| * 1 := by
        gcongr
        · exact hunit j 1
        · exact hunit 0 i
      _ ≤ C := by simpa using (hbound (q x)).2
  have hmem (g : E3 → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ C) :
      MemLp g 2 μ := by
    apply MemLp.of_bound hg.aestronglyMeasurable C
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hb x
  refine ⟨u, U, ⟨mid_weak hf l, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, C,
    fun x => ⟨hu x, hU x⟩⟩
  · intro m x
    simp only [u, hshift]
  · intro m x
    simp only [U, hshift]
  · refine Eventually.of_forall fun x hx => ?_
    have ht : 3 * l / 8 ≤ |q x| := by
      unfold q
      rcases hx with hx | hx
      · linarith [neg_le_abs (x 1 - l / 2)]
      · linarith [le_abs_self (x 1 - l / 2)]
    simp [u, hzero (q x) ht]
  · intro i
    refine hmem (fun x => u x i) ?_ (fun x => (mid_coord (u x) i).trans (hu x))
    change Continuous (fun x => f (q x) * basisVec 0 i)
    exact (hf.continuous.comp hq).mul continuous_const
  · intro i j
    refine hmem (fun x => U x i j) ?_ (fun x => hU x i j)
    change Continuous (fun x => (basisVec j 1 * deriv f (q x)) * basisVec 0 i)
    exact (continuous_const.mul (hd.comp hq)).mul continuous_const
  · unfold IsSolenoidal
    refine Eventually.of_forall fun x => ?_
    simp [Matrix.trace, Fin.sum_univ_three, U, basisVec]
  · intro r
    have hqr : q (c - r) = -q (c + r) := by
      simp only [q, PiLp.sub_apply, PiLp.add_apply, hc]
      ring
    simp only [u, hqr, hodd, neg_smul]
  · intro x hx
    have ht : |q x| ≤ a := by
      have h := (mid_coord (x - c) 1).trans hx
      simpa only [q, PiLp.sub_apply, hc] using h
    exact congrArg (fun t : ℝ => t • basisVec 0) (hone (q x) ht)

private lemma mid_ball_fixed {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (v₀ : X) (T : X → X)
    (hm : MapsTo T (Metric.closedBall v₀ 1) (Metric.closedBall v₀ 1))
    (hd : ∀ x ∈ Metric.closedBall v₀ 1, ∀ y ∈ Metric.closedBall v₀ 1,
      dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y) :
    ∃ z ∈ Metric.closedBall v₀ 1, T z = z := by
  let S := Metric.closedBall v₀ 1
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty S := ⟨⟨v₀, Metric.mem_closedBall_self (by norm_num)⟩⟩
  let F : S → S := fun x => ⟨T x.val, hm x.property⟩
  have hF : ContractingWith (1 / 2 : NNReal) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤
      ((1 / 2 : NNReal) : ℝ) * dist x.val y.val
    rw [show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
    exact hd x.val x.property y.val y.property
  have hex : ∃ z : S, F z = z := by
    first
    | exact ⟨_, hF.fixedPoint_isFixedPt⟩
    | exact ⟨_, hF.fixedPoint_isFixedPt F⟩
  obtain ⟨z, hz⟩ := hex
  exact ⟨z.val, z.property, congrArg Subtype.val hz⟩

/-- An abstract fixed point: in a Hilbert space the equation `v = v₀ - ρ (B v v + A v + k)` has for small `ρ`
exactly one solution near `v₀`, and it tends to `v₀` with `ρ`. -/
theorem small_fixed_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X →L[ℝ] X) (A : X →L[ℝ] X) (k v₀ : X) :
    ∃ ρ₀ > 0, ∃ δ > 0, ∃ M : ℝ, ∃ v : ℝ → X, (∀ ρ, |ρ| < ρ₀ →
      v ρ = v₀ - ρ • (B (v ρ) (v ρ) + A (v ρ) + k) ∧ ‖v ρ - v₀‖ ≤ M * |ρ| ∧ ‖v ρ - v₀‖ < δ ∧
      ∀ w, ‖w - v₀‖ < δ → w = v₀ - ρ • (B w w + A w + k) → w = v ρ) := by
  let R := ‖v₀‖ + 1
  let M := ‖B‖ * R * R + ‖A‖ * R + ‖k‖
  let K := ‖B‖ * R + ‖B‖ * R + ‖A‖
  let ρ₀ := 1 / (2 * (M + K + 1))
  let S := Metric.closedBall v₀ 1
  let F : X → X := fun x => B x x + A x + k
  let T : ℝ → X → X := fun ρ x => v₀ - ρ • F x
  have hR : 0 < R := by unfold R; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hρ₀ : 0 < ρ₀ := by unfold ρ₀; positivity
  have hmem (x : X) : x ∈ S ↔ ‖x - v₀‖ ≤ 1 := by
    simp only [S, Metric.mem_closedBall, dist_eq_norm]
  have hnorm (x : X) (hx : x ∈ S) : ‖x‖ ≤ R := by
    calc
      ‖x‖ = ‖x - v₀ + v₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ R := by
        unfold R
        linarith [(hmem x).mp hx]
  have hB (x y : X) : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
    ((B x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))
  have hbound (x : X) (hx : x ∈ S) : ‖F x‖ ≤ M := by
    have hx' := hnorm x hx
    calc
      ‖F x‖ ≤ ‖B x x + A x‖ + ‖k‖ := norm_add_le _ _
      _ ≤ ‖B x x‖ + ‖A x‖ + ‖k‖ := by
        exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖B‖ * ‖x‖ * ‖x‖ + ‖A‖ * ‖x‖ + ‖k‖ :=
        add_le_add (add_le_add (hB x x) (A.le_opNorm x)) le_rfl
      _ ≤ M := by
        unfold M
        gcongr
  have hlip (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      ‖F x - F y‖ ≤ K * ‖x - y‖ := by
    have hx' := hnorm x hx
    have hy' := hnorm y hy
    have heq : F x - F y = B (x - y) x + B y (x - y) + A (x - y) := by
      have h1 : B (x - y) x = B x x - B y x := by rw [map_sub]; rfl
      simp only [F]
      rw [h1, (B y).map_sub x y, A.map_sub x y]
      abel
    rw [heq]
    calc
      _ ≤ ‖B (x - y) x + B y (x - y)‖ + ‖A (x - y)‖ := norm_add_le _ _
      _ ≤ ‖B (x - y) x‖ + ‖B y (x - y)‖ + ‖A (x - y)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖B‖ * ‖x - y‖ * ‖x‖ + ‖B‖ * ‖y‖ * ‖x - y‖ +
          ‖A‖ * ‖x - y‖ :=
        add_le_add (add_le_add (hB (x - y) x) (hB y (x - y)))
          (A.le_opNorm (x - y))
      _ ≤ ‖B‖ * ‖x - y‖ * R + ‖B‖ * R * ‖x - y‖ +
          ‖A‖ * ‖x - y‖ := by gcongr
      _ = K * ‖x - y‖ := by unfold K; ring
  have hsmall (ρ : ℝ) (hρ : |ρ| < ρ₀) :
      |ρ| * M < 1 ∧ |ρ| * K ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * (M + K + 1) by positivity)).mp hρ
    have hm := mul_nonneg (abs_nonneg ρ) hM
    have hk := mul_nonneg (abs_nonneg ρ) hK
    constructor <;> nlinarith [abs_nonneg ρ]
  have hT (ρ : ℝ) (x : X) : ‖T ρ x - v₀‖ = |ρ| * ‖F x‖ := by
    have heq : T ρ x - v₀ = -(ρ • F x) := by unfold T; abel
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
  have hdist (ρ : ℝ) (hρ : |ρ| < ρ₀) (x : X) (hx : x ∈ S)
      (y : X) (hy : y ∈ S) :
      dist (T ρ x) (T ρ y) ≤ (1 / 2 : ℝ) * dist x y := by
    have heq : T ρ x - T ρ y = -(ρ • (F x - F y)) := by
      simp only [T, smul_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, heq, norm_neg, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |ρ| * (K * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hlip x hx y hy) (abs_nonneg ρ)
      _ = |ρ| * K * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall ρ hρ).2 (norm_nonneg _)
  have hsol : ∀ ρ : ℝ, ∃ z ∈ S, |ρ| < ρ₀ → T ρ z = z := by
    intro ρ
    by_cases hρ : |ρ| < ρ₀
    · have hmap : MapsTo (T ρ) S S := by
        intro x hx
        apply (hmem _).mpr
        rw [hT]
        exact (mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg ρ)).trans
          (hsmall ρ hρ).1.le
      obtain ⟨z, hz, heq⟩ := mid_ball_fixed v₀ (T ρ) hmap (hdist ρ hρ)
      exact ⟨z, hz, fun _ => heq⟩
    · exact ⟨v₀, (hmem v₀).mpr (by simp), fun h => (hρ h).elim⟩
  choose v hv using hsol
  refine ⟨ρ₀, hρ₀, 1, zero_lt_one, M, v, ?_⟩
  intro ρ hρ
  have hvs := (hv ρ).1
  have hfix := (hv ρ).2 hρ
  have hbd : ‖v ρ - v₀‖ ≤ M * |ρ| := by
    calc
      ‖v ρ - v₀‖ = ‖T ρ (v ρ) - v₀‖ := by rw [hfix]
      _ = |ρ| * ‖F (v ρ)‖ := hT ρ _
      _ ≤ |ρ| * M := mul_le_mul_of_nonneg_left (hbound _ hvs) (abs_nonneg ρ)
      _ = M * |ρ| := mul_comm _ _
  have hlt : ‖v ρ - v₀‖ < 1 := by
    apply hbd.trans_lt
    rw [mul_comm]
    exact (hsmall ρ hρ).1
  refine ⟨hfix.symm, hbd, hlt, ?_⟩
  intro w hw heq
  have hws : w ∈ S := (hmem w).mpr hw.le
  have hwfix : T ρ w = w := heq.symm
  have hd := hdist ρ hρ w hws (v ρ) hvs
  rw [hwfix, hfix] at hd
  apply dist_eq_zero.mp
  linarith [dist_nonneg (x := w) (y := v ρ)]

end SuspensionViscosity
