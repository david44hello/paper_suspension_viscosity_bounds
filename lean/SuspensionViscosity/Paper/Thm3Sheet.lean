-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Periodic
/-!
# Theorem 3 (iii): flat layers in three dimensions attain the floor of Reuss
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
private def sheetShear (a : ℝ) : M3 :=
  a • outer (basisVec 0) (basisVec 1)
private lemma sheetShear_add (a b : ℝ) :
    sheetShear a + sheetShear b = sheetShear (a + b) := by
  unfold sheetShear
  rw [add_smul]
private lemma sheetShear_01 (a : ℝ) : sheetShear a 0 1 = a := by
  simp [sheetShear, outer, basisVec]
private lemma sheetShear_10 (a : ℝ) : sheetShear a 1 0 = 0 := by
  simp [sheetShear, outer, basisVec]
private lemma sheetShear_trace (a : ℝ) : (sheetShear a).trace = 0 := by
  norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, sheetShear,
    outer, basisVec]
private lemma sheet_sym_apply (A : M3) (i j : Fin 3) :
    symPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  rfl
private lemma sheetShear_pair (a : ℝ) (B : M3) :
    frob (symPart (sheetShear a)) (symPart B) = a * (B 0 1 + B 1 0) / 2 := by
  simp only [frob, Fin.sum_univ_three, sheet_sym_apply]
  norm_num [sheetShear, outer, basisVec]
  <;> ring
private lemma cubeBasis_lattice_apply (m : Fin 3 → ℤ) (j : Fin 3) :
    latticeVec cubeBasis m j = (m j : ℝ) := by
  have eb (i : Fin 3) : cubeBasis i = basisVec i := by
    simp [cubeBasis, basisVec]
  have he : latticeVec cubeBasis m = WithLp.toLp 2 (fun i => (m i : ℝ)) := by
    simpa only [latticeVec, eb] using
      (sum_smul_basisVec (WithLp.toLp 2 (fun i => (m i : ℝ))))
  rw [he]
private lemma sheet_fract_add (t : ℝ) (m : ℤ) :
    Int.fract (t + (m : ℝ)) = Int.fract t := by
  have he : ⌊t + (m : ℝ)⌋ = ⌊t⌋ + m := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  unfold Int.fract
  rw [he]
  push_cast
  ring
private lemma sheet_fract_periodic (m : Fin 3 → ℤ) (x : E3) :
    Int.fract ((x + latticeVec cubeBasis m) 1) = Int.fract (x 1) := by
  rw [PiLp.add_apply, cubeBasis_lattice_apply, sheet_fract_add]
-- The two affine pieces meet at φ and vanish at the ends of the period.
private def sheetRamp (φ a b t : ℝ) : ℝ :=
  if t < φ then a * t else b * (t - 1)
private def sheetWave (φ a b t : ℝ) : ℝ :=
  sheetRamp φ a b (Int.fract t)
private def sheetSlope (φ a b t : ℝ) : ℝ :=
  if Int.fract t < φ then a else b
private def sheetU (φ a b : ℝ) (x : E3) : E3 :=
  sheetWave φ a b (x 1) • basisVec 0
private def sheetG (φ a b : ℝ) (x : E3) : M3 :=
  sheetShear (sheetSlope φ a b (x 1))
private lemma sheet_segment_le {a K u v : ℝ} (ha : |a| ≤ K) (huv : u ≤ v) :
    |a * u - a * v| ≤ K * (v - u) := by
  rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  exact mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr huv)
private lemma sheetRamp_le {φ a b u v : ℝ} (hm : a * φ = b * (φ - 1))
    (huv : u ≤ v) :
    |sheetRamp φ a b u - sheetRamp φ a b v| ≤ (|a| + |b|) * (v - u) := by
  have ha : |a| ≤ |a| + |b| := le_add_of_nonneg_right (abs_nonneg _)
  have hb : |b| ≤ |a| + |b| := le_add_of_nonneg_left (abs_nonneg _)
  by_cases hu : u < φ
  · by_cases hv : v < φ
    · simp only [sheetRamp, if_pos hu, if_pos hv]
      exact sheet_segment_le ha huv
    · simp only [sheetRamp, if_pos hu, if_neg hv]
      have hleft := sheet_segment_le ha hu.le
      have hright := sheet_segment_le hb
        (show φ - 1 ≤ v - 1 by linarith [le_of_not_gt hv])
      rw [← hm] at hright
      have ht := abs_sub_le (a * u) (a * φ) (b * (v - 1))
      linarith
  · have hv : ¬v < φ := not_lt.mpr ((le_of_not_gt hu).trans huv)
    simp only [sheetRamp, if_neg hu, if_neg hv]
    have hh := sheet_segment_le hb (show u - 1 ≤ v - 1 by linarith)
    linarith
private lemma sheetRamp_zero {φ : ℝ} (h0 : 0 < φ) (a b : ℝ) :
    sheetRamp φ a b 0 = 0 := by
  simp [sheetRamp, h0]
private lemma sheetRamp_one {φ : ℝ} (h1 : φ < 1) (a b : ℝ) :
    sheetRamp φ a b 1 = 0 := by
  simp [sheetRamp, not_lt.mpr h1.le]
private lemma sheetWave_bound {φ a b : ℝ} (h0 : 0 < φ)
    (hm : a * φ = b * (φ - 1)) (t : ℝ) :
    |sheetWave φ a b t| ≤ |a| + |b| := by
  have hh := sheetRamp_le hm (Int.fract_nonneg t)
  rw [sheetRamp_zero h0, zero_sub, abs_neg, sub_zero] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one t).le)
private lemma sheetWave_le {φ a b : ℝ} (h0 : 0 < φ) (h1 : φ < 1)
    (hm : a * φ = b * (φ - 1)) {x y : ℝ} (hxy : x ≤ y) :
    |sheetWave φ a b x - sheetWave φ a b y| ≤ (|a| + |b|) * (y - x) := by
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  unfold sheetWave
  rcases hf.eq_or_lt with he | hlt
  · have hfr : Int.fract x ≤ Int.fract y := by
      unfold Int.fract
      rw [he]
      linarith
    have heq : Int.fract y - Int.fract x = y - x := by
      unfold Int.fract
      rw [he]
      ring
    have hh := sheetRamp_le hm hfr
    rw [heq] at hh
    exact hh
  · have hgap : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by
      exact_mod_cast (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega)
    have hdist : 1 - Int.fract x + Int.fract y ≤ y - x := by
      unfold Int.fract
      linarith
    have hleft := sheetRamp_le hm (Int.fract_lt_one x).le
    have hright := sheetRamp_le hm (Int.fract_nonneg y)
    rw [sheetRamp_one h1, sub_zero] at hleft
    rw [sheetRamp_zero h0, zero_sub, abs_neg, sub_zero] at hright
    have ht := abs_sub_le (sheetRamp φ a b (Int.fract x)) 0
      (sheetRamp φ a b (Int.fract y))
    rw [sub_zero, zero_sub, abs_neg] at ht
    have hk := mul_le_mul_of_nonneg_left hdist
      (show 0 ≤ |a| + |b| by positivity)
    linarith
private lemma sheetWave_lipschitz {φ a b : ℝ} (h0 : 0 < φ) (h1 : φ < 1)
    (hm : a * φ = b * (φ - 1)) :
    LipschitzWith (Real.toNNReal (|a| + |b|)) (sheetWave φ a b) := by
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact sheetWave_le h0 h1 hm hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_sub_comm (sheetWave φ a b x) (sheetWave φ a b y)]
    exact sheetWave_le h0 h1 hm hyx
private def sheetY : E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E3 => x 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
private lemma sheetU_lipschitz {φ a b : ℝ} (h0 : 0 < φ) (h1 : φ < 1)
    (hm : a * φ = b * (φ - 1)) :
    ∃ K : NNReal, LipschitzWith K (sheetU φ a b) := by
  let e : ℝ →L[ℝ] E3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec 0)
  have hw := sheetWave_lipschitz h0 h1 hm
  exact ⟨_, e.lipschitz.comp (hw.comp sheetY.lipschitz)⟩
-- A coordinate hyperplane is null by translation and Fubini.
private lemma sheet_coord_ae_ne (c : ℝ) :
    ∀ᵐ x : E3, x 1 ≠ c := by
  have hf : ∀ᵐ x : E3, ∀ᵐ t : ℝ, (x + t • basisVec 1) 1 ≠ c := by
    apply Eventually.of_forall
    intro x
    have hn : ∀ᵐ t : ℝ, t ≠ c - x 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with t ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have he : basisVec 1 1 = 1 := by
      simp [basisVec]
    rw [he, mul_one]
    exact fun h => ht (by linarith)
  have hm : MeasurableSet {p : E3 × ℝ | (p.1 + p.2 • basisVec 1) 1 ≠ c} := by
    have hc : Continuous (fun p : E3 × ℝ => (p.1 + p.2 • basisVec 1) 1) :=
      sheetY.continuous.comp
        (continuous_fst.add (continuous_snd.smul continuous_const))
    exact (isClosed_eq hc continuous_const).isOpen_compl.measurableSet
  have hs : ∀ᵐ t : ℝ, ∀ᵐ x : E3, (x + t • basisVec 1) 1 ≠ c :=
    (Measure.ae_ae_comm
      (p := fun (x : E3) (t : ℝ) => (x + t • basisVec 1) 1 ≠ c) hm).mp hf
  obtain ⟨t, ht⟩ := hs.exists
  have hp := (measurePreserving_add_right (volume : Measure E3)
    (-(t • basisVec 1))).quasiMeasurePreserving.ae ht
  filter_upwards [hp] with x hx
  simpa using hx
private lemma sheet_fract_ae_ne (c : ℝ) :
    ∀ᵐ x : E3, Int.fract (x 1) ≠ c := by
  have hall : ∀ᵐ x : E3, ∀ n : ℤ, x 1 ≠ c + (n : ℝ) :=
    ae_all_iff.mpr fun n => sheet_coord_ae_ne (c + (n : ℝ))
  filter_upwards [hall] with x hx
  intro he
  apply hx ⌊x 1⌋
  unfold Int.fract at he
  linarith
private lemma sheet_good_ae (φ : ℝ) :
    ∀ᵐ x : E3, 0 < Int.fract (x 1) ∧ Int.fract (x 1) ≠ φ := by
  filter_upwards [sheet_fract_ae_ne 0, sheet_fract_ae_ne φ] with x hx hφ
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hx), hφ⟩
-- Away from the interfaces the profile is locally affine.
private lemma sheetWave_hasDerivAt {φ t : ℝ} (a b d k : ℝ)
    (ht : 0 < Int.fract t) (hne : Int.fract t ≠ φ) :
    HasDerivAt (fun r : ℝ => sheetWave φ a b (t + r * d) * k)
      (sheetSlope φ a b t * d * k) 0 := by
  let n : ℝ := (⌊t⌋ : ℝ)
  let f : ℝ → ℝ := fun r => t + r * d - n
  have hf : f 0 = Int.fract t := by
    change t + 0 * d - n = t - n
    rw [zero_mul, add_zero]
  have hd : HasDerivAt f d 0 := by
    simpa [f] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add t).sub_const n)
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ Ioo (0 : ℝ) 1 := by
    apply hd.continuousAt.eventually
    exact Ioo_mem_nhds (by rw [hf]; exact ht)
      (by rw [hf]; exact Int.fract_lt_one t)
  have hv : ∀ᶠ r in 𝓝 (0 : ℝ), Int.fract (t + r * d) = f r := by
    filter_upwards [hmem] with r hr
    change 0 < t + r * d - n ∧ t + r * d - n < 1 at hr
    have he : ⌊t + r * d⌋ = ⌊t⌋ := by
      rw [Int.floor_eq_iff]
      change n ≤ t + r * d ∧ t + r * d < n + 1
      constructor <;> linarith [hr.1, hr.2]
    unfold Int.fract
    rw [he]
  rcases lt_or_gt_of_ne hne with hl | hr
  · have hlt : ∀ᶠ r in 𝓝 (0 : ℝ), f r < φ := by
      change ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ Iio φ
      apply hd.continuousAt.eventually
      exact Iio_mem_nhds (by rw [hf]; exact hl)
    rw [sheetSlope, if_pos hl]
    apply ((hd.const_mul a).mul_const k).congr_of_eventuallyEq
    filter_upwards [hv, hlt] with r hfr hlt'
    simp only [sheetWave, sheetRamp, hfr, if_pos hlt']
  · have hgt : ∀ᶠ r in 𝓝 (0 : ℝ), φ < f r := by
      change ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ Ioi φ
      apply hd.continuousAt.eventually
      exact Ioi_mem_nhds (by rw [hf]; exact hr)
    rw [sheetSlope, if_neg (not_lt.mpr hr.le)]
    apply (((hd.sub_const 1).const_mul b).mul_const k).congr_of_eventuallyEq
    filter_upwards [hv, hgt] with r hfr hgt'
    simp only [sheetWave, sheetRamp, hfr, if_neg (not_lt.mpr hgt'.le)]
private lemma sheet_lineDeriv {φ a b : ℝ} (x : E3)
    (hx : 0 < Int.fract (x 1) ∧ Int.fract (x 1) ≠ φ) (i j : Fin 3) :
    lineDeriv ℝ (fun y => sheetU φ a b y i) x (basisVec j) = sheetG φ a b x i j := by
  change deriv
    (fun r : ℝ => sheetWave φ a b (x 1 + r * basisVec j 1) * basisVec 0 i) 0 =
      sheetSlope φ a b (x 1) * (basisVec 0 i * basisVec 1 j)
  rw [(sheetWave_hasDerivAt a b (basisVec j 1) (basisVec 0 i) hx.1 hx.2).deriv]
  have he : basisVec j 1 = basisVec 1 j := by
    fin_cases j <;> simp [basisVec]
  rw [he]
  ring
private lemma sheet_weak {φ a b : ℝ} {K : NNReal}
    (hu : LipschitzWith K (sheetU φ a b)) :
    IsWeakGrad (sheetU φ a b) (sheetG φ a b) := by
  let D : E3 → M3 := fun x =>
    Matrix.of fun i j => lineDeriv ℝ (fun y => sheetU φ a b y i) x (basisVec j)
  have hD : IsWeakGrad (sheetU φ a b) D := isWeakGrad_of_lipschitz hu
  have he (i j : Fin 3) :
      (fun x => D x i j) =ᵐ[volume] fun x => sheetG φ a b x i j := by
    filter_upwards [sheet_good_ae φ] with x hx
    exact sheet_lineDeriv x hx i j
  refine ⟨hD.locInt_u, ?_, ?_⟩
  · intro i j
    exact (hD.locInt_G i j).congr (he i j)
  · intro ψ hψ hc i j
    rw [hD.parts ψ hψ hc i j]
    congr 1
    apply integral_congr_ae
    filter_upwards [he i j] with x hx
    exact congrArg (fun z : ℝ => z * ψ x) hx
private lemma sheet_per_u (φ a b : ℝ) : IsPer cubeBasis (sheetU φ a b) := by
  intro m x
  simp only [sheetU, sheetWave, sheet_fract_periodic]
private lemma sheet_per_G (φ a b : ℝ) : IsPer cubeBasis (sheetG φ a b) := by
  intro m x
  simp only [sheetG, sheetSlope, sheet_fract_periodic]
private lemma sheet_finite :
    IsFiniteMeasure (volume.restrict (cell cubeBasis)) := by
  constructor
  simpa using (volume_cell_lt_top (b := cubeBasis))
private lemma sheet_h1 {φ a b : ℝ} (h0 : 0 < φ) (h1 : φ < 1)
    (hm : a * φ = b * (φ - 1)) :
    IsH1Per cubeBasis (sheetU φ a b) (sheetG φ a b) ∧ Continuous (sheetU φ a b) := by
  obtain ⟨K, hu⟩ := sheetU_lipschitz h0 h1 hm
  have hw := sheet_weak hu
  letI : IsFiniteMeasure (volume.restrict (cell cubeBasis)) := sheet_finite
  refine ⟨⟨hw, sheet_per_u φ a b, sheet_per_G φ a b, ?_, ?_⟩, hu.continuous⟩
  · intro i
    refine MemLp.of_bound
      ((hw.locInt_u i).aestronglyMeasurable.restrict)
      ((|a| + |b|) * |basisVec 0 i|) ?_
    apply Eventually.of_forall
    intro x
    change ‖sheetWave φ a b (x 1) * basisVec 0 i‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (sheetWave_bound h0 hm _) (abs_nonneg _)
  · intro i j
    refine MemLp.of_bound
      ((hw.locInt_G i j).aestronglyMeasurable.restrict)
      (|sheetShear a i j| + |sheetShear b i j|) ?_
    apply Eventually.of_forall
    intro x
    simp only [sheetG, sheetSlope, Real.norm_eq_abs]
    split
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
private lemma sheet_solenoidal (φ a b : ℝ) : IsSolenoidal (sheetG φ a b) := by
  apply Eventually.of_forall
  intro x
  exact sheetShear_trace _
private lemma sheet_tangent (φ a b gd : ℝ) (x : E3) :
    (mulV (sheetShear gd) x + sheetU φ a b x) 1 = 0 := by
  change (∑ j, sheetShear gd 1 j * x j) + sheetWave φ a b (x 1) * basisVec 0 1 = 0
  simp [sheetShear, outer, basisVec]
private lemma sheet_stress {μ φ lam gd a b c : ℝ}
    (ha : lam * μ * (gd + a) = c) (hb : μ * (gd + b) = c)
    (x : E3) (B : M3) :
    2 * sheetVisc μ φ lam x *
        frob (symPart (sheetShear gd + sheetG φ a b x)) (symPart B) =
      c * (B 0 1 + B 1 0) := by
  have he : sheetVisc μ φ lam x * (gd + sheetSlope φ a b (x 1)) = c := by
    unfold sheetVisc sheetSlope
    split
    · exact ha
    · exact hb
  unfold sheetG
  rw [sheetShear_add, sheetShear_pair, ← he]
  ring
private lemma sheet_equilibrium {μ φ lam gd a b c : ℝ}
    (ha : lam * μ * (gd + a) = c) (hb : μ * (gd + b) = c)
    {v : E3 → E3} {G : E3 → M3} (hv : IsH1Per cubeBasis v G) :
    ∫ x in cell cubeBasis, 2 * sheetVisc μ φ lam x *
      frob (symPart (sheetShear gd + sheetG φ a b x)) (symPart (G x)) = 0 := by
  have hpt (x : E3) := sheet_stress (φ := φ) ha hb x (G x)
  have h01 : Integrable (fun x => G x 0 1) (volume.restrict (cell cubeBasis)) :=
    MemLp.integrableOn_cell (hv.l2_G 0 1)
  have h10 : Integrable (fun x => G x 1 0) (volume.restrict (cell cubeBasis)) :=
    MemLp.integrableOn_cell (hv.l2_G 1 0)
  simp_rw [hpt]
  rw [integral_const_mul, integral_add h01 h10, hv.integral_grad_eq_zero 0 1,
    hv.integral_grad_eq_zero 1 0, add_zero, mul_zero]
private lemma sheet_dissipation {μ φ lam gd a b : ℝ}
    (ha : lam * μ * (gd + a) = muReuss μ φ lam * gd)
    (hb : μ * (gd + b) = muReuss μ φ lam * gd)
    (hu : IsH1Per cubeBasis (sheetU φ a b) (sheetG φ a b)) :
    (vol (cell cubeBasis))⁻¹ * (∫ x in cell cubeBasis,
        2 * sheetVisc μ φ lam x *
          frob (symPart (sheetShear gd + sheetG φ a b x))
            (symPart (sheetShear gd + sheetG φ a b x))) =
      2 * muReuss μ φ lam * frob (symPart (sheetShear gd)) (symPart (sheetShear gd)) := by
  letI : IsFiniteMeasure (volume.restrict (cell cubeBasis)) := sheet_finite
  have hpt (x : E3) :
      2 * sheetVisc μ φ lam x *
          frob (symPart (sheetShear gd + sheetG φ a b x))
            (symPart (sheetShear gd + sheetG φ a b x)) =
        (muReuss μ φ lam * gd) * (gd + sheetG φ a b x 0 1) := by
    rw [sheet_stress ha hb, Matrix.add_apply, Matrix.add_apply,
      sheetShear_01, sheetShear_10]
    have he : sheetG φ a b x 1 0 = 0 := sheetShear_10 _
    rw [he, zero_add, add_zero]
  have hi : Integrable (fun x => sheetG φ a b x 0 1)
      (volume.restrict (cell cubeBasis)) :=
    MemLp.integrableOn_cell (hu.l2_G 0 1)
  have hvol : vol (cell cubeBasis) ≠ 0 := (vol_cell_pos (b := cubeBasis)).ne'
  simp_rw [hpt]
  rw [integral_const_mul, integral_add (integrable_const gd) hi,
    hu.integral_grad_eq_zero 0 1, add_zero, setIntegral_const, smul_eq_mul,
    sheetShear_pair, sheetShear_01, sheetShear_10]
  change (vol (cell cubeBasis))⁻¹ *
      ((muReuss μ φ lam * gd) * (vol (cell cubeBasis) * gd)) =
    2 * muReuss μ φ lam * (gd * (gd + 0) / 2)
  field_simp [hvol]
  <;> ring
private lemma sheet_slopes {μ φ lam gd : ℝ} (hμ : 0 < μ) (h0 : 0 < φ)
    (h1 : φ < 1) (hl : 0 < lam) :
    ∃ a b : ℝ, a * φ = b * (φ - 1) ∧
      lam * μ * (gd + a) = muReuss μ φ lam * gd ∧
      μ * (gd + b) = muReuss μ φ lam * gd := by
  let c := muReuss μ φ lam * gd
  let a := c / (lam * μ) - gd
  let b := c / μ - gd
  have hd : 0 < 1 - φ + φ / lam :=
    add_pos (sub_pos.mpr h1) (div_pos h0 hl)
  have hc : c * (1 - φ + φ / lam) = μ * gd := by
    unfold c muReuss
    rw [if_neg hl.ne']
    calc
      μ / (1 - φ + φ / lam) * gd * (1 - φ + φ / lam) =
          (μ / (1 - φ + φ / lam) * (1 - φ + φ / lam)) * gd := by ring
      _ = μ * gd := by rw [div_mul_cancel₀ _ hd.ne']
  have ha : lam * μ * (gd + a) = c := by
    unfold a
    field_simp [hl.ne', hμ.ne']
    <;> ring
  have hb : μ * (gd + b) = c := by
    unfold b
    field_simp [hμ.ne']
    <;> ring
  refine ⟨a, b, ?_, ha, hb⟩
  have he : c * (φ / lam) = μ * (gd + a) * φ := by
    rw [← ha]
    field_simp [hl.ne']
    <;> ring
  rw [mul_add, he, ← hb] at hc
  apply mul_left_cancel₀ hμ.ne'
  linarith
/-- Layers parallel to the flow plane in simple shear `γ y e_x`: a periodic Lipschitz fluctuation solves the
Stokes equation of the two-phase medium weakly, does not cross the flat interfaces, and its mean dissipation
per volume is `2 μ_Reuss |E|²`. So the floor of Reuss is attained. -/
theorem thm3_iii_sheet {μ φ lam gd : ℝ} (hμ : 0 < μ) (h0 : 0 < φ) (h1 : φ < 1) (hl : 0 < lam)
    (hgd : 0 < gd) :
    let L : M3 := gd • outer (basisVec 0) (basisVec 1)
    ∃ (ut : E3 → E3) (Gt : E3 → M3), IsH1Per cubeBasis ut Gt ∧ IsSolenoidal Gt ∧ Continuous ut ∧
      (∀ x, (mulV L x + ut x) 1 = 0) ∧
      (∀ v G, IsH1Per cubeBasis v G → IsSolenoidal G →
        ∫ x in cell cubeBasis, 2 * sheetVisc μ φ lam x * frob (symPart (L + Gt x)) (symPart (G x)) = 0) ∧
      (vol (cell cubeBasis))⁻¹ * (∫ x in cell cubeBasis,
          2 * sheetVisc μ φ lam x * frob (symPart (L + Gt x)) (symPart (L + Gt x))) =
        2 * muReuss μ φ lam * frob (symPart L) (symPart L) := by
  intro L
  obtain ⟨a, b, hm, ha, hb⟩ := sheet_slopes (gd := gd) hμ h0 h1 hl
  obtain ⟨hu, hc⟩ := sheet_h1 h0 h1 hm
  refine ⟨sheetU φ a b, sheetG φ a b, hu, sheet_solenoidal φ a b, hc,
    sheet_tangent φ a b gd, ?_, ?_⟩
  · intro v G hv _
    exact sheet_equilibrium ha hb hv
  · exact sheet_dissipation ha hb hu
end SuspensionViscosity