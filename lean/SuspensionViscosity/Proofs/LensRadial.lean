-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs

/-!
# Integrals over the lens and its caps in the distance from the axis
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Gap

variable (g : Gap)

private lemma inner_n : ⟪g.n, g.n⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, g.n_unit, one_pow]

private lemma rad_n (x : E3) : ⟪g.rad x, g.n⟫ = 0 := by
  rw [rad, inner_sub_left, real_inner_smul_left, g.inner_n, mul_one]
  exact sub_self _

private lemma n_rad (x : E3) : ⟪g.n, g.rad x⟫ = 0 := by
  rw [real_inner_comm, g.rad_n]

private lemma r_nonneg (x : E3) : 0 ≤ g.r x :=
  norm_nonneg _

private lemma continuous_z : Continuous g.z := by
  unfold z
  fun_prop

private lemma continuous_r : Continuous g.r := by
  unfold r rad z
  fun_prop

private lemma continuous_zi : Continuous g.zi := by
  unfold zi
  fun_prop

private lemma continuous_zj : Continuous g.zj := by
  unfold zj
  fun_prop

private lemma norm_sq_axial (x : E3) (t : ℝ) :
    ‖g.rad x + t • g.n‖ ^ 2 = g.r x ^ 2 + t ^ 2 := by
  have hr : ⟪g.rad x, g.rad x⟫ = g.r x ^ 2 := real_inner_self_eq_norm_sq _
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, g.rad_n, g.n_rad, g.inner_n, hr]
  ring

private lemma sqrt_le_radius {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Real.sqrt (a ^ 2 - s ^ 2) ≤ a := by
  calc
    Real.sqrt (a ^ 2 - s ^ 2) ≤ Real.sqrt (a ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    _ = a := Real.sqrt_sq ha.le

private lemma heights_order (s : ℝ) : -g.zi s ≤ g.zj s := by
  unfold zi zj
  linarith [g.h_pos, sqrt_le_radius g.ai_pos s, sqrt_le_radius g.aj_pos s]

private lemma sqrt_deriv {a s : ℝ} (h : 0 < a ^ 2 - s ^ 2) :
    HasDerivAt (fun y : ℝ => Real.sqrt (a ^ 2 - y ^ 2))
      (-(s / Real.sqrt (a ^ 2 - s ^ 2))) s := by
  have hd : HasDerivAt (fun y : ℝ => a ^ 2 - y ^ 2) (0 - 2 * s) s := by
    convert (hasDerivAt_const s (a ^ 2)).sub ((hasDerivAt_id' s).pow 2) using 1
    <;> norm_num
  have hn := (Real.sqrt_pos.mpr h).ne'
  convert hd.sqrt h.ne' using 1
  <;> field_simp
  <;> ring

private def planeRadius (y : ℝ × ℝ) : ℝ :=
  Real.sqrt (y.1 ^ 2 + y.2 ^ 2)

private lemma inner_sum (u v : E3) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma rotate_axis (n : E3) (hn : ‖n‖ = 1) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3, ∀ x : E3, A x 0 = ⟪x, n⟫ := by
  let e : E3 := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  have he (x : E3) : ⟪x, e⟫ = x 0 := by
    rw [inner_sum, Fin.sum_univ_three]
    simp [e]
  have hee : ⟪e, e⟫ = 1 := he e
  have hnn : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  let K := Submodule.span ℝ ({n + e} : Set E3)
  have hp : K.reflection (n + e) = n + e := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.subset_span (Set.mem_singleton _)
  have hm : K.reflection (n - e) = -(n - e) := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hee, hnn]
    rw [real_inner_comm n e]
    ring
  rw [map_add] at hp
  rw [map_sub] at hm
  have hs : K.reflection n = e := by
    calc
      K.reflection n = (1 / 2 : ℝ) •
          ((K.reflection n + K.reflection e) +
            (K.reflection n - K.reflection e)) := by module
      _ = e := by
        rw [hp, hm]
        module
  refine ⟨K.reflection, ?_⟩
  intro x
  exact (he (K.reflection x)).symm.trans
    ((congrArg (fun y : E3 => ⟪K.reflection x, y⟫) hs.symm).trans
      (K.reflection.inner_map_map x n))

open MeasureTheory.Measure in
private lemma cartesian_volume (A : E3 ≃ₗᵢ[ℝ] E3) (p : E3) :
    ∃ T : E3 ≃ᵐ ((ℝ × ℝ) × ℝ), MeasurePreserving T volume volume ∧
      ∀ x, T x = ((A (x - p) 1, A (x - p) 2), A (x - p) 0) := by
  let U : E3 ≃ᵐ E3 :=
    { toFun := fun x => A (x - p)
      invFun := fun y => A.symm y + p
      left_inv := by intro x; simp
      right_inv := by intro y; simp
      measurable_toFun := (A.continuous.comp
        (continuous_id.sub continuous_const)).measurable
      measurable_invFun := (A.symm.continuous.add continuous_const).measurable }
  have hU : MeasurePreserving U volume volume := by
    change MeasurePreserving (fun x => A (x - p)) volume volume
    simp only [sub_eq_add_neg]
    exact A.measurePreserving.comp (measurePreserving_add_right volume (-p))
  let V : E3 ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (PiLp.volume_preserving_ofLp (Fin 3)).measurable
      measurable_invFun := (PiLp.volume_preserving_toLp (Fin 3)).measurable }
  have hV : MeasurePreserving V volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let W := MeasurableEquiv.piFinSuccAbove (n := 2) (fun _ => ℝ) 0
  have hW : MeasurePreserving W volume volume :=
    volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0
  let D := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hD : MeasurePreserving D volume volume :=
    volume_preserving_piFinTwo (fun _ => ℝ)
  let B : (ℝ × (Fin 2 → ℝ)) ≃ᵐ ((ℝ × ℝ) × ℝ) :=
    (MeasurableEquiv.prodComm :
      (ℝ × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × ℝ)).trans
      (D.prodCongr (MeasurableEquiv.refl ℝ))
  have hB : MeasurePreserving B volume volume := by
    refine ⟨B.measurable, ?_⟩
    change Measure.map B ((volume : Measure ℝ).prod volume) =
      (volume : Measure (ℝ × ℝ)).prod volume
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.map_apply B.measurable (hs.prod ht)]
    have he : B ⁻¹' (s ×ˢ t) = t ×ˢ (D ⁻¹' s) := by
      ext y
      change (D y.2 ∈ s ∧ y.1 ∈ t) ↔ (y.1 ∈ t ∧ D y.2 ∈ s)
      exact and_comm
    rw [he, Measure.prod_prod, hD.measure_preimage hs.nullMeasurableSet, mul_comm]
  refine ⟨((U.trans V).trans W).trans B, hB.comp (hW.comp (hV.comp hU)), ?_⟩
  intro x
  rfl

private lemma cylinder_coordinates :
    ∃ T : E3 ≃ᵐ ((ℝ × ℝ) × ℝ), MeasurePreserving T volume volume ∧
      (∀ x, planeRadius (T x).1 = g.r x) ∧ (∀ x, (T x).2 = g.z x) := by
  obtain ⟨A, hA⟩ := rotate_axis g.n g.n_unit
  obtain ⟨T, hT, ht⟩ := cartesian_volume A g.p
  have hsq (v : E3) : v 1 ^ 2 + v 2 ^ 2 + v 0 ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum, Fin.sum_univ_three]
    ring
  refine ⟨T, hT, ?_, ?_⟩
  · intro x
    have hx : ‖x - g.p‖ ^ 2 = g.r x ^ 2 + ⟪x - g.p, g.n⟫ ^ 2 := by
      simpa only [rad, sub_add_cancel, z] using g.norm_sq_axial x (g.z x)
    have hm := hsq (A (x - g.p))
    rw [hA, A.norm_map, hx] at hm
    rw [ht x]
    exact (congrArg Real.sqrt (add_right_cancel hm)).trans
      (Real.sqrt_sq (g.r_nonneg x))
  · intro x
    rw [ht x]
    exact hA (x - g.p)

private lemma restrict_open (a b : ℝ) :
    (volume : Measure ℝ).restrict (Ioo a b) = volume.restrict (Ioc a b) := by
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

private lemma plane_radial (F : ℝ → ℝ) :
    (∫ y : ℝ × ℝ, F (planeRadius y)) =
      ∫ s in Ioi (0 : ℝ), 2 * Real.pi * s * F s := by
  rw [← integral_comp_polarCoord_symm]
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have he : ∀ p ∈ S, planeRadius (polarCoord.symm p) = p.1 := by
    intro p hp
    change Real.sqrt ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) = p.1
    have h : 0 < p.1 := hp.1
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by
      linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2]
    exact Real.sqrt_sq h.le
  calc
    _ = ∫ p in S, (p.1 * F p.1) * (1 : ℝ) := by
      apply setIntegral_congr_fun hS
      intro p hp
      simp only [he p hp, smul_eq_mul, mul_one]
    _ = (∫ s in Ioi (0 : ℝ), s * F s) *
        (∫ _t in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      unfold S
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod_mul (fun s : ℝ => s * F s) (fun _ : ℝ => (1 : ℝ))
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
        ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with s
      ring

/-- Volume integral over the lens of a function of `r` and `z`. -/
theorem lens_integral_radial (f : ℝ → ℝ → ℝ)
    (hf : IntegrableOn (fun x => f (g.r x) (g.z x)) g.lens volume) :
    ∫ x in g.lens, f (g.r x) (g.z x) =
      ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * ∫ zt in (-g.zi s)..(g.zj s), f s zt := by
  obtain ⟨T, hT, hr, hz⟩ := g.cylinder_coordinates
  have hl : MeasurableSet g.lens := by
    exact (measurableSet_lt g.continuous_r.measurable measurable_const).inter
      ((measurableSet_lt ((g.continuous_zi.comp g.continuous_r).neg.measurable)
        g.continuous_z.measurable).inter
        (measurableSet_lt g.continuous_z.measurable
          (g.continuous_zj.comp g.continuous_r).measurable))
  let K : (ℝ × ℝ) × ℝ → ℝ := fun y =>
    (Iio g.R).indicator (fun s =>
      (Ioo (-g.zi s) (g.zj s)).indicator (f s) y.2) (planeRadius y.1)
  let L : ℝ → ℝ := fun s => ∫ t in (-g.zi s)..(g.zj s), f s t
  have he : g.lens.indicator (fun x => f (g.r x) (g.z x)) = K ∘ T := by
    funext x
    by_cases h : g.r x < g.R
    · simp [K, Function.comp, hr, hz, Set.indicator, lens, h]
    · simp [K, Function.comp, hr, hz, Set.indicator, lens, h]
  have hk : Integrable K volume := by
    have hi : Integrable (K ∘ T) volume := by
      rw [← he]
      exact (integrable_indicator_iff hl).mpr hf
    have hs : MeasurePreserving T.symm volume volume := hT.symm
    simpa only [Function.comp_def, T.apply_symm_apply] using
      (hs.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hk' : Integrable K (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hk
  have hs : ∀ y : ℝ × ℝ,
      (∫ t : ℝ, K (y, t)) = (Iio g.R).indicator L (planeRadius y) := by
    intro y
    by_cases h : planeRadius y < g.R
    · have hm : planeRadius y ∈ Iio g.R := h
      simp only [K, Set.indicator_of_mem hm]
      rw [integral_indicator measurableSet_Ioo, restrict_open]
      exact (intervalIntegral.integral_of_le (g.heights_order (planeRadius y))).symm
    · have hm : planeRadius y ∉ Iio g.R := h
      simp [K, hm]
  calc
    _ = ∫ y, K y := by
      rw [← integral_indicator hl, he]
      exact hT.integral_comp T.measurableEmbedding K
    _ = ∫ y : ℝ × ℝ, ∫ t : ℝ, K (y, t) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod K hk'
    _ = ∫ y : ℝ × ℝ, (Iio g.R).indicator L (planeRadius y) := by
      simp_rw [hs]
    _ = ∫ s in Ioi (0 : ℝ), 2 * Real.pi * s * (Iio g.R).indicator L s :=
      plane_radial _
    _ = ∫ s in Ioi (0 : ℝ),
        (Iio g.R).indicator (fun s => 2 * Real.pi * s * L s) s := by
      apply integral_congr_ae
      filter_upwards with s
      by_cases h : s ∈ Iio g.R <;> simp [h]
    _ = _ := by
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have hi : Iio g.R ∩ Ioi (0 : ℝ) = Ioo 0 g.R := by
        ext s
        simp [and_comm]
      rw [hi, restrict_open]
      exact (intervalIntegral.integral_of_le g.R_pos.le).symm

private lemma continuous_planeRadius : Continuous planeRadius := by
  unfold planeRadius
  fun_prop

private lemma planeRadius_sq (y : ℝ × ℝ) :
    planeRadius y ^ 2 = y.1 ^ 2 + y.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private def heightSlice (S : Set ℝ) : Set (ℝ × ℝ) :=
  {y | planeRadius y ∈ Ioo 0 1 ∧ y.1 / planeRadius y ∈ S}

private def upperSlice (S : Set ℝ) : Set (ℝ × ℝ) :=
  {y | 0 < y.2} ∩ heightSlice S

private def liftedSlice (S : Set ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {y | (y.2, planeRadius y.1) ∈ heightSlice S}

private lemma measurable_heightSlice (S : Set ℝ) (hS : MeasurableSet S) :
    MeasurableSet (heightSlice S) :=
  (measurableSet_Ioo.preimage continuous_planeRadius.measurable).inter
    (hS.preimage (measurable_fst.div continuous_planeRadius.measurable))

private lemma measurable_liftedSlice (S : Set ℝ) (hS : MeasurableSet S) :
    MeasurableSet (liftedSlice S) :=
  (measurable_heightSlice S hS).preimage
    (continuous_snd.prodMk (continuous_planeRadius.comp continuous_fst)).measurable

private lemma angular_integral (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ θ in Ioo (0 : ℝ) Real.pi,
      Real.sin θ * S.indicator (fun _ => (1 : ℝ)) (Real.cos θ)) =
      (volume (S ∩ Ioo (-1 : ℝ) 1)).toReal := by
  let F := S.indicator (fun _ => (1 : ℝ))
  have hr (a b : ℝ) :
      (volume : Measure ℝ).restrict (Ioo a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have him : Real.cos '' Icc 0 Real.pi = Icc (-1 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨θ, _, rfl⟩
      exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    · intro ht
      exact ⟨Real.arccos t, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
        Real.cos_arccos ht.1 ht.2⟩
  have hd : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      HasDerivWithinAt Real.cos (-Real.sin θ) (Icc 0 Real.pi) θ :=
    fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt
  calc
    _ = ∫ θ in Icc (0 : ℝ) Real.pi, |-Real.sin θ| • F (Real.cos θ) := by
      rw [hr]
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ hθ
      change Real.sin θ * F (Real.cos θ) = |-Real.sin θ| • F (Real.cos θ)
      rw [abs_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2), smul_eq_mul]
    _ = ∫ t in Icc (-1 : ℝ) 1, F t := by
      rw [← him]
      exact (integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd
        Real.strictAntiOn_cos.injOn F).symm
    _ = _ := by
      unfold F
      rw [← hr, integral_indicator hS, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def, Measure.restrict_apply hS]

private lemma upperSlice_polar (S : Set ℝ) (hS : MeasurableSet S) :
    (∫ y : ℝ × ℝ, (upperSlice S).indicator
      (fun p => 2 * Real.pi * p.2) y) =
      2 * Real.pi / 3 * (volume (S ∩ Ioo (-1 : ℝ) 1)).toReal := by
  let F : ℝ → ℝ := fun r => 2 * Real.pi * r ^ 2
  let L : ℝ → ℝ := fun θ =>
    Real.sin θ * S.indicator (fun _ => (1 : ℝ)) (Real.cos θ)
  let P : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hP : MeasurableSet P := measurableSet_Ioi.prod measurableSet_Ioo
  have hf : (∫ r in Ioo (0 : ℝ) 1, F r) = 2 * Real.pi / 3 := by
    unfold F
    rw [restrict_open, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    <;> ring
  have hl : (∫ θ in Ioo (0 : ℝ) Real.pi, L θ) =
      (volume (S ∩ Ioo (-1 : ℝ) 1)).toReal :=
    angular_integral S hS
  calc
    _ = ∫ y in P, (Iio (1 : ℝ)).indicator F y.1 *
        (Ioi (0 : ℝ)).indicator L y.2 := by
      rw [← integral_comp_polarCoord_symm]
      apply setIntegral_congr_fun hP
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      change 0 < r at hr
      change -Real.pi < θ ∧ θ < Real.pi at hθ
      have hs : 0 < r * Real.sin θ ↔ 0 < θ := by
        rw [mul_pos_iff_of_pos_left hr]
        constructor
        · intro h
          by_contra! hn
          have hneg := Real.sin_nonneg_of_nonneg_of_le_pi
            (neg_nonneg.mpr hn) (by linarith [hθ.1] : -θ ≤ Real.pi)
          rw [Real.sin_neg] at hneg
          linarith
        · intro h
          exact Real.sin_pos_of_pos_of_lt_pi h hθ.2
      have hp : planeRadius (r * Real.cos θ, r * Real.sin θ) = r := by
        change Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r
        rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ]
        exact Real.sqrt_sq hr.le
      have hm : (r * Real.cos θ, r * Real.sin θ) ∈ upperSlice S ↔
          0 < θ ∧ r < 1 ∧ Real.cos θ ∈ S := by
        change (0 < r * Real.sin θ ∧
          planeRadius (r * Real.cos θ, r * Real.sin θ) ∈ Ioo 0 1 ∧
          r * Real.cos θ / planeRadius (r * Real.cos θ, r * Real.sin θ) ∈ S) ↔ _
        rw [hs, hp, mul_div_cancel_left₀ _ hr.ne']
        simp [hr]
      change r * (upperSlice S).indicator (fun p => 2 * Real.pi * p.2)
        (r * Real.cos θ, r * Real.sin θ) =
        (Iio (1 : ℝ)).indicator F r * (Ioi (0 : ℝ)).indicator L θ
      by_cases h₁ : 0 < θ <;> by_cases h₂ : r < 1 <;>
        by_cases h₃ : Real.cos θ ∈ S <;>
        simp [Set.indicator, hm, h₁, h₂, h₃, F, L] <;> ring
    _ = (∫ r in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator F r) *
        (∫ θ in Ioo (-Real.pi) Real.pi, (Ioi (0 : ℝ)).indicator L θ) := by
      unfold P
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod_mul ((Iio (1 : ℝ)).indicator F)
        ((Ioi (0 : ℝ)).indicator L)
    _ = _ := by
      rw [integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio,
        integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi]
      have hi : Iio (1 : ℝ) ∩ Ioi 0 = Ioo 0 1 := by
        ext r
        simp [and_comm]
      have hj : Ioi (0 : ℝ) ∩ Ioo (-Real.pi) Real.pi = Ioo 0 Real.pi := by
        ext θ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, by linarith [h.1, Real.pi_pos], h.2⟩
      rw [hi, hj, hf, hl]

private lemma liftedSlice_volume (S : Set ℝ) (hS : MeasurableSet S)
    (hfin : volume (liftedSlice S) ≠ ⊤) :
    (volume (liftedSlice S)).toReal =
      2 * Real.pi / 3 * (volume (S ∩ Ioo (-1 : ℝ) 1)).toReal := by
  let J := (liftedSlice S).indicator (fun _ => (1 : ℝ))
  let K := (upperSlice S).indicator (fun p => 2 * Real.pi * p.2)
  have hL := measurable_liftedSlice S hS
  have hU : MeasurableSet (upperSlice S) :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurable_heightSlice S hS)
  have hJ : Integrable J (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hL).mpr (integrableOn_const hfin)
  have hK : Integrable K (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    apply (integrable_indicator_iff hU).mpr
    have hc : Continuous (fun p : ℝ × ℝ => 2 * Real.pi * p.2) := by
      fun_prop
    apply (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).mono_set
    intro y hy
    have ht : planeRadius y < 1 := hy.2.1.2
    have hn : 0 ≤ planeRadius y := Real.sqrt_nonneg _
    have hs : y.1 ^ 2 + y.2 ^ 2 < 1 := by
      nlinarith [planeRadius_sq y]
    constructor <;> constructor <;>
      nlinarith [sq_nonneg y.1, sq_nonneg y.2,
        sq_nonneg (y.1 - 1), sq_nonneg (y.1 + 1),
        sq_nonneg (y.2 - 1), sq_nonneg (y.2 + 1)]
  have hsec (t : ℝ) :
      (∫ y : ℝ × ℝ, J (y, t)) = ∫ r : ℝ, K (t, r) := by
    let G : ℝ → ℝ := fun r =>
      (heightSlice S).indicator (fun _ => (1 : ℝ)) (t, r)
    change (∫ y : ℝ × ℝ, G (planeRadius y)) = _
    rw [plane_radial G, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r <;> by_cases hm : (t, r) ∈ heightSlice S <;>
      simp [K, G, upperSlice, Set.indicator, hr, hm]
  calc
    _ = ∫ y : (ℝ × ℝ) × ℝ, J y := by
      unfold J
      rw [integral_indicator hL, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real_def]
    _ = ∫ t : ℝ, ∫ y : ℝ × ℝ, J (y, t) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_symm J hJ
    _ = ∫ t : ℝ, ∫ r : ℝ, K (t, r) := by
      simp_rw [hsec]
    _ = ∫ y : ℝ × ℝ, K y := by
      rw [Measure.volume_eq_prod]
      exact (integral_prod K hK).symm
    _ = _ := upperSlice_polar S hS

open scoped Pointwise in
private lemma sphere_cone (n : E3) (S : Set ℝ) :
    Ioo (0 : ℝ) 1 • ((fun w : Metric.sphere (0 : E3) 1 => (w : E3)) ''
      ((fun w : Metric.sphere (0 : E3) 1 => ⟪(w : E3), n⟫) ⁻¹' S)) =
      {x : E3 | ‖x‖ ∈ Ioo 0 1 ∧ ⟪x, n⟫ / ‖x‖ ∈ S} := by
  rw [← image2_smul]
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : ‖(w : E3)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using w.property
    change ‖r • (w : E3)‖ ∈ Ioo 0 1 ∧
      ⟪r • (w : E3), n⟫ / ‖r • (w : E3)‖ ∈ S
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hw', mul_one,
      real_inner_smul_left, mul_div_cancel_left₀ _ hr.1.ne']
    exact ⟨hr, hw⟩
  · rintro ⟨hx, hs⟩
    have hn : ‖x‖ ≠ 0 := hx.1.ne'
    let w : Metric.sphere (0 : E3) 1 :=
      ⟨‖x‖⁻¹ • x, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx.1), inv_mul_cancel₀ hn]⟩
    refine ⟨‖x‖, hx, (w : E3), ⟨w, ?_, rfl⟩, smul_inv_smul₀ hn x⟩
    change ⟪‖x‖⁻¹ • x, n⟫ ∈ S
    rw [real_inner_smul_left, inv_mul_eq_div]
    exact hs

private lemma sphere_height_map (n : E3) (hn : ‖n‖ = 1) :
    Measure.map (fun w : Metric.sphere (0 : E3) 1 => ⟪(w : E3), n⟫)
      ((volume : Measure E3).toSphere) =
      ENNReal.ofReal (2 * Real.pi) •
        (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  obtain ⟨A, hA⟩ := rotate_axis n hn
  obtain ⟨T, hT, ht⟩ := cartesian_volume A 0
  have hz (x : E3) : (T x).2 = ⟪x, n⟫ := by
    rw [ht, sub_zero]
    exact hA x
  have hr (x : E3) :
      planeRadius ((T x).2, planeRadius (T x).1) = ‖x‖ := by
    rw [ht, sub_zero]
    change Real.sqrt ((A x 0) ^ 2 + planeRadius (A x 1, A x 2) ^ 2) = ‖x‖
    rw [planeRadius_sq]
    have he : (A x 0) ^ 2 + ((A x 1) ^ 2 + (A x 2) ^ 2) = ‖x‖ ^ 2 := by
      calc
        _ = ⟪A x, A x⟫ := by
          rw [inner_sum, Fin.sum_univ_three]
          ring
        _ = _ := by rw [real_inner_self_eq_norm_sq, A.norm_map]
    change Real.sqrt ((A x 0) ^ 2 + ((A x 1) ^ 2 + (A x 2) ^ 2)) = ‖x‖
    rw [he, Real.sqrt_sq (norm_nonneg _)]
  have hm : Measurable (fun w : Metric.sphere (0 : E3) 1 => ⟪(w : E3), n⟫) := by
    apply Continuous.measurable
    fun_prop
  ext S hS
  have hL := measurable_liftedSlice S hS
  have he : {x : E3 | ‖x‖ ∈ Ioo 0 1 ∧ ⟪x, n⟫ / ‖x‖ ∈ S} =
      T ⁻¹' liftedSlice S := by
    ext x
    change (‖x‖ ∈ Ioo 0 1 ∧ ⟪x, n⟫ / ‖x‖ ∈ S) ↔
      (planeRadius ((T x).2, planeRadius (T x).1) ∈ Ioo 0 1 ∧
        (T x).2 / planeRadius ((T x).2, planeRadius (T x).1) ∈ S)
    rw [hr, hz]
  have hfin : volume (liftedSlice S) ≠ ⊤ := by
    rw [← hT.measure_preimage hL.nullMeasurableSet, ← he]
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (isCompact_closedBall (0 : E3) 1).measure_lt_top)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1.2.le
  have hfin' : volume (S ∩ Ioo (-1 : ℝ) 1) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hv := liftedSlice_volume S hS hfin
  have heq : 3 * (volume (liftedSlice S)).toReal =
      2 * Real.pi * (volume (S ∩ Ioo (-1 : ℝ) 1)).toReal := by
    rw [hv]
    ring
  have heq' := congrArg ENNReal.ofReal heq
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ENNReal.ofReal_toReal hfin'] at heq'
  have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [Measure.map_apply hm hS, Measure.toSphere_apply' _ (hm hS),
    sphere_cone, he, hT.measure_preimage hL.nullMeasurableSet,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, hdim]
  simpa using heq'

private lemma sphere_height (n : E3) (hn : ‖n‖ = 1) (F : ℝ → ℝ)
    (hF : Measurable F) :
    (∫ w : Metric.sphere (0 : E3) 1, F ⟪(w : E3), n⟫
      ∂((volume : Measure E3).toSphere)) =
      ∫ t in Ioo (-1 : ℝ) 1, 2 * Real.pi * F t := by
  let H : Metric.sphere (0 : E3) 1 → ℝ := fun w => ⟪(w : E3), n⟫
  have hH : Continuous H := by
    unfold H
    fun_prop
  calc
    _ = ∫ t, F t ∂(Measure.map H ((volume : Measure E3).toSphere)) :=
      (integral_map hH.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      unfold H
      rw [sphere_height_map n hn, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_const_mul]

private lemma cap_substitution (a : ℝ) (ha : 0 < a) (hR : g.R < a)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 g.R)) :
    a ^ 2 * (∫ t in (Real.sqrt (a ^ 2 - g.R ^ 2) / a)..1,
      2 * Real.pi * f (Real.sqrt (a ^ 2 - (a * t) ^ 2))) =
    ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
      (a / Real.sqrt (a ^ 2 - s ^ 2)) * f s := by
  let u : ℝ → ℝ := fun s => Real.sqrt (a ^ 2 - s ^ 2) / a
  let v : ℝ → ℝ := fun s => -(s / Real.sqrt (a ^ 2 - s ^ 2)) / a
  let k : ℝ → ℝ := fun t => 2 * Real.pi * f (Real.sqrt (a ^ 2 - (a * t) ^ 2))
  have hpos : ∀ s ∈ uIcc (0 : ℝ) g.R, 0 < a ^ 2 - s ^ 2 := by
    rw [uIcc_of_le g.R_pos.le]
    intro s hs
    nlinarith [hs.1, hs.2, g.R_pos]
  have hu : ∀ s ∈ uIcc (0 : ℝ) g.R, HasDerivAt u (v s) s := by
    intro s hs
    exact (sqrt_deriv (hpos s hs)).div_const a
  have hv : ContinuousOn v (uIcc (0 : ℝ) g.R) := by
    have hc : ContinuousOn (fun s : ℝ => Real.sqrt (a ^ 2 - s ^ 2))
        (uIcc 0 g.R) := by fun_prop
    exact ((continuousOn_id.div hc
      (fun s hs => (Real.sqrt_pos.mpr (hpos s hs)).ne')).neg).div_const a
  have hinv : ∀ s ∈ uIcc (0 : ℝ) g.R,
      Real.sqrt (a ^ 2 - (a * u s) ^ 2) = s := by
    intro s hs
    have hp := hpos s hs
    rw [uIcc_of_le g.R_pos.le] at hs
    have he : a * u s = Real.sqrt (a ^ 2 - s ^ 2) := by
      dsimp [u]
      field_simp
    rw [he, Real.sq_sqrt hp.le, sub_sub_cancel, Real.sqrt_sq hs.1]
  have hk : ContinuousOn k (u '' uIcc (0 : ℝ) g.R) := by
    have hm : MapsTo (fun t : ℝ => Real.sqrt (a ^ 2 - (a * t) ^ 2))
        (u '' uIcc (0 : ℝ) g.R) (Icc 0 g.R) := by
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hinv s hs]
      rwa [uIcc_of_le g.R_pos.le] at hs
    exact continuousOn_const.mul (hf.comp (by fun_prop) hm)
  have hchange :
      (∫ s in (0 : ℝ)..g.R, k (u s) * v s) = ∫ t in u 0..u g.R, k t := by
    exact intervalIntegral.integral_comp_mul_deriv' hu hv hk
  have hu0 : u 0 = 1 := by
    simp [u, Real.sqrt_sq ha.le, ha.ne']
  calc
    _ = a ^ 2 * (-(∫ t in u 0..u g.R, k t)) := by
      rw [hu0, ← intervalIntegral.integral_symm]
    _ = a ^ 2 * (-(∫ s in (0 : ℝ)..g.R, k (u s) * v s)) := by
      rw [hchange]
    _ = _ := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only [k, v]
      rw [hinv s hs]
      have hn := (Real.sqrt_pos.mpr (hpos s hs)).ne'
      field_simp
      <;> ring

private lemma cap_aux (c N : E3) (a : ℝ) (C : Set E3)
    (ha : 0 < a) (hR : g.R < a) (hN : ‖N‖ = 1)
    (hp : ∀ x, g.r x ^ 2 + ⟪x - c, N⟫ ^ 2 = ‖x - c‖ ^ 2)
    (he : ∀ x, x ∈ C ↔ g.r x < g.R ∧
      ⟪x - c, N⟫ = Real.sqrt (a ^ 2 - g.r x ^ 2))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 g.R)) :
    sphereInt c a (C.indicator fun x => f (g.r x)) =
      ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
        (a / Real.sqrt (a ^ 2 - s ^ 2)) * f s := by
  let b := Real.sqrt (a ^ 2 - g.R ^ 2) / a
  let F : ℝ → ℝ := fun t => f (Real.sqrt (a ^ 2 - (a * t) ^ 2))
  have haR : 0 < a ^ 2 - g.R ^ 2 := by nlinarith [g.R_pos]
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) ha.le
  have hb1 : b ≤ 1 := by
    exact (div_le_iff₀ ha).mpr (by simpa using sqrt_le_radius ha g.R)
  have hfun :
      (fun w : Metric.sphere (0 : E3) 1 =>
        C.indicator (fun x => f (g.r x)) (c + a • (w : E3))) =
      (fun w : Metric.sphere (0 : E3) 1 =>
        (Ioi b).indicator F ⟪(w : E3), N⟫) := by
    funext w
    let x := c + a • (w : E3)
    let t := ⟪(w : E3), N⟫
    have hw : ‖(w : E3)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using w.property
    have hx : x - c = a • (w : E3) := by
      dsimp [x]
      abel
    have ht : ⟪x - c, N⟫ = a * t := by
      rw [hx, real_inner_smul_left]
    have hn : ‖x - c‖ = a := by
      rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hw, mul_one]
    have hsq := hp x
    rw [ht, hn] at hsq
    have hr := g.r_nonneg x
    have hinv : Real.sqrt (a ^ 2 - (a * t) ^ 2) = g.r x := by
      rw [show a ^ 2 - (a * t) ^ 2 = g.r x ^ 2 by linarith, Real.sqrt_sq hr]
    have hiff : x ∈ C ↔ t ∈ Ioi b := by
      rw [he x, ht, mem_Ioi]
      dsimp only [b]
      rw [div_lt_iff₀ ha, mul_comm t a]
      constructor
      · rintro ⟨hrR, ht'⟩
        have ht0 : 0 ≤ a * t := by rw [ht']; positivity
        have hb' := Real.sq_sqrt haR.le
        have hb0 := Real.sqrt_nonneg (a ^ 2 - g.R ^ 2)
        nlinarith [g.R_pos]
      · intro h
        have ht0 : 0 ≤ a * t :=
          (Real.sqrt_nonneg _).trans h.le
        have hb' := Real.sq_sqrt haR.le
        have hb0 := Real.sqrt_nonneg (a ^ 2 - g.R ^ 2)
        constructor
        · nlinarith [g.R_pos]
        · rw [show a ^ 2 - g.r x ^ 2 = (a * t) ^ 2 by linarith,
            Real.sqrt_sq ht0]
    change C.indicator (fun x => f (g.r x)) x = (Ioi b).indicator F t
    by_cases h : x ∈ C
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
      dsimp only [F]
      rw [hinv]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
  have hF : Measurable ((Ioi b).indicator F) := by
    let u : ℝ → ℝ := fun t => min g.R (Real.sqrt (a ^ 2 - (a * t) ^ 2))
    have hu : Continuous u := by
      unfold u
      fun_prop
    have hm : MapsTo u univ (Icc 0 g.R) := fun t _ =>
      ⟨le_min g.R_pos.le (Real.sqrt_nonneg _), min_le_left _ _⟩
    have hc : Continuous (f ∘ u) :=
      continuousOn_univ.mp (hf.comp hu.continuousOn hm)
    have heq : (Ioi b).indicator F = (Ioi b).indicator (f ∘ u) := by
      funext t
      by_cases ht : t ∈ Ioi b
      · have ht' : Real.sqrt (a ^ 2 - g.R ^ 2) < a * t := by
          rw [mul_comm a t]
          exact (div_lt_iff₀ ha).mp ht
        have hle : Real.sqrt (a ^ 2 - (a * t) ^ 2) ≤ g.R := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨g.R_pos.le, ?_⟩
          have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht'.le 2
          rw [Real.sq_sqrt haR.le] at hs
          linarith
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        simp only [F, Function.comp_apply, u, min_eq_right hle]
      · simp [ht]
    rw [heq]
    exact hc.measurable.indicator measurableSet_Ioi
  unfold sphereInt
  rw [hfun, sphere_height N hN _ hF]
  have hind :
      (fun t => 2 * Real.pi * (Ioi b).indicator F t) =
      (Ioi b).indicator (fun t => 2 * Real.pi * F t) := by
    funext t
    by_cases h : t ∈ Ioi b <;> simp [h]
  rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hi : Ioi b ∩ Ioo (-1 : ℝ) 1 = Ioo b 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
  rw [hi, restrict_open, ← intervalIntegral.integral_of_le hb1]
  exact g.cap_substitution a ha hR f hf

/-- Surface integrals over the two caps of a function of `r`. -/
theorem cap_integral_radial (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 g.R)) :
    sphereInt g.ci g.ai (g.capi.indicator fun x => f (g.r x)) =
      ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * (g.ai / Real.sqrt (g.ai ^ 2 - s ^ 2)) * f s ∧
    sphereInt g.cj g.aj (g.capj.indicator fun x => f (g.r x)) =
      ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * (g.aj / Real.sqrt (g.aj ^ 2 - s ^ 2)) * f s := by
  have hi (x : E3) : ⟪x - g.ci, g.n⟫ = g.z x + (g.h / 2 + g.ai) := by
    rw [ci, show x - (g.p - (g.h / 2 + g.ai) • g.n) =
      (x - g.p) + (g.h / 2 + g.ai) • g.n by abel,
      inner_add_left, real_inner_smul_left, g.inner_n, mul_one]
    rfl
  have hj (x : E3) : ⟪x - g.cj, -g.n⟫ = (g.h / 2 + g.aj) - g.z x := by
    rw [cj, show x - (g.p + (g.h / 2 + g.aj) • g.n) =
      (x - g.p) - (g.h / 2 + g.aj) • g.n by abel,
      inner_neg_right, inner_sub_left, real_inner_smul_left, g.inner_n, mul_one]
    unfold z
    ring
  constructor
  · refine g.cap_aux g.ci g.n g.ai g.capi g.ai_pos g.R_lt_ai g.n_unit ?_ ?_ f hf
    · intro x
      rw [hi]
      have he : x - g.ci = g.rad x + (g.z x + (g.h / 2 + g.ai)) • g.n := by
        unfold ci rad
        module
      rw [he, g.norm_sq_axial]
    · intro x
      rw [hi]
      change (g.r x < g.R ∧ g.z x = -g.zi (g.r x)) ↔ _
      unfold zi
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h, by linarith⟩
      · rintro ⟨h, h'⟩
        exact ⟨h, by linarith⟩
  · refine g.cap_aux g.cj (-g.n) g.aj g.capj g.aj_pos g.R_lt_aj
      (by rw [norm_neg, g.n_unit]) ?_ ?_ f hf
    · intro x
      rw [hj]
      have he : x - g.cj = g.rad x + (g.z x - (g.h / 2 + g.aj)) • g.n := by
        unfold cj rad
        module
      rw [he, g.norm_sq_axial]
      ring
    · intro x
      rw [hj]
      change (g.r x < g.R ∧ g.z x = g.zj (g.r x)) ↔ _
      unfold zj
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h, by linarith⟩
      · rintro ⟨h, h'⟩
        exact ⟨h, by linarith⟩

namespace Profile

variable {g} (q : g.Profile)

/-- The part `σ_zz + P` at height `ζ` above the shift surface. -/
def excess (s zt : ℝ) : ℝ := -(zt ^ 2 / 2 * q.lap s) + zt * q.dzm s * q.dP s

/-- Tangential traction on the cap of a sphere of radius `a` at height `ζ`, up to its sign:
`(r/a) √(1 - r²/a²) (σ_zz + P) ± ζ P' (1 - 2 r²/a²)`, with `+` on sphere `j`, `-` on sphere `i`. -/
def capTraction (sgn a s zt : ℝ) : ℝ :=
  s / a * Real.sqrt (1 - (s / a) ^ 2) * q.excess s zt + sgn * zt * q.dP s * (1 - 2 * (s / a) ^ 2)

private lemma cont_P : ContinuousOn q.P (Icc 0 g.R) :=
  fun s hs => (q.hP s hs).continuousWithinAt

private lemma cont_dP : ContinuousOn q.dP (Icc 0 g.R) :=
  fun s hs => (q.hdP s hs).continuousWithinAt

private lemma cont_zm : ContinuousOn q.zm (Icc 0 g.R) :=
  fun s hs => (q.hzm s hs).continuousWithinAt

private lemma cont_lap : ContinuousOn q.lap (Icc 0 g.R) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    have hd : Tendsto (fun y => q.dP y / y)
        (𝓝[Icc 0 g.R \ {0}] 0) (𝓝 (q.ddP 0)) := by
      have ht := hasDerivWithinAt_iff_tendsto_slope.mp (q.hdP 0 hs)
      refine ht.congr' (Eventually.of_forall fun y => ?_)
      simp [slope_def_field, q.dP_zero]
    have hc : ContinuousWithinAt q.lap (Icc 0 g.R \ {0}) 0 := by
      change Tendsto q.lap _ (𝓝 (q.lap 0))
      rw [show q.lap 0 = q.ddP 0 + q.ddP 0 by simp [lap, two_mul]]
      have hc' : Tendsto q.ddP (𝓝[Icc 0 g.R \ {0}] 0) (𝓝 (q.ddP 0)) :=
        (q.cont 0 hs).tendsto.mono_left (nhdsWithin_mono _ diff_subset)
      refine (hc'.add hd).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy.2
      simp [lap, hy0]
    have hc' : ContinuousWithinAt q.lap (insert 0 (Icc 0 g.R \ {0})) 0 := by
      simpa only [continuousWithinAt_insert_self] using hc
    apply hc'.mono
    intro y hy
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · exact Or.inr ⟨hy, hy0⟩
  · change Tendsto q.lap _ (𝓝 (q.lap s))
    rw [show q.lap s = q.ddP s + q.dP s / s by simp [lap, h]]
    have hid : Tendsto (fun y : ℝ => y) (𝓝[Icc 0 g.R] s) (𝓝 s) :=
      continuousWithinAt_id.tendsto
    refine ((q.cont s hs).tendsto.add
      ((q.cont_dP s hs).tendsto.div hid h)).congr' ?_
    filter_upwards [(eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
    simp [lap, hy]

private lemma cont_excess {X : Type*} [TopologicalSpace X] {S : Set X}
    {u v : X → ℝ} (hu : ContinuousOn u S) (hm : MapsTo u S (Icc 0 g.R))
    (hv : ContinuousOn v S) :
    ContinuousOn (fun x => q.excess (u x) (v x)) S := by
  have hl : ContinuousOn (fun x => q.lap (u x)) S := q.cont_lap.comp hu hm
  have hd : ContinuousOn (fun x => q.dP (u x)) S := q.cont_dP.comp hu hm
  have hz : ContinuousOn (fun x => q.dzm (u x)) S := q.cont_dzm.comp hu hm
  unfold excess
  fun_prop

private lemma cont_cap (d a : ℝ) (ha : 0 < a) (z : ℝ → ℝ) (hz : Continuous z) :
    ContinuousOn (fun s => q.capTraction d a s (z s - q.zm s) ^ 2) (Icc 0 g.R) := by
  have hv : ContinuousOn (fun s => z s - q.zm s) (Icc 0 g.R) :=
    hz.continuousOn.sub q.cont_zm
  have he : ContinuousOn (fun s => q.excess s (z s - q.zm s)) (Icc 0 g.R) :=
    q.cont_excess continuousOn_id (fun _ h => h) hv
  have hd := q.cont_dP
  have han := ha.ne'
  unfold capTraction
  fun_prop

private def bulk (s t : ℝ) : ℝ :=
  2 * (t - q.zm s) ^ 2 * q.dP s ^ 2 +
    2 / 3 * q.excess s (t - q.zm s) ^ 2

private lemma bulk_integrable :
    IntegrableOn (fun x => q.bulk (g.r x) (g.z x)) g.lens volume := by
  let B := g.R + (g.h / 2 + g.ai + g.aj)
  let S := Metric.closedBall g.p B ∩ {x | g.r x ≤ g.R}
  have hcompact : IsCompact S :=
    (isCompact_closedBall g.p B).inter_right
      (isClosed_le g.continuous_r continuous_const)
  have hm : MapsTo g.r S (Icc 0 g.R) := fun x hx => ⟨g.r_nonneg x, hx.2⟩
  have hr : ContinuousOn g.r S := g.continuous_r.continuousOn
  have hz : ContinuousOn g.z S := g.continuous_z.continuousOn
  have hd : ContinuousOn (fun x => q.dP (g.r x)) S := q.cont_dP.comp hr hm
  have hzm : ContinuousOn (fun x => q.zm (g.r x)) S := q.cont_zm.comp hr hm
  have hv : ContinuousOn (fun x => g.z x - q.zm (g.r x)) S := hz.sub hzm
  have he : ContinuousOn (fun x => q.excess (g.r x) (g.z x - q.zm (g.r x))) S :=
    q.cont_excess hr hm hv
  have hc : ContinuousOn (fun x => q.bulk (g.r x) (g.z x)) S := by
    unfold bulk
    fun_prop
  apply (hc.integrableOn_compact hcompact).mono_set
  intro x hx
  change g.r x < g.R ∧ -g.zi (g.r x) < g.z x ∧ g.z x < g.zj (g.r x) at hx
  refine ⟨?_, hx.1.le⟩
  have hi := hx.2.1
  have hj := hx.2.2
  unfold zi at hi
  unfold zj at hj
  have hz' : |g.z x| ≤ g.h / 2 + g.ai + g.aj := by
    apply abs_le.mpr
    constructor
    · linarith [Real.sqrt_nonneg (g.ai ^ 2 - g.r x ^ 2), g.aj_pos]
    · linarith [Real.sqrt_nonneg (g.aj ^ 2 - g.r x ^ 2), g.ai_pos]
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖x - g.p‖ = ‖g.rad x + g.z x • g.n‖ := by rw [rad, sub_add_cancel]
    _ ≤ ‖g.rad x‖ + ‖g.z x • g.n‖ := norm_add_le _ _
    _ = g.r x + |g.z x| := by
      rw [norm_smul, Real.norm_eq_abs, g.n_unit, mul_one]
      rfl
    _ ≤ B := add_le_add hx.1.le hz'

private lemma frob_add_left (A B C : M3) :
    frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]

private lemma frob_add_right (A B C : M3) :
    frob A (B + C) = frob A B + frob A C := by
  simp [frob, mul_add, Finset.sum_add_distrib]

private lemma frob_sub_left (A B C : M3) :
    frob (A - B) C = frob A C - frob B C := by
  simp [frob, sub_mul, Finset.sum_sub_distrib]

private lemma frob_sub_right (A B C : M3) :
    frob A (B - C) = frob A B - frob A C := by
  simp [frob, mul_sub, Finset.sum_sub_distrib]

private lemma frob_smul_left (a : ℝ) (A B : M3) :
    frob (a • A) B = a * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]

private lemma frob_smul_right (a : ℝ) (A B : M3) :
    frob A (a • B) = a * frob A B := by
  simp [frob, Finset.mul_sum, mul_left_comm, mul_assoc]

private lemma frob_one_left (A : M3) : frob 1 A = A.trace := by
  simp [frob, Matrix.one_apply, Matrix.trace]

private lemma frob_one_right (A : M3) : frob A 1 = A.trace := by
  simp [frob, Matrix.one_apply, Matrix.trace]

private lemma trace_outer (u v : E3) : (outer u v).trace = ⟪u, v⟫ := by
  simp [Matrix.trace, outer, inner_sum]

private lemma frob_outer (u v w y : E3) :
    frob (outer u v) (outer w y) = ⟪u, w⟫ * ⟪v, y⟫ := by
  rw [inner_sum, inner_sum, Finset.sum_mul]
  unfold frob
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [outer, Matrix.of_apply]
  ring

private lemma dev_sq (n v : E3) (a b c : ℝ)
    (hn : ⟪n, n⟫ = 1) (hv : ⟪v, n⟫ = 0) :
    let A := a • ((1 : M3) - outer n n) +
      b • (outer v n + outer n v) + c • outer n n
    frob (devPart A) (devPart A) =
      2 * b ^ 2 * ‖v‖ ^ 2 + 2 / 3 * (c - a) ^ 2 := by
  have hv' : ⟪n, v⟫ = 0 := by rw [real_inner_comm, hv]
  have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq _
  dsimp only [devPart]
  simp only [frob_add_left, frob_add_right, frob_sub_left, frob_sub_right,
    frob_smul_left, frob_smul_right, frob_outer, frob_one_left, frob_one_right,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    trace_outer, smul_eq_mul, hn, hv, hv', hvv]
  norm_num
  <;> ring

private lemma szz_excess (x : E3) :
    q.szz x = q.excess (g.r x) (q.zeta x) - q.P (g.r x) := by
  unfold szz excess
  ring

private lemma shear_cancel (x : E3) :
    q.zeta x * (q.dP (g.r x) / g.r x) * g.r x =
      q.zeta x * q.dP (g.r x) := by
  by_cases h : g.r x = 0
  · simp [h, q.dP_zero]
  · field_simp

private lemma bulk_identity (x : E3) :
    frob (devPart (q.stress x)) (devPart (q.stress x)) =
      q.bulk (g.r x) (g.z x) := by
  unfold stress
  rw [dev_sq g.n (g.rad x) _ _ _ g.inner_n (g.rad_n x)]
  have h : (q.zeta x * (q.dP (g.r x) / g.r x)) ^ 2 * ‖g.rad x‖ ^ 2 =
      (q.zeta x * q.dP (g.r x)) ^ 2 := by
    rw [← mul_pow]
    exact congrArg (fun y : ℝ => y ^ 2) (q.shear_cancel x)
  rw [mul_assoc 2, h, q.szz_excess]
  unfold bulk zeta
  ring

private lemma mv_add (A B : M3) (w : E3) :
    mulV (A + B) w = mulV A w + mulV B w := by
  ext i
  simp [mulV, add_mul, Finset.sum_add_distrib]

private lemma mv_sub (A B : M3) (w : E3) :
    mulV (A - B) w = mulV A w - mulV B w := by
  ext i
  simp [mulV, sub_mul, Finset.sum_sub_distrib]

private lemma mv_smul (a : ℝ) (A : M3) (w : E3) :
    mulV (a • A) w = a • mulV A w := by
  ext i
  simp [mulV, Finset.mul_sum, mul_assoc]

private lemma mv_one (w : E3) : mulV 1 w = w := by
  ext i
  simp [mulV, Matrix.one_apply]

private lemma mv_outer (u v w : E3) : mulV (outer u v) w = ⟪v, w⟫ • u := by
  ext i
  simp [mulV, outer, inner_sum, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm]

private lemma frame_mul (n e : E3) (r a b c s t : ℝ)
    (hn : ⟪n, n⟫ = 1) (hen : ⟪e, n⟫ = 0)
    (he : ⟪e, e⟫ = 1 ∨ s = 0) :
    mulV (a • ((1 : M3) - outer n n) +
      b • (outer (r • e) n + outer n (r • e)) + c • outer n n)
      (s • e + t • n) =
      (a * s + b * r * t) • e + (c * t + b * r * s) • n := by
  have hne : ⟪n, e⟫ = 0 := by rw [real_inner_comm, hen]
  have hnw : ⟪n, s • e + t • n⟫ = t := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hne, hn]
    ring
  have hew : ⟪r • e, s • e + t • n⟫ = r * s := by
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hen]
    rcases he with he | he <;> rw [he] <;> ring
  simp only [mv_add, mv_smul, mv_sub, mv_one, mv_outer, hnw, hew]
  module

private lemma projected_sq (e n : E3) (A B s t : ℝ)
    (hn : ⟪n, n⟫ = 1) (hen : ⟪e, n⟫ = 0)
    (he : ⟪e, e⟫ = 1 ∨ (s = 0 ∧ A = 0)) (hst : s ^ 2 + t ^ 2 = 1) :
    ‖(A • e + B • n) -
      ⟪A • e + B • n, s • e + t • n⟫ • (s • e + t • n)‖ ^ 2 =
      (A * t - B * s) ^ 2 := by
  let T := A • e + B • n
  let w := s • e + t • n
  have hne : ⟪n, e⟫ = 0 := by rw [real_inner_comm, hen]
  have hww : ⟪w, w⟫ = 1 := by
    dsimp only [w]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hn, hen, hne]
    rcases he with he | ⟨hs, hA⟩
    · rw [he]
      nlinarith
    · rw [hs] at hst ⊢
      nlinarith
  have hTT : ⟪T, T⟫ = A ^ 2 + B ^ 2 := by
    dsimp only [T]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hn, hen, hne]
    rcases he with he | ⟨hs, hA⟩
    · rw [he]
      ring
    · rw [hA]
      ring
  have hTw : ⟪T, w⟫ = A * s + B * t := by
    dsimp only [T, w]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hn, hen, hne]
    rcases he with he | ⟨hs, hA⟩
    · rw [he]
      ring
    · rw [hA]
      ring
  have hwT : ⟪w, T⟫ = A * s + B * t := by rw [real_inner_comm, hTw]
  change ‖T - ⟪T, w⟫ • w‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hww, hTT, hTw, hwT]
  linear_combination -(A ^ 2 + B ^ 2) * hst

private lemma determinant_sq (P E b s k d : ℝ) (hd : d ^ 2 = 1)
    (hk : k ^ 2 = 1 - s ^ 2) :
    ((-P * s + b * (-d * k)) * (-d * k) -
      ((E - P) * (-d * k) + b * s) * s) ^ 2 =
      (s * k * E + d * b * (1 - 2 * s ^ 2)) ^ 2 := by
  have he :
      (-P * s + b * (-d * k)) * (-d * k) -
        ((E - P) * (-d * k) + b * s) * s =
      d * (s * k * E + d * b * (1 - 2 * s ^ 2)) := by
    linear_combination b * d ^ 2 * hk + b * s ^ 2 * hd
  rw [he, mul_pow, hd, one_mul]

private lemma tan_sq (x c : E3) (a d : ℝ) (ha : 0 < a)
    (hd : d ^ 2 = 1) (hr : g.r x < a)
    (hx : x - c = g.rad x + (-d * Real.sqrt (a ^ 2 - g.r x ^ 2)) • g.n) :
    ‖q.tanTraction (a⁻¹ • (x - c)) x‖ ^ 2 =
      q.capTraction d a (g.r x) (q.zeta x) ^ 2 := by
  let e := (g.r x)⁻¹ • g.rad x
  let s := g.r x / a
  let k := Real.sqrt (1 - s ^ 2)
  let b := q.zeta x * q.dP (g.r x)
  have hs : 0 ≤ s := div_nonneg (g.r_nonneg x) ha.le
  have hs1 : s < 1 := (div_lt_one ha).mpr hr
  have hk : k ^ 2 = 1 - s ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have hk' : Real.sqrt (a ^ 2 - g.r x ^ 2) = a * k := by
    have h : a ^ 2 - g.r x ^ 2 = a ^ 2 * (1 - s ^ 2) := by
      dsimp [s]
      field_simp
      <;> ring
    rw [h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hrad : g.rad x = g.r x • e := by
    by_cases h : g.r x = 0
    · have hh : g.rad x = 0 := norm_eq_zero.mp h
      rw [h, zero_smul, hh]
    · exact (smul_inv_smul₀ h (g.rad x)).symm
  have hen : ⟪e, g.n⟫ = 0 := by
    dsimp only [e]
    rw [real_inner_smul_left, g.rad_n, mul_zero]
  have he : ⟪e, e⟫ = 1 ∨ (s = 0 ∧ b = 0) := by
    by_cases h : g.r x = 0
    · right
      simp [s, b, h, q.dP_zero]
    · left
      have hp : 0 < g.r x := lt_of_le_of_ne (g.r_nonneg x) (Ne.symm h)
      dsimp only [e]
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp)]
      change ((g.r x)⁻¹ * g.r x) ^ 2 = 1
      rw [inv_mul_cancel₀ h, one_pow]
  have hν : a⁻¹ • (x - c) = s • e + (-d * k) • g.n := by
    rw [hx, hk', hrad, smul_add, smul_smul a⁻¹ (g.r x) e,
      smul_smul a⁻¹ (-d * (a * k)) g.n]
    have h1 : a⁻¹ * g.r x = s := by
      dsimp [s]
      field_simp
    have h2 : a⁻¹ * (-d * (a * k)) = -d * k := by
      field_simp
    rw [h1, h2]
  have hst : s ^ 2 + (-d * k) ^ 2 = 1 := by
    rw [mul_pow, neg_sq, hd, one_mul, hk]
    ring
  have hframe : ⟪e, e⟫ = 1 ∨ s = 0 :=
    he.imp_right (fun h => h.1)
  have hproj : ⟪e, e⟫ = 1 ∨
      (s = 0 ∧ -q.P (g.r x) * s + b * (-d * k) = 0) := by
    rcases he with h | ⟨hs0, hb0⟩
    · exact Or.inl h
    · exact Or.inr ⟨hs0, by simp [hs0, hb0]⟩
  have hmv :
      mulV (q.stress x) (s • e + (-d * k) • g.n) =
      (-q.P (g.r x) * s + b * (-d * k)) • e +
        (q.szz x * (-d * k) + b * s) • g.n := by
    unfold stress
    rw [hrad, frame_mul g.n e _ _ _ _ s (-d * k) g.inner_n hen hframe,
      q.shear_cancel]
  unfold tanTraction
  rw [hν, hmv, projected_sq e g.n _ _ s (-d * k) g.inner_n hen hproj hst,
    q.szz_excess, determinant_sq _ _ b s k d hd hk]
  unfold capTraction
  dsimp only [s, k, b]
  ring

private lemma capi_identity :
    g.capi.indicator (fun x =>
      ‖q.tanTraction (g.ai⁻¹ • (x - g.ci)) x‖ ^ 2) =
    g.capi.indicator (fun x =>
      q.capTraction (-1) g.ai (g.r x) (-g.zi (g.r x) - q.zm (g.r x)) ^ 2) := by
  funext x
  by_cases hx : x ∈ g.capi
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have hxr : g.r x < g.R := hx.1
    have hxz : g.z x = -g.zi (g.r x) := hx.2
    have he : x - g.ci = g.rad x +
        (-(-1 : ℝ) * Real.sqrt (g.ai ^ 2 - g.r x ^ 2)) • g.n := by
      unfold ci rad
      rw [hxz]
      unfold zi
      module
    rw [q.tan_sq x g.ci g.ai (-1) g.ai_pos (by norm_num)
      (hxr.trans g.R_lt_ai) he]
    unfold zeta
    rw [hxz]
  · simp [hx]

private lemma capj_identity :
    g.capj.indicator (fun x =>
      ‖q.tanTraction (g.aj⁻¹ • (x - g.cj)) x‖ ^ 2) =
    g.capj.indicator (fun x =>
      q.capTraction 1 g.aj (g.r x) (g.zj (g.r x) - q.zm (g.r x)) ^ 2) := by
  funext x
  by_cases hx : x ∈ g.capj
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have hxr : g.r x < g.R := hx.1
    have hxz : g.z x = g.zj (g.r x) := hx.2
    have he : x - g.cj = g.rad x +
        (-(1 : ℝ) * Real.sqrt (g.aj ^ 2 - g.r x ^ 2)) • g.n := by
      unfold cj rad
      rw [hxz]
      unfold zj
      module
    rw [q.tan_sq x g.cj g.aj 1 g.aj_pos (by norm_num)
      (hxr.trans g.R_lt_aj) he]
    unfold zeta
    rw [hxz]
  · simp [hx]

private lemma bulk_radial :
    (∫ x in g.lens, frob (devPart (q.stress x)) (devPart (q.stress x))) =
      ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
        ∫ zt in (-g.zi s - q.zm s)..(g.zj s - q.zm s),
          (2 * zt ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s zt ^ 2) := by
  have he :
      (fun x => frob (devPart (q.stress x)) (devPart (q.stress x))) =
      (fun x => q.bulk (g.r x) (g.z x)) := funext q.bulk_identity
  rw [he, g.lens_integral_radial q.bulk q.bulk_integrable]
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (fun y : ℝ => 2 * Real.pi * s * y)
  exact intervalIntegral.integral_comp_sub_right
    (fun t => 2 * t ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s t ^ 2) (q.zm s)

/-- The compliance as an integral over the distance from the axis. -/
theorem compliance_radial {μ bi bj : ℝ} (hμ : 0 < μ) (hbi : 0 ≤ bi) (hbj : 0 ≤ bj) :
    q.compliance μ bi bj =
      1 / (2 * μ) * (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
          ∫ zt in (-g.zi s - q.zm s)..(g.zj s - q.zm s),
            (2 * zt ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s zt ^ 2))
      + bi / μ * (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * (g.ai / Real.sqrt (g.ai ^ 2 - s ^ 2)) *
          q.capTraction (-1) g.ai s (-g.zi s - q.zm s) ^ 2)
      + bj / μ * (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * (g.aj / Real.sqrt (g.aj ^ 2 - s ^ 2)) *
          q.capTraction 1 g.aj s (g.zj s - q.zm s) ^ 2) := by
  have hi := (g.cap_integral_radial _
    (q.cont_cap (-1) g.ai g.ai_pos (fun s => -g.zi s) g.continuous_zi.neg)).1
  have hj := (g.cap_integral_radial _
    (q.cont_cap 1 g.aj g.aj_pos g.zj g.continuous_zj)).2
  unfold compliance
  rw [q.bulk_radial, q.capi_identity, q.capj_identity, hi, hj]

/-- The force as an integral of `P'`. -/
theorem force_eq : q.force = -∫ s in (0 : ℝ)..g.R, Real.pi * s ^ 2 * q.dP s := by
  have hc : ContinuousOn (fun s => Real.pi * s ^ 2 * q.P s) (Icc 0 g.R) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul q.cont_P
  have h₁ : IntervalIntegrable (fun s => 2 * Real.pi * s * q.P s) volume 0 g.R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.R_pos.le]
    exact (continuousOn_const.mul continuousOn_id).mul q.cont_P
  have h₂ : IntervalIntegrable (fun s => Real.pi * s ^ 2 * q.dP s) volume 0 g.R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.R_pos.le]
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).mul q.cont_dP
  have hd : ∀ s ∈ Ioo (0 : ℝ) g.R,
      HasDerivAt (fun y => Real.pi * y ^ 2 * q.P y)
        (2 * Real.pi * s * q.P s + Real.pi * s ^ 2 * q.dP s) s := by
    intro s hs
    have hp := (q.hP s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
      convert (hasDerivAt_id' s).pow 2 using 1
      <;> norm_num
    convert (hpow.const_mul Real.pi).mul hp using 1
    <;> ring
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    g.R_pos.le hc hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂] at hft
  simp only [q.P_R, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, sub_zero] at hft
  unfold force
  linarith

end Profile

private lemma sagitta_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hsa : s < a) :
    s ^ 2 / (2 * a) ≤ a - Real.sqrt (a ^ 2 - s ^ 2) ∧
    a - Real.sqrt (a ^ 2 - s ^ 2) ≤ 1 / a * s ^ 2 ∧
    a - Real.sqrt (a ^ 2 - s ^ 2) ≤
      s ^ 2 / (2 * a) + 1 / (2 * a ^ 3) * s ^ 4 := by
  let d := a - Real.sqrt (a ^ 2 - s ^ 2)
  have hp : 0 < a ^ 2 - s ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hp.le
  have hd : 0 ≤ d := sub_nonneg.mpr (sqrt_le_radius ha s)
  have he : 2 * a * d = s ^ 2 + d ^ 2 := by
    dsimp only [d]
    nlinarith
  have he' : d = s ^ 2 / (2 * a) + d ^ 2 / (2 * a) := by
    field_simp
    <;> nlinarith
  have hl : s ^ 2 / (2 * a) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg d]
  have hu : d ≤ 1 / a * s ^ 2 := by
    have hmul : d * a ≤ s ^ 2 := by
      have h := mul_nonneg hd (Real.sqrt_nonneg (a ^ 2 - s ^ 2))
      dsimp only [d] at h ⊢
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
    exact hmul
  refine ⟨hl, hu, ?_⟩
  change d ≤ _
  calc
    d = s ^ 2 / (2 * a) + d ^ 2 / (2 * a) := he'
    _ ≤ s ^ 2 / (2 * a) + (1 / a * s ^ 2) ^ 2 / (2 * a) := by
      exact add_le_add le_rfl
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd hu 2) (by positivity))
    _ = _ := by
      field_simp
      <;> ring

private lemma height_deriv (h a s : ℝ) (hp : 0 < a ^ 2 - s ^ 2) :
    HasDerivAt (fun t : ℝ => h / 2 + a - Real.sqrt (a ^ 2 - t ^ 2))
      (s / Real.sqrt (a ^ 2 - s ^ 2)) s := by
  convert (hasDerivAt_const s (h / 2 + a)).sub (sqrt_deriv hp) using 1
  <;> ring

/-- Elementary bounds for the width of the gap: for `s` up to `(1 - ρ)` times the smaller radius,
`h + s²/a_hm ≤ H(s) ≤ h + C s²/a_hm`, and close to the axis `H` agrees with `h + s²/a_hm` up to
`C s⁴`. The constant depends on the radii and on `ρ` only. -/
theorem H_bounds {ai aj rho : ℝ} (hai : 0 < ai) (haj : 0 < aj) (h0 : 0 < rho) (h1 : rho < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Gap, g.ai = ai → g.aj = aj → ∀ s, 0 ≤ s → s ≤ (1 - rho) * min ai aj →
      g.h + s ^ 2 / g.ahm ≤ g.H s ∧ g.H s ≤ g.h + C * s ^ 2 ∧
      g.H s ≤ g.h + s ^ 2 / g.ahm + C * s ^ 4 ∧
      HasDerivAt g.H (s / Real.sqrt (ai ^ 2 - s ^ 2) + s / Real.sqrt (aj ^ 2 - s ^ 2)) s ∧
      HasDerivAt g.zmid ((s / Real.sqrt (aj ^ 2 - s ^ 2) - s / Real.sqrt (ai ^ 2 - s ^ 2)) / 2) s := by
  refine ⟨1 / ai + 1 / aj + (1 / (2 * ai ^ 3) + 1 / (2 * aj ^ 3)),
    by positivity, ?_⟩
  intro g hi hj s hs hsr
  subst ai
  subst aj
  have hm : 0 < min g.ai g.aj := lt_min hai haj
  have hlt : s < min g.ai g.aj := by
    nlinarith [mul_pos h0 hm]
  have hsi : s < g.ai := hlt.trans_le (min_le_left _ _)
  have hsj : s < g.aj := hlt.trans_le (min_le_right _ _)
  obtain ⟨hil, hiu, hi4⟩ := sagitta_bounds hai hs hsi
  obtain ⟨hjl, hju, hj4⟩ := sagitta_bounds haj hs hsj
  have hahm : s ^ 2 / g.ahm = s ^ 2 / (2 * g.ai) + s ^ 2 / (2 * g.aj) := by
    unfold ahm
    have hsum : 0 < g.ai + g.aj := by positivity
    field_simp
    <;> ring
  have hdi : HasDerivAt g.zi (s / Real.sqrt (g.ai ^ 2 - s ^ 2)) s :=
    height_deriv g.h g.ai s (by nlinarith)
  have hdj : HasDerivAt g.zj (s / Real.sqrt (g.aj ^ 2 - s ^ 2)) s :=
    height_deriv g.h g.aj s (by nlinarith)
  rw [hahm]
  refine ⟨?_, ?_, ?_, hdi.add hdj, (hdj.sub hdi).div_const 2⟩
  · unfold H zi zj
    linarith only [hil, hjl]
  · have hc : 0 ≤ (1 / (2 * g.ai ^ 3) + 1 / (2 * g.aj ^ 3)) * s ^ 2 := by
      positivity
    unfold H zi zj
    linarith only [hiu, hju, hc]
  · have hc : 0 ≤ (1 / g.ai + 1 / g.aj) * s ^ 4 := by positivity
    unfold H zi zj
    linarith only [hi4, hj4, hc]

end Gap

end SuspensionViscosity
