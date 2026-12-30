-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.Lem5Midplane
public import SuspensionViscosity.Paper.Thm5Dilute

/-!
# Lemma 7.1 to Theorem 5: the hypotheses of part (iii) can be satisfied
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem nv_basis (i j : Fin 3) :
    basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, eq_comm]

private theorem nv_coord (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

private theorem nv_shift_y (l : ℝ) (m : Fin 2 → ℤ) :
    slabShift l l m 1 = 0 := by
  norm_num [slabShift, nv_basis]

private theorem nv_shift_add (l : ℝ) (m n : Fin 2 → ℤ) :
    slabShift l l (m + n) = slabShift l l m + slabShift l l n := by
  simp only [slabShift, Pi.add_apply, Int.cast_add, add_mul, add_smul]
  abel

private theorem nv_shift_neg (l : ℝ) (m : Fin 2 → ℤ) :
    slabShift l l (-m) = -slabShift l l m := by
  simp [slabShift, neg_add, add_comm]

private theorem nv_shift_lower {l : ℝ} (hl : 0 < l) {m : Fin 2 → ℤ}
    (hm : m ≠ 0) : l ≤ ‖slabShift l l m‖ := by
  have haux (a : ℤ) (ha : a ≠ 0) : l ≤ |(a : ℝ) * l| := by
    have h : (1 : ℝ) ≤ |(a : ℝ)| := by
      have h' : (1 : ℤ) ≤ |a| := by
        have hp := abs_pos.mpr ha
        omega
      exact_mod_cast h'
    rw [abs_mul, abs_of_pos hl]
    exact le_mul_of_one_le_left hl.le h
  by_cases h : m 0 = 0
  · have h' : m 1 ≠ 0 := by
      intro hz
      apply hm
      funext i
      fin_cases i <;> simp [h, hz]
    have hb := nv_coord (slabShift l l m) 2
    have he : slabShift l l m 2 = (m 1 : ℝ) * l := by
      norm_num [slabShift, nv_basis]
    rw [he] at hb
    exact (haux _ h').trans hb
  · have hb := nv_coord (slabShift l l m) 0
    have he : slabShift l l m 0 = (m 0 : ℝ) * l := by
      norm_num [slabShift, nv_basis]
    rw [he] at hb
    exact (haux _ h).trans hb

private def nvCenter (l t : ℝ) : E3 :=
  (l * t / 2) • basisVec 0 + (l / 2) • basisVec 1

private theorem nv_center_y (l t : ℝ) : nvCenter l t 1 = l / 2 := by
  norm_num [nvCenter, nv_basis]

private def nvOffset (l s t : ℝ) : E3 := nvCenter l s - nvCenter l t

private theorem nv_offset_y (l s t : ℝ) : nvOffset l s t 1 = 0 := by
  simp [nvOffset, nv_center_y]

private theorem nv_back (l s t : ℝ) (x : E3) :
    x + nvOffset l s t + nvOffset l t s = x := by
  unfold nvOffset
  abel

private def nvArr {l : ℝ} (hl : 4 < l) (t : ℝ) : SlabArrangement l l l 1 where
  B := fun _ => Metric.closedBall (nvCenter l t) 1
  compact := fun _ => isCompact_closedBall _ _
  inside := by
    intro i x hx
    have hx' : ‖x - nvCenter l t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have h := (nv_coord (x - nvCenter l t) 1).trans hx'
    rw [PiLp.sub_apply, nv_center_y, abs_le] at h
    constructor <;> linarith
  vol_pos := by
    intro i
    have hsub : Metric.ball (nvCenter l t) 1 ⊆
        interior (Metric.closedBall (nvCenter l t) 1) :=
      interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
      (measure_mono hsub)
  bdry_null := by
    intro i
    rw [frontier_closedBall]
    · exact Measure.addHaar_sphere volume _ _
    · norm_num
  disjoint := by
    intro i j m hm
    have hm' : m ≠ 0 := hm.resolve_left (not_not.mpr (Subsingleton.elim i j))
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hx' : ‖y + slabShift l l m - nvCenter l t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y - nvCenter l t‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hb := norm_sub_le (y + slabShift l l m - nvCenter l t) (y - nvCenter l t)
    rw [show y + slabShift l l m - nvCenter l t - (y - nvCenter l t) =
      slabShift l l m by abel] at hb
    linarith [nv_shift_lower (show 0 < l by linarith) hm']

private theorem nv_mid {l : ℝ} (hl : 4 < l) (t : ℝ) :
    IsMidplane (nvArr hl t) 1 (nvCenter l t) :=
  ⟨nv_center_y l t, rfl⟩

private theorem nv_center_eq {l : ℝ} (hl : 4 < l) (t : ℝ) (i : Fin 1) :
    (nvArr hl t).center i = nvCenter l t := by
  rw [Subsingleton.elim i 0]
  exact (nv_mid hl t).center_eq (by norm_num)

private theorem nv_ball_preimage {l : ℝ} (hl : 4 < l) (s t : ℝ) (i : Fin 1) :
    (nvArr hl t).B i =
      (fun x : E3 => x + nvOffset l s t) ⁻¹' (nvArr hl s).B i := by
  ext x
  change x ∈ Metric.closedBall (nvCenter l t) 1 ↔
    x + nvOffset l s t ∈ Metric.closedBall (nvCenter l s) 1
  simp only [Metric.mem_closedBall, dist_eq_norm]
  rw [show x + nvOffset l s t - nvCenter l s = x - nvCenter l t by
    unfold nvOffset
    abel]

private theorem nv_mp (z : E3) :
    MeasurePreserving (fun x : E3 => x + z) volume volume :=
  measurePreserving_add_right volume z

private theorem nv_mp_on (z : E3) {D : Set E3} (hD : MeasurableSet D) :
    MeasurePreserving (fun x : E3 => x + z)
      (volume.restrict ((fun x : E3 => x + z) ⁻¹' D)) (volume.restrict D) :=
  (nv_mp z).restrict_preimage hD

private theorem nv_integral_move (z : E3) {D : Set E3} (hD : MeasurableSet D)
    (f : E3 → ℝ) :
    ∫ x in (fun x : E3 => x + z) ⁻¹' D, f (x + z) = ∫ x in D, f x := by
  exact (nv_mp_on z hD).integral_comp
    (Homeomorph.addRight z).toMeasurableEquiv.measurableEmbedding f

private theorem nv_vol {l : ℝ} (hl : 4 < l) (s t : ℝ) (i : Fin 1) :
    vol ((nvArr hl t).B i) = vol ((nvArr hl s).B i) := by
  unfold vol
  rw [nv_ball_preimage hl s t i,
    (nv_mp (nvOffset l s t)).measure_preimage
      ((nvArr hl s).compact i).measurableSet.nullMeasurableSet]

private theorem nv_inertia {l : ℝ} (hl : 4 < l) (s t ρ : ℝ) (i : Fin 1) :
    (nvArr hl t).inertia ρ i = (nvArr hl s).inertia ρ i := by
  ext j k
  simp only [SlabArrangement.inertia, Matrix.of_apply, nv_center_eq]
  rw [nv_ball_preimage hl s t i]
  congr 1
  rw [← nv_integral_move (nvOffset l s t) ((nvArr hl s).compact i).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  rw [show x + nvOffset l s t - nvCenter l s = x - nvCenter l t by
    unfold nvOffset
    abel]

private theorem nv_solid_meas {l : ℝ} (S : SlabArrangement l l l 1) :
    MeasurableSet S.solid := by
  unfold SlabArrangement.solid
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro m
  exact ((S.compact i).image (continuous_id.add continuous_const)).measurableSet

private theorem nv_solid_per {l : ℝ} (S : SlabArrangement l l l 1)
    (m : Fin 2 → ℤ) (x : E3) :
    x + slabShift l l m ∈ S.solid ↔ x ∈ S.solid := by
  have hstep (n : Fin 2 → ℤ) (y : E3) (hy : y ∈ S.solid) :
      y + slabShift l l n ∈ S.solid := by
    simp only [SlabArrangement.solid, mem_iUnion, mem_image] at hy ⊢
    obtain ⟨i, p, z, hz, rfl⟩ := hy
    exact ⟨i, p + n, z, hz, by rw [nv_shift_add, add_assoc]⟩
  constructor
  · intro h
    simpa [nv_shift_neg] using hstep (-m) _ h
  · exact hstep m x

private theorem nv_solid_move {l : ℝ} (hl : 4 < l) (s t : ℝ) (x : E3) :
    x + nvOffset l s t ∈ (nvArr hl s).solid ↔ x ∈ (nvArr hl t).solid := by
  simp only [SlabArrangement.solid, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, m, y, hy, he⟩
    refine ⟨i, m, y - nvOffset l s t, ?_, ?_⟩
    · rw [nv_ball_preimage hl s t i]
      simpa using hy
    · rw [show y - nvOffset l s t + slabShift l l m =
        y + slabShift l l m - nvOffset l s t by abel, he, add_sub_cancel_right]
  · rintro ⟨i, m, y, hy, rfl⟩
    rw [nv_ball_preimage hl s t i] at hy
    exact ⟨i, m, y + nvOffset l s t, hy, by abel⟩

private theorem nv_integrable_move (z : E3) {D : Set E3} (hD : MeasurableSet D)
    (f : E3 → ℝ) :
    IntegrableOn (fun x => f (x + z)) ((fun x : E3 => x + z) ⁻¹' D) volume ↔
      IntegrableOn f D volume := by
  have hm := nv_mp_on z hD
  have he : MeasurableEmbedding (fun x : E3 => x + z) :=
    (Homeomorph.addRight z).toMeasurableEquiv.measurableEmbedding
  unfold IntegrableOn
  rw [← hm.map_eq, he.integrable_map_iff]
  rfl

-- Split a translated period at its wrap point.
private theorem nv_axis_move {l : ℝ} (hl : 0 < l) {f : E3 → ℝ}
    (i : Fin 3) (v : E3)
    (hmem : ∀ x ∈ slabCell l l l, ∀ a : ℝ,
      x + a • v ∈ slabCell l l l ↔ 0 ≤ x i + a ∧ x i + a < l)
    (hp : ∀ (n : ℤ) (x : E3), f (x + ((n : ℝ) * l) • v) = f x)
    (d : ℝ) :
    (IntegrableOn (fun x => f (x + d • v)) (slabCell l l l) volume ↔
      IntegrableOn f (slabCell l l l) volume) ∧
    (∫ x in slabCell l l l, f (x + d • v)) = ∫ x in slabCell l l l, f x := by
  let D := slabCell l l l
  have hD : MeasurableSet D := (vol_slabCell hl hl hl).2.1
  let T := fun z : E3 => D ∩ (fun x : E3 => x + z) ⁻¹' D
  have hT (z : E3) : MeasurableSet (T z) :=
    hD.inter (hD.preimage (measurable_id.add measurable_const))
  have hsplit (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) (hab : a = b + l) :
      T (a • v) ∪ T (b • v) = D ∧ Disjoint (T (a • v)) (T (b • v)) := by
    constructor
    · apply Set.Subset.antisymm
      · rintro x (hx | hx)
        · exact hx.1
        · exact hx.1
      · intro x hx
        have hx₀ : 0 ≤ x i ∧ x i < l := by
          simpa using (hmem x hx 0).mp (by simpa using hx)
        by_cases h : x i + a < l
        · exact Or.inl ⟨hx, (hmem x hx a).mpr ⟨by linarith, h⟩⟩
        · exact Or.inr ⟨hx, (hmem x hx b).mpr ⟨by linarith, by linarith⟩⟩
    · rw [Set.disjoint_left]
      intro x hx hy
      have h₁ := (hmem x hx.1 a).mp hx.2
      have h₂ := (hmem x hy.1 b).mp hy.2
      linarith
  have hmove (z : E3) :
      (IntegrableOn (fun x => f (x + z)) (T z) volume ↔
        IntegrableOn f (T (-z)) volume) ∧
      (∫ x in T z, f (x + z)) = ∫ x in T (-z), f x := by
    have he : T z = (fun x : E3 => x + z) ⁻¹' T (-z) := by
      ext x
      simp [T, add_assoc, and_comm]
    rw [he]
    exact ⟨nv_integrable_move z (hT _) f, nv_integral_move z (hT _) f⟩
  let n : ℤ := ⌊d / l⌋
  let r := d - (n : ℝ) * l
  have hr : 0 ≤ r := by
    have h : (n : ℝ) ≤ d / l := Int.floor_le _
    exact sub_nonneg.mpr ((le_div_iff₀ hl).mp h)
  have hr' : r < l := by
    have h : d / l < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have h' := (div_lt_iff₀ hl).mp h
    unfold r
    linarith
  let z := r • v
  let w := (r - l) • v
  have hs : T z ∪ T w = D ∧ Disjoint (T z) (T w) :=
    hsplit r (r - l) hr (by linarith) (by ring)
  have ht : T (-z) ∪ T (-w) = D ∧ Disjoint (T (-z)) (T (-w)) := by
    have h := hsplit (-(r - l)) (-r) (by linarith) (by linarith) (by ring)
    rw [neg_smul, neg_smul] at h
    exact ⟨(Set.union_comm _ _).trans h.1, h.2.symm⟩
  have hd : (fun x => f (x + d • v)) = fun x => f (x + z) := by
    funext x
    rw [show x + d • v = x + z + ((n : ℝ) * l) • v by
      unfold z r
      rw [sub_smul]
      abel, hp]
  have hw : (fun x => f (x + w)) = fun x => f (x + z) := by
    funext x
    have h := hp 1 (x + w)
    rw [Int.cast_one, one_mul] at h
    rw [show x + w + l • v = x + z by
      unfold w z
      rw [sub_smul]
      abel] at h
    exact h.symm
  have hm := hmove z
  have hn := hmove w
  rw [hw] at hn
  rw [hd]
  change (IntegrableOn (fun x => f (x + z)) D volume ↔ IntegrableOn f D volume) ∧
    (∫ x in D, f (x + z)) = ∫ x in D, f x
  have hi : IntegrableOn (fun x => f (x + z)) D volume ↔ IntegrableOn f D volume := by
    conv_lhs => rw [← hs.1, integrableOn_union]
    conv_rhs => rw [← ht.1, integrableOn_union]
    exact and_congr hm.1 hn.1
  refine ⟨hi, ?_⟩
  by_cases h : IntegrableOn f D volume
  · have h₁ := hi.mpr h
    have h₂ := h
    rw [← hs.1, integrableOn_union] at h₁
    rw [← ht.1, integrableOn_union] at h₂
    have e₁ := setIntegral_union hs.2 (hT w) h₁.1 h₁.2
    have e₂ := setIntegral_union ht.2 (hT (-w)) h₂.1 h₂.2
    rw [hs.1] at e₁
    rw [ht.1] at e₂
    rw [e₁, e₂, hm.2, hn.2]
  · rw [integral_undef (mt hi.mp h), integral_undef h]

-- Translation in the horizontal directions preserves a periodic cell integral.
private theorem nv_cell_move {l : ℝ} (hl : 0 < l) {f : E3 → ℝ}
    (hf : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (z : E3) (hz : z 1 = 0) :
    (IntegrableOn (fun x => f (x + z)) (slabCell l l l) volume ↔
      IntegrableOn f (slabCell l l l) volume) ∧
    (∫ x in slabCell l l l, f (x + z)) = ∫ x in slabCell l l l, f x := by
  have hx := nv_axis_move hl (f := f) 0 (basisVec 0)
    (by
      intro x h a
      simp [slabCell, nv_basis, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2])
    (by
      intro n x
      simpa [slabShift] using hf ![n, 0] x) (z 0)
  let g := fun x : E3 => f (x + z 0 • basisVec 0)
  have hz' := nv_axis_move hl (f := g) 2 (basisVec 2)
    (by
      intro x h a
      simp [slabCell, nv_basis, h.1.1, h.1.2, h.2.1.1, h.2.1.2])
    (by
      intro n x
      unfold g
      rw [add_right_comm]
      simpa [slabShift] using hf ![0, n] (x + z 0 • basisVec 0)) (z 2)
  have he : (fun x => f (x + z)) = fun x => g (x + z 2 • basisVec 2) := by
    funext x
    unfold g
    congr 1
    ext i
    fin_cases i <;> norm_num [nv_basis, hz]
  rw [he]
  exact ⟨hz'.1.trans hx.1, hz'.2.trans hx.2⟩

private theorem nv_fluid_move {l : ℝ} (hl : 4 < l) (s t : ℝ) {f : E3 → ℝ}
    (hf : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x) :
    (∫ x in (nvArr hl t).fluid, f (x + nvOffset l s t)) =
      ∫ x in (nvArr hl s).fluid, f x := by
  classical
  let g := ((nvArr hl s).solid)ᶜ.indicator f
  have hg : ∀ (m : Fin 2 → ℤ) x, g (x + slabShift l l m) = g x := by
    intro m x
    simp only [g, Set.indicator, Set.mem_compl_iff, nv_solid_per, hf]
  have he : (fun x => g (x + nvOffset l s t)) =
      ((nvArr hl t).solid)ᶜ.indicator (fun x => f (x + nvOffset l s t)) := by
    funext x
    simp only [g, Set.indicator, Set.mem_compl_iff, nv_solid_move]
  have h := (nv_cell_move (show 0 < l by linarith) hg
    (nvOffset l s t) (nv_offset_y l s t)).2
  rw [he] at h
  unfold g at h
  rw [setIntegral_indicator (nv_solid_meas (nvArr hl t)).compl,
    setIntegral_indicator (nv_solid_meas (nvArr hl s)).compl] at h
  exact h

private theorem nv_loc_move {f : E3 → ℝ} (hf : LocallyIntegrable f volume) (z : E3) :
    LocallyIntegrable (fun x => f (x + z)) volume := by
  intro x
  let D := Metric.closedBall (x + z) 1
  have hd : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  refine ⟨(fun y : E3 => y + z) ⁻¹' D, ?_, ?_⟩
  · exact (continuousAt_id.add continuousAt_const)
      (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))
  · exact (nv_integrable_move z hd f).mpr
      (hf.integrableOn_isCompact (isCompact_closedBall _ _))

private theorem nv_weak_move {u : E3 → E3} {G : E3 → M3}
    (hu : IsWeakGrad u G) (z : E3) :
    IsWeakGrad (fun x => u (x + z)) (fun x => G (x + z)) := by
  refine ⟨fun i => nv_loc_move (hu.locInt_u i) z,
    fun i j => nv_loc_move (hu.locInt_G i j) z, ?_⟩
  intro φ hφ hc i j
  let ψ : E3 → ℝ := fun y => φ (y - z)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hcψ : HasCompactSupport ψ := by
    have h := hasCompactSupport_reflect (hasCompactSupport_reflect hc 0) z
    simpa [ψ, sub_eq_add_neg, add_comm] using h
  have hd (x : E3) : fderiv ℝ ψ (x + z) (basisVec j) =
      fderiv ℝ φ x (basisVec j) := by
    have he : ψ = fun y => (fun v => φ (0 - v)) (z - y) := by
      funext y
      simp [ψ, sub_eq_add_neg, add_comm]
    have hφ' : ContDiff ℝ ∞ (fun v : E3 => φ (0 - v)) :=
      hφ.comp (contDiff_const.sub contDiff_id)
    rw [he, fderiv_reflect hφ' z (x + z) (basisVec j),
      fderiv_reflect hφ 0 (z - (x + z)) (basisVec j)]
    simp
  have h := hu.parts ψ hψ hcψ i j
  have h₁ := (nv_mp z).integral_comp
    (Homeomorph.addRight z).toMeasurableEquiv.measurableEmbedding
    (fun y => u y i * fderiv ℝ ψ y (basisVec j))
  have h₂ := (nv_mp z).integral_comp
    (Homeomorph.addRight z).toMeasurableEquiv.measurableEmbedding
    (fun y => G y i j * ψ y)
  rw [← h₁, ← h₂] at h
  simp only [hd] at h
  simpa [ψ] using h

private theorem nv_l2_move {l : ℝ} (hl : 0 < l) {f : E3 → ℝ}
    (hf : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (hi : LocallyIntegrable f volume)
    (h₂ : MemLp f 2 (volume.restrict (slabCell l l l)))
    (z : E3) (hz : z 1 = 0) :
    MemLp (fun x => f (x + z)) 2 (volume.restrict (slabCell l l l)) := by
  have hm := (nv_loc_move hi z).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq (hm.mono_measure Measure.restrict_le_self)]
  have hp : ∀ (m : Fin 2 → ℤ) x,
      f (x + slabShift l l m) ^ 2 = f x ^ 2 := by
    intro m x
    rw [hf]
  exact (nv_cell_move hl (f := fun x => f x ^ 2) hp z hz).1.mpr
    ((memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).mp h₂)

private theorem nv_slab_move {l : ℝ} (hl : 0 < l) {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (z : E3) (hz : z 1 = 0) :
    IsSlabField l l l (fun x => u (x + z)) (fun x => G (x + z)) := by
  refine ⟨nv_weak_move hu.weak z, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x
    rw [add_right_comm, hu.per_w]
  · intro m x
    rw [add_right_comm, hu.per_G]
  · have h := (nv_mp z).quasiMeasurePreserving.ae hu.zero_off
    simpa [hz] using h
  · intro i
    exact nv_l2_move hl (f := fun x => u x i)
      (fun m x => by rw [hu.per_w]) (hu.weak.locInt_u i) (hu.l2_w i) z hz
  · intro i j
    exact nv_l2_move hl (f := fun x => G x i j)
      (fun m x => by rw [hu.per_G]) (hu.weak.locInt_G i j) (hu.l2_G i j) z hz

private theorem nv_div_move {G : E3 → M3} (hG : IsSolenoidal G) (z : E3) :
    IsSolenoidal (fun x => G (x + z)) :=
  (nv_mp z).quasiMeasurePreserving.ae hG

private theorem nv_rigid_move {l : ℝ} (hl : 4 < l) (s t : ℝ)
    {w : E3 → E3} {W O : Fin 1 → E3}
    (hw : (nvArr hl s).IsRigidOn w W O) :
    (nvArr hl t).IsRigidOn (fun x => w (x + nvOffset l s t)) W O := by
  intro i
  rw [nv_ball_preimage hl s t i]
  have h := (nv_mp_on (nvOffset l s t)
    ((nvArr hl s).compact i).measurableSet).quasiMeasurePreserving.ae (hw i)
  filter_upwards [h] with x hx
  rw [hx, nv_center_eq, nv_center_eq]
  rw [show x + nvOffset l s t - nvCenter l s = x - nvCenter l t by
    unfold nvOffset
    abel]

private theorem nv_test_move {l : ℝ} (hl : 4 < l) (s t : ℝ)
    {w : E3 → E3} {G : E3 → M3} {W O : Fin 1 → E3}
    (hw : (nvArr hl s).IsRigTest w G W O) :
    (nvArr hl t).IsRigTest (fun x => w (x + nvOffset l s t))
      (fun x => G (x + nvOffset l s t)) W O :=
  ⟨nv_slab_move (by linarith) hw.1 _ (nv_offset_y l s t),
    nv_div_move hw.2.1 _, nv_rigid_move hl s t hw.2.2⟩

private theorem nv_couette_move {l : ℝ} (hl : 4 < l) (s t : ℝ)
    {u : E3 → E3} {G : E3 → M3} {W O : Fin 1 → E3}
    (hu : (nvArr hl s).IsCouetteField 1 u G W O) :
    (nvArr hl t).IsCouetteField 1 (fun x => u (x + nvOffset l s t))
      (fun x => G (x + nvOffset l s t)) W O := by
  refine ⟨nv_slab_move (by linarith) hu.1 _ (nv_offset_y l s t),
    nv_div_move hu.2.1 _, ?_⟩
  simpa only [PiLp.add_apply, nv_offset_y, add_zero] using
    nv_rigid_move hl s t hu.2.2

private theorem nv_form_move {l : ℝ} (hl : 4 < l) (s t : ℝ)
    {G K : E3 → M3}
    (hG : ∀ (m : Fin 2 → ℤ) x, G (x + slabShift l l m) = G x)
    (hK : ∀ (m : Fin 2 → ℤ) x, K (x + slabShift l l m) = K x) :
    dissipB 1 (nvArr hl t).fluid
      (fun x => SlabArrangement.shearGrad 1 + G (x + nvOffset l s t)) K =
    dissipB 1 (nvArr hl s).fluid
      (fun x => SlabArrangement.shearGrad 1 + G x)
      (fun x => K (x + nvOffset l t s)) := by
  let f := fun x => 2 * (1 : ℝ) *
    frob (symPart (SlabArrangement.shearGrad 1 + G x))
      (symPart (K (x + nvOffset l t s)))
  have hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x := by
    intro m x
    unfold f
    rw [hG, add_right_comm x (slabShift l l m), hK]
  simpa only [f, dissipB, nv_back] using nv_fluid_move hl s t hp

private theorem nv_stokes_move {l : ℝ} (hl : 4 < l) (s t : ℝ)
    {u : E3 → E3} {G : E3 → M3}
    (hu : (nvArr hl s).IsStokesReference 1 1 u G) :
    (nvArr hl t).IsStokesReference 1 1
      (fun x => u (x + nvOffset l s t)) (fun x => G (x + nvOffset l s t)) := by
  obtain ⟨⟨W, O, h⟩, hs⟩ := hu
  refine ⟨⟨W, O, nv_couette_move hl s t h⟩, ?_⟩
  intro w K V Q hw
  rw [nv_form_move hl s t h.1.per_G hw.1.per_G]
  exact hs _ _ _ _ (nv_test_move hl t s hw)

private theorem nv_diss_move {l : ℝ} (hl : 4 < l) (s t : ℝ)
    {G : E3 → M3}
    (hG : ∀ (m : Fin 2 → ℤ) x, G (x + slabShift l l m) = G x) :
    dissip 1 (nvArr hl t).fluid (fun x => G (x + nvOffset l s t)) =
      dissip 1 (nvArr hl s).fluid G := by
  unfold dissip
  exact nv_fluid_move hl s t (f := fun x =>
    2 * (1 : ℝ) * frob (symPart (G x)) (symPart (G x)))
    (fun m x => by rw [hG])

private theorem nv_visc_move {l : ℝ} (hl : 4 < l) (s : ℝ)
    {u : E3 → E3} {G : E3 → M3} (hu : IsSlabField l l l u G) :
    (fun t => dissip 1 (nvArr hl t).fluid
      (fun x => SlabArrangement.shearGrad 1 + G (x + nvOffset l s t))) =
    fun _ => dissip 1 (nvArr hl s).fluid
      (fun x => SlabArrangement.shearGrad 1 + G x) := by
  funext t
  exact nv_diss_move hl s t (G := fun x => SlabArrangement.shearGrad 1 + G x)
    (fun m x => by rw [hu.per_G])

private def nvAcc (l : ℝ) (u : E3 → E3) (G : E3 → M3) (x : E3) : E3 :=
  mulV (SlabArrangement.shearGrad 1 + G x) (midRel 1 l u x)

private theorem nv_acc_per {l : ℝ} {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (m : Fin 2 → ℤ) (x : E3) :
    nvAcc l u G (x + slabShift l l m) = nvAcc l u G x := by
  simp only [nvAcc, midRel, hu.per_w, hu.per_G, PiLp.add_apply, nv_shift_y, add_zero]

private theorem nv_box_int {l : ℝ} (hl : 0 < l) {f : E3 → ℝ}
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (hi : IntegrableOn f (slabCell l l l) volume) (c : E3) :
    IntegrableOn f (Metric.ball c (l / 2) ∩ {x : E3 | 0 < x 1 ∧ x 1 < l}) volume := by
  let z : E3 := WithLp.toLp 2 ![l / 2 - c 0, 0, l / 2 - c 2]
  have hz : (-z) 1 = 0 := by simp [z]
  have h := (nv_cell_move hl hp (-z) hz).1.mpr hi
  have h' := (nv_integrable_move z (vol_slabCell hl hl hl).2.1
    (fun x => f (x + -z))).mpr h
  simp only [add_assoc, add_neg_cancel, add_zero] at h'
  apply h'.mono_set
  rintro x ⟨hx, hy⟩
  have hb : ‖x - c‖ < l / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h₀ := (nv_coord (x - c) 0).trans_lt hb
  have h₂ := (nv_coord (x - c) 2).trans_lt hb
  rw [PiLp.sub_apply, abs_lt] at h₀ h₂
  change (0 ≤ x 0 + (l / 2 - c 0) ∧ x 0 + (l / 2 - c 0) < l) ∧
    (0 < x 1 + 0 ∧ x 1 + 0 < l) ∧
    (0 ≤ x 2 + (l / 2 - c 2) ∧ x 2 + (l / 2 - c 2) < l)
  exact ⟨⟨by linarith, by linarith⟩, by simpa using hy, ⟨by linarith, by linarith⟩⟩

private theorem nv_prod2 {μ : Measure E3} {f g : E3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := by
  have h₁ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have h₂ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  refine (h₁.add h₂).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith only [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x),
    sq_nonneg (f x), sq_nonneg (g x)]

private def nvBg (l : ℝ) (j : Fin 3) (y : ℝ) : ℝ :=
  (1 * y) * basisVec 0 j - (1 * l / 2) * basisVec 0 j

private theorem nv_bg_mul {μ : Measure E3} {f y : E3 → ℝ} {a b : ℝ}
    (hf : Integrable f μ) (hy : Continuous y)
    (hb : ∀ᵐ x ∂μ, y x ∈ Set.Icc a b) (l : ℝ) (j : Fin 3) :
    Integrable (fun x => f x * nvBg l j (y x)) μ := by
  have hc : Continuous (nvBg l j) := by
    unfold nvBg
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hc.continuousOn
  refine (hf.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.mul (hc.comp hy).aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ hx) (norm_nonneg _)

private theorem nv_acc_eq (l : ℝ) (u : E3 → E3) (G : E3 → M3)
    (x : E3) (i : Fin 3) :
    nvAcc l u G x i = mulV (G x) (u x) i +
      ∑ j, (SlabArrangement.shearGrad 1 i j * u x j +
        (SlabArrangement.shearGrad 1 i j + G x i j) * nvBg l j (x 1)) := by
  simp only [nvAcc, mulV, midRel, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.add_apply, nvBg]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem nv_acc_local {l : ℝ} (hl : 0 < l) {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (i : Fin 3) :
    LocallyIntegrable (fun x => nvAcc l u G x i) volume := by
  intro p
  let D := Metric.ball p (l / 2)
  let Y := {x : E3 | 0 < x 1 ∧ x 1 < l}
  have hY : MeasurableSet Y := by
    have hc : Continuous (fun x : E3 => x 1) := by fun_prop
    exact ((isOpen_lt continuous_const hc).inter
      (isOpen_lt hc continuous_const)).measurableSet
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  letI : IsFiniteMeasure (volume.restrict D) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall p (l / 2)).measure_lt_top
  refine ⟨D, Metric.ball_mem_nhds _ (half_pos hl), ?_⟩
  have hprod (j : Fin 3) :
      IntegrableOn (fun x => G x i j * u x j) D volume := by
    have h₁ : IntegrableOn (fun x => G x i j * u x j) (D ∩ Y) volume :=
      nv_box_int hl (f := fun x => G x i j * u x j)
        (fun m x => by rw [hu.per_G, hu.per_w])
        (nv_prod2 (hu.l2_G i j) (hu.l2_w j)) p
    have h₂ : IntegrableOn (fun x => G x i j * u x j) Yᶜ volume := by
      have h₀ : Integrable (fun _ : E3 => (0 : ℝ)) (volume.restrict Yᶜ) := by simp
      apply h₀.congr
      filter_upwards [ae_restrict_of_ae hu.zero_off, ae_restrict_mem hY.compl] with x hx hy
      have hxy : x 1 ≤ 0 ∨ l ≤ x 1 := by
        change ¬(0 < x 1 ∧ x 1 < l) at hy
        by_cases h : 0 < x 1
        · exact Or.inr (le_of_not_gt fun h' => hy ⟨h, h'⟩)
        · exact Or.inl (le_of_not_gt h)
      simp [hx hxy]
    apply (integrableOn_union.mpr ⟨h₁, h₂⟩).mono_set
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr hy
  have hb : ∀ᵐ x ∂volume.restrict D, x 1 ∈ Set.Icc (p 1 - l / 2) (p 1 + l / 2) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    have hx' : ‖x - p‖ < l / 2 := by
      simpa [D, Metric.mem_ball, dist_eq_norm] using hx
    have h := (nv_coord (x - p) 1).trans_lt hx'
    rw [PiLp.sub_apply, abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  simp only [nv_acc_eq]
  unfold IntegrableOn
  apply Integrable.add
  · change Integrable (fun x => ∑ j, G x i j * u x j) (volume.restrict D)
    apply integrable_finsetSum
    intro j _
    exact hprod j
  · apply integrable_finsetSum
    intro j _
    have hu' : IntegrableOn (fun x => u x j) D volume :=
      ((hu.weak.locInt_u j).integrableOn_isCompact
        (isCompact_closedBall p (l / 2))).mono_set Metric.ball_subset_closedBall
    have hG' : IntegrableOn (fun x => G x i j) D volume :=
      ((hu.weak.locInt_G i j).integrableOn_isCompact
        (isCompact_closedBall p (l / 2))).mono_set Metric.ball_subset_closedBall
    have hA : Integrable (fun x => SlabArrangement.shearGrad 1 i j + G x i j)
        (volume.restrict D) :=
      (integrable_const _).add hG'
    exact (Integrable.const_mul hu' _).add (nv_bg_mul hA (by fun_prop) hb l j)

private theorem nv_inner (x y : E3) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]

private theorem nv_pair_extra {l : ℝ} {D : Set E3}
    [IsFiniteMeasure (volume.restrict D)]
    {u w : E3 → E3} {G : E3 → M3} (q : E3 → E3)
    (hq : Continuous (fun x => q x 1))
    (hb : ∀ᵐ x ∂volume.restrict D, q x 1 ∈ Set.Icc 0 l)
    (hu : ∀ j, MemLp (fun x => u (q x) j) 2 (volume.restrict D))
    (hG : ∀ i j, MemLp (fun x => G (q x) i j) 2 (volume.restrict D))
    (hw : ∀ i, MemLp (fun x => w x i) 2 (volume.restrict D))
    (hmain : IntegrableOn (fun x => ⟪mulV (G (q x)) (u (q x)), w x⟫) D volume) :
    IntegrableOn (fun x => ⟪nvAcc l u G (q x), w x⟫) D volume := by
  let A := SlabArrangement.shearGrad 1
  have he (x : E3) :
      ⟪nvAcc l u G (q x), w x⟫ = ⟪mulV (G (q x)) (u (q x)), w x⟫ +
        ∑ i, ∑ j, (A i j * (u (q x) j * w x i) +
          ((A i j + G (q x) i j) * w x i) * nvBg l j (q x 1)) := by
    rw [nv_inner, nv_inner, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [nv_acc_eq, add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    ring
  simp only [he]
  unfold IntegrableOn
  apply Integrable.add hmain
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hA : MemLp (fun x => A i j + G (q x) i j) 2 (volume.restrict D) :=
    (memLp_const _).add (hG i j)
  exact ((nv_prod2 (hu j) (hw i)).const_mul (A i j)).add
    (nv_bg_mul (nv_prod2 hA (hw i)) hq hb l j)

private theorem nv_acc_pair {l : ℝ} (hl : 0 < l)
    {u w : E3 → E3} {G K : E3 → M3}
    (hu : IsSlabField l l l u G) (hw : IsSlabField l l l w K) :
    IntegrableOn (fun x => ⟪nvAcc l u G x, w x⟫) (slabCell l l l) volume := by
  obtain ⟨C, hC, hbound⟩ := slab_convect_bound hl
  have hmain := (hbound u w u G K G hu hw hu).1
  letI : IsFiniteMeasure (volume.restrict (slabCell l l l)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (vol_slabCell hl hl hl).2.2
  refine nv_pair_extra (l := l) (u := u) (G := G) (w := w)
    (fun x => x) (by fun_prop) ?_ hu.l2_w hu.l2_G hw.l2_w hmain
  filter_upwards [ae_restrict_mem (vol_slabCell hl hl hl).2.1] with x hx
  exact ⟨hx.2.1.1.le, hx.2.1.2.le⟩

private theorem nv_navier_move {l ρ : ℝ} (hl : 4 < l) (s t : ℝ)
    {u : E3 → E3} {G : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl s) (nvCenter l s) 1 1 ρ u G o) :
    (nvArr hl t).IsNavierStokes 1 1 ρ (fun _ => ρ)
      (fun x => G (x + nvOffset l s t))
      (fun x => nvAcc l u G (x + nvOffset l s t)) 0
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro w K W O hw
  rw [nv_form_move hl s t hu.field.1.per_G hw.1.per_G]
  have h := hu.navier _ _ _ _ (nv_test_move hl t s hw)
  let f := fun x => ρ * ⟪nvAcc l u G x, w (x + nvOffset l t s)⟫
  have hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x := by
    intro m x
    unfold f
    rw [nv_acc_per hu.field.1, add_right_comm x (slabShift l l m), hw.1.per_w]
  have hi := nv_fluid_move hl s t hp
  simp only [f, nv_back] at hi
  simp only [SlabArrangement.inertial, sub_zero, smul_zero, inner_zero_left,
    add_zero, Finset.sum_const_zero] at h ⊢
  rw [hi]
  exact h

private def nvFlow {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) : CouetteFlow 1 where
  Lx := l
  H := l
  Lz := l
  γ := 1
  μ := 1
  ρf := ρ
  grav := 0
  Lx_pos := by linarith
  H_pos := by linarith
  Lz_pos := by linarith
  γ_pos := by norm_num
  μ_pos := by norm_num
  ρf_nonneg := hρ.le
  ρp := fun _ => ρ
  ρp_nonneg := fun _ => hρ.le
  arr := nvArr hl
  vol_const := fun t i => nv_vol hl 0 t i
  ut := fun t x => u (x + nvOffset l 0 t)
  us := fun t x => v (x + nvOffset l 0 t)
  Gt := fun t x => G (x + nvOffset l 0 t)
  Gs := fun t x => H (x + nvOffset l 0 t)
  Vel := fun _ _ => (1 * l / 2) • basisVec 0
  om := fun _ _ => o
  Fc := fun _ _ => 0
  Tc := fun _ _ => 0
  Ftop := fun _ _ => 0
  Pwall := fun _ => dissip 1 (nvArr hl 0).fluid
    (fun x => SlabArrangement.shearGrad 1 + G x)
  Ucoll := fun _ => 0
  Ddiss := fun _ => 0
  field := Eventually.of_forall fun t => nv_couette_move hl 0 t hu.field
  stokes := Eventually.of_forall fun t => nv_stokes_move hl 0 t hv
  diss_nonneg := Eventually.of_forall fun _ => le_rfl
  int_wall := fun _ => intervalIntegrable_const
  int_visc := by
    intro T
    rw [nv_visc_move hl 0 hu.field.1]
    exact intervalIntegrable_const
  int_St := by
    intro T
    obtain ⟨V, O, h⟩ := hv.1
    rw [nv_visc_move hl 0 h.1]
    exact intervalIntegrable_const
  int_diss := fun _ => intervalIntegrable_const

private def nvMovingAcc (l : ℝ) (u : E3 → E3) (G : E3 → M3) (t : ℝ) (x : E3) :
    E3 := nvAcc l u G (x + nvOffset l 0 t)

private def nvZero : ℝ → Fin 1 → E3 := fun _ _ => 0

private theorem nv_rep {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) :
    (nvFlow hl hρ hu hv).Rep 1 = ρ := by
  simp [CouetteFlow.Rep, nvFlow]

private theorem nv_navier {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) :
    (nvFlow hl hρ hu hv).SolvesNavierStokes (nvMovingAcc l u G) nvZero nvZero := by
  apply Eventually.of_forall
  intro t
  have hp : 0 < l := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact nv_loc_move (nv_acc_local hp hu.field.1 i) (nvOffset l 0 t)
  · intro m x
    change nvAcc l u G (x + slabShift l l m + nvOffset l 0 t) =
      nvAcc l u G (x + nvOffset l 0 t)
    rw [add_right_comm, nv_acc_per hu.field.1]
  · intro w K W O hw
    change (nvArr hl t).IsRigTest w K W O at hw
    have ht := nv_slab_move hp hu.field.1 (nvOffset l 0 t) (nv_offset_y l 0 t)
    have hi := nv_acc_pair hp ht hw.1
    have he : nvMovingAcc l u G t =
        nvAcc l (fun x => u (x + nvOffset l 0 t))
          (fun x => G (x + nvOffset l 0 t)) := by
      funext x
      simp only [nvMovingAcc, nvAcc, midRel, PiLp.add_apply, nv_offset_y, add_zero]
    rw [he]
    exact hi.mono_set (fun _ hx => hx.1)
  · simp only [nvFlow, neg_zero, zero_smul]
    exact nv_navier_move hl 0 t hu

private theorem nv_kinetic {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) (t : ℝ) :
    (nvFlow hl hρ hu hv).kinetic t = (nvFlow hl hρ hu hv).kinetic 0 := by
  let f := fun x : E3 => ρ * ‖(1 * x 1) • basisVec 0 + u x‖ ^ 2
  have hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x := by
    intro m x
    unfold f
    rw [hu.field.1.per_w m x, PiLp.add_apply, nv_shift_y, add_zero]
  have hi := nv_fluid_move hl 0 t hp
  simp only [f, PiLp.add_apply, nv_offset_y, add_zero] at hi
  have hz : nvOffset l 0 0 = 0 := sub_self _
  simp only [CouetteFlow.kinetic, nvFlow, hz, add_zero, hi,
    nv_vol hl 0 t, nv_inertia hl 0 t]

private theorem nv_energy {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) :
    (nvFlow hl hρ hu hv).HasEnergyBalance := by
  let F := nvFlow hl hρ hu hv
  have hk (t : ℝ) : F.kinetic t = F.kinetic 0 := nv_kinetic hl hρ hu hv t
  have hp (t : ℝ) : F.potential t = 0 := by
    simp [F, CouetteFlow.potential, nvFlow]
  have hc : F.Dcoll = fun _ => 0 := by
    funext t
    simp [F, CouetteFlow.Dcoll, nvFlow]
  have hu₀ : F.Ucoll = fun _ => 0 := rfl
  have hd : F.Ddiss = fun _ => 0 := rfl
  have hw : F.visc = F.Pwall := nv_visc_move hl 0 hu.field.1
  change F.HasEnergyBalance
  constructor
  · intro T _
    rw [hk T, hp T, hp 0, hu₀, hw, hd]
    simp
  · intro T
    rw [hc]
    exact intervalIntegrable_const
  · intro T _
    rw [hc, hu₀, hd]
    simp
  · simp only [hk, hp, hu₀, sub_self, mul_zero]
    exact tendsto_const_nhds
  · simp only [hu₀, sub_self, mul_zero]
    exact tendsto_const_nhds
  · intro t i
    exact ((nv_couette_move hl 0 t hu.field).1.l2_w i).mono_measure
      (Measure.restrict_mono Set.diff_subset le_rfl)

private theorem nv_in_constant {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) :
    (nvFlow hl hρ hu hv).viscIn =
      fun _ => dissip 1 (nvArr hl 0).fluid (fun x => G x - H x) := by
  obtain ⟨V, O, h⟩ := hv.1
  funext t
  exact nv_diss_move hl 0 t (G := fun x => G x - H x)
    (fun m x => by rw [hu.field.1.per_G, h.1.per_G])

private theorem nv_average {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) :
    HasLongTimeAverage (nvFlow hl hρ hu hv).viscIn
      (dissip 1 (nvArr hl 0).fluid (fun x => G x - H x)) := by
  rw [nv_in_constant hl hρ hu hv]
  unfold HasLongTimeAverage
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hT.ne', one_mul]

private theorem nv_shells {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H)
    {L : ℝ} (hL : 2 * L ≤ l) :
    (nvFlow hl hρ hu hv).HasShells 1 L := by
  intro t
  change (∀ i, (nvArr hl t).B i = Metric.closedBall ((nvArr hl t).center i) 1) ∧
    (∀ i, L * 1 ≤ (nvArr hl t).center i 1 ∧ (nvArr hl t).center i 1 + L * 1 ≤ l) ∧
    ∀ (i j : Fin 1) (m : Fin 2 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * 1) ≤ ‖(nvArr hl t).center j + slabShift l l m - (nvArr hl t).center i‖
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [nv_center_eq]
    rfl
  · intro i
    rw [nv_center_eq, nv_center_y]
    constructor <;> linarith
  · intro i j m hm
    have hm' : m ≠ 0 := hm.resolve_left (not_not.mpr (Subsingleton.elim i j))
    rw [nv_center_eq, nv_center_eq, add_sub_cancel_left, mul_one]
    exact hL.trans (nv_shift_lower (by linarith) hm')

private theorem nv_relative {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) (t : ℝ) (i : Fin 1) :
    (nvFlow hl hρ hu hv).relConvect t i = midConvect 1 l (nvCenter l 0) u G := by
  funext r
  simp only [CouetteFlow.relConvect, nvFlow, nv_center_eq, midConvect]
  rw [show nvCenter l t + r + nvOffset l 0 t = nvCenter l 0 + r by
    unfold nvOffset
    abel]
  simp only [PiLp.add_apply, nv_center_y]

private theorem nv_unsteady {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H) (t : ℝ) (i : Fin 1) :
    (nvFlow hl hρ hu hv).relUnsteady (nvMovingAcc l u G) nvZero t i =
      fun _ => 0 := by
  funext r
  unfold CouetteFlow.relUnsteady
  rw [nv_relative hl hρ hu hv]
  simp only [nvMovingAcc, nvFlow, nv_center_eq, nvZero, sub_zero]
  rw [show nvCenter l t + r + nvOffset l 0 t = nvCenter l 0 + r by
    unfold nvOffset
    abel]
  exact sub_self _

private theorem nv_shell_meas (L : ℝ) : MeasurableSet (shell 1 L) := by
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

private theorem nv_pair_restrict {L K : ℝ} (hLK : L ≤ K)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell 1 L) w G)
    (f : E3 → E3) :
    pairing (shell 1 L) f w = pairing (shell 1 K) f w := by
  classical
  unfold pairing
  rw [← integral_indicator (nv_shell_meas L), ← integral_indicator (nv_shell_meas K)]
  apply integral_congr_ae
  filter_upwards [hw.zero_off] with x hx
  by_cases h : x ∈ shell 1 L
  · have h' : x ∈ shell 1 K := ⟨h.1, h.2.trans_le (by simpa using hLK)⟩
    rw [indicator_of_mem h, indicator_of_mem h']
  · rw [indicator_of_notMem h]
    by_cases h' : x ∈ shell 1 K
    · rw [indicator_of_mem h', hx h, inner_zero_right]
    · rw [indicator_of_notMem h']

private theorem nv_dual_mono {L K η ε : ℝ} (hLK : L ≤ K) (he : ε ≤ η)
    {f : E3 → E3} (hf : DualNormLe (shell 1 K) f ε) :
    DualNormLe (shell 1 L) f η := by
  intro w G hw
  have hw' : IsH10Sigma (shell 1 K) w G := by
    refine ⟨hw.weak, ?_, hw.l2_w, hw.l2_G, hw.div⟩
    filter_upwards [hw.zero_off] with x hx
    intro h
    apply hx
    intro hx'
    exact h ⟨hx'.1, hx'.2.trans_le (by simpa using hLK)⟩
  rw [nv_pair_restrict hLK hw]
  exact (hf w G hw').trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

private theorem nv_dual_zero {L η : ℝ} (hη : 0 ≤ η) :
    DualNormLe (shell 1 L) (fun _ => 0) η := by
  intro w G hw
  simp only [pairing, inner_zero_left, integral_zero, abs_zero]
  exact mul_nonneg hη (Real.sqrt_nonneg _)

private theorem nv_shell_inside {l L : ℝ} (hL : 1 < L) (hl : 4 * L < l)
    {r : E3} (hr : r ∈ shell 1 L) :
    r + nvCenter l 0 ∈ Metric.ball (nvCenter l 0) (l / 2) ∩
      {x : E3 | 0 < x 1 ∧ x 1 < l} := by
  have h : ‖r‖ < l / 2 := by linarith [hr.2]
  have h' := (nv_coord r 1).trans_lt h
  rw [abs_lt] at h'
  constructor
  · simpa [Metric.mem_ball, dist_eq_norm] using h
  · change 0 < (r + nvCenter l 0) 1 ∧ (r + nvCenter l 0) 1 < l
    rw [PiLp.add_apply, nv_center_y]
    constructor <;> linarith

private theorem nv_shell_int {l L : ℝ} (hL : 1 < L) (hl : 4 * L < l)
    {f : E3 → ℝ}
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (hi : IntegrableOn f (slabCell l l l) volume) :
    IntegrableOn (fun r => f (r + nvCenter l 0)) (shell 1 L) volume := by
  have hc : Continuous (fun x : E3 => x 1) := by fun_prop
  have hD : MeasurableSet (Metric.ball (nvCenter l 0) (l / 2) ∩
      {x : E3 | 0 < x 1 ∧ x 1 < l}) :=
    Metric.isOpen_ball.measurableSet.inter
      ((isOpen_lt continuous_const hc).inter
        (isOpen_lt hc continuous_const)).measurableSet
  have h := (nv_integrable_move (nvCenter l 0) hD f).mpr
    (nv_box_int (by linarith : 0 < l) hp hi (nvCenter l 0))
  exact h.mono_set (fun _ hr => nv_shell_inside hL hl hr)

private theorem nv_shell_l2 {l L : ℝ} (hL : 1 < L) (hl : 4 * L < l)
    {f : E3 → ℝ}
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (hi : LocallyIntegrable f volume)
    (h₂ : MemLp f 2 (volume.restrict (slabCell l l l))) :
    MemLp (fun r => f (r + nvCenter l 0)) 2 (volume.restrict (shell 1 L)) := by
  have hm := (nv_loc_move hi (nvCenter l 0)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq (hm.mono_measure Measure.restrict_le_self)]
  exact nv_shell_int hL hl (f := fun x => f x ^ 2)
    (fun m x => by rw [hp])
    ((memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).mp h₂)

private theorem nv_mid_pair {l L : ℝ} (hL : 1 < L) (hl : 4 * L < l)
    {u w : E3 → E3} {G K : E3 → M3}
    (hu : IsSlabField l l l u G) (hw : IsH10Sigma (shell 1 L) w K) :
    IntegrableOn (fun r => ⟪midConvect 1 l (nvCenter l 0) u G r, w r⟫)
      (shell 1 L) volume := by
  let c := nvCenter l 0
  let U := fun r : E3 => u (r + c)
  let A := fun r : E3 => G (r + c)
  have hU (i : Fin 3) : MemLp (fun r => U r i) 2 (volume.restrict (shell 1 L)) :=
    nv_shell_l2 hL hl (f := fun x => u x i)
      (fun m x => by rw [hu.per_w]) (hu.weak.locInt_u i) (hu.l2_w i)
  have hA (i j : Fin 3) :
      MemLp (fun r => A r i j) 2 (volume.restrict (shell 1 L)) :=
    nv_shell_l2 hL hl (f := fun x => G x i j)
      (fun m x => by rw [hu.per_G]) (hu.weak.locInt_G i j) (hu.l2_G i j)
  obtain ⟨C, hC, hsob⟩ := slab_sobolev
  have h₆ : IntegrableOn (fun r => ‖U r‖ ^ 6) (shell 1 L) volume :=
    nv_shell_int hL hl (f := fun x => ‖u x‖ ^ 6)
      (fun m x => by rw [hu.per_w]) (hsob l (by linarith) u G hu).1
  let P := 1 + |∫ r in shell 1 L, ‖U r‖ ^ 6|
  let Q := 1 + |∫ r in shell 1 L, frob (A r) (A r)|
  have hP : 1 ≤ P := le_add_of_nonneg_right (abs_nonneg _)
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (abs_nonneg _)
  have hp : (∫ r in shell 1 L, ‖U r‖ ^ 6) ≤ P ^ 6 := by
    apply le_trans _ (le_self_pow₀ hP (by decide))
    unfold P
    linarith [le_abs_self (∫ r in shell 1 L, ‖U r‖ ^ 6)]
  have hq : (∫ r in shell 1 L, frob (A r) (A r)) ≤ Q ^ 2 := by
    apply le_trans _ (le_self_pow₀ hQ (by decide))
    unfold Q
    linarith [le_abs_self (∫ r in shell 1 L, frob (A r) (A r))]
  obtain ⟨M, hM, hbound⟩ := shell_dual_bound hL
  have hmain := (hbound 1 zero_lt_one U A P Q (by linarith) (by linarith)
    (fun i => (hU i).aestronglyMeasurable) hA h₆ hp hq).1 w K hw
  letI : IsFiniteMeasure (volume.restrict (shell 1 L)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    have hsub : shell 1 L ⊆ Metric.closedBall (0 : E3) L := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hx.2]
    exact (measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hb : ∀ᵐ r ∂volume.restrict (shell 1 L), (r + c) 1 ∈ Set.Icc 0 l := by
    filter_upwards [ae_restrict_mem (nv_shell_meas L)] with r hr
    have h := (nv_shell_inside hL hl hr).2
    exact ⟨h.1.le, h.2.le⟩
  have hi := nv_pair_extra (l := l) (u := u) (G := G) (w := w)
    (D := shell 1 L) (fun r => r + c) (by fun_prop) hb hU hA
    (fun i => (hw.l2_w i).mono_measure Measure.restrict_le_self) hmain
  simpa only [midConvect, nvAcc, midRel, c, add_comm (nvCenter l 0)] using hi

-- Only the first summand needs an integrability hypothesis.
private theorem nv_dual_add {D : Set E3} {a b c : ℝ}
    {f g h : E3 → E3}
    (hf : DualNormLe D (fun x => f x - g x) a)
    (hg : DualNormLe D (fun x => g x - h x) b)
    (hi : ∀ w G, IsH10Sigma D w G →
      IntegrableOn (fun x => ⟪f x - g x, w x⟫) D volume)
    (hc : a + b ≤ c) (hc₀ : 0 ≤ c) :
    DualNormLe D (fun x => f x - h x) c := by
  intro w G hw
  by_cases ht : IntegrableOn (fun x => ⟪f x - h x, w x⟫) D volume
  · have h₁ := hi w G hw
    have h₂ : IntegrableOn (fun x => ⟪g x - h x, w x⟫) D volume := by
      have he : (fun x => ⟪g x - h x, w x⟫) =
          fun x => ⟪f x - h x, w x⟫ - ⟪f x - g x, w x⟫ := by
        funext x
        simp only [inner_sub_left]
        ring
      rw [he]
      exact ht.sub h₁
    have he : pairing D (fun x => f x - h x) w =
        pairing D (fun x => f x - g x) w + pairing D (fun x => g x - h x) w := by
      unfold pairing
      rw [← integral_add h₁ h₂]
      apply integral_congr_ae
      filter_upwards with x
      rw [← inner_add_left, sub_add_sub_cancel]
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ a * Real.sqrt (gradSq G) + b * Real.sqrt (gradSq G) :=
        add_le_add (hf w G hw) (hg w G hw)
      _ = (a + b) * Real.sqrt (gradSq G) := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  · unfold pairing
    rw [integral_undef ht, abs_zero]
    exact mul_nonneg hc₀ (Real.sqrt_nonneg _)

private theorem nv_dual_combine {l L a b : ℝ} (hL : 1 < L) (hl : 4 * L < l)
    {u v : E3 → E3} {G H : E3 → M3}
    (hu : IsSlabField l l l u G) (hv : IsSlabField l l l v H)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : DualNormLe (shell 1 L)
      (fun r => midConvect 1 l (nvCenter l 0) u G r -
        midConvect 1 l (nvCenter l 0) v H r) a)
    (hs : DualNormLe (shell 1 L)
      (fun r => midConvect 1 l (nvCenter l 0) v H r -
        convect (uIso 1 1) (uIso 1 1) r) b) :
    DualNormLe (shell 1 L)
      (fun r => midConvect 1 l (nvCenter l 0) u G r -
        convect (uIso 1 1) (uIso 1 1) r) (a + b) := by
  refine nv_dual_add hd hs ?_ le_rfl (add_nonneg ha hb)
  intro w K hw
  simp only [inner_sub_left]
  exact (nv_mid_pair hL hl hu hw).sub (nv_mid_pair hL hl hv hw)

private theorem nv_near {l ρ : ℝ} (hl : 4 < l) (hρ : 0 < ρ)
    {u v : E3 → E3} {G H : E3 → M3} {o : E3}
    (hu : IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 ρ u G o)
    (hv : (nvArr hl 0).IsStokesReference 1 1 v H)
    {K L ε η : ℝ} (hLK : L ≤ K) (he : ε ≤ η) (hη : 0 ≤ η)
    (hd : DualNormLe (shell 1 K)
      (fun r => midConvect 1 l (nvCenter l 0) u G r -
        convect (uIso 1 1) (uIso 1 1) r) ε) :
    (nvFlow hl hρ hu hv).IsNearIsolated (nvMovingAcc l u G) nvZero 1 L η := by
  apply Eventually.of_forall
  intro t i
  rw [nv_relative hl hρ hu hv, nv_unsteady hl hρ hu hv]
  change DualNormLe (shell 1 L)
      (fun r => midConvect 1 l (nvCenter l 0) u G r -
        convect (uIso 1 1) (uIso 1 1) r)
      (η * ((1 : ℝ) ^ 2 * (1 : ℝ) ^ (7 / 2 : ℝ))) ∧
    DualNormLe (shell 1 L) (fun _ => 0)
      (η * ((1 : ℝ) ^ 2 * (1 : ℝ) ^ (7 / 2 : ℝ)))
  simp only [one_pow, Real.one_rpow, one_mul, mul_one]
  exact ⟨nv_dual_mono hLK he hd, nv_dual_zero hη⟩

private def nvDensity (R : ℝ) (n : ℕ) : ℝ := R / ((n : ℝ) + 2)

private theorem nv_density_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < nvDensity R n := by
  unfold nvDensity
  positivity

private theorem nv_density_lt {R : ℝ} (hR : 0 < R) (n : ℕ) :
    nvDensity R n < R := by
  unfold nvDensity
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem nv_size_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  linarith

private theorem nv_density_tendsto {R : ℝ} (hR : 0 < R) :
    Tendsto (nvDensity R) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => nv_density_pos hR n⟩
  exact tendsto_const_nhds.div_atTop nv_size_tendsto

private theorem nv_large_cell {K C ε : ℝ} (hK : 1 < K) (hC : 0 < C) (he : 0 < ε) :
    ∃ l : ℝ, 4 * K < l ∧ C * (1 / l) ^ (3 / 2 : ℝ) ≤ ε := by
  obtain ⟨l, hl⟩ := exists_gt (max (4 * K) (C / ε))
  have h₁ := (le_max_left (4 * K) (C / ε)).trans_lt hl
  have h₂ := (le_max_right (4 * K) (C / ε)).trans_lt hl
  have hp : 0 < l := by linarith
  have hx : 1 / l ≤ 1 := by
    rw [div_le_iff₀ hp]
    linarith
  have hr : (1 / l) ^ (3 / 2 : ℝ) ≤ (1 / l) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) hx (by norm_num)
  rw [Real.rpow_one] at hr
  refine ⟨l, h₁, (mul_le_mul_of_nonneg_left hr hC.le).trans ?_⟩
  have h₃ := (div_lt_iff₀ he).mp h₂
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
  nlinarith

-- Choose the cell after fixing the largest shell required at this index.
private theorem nv_one_row (K ε : ℝ) (hK : 1 < K) (he : 0 < ε) :
    ∃ (F : ℕ → CouetteFlow 1) (acc : ℕ → ℝ → E3 → E3) (DIn : ℕ → ℝ),
      (∀ n, (F n).HasEnergyBalance ∧ 0 < (F n).ρf ∧ (F n).ρp = (fun _ => (F n).ρf) ∧
        (F n).SolvesNavierStokes (acc n) nvZero nvZero ∧
        HasLongTimeAverage (F n).viscIn (DIn n)) ∧
      Tendsto (fun n => (F n).Rep 1) atTop (𝓝[>] 0) ∧
      (∀ L : ℝ, 1 < L → L ≤ K → ∀ n, (F n).HasShells 1 L) ∧
      ∀ L η : ℝ, 1 < L → L ≤ K → 2 * ε ≤ η → ∀ n,
        (F n).IsNearIsolated (acc n) nvZero 1 L η := by
  obtain ⟨C, hC, hbranch⟩ := lem5_midplane hK
  obtain ⟨l, hlK, hsmall⟩ := nv_large_cell hK hC he
  have hl : 4 < l := by linarith
  have hlp : 0 < l := by linarith
  obtain ⟨R, hR, u, G, o, hsol, huniq, hs, hspin, hiso, hconv⟩ :=
    hbranch 1 1 1 l (nvArr hl 0) (nvCenter l 0)
      (by norm_num) (by norm_num) (by norm_num) (by simpa using hlK) (nv_mid hl 0)
  obtain ⟨R₁, hR₁, hclose⟩ := hconv ε he
  let r := min R R₁
  have hr : 0 < r := lt_min hR hR₁
  let ρ := nvDensity r
  have hρ (n : ℕ) : 0 < ρ n := nv_density_pos hr n
  have hρ₀ (n : ℕ) : ρ n < R :=
    (nv_density_lt hr n).trans_le (min_le_left _ _)
  have hρ₁ (n : ℕ) : ρ n < R₁ :=
    (nv_density_lt hr n).trans_le (min_le_right _ _)
  have hn (n : ℕ) :
      IsSteadyMidplaneFlow (nvArr hl 0) (nvCenter l 0) 1 1 (ρ n)
        (u (ρ n)) (G (ρ n)) (o (ρ n)) :=
    hsol (ρ n) (hρ n).le (by simpa using hρ₀ n)
  let F := fun n => nvFlow hl (hρ n) (hn n) hs
  let acc := fun n => nvMovingAcc l (u (ρ n)) (G (ρ n))
  let DIn := fun n => dissip 1 (nvArr hl 0).fluid (fun x => G (ρ n) x - G 0 x)
  refine ⟨F, acc, DIn, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨nv_energy hl (hρ n) (hn n) hs, hρ n, rfl,
      nv_navier hl (hρ n) (hn n) hs, nv_average hl (hρ n) (hn n) hs⟩
  · have heq : (fun n => (F n).Rep 1) = ρ := by
      funext n
      exact nv_rep hl (hρ n) (hn n) hs
    rw [heq]
    exact nv_density_tendsto hr
  · intro L hL hLK n
    exact nv_shells hl (hρ n) (hn n) hs (by linarith)
  · intro L η hL hLK hη n
    have h₀ : IsSlabField l l l (u 0) (G 0) := by
      obtain ⟨V, O, hv⟩ := hs.1
      exact hv.1
    have hd := (hclose (ρ n) (hρ n).le (by simpa using hρ₁ n)).1
    simp only [one_pow, Real.one_rpow, one_mul, mul_one] at hd hiso
    have hb : 0 ≤ C * (1 / l) ^ (3 / 2 : ℝ) := by positivity
    have hc := nv_dual_combine hK hlK (hn n).field.1 h₀ he.le hb hd hiso
    exact nv_near hl (hρ n) (hn n) hs hLK (by linarith) (by linarith) hc

private theorem nv_family :
    ∃ (F : ℕ → ℕ → CouetteFlow 1) (acc : ℕ → ℕ → ℝ → E3 → E3)
      (DIn : ℕ → ℕ → ℝ),
      (∀ k n, (F k n).HasEnergyBalance ∧ 0 < (F k n).ρf ∧ (F k n).ρp = (fun _ => (F k n).ρf) ∧
        (F k n).SolvesNavierStokes (acc k n) nvZero nvZero ∧
        HasLongTimeAverage (F k n).viscIn (DIn k n)) ∧
      (∀ k, Tendsto (fun n => (F k n).Rep 1) atTop (𝓝[>] 0)) ∧
      (∀ L > 1, ∀ᶠ k in atTop, ∀ n, (F k n).HasShells 1 L) ∧
      ∀ L > 1, ∀ η > 0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        (F k n).IsNearIsolated (acc k n) nvZero 1 L η := by
  let K := fun k : ℕ => (k : ℝ) + 2
  let ε := fun k : ℕ => 1 / K k
  have hK (k : ℕ) : 1 < K k := by
    unfold K
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he (k : ℕ) : 0 < ε k := by
    unfold ε K
    positivity
  choose F acc DIn hdata hrep hsh hnear using
    fun k => nv_one_row (K k) (ε k) (hK k) (he k)
  refine ⟨F, acc, DIn, hdata, hrep, ?_, ?_⟩
  · intro L hL
    filter_upwards [nv_size_tendsto.eventually (eventually_ge_atTop L)] with k hk
    exact hsh k L hL hk
  · intro L hL η hη
    have ht : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop nv_size_tendsto
    have ht' : Tendsto (fun k => 2 * ε k) atTop (𝓝 0) := by
      simpa using ht.const_mul 2
    filter_upwards [nv_size_tendsto.eventually (eventually_ge_atTop L),
      ht'.eventually (gt_mem_nhds hη)] with k hk hk'
    exact Eventually.of_forall (hnear k L η hL hk (le_of_lt hk'))

/-- The hypotheses of the divergence statement are satisfied: there is a family of flows with one neutrally
buoyant sphere, cell size growing with `k` and Reynolds number tending to zero with `n`, that satisfies
all hypotheses of Theorem 5 (iii) for every `L > 1`. So along it `Δμ_in/(μ₀ φ Re_p²) → ∞`. -/
theorem lem5_nonvacuous :
    ∃ (F : ℕ → ℕ → CouetteFlow 1) (acc : ℕ → ℕ → ℝ → E3 → E3) (dV dL : ℕ → ℕ → ℝ → Fin 1 → E3)
      (DIn : ℕ → ℕ → ℝ),
      (∀ k n, (F k n).HasEnergyBalance ∧ 0 < (F k n).ρf ∧ (F k n).ρp = (fun _ => (F k n).ρf) ∧
        (F k n).SolvesNavierStokes (acc k n) (dV k n) (dL k n) ∧
        HasLongTimeAverage (F k n).viscIn (DIn k n)) ∧
      (∀ k, Tendsto (fun n => (F k n).Rep 1) atTop (𝓝[>] 0)) ∧
      (∀ L > 1, ∀ᶠ k in atTop, ∀ n, (F k n).HasShells 1 L) ∧
      (∀ L > 1, ∀ η > 0, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        (F k n).IsNearIsolated (acc k n) (dV k n) 1 L η) ∧
      ∀ C : ℝ, ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        C ≤ (F k n).toViscosity (DIn k n) / ((F k n).μ * (F k n).phi * (F k n).Rep 1 ^ 2) := by
  obtain ⟨F, acc, DIn, hdata, hrep, hsh, hnear⟩ := nv_family
  refine ⟨F, acc, fun _ _ => nvZero, fun _ _ => nvZero, DIn,
    hdata, hrep, hsh, hnear, ?_⟩
  exact thm5_iii_divergence (κ := ℕ) (ν := ℕ) atTop atTop
    (N := fun _ _ => 1) F (fun _ _ => Nat.zero_lt_one) (fun k n => (hdata k n).2.1)
    acc (fun _ _ => nvZero) (fun _ _ => nvZero) (fun _ _ => 1)
    DIn (fun _ _ => zero_lt_one)
    (fun k n => (hdata k n).2.2.2.1)
    (fun L hL => (hsh L hL).mono fun _ h => Eventually.of_forall h) hnear
    (fun k n => (hdata k n).2.2.2.2)

end SuspensionViscosity
