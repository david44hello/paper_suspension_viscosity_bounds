-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Dissip
public import SuspensionViscosity.Proofs.WeakGrad

/-!
# Fields in the plane Couette cell
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {Lx H Lz : ℝ}

private def slabCoord (i : Fin 3) : E3 →L[ℝ] ℝ :=
  ({ toFun := fun x : E3 => x i
     map_add' := by intro x y; rfl
     map_smul' := by intro r x; rfl } : E3 →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem slabCoord_apply (i : Fin 3) (x : E3) :
    slabCoord i x = x i := rfl

private theorem slabShift_zero (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 0 = (m 0 : ℝ) * Lx := by
  simp [slabShift, basisVec]

private theorem slabShift_one (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 1 = 0 := by
  simp [slabShift, basisVec]

private theorem slabShift_two (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 2 = (m 1 : ℝ) * Lz := by
  simp [slabShift, basisVec]

private theorem slabShift_sub (m n : Fin 2 → ℤ) :
    slabShift Lx Lz (m - n) = slabShift Lx Lz m - slabShift Lx Lz n := by
  simp only [slabShift, Pi.sub_apply, Int.cast_sub, sub_mul, sub_smul]
  abel

private theorem slab_preserving :
    MeasurePreserving (fun x : E3 => fun i => x i) volume volume := by
  exact PiLp.volume_preserving_ofLp (Fin 3)

private theorem slab_box_measure (s : Fin 3 → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) :
    MeasurableSet {x : E3 | ∀ i, x i ∈ s i} ∧
      volume {x : E3 | ∀ i, x i ∈ s i} = ∏ i, volume (s i) := by
  let T : Set (Fin 3 → ℝ) := Set.univ.pi s
  have hT : MeasurableSet T := by
    have he : T = ⋂ i, (fun x : Fin 3 → ℝ => x i) ⁻¹' s i := by
      ext x
      simp [T, Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter fun i => (hs i).preimage (measurable_pi_apply i)
  have hp := slab_preserving
  have he : {x : E3 | ∀ i, x i ∈ s i} =
      (fun x : E3 => fun i => x i) ⁻¹' T := by
    ext x
    simp [T, Set.mem_pi]
  rw [he]
  refine ⟨hT.preimage hp.measurable, ?_⟩
  rw [hp.measure_preimage hT.nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi s) = _
  rw [Measure.pi_pi]

theorem vol_slabCell (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) :
    vol (slabCell Lx H Lz) = Lx * H * Lz ∧ MeasurableSet (slabCell Lx H Lz) ∧
      volume (slabCell Lx H Lz) < ⊤ := by
  let s : Fin 3 → Set ℝ := ![Ico 0 Lx, Ioo 0 H, Ico 0 Lz]
  have hs : ∀ i, MeasurableSet (s i) := by
    intro i
    fin_cases i
    · exact measurableSet_Ico
    · exact measurableSet_Ioo
    · exact measurableSet_Ico
  have he : slabCell Lx H Lz = {x : E3 | ∀ i, x i ∈ s i} := by
    ext x
    constructor
    · rintro ⟨hx, hy, hz⟩ i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · intro hx
      exact ⟨hx 0, hx 1, hx 2⟩
  obtain ⟨hm, hv⟩ := slab_box_measure s hs
  rw [← he] at hm hv
  have hv' : volume (slabCell Lx H Lz) =
      ENNReal.ofReal Lx * ENNReal.ofReal H * ENNReal.ofReal Lz := by
    rw [hv]
    simp [s, Fin.prod_univ_succ, Real.volume_Ico, Real.volume_Ioo, mul_assoc]
  refine ⟨?_, hm, ?_⟩
  · rw [vol, hv']
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hLx.le,
      ENNReal.toReal_ofReal hH.le, ENNReal.toReal_ofReal hLz.le]
  · rw [hv']
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top

theorem IsSlabField.add {w v : E3 → E3} {G K : E3 → M3} (hw : IsSlabField Lx H Lz w G)
    (hv : IsSlabField Lx H Lz v K) : IsSlabField Lx H Lz (fun x => w x + v x) (fun x => G x + K x) := by
  refine ⟨hw.weak.add hv.weak, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x
    rw [hw.per_w m x, hv.per_w m x]
  · intro m x
    rw [hw.per_G m x, hv.per_G m x]
  · filter_upwards [hw.zero_off, hv.zero_off] with x hx hy
    intro h
    rw [hx h, hy h, zero_add]
  · intro i
    exact (hw.l2_w i).add (hv.l2_w i)
  · intro i j
    exact (hw.l2_G i j).add (hv.l2_G i j)

theorem IsSlabField.smul {w : E3 → E3} {G : E3 → M3} (r : ℝ) (hw : IsSlabField Lx H Lz w G) :
    IsSlabField Lx H Lz (fun x => r • w x) (fun x => r • G x) := by
  refine ⟨hw.weak.smul r, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x
    rw [hw.per_w m x]
  · intro m x
    rw [hw.per_G m x]
  · filter_upwards [hw.zero_off] with x hx
    intro h
    rw [hx h, smul_zero]
  · intro i
    exact (hw.l2_w i).const_smul r
  · intro i j
    exact (hw.l2_G i j).const_smul r

private theorem slab_level_null (a : ℝ) :
    ∀ᵐ x : E3, x 1 ≠ a := by
  let s : ℕ → Fin 3 → Set ℝ := fun n =>
    ![Icc (-(n : ℝ)) n, {a}, Icc (-(n : ℝ)) n]
  let B : ℕ → Set E3 := fun n => {x | ∀ i, x i ∈ s n i}
  have hn : ∀ n, volume (B n) = 0 := by
    intro n
    have hs : ∀ i, MeasurableSet (s n i) := by
      intro i
      fin_cases i
      · exact measurableSet_Icc
      · exact measurableSet_singleton a
      · exact measurableSet_Icc
    rw [show volume (B n) = _ from (slab_box_measure (s n) hs).2]
    simp [s, Fin.prod_univ_succ]
  have hc : {x : E3 | ¬ x 1 ≠ a} ⊆ ⋃ n, B n := by
    intro x hx
    have hy : x 1 = a := not_ne_iff.mp hx
    obtain ⟨n, hn'⟩ := exists_nat_gt (max |x 0| |x 2|)
    have h0 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hn')
    have h2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hn')
    refine mem_iUnion.mpr ⟨n, ?_⟩
    intro i
    fin_cases i
    · exact ⟨h0.1.le, h0.2.le⟩
    · exact hy
    · exact ⟨h2.1.le, h2.2.le⟩
  exact ae_iff.mpr (measure_mono_null hc (measure_iUnion_null hn))

private theorem slab_gradient_off {w : E3 → E3} {G : E3 → M3}
    (hw : IsSlabField Lx H Lz w G) :
    ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → G x = 0 := by
  let U := {x : E3 | x 1 < 0 ∨ H < x 1}
  have hu : IsOpen U :=
    (isOpen_lt (slabCoord 1).continuous continuous_const).union
      (isOpen_lt continuous_const (slabCoord 1).continuous)
  have hf : ∀ᵐ x ∂volume.restrict U, w x = (0 : E3) + mulV 0 x := by
    filter_upwards [ae_restrict_of_ae hw.zero_off, ae_restrict_mem hu.measurableSet]
      with x hx hxU
    have hz : w x = 0 := hx (by
      rcases hxU with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le)
    rw [hz, zero_add]
    ext i
    simp [mulV]
  have hg := (ae_restrict_iff' hu.measurableSet).mp
    (hw.weak.eq_of_affine_on hu 0 0 hf)
  filter_upwards [hg, slab_level_null 0, slab_level_null H] with x hx h0 hH
  intro h
  apply hx
  rcases h with h | h
  · exact Or.inl (lt_of_le_of_ne h h0)
  · exact Or.inr (lt_of_le_of_ne h (Ne.symm hH))

private def slabRamp (L t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t / L - 1)

private def slabHat (L t : ℝ) : ℝ :=
  slabRamp L t - slabRamp L (t - L)

private theorem slabHat_smooth (L : ℝ) : ContDiff ℝ ∞ (slabHat L) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold slabHat slabRamp
  fun_prop

private theorem slabRamp_zero {L t : ℝ} (hL : 0 < L) (ht : 3 * t ≤ L) :
    slabRamp L t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ hL]
  linarith

private theorem slabRamp_one {L t : ℝ} (hL : 0 < L) (ht : 2 * L ≤ 3 * t) :
    slabRamp L t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hL]
  linarith

private theorem slabHat_off {L t : ℝ} (hL : 0 < L) (ht : t ∉ Ico 0 (L + L)) :
    ∀ᶠ s in 𝓝 t, slabHat L s = 0 := by
  by_cases h : t < 0
  · filter_upwards [Iio_mem_nhds (show t < L / 3 by linarith)] with s hs
    change s < L / 3 at hs
    rw [slabHat, slabRamp_zero hL (by linarith),
      slabRamp_zero hL (by linarith), sub_self]
  · have h' : L + L ≤ t := le_of_not_gt fun hlt => ht ⟨le_of_not_gt h, hlt⟩
    filter_upwards [Ioi_mem_nhds (show 5 * L / 3 < t by linarith)] with s hs
    change 5 * L / 3 < s at hs
    rw [slabHat, slabRamp_one hL (by linarith),
      slabRamp_one hL (by linarith), sub_self]

private theorem slabHat_sum {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ico 0 L) :
    ∀ᶠ s in 𝓝 t, slabHat L s + slabHat L (s + L) = 1 := by
  rcases ht with ⟨ht, ht'⟩
  filter_upwards [Ioo_mem_nhds (show -L / 3 < t by linarith)
    (show t < 4 * L / 3 by linarith)] with s hs
  rcases hs with ⟨hs, hs'⟩
  rw [slabHat, slabHat, add_sub_cancel_right,
    slabRamp_zero hL (show 3 * (s - L) ≤ L by linarith),
    slabRamp_one hL (show 2 * L ≤ 3 * (s + L) by linarith)]
  ring

private def slabX (L : ℝ) : E3 := L • basisVec 0

private def slabZ (L : ℝ) : E3 := L • basisVec 2

private theorem slabX_shift (Lx Lz : ℝ) :
    slabX Lx = slabShift Lx Lz ![1, 0] := by
  simp [slabX, slabShift]

private theorem slabZ_shift (Lx Lz : ℝ) :
    slabZ Lz = slabShift Lx Lz ![0, 1] := by
  simp [slabZ, slabShift]

private def slabSum (Lx Lz : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  (f x + f (x + slabX Lx)) +
    (f (x + slabZ Lz) + f (x + slabZ Lz + slabX Lx))

private theorem slab_integrable_translate {f : E3 → ℝ} (hf : Integrable f volume)
    (v : E3) : Integrable (fun x => f (x + v)) volume := by
  have hp : MeasurePreserving (fun x : E3 => x + v) volume volume :=
    measurePreserving_add_right volume v
  have hi : Integrable f (Measure.map (fun x : E3 => x + v) volume) := by
    rw [hp.map_eq]
    exact hf
  exact (integrable_map_measure hi.aestronglyMeasurable hp.measurable.aemeasurable).mp hi

private theorem slab_fold_one (i : Fin 3) {L : ℝ} (hL : 0 < L)
    (v : E3) (hv : v i = L) (f : E3 → ℝ) (hf : Integrable f volume)
    (hz : ∀ x, x i ∉ Ico 0 (L + L) → f x = 0) :
    (∫ x, f x) =
      ∫ x, {y : E3 | y i ∈ Ico 0 L}.indicator (fun y => f y + f (y + v)) x := by
  let A := {y : E3 | y i ∈ Ico 0 L}
  have hm : MeasurableSet A := measurableSet_Ico.preimage (slabCoord i).measurable
  let g := A.indicator f
  let k := A.indicator (fun x => f (x + v))
  have hg : Integrable g volume := hf.indicator hm
  have hk : Integrable k volume :=
    (slab_integrable_translate hf v).indicator hm
  have hk' : Integrable (fun x => k (x + -v)) volume :=
    slab_integrable_translate hk (-v)
  calc
    (∫ x, f x) = ∫ x, g x + k (x + -v) := by
      apply integral_congr_ae
      filter_upwards with x
      have he : x + -v + v = x := by abel
      have hi : (x + -v) i = x i - L := by
        simp [hv, sub_eq_add_neg]
      by_cases hx : x ∈ A
      · have hx' : x + -v ∉ A := by
          change ¬ ((0 ≤ (x + -v) i) ∧ (x + -v) i < L)
          rw [hi]
          change 0 ≤ x i ∧ x i < L at hx
          intro h
          linarith [h.1, hx.2]
        simp [g, k, hx, hx']
      · by_cases hx' : x + -v ∈ A
        · simp [g, k, hx, hx', he]
        · have hn : x i ∉ Ico 0 (L + L) := by
            intro h
            rcases h with ⟨h0, h2⟩
            by_cases h1 : x i < L
            · exact hx ⟨h0, h1⟩
            · apply hx'
              change 0 ≤ (x + -v) i ∧ (x + -v) i < L
              rw [hi]
              constructor <;> linarith
          simp [g, k, hx, hx', hz x hn]
    _ = ∫ x, g x + k x := by
      rw [integral_add hg hk', integral_add hg hk, integral_add_right_eq_self]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ A
      · simp [g, k, A] at hx ⊢
        simp [hx.1, hx.2]
      · change g x + k x = A.indicator (fun y => f y + f (y + v)) x
        simp [g, k, hx]

private theorem slab_fold (hLx : 0 < Lx) (hLz : 0 < Lz)
    (f : E3 → ℝ) (hf : Integrable f volume)
    (hx : ∀ x, x 0 ∉ Ico 0 (Lx + Lx) → f x = 0)
    (hz : ∀ x, x 2 ∉ Ico 0 (Lz + Lz) → f x = 0)
    (hy : ∀ᵐ x, x 1 ∉ Ioo 0 H → f x = 0) :
    (∫ x, f x) = ∫ x in slabCell Lx H Lz, slabSum Lx Lz f x := by
  let A := {x : E3 | x 0 ∈ Ico 0 Lx}
  let B := {x : E3 | x 2 ∈ Ico 0 Lz}
  let g := A.indicator (fun x => f x + f (x + slabX Lx))
  have hm : MeasurableSet A := measurableSet_Ico.preimage (slabCoord 0).measurable
  have hg : Integrable g volume :=
    (hf.add (slab_integrable_translate hf (slabX Lx))).indicator hm
  have hgZ : ∀ x, x 2 ∉ Ico 0 (Lz + Lz) → g x = 0 := by
    intro x h
    have h' : (x + slabX Lx) 2 ∉ Ico 0 (Lz + Lz) := by
      simpa [slabX, basisVec] using h
    by_cases ha : x ∈ A <;> simp [g, ha, hz x h, hz _ h']
  have hY (v : E3) (hv : v 1 = 0) :
      ∀ᵐ x, x 1 ∉ Ioo 0 H → f (x + v) = 0 := by
    have hh := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae hy
    filter_upwards [hh] with x h
    intro h'
    apply h
    simpa [hv] using h'
  have hmx : (slabX Lx) 0 = Lx := by
    simp [slabX, basisVec]
  have hmz : (slabZ Lz) 2 = Lz := by
    simp [slabZ, basisVec]
  have hmC : MeasurableSet (slabCell Lx H Lz) := by
    exact hm.inter ((measurableSet_Ioo.preimage (slabCoord 1).measurable).inter
      (measurableSet_Ico.preimage (slabCoord 2).measurable))
  calc
    (∫ x, f x) = ∫ x, g x := slab_fold_one 0 hLx _ hmx f hf hx
    _ = ∫ x, B.indicator (fun y => g y + g (y + slabZ Lz)) x :=
      slab_fold_one 2 hLz _ hmz g hg hgZ
    _ = ∫ x, (slabCell Lx H Lz).indicator (slabSum Lx Lz f) x := by
      apply integral_congr_ae
      have hvx : slabX Lx 1 = 0 := by
        simp [slabX, basisVec]
      have hvz : slabZ Lz 1 = 0 := by
        simp [slabZ, basisVec]
      filter_upwards [hy, hY _ hvx, hY _ hvz,
        hY (slabZ Lz + slabX Lx) (by simp [hvx, hvz])] with x h0 h1 h2 h3
      have ha : x + slabZ Lz ∈ A ↔ x ∈ A := by
        simp [A, slabZ, basisVec]
      have hc : x ∈ slabCell Lx H Lz ↔ x ∈ A ∧ x 1 ∈ Ioo 0 H ∧ x ∈ B :=
        Iff.rfl
      by_cases hA : x ∈ A
      · have hA' := ha.mpr hA
        by_cases hB : x ∈ B
        · by_cases hC : x 1 ∈ Ioo 0 H
          · have hxC := hc.mpr ⟨hA, hC, hB⟩
            simp [g, hA, hA', hB, hxC, slabSum]
          · have hxC : x ∉ slabCell Lx H Lz := fun h => hC (hc.mp h).2.1
            have h3' : f (x + slabZ Lz + slabX Lx) = 0 := by
              rw [add_assoc]
              exact h3 hC
            simp [g, hA, hA', hB, hxC, h0 hC, h1 hC, h2 hC, h3']
        · have hxC : x ∉ slabCell Lx H Lz := fun h => hB (hc.mp h).2.2
          simp [hB, hxC]
      · have hA' : x + slabZ Lz ∉ A := fun h => hA (ha.mp h)
        have hxC : x ∉ slabCell Lx H Lz := fun h => hA (hc.mp h).1
        by_cases hB : x ∈ B <;> simp [g, hA, hA', hB, hxC]
    _ = _ := integral_indicator hmC

private theorem slab_fderiv_zero {φ : E3 → ℝ} {x : E3}
    (h : ∀ᶠ y in 𝓝 x, φ y = 0) : fderiv ℝ φ x = 0 := by
  have he : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h
  rw [he.fderiv_eq]
  simp

private theorem slab_mul_integrableOn {f g : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) {K : Set E3} (hK : IsCompact K) :
    IntegrableOn (fun x => f x * g x) K volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable f (volume.restrict K) := hf.integrableOn_isCompact hK
  refine (hi.norm.mul_const C).mono'
    (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)

private theorem slab_mul_integrable {f g : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) {K : Set E3} (hK : IsCompact K)
    (hz : ∀ x ∉ K, g x = 0) :
    Integrable (fun x => f x * g x) volume := by
  have hi : Integrable (K.indicator (fun x => f x * g x)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (slab_mul_integrableOn hf hg hK)
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, hz x hx]

private theorem slab_support_off {φ : E3 → ℝ} {x : E3} (hx : x ∉ tsupport φ) :
    ∀ᶠ y in 𝓝 x, φ y = 0 := by
  have hn : (tsupport φ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  filter_upwards [hn] with y hy
  by_contra h
  exact hy (subset_closure (show y ∈ Function.support φ from h))

private theorem slab_test_exists (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (a b : ℝ) :
    ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x : E3, x 0 ∉ Ico 0 (Lx + Lx) → ∀ᶠ y in 𝓝 x, φ y = 0) ∧
      (∀ x : E3, x 2 ∉ Ico 0 (Lz + Lz) → ∀ᶠ y in 𝓝 x, φ y = 0) ∧
      ∀ x ∈ slabCell Lx H Lz, ∀ᶠ y in 𝓝 x, slabSum Lx Lz φ y = a + b * y 1 := by
  let β : ℝ → ℝ := fun t =>
    Real.smoothTransition (t + 1) - Real.smoothTransition (t - H)
  let φ : E3 → ℝ := fun x =>
    slabHat Lx (x 0) * slabHat Lz (x 2) * β (x 1) * (a + b * x 1)
  have hb : ContDiff ℝ ∞ β := by
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    unfold β
    fun_prop
  have hφ : ContDiff ℝ ∞ φ := by
    have h0 := (slabHat_smooth Lx).comp (slabCoord 0).contDiff
    have h2 := (slabHat_smooth Lz).comp (slabCoord 2).contDiff
    have h1 := hb.comp (slabCoord 1).contDiff
    exact ((h0.mul h2).mul h1).mul
      (contDiff_const.add (contDiff_const.mul (slabCoord 1).contDiff))
  have hx : ∀ x : E3, x 0 ∉ Ico 0 (Lx + Lx) → ∀ᶠ y in 𝓝 x, φ y = 0 := by
    intro x h
    have he := (slabCoord 0).continuous.continuousAt.eventually (slabHat_off hLx h)
    filter_upwards [he] with y hy
    change slabHat Lx (y 0) = 0 at hy
    simp [φ, hy]
  have hz : ∀ x : E3, x 2 ∉ Ico 0 (Lz + Lz) → ∀ᶠ y in 𝓝 x, φ y = 0 := by
    intro x h
    have he := (slabCoord 2).continuous.continuousAt.eventually (slabHat_off hLz h)
    filter_upwards [he] with y hy
    change slabHat Lz (y 2) = 0 at hy
    simp [φ, hy]
  refine ⟨φ, hφ, ?_, hx, hz, ?_⟩
  · let e : (Fin 3 → ℝ) →ₗ[ℝ] E3 :=
      { toFun := WithLp.toLp 2
        map_add' := by intro x y; rfl
        map_smul' := by intro r x; rfl }
    let K : Set E3 := e '' Icc ![0, -1, 0] ![Lx + Lx, H + 1, Lz + Lz]
    have hK : IsCompact K := isCompact_Icc.image e.continuous_of_finiteDimensional
    have hsub : Function.support φ ⊆ K := by
      intro x h
      have hn : φ x ≠ 0 := h
      have h0 : x 0 ∈ Ico 0 (Lx + Lx) := by
        by_contra h'
        exact hn (hx x h').self_of_nhds
      have h2 : x 2 ∈ Ico 0 (Lz + Lz) := by
        by_contra h'
        exact hn (hz x h').self_of_nhds
      have h1 : -1 ≤ x 1 ∧ x 1 ≤ H + 1 := by
        constructor
        · by_contra! h'
          have he : β (x 1) = 0 := by
            unfold β
            rw [Real.smoothTransition.zero_of_nonpos (show x 1 + 1 ≤ 0 by linarith),
              Real.smoothTransition.zero_of_nonpos (show x 1 - H ≤ 0 by linarith),
              sub_self]
          exact hn (by simp [φ, he])
        · by_contra! h'
          have he : β (x 1) = 0 := by
            unfold β
            rw [Real.smoothTransition.one_of_one_le (show 1 ≤ x 1 + 1 by linarith),
              Real.smoothTransition.one_of_one_le (show 1 ≤ x 1 - H by linarith),
              sub_self]
          exact hn (by simp [φ, he])
      refine ⟨fun i => x i, ⟨?_, ?_⟩, rfl⟩
      · intro i
        fin_cases i
        · exact h0.1
        · exact h1.1
        · exact h2.1
      · intro i
        fin_cases i
        · exact h0.2.le
        · exact h1.2
        · exact h2.2.le
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  · intro x h
    obtain ⟨h0, h1, h2⟩ := h
    have e0 := (slabCoord 0).continuous.continuousAt.eventually (slabHat_sum hLx h0)
    have e2 := (slabCoord 2).continuous.continuousAt.eventually (slabHat_sum hLz h2)
    have e1 := (slabCoord 1).continuous.continuousAt.eventually
      (Ioo_mem_nhds h1.1 h1.2)
    filter_upwards [e0, e1, e2] with y hy0 hy1 hy2
    change slabHat Lx (y 0) + slabHat Lx (y 0 + Lx) = 1 at hy0
    change slabHat Lz (y 2) + slabHat Lz (y 2 + Lz) = 1 at hy2
    change 0 < y 1 ∧ y 1 < H at hy1
    have he : β (y 1) = 1 := by
      unfold β
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ y 1 + 1 by linarith [hy1.1]),
        Real.smoothTransition.zero_of_nonpos (show y 1 - H ≤ 0 by linarith [hy1.2]),
        sub_zero]
    calc
      slabSum Lx Lz φ y =
          (slabHat Lx (y 0) + slabHat Lx (y 0 + Lx)) *
          (slabHat Lz (y 2) + slabHat Lz (y 2 + Lz)) * (a + b * y 1) := by
            simp [slabSum, φ, slabX, slabZ, basisVec, he]
            <;> ring
      _ = _ := by rw [hy0, hy2, one_mul, one_mul]

private theorem slab_sum_deriv {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x : E3} {a b : ℝ}
    (he : ∀ᶠ y in 𝓝 x, slabSum Lx Lz φ y = a + b * y 1) (j : Fin 3) :
    slabSum Lx Lz (fun y => fderiv ℝ φ y (basisVec j)) x = b * basisVec j 1 := by
  have hd := hφ.differentiable (by simp)
  have ht (v : E3) : HasFDerivAt (fun y => φ (y + v)) (fderiv ℝ φ (x + v)) x := by
    simpa [Function.comp_def] using
      (hd (x + v)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const v)
  have htt : HasFDerivAt (fun y => φ (y + slabZ Lz + slabX Lx))
      (fderiv ℝ φ (x + slabZ Lz + slabX Lx)) x := by
    simpa only [add_assoc] using ht (slabZ Lz + slabX Lx)
  have hs := ((hd x).hasFDerivAt.add (ht (slabX Lx))).add
    ((ht (slabZ Lz)).add htt)
  have hl : HasFDerivAt (fun y : E3 => a + b * y 1) (b • slabCoord 1) x :=
    ((slabCoord 1).hasFDerivAt.const_smul b).const_add a
  have he' : slabSum Lx Lz φ =ᶠ[𝓝 x] fun y => a + b * y 1 := he
  have eq := hs.unique (hl.congr_of_eventuallyEq he')
  have h := congrArg (fun T : E3 →L[ℝ] ℝ => T (basisVec j)) eq
  simpa [slabSum, slabCoord_apply] using h

private theorem slab_weighted_integral (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (f ψ p : E3 → ℝ) (hi : Integrable (fun x => f x * ψ x) volume)
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift Lx Lz m) = f x)
    (hy : ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → f x = 0)
    (hx : ∀ x : E3, x 0 ∉ Ico 0 (Lx + Lx) → ψ x = 0)
    (hz : ∀ x : E3, x 2 ∉ Ico 0 (Lz + Lz) → ψ x = 0)
    (hs : ∀ x ∈ slabCell Lx H Lz, slabSum Lx Lz ψ x = p x) :
    (∫ x, f x * ψ x) = ∫ x in slabCell Lx H Lz, f x * p x := by
  have h0 : ∀ᵐ x, x 1 ∉ Ioo 0 H → f x * ψ x = 0 := by
    filter_upwards [hy] with x h
    intro h'
    have he : x 1 ≤ 0 ∨ H ≤ x 1 := by
      by_cases h1 : 0 < x 1
      · exact Or.inr (le_of_not_gt fun h2 => h' ⟨h1, h2⟩)
      · exact Or.inl (le_of_not_gt h1)
    rw [h he, zero_mul]
  rw [slab_fold hLx hLz _ hi
    (fun x h => by rw [hx x h, mul_zero])
    (fun x h => by rw [hz x h, mul_zero]) h0]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (vol_slabCell hLx hH hLz).2.1] with x h
  have hX (y : E3) : f (y + slabX Lx) = f y := by
    rw [slabX_shift Lx Lz, hp]
  have hZ (y : E3) : f (y + slabZ Lz) = f y := by
    rw [slabZ_shift Lx Lz, hp]
  rw [← hs x h]
  simp only [slabSum, hX, hZ]
  ring

private theorem slab_moment (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G)
    (i j : Fin 3) (a b : ℝ) :
    (∫ x in slabCell Lx H Lz, w x i * (b * basisVec j 1)) =
      -(∫ x in slabCell Lx H Lz, G x i j * (a + b * x 1)) := by
  obtain ⟨φ, hφ, hc, hx, hz, hs⟩ := slab_test_exists hLx hH hLz a b
  let D := fun x => fderiv ℝ φ x (basisVec j)
  have hD : Continuous D :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hiD : Integrable (fun x => w x i * D x) volume := by
    apply slab_mul_integrable (hw.weak.locInt_u i) hD
      (show IsCompact (tsupport φ) from hc)
    intro x h
    simp [D, slab_fderiv_zero (slab_support_off h)]
  have hiφ : Integrable (fun x => G x i j * φ x) volume := by
    apply slab_mul_integrable (hw.weak.locInt_G i j) hφ.continuous
      (show IsCompact (tsupport φ) from hc)
    intro x h
    exact (slab_support_off h).self_of_nhds
  have hw0 : ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → w x i = 0 := by
    filter_upwards [hw.zero_off] with x h
    intro he
    simp [h he]
  have hg0 : ∀ᵐ x, (x 1 ≤ 0 ∨ H ≤ x 1) → G x i j = 0 := by
    filter_upwards [slab_gradient_off hw] with x h
    intro he
    simp [h he]
  have hw' := slab_weighted_integral hLx hH hLz (fun x => w x i) D
    (fun _ => b * basisVec j 1) hiD
    (fun m x => by rw [hw.per_w m x]) hw0
    (fun x h => by simp [D, slab_fderiv_zero (hx x h)])
    (fun x h => by simp [D, slab_fderiv_zero (hz x h)])
    (fun x h => slab_sum_deriv hφ (hs x h) j)
  have hg' := slab_weighted_integral hLx hH hLz (fun x => G x i j) φ
    (fun x => a + b * x 1) hiφ
    (fun m x => by rw [hw.per_G m x]) hg0
    (fun x h => (hx x h).self_of_nhds)
    (fun x h => (hz x h).self_of_nhds)
    (fun x h => (hs x h).self_of_nhds)
  rw [← hw', ← hg']
  exact hw.weak.parts φ hφ hc i j

/-- The gradient of a field that vanishes on the walls has mean zero. -/
theorem IsSlabField.integral_grad_eq_zero (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G) (i j : Fin 3) :
    ∫ x in slabCell Lx H Lz, G x i j = 0 := by
  have h := slab_moment hLx hH hLz hw i j 1 0
  simpa using h.symm

private theorem slab_distribution_zero (f : E3 → ℝ) (hf : LocallyIntegrable f volume)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * φ x = 0) :
    f =ᵐ[volume] fun _ => 0 := by
  have hg : IsWeakGrad (fun _ => (0 : E3))
      (fun x => Matrix.of fun _ _ => f x) := by
    constructor
    · intro i
      exact (show LocallyIntegrable (fun _ : E3 => (0 : ℝ)) volume from
        locallyIntegrable_zero)
    · intro i j
      exact hf
    · intro φ hφ hc i j
      simp [h φ hφ hc]
  have hz : IsWeakGrad (fun _ => (0 : E3)) (fun _ => (0 : M3)) := by
    have he : (fun x : E3 => (0 : E3) + mulV 0 x) = fun _ => (0 : E3) := by
      funext x
      ext i
      simp [mulV]
    rw [← he]
    exact isWeakGrad_affine 0 0
  filter_upwards [hg.unique hz] with x hx
  exact congrArg (fun A : M3 => A 0 0) hx

private theorem slab_translate_test (f : E3 → ℝ) (hf : LocallyIntegrable f volume)
    (hd : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (basisVec 1) = 0)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f x * φ (x + s • basisVec 1)) 0 t := by
  let v := basisVec 1
  let I := Icc (t - 1) (t + 1)
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have ht : t ∈ I := mem_of_mem_nhds hI
  let K := (fun p : E3 × ℝ => p.1 - p.2 • v) '' (tsupport φ ×ˢ I)
  have hk : IsCompact (tsupport φ) := hc
  have hK : IsCompact K :=
    (hk.prod (show IsCompact I from isCompact_Icc)).image
      (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hback (s : ℝ) (hs : s ∈ I) (x : E3) (hx : x + s • v ∈ tsupport φ) :
      x ∈ K :=
    ⟨(x + s • v, s), ⟨hx, hs⟩, add_sub_cancel_right _ _⟩
  let F := fun (s : ℝ) (x : E3) => f x * φ (x + s • v)
  let D := fun (s : ℝ) (x : E3) => f x * fderiv ℝ φ (x + s • v) v
  have hshift (s : ℝ) : ContDiff ℝ ∞ (fun x : E3 => x + s • v) := by
    fun_prop
  have hcont : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hFi (s : ℝ) (hs : s ∈ I) : Integrable (F s) volume := by
    apply slab_mul_integrable hf (hφ.continuous.comp (hshift s).continuous) hK
    intro x hx
    exact (slab_support_off (show x + s • v ∉ tsupport φ from
      fun hy => hx (hback s hs x hy))).self_of_nhds
  have hDi : Integrable (D t) volume := by
    apply slab_mul_integrable hf (hcont.comp (hshift t).continuous) hK
    intro x hx
    have hn : x + t • v ∉ tsupport φ := fun hy => hx (hback t ht x hy)
    change fderiv ℝ φ (x + t • v) v = 0
    simp [slab_fderiv_zero (slab_support_off hn)]
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hcont.continuousOn
  let B := K.indicator (fun x => ‖f x‖ * |C|)
  have hBi : Integrable B volume := by
    have hi : Integrable f (volume.restrict K) := hf.integrableOn_isCompact hK
    exact (integrable_indicator_iff hK.measurableSet).mpr (hi.norm.mul_const |C|)
  have hbound : ∀ᵐ x ∂volume, ∀ s ∈ I, ‖D s x‖ ≤ B x := by
    filter_upwards with x
    intro s hs
    by_cases hy : x + s • v ∈ tsupport φ
    · have hx := hback s hs x hy
      unfold D B
      rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hC _ hy).trans (le_abs_self C)) (norm_nonneg _)
    · have he : D s x = 0 := by
        simp [D, slab_fderiv_zero (slab_support_off hy)]
      rw [he, norm_zero]
      by_cases hx : x ∈ K
      · unfold B
        rw [Set.indicator_of_mem hx]
        exact mul_nonneg (norm_nonneg _) (abs_nonneg _)
      · simp [B, hx]
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ I, HasDerivAt (fun r => F r x) (D s x) s := by
    filter_upwards with x
    intro s _
    have ha : HasDerivAt (fun r : ℝ => x + r • v) v s := by
      simpa using (((hasDerivAt_id' s).smul_const v).const_add x)
    have hb := ((hφ.differentiable (by simp)) (x + s • v)).hasFDerivAt
    exact (hb.comp_hasDerivAt s ha).const_mul (f x)
  have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [hI] with s hs
    exact (hFi s hs).aestronglyMeasurable
  have hr := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) hI hFm (hFi t ht) hDi.aestronglyMeasurable
    hbound hBi hdiff).2
  let ψ : E3 → ℝ := fun x => φ (x + t • v)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (hshift t)
  have hψc : HasCompactSupport ψ := by
    have hsub : Function.support ψ ⊆ K := by
      intro x hx
      apply hback t ht x
      exact subset_closure (show x + t • v ∈ Function.support φ from hx)
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  have he (x : E3) : fderiv ℝ ψ x = fderiv ℝ φ (x + t • v) := by
    have ha : HasFDerivAt ψ (fderiv ℝ φ (x + t • v)) x := by
      simpa [ψ, Function.comp_def] using
        ((hφ.differentiable (by simp)) (x + t • v)).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • v))
    exact ha.fderiv
  have hz : (∫ x, D t x) = 0 := by
    have h := hd ψ hψ hψc
    simp_rw [he] at h
    exact h
  rw [hz] at hr
  exact hr

private theorem slab_vertical_kernel (f : E3 → ℝ) (hf : LocallyIntegrable f volume)
    (hz : ∀ᵐ x, x 1 ≤ 0 → f x = 0)
    (hd : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (basisVec 1) = 0) :
    f =ᵐ[volume] fun _ => 0 := by
  apply slab_distribution_zero f hf
  intro φ hφ hc
  let F : ℝ → ℝ := fun s => ∫ x, f x * φ (x + s • basisVec 1)
  have hF : ∀ s, HasDerivAt F 0 s :=
    slab_translate_test f hf hd φ hφ hc
  have hdiff : Differentiable ℝ F := fun s => (hF s).differentiableAt
  have hder : ∀ s, deriv F s = 0 := fun s => (hF s).deriv
  have hk : IsCompact (tsupport φ) := hc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (slabCoord 1).continuous.continuousOn
  have he : F 0 = F C := is_const_of_deriv_eq_zero hdiff hder 0 C
  have hFC : F C = 0 := by
    have hzero : (fun x => f x * φ (x + C • basisVec 1)) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [hz] with x hx
      by_cases h : x 1 ≤ 0
      · simp [hx h]
      · have hn : x + C • basisVec 1 ∉ tsupport φ := by
          intro hm
          have hb := hC _ hm
          simp [slabCoord_apply, basisVec, Real.norm_eq_abs] at hb
          have := le_trans (le_abs_self (x 1 + C)) hb
          linarith
        simp [(slab_support_off hn).self_of_nhds]
    exact (integral_congr_ae hzero).trans (by simp)
  simpa [F] using he.trans hFC

/-- Korn's kernel: a field without strain that vanishes on the walls is zero. -/
theorem IsSlabField.zero_of_strain_zero (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G) (h : ∀ᵐ x, symPart (G x) = 0) :
    w =ᵐ[volume] fun _ => 0 := by
  have hsk (i j : Fin 3) : ∀ᵐ x, G x i j + G x j i = 0 := by
    filter_upwards [h] with x hx
    have he := congrArg (fun A : M3 => A i j) hx
    simp [symPart] at he
    linarith
  have hk (i : Fin 3) (hi : ∀ᵐ x, G x i 1 = 0) :
      (fun x => w x i) =ᵐ[volume] fun _ => 0 := by
    apply slab_vertical_kernel _ (hw.weak.locInt_u i)
    · filter_upwards [hw.zero_off] with x hx
      intro hy
      simp [hx (Or.inl hy)]
    · intro φ hφ hc
      rw [hw.weak.parts φ hφ hc i 1]
      have he : (fun x => G x i 1 * φ x) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hi] with x hx
        simp [hx]
      rw [integral_congr_ae he]
      simp
  have h11 : ∀ᵐ x, G x 1 1 = 0 := by
    filter_upwards [hsk 1 1] with x hx
    linarith
  have hw1 := hk 1 h11
  have hrow (j : Fin 3) : ∀ᵐ x, G x 1 j = 0 := by
    apply slab_distribution_zero _ (hw.weak.locInt_G 1 j)
    intro φ hφ hc
    have he : (fun x => w x 1 * fderiv ℝ φ x (basisVec j)) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [hw1] with x hx
      simp [hx]
    have hp := hw.weak.parts φ hφ hc 1 j
    rw [integral_congr_ae he] at hp
    simpa using hp.symm
  have hall (i : Fin 3) : ∀ᵐ x, w x i = 0 := by
    apply hk
    filter_upwards [hsk i 1, hrow i] with x h1 h2
    linarith
  filter_upwards [ae_all_iff.mpr hall] with x hx
  ext i
  exact hx i

/-- A divergence-free field that vanishes on the walls has no mean flow through horizontal planes:
`∫ w_y = 0` over the cell. -/
theorem IsSlabField.integral_vertical_eq_zero (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    {w : E3 → E3} {G : E3 → M3} (hw : IsSlabField Lx H Lz w G) (hd : IsSolenoidal G) :
    ∫ x in slabCell Lx H Lz, w x 1 = 0 := by
  let C := slabCell Lx H Lz
  obtain ⟨_, hm, hfin⟩ := vol_slabCell hLx hH hLz
  letI : IsFiniteMeasure (volume.restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hi (i : Fin 3) : Integrable (fun x => G x i i * x 1) (volume.restrict C) := by
    have hg : Integrable (fun x => G x i i) (volume.restrict C) :=
      (hw.l2_G i i).integrable (by norm_num)
    refine (hg.norm.mul_const H).mono'
      (hg.aestronglyMeasurable.mul (slabCoord 1).continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_pos hx.2.1.1]
    exact hx.2.1.2.le
  have h0 := slab_moment hLx hH hLz hw 0 0 0 1
  have h1 := slab_moment hLx hH hLz hw 1 1 0 1
  have h2 := slab_moment hLx hH hLz hw 2 2 0 1
  simp [basisVec] at h0 h1 h2
  have hz : (∫ x in C, (G x 0 0 * x 1 + G x 1 1 * x 1) + G x 2 2 * x 1) = 0 := by
    have he : (fun x => (G x 0 0 * x 1 + G x 1 1 * x 1) + G x 2 2 * x 1)
        =ᵐ[volume.restrict C] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hd] with x hx
      have ht : G x 0 0 + G x 1 1 + G x 2 2 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_succ, add_assoc] using hx
      rw [← add_mul, ← add_mul, ht, zero_mul]
    rw [integral_congr_ae he]
    simp
  have hi' : Integrable (fun x => G x 0 0 * x 1 + G x 1 1 * x 1)
      (volume.restrict C) := (hi 0).add (hi 1)
  rw [integral_add hi' (hi 2), integral_add (hi 0) (hi 1)] at hz
  unfold C at hz
  linarith

namespace SlabArrangement

variable {N : ℕ} (S : SlabArrangement Lx H Lz N)

private theorem measurableSet_solid : MeasurableSet S.solid := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro m
  exact ((S.compact i).image (continuous_id.add continuous_const)).measurableSet

theorem measurableSet_fluid (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) : MeasurableSet S.fluid := by
  exact (vol_slabCell hLx hH hLz).2.1.diff S.measurableSet_solid

private theorem gap_at_wall (hH : 0 < H) :
    ∃ d : ℝ, 0 < d ∧ d < H ∧ ∀ x ∈ S.solid, d < x 1 := by
  let K := (slabCoord 1) '' (⋃ i, S.B i)
  have hk : IsCompact K :=
    (isCompact_iUnion S.compact).image (slabCoord 1).continuous
  have h0 : (0 : ℝ) ∉ K := by
    rintro ⟨x, hx, he⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (S.inside i x hi).1.ne' he
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds h0)
  let d := min ε H / 2
  have hd : 0 < d := by
    unfold d
    positivity
  have hdε : d < ε := by
    have := min_le_left ε H
    unfold d
    linarith
  have hdH : d < H := by
    have := min_le_right ε H
    unfold d
    linarith
  refine ⟨d, hd, hdH, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  obtain ⟨y, hy, rfl⟩ := hm
  have hpos := (S.inside i y hy).1
  have hmem : y 1 ∈ K := ⟨y, mem_iUnion.mpr ⟨i, hy⟩, rfl⟩
  have hge : ε ≤ y 1 := by
    by_contra! h
    have hb : y 1 ∈ Metric.ball (0 : ℝ) ε := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos] using h
    exact hball hb hmem
  simpa [slabShift_one] using hdε.trans_le hge

private theorem shift_into_interval {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∃ m : ℤ, 0 ≤ x + (m : ℝ) * L ∧ x + (m : ℝ) * L < L := by
  refine ⟨-⌊x / L⌋, ?_⟩
  have h0 := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
  have h1 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
  push_cast
  constructor <;> linarith

private theorem shift_interval_unique {L : ℝ} (hL : 0 < L) (x : ℝ)
    {m n : ℤ} (hm : 0 ≤ x + (m : ℝ) * L ∧ x + (m : ℝ) * L < L)
    (hn : 0 ≤ x + (n : ℝ) * L ∧ x + (n : ℝ) * L < L) : m = n := by
  have hle (a b : ℤ) (ha : x + (a : ℝ) * L < L) (hb : 0 ≤ x + (b : ℝ) * L) :
      a ≤ b := by
    by_contra! h
    have h' : (b : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (show b + 1 ≤ a by omega)
    have hh := mul_le_mul_of_nonneg_right h' hL.le
    linarith
  exact le_antisymm (hle m n hm.2 hn.1) (hle n m hn.2 hm.1)

private theorem solid_images_disjoint (i j : Fin N) (m n : Fin 2 → ℤ)
    (h : i ≠ j ∨ m ≠ n) :
    Disjoint ((fun x => x + slabShift Lx Lz m) '' S.B i)
      ((fun x => x + slabShift Lx Lz n) '' S.B j) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
  have hn : i ≠ j ∨ n - m ≠ 0 := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_ne_zero.mpr (Ne.symm h))
  apply Set.disjoint_left.mp (S.disjoint i j (n - m) hn) hy
  refine ⟨z, hz, ?_⟩
  rw [slabShift_sub]
  calc
    z + (slabShift Lx Lz n - slabShift Lx Lz m) =
        z + slabShift Lx Lz n - slabShift Lx Lz m := by abel
    _ = y := by
      change z + slabShift Lx Lz n = y + slabShift Lx Lz m at he
      rw [he, add_sub_cancel_right]

private theorem volume_solid_cell (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) :
    volume (S.solid ∩ slabCell Lx H Lz) = ∑ i, volume (S.B i) := by
  let C := slabCell Lx H Lz
  let T := fun (m : Fin 2 → ℤ) (x : E3) => x + slabShift Lx Lz m
  let D := fun i => ⋃ m, T m '' S.B i
  have hmC : MeasurableSet C := (vol_slabCell hLx hH hLz).2.1
  have ht (m : Fin 2 → ℤ) : Continuous (T m) := continuous_id.add continuous_const
  have hm (i : Fin N) (m : Fin 2 → ℤ) : MeasurableSet (T m '' S.B i) :=
    ((S.compact i).image (ht m)).measurableSet
  have hmD (i : Fin N) : MeasurableSet (D i) := MeasurableSet.iUnion (hm i)
  have hdD : Pairwise fun i j => Disjoint (D i ∩ C) (D j ∩ C) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨hx, _⟩ ⟨hy, _⟩
    obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (S.solid_images_disjoint i j m n (Or.inl hij)) hm' hn'
  have hbody (i : Fin N) : volume (D i ∩ C) = volume (S.B i) := by
    let A := fun m => S.B i ∩ T m ⁻¹' C
    have hmA (m : Fin 2 → ℤ) : MeasurableSet (A m) :=
      (S.compact i).measurableSet.inter (hmC.preimage (ht m).measurable)
    have hdA : Pairwise fun m n => Disjoint (A m) (A n) := by
      intro m n hmn
      rw [Set.disjoint_left]
      rintro x ⟨_, hx⟩ ⟨_, hy⟩
      change T m x ∈ C at hx
      change T n x ∈ C at hy
      have h0 : m 0 = n 0 := by
        apply shift_interval_unique hLx (x 0)
        · simpa [T, slabShift_zero] using hx.1
        · simpa [T, slabShift_zero] using hy.1
      have h1 : m 1 = n 1 := by
        apply shift_interval_unique hLz (x 2)
        · simpa [T, slabShift_two] using hx.2.2
        · simpa [T, slabShift_two] using hy.2.2
      apply hmn
      funext k
      fin_cases k
      · exact h0
      · exact h1
    have hcov : (⋃ m, A m) = S.B i := by
      ext x
      constructor
      · intro hx
        obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
        exact hm'.1
      · intro hx
        obtain ⟨m, hm'⟩ := shift_into_interval hLx (x 0)
        obtain ⟨n, hn'⟩ := shift_into_interval hLz (x 2)
        refine mem_iUnion.mpr ⟨![m, n], hx, ?_⟩
        change T ![m, n] x ∈ C
        refine ⟨?_, ?_, ?_⟩
        · simpa [T, slabShift_zero] using hm'
        · simpa [T, slabShift_one] using S.inside i x hx
        · simpa [T, slabShift_two] using hn'
    have he (m : Fin 2 → ℤ) :
        volume (T m '' S.B i ∩ C) = volume (A m) := by
      have hp : MeasurePreserving (T m) volume volume :=
        measurePreserving_add_right volume (slabShift Lx Lz m)
      have he' : T m ⁻¹' (T m '' S.B i ∩ C) = A m := by
        ext x
        constructor
        · rintro ⟨⟨y, hy, hh⟩, hx⟩
          have hxy : y = x := add_right_cancel hh
          exact ⟨hxy ▸ hy, hx⟩
        · rintro ⟨hx, hc⟩
          exact ⟨⟨x, hx, rfl⟩, hc⟩
      rw [← he']
      exact (hp.measure_preimage ((hm i m).inter hmC).nullMeasurableSet).symm
    have hd : Pairwise fun m n => Disjoint (T m '' S.B i ∩ C) (T n '' S.B i ∩ C) := by
      intro m n hmn
      exact (S.solid_images_disjoint i i m n (Or.inr hmn)).mono
        inter_subset_left inter_subset_left
    calc
      volume (D i ∩ C) = ∑' m, volume (T m '' S.B i ∩ C) := by
        unfold D
        rw [iUnion_inter]
        exact measure_iUnion hd (fun m => (hm i m).inter hmC)
      _ = ∑' m, volume (A m) := tsum_congr he
      _ = volume (S.B i) := by
        rw [← measure_iUnion hdA hmA, hcov]
  change volume ((⋃ i, D i) ∩ C) = _
  rw [iUnion_inter, measure_iUnion hdD (fun i => (hmD i).inter hmC), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => hbody i

theorem vol_fluid (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) :
    vol S.fluid = Lx * H * Lz * (1 - S.phi) ∧ 0 ≤ S.phi ∧ S.phi < 1 := by
  let C := slabCell Lx H Lz
  obtain ⟨hv, hm, hfin⟩ := vol_slabCell hLx hH hLz
  have hV : 0 < Lx * H * Lz := by positivity
  have hfsub : S.fluid ⊆ C := diff_subset
  have hff : volume S.fluid < ⊤ :=
    lt_of_le_of_lt (measure_mono hfsub) hfin
  have hsf : volume (S.solid ∩ C) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) hfin
  have he : volume C = volume S.fluid + volume (S.solid ∩ C) := by
    have hu : C = S.fluid ∪ (S.solid ∩ C) := by
      change C = (C \ S.solid) ∪ (S.solid ∩ C)
      ext x
      simp only [mem_union, mem_diff, mem_inter_iff]
      tauto
    have hd : Disjoint S.fluid (S.solid ∩ C) := by
      rw [Set.disjoint_left]
      exact fun _ hx hy => hx.2 hy.1
    calc
      volume C = volume (S.fluid ∪ (S.solid ∩ C)) := congrArg volume hu
      _ = _ := measure_union hd (S.measurableSet_solid.inter hm)
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hff.ne hsf.ne, S.volume_solid_cell hLx hH hLz,
    ENNReal.toReal_sum (fun i _ => (S.compact i).measure_lt_top.ne)] at he'
  change vol (slabCell Lx H Lz) = vol S.fluid + ∑ i, vol (S.B i) at he'
  rw [hv] at he'
  have hp : 0 < vol S.fluid := by
    obtain ⟨d, hd, hdH, hgap⟩ := S.gap_at_wall hH
    have hsub : slabCell Lx d Lz ⊆ S.fluid := by
      rintro x ⟨hx, hy, hz⟩
      exact ⟨⟨hx, ⟨hy.1, hy.2.trans hdH⟩, hz⟩,
        fun hs => (hgap x hs).not_ge hy.2.le⟩
    have hle : vol (slabCell Lx d Lz) ≤ vol S.fluid :=
      ENNReal.toReal_mono hff.ne (measure_mono hsub)
    rw [(vol_slabCell hLx hd hLz).1] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hsum : 0 ≤ ∑ i, vol (S.B i) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  unfold phi
  refine ⟨?_, div_nonneg hsum hV.le, ?_⟩
  · rw [mul_sub, mul_one, mul_div_cancel₀ _ hV.ne']
    linarith
  · rw [div_lt_iff₀ hV, one_mul]
    linarith

private def rotationMatrix (v : E3) : M3 :=
  !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

private theorem rotation_affine (W v c x : E3) :
    W + cross3 v (x - c) = W - cross3 v c + mulV (rotationMatrix v) x := by
  ext i
  fin_cases i <;>
    simp [cross3, mulV, rotationMatrix, Fin.sum_univ_succ] <;> ring

private theorem rotation_strain (v : E3) : symPart (rotationMatrix v) = 0 := by
  ext i j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.zero_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix] <;> ring

/-- The strain of a field that is rigid on the bodies vanishes on all their images. -/
theorem strain_zero_on_solid {w : E3 → E3} {G : E3 → M3} {W Om : Fin N → E3} (A : M3)
    (hw : IsSlabField Lx H Lz w G) (h : S.IsRigidOn (fun x => mulV A x + w x) W Om) :
    ∀ᵐ x ∂(volume.restrict S.solid), symPart (A + G x) = 0 := by
  have hweak : IsWeakGrad (fun x => mulV A x + w x) (fun x => A + G x) := by
    simpa only [zero_add] using (isWeakGrad_affine 0 A).add hw.weak
  have hbody (i : Fin N) : ∀ᵐ x ∂volume, x ∈ S.B i → symPart (A + G x) = 0 := by
    have hr : ∀ᵐ x ∂volume.restrict (interior (S.B i)),
        mulV A x + w x = W i - cross3 (Om i) (S.center i) + mulV (rotationMatrix (Om i)) x := by
      have hi := ae_mono (Measure.restrict_mono interior_subset le_rfl) (h i)
      filter_upwards [hi] with x hx
      exact hx.trans (rotation_affine _ _ _ _)
    have hg := hweak.eq_of_affine_on isOpen_interior
      (W i - cross3 (Om i) (S.center i)) (rotationMatrix (Om i)) hr
    have hg' := (ae_restrict_iff' isOpen_interior.measurableSet).mp hg
    have hb : ∀ᵐ x ∂volume, x ∉ frontier (S.B i) := by
      rw [ae_iff]
      simpa using S.bdry_null i
    filter_upwards [hg', hb] with x hx hn
    intro hmem
    have hint : x ∈ interior (S.B i) := by
      by_contra h'
      exact hn ⟨subset_closure hmem, h'⟩
    rw [hx hint]
    exact rotation_strain _
  have himage (i : Fin N) (m : Fin 2 → ℤ) :
      ∀ᵐ x ∂volume,
        x ∈ (fun y => y + slabShift Lx Lz m) '' S.B i → symPart (A + G x) = 0 := by
    have ht := (measurePreserving_add_right volume
      (-slabShift Lx Lz m)).quasiMeasurePreserving.ae (hbody i)
    filter_upwards [ht] with x hx
    rintro ⟨y, hy, rfl⟩
    have he : y + slabShift Lx Lz m + -slabShift Lx Lz m = y := by abel
    rw [he] at hx
    rw [hw.per_G m y]
    exact hx hy
  rw [ae_restrict_iff' S.measurableSet_solid]
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (himage i))] with x hx
  intro hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  exact hx i m hm

private theorem shearGrad_mulV (γ : ℝ) (x : E3) :
    mulV (shearGrad γ) x = (γ * x 1) • basisVec 0 := by
  ext i
  fin_cases i <;>
    simp [mulV, shearGrad, outer, basisVec, Fin.sum_univ_succ] <;> ring

private theorem shear_pairing (μ : ℝ) (A : M3) :
    2 * μ * frob (symPart (shearGrad 1)) (symPart A) =
      μ * (A 0 1 + A 1 0) := by
  simp only [frob, symPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  simp [shearGrad, outer, basisVec, Fin.sum_univ_succ]
  <;> ring

private theorem shear_pairing_add (μ γ : ℝ) (A : M3) :
    2 * μ * frob (symPart (shearGrad 1)) (symPart (shearGrad γ + A)) =
      μ * (γ + (A 0 1 + A 1 0)) := by
  rw [shear_pairing]
  congr 1
  simp [shearGrad, outer, basisVec, add_assoc]

private theorem shear_dissip (μ : ℝ) (D : Set E3) :
    dissip μ D (fun _ => shearGrad 1) = vol D * μ := by
  have he : 2 * μ * frob (symPart (shearGrad 1)) (symPart (shearGrad 1)) = μ := by
    rw [shear_pairing]
    simp [shearGrad, outer, basisVec]
  unfold dissip
  simp_rw [he]
  rw [setIntegral_const, smul_eq_mul]
  rfl

private theorem shear_integral (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (μ γ : ℝ) {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin N → E3}
    (h : S.IsCouetteField γ ut Gt Vel om) :
    dissipB μ S.fluid (fun _ => shearGrad 1) (fun x => shearGrad γ + Gt x) =
      μ * (γ * (Lx * H * Lz)) := by
  let C := slabCell Lx H Lz
  let f := fun x => 2 * μ * frob (symPart (shearGrad 1)) (symPart (shearGrad γ + Gt x))
  obtain ⟨hv, hm, hfin⟩ := vol_slabCell hLx hH hLz
  letI : IsFiniteMeasure (volume.restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hr : S.IsRigidOn (fun x => mulV (shearGrad γ) x + ut x) Vel om := by
    simpa only [shearGrad_mulV] using h.2.2
  have hs := (ae_restrict_iff' S.measurableSet_solid).mp
    (S.strain_zero_on_solid (shearGrad γ) h.1 hr)
  have hf : MeasurableSet S.fluid := S.measurableSet_fluid hLx hH hLz
  have he : (∫ x in S.fluid, f x) = ∫ x in C, f x := by
    have hsub : S.fluid ⊆ C := diff_subset
    calc
      (∫ x in S.fluid, f x) = ∫ x in C, S.fluid.indicator f x := by
        rw [integral_indicator hf, Measure.restrict_restrict hf,
          inter_eq_left.mpr hsub]
      _ = ∫ x in C, f x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hs] with x hx hxs
        by_cases hsolid : x ∈ S.solid
        · have hn : x ∉ S.fluid := fun h' => h'.2 hsolid
          simp [hn, f, hxs hsolid, frob]
        · exact Set.indicator_of_mem (show x ∈ S.fluid from ⟨hx, hsolid⟩) f
  have hi01 : Integrable (fun x => Gt x 0 1) (volume.restrict C) :=
    (h.1.l2_G 0 1).integrable (by norm_num)
  have hi10 : Integrable (fun x => Gt x 1 0) (volume.restrict C) :=
    (h.1.l2_G 1 0).integrable (by norm_num)
  have hiγ : Integrable (fun _ : E3 => γ) (volume.restrict C) := integrable_const _
  change (∫ x in S.fluid, f x) = _
  rw [he]
  unfold f
  simp_rw [shear_pairing_add]
  have hi' : Integrable (fun x => Gt x 0 1 + Gt x 1 0) (volume.restrict C) :=
    hi01.add hi10
  rw [integral_const_mul, integral_add hiγ hi', integral_add hi01 hi10]
  have h01 := h.1.integral_grad_eq_zero hLx hH hLz 0 1
  have h10 := h.1.integral_grad_eq_zero hLx hH hLz 1 0
  rw [h01, h10, setIntegral_const, smul_eq_mul]
  change μ * (vol C * γ + (0 + 0)) = _
  rw [hv]
  ring

/-- The harmonic bound for the Couette cell. -/
theorem harmonic_bound (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) {μ γ : ℝ} (hμ : 0 < μ)
    {ut : E3 → E3} {Gt : E3 → M3} {Vel om : Fin N → E3} (h : S.IsCouetteField γ ut Gt Vel om) :
    μ * (1 - S.phi)⁻¹ * (γ ^ 2 * (Lx * H * Lz)) ≤
      dissip μ S.fluid (fun x => shearGrad γ + Gt x) := by
  have hsub : S.fluid ⊆ slabCell Lx H Lz := diff_subset
  have hfin : volume S.fluid < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (vol_slabCell hLx hH hLz).2.2
  letI : IsFiniteMeasure (volume.restrict S.fluid) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hA : ∀ i j, MemLp (fun _ : E3 => shearGrad 1 i j) 2
      (volume.restrict S.fluid) := fun _ _ => memLp_const _
  have hB : ∀ i j, MemLp (fun x => (shearGrad γ + Gt x) i j) 2
      (volume.restrict S.fluid) := by
    intro i j
    have hi := (h.1.l2_G i j).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (memLp_const (shearGrad γ i j)).add hi
  have hq := dissipB_sq_le (G := fun _ => shearGrad 1)
    (H := fun x => shearGrad γ + Gt x) (S := S.fluid) hμ hA hB
  obtain ⟨hv, _, hp⟩ := S.vol_fluid hLx hH hLz
  rw [S.shear_integral hLx hH hLz μ γ h, shear_dissip, hv] at hq
  have hV : 0 < Lx * H * Lz := by positivity
  have hφ : 0 < 1 - S.phi := sub_pos.mpr hp
  have hden : 0 < Lx * H * Lz * (1 - S.phi) * μ := by positivity
  have he : μ * (1 - S.phi)⁻¹ * (γ ^ 2 * (Lx * H * Lz)) =
      (μ * (γ * (Lx * H * Lz))) ^ 2 / (Lx * H * Lz * (1 - S.phi) * μ) := by
    field_simp
    <;> ring
  rw [he, div_le_iff₀ hden]
  exact hq.trans_eq (mul_comm _ _)

private theorem slab_profile_memLp (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp (fun x : E3 => f (x 1)) 2 (volume.restrict (slabCell Lx H Lz)) := by
  obtain ⟨_, hm, hfin⟩ := vol_slabCell hLx hH hLz
  letI : IsFiniteMeasure (volume.restrict (slabCell Lx H Lz)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := H)).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound (hf.comp (slabCoord 1).continuous).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hC (x 1) ⟨hx.2.1.1.le, hx.2.1.2.le⟩

private theorem slab_profile_field (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz)
    (f : ℝ → E3) (hf : ContDiff ℝ 1 f)
    (hz : ∀ t, (t ≤ 0 ∨ H ≤ t) → f t = 0)
    (hy : ∀ t, f t 1 = 0) :
    ∃ G, IsSlabField Lx H Lz (fun x => f (x 1)) G ∧ IsSolenoidal G := by
  let w : E3 → E3 := fun x => f (x 1)
  let G : E3 → M3 := fun x => Matrix.of fun i j =>
    fderiv ℝ f (x 1) (basisVec j 1) i
  have hw : ContDiff ℝ 1 w := hf.comp (slabCoord 1).contDiff
  have hd (x : E3) : fderiv ℝ w x =
      (fderiv ℝ f (x 1)).comp (slabCoord 1) :=
    (((hf.differentiable (by simp)) (x 1)).hasFDerivAt.comp x
      (slabCoord 1).hasFDerivAt).fderiv
  have hweak : IsWeakGrad w G := by
    have he : (fun x => Matrix.of fun i j => fderiv ℝ w x (basisVec j) i) = G := by
      funext x
      rw [hd]
      rfl
    rw [← he]
    exact isWeakGrad_of_contDiff hw
  refine ⟨G, ⟨hweak, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m x
    simp [slabShift_one]
  · intro m x
    simp [G, slabShift_one]
  · filter_upwards with x
    exact hz (x 1)
  · intro i
    exact slab_profile_memLp hLx hH hLz (fun t => f t i)
      ((slabCoord i).continuous.comp hf.continuous)
  · intro i j
    have hc : Continuous (fun t => fderiv ℝ f t (basisVec j 1) i) :=
      (slabCoord i).continuous.comp
        ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact slab_profile_memLp hLx hH hLz _ hc
  · have hder (t : ℝ) : fderiv ℝ f t 1 1 = 0 := by
      have hc := (slabCoord 1).hasFDerivAt.comp t
        ((hf.differentiable (by simp)) t).hasFDerivAt
      have he : (slabCoord 1) ∘ f = fun _ => (0 : ℝ) := by
        funext u
        exact hy u
      rw [he] at hc
      have he' : (slabCoord 1).comp (fderiv ℝ f t) = 0 := by
        rw [← hc.fderiv]
        simp
      exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he'
    filter_upwards with x
    simpa [G, Matrix.trace, Fin.sum_univ_succ, basisVec] using hder (x 1)

/-- There is a nonzero test field that vanishes on the bodies. -/
theorem exists_rigTest_ne_zero (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) :
    ∃ w G, S.IsRigTest w G (fun _ => 0) (fun _ => 0) ∧ ¬ w =ᵐ[volume] fun _ => 0 := by
  obtain ⟨d, hd, hdH, hgap⟩ := S.gap_at_wall hH
  let L := d / 2
  have hL : 0 < L := by unfold L; positivity
  have hLL : L + L = d := by unfold L; ring
  let f : ℝ → E3 := fun t => slabHat L t • basisVec 0
  have hf : ContDiff ℝ 1 f :=
    ((slabHat_smooth L).of_le (by simp)).smul contDiff_const
  have hfzero (t : ℝ) (ht : t ≤ 0 ∨ d ≤ t) : f t = 0 := by
    have he : slabHat L t = 0 := by
      rcases ht with ht | ht
      · rw [slabHat, slabRamp_zero hL (by linarith),
          slabRamp_zero hL (by linarith), sub_self]
      · exact (slabHat_off hL (show t ∉ Ico 0 (L + L) by
          intro h
          linarith [h.2])).self_of_nhds
    simp [f, he]
  have hfwall : ∀ t, (t ≤ 0 ∨ H ≤ t) → f t = 0 := by
    intro t ht
    apply hfzero
    exact ht.imp_right (fun h => hdH.le.trans h)
  have hfy : ∀ t, f t 1 = 0 := by
    intro t
    simp [f, basisVec]
  obtain ⟨G, hw, hg⟩ := slab_profile_field hLx hH hLz f hf hfwall hfy
  let w : E3 → E3 := fun x => f (x 1)
  refine ⟨w, G, ⟨hw, hg, ?_⟩, ?_⟩
  · intro i
    filter_upwards [ae_restrict_mem (S.compact i).measurableSet] with x hx
    have hs : x ∈ S.solid := by
      refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨0, x, hx, ?_⟩⟩
      simp [slabShift]
    have he := hfzero (x 1) (Or.inr (hgap x hs).le)
    change f (x 1) = (0 : E3) + cross3 0 (x - S.center i)
    rw [he]
    ext j
    fin_cases j <;> simp [cross3]
  · have hc : Continuous w := hf.continuous.comp (slabCoord 1).continuous
    have ho : IsOpen {x | w x ≠ 0} :=
      (show IsOpen {y : E3 | y ≠ 0} from isOpen_ne).preimage hc
    have he : slabHat L L = 1 := by
      rw [slabHat, slabRamp_one hL (by linarith),
        slabRamp_zero hL (by linarith), sub_zero]
    have hn : w (L • basisVec 1) ≠ 0 := by
      intro h
      have h0 := congrArg (fun x : E3 => x 0) h
      simp [w, f, basisVec, he] at h0
    have hp := ho.measure_pos volume ⟨_, hn⟩
    intro h
    exact hp.ne' (ae_iff.mp h)

end SlabArrangement

end SuspensionViscosity
