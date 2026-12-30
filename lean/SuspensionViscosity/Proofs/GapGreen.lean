-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.LensWork

/-!
# Green's formula for one gap in the whole space

A stress field that is in equilibrium in the lens and has no traction on its side does as much work on the
strain of a flow as on the boundary values at the two caps. The field may contain a hoop stress.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology Network
open scoped Matrix ContDiff RealInnerProductSpace

namespace Gap

/-- The complement of the two spheres. -/
abbrev outside (g : Gap) : Set E3 := (Metric.closedBall g.ci g.ai ∪ Metric.closedBall g.cj g.aj)ᶜ

/-- The vector from the axis, turned by a right angle about the axis. -/
def turn (g : Gap) (x : E3) : E3 := cross3 g.n (g.rad x)

/-- An axially symmetric stress field with pressure `-P`, hoop stress `K` and shear `D`. -/
def columnTensor (g : Gap) (P K D L m dm : ℝ → ℝ) (x : E3) : M3 :=
  let s := g.r x
  let v := g.z x - m s
  P s • (1 : M3) + K s • outer (g.turn x) (g.turn x) +
    (v * D s) • (outer (g.rad x) g.n + outer g.n (g.rad x)) +
    (-(v ^ 2 / 2 * L s) + v * dm s * (s * D s)) • outer g.n g.n

/-- A flow outside the two spheres with boundary values `tri` and `trj`, characterized by Green's
formula. -/
structure OuterField (g : Gap) (u : E3 → E3) (G : E3 → M3) (tri trj : E3 → E3) : Prop where
  l2_u : ∀ K : Set E3, IsCompact K → ∀ k, MemLp (fun x => u x k) 2 (volume.restrict (g.outside ∩ K))
  l2_G : ∀ k j, MemLp (fun x => G x k j) 2 (volume.restrict g.outside)
  l2_tri : ∀ k, MemLp (fun om : UnitSphere => tri (om : E3) k) 2 sphereMeasure
  l2_trj : ∀ k, MemLp (fun om : UnitSphere => trj (om : E3) k) 2 sphereMeasure
  green : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k j,
    ∫ x in g.outside, (u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) =
      -(sphereInt g.ci g.ai fun x => φ x * ((g.ai)⁻¹ • (x - g.ci)) j * tri ((g.ai)⁻¹ • (x - g.ci)) k)
      - sphereInt g.cj g.aj fun x => φ x * ((g.aj)⁻¹ • (x - g.cj)) j * trj ((g.aj)⁻¹ • (x - g.cj)) k

/-- A smooth stress field without forces that vanishes at the distance `R` from the axis. -/
structure RawTest (g : Gap) (T : E3 → M3) : Prop where
  smooth : ∀ k j, ContDiff ℝ ∞ (fun x => T x k j)
  div : ∀ x k, ∑ j, fderiv ℝ (fun y => T y k j) x (basisVec j) = 0
  off : ∀ x, g.R ≤ g.r x → T =ᶠ[𝓝 x] fun _ => 0

/-- The field, cut off inside the spheres. -/
def cutStress (g : Gap) (T : E3 → M3) (x : E3) : M3 := heightCut g x • T x

variable {g : Gap} {T : E3 → M3} {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}

theorem RawTest.add {A B : E3 → M3} (hA : RawTest g A) (hB : RawTest g B) :
    RawTest g (fun x => A x + B x) where
  smooth k j := (hA.smooth k j).add (hB.smooth k j)
  div x k := by
    have h (j : Fin 3) : fderiv ℝ (fun y => (A y + B y) k j) x (basisVec j) =
        fderiv ℝ (fun y => A y k j) x (basisVec j) + fderiv ℝ (fun y => B y k j) x (basisVec j) := by
      have h1 := (hA.smooth k j).differentiable (by simp) x
      have h2 := (hB.smooth k j).differentiable (by simp) x
      simp only [Matrix.add_apply]
      rw [fderiv_fun_add h1 h2]
      rfl
    simp only [h, Finset.sum_add_distrib, hA.div, hB.div, add_zero]
  off x hx := by
    filter_upwards [hA.off x hx, hB.off x hx] with y h1 h2
    rw [h1, h2, add_zero]

theorem RawTest.cut_off (hT : RawTest g T) {x : E3} (hx : ¬ Tube g x) :
    cutStress g T =ᶠ[𝓝 x] fun _ => 0 := by
  by_cases hr : g.r x < g.R
  · have hz : g.h / 2 + g.ai + g.z x ≤ 0 ∨ g.h / 2 + g.aj + -g.z x ≤ 0 := by
      by_contra! h
      exact hx ⟨hr, h.1, h.2⟩
    filter_upwards [heightCut_zero hz] with y hy
    rw [cutStress, hy, zero_smul]
  · filter_upwards [hT.off x (le_of_not_gt hr)] with y hy
    rw [cutStress, hy, smul_zero]

theorem RawTest.cut_smooth (hT : RawTest g T) (k j : Fin 3) :
    ContDiff ℝ ∞ (fun x => cutStress g T x k j) :=
  (heightCut_smooth g).mul (hT.smooth k j)

theorem RawTest.cut_compact (hT : RawTest g T) (k j : Fin 3) :
    HasCompactSupport (fun x => cutStress g T x k j) := by
  have hc : IsCompact (Metric.closedBall g.p (g.R + (g.h + g.ai + g.aj))) := isCompact_closedBall _ _
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro x hx
  by_contra h
  have ht : ¬ Tube g x := fun ht => h (tube_bounded ht).2
  exact hx (by simp [(hT.cut_off ht).eq_of_nhds])

theorem tube_lens {x : E3} (hx : x ∈ g.outside) (ht : Tube g x) : x ∈ g.lens := by
  rcases (tube_locations g x ht).1 with h | h | h
  · exact h
  · exact (hx (Or.inl h)).elim
  · exact (hx (Or.inr h)).elim

theorem RawTest.cut_div (hT : RawTest g T) {x : E3} (hx : x ∈ g.outside) (k : Fin 3) :
    ∑ j, fderiv ℝ (fun y => cutStress g T y k j) x (basisVec j) = 0 := by
  by_cases ht : Tube g x
  · have he (j : Fin 3) : (fun y => cutStress g T y k j) =ᶠ[𝓝 x] fun y => T y k j := by
      filter_upwards [heightCut_one (lens_between (tube_lens hx ht))] with y hy
      simp [cutStress, hy]
    exact (Finset.sum_congr rfl fun j _ => by rw [(he j).fderiv_eq]).trans (hT.div x k)
  · have he (j : Fin 3) : (fun y => cutStress g T y k j) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hT.cut_off ht] with y hy
      simp [hy]
    exact Finset.sum_eq_zero fun j _ => by rw [(he j).fderiv_eq]; simp

theorem RawTest.cut_outside (hT : RawTest g T) {x : E3} (hx : x ∈ g.outside) (hl : x ∉ g.lens) :
    cutStress g T x = 0 :=
  (hT.cut_off fun ht => hl (tube_lens hx ht)).eq_of_nhds

theorem continuous_radius (g : Gap) : Continuous g.r := (radial_smooth g).continuous.norm

theorem lens_open (g : Gap) : IsOpen g.lens := by
  have hr := continuous_radius g
  have hz := (height_smooth g).continuous
  have hi : Continuous (fun x => -g.zi (g.r x)) := by unfold zi; fun_prop
  have hj : Continuous (fun x => g.zj (g.r x)) := by unfold zj; fun_prop
  exact (isOpen_lt hr continuous_const).inter ((isOpen_lt hi hz).inter (isOpen_lt hz hj))

theorem lens_outside (g : Gap) : g.lens ⊆ g.outside := by
  intro x hx
  rcases hx with ⟨_, hi, hj⟩
  have hs (t : ℝ) : ‖x - (g.p + t • g.n)‖ ^ 2 = g.r x ^ 2 + (g.z x - t) ^ 2 := by
    rw [show x - (g.p + t • g.n) = g.rad x + (g.z x - t) • g.n by
      unfold rad
      module]
    rw [norm_add_sq_real, real_inner_smul_right, rad_orthogonal, norm_smul, Real.norm_eq_abs,
      g.n_unit, mul_one, sq_abs]
    unfold r
    ring
  have hb (a t : ℝ) (h : x ∈ Metric.closedBall (g.p + t • g.n) a) :
      |g.z x - t| ≤ Real.sqrt (a ^ 2 - g.r x ^ 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hs] at h'
    have hs' := Real.sqrt_le_sqrt
      (show (g.z x - t) ^ 2 ≤ a ^ 2 - g.r x ^ 2 by linarith)
    rwa [Real.sqrt_sq_eq_abs] at hs'
  rintro (hc | hc)
  · rw [ci, sub_eq_add_neg, ← neg_smul] at hc
    have h := hb _ _ hc
    unfold zi at hi
    linarith [le_abs_self (g.z x - -(g.h / 2 + g.ai))]
  · rw [cj] at hc
    have h := hb _ _ hc
    unfold zj at hj
    linarith [neg_le_abs (g.z x - (g.h / 2 + g.aj))]

theorem measurable_outside (g : Gap) : MeasurableSet g.outside :=
  (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).isOpen_compl.measurableSet

theorem OuterField.local_u (h : OuterField g u G tri trj) (k : Fin 3) (C : Set E3) (hC : IsCompact C) :
    IntegrableOn (fun x => u x k) C (volume.restrict g.outside) := by
  rw [IntegrableOn, Measure.restrict_restrict hC.measurableSet, inter_comm]
  haveI : IsFiniteMeasure (volume.restrict (g.outside ∩ C)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt hC.measure_lt_top⟩
  exact (h.l2_u C hC k).integrable (by norm_num)

theorem OuterField.local_G (h : OuterField g u G tri trj) (k j : Fin 3) (C : Set E3) (hC : IsCompact C) :
    IntegrableOn (fun x => G x k j) C (volume.restrict g.outside) := by
  rw [IntegrableOn, Measure.restrict_restrict hC.measurableSet, inter_comm]
  haveI : IsFiniteMeasure (volume.restrict (g.outside ∩ C)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt hC.measure_lt_top⟩
  exact ((h.l2_G k j).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).integrable
    (by norm_num)

theorem OuterField.lens_G (h : OuterField g u G tri trj) (k j : Fin 3) :
    IntegrableOn (fun x => G x k j) g.lens volume := by
  have hc : IsCompact (Metric.closedBall g.p (g.R + (g.h + g.ai + g.aj))) := isCompact_closedBall _ _
  have hi := h.local_G k j _ hc
  rw [IntegrableOn, Measure.restrict_restrict hc.measurableSet] at hi
  exact IntegrableOn.mono_set hi (subset_inter (lens_bounded g) (lens_outside g))

theorem sphere_entry (c : E3) {a : ℝ} (ha : 0 < a) (S : E3 → M3) (w : E3 → E3) (k j : Fin 3) :
    (sphereInt c a fun x => S x k j * (a⁻¹ • (x - c)) j * w (a⁻¹ • (x - c)) k) =
      a ^ 2 * ∫ ν : UnitSphere, S (spherePoint c a ν) k j * (ν : E3) j * w ν k ∂sphereMeasure := by
  unfold sphereInt spherePoint
  simp only [add_sub_cancel_left, inv_smul_smul₀ ha.ne']

/-- Green's formula for a smooth test field. -/
theorem OuterField.smooth_green (h : OuterField g u G tri trj) (hT : RawTest g T) :
    (∫ x in g.lens, frob (cutStress g T x) (G x)) =
      -(surfaceWork g.ai (testLoad g.ci g.ai (cutStress g T)) (fun ν => tri ν) +
        surfaceWork g.aj (testLoad g.cj g.aj (cutStress g T)) (fun ν => trj ν)) := by
  let S := cutStress g T
  have hi (k j : Fin 3) := entry_products (μ := volume.restrict g.outside)
    (fun x => u x k) (fun x => G x k j) (fun x => S x k j)
    (h.local_u k) (h.local_G k j) (hT.cut_smooth k j) (hT.cut_compact k j) j
  have he (k j : Fin 3) : Integrable (testEntry u G S k j) (volume.restrict g.outside) :=
    (hi k j).1.add (hi k j).2
  have hvol : (∑ k, ∑ j, ∫ x in g.outside, testEntry u G S k j x) = ∫ x in g.lens, frob (S x) (G x) := by
    simp only [← integral_finsetSum _ fun j _ => he _ j]
    rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => he k j]
    have hp : ∀ x ∈ g.outside, (∑ k, ∑ j, testEntry u G S k j x) =
        g.lens.indicator (fun y => frob (S y) (G y)) x := by
      intro x hx
      have h1 : (∑ k, ∑ j, testEntry u G S k j x) = frob (S x) (G x) := by
        simp only [testEntry, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [S, hT.cut_div hx, mul_zero, Finset.sum_const_zero, zero_add, frob]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h1]
      by_cases hl : x ∈ g.lens
      · rw [indicator_of_mem hl]
      · rw [indicator_of_notMem hl]
        simp only [S, hT.cut_outside hx hl]
        simp [frob]
    rw [setIntegral_congr_fun (measurable_outside g) hp, integral_indicator (lens_open g).measurableSet,
      Measure.restrict_restrict (lens_open g).measurableSet, inter_eq_self_of_subset_left (lens_outside g)]
  have hc (k j : Fin 3) := (hT.cut_smooth k j).continuous
  have hsi := smooth_surface_sum g.ci g.ai S (fun ν => tri ν)
    (sphere_products_of_integrable _ _ S hc _ fun k => (h.l2_tri k).integrable (by norm_num))
  have hsj := smooth_surface_sum g.cj g.aj S (fun ν => trj ν)
    (sphere_products_of_integrable _ _ S hc _ fun k => (h.l2_trj k).integrable (by norm_num))
  have hg (k j : Fin 3) := h.green _ (hT.cut_smooth k j) (hT.cut_compact k j) k j
  change (∫ x in g.lens, frob (S x) (G x)) = _
  rw [← hvol, ← hsi, ← hsj]
  have hg' (k j : Fin 3) : (∫ x in g.outside, testEntry u G S k j x) =
      -(g.ai ^ 2 * ∫ ν : UnitSphere, S (spherePoint g.ci g.ai ν) k j * (ν : E3) j * tri ν k ∂sphereMeasure) -
        g.aj ^ 2 * ∫ ν : UnitSphere, S (spherePoint g.cj g.aj ν) k j * (ν : E3) j * trj ν k ∂sphereMeasure := by
    rw [← sphere_entry g.ci g.ai_pos S tri k j, ← sphere_entry g.cj g.aj_pos S trj k j]
    exact hg k j
  simp only [hg', Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

theorem heights_le (g : Gap) (s : ℝ) : -g.zi s ≤ g.zj s := by
  have hi := Real.sqrt_le_sqrt (sub_le_self (g.ai ^ 2) (sq_nonneg s))
  have hj := Real.sqrt_le_sqrt (sub_le_self (g.aj ^ 2) (sq_nonneg s))
  rw [Real.sqrt_sq g.ai_pos.le] at hi
  rw [Real.sqrt_sq g.aj_pos.le] at hj
  unfold zi zj
  linarith [g.h_pos]

theorem cap_limit {S : E3 → M3} {T : ℕ → E3 → M3} (hT : ∀ n, RawTest g (T n))
    (hl : ∀ x, BetweenCaps g x → ∀ k j, Tendsto (fun n => T n x k j) atTop (𝓝 (S x k j)))
    (c : E3) (a : ℝ) (ha : 0 < a) (D : Set E3) (hD : ∀ x ∈ D, BetweenCaps g x)
    (hs : ∀ x, Tube g x → ‖x - c‖ = a → x ∈ D) :
    CapConvergence c a D S (fun n => cutStress g (T n)) := by
  intro ν k j
  by_cases hx : spherePoint c a ν ∈ D
  · rw [indicator_of_mem hx]
    have h1 := (heightCut_one (hD _ hx)).eq_of_nhds
    simpa only [cutStress, h1, one_smul] using hl _ (hD _ hx) k j
  · rw [indicator_of_notMem hx]
    have hn : ‖(ν : E3)‖ = 1 := by simpa [Metric.mem_sphere] using ν.property
    have he : ‖spherePoint c a ν - c‖ = a := by simp [spherePoint, norm_smul, hn, abs_of_pos ha]
    have ht : ¬ Tube g (spherePoint c a ν) := fun h => hx (hs _ h he)
    simp only [fun n => ((hT n).cut_off ht).eq_of_nhds]
    exact tendsto_const_nhds

/-- Green's formula for a bounded limit of test fields. -/
theorem OuterField.limit_green (h : OuterField g u G tri trj) {S : E3 → M3} {T : ℕ → E3 → M3}
    (hT : ∀ n, RawTest g (T n)) (hb : ∃ C : ℝ, ∀ n x, Tube g x → ∀ k j, ‖T n x k j‖ ≤ C)
    (hl : ∀ x, BetweenCaps g x → ∀ k j, Tendsto (fun n => T n x k j) atTop (𝓝 (S x k j))) :
    (∫ x in g.lens, frob (S x) (G x)) =
      -(surfaceWork g.ai (capLoad g.ci g.ai g.capi S) (fun ν => tri ν) +
        surfaceWork g.aj (capLoad g.cj g.aj g.capj S) (fun ν => trj ν)) ∧
    (∀ v : UnitSphere → E3, (∀ k, Integrable (fun ν => v ν k) sphereMeasure) →
      Integrable (fun ν => ⟪capLoad g.ci g.ai g.capi S ν, v ν⟫) sphereMeasure) ∧
    (∀ v : UnitSphere → E3, (∀ k, Integrable (fun ν => v ν k) sphereMeasure) →
      Integrable (fun ν => ⟪capLoad g.cj g.aj g.capj S ν, v ν⟫) sphereMeasure) ∧
    IntegrableOn (fun x => frob (S x) (G x)) g.lens volume := by
  obtain ⟨C, hC⟩ := hb
  have hc (n : ℕ) (k j : Fin 3) : Continuous (fun x => cutStress g (T n) x k j) :=
    ((hT n).cut_smooth k j).continuous
  have hb' : ∀ n x k j, ‖cutStress g (T n) x k j‖ ≤ max C 0 := by
    intro n x k j
    by_cases ht : Tube g x
    · rw [cutStress, Matrix.smul_apply, smul_eq_mul, norm_mul]
      calc _ ≤ 1 * ‖T n x k j‖ := mul_le_mul_of_nonneg_right (heightCut_bound _ _) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact (hC n x ht k j).trans (le_max_left _ _)
    · rw [((hT n).cut_off ht).eq_of_nhds]
      simp
  have hli : CapConvergence g.ci g.ai g.capi S (fun n => cutStress g (T n)) :=
    cap_limit hT hl _ _ g.ai_pos _ (fun x hx => ⟨hx.1, hx.2.ge, hx.2.le.trans (g.heights_le _)⟩)
      (fun x hx => (tube_locations g x hx).2.1)
  have hlj : CapConvergence g.cj g.aj g.capj S (fun n => cutStress g (T n)) :=
    cap_limit hT hl _ _ g.aj_pos _ (fun x hx => ⟨hx.1, (g.heights_le _).trans hx.2.ge, hx.2.le⟩)
      (fun x hx => (tube_locations g x hx).2.2)
  have hwi := fun (v : UnitSphere → E3) hv =>
    cap_work_limit g.ci g.ai g.capi S (fun n => cutStress g (T n)) hc ⟨_, hb'⟩ hli v hv
  have hwj := fun (v : UnitSphere → E3) hv =>
    cap_work_limit g.cj g.aj g.capj S (fun n => cutStress g (T n)) hc ⟨_, hb'⟩ hlj v hv
  have hin (k j : Fin 3) : ∀ᵐ x ∂(volume.restrict g.lens),
      Tendsto (fun n => cutStress g (T n) x k j) atTop (𝓝 (S x k j)) := by
    filter_upwards [ae_restrict_mem (lens_open g).measurableSet] with x hx
    have h1 := (heightCut_one (lens_between hx)).eq_of_nhds
    simpa only [cutStress, h1, one_smul] using hl _ (lens_between hx) k j
  have hvol := workLimit_sum fun k => workLimit_sum fun j =>
    weighted_work_limit (fun n x => cutStress g (T n) x k j) (fun x => S x k j) (fun x => G x k j) (max C 0)
      (fun n => (hc n k j).aestronglyMeasurable) (fun n x => hb' n x k j) (hin k j) (h.lens_G k j)
  have hti (k : Fin 3) := (h.l2_tri k).integrable (by norm_num)
  have htj (k : Fin 3) := (h.l2_trj k).integrable (by norm_num)
  refine ⟨?_, fun v hv => (hwi v hv).1, fun v hv => (hwj v hv).1, hvol.2.1⟩
  refine tendsto_nhds_unique hvol.2.2 ?_
  exact ((hwi _ hti).2.add (hwj _ htj).2).neg.congr fun n => (h.smooth_green (hT n)).symm

/-! ### The hoop stress -/

/-- Pressure and hoop stress in equilibrium. -/
def hoopStress (g : Gap) (p k : ℝ → ℝ) (x : E3) : M3 :=
  p (g.r x ^ 2) • (1 : M3) + k (g.r x ^ 2) • outer (g.turn x) (g.turn x)

theorem turn_smooth (g : Gap) (i : Fin 3) : ContDiff ℝ ∞ (fun x => g.turn x i) := by
  have hr (i : Fin 3) : ContDiff ℝ ∞ (fun x => g.rad x i) := (contDiff_euclidean.mp (radial_smooth g)) i
  fin_cases i
  · exact (contDiff_const.mul (hr 2)).sub (contDiff_const.mul (hr 1))
  · exact (contDiff_const.mul (hr 0)).sub (contDiff_const.mul (hr 2))
  · exact (contDiff_const.mul (hr 1)).sub (contDiff_const.mul (hr 0))

theorem turn_line (g : Gap) (x : E3) (j k : Fin 3) :
    HasDerivAt (fun t : ℝ => g.turn (x + t • basisVec j) k) (cross3 g.n (basisVec j) k) 0 := by
  have he : (fun t : ℝ => g.turn (x + t • basisVec j) k) =
      fun t => g.turn x k + t * cross3 g.n (basisVec j) k := by
    funext t
    unfold turn
    rw [radial_line]
    fin_cases k <;> simp [cross3] <;> ring
  rw [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (cross3 g.n (basisVec j) k)).const_add (g.turn x k)

theorem hoop_raw {p k : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hk : ContDiff ℝ ∞ k)
    (hd : ∀ s, HasDerivAt p (k s / 2) s)
    (hpo : ∀ s, g.R ^ 2 ≤ s → p =ᶠ[𝓝 s] fun _ => 0) (hko : ∀ s, g.R ^ 2 ≤ s → k =ᶠ[𝓝 s] fun _ => 0) :
    RawTest g (hoopStress g p k) := by
  have hs := radius_sq_smooth g
  have hsm (i j : Fin 3) : ContDiff ℝ ∞ (fun x => hoopStress g p k x i j) :=
    ((hp.comp hs).mul contDiff_const).add
      ((hk.comp hs).mul ((turn_smooth g i).mul (turn_smooth g j)))
  refine ⟨hsm, fun x i => ?_, fun x hx => ?_⟩
  · let s := g.r x ^ 2
    let c : Fin 3 → Fin 3 → ℝ := fun i j => cross3 g.n (basisVec j) i
    have hentry (j : Fin 3) : fderiv ℝ (fun y => hoopStress g p k y i j) x (basisVec j) =
        k s / 2 * (2 * g.rad x j) * (1 : M3) i j +
          (deriv k s * (2 * g.rad x j) * (g.turn x i * g.turn x j) +
            k s * (c i j * g.turn x j + g.turn x i * c j j)) := by
      have h0 : g.r (x + (0 : ℝ) • basisVec j) ^ 2 = s := by simp [s]
      have h1 : HasDerivAt (fun t : ℝ => p (g.r (x + t • basisVec j) ^ 2)) (k s / 2 * (2 * g.rad x j)) 0 := by
        have hi := hd s
        rw [← h0] at hi
        have h := hi.comp 0 (radius_sq_line g x j)
        rw [h0] at h
        exact h
      have h2 : HasDerivAt (fun t : ℝ => k (g.r (x + t • basisVec j) ^ 2)) (deriv k s * (2 * g.rad x j)) 0 := by
        have hi := (hk.differentiable (by simp) s).hasDerivAt
        rw [← h0] at hi
        have h := hi.comp 0 (radius_sq_line g x j)
        rw [h0] at h
        exact h
      have h3 := (turn_line g x j i).fun_mul (turn_line g x j j)
      have h4 := (h1.mul_const ((1 : M3) i j)).fun_add (h2.fun_mul h3)
      have h5 := (line_derivative_entry _ (hsm i j) x (basisVec j)).unique h4
      rw [h5]
      simp only [zero_smul, add_zero]
      rfl
    have hn : g.n 0 * g.n 0 + g.n 1 * g.n 1 + g.n 2 * g.n 2 = 1 := by
      have h := inner_coordinates g.n g.n
      rw [real_inner_self_eq_norm_sq, g.n_unit, Fin.sum_univ_three] at h
      linarith
    have ho : g.rad x 0 * g.n 0 + g.rad x 1 * g.n 1 + g.rad x 2 * g.n 2 = 0 := by
      have h := inner_coordinates (g.rad x) g.n
      rw [rad_orthogonal, Fin.sum_univ_three] at h
      linarith
    simp only [hentry, Fin.sum_univ_three]
    fin_cases i
    · simp [c, turn, cross3, basisVec, Matrix.one_apply]
      linear_combination (-(k s) * g.rad x 0) * hn + (k s * g.n 0) * ho
    · simp [c, turn, cross3, basisVec, Matrix.one_apply]
      linear_combination (-(k s) * g.rad x 1) * hn + (k s * g.n 1) * ho
    · simp [c, turn, cross3, basisVec, Matrix.one_apply]
      linear_combination (-(k s) * g.rad x 2) * hn + (k s * g.n 2) * ho
  · have hx' : g.R ^ 2 ≤ g.r x ^ 2 := pow_le_pow_left₀ g.R_pos.le hx 2
    have ht := (radius_sq_smooth g).continuous.tendsto x
    filter_upwards [ht.eventually (hpo _ hx'), ht.eventually (hko _ hx')] with y h1 h2
    have h1' : p (g.r y ^ 2) = 0 := h1
    have h2' : k (g.r y ^ 2) = 0 := h2
    simp [hoopStress, h1', h2']

theorem turn_bounded (g : Gap) : ∃ B : ℝ, ∀ x, g.r x ≤ g.R → ∀ i, ‖g.turn x i‖ ≤ B := by
  have hc (i : Fin 3) : Continuous (fun v : E3 => cross3 g.n v i) := by
    fin_cases i <;> simp [cross3] <;> fun_prop
  choose B hB using fun i => (isCompact_closedBall (0 : E3) g.R).exists_bound_of_continuousOn (hc i).continuousOn
  refine ⟨∑ i, |B i|, fun x hx i => ?_⟩
  have h := hB i (g.rad x) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
  exact h.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))

/-- Green's formula for a stress field that is in equilibrium in the lens and has no traction on its
side. -/
theorem OuterField.column_green (h : OuterField g u G tri trj) {P K D L m dm : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 g.R)) (hK : Continuous K)
    (hD : ContinuousOn D (Icc 0 g.R)) (hL : ContinuousOn L (Icc 0 g.R))
    (hm : ContinuousOn m (Icc 0 g.R)) (hdm : ContinuousOn dm (Icc 0 g.R))
    (hp : ∀ s ∈ Ioo 0 g.R, HasDerivAt P (s * (K s - D s)) s)
    (hd : ∀ s ∈ Ioo 0 g.R, HasDerivAt D ((L s - 2 * D s) / s) s)
    (hz : ∀ s ∈ Ioo 0 g.R, HasDerivAt m (dm s) s)
    (hpR : P g.R = 0) (hdR : D g.R = 0) (hL0 : L 0 = 2 * D 0) :
    (∫ x in g.lens, frob (g.columnTensor P K D L m dm x) (G x)) =
      -(surfaceWork g.ai (capLoad g.ci g.ai g.capi (g.columnTensor P K D L m dm)) (fun ν => tri ν) +
        surfaceWork g.aj (capLoad g.cj g.aj g.capj (g.columnTensor P K D L m dm)) (fun ν => trj ν)) ∧
    (∀ v : UnitSphere → E3, (∀ k, Integrable (fun ν => v ν k) sphereMeasure) →
      Integrable (fun ν => ⟪capLoad g.ci g.ai g.capi (g.columnTensor P K D L m dm) ν, v ν⟫) sphereMeasure) ∧
    (∀ v : UnitSphere → E3, (∀ k, Integrable (fun ν => v ν k) sphereMeasure) →
      Integrable (fun ν => ⟪capLoad g.cj g.aj g.capj (g.columnTensor P K D L m dm) ν, v ν⟫) sphereMeasure) ∧
    IntegrableOn (fun x => frob (g.columnTensor P K D L m dm x) (G x)) g.lens volume := by
  have hR := g.R_pos
  have hS : 0 < g.R ^ 2 := by positivity
  let PK : ℝ → ℝ := fun r => ∫ t in g.R..r, t * K t
  have hPK (r : ℝ) : HasDerivAt PK (r * K r) r := by
    have hc : Continuous fun t => t * K t := continuous_id.mul hK
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hPKc : Continuous PK := continuous_iff_continuousAt.mpr fun r => (hPK r).continuousAt
  have hPKR : PK g.R = 0 := by simp [PK]
  obtain ⟨U, h1, h2, h3, h4, h5, ⟨C, h6⟩, h7⟩ := stress_approx hR (Q := fun r => PK r - P r)
    (hPKc.continuousOn.sub hP) hD hL hm hdm
    (fun r hr => by convert (hPK r).fun_sub (hp r hr) using 1; ring) hd hz
    (by simp [hPKR, hpR]) hdR hL0
  have hU (n : ℕ) : RadialTest g (U n) := ⟨h1 n, h2 n, h3 n, h4 n, h5 n⟩
  obtain ⟨k, hk, -⟩ := exists_smoothApprox hS
    ((hK.comp Real.continuous_sqrt).continuousOn (s := Icc 0 (g.R ^ 2)))
  have hq := (hk.primitive hS).mul_const (1 / 2)
  let q : ℕ → ℝ → ℝ := fun n s => 1 / 2 * ∫ t in (g.R ^ 2)..s, k n t
  have hoff {f : ℝ → ℝ} {e : ℕ → ℝ → ℝ} (he : SmoothApprox (g.R ^ 2) f e) (n : ℕ) (s : ℝ)
      (hs : g.R ^ 2 ≤ s) : e n =ᶠ[𝓝 s] fun _ => 0 := by
    obtain ⟨a, -, ha, hz⟩ := he.off n
    filter_upwards [Ioi_mem_nhds (ha.trans_le hs)] with t ht
    exact hz t (le_of_lt ht)
  have hH (n : ℕ) : RawTest g (hoopStress g (q n) (k n)) :=
    hoop_raw (hq.smooth n) (hk.smooth n)
      (fun s => by convert (hk.primitive_deriv n (g.R ^ 2) s).const_mul (1 / 2) using 1; ring)
      (hoff hq n) (hoff hk n)
  have hA (n : ℕ) : RawTest g (rawStress g (U n)) :=
    ⟨rawStress_smooth (hU n), rawStress_div (hU n), fun x hx => by
      have hs : g.R ^ 2 ≤ g.r x ^ 2 := pow_le_pow_left₀ hR.le hx 2
      filter_upwards [((radius_sq_smooth g).continuous.tendsto x).eventually ((hU n).off _ hs)] with y hy
      have hy' : U n (g.r y ^ 2) = 0 := hy
      simp [rawStress, hy', sectionStress]⟩
  refine h.limit_green (T := fun n x => rawStress g (U n) x + hoopStress g (q n) (k n) x)
    (fun n => (hA n).add (hH n)) ?_ ?_
  · obtain ⟨M, hM⟩ := section_bound g C
    obtain ⟨B, hB⟩ := turn_bounded g
    obtain ⟨C1, hC1⟩ := hq.bound
    obtain ⟨C2, hC2⟩ := hk.bound
    refine ⟨M + (C1 + C2 * (B * B)), fun n x hx i j => ?_⟩
    have hs : g.r x ^ 2 ∈ Icc 0 (g.R ^ 2) :=
      ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hx.1.le 2⟩
    have b1 : ‖rawStress g (U n) x i j‖ ≤ M :=
      hM _ _ _ hx.1.le (tube_bounded hx).1 (h6 n _ hs) i j
    have b2 : |q n (g.r x ^ 2)| ≤ C1 := hC1 n _ hs
    have b3 : |k n (g.r x ^ 2)| ≤ C2 := hC2 n _ hs
    have b4 := hB x hx.1.le
    have b5 : |(1 : M3) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (b4 0)
    refine (norm_add_le _ _).trans (add_le_add b1 ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · change |q n (g.r x ^ 2) * (1 : M3) i j| ≤ C1
      rw [abs_mul]
      calc _ ≤ |q n (g.r x ^ 2)| * 1 := mul_le_mul_of_nonneg_left b5 (abs_nonneg _)
        _ ≤ C1 := by rw [mul_one]; exact b2
    · change |k n (g.r x ^ 2) * (g.turn x i * g.turn x j)| ≤ _
      rw [abs_mul, abs_mul]
      exact mul_le_mul b3 (mul_le_mul (b4 i) (b4 j) (abs_nonneg _) hB0)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans b3)
  · intro x hx i j
    have hr : g.r x ∈ Ico 0 g.R := ⟨norm_nonneg _, hx.1⟩
    have hr2 : g.r x ^ 2 ∈ Ico 0 (g.R ^ 2) := ⟨sq_nonneg _, pow_lt_pow_left₀ hr.2 hr.1 two_ne_zero⟩
    have hrs : √(g.r x ^ 2) = g.r x := Real.sqrt_sq hr.1
    have hc : Continuous (fun v : Coeff => sectionStress g (g.rad x) (g.z x) v i j) := by
      simp only [sectionStress, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have l1 := (hc.tendsto _).comp (h7 (g.r x) hr)
    have l2 := hq.lim _ hr2
    have l3 := hk.lim _ hr2
    have hprim : 1 / 2 * ∫ t in (g.R ^ 2)..(g.r x ^ 2), (K ∘ Real.sqrt) t = PK (g.r x) := by
      have hf := radial_ftc hR (F := PK) (f := fun r => K r / 2) hPKc.continuousOn
        (hK.div_const 2).continuousOn (fun r _ => by convert hPK r using 1; ring) hr2.1 hr2.2.le le_rfl
      rw [Real.sqrt_sq hR.le, hrs, hPKR, intervalIntegral.integral_div] at hf
      rw [intervalIntegral.integral_symm]
      simp only [Function.comp_def]
      linarith
    rw [hprim] at l2
    simp only [Function.comp_def, hrs] at l3
    have l4 := l1.add ((l2.mul_const ((1 : M3) i j)).add (l3.mul_const (g.turn x i * g.turn x j)))
    have hlim : g.columnTensor P K D L m dm x i j = sectionStress g (g.rad x) (g.z x)
        ![PK (g.r x) - P (g.r x), D (g.r x), m (g.r x) * D (g.r x), L (g.r x) / 2,
          (m (g.r x) * L (g.r x) + dm (g.r x) * (g.r x * D (g.r x))) / 2,
          -m (g.r x) ^ 2 * L (g.r x) / 2 - m (g.r x) * dm (g.r x) * (g.r x * D (g.r x))] i j +
        (PK (g.r x) * (1 : M3) i j + K (g.r x) * (g.turn x i * g.turn x j)) := by
      simp only [sectionStress, columnTensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer,
        Matrix.of_apply, Matrix.cons_val]
      ring
    rw [hlim]
    exact l4

end Gap

end SuspensionViscosity
