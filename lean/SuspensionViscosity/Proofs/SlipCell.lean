-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.BallGauss
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Fields

/-!
# Theorem 2 (ii): with slip the viscosity can lie below the harmonic bound
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

abbrev Dir3 := ↥(Metric.sphere (0 : E3) 1)

abbrev surf3 : Measure Dir3 := (volume : Measure E3).toSphere

theorem continuous_surface_l2 {f : Dir3 → ℝ} (hf : Continuous f) :
    MemLp f 2 surf3 :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem mulV_add_vec (E : M3) (x y : E3) :
    mulV E (x + y) = mulV E x + mulV E y := by
  ext i
  simp [mulV, mul_add, Finset.sum_add_distrib]

theorem mulV_zero_mat (x : E3) : mulV 0 x = 0 := by
  ext i
  simp [mulV]

theorem cross3_sub_left (x y z : E3) :
    cross3 (x - y) z = cross3 x z - cross3 y z := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_zero_left (x : E3) : cross3 0 x = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

theorem lattice_coord (b : Module.Basis (Fin 3) ℝ E3)
    (m : Fin 3 → ℤ) (i : Fin 3) :
    b.repr (latticeVec b m) i = (m i : ℝ) := by
  change b.coord i (latticeVec b m) = _
  rw [latticeVec, map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

theorem lattice_add (b : Module.Basis (Fin 3) ℝ E3)
    (m n : Fin 3 → ℤ) :
    latticeVec b (m + n) = latticeVec b m + latticeVec b n := by
  simp [latticeVec, add_smul, Finset.sum_add_distrib]

theorem lattice_sub_vec (b : Module.Basis (Fin 3) ℝ E3)
    (m n : Fin 3 → ℤ) :
    latticeVec b (m - n) = latticeVec b m - latticeVec b n := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]

theorem compact_indices (b : Module.Basis (Fin 3) ℝ E3)
    {K : Set E3} (hK : IsCompact K) :
    ∃ t : Finset (Fin 3 → ℤ), ∀ x ∈ K, ∀ m : Fin 3 → ℤ,
      (∀ i, |b.repr x i - (m i : ℝ)| ≤ 1) → m ∈ t := by
  classical
  have hb (i : Fin 3) : ∃ R : ℝ, ∀ x ∈ K, |b.repr x i| ≤ R := by
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
      (b.coord i).continuous_of_finiteDimensional.continuousOn
    refine ⟨R, fun x hx => ?_⟩
    simpa [Real.norm_eq_abs, Module.Basis.coord_apply] using hR x hx
  choose R hR using hb
  let M : Fin 3 → ℤ := fun i => ⌊R i + 1⌋
  refine ⟨Finset.Icc (-M) M, ?_⟩
  intro x hx m hm
  have hbound (i : Fin 3) : |(m i : ℝ)| ≤ R i + 1 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hR i x hx)
    obtain ⟨h₃, h₄⟩ := abs_le.mp (hm i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Finset.mem_Icc]
  constructor
  · intro i
    change -M i ≤ m i
    rw [neg_le]
    apply Int.le_floor.mpr
    rw [Int.cast_neg]
    linarith [(abs_le.mp (hbound i)).1]
  · intro i
    change m i ≤ ⌊R i + 1⌋
    exact Int.le_floor.mpr (abs_le.mp (hbound i)).2

namespace SphereCell

variable {N : ℕ} {S : SphereCell N}

theorem finite_fluid_measure (S : SphereCell N) :
    IsFiniteMeasure (volume.restrict S.fluid) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt
    (measure_mono (show S.fluid ⊆ cell S.b from diff_subset))
    volume_cell_lt_top

theorem total_grad_l2 {u : E3 → E3} {G : E3 → M3}
    {tr : Fin N → E3 → E3} (h : S.IsFluidField u G tr) (E : M3) :
    ∀ i j, MemLp (fun x => (E + G x) i j) 2 (volume.restrict S.fluid) := by
  letI := finite_fluid_measure S
  intro i j
  exact (memLp_const (E i j)).add (h.l2_G i j)

theorem fluid_translate (S : SphereCell N) (x : E3)
    (hx : x ∈ S.solidᶜ) (m : Fin 3 → ℤ) :
    x + -latticeVec S.b m ∈ S.solidᶜ := by
  intro h
  apply hx
  unfold solid at h ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  obtain ⟨n, hn⟩ := mem_iUnion.mp hi
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n + m, ?_⟩⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hn ⊢
  rw [lattice_add]
  rw [show x - (S.c i + (latticeVec S.b n + latticeVec S.b m)) =
    x + -latticeVec S.b m - (S.c i + latticeVec S.b n) by abel]
  exact hn

theorem periodic_integrableOn_compact {f : E3 → ℝ}
    (hp : IsPer S.b f) (hi : IntegrableOn f S.fluid volume)
    {K : Set E3} (hK : IsCompact K) :
    IntegrableOn f (K ∩ S.solidᶜ) volume := by
  classical
  let U (m : Fin 3 → ℤ) :=
    (fun x : E3 => x + -latticeVec S.b m) ⁻¹' S.fluid
  have hu (m : Fin 3 → ℤ) : IntegrableOn f (U m) volume := by
    have hm : MeasurableSet (U m) :=
      S.measurableSet_fluid.preimage
        (continuous_id.add continuous_const).measurable
    have hmp := measurePreserving_add_right (volume : Measure E3)
      (-latticeVec S.b m)
    have hcomp := hmp.integrable_comp_of_integrable
      ((integrable_indicator_iff S.measurableSet_fluid).mpr hi)
    rw [← integrable_indicator_iff hm]
    have he : (U m).indicator f =
        S.fluid.indicator f ∘ (fun x : E3 => x + -latticeVec S.b m) := by
      funext x
      have hx : f (x + -latticeVec S.b m) = f x := by
        simpa [add_assoc] using (hp m (x + -latticeVec S.b m)).symm
      simp only [Function.comp_apply, U, Set.indicator, mem_preimage, hx]
    rw [he]
    exact hcomp
  obtain ⟨t, ht⟩ := compact_indices S.b hK
  have hfin (s : Finset (Fin 3 → ℤ)) :
      ∃ A : Set E3, IntegrableOn f A volume ∧ ∀ m ∈ s, U m ⊆ A := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨∅, by simp, by simp⟩
    | @insert m s _ ih =>
      obtain ⟨A, hA, hs⟩ := ih
      refine ⟨U m ∪ A, (integrableOn_union.mpr ⟨hu m, hA⟩), ?_⟩
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact subset_union_left
      · exact (hs n hn).trans subset_union_right
  obtain ⟨A, hA, htA⟩ := hfin t
  apply hA.mono_set
  rintro x ⟨hx, hxs⟩
  let m : Fin 3 → ℤ := fun i => ⌊S.b.repr x i⌋
  have hm (i : Fin 3) :
      S.b.repr x i - (m i : ℝ) ∈ Ico (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (Int.floor_le _),
      sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hmt : m ∈ t := by
    apply ht x hx m
    intro i
    rw [abs_of_nonneg (hm i).1]
    exact (hm i).2.le
  apply htA m hmt
  change x + -latticeVec S.b m ∈ S.fluid
  refine ⟨?_, fluid_translate S x hxs m⟩
  change ∀ i, S.b.repr (x + -latticeVec S.b m) i ∈ Ico (0 : ℝ) 1
  intro i
  simpa [map_add, map_neg, lattice_coord, sub_eq_add_neg] using hm i

theorem periodic_mul_test {f : E3 → ℝ}
    (hp : IsPer S.b f)
    (h2 : MemLp f 2 (volume.restrict S.fluid))
    {ψ : E3 → ℝ} (hψ : Continuous ψ)
    {K : Set E3} (hK : IsCompact K) (hz : ∀ x ∉ K, ψ x = 0) :
    IntegrableOn (fun x => f x * ψ x) S.solidᶜ volume := by
  letI := finite_fluid_measure S
  have hi : IntegrableOn f S.fluid volume :=
    h2.integrable (by norm_num)
  have hk : IntegrableOn f K (volume.restrict S.solidᶜ) := by
    rw [IntegrableOn, Measure.restrict_restrict hK.measurableSet]
    exact periodic_integrableOn_compact hp hi hK
  have hf := (integrable_indicator_iff hK.measurableSet).mpr hk
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  have he : (fun x => f x * ψ x) = fun x => K.indicator f x * ψ x := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hz x hx]
  rw [he]
  refine (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)
  · simp [hx]

theorem green_integrable {u : E3 → E3} {G : E3 → M3}
    {tr : Fin N → E3 → E3} (h : S.IsFluidField u G tr)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (k j : Fin 3) :
    IntegrableOn (fun x => u x k * fderiv ℝ φ x (basisVec j) +
      G x k j * φ x) S.solidᶜ volume := by
  have h₁ : IsPer S.b (fun x => u x k) :=
    h.per_u.comp (fun v : E3 => v k)
  have h₂ : IsPer S.b (fun x => G x k j) :=
    h.per_G.comp (fun A : M3 => A k j)
  have hd : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hz : ∀ x ∉ tsupport φ, φ x = 0 := by
    intro x hx
    by_contra hn
    exact hx (subset_closure (show x ∈ Function.support φ from hn))
  have hdz : ∀ x ∉ tsupport φ, fderiv ℝ φ x (basisVec j) = 0 := by
    intro x hx
    have he : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact hz y hy
    rw [he.fderiv_eq]
    simp
  exact (periodic_mul_test h₁ (h.l2_u k) hd hc hdz).add
    (periodic_mul_test h₂ (h.l2_G k j) hφ.continuous hc hz)

def boundaryTerm (S : SphereCell N) (φ : E3 → ℝ)
    (i : Fin N) (k j : Fin 3) (r : E3 → E3) (m : Fin 3 → ℤ) : ℝ :=
  S.a i ^ 2 * unitInt fun ν =>
    φ (S.c i + latticeVec S.b m + S.a i • ν) * ν j * r ν k

theorem boundary_sum_sub (S : SphereCell N)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin N) (k j : Fin 3) (r s : E3 → E3)
    (hr : MemLp (fun ν : Dir3 => r (ν : E3) k) 2 surf3)
    (hs : MemLp (fun ν : Dir3 => s (ν : E3) k) 2 surf3) :
    (∑' m, boundaryTerm S φ i k j r m) -
      (∑' m, boundaryTerm S φ i k j s m) =
    ∑' m, boundaryTerm S φ i k j (fun ν => r ν - s ν) m := by
  classical
  let F : E3 × E3 → E3 := fun p => p.1 - S.c i - S.a i • p.2
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hK : IsCompact (F '' (tsupport φ ×ˢ Metric.sphere (0 : E3) 1)) :=
    (hc.prod (isCompact_sphere _ _)).image hF
  obtain ⟨t, ht⟩ := compact_indices S.b hK
  have hsum (v : E3 → E3) :
      (∑' m, boundaryTerm S φ i k j v m) =
        ∑ m ∈ t, boundaryTerm S φ i k j v m := by
    apply tsum_eq_sum
    intro m hm
    have hz (ν : Dir3) :
        φ (S.c i + latticeVec S.b m + S.a i • (ν : E3)) = 0 := by
      by_contra hn
      apply hm
      apply ht (latticeVec S.b m)
      · refine ⟨(S.c i + latticeVec S.b m + S.a i • (ν : E3), (ν : E3)),
          ⟨?_, ν.property⟩, ?_⟩
        · exact subset_closure (show _ ∈ Function.support φ from hn)
        · unfold F
          dsimp
          abel
      · intro l
        simp [lattice_coord]
    unfold boundaryTerm unitInt
    simp [hz]
  rw [hsum r, hsum s, hsum (fun ν => r ν - s ν),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  let f : Dir3 → ℝ := fun ν =>
    φ (S.c i + latticeVec S.b m + S.a i • (ν : E3)) * (ν : E3) j
  have hf : Continuous f := by
    have hcont := hφ.continuous
    unfold f
    fun_prop
  have hir : Integrable (fun ν : Dir3 => f ν * r (ν : E3) k) surf3 :=
    (continuous_surface_l2 hf).integrable_mul hr
  have his : Integrable (fun ν : Dir3 => f ν * s (ν : E3) k) surf3 :=
    (continuous_surface_l2 hf).integrable_mul hs
  unfold boundaryTerm unitInt
  rw [← mul_sub]
  congr 1
  change (∫ ν : Dir3, f ν * r (ν : E3) k ∂surf3) -
      (∫ ν : Dir3, f ν * s (ν : E3) k ∂surf3) =
    ∫ ν : Dir3, f ν * (r (ν : E3) k - s (ν : E3) k) ∂surf3
  simp only [mul_sub]
  exact (integral_sub hir his).symm

theorem fluid_field_sub
    {u v : E3 → E3} {G H : E3 → M3} {r s : Fin N → E3 → E3}
    (hu : S.IsFluidField u G r) (hv : S.IsFluidField v H s) :
    S.IsFluidField (fun x => u x - v x) (fun x => G x - H x)
      (fun i ν => r i ν - s i ν) := by
  refine
    { per_u := ?_
      per_G := ?_
      l2_u := fun i => (hu.l2_u i).sub (hv.l2_u i)
      l2_G := fun i j => (hu.l2_G i j).sub (hv.l2_G i j)
      l2_tr := fun i k => (hu.l2_tr i k).sub (hv.l2_tr i k)
      green := ?_ }
  · intro m x
    change u (x + latticeVec S.b m) - v (x + latticeVec S.b m) =
      u x - v x
    rw [hu.per_u m x, hv.per_u m x]
  · intro m x
    change G (x + latticeVec S.b m) - H (x + latticeVec S.b m) =
      G x - H x
    rw [hu.per_G m x, hv.per_G m x]
  · intro φ hφ hc k j
    have hi := green_integrable hu hφ hc k j
    have hj := green_integrable hv hφ hc k j
    have he :
        (fun x => (u x - v x) k * fderiv ℝ φ x (basisVec j) +
          (G x - H x) k j * φ x) =
        fun x => (u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) -
          (v x k * fderiv ℝ φ x (basisVec j) + H x k j * φ x) := by
      funext x
      simp only [PiLp.sub_apply, Matrix.sub_apply]
      ring
    rw [he, integral_sub hi hj, hu.green φ hφ hc k j, hv.green φ hφ hc k j]
    have hneg (a b : ℝ) : -a - -b = -(a - b) := by ring
    rw [hneg, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact boundary_sum_sub S hφ hc i k j (r i) (s i)
      (hu.l2_tr i k) (hv.l2_tr i k)

theorem slipVel_sub (S : SphereCell N) (E : M3)
    (r s : Fin N → E3 → E3) (V W Ω Ξ : Fin N → E3)
    (i : Fin N) (ν : E3) :
    S.slipVel 0 (fun l n => r l n - s l n)
      (fun l => V l - W l) (fun l => Ω l - Ξ l) i ν =
      S.slipVel E r V Ω i ν - S.slipVel E s W Ξ i ν := by
  unfold slipVel
  rw [mulV_zero_mat, cross3_sub_left]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply]
  ring

theorem slip_field_sub
    {sl : Fin N → ℝ} {E : M3}
    {u v : E3 → E3} {G H : E3 → M3} {r s : Fin N → E3 → E3}
    {V W Ω Ξ : Fin N → E3}
    (hu : S.IsSlipField sl E u G r V Ω)
    (hv : S.IsSlipField sl E v H s W Ξ) :
    S.IsSlipField sl 0 (fun x => u x - v x) (fun x => G x - H x)
      (fun i ν => r i ν - s i ν) (fun i => V i - W i)
      (fun i => Ω i - Ξ i) := by
  letI := finite_fluid_measure S
  refine
    { field := fluid_field_sub hu.field hv.field
      div := ?_
      mean := ?_
      impermeable := ?_
      noslip := ?_ }
  · filter_upwards [hu.div, hv.div] with x hx hy
    rw [Matrix.trace_sub, hx, hy, sub_zero]
  · intro i
    have hi := (hu.field.l2_u i).integrable (by norm_num)
    have hj := (hv.field.l2_u i).integrable (by norm_num)
    change ∫ x in S.fluid, u x i - v x i = 0
    rw [integral_sub hi hj, hu.mean i, hv.mean i, sub_zero]
  · intro i
    filter_upwards [hu.impermeable i, hv.impermeable i] with ν hν hν'
    rw [slipVel_sub S E, inner_sub_left, hν, hν', sub_zero]
  · intro i hi
    filter_upwards [hu.noslip i hi, hv.noslip i hi] with ν hν hν'
    rw [slipVel_sub S E, hν, hν', sub_zero]

theorem slipVel_l2 {u : E3 → E3} {G : E3 → M3}
    {r : Fin N → E3 → E3} (h : S.IsFluidField u G r)
    (E : M3) (V Ω : Fin N → E3) (i : Fin N) (k : Fin 3) :
    MemLp (fun ν : Dir3 => S.slipVel E r V Ω i (ν : E3) k) 2 surf3 := by
  have h₁ : Continuous (fun ν : Dir3 =>
      mulV E (S.c i + S.a i • (ν : E3)) k) := by
    simp only [mulV, WithLp.ofLp_toLp]
    fun_prop
  have h₂ : Continuous (fun ν : Dir3 =>
      cross3 (Ω i) (S.a i • (ν : E3)) k) := by
    fin_cases k <;> simp [cross3] <;> fun_prop
  have h₃ : Continuous (fun _ : Dir3 => V i k) := continuous_const
  exact (((continuous_surface_l2 h₁).add (h.l2_tr i k)).sub
    (continuous_surface_l2 h₃)).sub (continuous_surface_l2 h₂)

theorem surface_inner_integrable {r s : E3 → E3}
    (hr : ∀ k, MemLp (fun ν : Dir3 => r (ν : E3) k) 2 surf3)
    (hs : ∀ k, MemLp (fun ν : Dir3 => s (ν : E3) k) 2 surf3) :
    Integrable (fun ν : Dir3 => ⟪r (ν : E3), s (ν : E3)⟫) surf3 := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  apply integrable_finsetSum
  intro i _
  first
  | exact (hs i).integrable_mul (hr i)
  | exact (hr i).integrable_mul (hs i)

theorem surface_quadratic_le {r s : E3 → E3}
    (hr : ∀ k, MemLp (fun ν : Dir3 => r (ν : E3) k) 2 surf3)
    (hs : ∀ k, MemLp (fun ν : Dir3 => s (ν : E3) k) 2 surf3) :
    unitInt (fun ν => ⟪r ν, r ν⟫) + 2 * unitInt (fun ν => ⟪r ν, s ν⟫) ≤
      unitInt (fun ν => ⟪r ν + s ν, r ν + s ν⟫) := by
  have ht (k : Fin 3) :
      MemLp (fun ν : Dir3 => (r (ν : E3) + s (ν : E3)) k) 2 surf3 :=
    (hr k).add (hs k)
  have hrr := surface_inner_integrable hr hr
  have hrs := surface_inner_integrable hr hs
  have htt := surface_inner_integrable
    (r := fun ν => r ν + s ν) (s := fun ν => r ν + s ν) ht ht
  unfold unitInt
  rw [← integral_const_mul, ← integral_add hrr (hrs.const_mul 2)]
  apply integral_mono (hrr.add (hrs.const_mul 2)) htt
  intro ν
  dsimp
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (s (ν : E3)) (r (ν : E3))]
  have hn : 0 ≤ ⟪s (ν : E3), s (ν : E3)⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  linarith

theorem slipForm_quadratic_le (S : SphereCell N)
    {μ : ℝ} (hμ : 0 < μ) {sl : Fin N → ℝ} (hsl : ∀ i, 0 < sl i)
    (r s : Fin N → E3 → E3)
    (hr : ∀ i k, MemLp (fun ν : Dir3 => r i (ν : E3) k) 2 surf3)
    (hs : ∀ i k, MemLp (fun ν : Dir3 => s i (ν : E3) k) 2 surf3) :
    S.slipForm μ sl r r + 2 * S.slipForm μ sl r s ≤
      S.slipForm μ sl (fun i ν => r i ν + s i ν)
        (fun i ν => r i ν + s i ν) := by
  unfold slipForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [if_neg (hsl i).ne']
  have h := surface_quadratic_le (r := r i) (s := s i) (hr i) (hs i)
  have hc : 0 ≤ μ / sl i * S.a i ^ 2 :=
    mul_nonneg (div_nonneg hμ.le (hsl i).le) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h hc]

theorem slip_minimality
    {μ : ℝ} (hμ : 0 < μ) {sl : Fin N → ℝ} (hsl : ∀ i, 0 < sl i)
    {E : M3} (hE : IsStrainRate E)
    {u v : E3 → E3} {G H : E3 → M3} {r s : Fin N → E3 → E3}
    {V W Ω Ξ : Fin N → E3}
    (hu : S.IsSlipFlow μ sl E u G r V Ω)
    (hv : S.IsSlipField sl E v H s W Ξ) :
    S.slipViscosity μ sl E G r V Ω ≤ S.slipViscosity μ sl E H s W Ξ := by
  have hw := slip_field_sub hv hu.admissible
  have hweak := hu.weak _ _ _ _ _ hw
  have hd := dissip_add (μ := μ)
    (total_grad_l2 hu.admissible.field E) hw.field.l2_G
  have he : (fun x => E + G x + (H x - G x)) = fun x => E + H x := by
    funext x
    abel
  rw [he] at hd
  have hb := slipForm_quadratic_le S hμ hsl
    (S.slipVel E r V Ω)
    (S.slipVel 0 (fun i ν => s i ν - r i ν) (fun i => W i - V i)
      (fun i => Ξ i - Ω i))
    (slipVel_l2 hu.admissible.field E V Ω)
    (slipVel_l2 hw.field 0 _ _)
  have he' :
      (fun i ν => S.slipVel E r V Ω i ν +
        S.slipVel 0 (fun l n => s l n - r l n) (fun l => W l - V l)
          (fun l => Ξ l - Ω l) i ν) =
      S.slipVel E s W Ξ := by
    funext i ν
    rw [slipVel_sub S E]
    abel
  rw [he'] at hb
  have hn := dissip_nonneg hμ.le S.fluid (fun x => H x - G x)
  have hden : 0 < 2 * frob E E * S.V :=
    mul_pos (mul_pos (by norm_num) hE.ne_zero) S.V_pos
  unfold slipViscosity
  apply div_le_div_of_nonneg_right _ hden.le
  unfold slipDissip
  linarith only [hd, hweak, hb, hn]

theorem slipViscosity_scale (S : SphereCell N)
    (μ : ℝ) (sl : Fin N → ℝ) (E : M3) (G : E3 → M3)
    (r : Fin N → E3 → E3) (V Ω : Fin N → E3) :
    S.slipViscosity μ sl E G r V Ω =
      μ * S.slipViscosity 1 sl E G r V Ω := by
  have hd (F : E3 → M3) : dissip μ S.fluid F = μ * dissip 1 S.fluid F := by
    unfold dissip
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have hb (f : Fin N → E3 → E3) :
      S.slipForm μ sl f f = μ * S.slipForm 1 sl f f := by
    unfold slipForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  unfold slipViscosity slipDissip
  rw [hd, hb]
  ring

theorem flow_lt_of_trial
    {sl : Fin N → ℝ} (hsl : ∀ i, 0 < sl i)
    {E : M3} (hE : IsStrainRate E)
    {v : E3 → E3} {H : E3 → M3} {s : Fin N → E3 → E3}
    {W Ξ : Fin N → E3}
    (hv : S.IsSlipField sl E v H s W Ξ)
    (hlt : S.slipViscosity 1 sl E H s W Ξ < (1 - S.phi)⁻¹) :
    ∀ μ > 0, ∀ u G r V Ω, S.IsSlipFlow μ sl E u G r V Ω →
      S.slipViscosity μ sl E G r V Ω < μ * (1 - S.phi)⁻¹ := by
  intro μ hμ u G r V Ω hu
  apply lt_of_le_of_lt (slip_minimality hμ hsl hE hu hv)
  rw [slipViscosity_scale]
  exact mul_lt_mul_of_pos_left hlt hμ

theorem constant_dissip (S : SphereCell N)
    {E : M3} (hE : IsStrainRate E) :
    dissip 1 S.fluid (fun _ => E) =
      2 * frob E E * S.V * (1 - S.phi) := by
  have hs : symPart E = E := by
    rw [symPart, hE.symm, ← two_smul ℝ E, smul_smul]
    norm_num
  unfold dissip
  simp only [hs]
  rw [setIntegral_const, smul_eq_mul]
  change vol S.fluid * (2 * 1 * frob E E) = _
  rw [S.vol_fluid]
  ring

theorem one_add_phi_le (S : SphereCell N) :
    1 + S.phi ≤ (1 - S.phi)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr S.phi_lt_one)]
  nlinarith [sq_nonneg S.phi]

def translatedBall (S : SphereCell N) (i : Fin N)
    (m : Fin 3 → ℤ) : Set E3 :=
  Metric.closedBall (S.c i + latticeVec S.b m) (S.a i)

theorem translatedBall_disjoint (S : SphereCell N)
    (i j : Fin N) (m n : Fin 3 → ℤ) (hne : i ≠ j ∨ m ≠ n) :
    Disjoint (S.translatedBall i m) (S.translatedBall j n) := by
  have hmn : i ≠ j ∨ n - m ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl h
    · exact Or.inr (sub_ne_zero.mpr h.symm)
  have hd := S.disjoint i j (n - m) hmn
  rw [lattice_sub_vec] at hd
  rw [Set.disjoint_left]
  intro x hx hy
  rw [translatedBall, Metric.mem_closedBall, dist_eq_norm] at hx hy
  have h := norm_sub_le (x - (S.c i + latticeVec S.b m))
    (x - (S.c j + latticeVec S.b n))
  rw [show x - (S.c i + latticeVec S.b m) -
      (x - (S.c j + latticeVec S.b n)) =
      S.c j + (latticeVec S.b n - latticeVec S.b m) - S.c i by abel] at h
  exact hd.not_ge (h.trans (add_le_add hx hy))

theorem solid_integral_images (S : SphereCell N)
    {f : E3 → ℝ} (hf : Integrable f) :
    (∫ x in S.solid, f x) =
      ∑ i, ∑' m, ∫ x in S.translatedBall i m, f x := by
  have hm (i : Fin N) (m : Fin 3 → ℤ) :
      MeasurableSet (S.translatedBall i m) :=
    Metric.isClosed_closedBall.measurableSet
  have hd (i : Fin N) :
      Pairwise (fun m n => Disjoint (S.translatedBall i m)
        (S.translatedBall i n)) := by
    intro m n h
    exact S.translatedBall_disjoint i i m n (Or.inr h)
  have hdi : Pairwise (fun i j =>
      Disjoint (⋃ m, S.translatedBall i m)
        (⋃ n, S.translatedBall j n)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp
      (S.translatedBall_disjoint i j m n (Or.inl hij)) hm' hn'
  have hmi (i : Fin N) :
      MeasurableSet (⋃ m, S.translatedBall i m) :=
    MeasurableSet.iUnion (hm i)
  change (∫ x in ⋃ i, ⋃ m, S.translatedBall i m, f x) = _
  have hi : IntegrableOn f (⋃ i, ⋃ m, S.translatedBall i m) volume :=
    hf.integrableOn
  first
  | rw [integral_iUnion hmi hdi hi, tsum_fintype]
  | rw [integral_iUnion hdi hmi hi, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hi' : IntegrableOn f (⋃ m, S.translatedBall i m) volume :=
    hf.integrableOn
  first
  | exact integral_iUnion (hm i) (hd i) hi'
  | exact integral_iUnion (hd i) (hm i) hi'

structure SmoothExtension (S : SphereCell N)
    (u : E3 → E3) (G : E3 → M3) (r : Fin N → E3 → E3) : Prop where
  h1 : IsH1Per S.b u G
  smooth : ∀ k, ContDiff ℝ 1 (fun x => u x k)
  deriv : ∀ x k j, fderiv ℝ (fun y => u y k) x (basisVec j) = G x k j
  value : ∀ i (ν : Dir3), u (S.c i + S.a i • (ν : E3)) = r i ν

theorem SmoothExtension.green_ball
    {u : E3 → E3} {G : E3 → M3} {r : Fin N → E3 → E3}
    (h : S.SmoothExtension u G r)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k j : Fin 3) (i : Fin N) (m : Fin 3 → ℤ) :
    (∫ x in S.translatedBall i m,
      u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x) =
      S.boundaryTerm φ i k j (r i) m := by
  let f : E3 → ℝ := fun x => u x k * φ x
  have hf : ContDiff ℝ 1 f :=
    (h.smooth k).mul (hφ.of_le (by simp))
  have he : (fun x => u x k * fderiv ℝ φ x (basisVec j) +
      G x k j * φ x) = fun x => fderiv ℝ f x (basisVec j) := by
    funext x
    have hu := (h.smooth k).differentiable (by norm_num) x
    have hp := hφ.differentiable (by simp) x
    unfold f
    rw [fderiv_fun_mul hu hp]
    simp [h.deriv, smul_eq_mul]
    <;> ring
  rw [he, translatedBall, ball_gauss hf j _ (S.a_pos i)]
  unfold boundaryTerm unitInt
  congr 1
  apply integral_congr_ae
  filter_upwards with ν
  have hv :
      u (S.c i + latticeVec S.b m + S.a i • (ν : E3)) = r i ν := by
    rw [show S.c i + latticeVec S.b m + S.a i • (ν : E3) =
      S.c i + S.a i • (ν : E3) + latticeVec S.b m by abel]
    rw [h.h1.per_u m, h.value i ν]
  dsimp [f]
  rw [hv]
  ring

theorem SmoothExtension.fluidField
    {u : E3 → E3} {G : E3 → M3} {r : Fin N → E3 → E3}
    (h : S.SmoothExtension u G r) :
    S.IsFluidField u G r := by
  have hsub : volume.restrict S.fluid ≤ volume.restrict (cell S.b) :=
    Measure.restrict_mono diff_subset le_rfl
  refine
    { per_u := h.h1.per_u
      per_G := h.h1.per_G
      l2_u := fun i => (h.h1.l2_u i).mono_measure hsub
      l2_G := fun i j => (h.h1.l2_G i j).mono_measure hsub
      l2_tr := ?_
      green := ?_ }
  · intro i k
    have hc : Continuous (fun ν : Dir3 =>
        u (S.c i + S.a i • (ν : E3)) k) :=
      (h.smooth k).continuous.comp (by fun_prop)
    have he : (fun ν : Dir3 => r i (ν : E3) k) =
        fun ν : Dir3 => u (S.c i + S.a i • (ν : E3)) k := by
      funext ν
      rw [h.value]
    rw [he]
    exact continuous_surface_l2 hc
  · intro φ hφ hc k j
    let f : E3 → ℝ := fun x =>
      u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x
    have hi₁ := integrable_mul_test (h.h1.weak.locInt_u k)
      (continuous_dirDeriv hφ (basisVec j))
      (hasCompactSupport_dirDeriv hc (basisVec j))
    have hi₂ := integrable_mul_test (h.h1.weak.locInt_G k j) hφ.continuous hc
    have hi : Integrable f := hi₁.add hi₂
    have hz : (∫ x, f x) = 0 := by
      unfold f
      rw [integral_add hi₁ hi₂, h.h1.weak.parts φ hφ hc k j]
      exact neg_add_cancel _
    have hsum :
        (∫ x in S.solid, f x) =
          ∑ i, ∑' m, S.boundaryTerm φ i k j (r i) m := by
      rw [S.solid_integral_images hi]
      apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro m
      exact h.green_ball hφ k j i m
    have hs := integral_add_compl S.measurableSet_solid hi
    rw [hz, hsum] at hs
    change (∫ x in S.solidᶜ, f x) =
      -(∑ i, ∑' m, S.boundaryTerm φ i k j (r i) m)
    linarith

theorem SmoothExtension.fluid_gradient
    {u : E3 → E3} {G : E3 → M3} {r : Fin N → E3 → E3}
    (h : S.SmoothExtension u G r) (k j : Fin 3) :
    (∫ x in S.fluid, G x k j) =
      -(∑ i, S.a i ^ 2 * unitInt (fun ν => r i ν k * ν j)) := by
  have hp : IsPer S.b (fun x => G x k j) :=
    h.h1.per_G.comp (fun A : M3 => A k j)
  have hi : IntegrableOn (fun x => G x k j) (cell S.b) volume :=
    MemLp.integrableOn_cell (h.h1.l2_G k j)
  have hib (i : Fin N) : IntegrableOn (fun x => G x k j) (S.ball i) volume :=
    (h.h1.weak.locInt_G k j).integrableOn_isCompact
      (isCompact_closedBall _ _)
  have hb (i : Fin N) :
      (∫ x in S.ball i, G x k j) =
        S.a i ^ 2 * unitInt (fun ν => r i ν k * ν j) := by
    have he : (fun x => G x k j) =
        fun x => fderiv ℝ (fun y => u y k) x (basisVec j) := by
      funext x
      exact (h.deriv x k j).symm
    rw [he, ball, ball_gauss (h.smooth k) j _ (S.a_pos i)]
    unfold unitInt
    congr 1
    apply integral_congr_ae
    filter_upwards with ν
    rw [h.value i ν]
  have hs := S.setIntegral_solid hp hib
  simp only [hb] at hs
  have hm := integral_add_compl S.measurableSet_solid hi
  rw [Measure.restrict_restrict S.measurableSet_solid,
    Measure.restrict_restrict S.measurableSet_solid.compl,
    Set.inter_comm S.solid, Set.inter_comm S.solidᶜ,
    h.h1.integral_grad_eq_zero k j, hs] at hm
  change (∫ x in cell S.b ∩ S.solidᶜ, G x k j) = _
  linarith

end SphereCell

def dilation (L : ℝ) (hL : 0 < L) : E3 ≃ₗ[ℝ] E3 where
  toFun x := L • x
  invFun x := L⁻¹ • x
  left_inv x := by
    change L⁻¹ • L • x = x
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  right_inv x := by
    change L • L⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  map_add' x y := smul_add L x y
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_smul]
    rw [mul_comm]

def slipBasis (L : ℝ) (hL : 0 < L) :
    Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (dilation L hL)

theorem slipBasis_apply (L : ℝ) (hL : 0 < L) (i : Fin 3) :
    slipBasis L hL i = L • basisVec i := by
  simp [slipBasis, dilation, basisVec]

theorem basisVec_coord (i k : Fin 3) :
    basisVec i k = if k = i then 1 else 0 := by
  simpa [mulV, Matrix.one_apply] using mulV_basisVec (1 : M3) k i

theorem cube_repr_mul (L : ℝ) (hL : 0 < L) (x : E3) (k : Fin 3) :
    (slipBasis L hL).repr x k * L = x k := by
  have h := congrArg (fun y : E3 => y k) ((slipBasis L hL).sum_repr x)
  fin_cases k <;>
    simpa [Fin.sum_univ_three, slipBasis_apply, basisVec_coord] using h

theorem cube_cell_eq (L : ℝ) (hL : 0 < L) :
    cell (slipBasis L hL) =
      (fun x : E3 => x.ofLp) ⁻¹'
        (Set.univ.pi fun _ : Fin 3 => Ico (0 : ℝ) L) := by
  ext x
  change (∀ i, (slipBasis L hL).repr x i ∈ Ico (0 : ℝ) 1) ↔
    ∀ i ∈ (Set.univ : Set (Fin 3)), x i ∈ Ico (0 : ℝ) L
  constructor
  · intro hx i _
    rw [← cube_repr_mul L hL x i]
    exact ⟨mul_nonneg (hx i).1 hL.le,
      by simpa using mul_lt_mul_of_pos_right (hx i).2 hL⟩
  · intro hx i
    have hi := hx i (mem_univ i)
    rw [← cube_repr_mul L hL x i] at hi
    constructor
    · exact nonneg_of_mul_nonneg_left hi.1 hL
    · exact (mul_lt_mul_iff_left₀ hL).mp (by simpa using hi.2)

theorem coordinate_measure_preserving :
    MeasurePreserving (fun x : E3 => x.ofLp) volume volume := by
  exact PiLp.volume_preserving_ofLp (Fin 3)

theorem cube_volume (L : ℝ) (hL : 0 < L) :
    vol (cell (slipBasis L hL)) = L ^ 3 := by
  let Q := Set.univ.pi fun _ : Fin 3 => Ico (0 : ℝ) L
  have hQ : MeasurableSet Q := by
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)
  rw [vol, cube_cell_eq]
  change (volume ((fun x : E3 => x.ofLp) ⁻¹' Q)).toReal = _
  rw [coordinate_measure_preserving.measure_preimage hQ.nullMeasurableSet]
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 3 => Ico (0 : ℝ) L)).toReal = _
  rw [Measure.pi_pi]
  simp [Real.volume_Ico, ENNReal.toReal_ofReal hL.le]

theorem cube_lattice_coord (L : ℝ) (hL : 0 < L)
    (m : Fin 3 → ℤ) (k : Fin 3) :
    latticeVec (slipBasis L hL) m k = (m k : ℝ) * L := by
  rw [latticeVec, Fin.sum_univ_three]
  fin_cases k <;> simp [slipBasis_apply, basisVec_coord]

theorem cube_lattice_lower (L : ℝ) (hL : 0 < L)
    (m : Fin 3 → ℤ) (hm : m ≠ 0) :
    L ≤ ‖latticeVec (slipBasis L hL) m‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hi' : m i ≠ 0 := hi
  have hmi : (1 : ℤ) ≤ |m i| := by
    have ha : 0 < |m i| := abs_pos.mpr hi'
    omega
  have hm' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast hmi
  calc
    L = 1 * L := (one_mul L).symm
    _ ≤ |(m i : ℝ)| * L := mul_le_mul_of_nonneg_right hm' hL.le
    _ = ‖latticeVec (slipBasis L hL) m i‖ := by
      rw [cube_lattice_coord, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
    _ ≤ ‖latticeVec (slipBasis L hL) m‖ := PiLp.norm_apply_le _ _

def pairCenter (d : ℝ) (i : Fin 2) : E3 :=
  if i = 0 then 0 else d • basisVec 1

theorem pairCenter_dist {d : ℝ} (hd : 0 < d) (i j : Fin 2) :
    ‖pairCenter d j - pairCenter d i‖ = if i = j then 0 else d := by
  fin_cases i <;> fin_cases j <;>
    simp [pairCenter, basisVec, norm_smul, abs_of_pos hd]

theorem side_pos {d : ℝ} (hd : 4 ≤ d) : 0 < 4 * d ^ 2 := by
  have : 0 < d := by linarith
  positivity

def pairCell (d : ℝ) (hd : 4 ≤ d) : SphereCell 2 where
  b := slipBasis (4 * d ^ 2) (side_pos hd)
  c := pairCenter d
  a := fun _ => 1
  a_pos := fun _ => by norm_num
  disjoint := by
    intro i j m h
    have hd' : 0 < d := by linarith
    by_cases hm : m = 0
    · subst m
      have hij : i ≠ j := h.resolve_right (by simp)
      simp [latticeVec, pairCenter_dist hd' i j, hij]
      <;> linarith
    · let b := slipBasis (4 * d ^ 2) (side_pos hd)
      have hl : 4 * d ^ 2 ≤ ‖latticeVec b m‖ :=
        cube_lattice_lower _ _ m hm
      have hc : ‖pairCenter d j - pairCenter d i‖ ≤ d := by
        rw [pairCenter_dist hd']
        split_ifs <;> linarith
      have ht := norm_sub_le
        (pairCenter d j + latticeVec b m - pairCenter d i)
        (pairCenter d j - pairCenter d i)
      rw [show pairCenter d j + latticeVec b m - pairCenter d i -
        (pairCenter d j - pairCenter d i) = latticeVec b m by abel] at ht
      change (1 : ℝ) + 1 <
        ‖pairCenter d j + latticeVec b m - pairCenter d i‖
      nlinarith [sq_nonneg (d - 4)]

theorem pairCell_volume (d : ℝ) (hd : 4 ≤ d) :
    (pairCell d hd).V = 64 * d ^ 6 := by
  change vol (cell (slipBasis (4 * d ^ 2) (side_pos hd))) = _
  rw [cube_volume]
  ring

theorem pairCell_distance (d : ℝ) (hd : 4 ≤ d) :
    ‖(pairCell d hd).c 1 - (pairCell d hd).c 0‖ = d := by
  change ‖pairCenter d 1 - pairCenter d 0‖ = d
  rw [pairCenter_dist (by linarith : 0 < d)]
  simp

def shear : M3 :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 0]

theorem shear_strain : IsStrainRate shear := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · norm_num [Matrix.trace, Fin.sum_univ_three, shear]
  · norm_num [frob, Fin.sum_univ_three, shear]

theorem shear_frob : frob shear shear = 2 := by
  norm_num [frob, Fin.sum_univ_three, shear]

theorem shear_quad (x : E3) :
    ⟪mulV shear x, x⟫ = 2 * x 0 * x 1 := by
  simp [PiLp.inner_apply, Real.inner_apply, mulV, shear, Fin.sum_univ_three]
  <;> ring

def radialTrace (E : M3) (ν : E3) : E3 :=
  -⟪mulV E ν, ν⟫ • ν

def tangentTrace (E : M3) (ν : E3) : E3 :=
  mulV E ν + radialTrace E ν

theorem tangentTrace_normal (E : M3) (ν : Dir3) :
    ⟪tangentTrace E (ν : E3), (ν : E3)⟫ = 0 := by
  have hn : ‖(ν : E3)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using ν.property
  unfold tangentTrace radialTrace
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

theorem trial_slipVel {S : SphereCell 2} (ha : ∀ i, S.a i = 1)
    (E : M3) (i : Fin 2) (ν : E3) :
    S.slipVel E (fun _ => radialTrace E) (fun l => mulV E (S.c l))
      (fun _ => 0) i ν = tangentTrace E ν := by
  unfold SphereCell.slipVel tangentTrace
  rw [ha i, one_smul, mulV_add_vec, cross3_zero_left]
  abel

theorem trial_admissible {S : SphereCell 2} (ha : ∀ i, S.a i = 1)
    {d : ℝ} (hd : 0 < d) {E : M3} {u : E3 → E3} {G : E3 → M3}
    (hf : S.IsFluidField u G (fun _ => radialTrace E))
    (hdiv : ∀ᵐ x ∂(volume.restrict S.fluid), (G x).trace = 0)
    (hmean : ∀ i, ∫ x in S.fluid, u x i = 0) :
    S.IsSlipField (fun _ => d ^ 5) E u G (fun _ => radialTrace E)
      (fun i => mulV E (S.c i)) (fun _ => 0) := by
  refine ⟨hf, hdiv, hmean, ?_, ?_⟩
  · intro i
    filter_upwards with ν
    rw [trial_slipVel ha]
    exact tangentTrace_normal E ν
  · intro i hi
    exact False.elim ((pow_ne_zero 5 hd.ne') hi)

def surfaceCost (E : M3) : ℝ :=
  2 * unitInt fun ν => ⟪tangentTrace E ν, tangentTrace E ν⟫

theorem trial_surface_cost {S : SphereCell 2}
    (ha : ∀ i, S.a i = 1) {d : ℝ} (hd : 0 < d) (E : M3) :
    S.slipForm 1 (fun _ => d ^ 5)
      (S.slipVel E (fun _ => radialTrace E) (fun i => mulV E (S.c i)) (fun _ => 0))
      (S.slipVel E (fun _ => radialTrace E) (fun i => mulV E (S.c i)) (fun _ => 0)) =
    surfaceCost E / d ^ 5 := by
  have hv : S.slipVel E (fun _ => radialTrace E)
      (fun i => mulV E (S.c i)) (fun _ => 0) =
      fun _ => tangentTrace E := by
    funext i ν
    exact trial_slipVel ha E i ν
  rw [hv]
  simp only [SphereCell.slipForm, if_neg (pow_ne_zero 5 hd.ne'), ha, one_pow,
    one_mul, Fin.sum_univ_two, surfaceCost]
  ring

def particleEnergy (E : M3) : ℝ :=
  2 * frob E E * (8 / 3 * Real.pi)

theorem particleEnergy_pos {E : M3} (hE : IsStrainRate E) :
    0 < particleEnergy E := by
  unfold particleEnergy
  have := hE.ne_zero
  have := Real.pi_pos
  positivity

theorem particleEnergy_shear :
    particleEnergy shear = 32 / 3 * Real.pi := by
  rw [particleEnergy, shear_frob]
  ring

theorem particleEnergy_eq {S : SphereCell 2}
    (ha : ∀ i, S.a i = 1) (E : M3) :
    2 * frob E E * S.V * S.phi = particleEnergy E := by
  have hV := S.V_pos.ne'
  unfold SphereCell.phi particleEnergy
  simp only [ha, one_pow, mul_one, Fin.sum_univ_two]
  field_simp
  <;> ring

theorem surface_cost_small {A K d : ℝ}
    (hA : 0 < A) (hd : 4 ≤ d) (hK : K / A ≤ d) :
    K / d ^ 5 ≤ A * (1 / d ^ 3) / 2 := by
  have hd' : 0 < d := by linarith
  have hk := (div_le_iff₀ hA).mp hK
  have htwo : 2 * d ≤ d ^ 2 := by nlinarith
  have haux : 2 * K ≤ A * d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htwo hA.le]
  calc
    K / d ^ 5 ≤ (A * d ^ 2 / 2) / d ^ 5 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ = A * (1 / d ^ 3) / 2 := by
      field_simp
      <;> ring

theorem unitInt_add {f g : E3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    unitInt (fun x => f x + g x) = unitInt f + unitInt g := by
  have hi : Integrable (fun ν : Dir3 => f (ν : E3)) surf3 :=
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun ν : Dir3 => g (ν : E3)) surf3 :=
    (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_add hi hj

theorem unitInt_sub {f g : E3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    unitInt (fun x => f x - g x) = unitInt f - unitInt g := by
  have hi : Integrable (fun ν : Dir3 => f (ν : E3)) surf3 :=
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun ν : Dir3 => g (ν : E3)) surf3 :=
    (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_sub hi hj

theorem unitInt_mul (a : ℝ) (f : E3 → ℝ) :
    unitInt (fun x => a * f x) = a * unitInt f := by
  unfold unitInt
  rw [integral_const_mul]

theorem planar_moment_four (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    unitInt (fun x => (a * x 0 + b * x 1) ^ 4) = 4 * Real.pi / 5 := by
  let n : E3 := WithLp.toLp 2 ![a, b, 0]
  have hn₂ : ⟪n, n⟫ = 1 := by
    have h0 : n 0 = a := rfl
    have h1 : n 1 = b := rfl
    have h2 : n 2 = 0 := rfl
    simp only [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, h2, Real.inner_apply]
    linarith
  have hn : ‖n‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hn₂
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg n) two_ne_zero).mp hn₂
  have he (x : E3) : ⟪x, n⟫ = a * x 0 + b * x 1 := by
    simp [n, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]
    <;> ring
  have hm := height_moment n hn 4
  simp only [he] at hm
  change (∫ ν : Direction, (a * (ν : E3) 0 + b * (ν : E3) 1) ^ 4
    ∂dirMeasure) = _
  rw [hm, integral_pow]
  norm_num
  <;> ring

theorem sphere_x_square :
    unitInt (fun x => x 0 ^ 2) = 4 * Real.pi / 3 := by
  have hn : ‖basisVec 0‖ = 1 := by simp [basisVec]
  have he (x : E3) : ⟪x, basisVec 0⟫ = x 0 := by
    simp [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, basisVec_coord]
  have hm := height_moment (basisVec 0) hn 2
  simp only [he] at hm
  change (∫ ν : Direction, (ν : E3) 0 ^ 2 ∂dirMeasure) = _
  rw [hm, integral_pow]
  norm_num
  <;> ring

theorem sphere_xy_square :
    unitInt (fun x => x 0 ^ 2 * x 1 ^ 2) = 4 * Real.pi / 15 := by
  let p : E3 → ℝ := fun x => (3 / 5 * x 0 + 4 / 5 * x 1) ^ 4
  let q : E3 → ℝ := fun x => (3 / 5 * x 0 + (-4 / 5) * x 1) ^ 4
  let f : E3 → ℝ := fun x => x 0 ^ 4
  let g : E3 → ℝ := fun x => x 1 ^ 4
  let h : E3 → ℝ := fun x => x 0 ^ 2 * x 1 ^ 2
  have hp : unitInt p = 4 * Real.pi / 5 :=
    planar_moment_four (3 / 5) (4 / 5) (by norm_num)
  have hq : unitInt q = 4 * Real.pi / 5 :=
    planar_moment_four (3 / 5) (-4 / 5) (by norm_num)
  have hf : unitInt f = 4 * Real.pi / 5 := by
    simpa [f] using planar_moment_four 1 0 (by norm_num)
  have hg : unitInt g = 4 * Real.pi / 5 := by
    simpa [g] using planar_moment_four 0 1 (by norm_num)
  have hcp : Continuous p := by unfold p; fun_prop
  have hcq : Continuous q := by unfold q; fun_prop
  have hcf : Continuous f := by unfold f; fun_prop
  have hcg : Continuous g := by unfold g; fun_prop
  have hch : Continuous h := by unfold h; fun_prop
  have he : (fun x => p x + q x) =
      fun x => ((162 / 625) * f x + (512 / 625) * g x) +
        (1728 / 625) * h x := by
    funext x
    dsimp [p, q, f, g, h]
    ring
  have hi := congrArg unitInt he
  rw [unitInt_add hcp hcq,
    unitInt_add (f := fun x => (162 / 625) * f x + (512 / 625) * g x) (g := fun x => (1728 / 625) * h x)
      ((continuous_const.mul hcf).add (continuous_const.mul hcg)) (continuous_const.mul hch),
    unitInt_add (f := fun x => (162 / 625) * f x) (g := fun x => (512 / 625) * g x)
      (continuous_const.mul hcf) (continuous_const.mul hcg),
    unitInt_mul, unitInt_mul, unitInt_mul, hp, hq, hf, hg] at hi
  change unitInt h = _
  linarith

theorem radial_moment_01 :
    unitInt (fun ν => radialTrace shear ν 0 * ν 1) =
      -(8 * Real.pi / 15) := by
  have he : (fun ν => radialTrace shear ν 0 * ν 1) =
      fun ν : E3 => (-2 : ℝ) * (ν 0 ^ 2 * ν 1 ^ 2) := by
    funext ν
    simp only [radialTrace, shear_quad, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he, unitInt_mul, sphere_xy_square]
  ring

theorem radial_moment_10 :
    unitInt (fun ν => radialTrace shear ν 1 * ν 0) =
      -(8 * Real.pi / 15) := by
  have he : (fun ν => radialTrace shear ν 1 * ν 0) =
      fun ν : E3 => (-2 : ℝ) * (ν 0 ^ 2 * ν 1 ^ 2) := by
    funext ν
    simp only [radialTrace, shear_quad, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he, unitInt_mul, sphere_xy_square]
  ring

theorem shear_pairing (A : M3) :
    2 * (1 : ℝ) * frob (symPart shear) (symPart A) =
      2 * (A 0 1 + A 1 0) := by
  have s00 : shear 0 0 = 0 := rfl
  have s01 : shear 0 1 = 1 := rfl
  have s02 : shear 0 2 = 0 := rfl
  have s10 : shear 1 0 = 1 := rfl
  have s11 : shear 1 1 = 0 := rfl
  have s12 : shear 1 2 = 0 := rfl
  have s20 : shear 2 0 = 0 := rfl
  have s21 : shear 2 1 = 0 := rfl
  have s22 : shear 2 2 = 0 := rfl
  simp only [symPart, frob, Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, s00, s01, s02, s10, s11, s12, s20, s21, s22]
  ring

theorem affine_pairing {S : SphereCell 2} (ha : ∀ i, S.a i = 1)
    {u : E3 → E3} {G : E3 → M3}
    (h : S.SmoothExtension u G (fun _ => radialTrace shear)) :
    dissipB 1 S.fluid (fun _ => shear) G =
      particleEnergy shear * (2 / 5) := by
  have h₀ := h.fluid_gradient 0 1
  have h₁ := h.fluid_gradient 1 0
  simp only [ha, one_pow, one_mul, Fin.sum_univ_two, radial_moment_01] at h₀
  simp only [ha, one_pow, one_mul, Fin.sum_univ_two, radial_moment_10] at h₁
  letI := SphereCell.finite_fluid_measure S
  have hf := h.fluidField
  have hi := (hf.l2_G 0 1).integrable (by norm_num)
  have hj := (hf.l2_G 1 0).integrable (by norm_num)
  unfold dissipB
  simp only [shear_pairing]
  rw [integral_const_mul, integral_add hi hj, h₀, h₁, particleEnergy_shear]
  ring

theorem lattice_neg (b : Module.Basis (Fin 3) ℝ E3)
    (m : Fin 3 → ℤ) : latticeVec b (-m) = -latticeVec b m := by
  simp [latticeVec, Finset.sum_neg_distrib]


theorem pair_fluid_reflect (d : ℝ) (hd : 4 ≤ d)
    (x : E3) (hx : x ∈ (pairCell d hd).solidᶜ) :
    pairCenter d 1 - x ∈ (pairCell d hd).solidᶜ := by
  let S := pairCell d hd
  let a := pairCenter d 1
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  have hc : ∃ j : Fin 2, S.c j = a - S.c i := by
    change ∃ j : Fin 2, pairCenter d j = pairCenter d 1 - pairCenter d i
    fin_cases i
    · exact ⟨1, by simp [pairCenter]⟩
    · exact ⟨0, by simp [pairCenter]⟩
  obtain ⟨j, hj⟩ := hc
  apply hx
  refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨-m, ?_⟩⟩
  change a - x ∈ Metric.closedBall (S.c i + latticeVec S.b m) 1 at hm
  change x ∈ Metric.closedBall (S.c j + latticeVec S.b (-m)) 1
  rw [Metric.mem_closedBall, dist_eq_norm] at hm ⊢
  rw [hj, lattice_neg, show x - (a - S.c i + -latticeVec S.b m) =
    - (a - x - (S.c i + latticeVec S.b m)) by abel, norm_neg]
  exact hm

-- Split the cell into pieces preserved by the translated reflection.
theorem periodic_odd_integral {N : ℕ} (S : SphereCell N)
    (a : E3) (ha : ∀ x ∈ S.solidᶜ, a - x ∈ S.solidᶜ)
    (f : E3 → ℝ) (hp : IsPer S.b f)
    (ho : ∀ x, f (a - x) = -f x)
    (hi : IntegrableOn f S.fluid volume) :
    ∫ x in S.fluid, f x = 0 := by
  classical
  let R (m : Fin 3 → ℤ) (x : E3) := a - x + -latticeVec S.b m
  let U (m : Fin 3 → ℤ) := S.fluid ∩ R m ⁻¹' S.fluid
  have hr (m : Fin 3 → ℤ) : Continuous (R m) := by
    unfold R
    fun_prop
  have hm (m : Fin 3 → ℤ) : MeasurableSet (U m) :=
    S.measurableSet_fluid.inter
      (S.measurableSet_fluid.preimage (hr m).measurable)
  have hinv (m : Fin 3 → ℤ) (x : E3) : R m (R m x) = x := by
    unfold R
    abel
  have hcoord (x : E3) (m : Fin 3 → ℤ) :
      R m x ∈ cell S.b ↔ ∀ i, ⌊S.b.repr (a - x) i⌋ = m i := by
    change (∀ i, S.b.repr (a - x + -latticeVec S.b m) i ∈
      Ico (0 : ℝ) 1) ↔ _
    apply forall_congr'
    intro i
    rw [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply,
      lattice_coord, mem_Ico, Int.floor_eq_iff]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hcover : (⋃ m, U m) = S.fluid := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
      exact hm'.1
    · intro hx
      let m : Fin 3 → ℤ := fun i => ⌊S.b.repr (a - x) i⌋
      refine mem_iUnion.mpr ⟨m, hx, ?_⟩
      change R m x ∈ S.fluid
      exact ⟨(hcoord x m).mpr (fun _ => rfl),
        SphereCell.fluid_translate S _ (ha x hx.2) m⟩
  have hdisj : Pairwise (fun m n => Disjoint (U m) (U n)) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : R m x ∈ S.fluid := hx.2
    have hy' : R n x ∈ S.fluid := hy.2
    apply hmn
    funext i
    exact ((hcoord x m).mp hx'.1 i).symm.trans
      ((hcoord x n).mp hy'.1 i)
  have hz (m : Fin 3 → ℤ) : ∫ x in U m, f x = 0 := by
    let e : E3 ≃ᵐ E3 :=
      { toFun := R m
        invFun := R m
        left_inv := hinv m
        right_inv := hinv m
        measurable_toFun := (hr m).measurable
        measurable_invFun := (hr m).measurable }
    have hneg : MeasurePreserving (fun x : E3 => -x) volume volume := by
      first
      | exact measurePreserving_neg _
      | exact measurePreserving_neg
      | exact ⟨measurable_neg, by simp⟩
    have hmp : MeasurePreserving e volume volume := by
      change MeasurePreserving (R m) volume volume
      simp only [R, sub_eq_add_neg]
      exact (measurePreserving_add_right (volume : Measure E3)
        (-latticeVec S.b m)).comp
          ((measurePreserving_add_left (volume : Measure E3) a).comp hneg)
    have he (x : E3) : f (R m x) = -f x := by
      have h := hp m (R m x)
      rw [show R m x + latticeVec S.b m = a - x by
        unfold R
        abel] at h
      exact h.symm.trans (ho x)
    have hu (x : E3) : R m x ∈ U m ↔ x ∈ U m := by
      change (R m x ∈ S.fluid ∧ R m (R m x) ∈ S.fluid) ↔
        (x ∈ S.fluid ∧ R m x ∈ S.fluid)
      rw [hinv, and_comm]
    have hf : (fun x => (U m).indicator f (R m x)) =
        fun x => -((U m).indicator f x) := by
      funext x
      by_cases hx : x ∈ U m
      · rw [indicator_of_mem ((hu x).mpr hx), indicator_of_mem hx, he]
      · rw [indicator_of_notMem (mt (hu x).mp hx),
          indicator_of_notMem hx, neg_zero]
    have ht : (∫ x, (U m).indicator f (R m x)) =
        ∫ x, (U m).indicator f x :=
      hmp.integral_comp e.measurableEmbedding _
    rw [hf, integral_neg] at ht
    rw [← integral_indicator (hm m)]
    linarith only [ht]
  have hi' : IntegrableOn f (⋃ m, U m) volume := by
    rw [hcover]
    exact hi
  rw [← hcover, integral_iUnion hm hdisj hi']
  simp [hz]

end SuspensionViscosity
