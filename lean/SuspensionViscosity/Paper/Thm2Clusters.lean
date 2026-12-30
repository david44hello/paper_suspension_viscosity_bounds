-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.Fields
public import SuspensionViscosity.Proofs.BallGauss
public import SuspensionViscosity.Proofs.Cutoff
/-!
# Theorem 2 (iv): separated clusters of spheres
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
namespace SphereCell
end SphereCell
abbrev LatticeIndex := Fin 3 → ℤ
private def jacobian (u : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => fderiv ℝ u x (basisVec j) i
private def strainSq (E A : M3) : ℝ :=
  frob (symPart (E + A)) (symPart (E + A))
private lemma latticeVec_add' (b : Module.Basis (Fin 3) ℝ E3)
    (m n : LatticeIndex) :
    latticeVec b (m + n) = latticeVec b m + latticeVec b n := by
  simp [latticeVec, add_smul, Finset.sum_add_distrib]
private lemma latticeVec_sub' (b : Module.Basis (Fin 3) ℝ E3)
    (m n : LatticeIndex) :
    latticeVec b (m - n) = latticeVec b m - latticeVec b n := by
  simp [latticeVec, sub_smul, Finset.sum_sub_distrib]
private lemma latticeVec_zero' (b : Module.Basis (Fin 3) ℝ E3) :
    latticeVec b 0 = 0 := by
  simp [latticeVec]
private lemma mulV_add' (A : M3) (x y : E3) :
    mulV A (x + y) = mulV A x + mulV A y := by
  ext i
  simp [mulV, mul_add, Finset.sum_add_distrib]
private lemma mulV_zero' (x : E3) : mulV 0 x = 0 := by
  ext i
  simp [mulV]
private lemma cross3_zero' (x : E3) : cross3 0 x = 0 := by
  ext i
  fin_cases i <;> simp [cross3]
private lemma cross3_sub' (x y z : E3) :
    cross3 (x - y) z = cross3 x z - cross3 y z := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
private lemma symPart_of_symm {E : M3} (hE : IsStrainRate E) :
    symPart E = E := by
  rw [symPart, hE.symm, ← two_smul ℝ E, smul_smul]
  norm_num
private lemma dist_translate' (x y z : E3) :
    dist (x + z) (y + z) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel
private lemma dist_shift' (b : Module.Basis (Fin 3) ℝ E3)
    (x y : E3) (m n : LatticeIndex) :
    dist (x + latticeVec b m) (y + latticeVec b n) =
      ‖x - (y + latticeVec b (n - m))‖ := by
  rw [dist_eq_norm, latticeVec_sub']
  congr 1
  abel
private lemma dist_chain' (x y a b : E3) :
    dist x y ≤ dist x a + dist a b + dist y b := by
  have h₁ := dist_triangle x a b
  have h₂ := dist_triangle x b y
  rw [dist_comm b y] at h₂
  linarith
private lemma jacobian_translate {u : E3 → E3} (hu : ContDiff ℝ 1 u)
    (a x : E3) :
    jacobian (fun y => u (y - a)) x = jacobian u (x - a) := by
  have h₁ : HasFDerivAt (fun y : E3 => y - a) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have h₂ := (hu.differentiable (by simp) (x - a)).hasFDerivAt.comp x h₁
  have h₃ : fderiv ℝ (fun y => u (y - a)) x =
      (fderiv ℝ u (x - a)).comp (ContinuousLinearMap.id ℝ E3) :=
    h₂.fderiv
  unfold jacobian
  rw [h₃]
  rfl
private lemma jacobian_sub_const {u : E3 → E3} (hu : ContDiff ℝ 1 u)
    (a x : E3) :
    jacobian (fun y => u y - a) x = jacobian u x := by
  have h := ((hu.differentiable (by simp) x).hasFDerivAt.sub_const a).fderiv
  unfold jacobian
  rw [h]
private lemma jacobian_congr {u v : E3 → E3} {x : E3}
    (h : u =ᶠ[𝓝 x] v) : jacobian u x = jacobian v x := by
  unfold jacobian
  rw [h.fderiv_eq]
private lemma jacobian_zero (x : E3) :
    jacobian (fun _ => 0) x = 0 := by
  ext i j
  simp [jacobian]
private lemma jacobian_periodic {b : Module.Basis (Fin 3) ℝ E3}
    {u : E3 → E3} (hu : ContDiff ℝ 1 u) (hp : IsPer b u) :
    IsPer b (jacobian u) := by
  intro m x
  have he : (fun y => u (y - -latticeVec b m)) = u := by
    funext y
    simpa only [sub_neg_eq_add] using hp m y
  have h := jacobian_translate hu (-latticeVec b m) x
  rw [he, sub_neg_eq_add] at h
  exact h.symm
private lemma jacobian_continuous {u : E3 → E3} (hu : ContDiff ℝ 1 u)
    (i j : Fin 3) : Continuous (fun x => jacobian u x i j) := by
  have h : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  simp only [jacobian, Matrix.of_apply]
  fun_prop
private lemma memLp_sphere_of_continuous {f : E3 → ℝ} (hf : Continuous f) :
    MemLp (fun nu : Metric.sphere (0 : E3) 1 => f (nu : E3)) 2
      ((volume : Measure E3).toSphere) := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_sphere (0 : E3) 1).image hf).isBounded.exists_norm_le
  refine MemLp.of_bound (hf.comp continuous_subtype_val).aestronglyMeasurable C ?_
  exact Eventually.of_forall fun nu => hC _ ⟨nu, nu.property, rfl⟩
private lemma repr_latticeVec (b : Module.Basis (Fin 3) ℝ E3)
    (m : LatticeIndex) (i : Fin 3) :
    b.repr (latticeVec b m) i = (m i : ℝ) := by
  change b.equivFun (latticeVec b m) i = _
  rw [latticeVec, map_sum, Finset.sum_apply]
  simp [Finsupp.single_apply]
private lemma cell_cover (b : Module.Basis (Fin 3) ℝ E3) :
    ∃ K : Set E3, IsCompact K ∧ cell b ⊆ K ∧
      ∀ x : E3, ∃ m : LatticeIndex, x - latticeVec b m ∈ cell b := by
  let F : (Fin 3 → ℝ) → E3 := fun t => ∑ i, t i • b i
  have hF : Continuous F := by
    unfold F
    fun_prop
  refine ⟨F '' Icc 0 1, isCompact_Icc.image hF, ?_, ?_⟩
  · intro x hx
    have hx' : ∀ i, b.repr x i ∈ Ico (0 : ℝ) 1 := hx
    refine ⟨fun i => b.repr x i, ⟨fun i => (hx' i).1, fun i => (hx' i).2.le⟩, ?_⟩
    exact b.sum_repr x
  · intro x
    let m : LatticeIndex := fun i => ⌊b.repr x i⌋
    refine ⟨m, ?_⟩
    change ∀ i, b.repr (x - latticeVec b m) i ∈ Ico (0 : ℝ) 1
    intro i
    rw [map_sub, Finsupp.sub_apply, repr_latticeVec]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),
      sub_lt_iff_lt_add.mpr (by
        rw [add_comm]
        exact Int.lt_floor_add_one _)⟩
private lemma finite_shift_window (b : Module.Basis (Fin 3) ℝ E3)
    {K H : Set E3} (hK : IsCompact K) (hH : IsCompact H) :
    ∃ t : Finset LatticeIndex, ∀ (m : LatticeIndex) (x y : E3),
      x ∈ K → y ∈ H → x - y = latticeVec b m → m ∈ t := by
  classical
  let L : E3 →ₗ[ℝ] (Fin 3 → ℝ) := b.equivFun.toLinearMap
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hcont : Continuous (fun p : E3 × E3 => L (p.1 - p.2)) :=
    hL.comp (continuous_fst.sub continuous_snd)
  obtain ⟨R, hR⟩ :=
    ((hK.prod hH).image hcont).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt R
  let lo : LatticeIndex := fun _ => -(n : ℤ)
  let hi : LatticeIndex := fun _ => n
  refine ⟨(Set.finite_Icc lo hi).toFinset, ?_⟩
  intro m x y hx hy he
  have hxy : ‖L (x - y)‖ ≤ R := hR _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  rw [he] at hxy
  have hb (i : Fin 3) : |(m i : ℝ)| ≤ (n : ℝ) := by
    have h := norm_le_pi_norm (L (latticeVec b m)) i
    change ‖b.repr (latticeVec b m) i‖ ≤ ‖L (latticeVec b m)‖ at h
    rw [repr_latticeVec, Real.norm_eq_abs] at h
    exact h.trans (hxy.trans hn.le)
  rw [Set.Finite.mem_toFinset]
  constructor
  · intro i
    change -(n : ℤ) ≤ m i
    exact_mod_cast (abs_le.mp (hb i)).1
  · intro i
    change m i ≤ (n : ℤ)
    exact_mod_cast (abs_le.mp (hb i)).2
private lemma continuous_memLp_cell (b : Module.Basis (Fin 3) ℝ E3)
    {f : E3 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (cell b)) := by
  obtain ⟨K, hK, hsub, _⟩ := cell_cover b
  obtain ⟨C, hC⟩ := (hK.image hf).isBounded.exists_norm_le
  letI : IsFiniteMeasure (volume.restrict (cell b)) :=
    ⟨by simpa using (volume_cell_lt_top (b := b))⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_cell (b := b))] with x hx
  exact hC _ ⟨x, hsub hx, rfl⟩
theorem periodic_integrableOn_compact (b : Module.Basis (Fin 3) ℝ E3)
    {f : E3 → ℝ} (hp : IsPer b f)
    (hf : MemLp f 2 (volume.restrict (cell b)))
    {K : Set E3} (hK : IsCompact K) :
    IntegrableOn f K volume := by
  classical
  obtain ⟨H, hH, hcell, hcover⟩ := cell_cover b
  obtain ⟨t, ht⟩ := finite_shift_window b hK hH
  let A : LatticeIndex → Set E3 :=
    fun m => (fun x => x + -latticeVec b m) ⁻¹' cell b
  letI : IsFiniteMeasure (volume.restrict (cell b)) :=
    ⟨by simpa using (volume_cell_lt_top (b := b))⟩
  have hbase : IntegrableOn f (cell b) volume :=
    hf.integrable (by norm_num)
  have hind : Integrable ((cell b).indicator f) volume :=
    (integrable_indicator_iff measurableSet_cell).mpr hbase
  have hA (m : LatticeIndex) : IntegrableOn f (A m) volume := by
    have hmeas : MeasurableSet (A m) :=
      measurableSet_cell.preimage (continuous_id.add continuous_const).measurable
    rw [← integrable_indicator_iff hmeas]
    have htr := (memLp_one_iff_integrable.mpr hind).comp_measurePreserving
      (measurePreserving_add_right (volume : Measure E3) (-latticeVec b m))
    have he : (A m).indicator f =
        (cell b).indicator f ∘ (fun x => x + -latticeVec b m) := by
      funext x
      have hfx : f (x + -latticeVec b m) = f x := by
        have h := hp m (x + -latticeVec b m)
        rw [add_assoc, neg_add_cancel, add_zero] at h
        exact h.symm
      by_cases hx : x ∈ A m
      · have hx' : x + -latticeVec b m ∈ cell b := hx
        simp only [indicator_of_mem hx, Function.comp_apply, indicator_of_mem hx', hfx]
      · have hx' : x + -latticeVec b m ∉ cell b := hx
        simp only [indicator_of_notMem hx, Function.comp_apply, indicator_of_notMem hx']
    rw [he]
    exact memLp_one_iff_integrable.mp htr
  have hu (s : Finset LatticeIndex) :
      IntegrableOn f (⋃ m ∈ s, A m) volume := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      apply ((hA a).union ih).mono_set
      intro x hx
      simp only [mem_iUnion, Finset.mem_insert, mem_union] at hx ⊢
      obtain ⟨m, hm, hx⟩ := hx
      rcases hm with rfl | hm
      · exact Or.inl hx
      · exact Or.inr ⟨m, hm, hx⟩
  apply (hu t).mono_set
  intro x hx
  obtain ⟨m, hm⟩ := hcover x
  have hmt : m ∈ t := ht m x (x - latticeVec b m) hx (hcell hm) (by abel)
  exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmt, by
    change x + -latticeVec b m ∈ cell b
    simpa only [sub_eq_add_neg] using hm⟩⟩
theorem periodic_mul_integrable (b : Module.Basis (Fin 3) ℝ E3)
    {f g : E3 → ℝ} (hp : IsPer b f)
    (hf : MemLp f 2 (volume.restrict (cell b)))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => f x * g x) volume := by
  have hK : IsCompact (tsupport g) := hc
  have hi := periodic_integrableOn_compact b hp hf hK
  have hi' : Integrable ((tsupport g).indicator f) volume :=
    (integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr hi
  obtain ⟨C, hC⟩ := (hK.image hg).isBounded.exists_norm_le
  have he : (fun x => f x * g x) =
      fun x => (tsupport g).indicator f x * g x := by
    funext x
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx]
    · have hz : g x = 0 := by
        by_contra h
        exact hx (subset_closure h)
      simp [hz]
  rw [he]
  apply (hi'.norm.mul_const C).mono'
    (hi'.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖(tsupport g).indicator f x * g x‖ ≤ ‖(tsupport g).indicator f x‖ * C
  rw [norm_mul]
  by_cases hx : x ∈ tsupport g
  · exact mul_le_mul_of_nonneg_left (hC _ ⟨x, hx, rfl⟩) (norm_nonneg _)
  · simp [indicator_of_notMem hx]
theorem test_deriv_compact {φ : E3 → ℝ} (hc : HasCompactSupport φ)
    (j : Fin 3) :
    HasCompactSupport (fun x => fderiv ℝ φ x (basisVec j)) := by
  have hK : IsCompact (tsupport φ) := hc
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra h
  have he : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with y hy
    change φ y = 0
    by_contra hne
    exact hy (subset_closure hne)
  apply hx
  simp [he.fderiv_eq]
namespace SphereCell
variable {N : ℕ} (S : SphereCell N)
private lemma finite_fluid :
    IsFiniteMeasure (volume.restrict S.fluid) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (show S.fluid ⊆ cell S.b from diff_subset))
    volume_cell_lt_top
private lemma fluid_volume_le :
    volume.real S.fluid ≤ S.V := by
  exact ENNReal.toReal_mono volume_cell_lt_top.ne
    (measure_mono (show S.fluid ⊆ cell S.b from diff_subset))
private lemma fluid_volume_pos :
    0 < volume.real S.fluid := by
  change 0 < vol S.fluid
  rw [S.vol_fluid]
  exact mul_pos S.V_pos (sub_pos.mpr S.phi_lt_one)
private def greenIntegrand (u : E3 → E3) (G : E3 → M3)
    (φ : E3 → ℝ) (k j : Fin 3) (x : E3) : ℝ :=
  u x k * fderiv ℝ φ x (basisVec j) + G x k j * φ x
private def greenTerm (tr : Fin N → E3 → E3) (φ : E3 → ℝ)
    (k j : Fin 3) (i : Fin N) (m : LatticeIndex) : ℝ :=
  S.a i ^ 2 * unitInt fun nu =>
    φ (S.c i + latticeVec S.b m + S.a i • nu) * nu j * tr i nu k
private lemma fluid_periodic_mul_integrable
    {f g : E3 → ℝ} (hp : IsPer S.b f)
    (hf : MemLp f 2 (volume.restrict S.fluid))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    IntegrableOn (fun x => f x * g x) S.solidᶜ volume := by
  classical
  let F := S.solidᶜ.indicator f
  have hsolid (m : LatticeIndex) (x : E3) :
      x + latticeVec S.b m ∈ S.solid ↔ x ∈ S.solid := by
    simp only [solid, mem_iUnion, Metric.mem_closedBall]
    constructor
    · rintro ⟨i, n, hn⟩
      refine ⟨i, n - m, ?_⟩
      rw [dist_shift', ← dist_eq_norm] at hn
      exact hn
    · rintro ⟨i, n, hn⟩
      refine ⟨i, n + m, ?_⟩
      rw [latticeVec_add', ← add_assoc, dist_translate']
      exact hn
  have hpF : IsPer S.b F := by
    intro m x
    by_cases hx : x ∈ S.solid
    · have hx' := (hsolid m x).mpr hx
      simp [F, hx, hx']
    · have hx' : x + latticeVec S.b m ∉ S.solid :=
        fun h => hx ((hsolid m x).mp h)
      simp [F, hx, hx', hp m x]
  have hF : MemLp F 2 (volume.restrict (cell S.b)) := by
    apply (memLp_indicator_iff_restrict
      S.measurableSet_solid.compl.nullMeasurableSet).mpr
    rw [Measure.restrict_restrict S.measurableSet_solid.compl, inter_comm]
    exact hf
  have hi := periodic_mul_integrable S.b hpF hF hg hc
  apply hi.integrableOn.congr
  filter_upwards [ae_restrict_mem S.measurableSet_solid.compl] with x hx
  simp [F, hx]
private lemma greenIntegrand_integrable
    {u : E3 → E3} {G : E3 → M3} {tr : Fin N → E3 → E3}
    (h : S.IsFluidField u G tr) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (k j : Fin 3) :
    IntegrableOn (greenIntegrand u G φ k j) S.solidᶜ volume := by
  have hd : Continuous (fun x => fderiv ℝ φ x (basisVec j)) := by
    have h' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    fun_prop
  have hu : IsPer S.b (fun x => u x k) := by
    intro m x
    exact congrArg (fun z : E3 => z k) (h.per_u m x)
  have hG : IsPer S.b (fun x => G x k j) := by
    intro m x
    exact congrArg (fun A : M3 => A k j) (h.per_G m x)
  exact (S.fluid_periodic_mul_integrable hu (h.l2_u k) hd
    (test_deriv_compact hc j)).add
      (S.fluid_periodic_mul_integrable hG (h.l2_G k j) hφ.continuous hc)
private lemma greenTerm_finite {φ : E3 → ℝ} (hc : HasCompactSupport φ)
    (k j : Fin 3) (i : Fin N) :
    ∃ t : Finset LatticeIndex, ∀ tr : Fin N → E3 → E3,
      (∑' m, S.greenTerm tr φ k j i m) = ∑ m ∈ t, S.greenTerm tr φ k j i m := by
  classical
  have hK : IsCompact (tsupport φ) := hc
  obtain ⟨t, ht⟩ := finite_shift_window S.b hK
    (isCompact_closedBall (S.c i) (S.a i))
  refine ⟨t, fun tr => tsum_eq_sum (s := t) ?_⟩
  intro m hm
  unfold greenTerm unitInt
  have hz (nu : Metric.sphere (0 : E3) 1) :
      φ (S.c i + latticeVec S.b m + S.a i • (nu : E3)) = 0 := by
    by_contra hne
    apply hm
    apply ht m (S.c i + latticeVec S.b m + S.a i • (nu : E3))
      (S.c i + S.a i • (nu : E3)) (subset_closure hne)
    · have hnu : ‖(nu : E3)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using nu.property
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, hnu, mul_one, Real.norm_eq_abs, abs_of_pos (S.a_pos i)]
    · abel
  simp [hz]
private lemma greenTerm_sub
    {u v : E3 → E3} {G H : E3 → M3} {tr tr' : Fin N → E3 → E3}
    (hu : S.IsFluidField u G tr) (hv : S.IsFluidField v H tr')
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (k j : Fin 3) (i : Fin N) :
    (∑' m, S.greenTerm (fun i nu => tr i nu - tr' i nu) φ k j i m) =
      (∑' m, S.greenTerm tr φ k j i m) -
      ∑' m, S.greenTerm tr' φ k j i m := by
  obtain ⟨t, ht⟩ := S.greenTerm_finite hc k j i
  rw [ht, ht, ht, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  let f := fun nu : E3 => φ (S.c i + latticeVec S.b m + S.a i • nu) * nu j
  have hf : Continuous f := by
    have hφ' := hφ.continuous
    unfold f
    fun_prop
  have h₁ := (memLp_sphere_of_continuous hf).integrable_mul (hu.l2_tr i k)
  have h₂ := (memLp_sphere_of_continuous hf).integrable_mul (hv.l2_tr i k)
  unfold greenTerm unitInt
  rw [← mul_sub]
  congr 1
  refine Eq.trans ?_ (integral_sub h₁ h₂)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro nu
  change f nu * (tr i nu k - tr' i nu k) = f nu * tr i nu k - f nu * tr' i nu k
  exact mul_sub _ _ _
private lemma fluidField_sub
    {u v : E3 → E3} {G H : E3 → M3} {tr tr' : Fin N → E3 → E3}
    (hu : S.IsFluidField u G tr) (hv : S.IsFluidField v H tr') :
    S.IsFluidField (fun x => u x - v x) (fun x => G x - H x)
      (fun i nu => tr i nu - tr' i nu) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m x
    exact congrArg₂ (fun a b : E3 => a - b) (hu.per_u m x) (hv.per_u m x)
  · intro m x
    exact congrArg₂ (fun A B : M3 => A - B) (hu.per_G m x) (hv.per_G m x)
  · intro k
    exact (hu.l2_u k).sub (hv.l2_u k)
  · intro k j
    exact (hu.l2_G k j).sub (hv.l2_G k j)
  · intro i k
    exact (hu.l2_tr i k).sub (hv.l2_tr i k)
  · intro φ hφ hc k j
    have h₁ := S.greenIntegrand_integrable hu hφ hc k j
    have h₂ := S.greenIntegrand_integrable hv hφ hc k j
    have h₃ : (∫ x in S.solidᶜ, greenIntegrand u G φ k j x) =
        -∑ i, ∑' m, S.greenTerm tr φ k j i m := hu.green φ hφ hc k j
    have h₄ : (∫ x in S.solidᶜ, greenIntegrand v H φ k j x) =
        -∑ i, ∑' m, S.greenTerm tr' φ k j i m := hv.green φ hφ hc k j
    have he : (fun x => (u x - v x) k * fderiv ℝ φ x (basisVec j) +
        (G x - H x) k j * φ x) =
        fun x => greenIntegrand u G φ k j x - greenIntegrand v H φ k j x := by
      funext x
      simp only [greenIntegrand, PiLp.sub_apply, Matrix.sub_apply]
      ring
    change _ = -∑ i, ∑' m, S.greenTerm (fun i nu => tr i nu - tr' i nu) φ k j i m
    rw [he, integral_sub h₁ h₂, h₃, h₄]
    simp_rw [S.greenTerm_sub hu hv hφ hc k j]
    rw [Finset.sum_sub_distrib]
    ring
private lemma slipVel_sub (E : M3) (tr tr' : Fin N → E3 → E3)
    (Vel Vel' om om' : Fin N → E3) (i : Fin N) (nu : E3) :
    S.slipVel 0 (fun i x => tr i x - tr' i x)
        (fun i => Vel i - Vel' i) (fun i => om i - om' i) i nu =
      S.slipVel E tr Vel om i nu - S.slipVel E tr' Vel' om' i nu := by
  unfold slipVel
  rw [mulV_zero', cross3_sub']
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply]
  ring
private lemma slipField_sub
    {sl : Fin N → ℝ} {E : M3} {u v : E3 → E3} {G H : E3 → M3}
    {tr tr' : Fin N → E3 → E3} {Vel Vel' om om' : Fin N → E3}
    (hu : S.IsSlipField sl E u G tr Vel om)
    (hv : S.IsSlipField sl E v H tr' Vel' om') :
    S.IsSlipField sl 0 (fun x => u x - v x) (fun x => G x - H x)
      (fun i nu => tr i nu - tr' i nu)
      (fun i => Vel i - Vel' i) (fun i => om i - om' i) := by
  letI := S.finite_fluid
  refine ⟨S.fluidField_sub hu.field hv.field, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hu.div, hv.div] with x hx hy
    rw [Matrix.trace_sub, hx, hy, sub_zero]
  · intro i
    change (∫ x in S.fluid, u x i - v x i) = 0
    rw [integral_sub ((hu.field.l2_u i).integrable (by norm_num))
      ((hv.field.l2_u i).integrable (by norm_num)), hu.mean i, hv.mean i, sub_zero]
  · intro i
    filter_upwards [hu.impermeable i, hv.impermeable i] with nu h₁ h₂
    rw [S.slipVel_sub E, inner_sub_left, h₁, h₂, sub_zero]
  · intro i hi
    filter_upwards [hu.noslip i hi, hv.noslip i hi] with nu h₁ h₂
    rw [S.slipVel_sub E, h₁, h₂, sub_zero]
private lemma slipForm_nonneg {μ : ℝ} (hμ : 0 < μ)
    {sl : Fin N → ℝ} (hsl : ∀ i, 0 ≤ sl i) (s : Fin N → E3 → E3) :
    0 ≤ S.slipForm μ sl s s := by
  unfold slipForm
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · apply mul_nonneg (div_nonneg hμ.le (hsl i))
    apply mul_nonneg (sq_nonneg _)
    unfold unitInt
    exact integral_nonneg fun _ => real_inner_self_nonneg
private lemma slipForm_right_neg {μ : ℝ} {sl : Fin N → ℝ}
    {s t : Fin N → E3 → E3}
    (h : ∀ i, ∀ nu : Metric.sphere (0 : E3) 1, t i nu = -s i nu) :
    S.slipForm μ sl s t = -S.slipForm μ sl s s := by
  unfold slipForm
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · simp
  · have he : unitInt (fun nu => ⟪s i nu, t i nu⟫) =
        -unitInt (fun nu => ⟪s i nu, s i nu⟫) := by
      unfold unitInt
      rw [← integral_neg]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro nu
      change ⟪s i nu, t i nu⟫ = -⟪s i nu, s i nu⟫
      rw [h i nu, inner_neg_right]
    rw [he]
    ring
private lemma slip_minimal_of_trial
    {μ : ℝ} {sl : Fin N → ℝ} {E : M3}
    {u v : E3 → E3} {G H : E3 → M3}
    {tr tr' : Fin N → E3 → E3} {Vel Vel' om om' : Fin N → E3}
    (hμ : 0 < μ) (hsl : ∀ i, 0 ≤ sl i)
    (hs : S.IsSlipFlow μ sl E u G tr Vel om)
    (ht : S.IsSlipField sl E v H tr' Vel' om')
    (hz : ∀ i, ∀ nu : Metric.sphere (0 : E3) 1,
      S.slipVel E tr' Vel' om' i nu = 0) :
    S.slipDissip μ sl E G tr Vel om ≤
      dissip μ S.fluid (fun x => E + H x) := by
  letI := S.finite_fluid
  let w := fun x => v x - u x
  let W := fun x => H x - G x
  let r := fun i nu => tr' i nu - tr i nu
  let Vw := fun i => Vel' i - Vel i
  let Ow := fun i => om' i - om i
  let s := S.slipVel E tr Vel om
  let t := S.slipVel 0 r Vw Ow
  have hw : S.IsSlipField sl 0 w W r Vw Ow :=
    S.slipField_sub ht hs.admissible
  have htneg : ∀ i, ∀ nu : Metric.sphere (0 : E3) 1, t i nu = -s i nu := by
    intro i nu
    unfold t s r Vw Ow
    rw [S.slipVel_sub E, hz i nu, zero_sub]
  have heq : dissipB μ S.fluid (fun x => E + G x) W +
      S.slipForm μ sl s t = 0 := hs.weak w W r Vw Ow hw
  rw [S.slipForm_right_neg htneg] at heq
  have hG : ∀ i j, MemLp (fun x => (E + G x) i j) 2
      (volume.restrict S.fluid) := by
    intro i j
    exact (memLp_const (E i j)).add (hs.admissible.field.l2_G i j)
  have hW : ∀ i j, MemLp (fun x => W x i j) 2
      (volume.restrict S.fluid) := hw.field.l2_G
  have hd := dissip_add (μ := μ) (G := fun x => E + G x) (H := W) hG hW
  have hfun : (fun x => E + G x + W x) = (fun x => E + H x) := by
    funext x
    unfold W
    abel
  rw [hfun] at hd
  have hn := dissip_nonneg hμ.le S.fluid W
  have hn' := S.slipForm_nonneg hμ hsl s
  change dissip μ S.fluid (fun x => E + G x) + S.slipForm μ sl s s ≤ _
  linarith only [hd, heq, hn, hn']
private lemma image_balls_disjoint (i j : Fin N) (m n : LatticeIndex)
    (hne : i ≠ j ∨ m ≠ n) :
    Disjoint (Metric.closedBall (S.c i + latticeVec S.b m) (S.a i))
      (Metric.closedBall (S.c j + latticeVec S.b n) (S.a j)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rw [Metric.mem_closedBall] at hx hy
  have hne' : i ≠ j ∨ n - m ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl h
    · exact Or.inr (sub_ne_zero.mpr (Ne.symm h))
  have h := S.disjoint i j (n - m) hne'
  have hdist := dist_triangle (S.c i + latticeVec S.b m) x
    (S.c j + latticeVec S.b n)
  rw [dist_comm _ x, dist_shift'] at hdist
  rw [← norm_neg, neg_sub] at h
  linarith
theorem integral_all_balls {f : E3 → ℝ} (hf : Integrable f volume) :
    (∫ x in S.solid, f x) =
      ∑ i, ∑' m : LatticeIndex,
        ∫ x in Metric.closedBall (S.c i + latticeVec S.b m) (S.a i), f x := by
  let B : Fin N → LatticeIndex → Set E3 :=
    fun i m => Metric.closedBall (S.c i + latticeVec S.b m) (S.a i)
  have hm (i : Fin N) (m : LatticeIndex) : MeasurableSet (B i m) :=
    Metric.isClosed_closedBall.measurableSet
  have hmi (i : Fin N) : MeasurableSet (⋃ m, B i m) :=
    MeasurableSet.iUnion (hm i)
  have hd : Pairwise (fun i j => Disjoint (⋃ m, B i m) (⋃ m, B j m)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (S.image_balls_disjoint i j m n (Or.inl hij)) hm' hn'
  have hd' (i : Fin N) : Pairwise (fun m n => Disjoint (B i m) (B i n)) := by
    intro m n hmn
    exact S.image_balls_disjoint i i m n (Or.inr hmn)
  change (∫ x in ⋃ i, ⋃ m, B i m, f x) = _
  rw [integral_iUnion hmi hd hf.integrableOn, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_iUnion (hm i) (hd' i) hf.integrableOn
-- The divergence theorem for one ball.
private lemma green_ball (c : E3) {a : ℝ} (ha : 0 < a)
    {u : E3 → E3} (hu : ContDiff ℝ 1 u)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (k j : Fin 3) :
    (∫ x in Metric.closedBall c a, greenIntegrand u (jacobian u) φ k j x) =
      a ^ 2 * unitInt fun nu => φ (c + a • nu) * nu j * u (c + a • nu) k := by
  let P : E3 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hk : ContDiff ℝ 1 fun x => u x k := P.contDiff.comp hu
  have hd (x : E3) : fderiv ℝ (fun x => u x k) x (basisVec j) = jacobian u x k j := by
    have h : fderiv ℝ (fun x => u x k) x = _ :=
      (P.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [h]
    rfl
  have h := ball_gauss_mul hk (hφ.of_le (by simp)) j c ha
  simp only [hd] at h
  refine h.trans ?_
  unfold unitInt
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun nu => by ring)
private def boundaryRestriction (u : E3 → E3) (i : Fin N) (nu : E3) : E3 :=
  u (S.c i + S.a i • nu)
private lemma smooth_fluidField {u : E3 → E3} (hu : ContDiff ℝ 1 u)
    (hp : IsPer S.b u) :
    S.IsFluidField u (jacobian u) (S.boundaryRestriction u) := by
  have hpG := jacobian_periodic hu hp
  have hu₂ (k : Fin 3) : MemLp (fun x => u x k) 2
      (volume.restrict (cell S.b)) := by
    apply continuous_memLp_cell
    have h := hu.continuous
    fun_prop
  have hG₂ (k j : Fin 3) : MemLp (fun x => jacobian u x k j) 2
      (volume.restrict (cell S.b)) :=
    continuous_memLp_cell S.b (jacobian_continuous hu k j)
  refine ⟨hp, hpG, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (hu₂ k).mono_measure (Measure.restrict_mono diff_subset le_rfl)
  · intro k j
    exact (hG₂ k j).mono_measure (Measure.restrict_mono diff_subset le_rfl)
  · intro i k
    refine memLp_sphere_of_continuous
      (f := fun nu : E3 => S.boundaryRestriction u i nu k) ?_
    have h := hu.continuous
    unfold boundaryRestriction
    fun_prop
  · intro φ hφ hc k j
    have hd : Continuous (fun x => fderiv ℝ φ x (basisVec j)) := by
      have h := hφ.continuous_fderiv (by simp)
      fun_prop
    have hp₁ : IsPer S.b (fun x => u x k) := by
      intro m x
      exact congrArg (fun z : E3 => z k) (hp m x)
    have hp₂ : IsPer S.b (fun x => jacobian u x k j) := by
      intro m x
      exact congrArg (fun A : M3 => A k j) (hpG m x)
    have hi₁ := periodic_mul_integrable S.b hp₁ (hu₂ k) hd
      (test_deriv_compact hc j)
    have hi₂ := periodic_mul_integrable S.b hp₂ (hG₂ k j) hφ.continuous hc
    let f := greenIntegrand u (jacobian u) φ k j
    have hi : Integrable f volume := hi₁.add hi₂
    have hweak : IsWeakGrad u (jacobian u) := isWeakGrad_of_contDiff hu
    have hall : (∫ x, f x) = 0 := by
      unfold f greenIntegrand
      rw [integral_add hi₁ hi₂, hweak.parts φ hφ hc k j, neg_add_cancel]
    have hball (i : Fin N) (m : LatticeIndex) :
        (∫ x in Metric.closedBall (S.c i + latticeVec S.b m) (S.a i), f x) =
          S.greenTerm (S.boundaryRestriction u) φ k j i m := by
      unfold f
      rw [green_ball _ (S.a_pos i) hu hφ hc]
      unfold greenTerm unitInt boundaryRestriction
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro nu
      have he : u (S.c i + latticeVec S.b m + S.a i • (nu : E3)) =
          u (S.c i + S.a i • (nu : E3)) := by
        rw [show S.c i + latticeVec S.b m + S.a i • (nu : E3) =
          S.c i + S.a i • (nu : E3) + latticeVec S.b m by abel]
        exact hp m _
      simp only [he]
    have hsolid : (∫ x in S.solid, f x) =
        ∑ i, ∑' m, S.greenTerm (S.boundaryRestriction u) φ k j i m := by
      rw [S.integral_all_balls hi]
      apply Finset.sum_congr rfl
      intro i _
      exact tsum_congr (hball i)
    have hsum := integral_add_compl S.measurableSet_solid hi
    rw [hall, hsolid] at hsum
    change (∫ x in S.solidᶜ, f x) =
      -∑ i, ∑' m, S.greenTerm (S.boundaryRestriction u) φ k j i m
    linarith
private lemma normalize_trial {u : E3 → E3} {E : M3} {V : Fin N → E3}
    (hu : ContDiff ℝ 1 u) (hp : IsPer S.b u)
    (hdiv : ∀ x, (jacobian u x).trace = 0)
    (hrigid : ∀ i, ∀ x ∈ S.ball i, u x = V i - mulV E x)
    (sl : Fin N → ℝ) :
    ∃ (v : E3 → E3) (tr : Fin N → E3 → E3) (W : Fin N → E3),
      S.IsSlipField sl E v (jacobian u) tr W 0 ∧
      ∀ i, ∀ nu : Metric.sphere (0 : E3) 1, S.slipVel E tr W 0 i nu = 0 := by
  letI := S.finite_fluid
  let a : E3 := WithLp.toLp 2
    (fun k => (∫ x in S.fluid, u x k) / volume.real S.fluid)
  let v := fun x => u x - a
  let W := fun i => V i - a
  have hv : ContDiff ℝ 1 v := hu.sub contDiff_const
  have hpv : IsPer S.b v := by
    intro m x
    unfold v
    rw [hp m x]
  have hj : jacobian v = jacobian u := by
    funext x
    exact jacobian_sub_const hu a x
  have hf := S.smooth_fluidField hv hpv
  rw [hj] at hf
  have hz (i : Fin N) (nu : Metric.sphere (0 : E3) 1) :
      S.slipVel E (S.boundaryRestriction v) W 0 i nu = 0 := by
    have hnu : ‖(nu : E3)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using nu.property
    have hx : S.c i + S.a i • (nu : E3) ∈ S.ball i := by
      rw [ball, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, hnu, mul_one, Real.norm_eq_abs, abs_of_pos (S.a_pos i)]
    unfold slipVel boundaryRestriction v W
    rw [hrigid i _ hx, Pi.zero_apply, cross3_zero']
    abel
  refine ⟨v, S.boundaryRestriction v, W, ⟨hf, ?_, ?_, ?_, ?_⟩, hz⟩
  · exact Eventually.of_forall hdiv
  · intro k
    have hi := ((S.smooth_fluidField hu hp).l2_u k).integrable (by norm_num)
    change (∫ x in S.fluid, u x k - a k) = 0
    rw [integral_sub hi (integrable_const _), setIntegral_const, smul_eq_mul]
    change (∫ x in S.fluid, u x k) -
      volume.real S.fluid * ((∫ x in S.fluid, u x k) / volume.real S.fluid) = 0
    have hn := S.fluid_volume_pos.ne'
    field_simp
    <;> ring
  · intro i
    exact Eventually.of_forall fun nu => by rw [hz i nu, inner_zero_left]
  · intro i _
    exact Eventually.of_forall (hz i)
private lemma dissip_upper {μ B : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    {E : M3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict S.fluid))
    (hb : ∀ x, strainSq E (G x) ≤ B) :
    dissip μ S.fluid (fun x => E + G x) ≤ S.V * (2 * μ * B) := by
  letI := S.finite_fluid
  have hEG : ∀ i j, MemLp (fun x => (E + G x) i j) 2
      (volume.restrict S.fluid) := by
    intro i j
    exact (memLp_const (E i j)).add (hG i j)
  have hi := integrableOn_frob_symPart
    (G := fun x => E + G x) (H := fun x => E + G x) hEG hEG
  unfold dissip
  calc
    _ ≤ ∫ _x in S.fluid, 2 * μ * B := by
      apply integral_mono (hi.const_mul (2 * μ)) (integrable_const _)
      intro x
      exact mul_le_mul_of_nonneg_left (hb x) (by positivity)
    _ = volume.real S.fluid * (2 * μ * B) := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ S.V * (2 * μ * B) :=
      mul_le_mul_of_nonneg_right S.fluid_volume_le (by positivity)
end SphereCell
private def coordDelta (i k : Fin 3) : ℝ := if i = k then 1 else 0
private lemma basisVec_coord (i k : Fin 3) :
    basisVec k i = coordDelta i k := by
  fin_cases i <;> fin_cases k <;> rfl
private def skewPotential (E : M3) (X : E3) (i j : Fin 3) : ℝ :=
  X i * mulV E X j - X j * mulV E X i
private def skewDerivative (E : M3) (X : E3) (i j k : Fin 3) : ℝ :=
  (coordDelta i k * mulV E X j + X i * E j k) -
    (coordDelta j k * mulV E X i + X j * E i k)
private def trialValue (E : M3) (X : E3) (w : ℝ) (g : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  (1 / 3 : ℝ) * (∑ j, g j * skewPotential E X i j) - w * mulV E X i
private def trialMatrix (E : M3) (X : E3) (w : ℝ) (g : Fin 3 → ℝ)
    (H : M3) : M3 :=
  Matrix.of fun i k =>
    (1 / 3 : ℝ) * (∑ j, (H j k * skewPotential E X i j +
      g j * skewDerivative E X i j k)) - (g k * mulV E X i + w * E i k)
private lemma trialMatrix_trace {E : M3} (hE : IsStrainRate E)
    (X : E3) (w : ℝ) (g : Fin 3 → ℝ) (H : M3)
    (hH : ∀ i j, H i j = H j i) :
    (trialMatrix E X w g H).trace = 0 := by
  have ht : ∑ i, E i i = 0 := hE.trace_zero
  have hc : (∑ i, ∑ j, H j i * skewPotential E X i j) = 0 := by
    have he : (∑ i, ∑ j, H j i * skewPotential E X i j) =
        -(∑ i, ∑ j, H j i * skewPotential E X i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hH i j]
      unfold skewPotential
      ring
    linarith
  have hd (j : Fin 3) :
      (∑ i, skewDerivative E X i j i) = 3 * mulV E X j := by
    have hm : (∑ i, X i * E j i) = mulV E X j := by
      change (∑ i, X i * E j i) = ∑ i, E j i * X i
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    unfold skewDerivative coordDelta
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hm, ht, ite_mul]
    <;> ring
  have hs : (∑ i, ∑ j, (H j i * skewPotential E X i j +
      g j * skewDerivative E X i j i)) = 3 * ∑ i, g i * mulV E X i := by
    simp only [Finset.sum_add_distrib, hc, zero_add]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hd]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold Matrix.trace
  simp only [Matrix.diag_apply, trialMatrix, Matrix.of_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    Finset.sum_add_distrib, ← Finset.mul_sum, ht]
  ring
private lemma abs_add_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b := by
  have h : |x + y| ≤ |x| + |y| := by
    simpa only [Real.norm_eq_abs] using norm_add_le x y
  exact h.trans (add_le_add hx hy)
private lemma abs_sub_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x - y| ≤ a + b := by
  have h : |x - y| ≤ |x| + |y| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le x y
  exact h.trans (add_le_add hx hy)
private lemma abs_mul_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
private lemma abs_sum_three_bound (f : Fin 3 → ℝ) {a : ℝ}
    (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ 3 * a := by
  calc
    _ ≤ ∑ i, |f i| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ f
    _ ≤ ∑ _i : Fin 3, a := Finset.sum_le_sum fun i _ => h i
    _ = 3 * a := by simp
private lemma abs_entry_le_normF {E : M3} (i k : Fin 3) :
    |E i k| ≤ normF E := by
  have hn (a b : Fin 3) : 0 ≤ E a b * E a b := mul_self_nonneg _
  have h₁ : E i k * E i k ≤ ∑ j, E i j * E i j :=
    Finset.single_le_sum (f := fun j => E i j * E i j)
      (fun j _ => hn i j) (Finset.mem_univ k)
  have h₂ : (∑ j, E i j * E i j) ≤ frob E E :=
    Finset.single_le_sum (f := fun a => ∑ j, E a j * E a j)
      (fun a _ => Finset.sum_nonneg fun j _ => hn a j) (Finset.mem_univ i)
  unfold normF
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, pow_two]
  exact h₁.trans h₂
private lemma trialMatrix_entry_bound {E : M3} {X : E3} {w M d r : ℝ}
    {g : Fin 3 → ℝ} {H : M3}
    (hM : 1 ≤ M) (hd : 0 < d) (hr : 1 ≤ r) (hX : ‖X‖ ≤ d * r)
    (hw : |w| ≤ M) (hg : ∀ i, |g i| ≤ M / d)
    (hH : ∀ i j, |H i j| ≤ M / d ^ 2) (i k : Fin 3) :
    |trialMatrix E X w g H i k| ≤ 18 * M * normF E * r ^ 2 := by
  let e := normF E
  let L := d * r
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hx (j : Fin 3) : |X j| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le X j).trans hX
  have hy (j : Fin 3) : |mulV E X j| ≤ 3 * (e * L) := by
    change |∑ l, E j l * X l| ≤ _
    exact abs_sum_three_bound _ fun l =>
      abs_mul_bound (abs_entry_le_normF j l) (hx l)
  have hp (j : Fin 3) : |skewPotential E X i j| ≤ 6 * e * L ^ 2 := by
    unfold skewPotential
    exact (abs_sub_bound (abs_mul_bound (hx i) (hy j))
      (abs_mul_bound (hx j) (hy i))).trans (by apply le_of_eq; ring)
  have hδ (a b : Fin 3) : |coordDelta a b| ≤ 1 := by
    unfold coordDelta
    split <;> norm_num
  have hq (j : Fin 3) : |skewDerivative E X i j k| ≤ 8 * e * L := by
    unfold skewDerivative
    have h₁ := abs_add_bound (abs_mul_bound (hδ i k) (hy j))
      (abs_mul_bound (hx i) (abs_entry_le_normF (E := E) j k))
    have h₂ := abs_add_bound (abs_mul_bound (hδ j k) (hy i))
      (abs_mul_bound (hx j) (abs_entry_le_normF (E := E) i k))
    apply (abs_sub_bound h₁ h₂).trans
    change 1 * (3 * (e * L)) + L * e + (1 * (3 * (e * L)) + L * e) ≤ _
    exact le_of_eq (by ring)
  have hs := abs_sum_three_bound
    (fun j => H j k * skewPotential E X i j + g j * skewDerivative E X i j k)
    (fun j => abs_add_bound (abs_mul_bound (hH j k) (hp j))
      (abs_mul_bound (hg j) (hq j)))
  have hthird : |(1 / 3 : ℝ)| ≤ 1 / 3 := by norm_num
  have hb := abs_sub_bound (abs_mul_bound hthird hs)
    (abs_add_bound (abs_mul_bound (hg k) (hy i))
      (abs_mul_bound hw (abs_entry_le_normF (E := E) i k)))
  unfold trialMatrix
  rw [Matrix.of_apply]
  apply hb.trans
  change 1 / 3 * (3 * (M / d ^ 2 * (6 * e * L ^ 2) +
    M / d * (8 * e * L))) + (M / d * (3 * (e * L)) + M * e) ≤
      18 * M * e * r ^ 2
  calc
    _ = M * e * (6 * r ^ 2 + 11 * r + 1) := by
      unfold L
      field_simp
      <;> ring
    _ ≤ M * e * (18 * r ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM' he)
      nlinarith [sq_nonneg (r - 1)]
    _ = _ := by ring
private lemma strainSq_of_entry_bound {E A : M3} {M r : ℝ}
    (hE : IsStrainRate E) (hM : 1 ≤ M) (hr : 1 ≤ r)
    (hA : ∀ i k, |A i k| ≤ 18 * M * normF E * r ^ 2) :
    strainSq E A ≤ (9 * (19 * M) ^ 2) * r ^ 4 * frob E E := by
  let e := normF E
  let B := 19 * M * e * r ^ 2
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have he₂ : e ^ 2 = frob E E := Real.sq_sqrt hE.ne_zero.le
  have hmr : 1 ≤ M * r ^ 2 :=
    one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hr)
  have hentry (i k : Fin 3) : |(E + A) i k| ≤ B := by
    rw [Matrix.add_apply]
    apply (abs_add_bound (abs_entry_le_normF (E := E) i k) (hA i k)).trans
    have h := le_mul_of_one_le_left he hmr
    change e + 18 * M * e * r ^ 2 ≤ 19 * M * e * r ^ 2
    linarith
  have hs (i k : Fin 3) : |symPart (E + A) i k| ≤ B := by
    simp only [symPart, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.transpose_apply]
    have h := abs_add_bound (hentry i k) (hentry k i)
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
      (le_of_eq (by ring))
  unfold strainSq frob
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      rw [← pow_two, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs i k) 2
    _ = 9 * (19 * M) ^ 2 * r ^ 4 * frob E E := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [← he₂]
      unfold B
      ring
private def clusterField (E : M3) (p : E3) (χ : E3 → ℝ)
    (g : Fin 3 → E3 → ℝ) (x : E3) : E3 :=
  ∑ i, trialValue E (x - p) (χ x) (fun j => g j x) i • basisVec i
private lemma clusterField_apply (E : M3) (p : E3) (χ : E3 → ℝ)
    (g : Fin 3 → E3 → ℝ) (x : E3) (i : Fin 3) :
    clusterField E p χ g x i =
      trialValue E (x - p) (χ x) (fun j => g j x) i := by
  simp only [clusterField, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, basisVec_coord]
  fin_cases i <;> norm_num [coordDelta]
private lemma clusterField_smooth (E : M3) (p : E3)
    {χ : E3 → ℝ} {g : Fin 3 → E3 → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hg : ∀ j, ContDiff ℝ 1 (g j)) :
    ContDiff ℝ 1 (clusterField E p χ g) := by
  have hy (j : Fin 3) : ContDiff ℝ 1 (fun x => mulV E (x - p) j) := by
    change ContDiff ℝ 1 (fun x : E3 => ∑ l, E j l * (x - p) l)
    fun_prop
  unfold clusterField trialValue skewPotential
  fun_prop
private lemma line_deriv_at_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (hf : ContDiff ℝ 1 f) (x : E3) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => f (x + t • basisVec k))
      (fderiv ℝ f x (basisVec k)) 0 := by
  have hL : HasDerivAt (fun t : ℝ => x + t • basisVec k) (basisVec k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec k)).const_add x
  have h := (hf.differentiable (by simp) (x + (0 : ℝ) • basisVec k)).hasFDerivAt
  simpa only [zero_smul, add_zero, Function.comp_def] using
    h.comp_hasDerivAt (0 : ℝ) hL
private lemma sum_three_deriv (f : Fin 3 → ℝ → ℝ) (a : Fin 3 → ℝ)
    (h : ∀ j, HasDerivAt (f j) (a j) 0) :
    HasDerivAt (fun t => ∑ j, f j t) (∑ j, a j) 0 := by
  simp only [Fin.sum_univ_three]
  first
  | exact ((h 0).add (h 1)).add (h 2)
  | exact (h 0).add ((h 1).add (h 2))
set_option maxHeartbeats 800000 in
private lemma clusterField_jacobian (E : M3) (p : E3)
    {χ : E3 → ℝ} {g : Fin 3 → E3 → ℝ} {H : E3 → M3}
    (hχ : ContDiff ℝ 1 χ) (hg : ∀ j, ContDiff ℝ 1 (g j))
    (hχ' : ∀ x k, fderiv ℝ χ x (basisVec k) = g k x)
    (hg' : ∀ x j k, fderiv ℝ (g j) x (basisVec k) = H x j k)
    (x : E3) :
    jacobian (clusterField E p χ g) x =
      trialMatrix E (x - p) (χ x) (fun j => g j x) (H x) := by
  ext i k
  let Z := fun t : ℝ => x + t • basisVec k
  have hZ : Z 0 = x := by simp [Z]
  have hX (j : Fin 3) :
      HasDerivAt (fun t => (Z t - p) j) (coordDelta j k) 0 := by
    have he : (fun t => (Z t - p) j) =
        fun t : ℝ => (x - p) j + t * coordDelta j k := by
      funext t
      simp only [Z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, basisVec_coord]
      ring
    rw [he]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (coordDelta j k)).const_add ((x - p) j)
  have hY (j : Fin 3) :
      HasDerivAt (fun t => mulV E (Z t - p) j) (E j k) 0 := by
    have h := sum_three_deriv
      (fun l t => E j l * (Z t - p) l)
      (fun l => E j l * coordDelta l k)
      (fun l => (hX l).const_mul (E j l))
    have he : (∑ l, E j l * coordDelta l k) = E j k := by
      simp [coordDelta, mul_ite]
    rw [he] at h
    exact h
  have hP (j : Fin 3) :
      HasDerivAt (fun t => skewPotential E (Z t - p) i j)
        (skewDerivative E (x - p) i j k) 0 := by
    have h := ((hX i).mul (hY j)).sub ((hX j).mul (hY i))
    simp only [hZ] at h
    exact h
  have hdχ : HasDerivAt (fun t => χ (Z t)) (g k x) 0 := by
    rw [← hχ' x k]
    exact line_deriv_at_zero hχ x k
  have hdg (j : Fin 3) : HasDerivAt (fun t => g j (Z t)) (H x j k) 0 := by
    rw [← hg' x j k]
    exact line_deriv_at_zero (hg j) x k
  have hs := sum_three_deriv
    (fun j t => g j (Z t) * skewPotential E (Z t - p) i j)
    (fun j => H x j k * skewPotential E (x - p) i j +
      g j x * skewDerivative E (x - p) i j k)
    (fun j => by
      have h := (hdg j).mul (hP j)
      simp only [hZ] at h
      exact h)
  have hu := clusterField_smooth E p hχ hg
  let P : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hu' : HasDerivAt (fun t => clusterField E p χ g (Z t) i)
      (jacobian (clusterField E p χ g) x i k) 0 :=
    P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_deriv_at_zero hu x k)
  apply hu'.unique
  simp only [clusterField_apply, trialValue, trialMatrix, Matrix.of_apply]
  have h := (hs.const_mul (1 / 3 : ℝ)).sub (hdχ.mul (hY i))
  simp only [hZ] at h
  exact h
-- A cutoff with uniform bounds on its first two derivatives.
private lemma cluster_cutoff :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (K : Set E3) (d : ℝ), 0 < d →
      ∃ (χ : E3 → ℝ) (g : Fin 3 → E3 → ℝ) (H : E3 → M3),
        ContDiff ℝ 1 χ ∧
        (∀ j, ContDiff ℝ 1 (g j)) ∧
        (∀ x k, fderiv ℝ χ x (basisVec k) = g k x) ∧
        (∀ x j k, fderiv ℝ (g j) x (basisVec k) = H x j k) ∧
        (∀ x i j, H x i j = H x j i) ∧
        (∀ x, |χ x| ≤ M) ∧
        (∀ x i, |g i x| ≤ M / d) ∧
        (∀ x i j, |H x i j| ≤ M / d ^ 2) ∧
        (∀ x ∈ K, χ x = 1 ∧ ∀ i, g i x = 0) ∧
        (∀ x, (∀ y ∈ K, d / 3 ≤ dist x y) →
          χ x = 0 ∧ (∀ i, g i x = 0) ∧ H x = 0) :=
  exists_cutoff
-- A compactly supported solenoidal extension on one cluster.
private lemma single_cluster_extension :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K : Set E3) (D d : ℝ) (E : M3),
        0 ≤ D → 0 < d → IsStrainRate E →
        (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) →
        ∃ (u : E3 → E3) (v : E3),
          ContDiff ℝ 1 u ∧
          (∀ x, (jacobian u x).trace = 0) ∧
          (∀ x, strainSq E (jacobian u x) ≤ C * (1 + D / d) ^ 4 * frob E E) ∧
          (∀ x ∈ K, u x = v - mulV E x) ∧
          (∀ x, (∀ y ∈ K, d / 3 ≤ dist x y) → u x = 0) := by
  classical
  obtain ⟨M, hM, hcut⟩ := cluster_cutoff
  refine ⟨9 * (19 * M) ^ 2, ?_, ?_⟩
  · have h₁ : 1 ≤ 19 * M := by linarith
    have h₂ := one_le_pow₀ h₁ (n := 2)
    linarith
  intro K D d E hD hd hE hdiam
  obtain ⟨χ, g, H, hχ, hg, hχ', hg', hsym, hw, hgb, hHb, hin, hout⟩ :=
    hcut K d hd
  have hp : ∃ p : E3, ∀ y ∈ K, dist y p ≤ D := by
    by_cases h : K.Nonempty
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun y hy => hdiam y hy p hp⟩
    · exact ⟨0, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨p, hp⟩ := hp
  let u := clusterField E p χ g
  have hu : ContDiff ℝ 1 u := clusterField_smooth E p hχ hg
  have hj (x : E3) :
      jacobian u x = trialMatrix E (x - p) (χ x) (fun j => g j x) (H x) :=
    clusterField_jacobian E p hχ hg hχ' hg' x
  have hr : 1 ≤ 1 + D / d := le_add_of_nonneg_right (div_nonneg hD hd.le)
  refine ⟨u, mulV E p, hu, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hj]
    exact trialMatrix_trace hE _ _ _ _ (hsym x)
  · intro x
    apply strainSq_of_entry_bound hE hM hr
    intro i k
    rw [hj]
    by_cases hx : ‖x - p‖ ≤ D + d
    · have hx' : ‖x - p‖ ≤ d * (1 + D / d) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hd.ne']
        linarith
      exact trialMatrix_entry_bound hM hd hr hx' (hw x) (hgb x) (hHb x) i k
    · have hfar : ∀ y ∈ K, d / 3 ≤ dist x y := by
        intro y hy
        have ht := dist_triangle x y p
        rw [dist_eq_norm x p] at ht
        linarith [hp y hy]
      obtain ⟨h₀, h₁, h₂⟩ := hout x hfar
      have hM' : 0 ≤ M := zero_le_one.trans hM
      have he : 0 ≤ normF E := Real.sqrt_nonneg _
      simp only [trialMatrix, Matrix.of_apply, h₀, h₁, h₂, Matrix.zero_apply,
        zero_mul, add_zero, Finset.sum_const_zero, mul_zero, sub_zero, abs_zero]
      positivity
  · intro x hx
    obtain ⟨h₀, h₁⟩ := hin x hx
    have hm := mulV_add' E (x - p) p
    rw [sub_add_cancel] at hm
    rw [hm]
    ext i
    unfold u
    rw [clusterField_apply]
    simp [trialValue, h₀, h₁]
    <;> ring
  · intro x hx
    obtain ⟨h₀, h₁, _⟩ := hout x hx
    ext i
    unfold u
    rw [clusterField_apply]
    simp [trialValue, h₀, h₁]
private lemma assemble_extensions
    {κ : Type} (b : Module.Basis (Fin 3) ℝ E3) (K : κ → Set E3)
    (U : κ → E3 → E3) (E : M3) (d B : ℝ)
    (hd : 0 < d)
    (hsep : ∀ p q : κ × LatticeIndex, p ≠ q →
      ∀ x ∈ K p.1, ∀ y ∈ K q.1,
        d ≤ dist (x + latticeVec b p.2) (y + latticeVec b q.2))
    (hu : ∀ a, ContDiff ℝ 1 (U a))
    (hdiv : ∀ a x, (jacobian (U a) x).trace = 0)
    (hb : ∀ a x, strainSq E (jacobian (U a) x) ≤ B)
    (hb₀ : strainSq E 0 ≤ B)
    (hzero : ∀ a x, (∀ y ∈ K a, d / 3 ≤ dist x y) → U a x = 0) :
    ∃ u : E3 → E3, ContDiff ℝ 1 u ∧ IsPer b u ∧
      (∀ x, (jacobian u x).trace = 0) ∧
      (∀ x, strainSq E (jacobian u x) ≤ B) ∧
      ∀ a, ∀ x ∈ K a, u x = U a x := by
  classical
  let A := fun (x : E3) (p : κ × LatticeIndex) =>
    ∃ y ∈ K p.1, dist x (y + latticeVec b p.2) < d / 2
  let F := fun (p : κ × LatticeIndex) (x : E3) => U p.1 (x - latticeVec b p.2)
  let u := fun x => if h : ∃ p, A x p then F h.choose x else 0
  have huniq (x : E3) (p q : κ × LatticeIndex)
      (hp : A x p) (hq : A x q) : p = q := by
    by_contra hne
    obtain ⟨y, hy, hy'⟩ := hp
    obtain ⟨z, hz, hz'⟩ := hq
    have h₁ := hsep p q hne y hy z hz
    have h₂ := dist_triangle (y + latticeVec b p.2) x (z + latticeVec b q.2)
    rw [dist_comm _ x] at h₂
    linarith
  have hval (x : E3) (p : κ × LatticeIndex) (hp : A x p) :
      u x = F p x := by
    have hx : ∃ q, A x q := ⟨p, hp⟩
    unfold u
    rw [dif_pos hx, huniq x hx.choose p hx.choose_spec hp]
  have hnone (x : E3) (hx : ¬∃ p, A x p) : u x = 0 := by
    unfold u
    rw [dif_neg hx]
  have hper : IsPer b u := by
    intro m x
    by_cases hx : ∃ p, A x p
    · obtain ⟨⟨a, n⟩, ha⟩ := hx
      have hshift : A (x + latticeVec b m) (a, n + m) := by
        obtain ⟨y, hy, hy'⟩ := ha
        refine ⟨y, hy, ?_⟩
        change dist (x + latticeVec b m) (y + latticeVec b (n + m)) < d / 2
        rw [latticeVec_add', ← add_assoc, dist_translate']
        exact hy'
      rw [hval _ _ hshift, hval _ _ ha]
      change U a (x + latticeVec b m - latticeVec b (n + m)) =
        U a (x - latticeVec b n)
      rw [latticeVec_add']
      congr 1
      abel
    · have hx' : ¬∃ p, A (x + latticeVec b m) p := by
        rintro ⟨⟨a, n⟩, y, hy, hy'⟩
        apply hx
        refine ⟨(a, n - m), y, hy, ?_⟩
        change dist (x + latticeVec b m) (y + latticeVec b n) < d / 2 at hy'
        rw [dist_shift', ← dist_eq_norm] at hy'
        exact hy'
      rw [hnone _ hx', hnone _ hx]
  have hlocal (x : E3) :
      ∃ f : E3 → E3, ContDiff ℝ 1 f ∧ u =ᶠ[𝓝 x] f ∧
        (jacobian f x).trace = 0 ∧ strainSq E (jacobian f x) ≤ B := by
    by_cases hx : ∃ p, A x p
    · obtain ⟨p, hp⟩ := hx
      have hF : ContDiff ℝ 1 (F p) :=
        (hu p.1).comp (contDiff_id.sub contDiff_const)
      have he : u =ᶠ[𝓝 x] F p := by
        obtain ⟨y, hy, hy'⟩ := hp
        have ho : IsOpen {z : E3 | dist z (y + latticeVec b p.2) < d / 2} :=
          isOpen_lt (continuous_id.dist continuous_const) continuous_const
        filter_upwards [ho.mem_nhds hy'] with z hz
        exact hval z p ⟨y, hy, hz⟩
      have hj : jacobian (F p) x = jacobian (U p.1) (x - latticeVec b p.2) :=
        jacobian_translate (hu p.1) _ _
      refine ⟨F p, hF, he, ?_, ?_⟩
      · rw [hj]
        exact hdiv _ _
      · rw [hj]
        exact hb _ _
    · have he : u =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds x (show 0 < d / 6 by positivity)]
          with z hz
        rw [Metric.mem_ball, dist_comm] at hz
        by_cases hz' : ∃ p, A z p
        · obtain ⟨p, hp⟩ := hz'
          rw [hval _ _ hp]
          apply hzero
          intro y hy
          have hfar : d / 2 ≤ dist x (y + latticeVec b p.2) := by
            by_contra! h
            exact hx ⟨p, y, hy, h⟩
          have ht := dist_triangle x z (y + latticeVec b p.2)
          have heq : dist (z - latticeVec b p.2) y =
              dist z (y + latticeVec b p.2) := by
            rw [dist_eq_norm, dist_eq_norm]
            congr 1
            abel
          rw [heq]
          linarith
        · exact hnone _ hz'
      refine ⟨fun _ => 0, contDiff_const, he, ?_, ?_⟩
      · rw [jacobian_zero, Matrix.trace_zero]
      · rw [jacobian_zero]
        exact hb₀
  refine ⟨u, ?_, hper, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨f, hf, he, _, _⟩ := hlocal x
    exact hf.contDiffAt.congr_of_eventuallyEq he
  · intro x
    obtain ⟨f, _, he, hf, _⟩ := hlocal x
    rw [jacobian_congr he]
    exact hf
  · intro x
    obtain ⟨f, _, he, _, hf⟩ := hlocal x
    rw [jacobian_congr he]
    exact hf
  · intro a x hx
    have ha : A x (a, 0) := by
      refine ⟨x, hx, ?_⟩
      simp only [latticeVec_zero', add_zero, dist_self]
      positivity
    rw [hval _ _ ha]
    simp [F, latticeVec_zero']
namespace SphereCell
variable {N : ℕ} (S : SphereCell N) {κ : Type}
private def liftedCluster (S : SphereCell N) (cl : Fin N → κ)
    (s : Fin N → LatticeIndex) (a : κ) : Set E3 :=
  {x | ∃ i : Fin N, cl i = a ∧ dist x (S.c i + latticeVec S.b (s i)) ≤ S.a i}
private lemma liftedCluster_diam (cl : Fin N → κ) (s : Fin N → LatticeIndex) {D d : ℝ} (h : S.IsClustered cl s D d)
    (a : κ) (x : E3) (hx : x ∈ S.liftedCluster cl s a)
    (y : E3) (hy : y ∈ S.liftedCluster cl s a) :
    dist x y ≤ D := by
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨j, hj, hjy⟩ := hy
  have hdiam := h.diam i j (hi.trans hj.symm)
  rw [← dist_eq_norm] at hdiam
  have ht := dist_chain' x y (S.c i + latticeVec S.b (s i))
    (S.c j + latticeVec S.b (s j))
  linarith
private lemma liftedCluster_sep (cl : Fin N → κ) (s : Fin N → LatticeIndex) {D d : ℝ} (h : S.IsClustered cl s D d)
    (p q : κ × LatticeIndex) (hne : p ≠ q)
    (x : E3) (hx : x ∈ S.liftedCluster cl s p.1)
    (y : E3) (hy : y ∈ S.liftedCluster cl s q.1) :
    d ≤ dist (x + latticeVec S.b p.2) (y + latticeVec S.b q.2) := by
  obtain ⟨i, hi, hix⟩ := hx
  obtain ⟨j, hj, hjy⟩ := hy
  have hne' : cl i ≠ cl j ∨ q.2 - p.2 ≠ 0 := by
    by_cases he : cl i = cl j
    · right
      intro hm
      exact hne (Prod.ext (hi.symm.trans (he.trans hj)) (sub_eq_zero.mp hm).symm)
    · exact Or.inl he
  have hsep := h.sep i j (q.2 - p.2) hne'
  rw [← dist_shift'] at hsep
  have ht := dist_chain'
    (S.c i + latticeVec S.b (s i) + latticeVec S.b p.2)
    (S.c j + latticeVec S.b (s j) + latticeVec S.b q.2)
    (x + latticeVec S.b p.2) (y + latticeVec S.b q.2)
  rw [dist_translate', dist_translate', dist_comm _ x, dist_comm _ y] at ht
  linarith
private lemma liftedCluster_mem (cl : Fin N → κ) (s : Fin N → LatticeIndex) (i : Fin N) {x : E3} (hx : x ∈ S.ball i) :
    x + latticeVec S.b (s i) ∈ S.liftedCluster cl s (cl i) := by
  refine ⟨i, rfl, ?_⟩
  rw [dist_translate']
  exact Metric.mem_closedBall.mp hx
end SphereCell
private lemma clustered_smooth_trial :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ} (S : SphereCell N) {κ : Type} (cl : Fin N → κ)
        (s : Fin N → LatticeIndex) (D d : ℝ) (E : M3),
        0 ≤ D → 0 < d → IsStrainRate E → S.IsClustered cl s D d →
        ∃ (u : E3 → E3) (V : Fin N → E3),
          ContDiff ℝ 1 u ∧ IsPer S.b u ∧
          (∀ x, (jacobian u x).trace = 0) ∧
          (∀ x, strainSq E (jacobian u x) ≤ C * (1 + D / d) ^ 4 * frob E E) ∧
          ∀ i, ∀ x ∈ S.ball i, u x = V i - mulV E x := by
  classical
  obtain ⟨C, hC, hext⟩ := single_cluster_extension
  refine ⟨C, hC, ?_⟩
  intro N S κ cl s D d E hD hd hE hcl
  let K := S.liftedCluster cl s
  have he (a : κ) :
      ∃ (u : E3 → E3) (v : E3),
        ContDiff ℝ 1 u ∧
        (∀ x, (jacobian u x).trace = 0) ∧
        (∀ x, strainSq E (jacobian u x) ≤ C * (1 + D / d) ^ 4 * frob E E) ∧
        (∀ x ∈ K a, u x = v - mulV E x) ∧
        (∀ x, (∀ y ∈ K a, d / 3 ≤ dist x y) → u x = 0) :=
    hext (K a) D d E hD hd hE (S.liftedCluster_diam cl s hcl a)
  choose U V hU using he
  have hb₀ : strainSq E 0 ≤ C * (1 + D / d) ^ 4 * frob E E := by
    have h₁ : 1 ≤ 1 + D / d := le_add_of_nonneg_right (div_nonneg hD hd.le)
    have h₂ : 1 ≤ (1 + D / d) ^ 4 := one_le_pow₀ h₁
    have h₃ := one_le_mul_of_one_le_of_one_le hC h₂
    unfold strainSq
    rw [add_zero, symPart_of_symm hE]
    exact le_mul_of_one_le_left hE.ne_zero.le h₃
  obtain ⟨u, hu, hp, hdiv, hb, hmatch⟩ :=
    assemble_extensions S.b K U E d (C * (1 + D / d) ^ 4 * frob E E)
      hd (S.liftedCluster_sep cl s hcl)
      (fun a => (hU a).1)
      (fun a => (hU a).2.1)
      (fun a => (hU a).2.2.1)
      hb₀ (fun a => (hU a).2.2.2.2)
  refine ⟨u, fun i => V (cl i) - mulV E (latticeVec S.b (s i)),
    hu, hp, hdiv, hb, ?_⟩
  intro i x hx
  have hx' := S.liftedCluster_mem cl s i hx
  rw [← hp (s i) x, hmatch (cl i) _ hx', (hU (cl i)).2.2.2.1 _ hx', mulV_add',
    add_comm (mulV E x), ← sub_sub]
/-- The viscosity of separated clusters stays bounded: with one universal constant,
`μ_eff ≤ C₀ (1 + D/d)⁴ μ₀`, for all numbers of spheres, all gaps inside the clusters, all radii and all
slip lengths. -/
theorem thm2_iv_clusters :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {N : ℕ} (S : SphereCell N) {κ : Type} (cl : Fin N → κ)
      (s : Fin N → Fin 3 → ℤ) (D d μ : ℝ) (sl : Fin N → ℝ) (E : M3) (ut : E3 → E3) (Gt : E3 → M3)
      (tr : Fin N → E3 → E3) (Vel om : Fin N → E3),
      0 ≤ D → 0 < d → 0 < μ → (∀ i, 0 ≤ sl i) → IsStrainRate E → S.IsClustered cl s D d →
      S.IsSlipFlow μ sl E ut Gt tr Vel om →
      S.slipViscosity μ sl E Gt tr Vel om ≤ C₀ * (1 + D / d) ^ 4 * μ := by
  obtain ⟨C, hC, htrial⟩ := clustered_smooth_trial
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C, hC', ?_⟩
  intro N S κ cl s D d μ sl E ut Gt tr Vel om hD hd hμ hsl hE hcl hs
  obtain ⟨u, V, hu, hp, hdiv, hb, hr⟩ := htrial S cl s D d E hD hd hE hcl
  obtain ⟨v, tr', W, ht, hz⟩ := S.normalize_trial hu hp hdiv hr sl
  have hmin := S.slip_minimal_of_trial hμ hsl hs ht hz
  have hB : 0 ≤ C * (1 + D / d) ^ 4 * frob E E :=
    mul_nonneg (mul_nonneg hC'.le (by positivity)) hE.ne_zero.le
  have hupper := S.dissip_upper hμ hB ht.field.l2_G hb
  have hden : 0 < 2 * frob E E * S.V :=
    mul_pos (mul_pos (by norm_num) hE.ne_zero) S.V_pos
  unfold SphereCell.slipViscosity
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ dissip μ S.fluid (fun x => E + jacobian u x) := hmin
    _ ≤ S.V * (2 * μ * (C * (1 + D / d) ^ 4 * frob E E)) := hupper
    _ = C * (1 + D / d) ^ 4 * μ * (2 * frob E E * S.V) := by ring
end SuspensionViscosity