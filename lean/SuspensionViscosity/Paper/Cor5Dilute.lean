-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Cor5LeesEdwards
public import SuspensionViscosity.Paper.Thm5Dilute
public import SuspensionViscosity.Proofs.Lattice
/-!
# Corollary 6 to Theorem 5: dilute spheres in a sheared periodic cell

Eq. (2.34) for the sheared periodic cell. The spheres have pairwise disjoint shells, also for all periodic
images, and near every sphere the relative convective force is close to that of an isolated sphere.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
private theorem cell_shell_open (a L : ℝ) : IsOpen (shell a L) := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
private theorem cell_shell_subset (a L : ℝ) :
    shell a L ⊆ Metric.closedBall (0 : E3) (L * a) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2.le
private theorem cell_shell_bounded (a L : ℝ) : Bornology.IsBounded (shell a L) :=
  Metric.isBounded_closedBall.subset (cell_shell_subset a L)
private def cell_Separated {α : Type} (d : α → E3) (r : ℝ) : Prop :=
  ∀ p q, p ≠ q → 2 * r ≤ ‖d q - d p‖
private theorem cell_separated_unique {α : Type} {d : α → E3} {r : ℝ}
    (hd : cell_Separated d r) {p q : α} {x : E3}
    (hp : ‖x - d p‖ < r) (hq : ‖x - d q‖ < r) : p = q := by
  by_contra h
  have h₁ := hd p q h
  have h₂ : ‖d q - d p‖ ≤ ‖x - d q‖ + ‖x - d p‖ := by
    rw [norm_sub_rev x (d q)]
    simpa only [dist_eq_norm] using dist_triangle (d q) x (d p)
  linarith
private def cell_patch {α V : Type} [Zero V] (d : α → E3) (a L : ℝ)
    (u : E3 → V) (x : E3) : V := by
  classical
  exact if h : ∃ p, x - d p ∈ shell a L then u (x - d h.choose) else 0
private theorem cell_patch_on {α V : Type} [Zero V] {d : α → E3} {a L : ℝ}
    (hd : cell_Separated d (L * a)) (u : E3 → V) {x : E3} {p : α}
    (hp : x - d p ∈ shell a L) :
    cell_patch d a L u x = u (x - d p) := by
  classical
  have h : ∃ q, x - d q ∈ shell a L := ⟨p, hp⟩
  have he : h.choose = p :=
    cell_separated_unique hd h.choose_spec.2 hp.2
  unfold cell_patch
  rw [dif_pos h, he]
private theorem cell_patch_off {α V : Type} [Zero V] {d : α → E3} {a L : ℝ}
    (u : E3 → V) {x : E3} (h : ¬∃ p, x - d p ∈ shell a L) :
    cell_patch d a L u x = 0 := by
  classical
  unfold cell_patch
  rw [dif_neg h]
private theorem cell_patch_sum {α V : Type} [AddCommMonoid V] {d : α → E3}
    {a L : ℝ} (hd : cell_Separated d (L * a)) (u : E3 → V)
    (t : Finset α) (x : E3)
    (ht : ∀ p, x - d p ∈ shell a L → p ∈ t)
    (hz : ∀ p, x - d p ∉ shell a L → u (x - d p) = 0) :
    (∑ p ∈ t, u (x - d p)) = cell_patch d a L u x := by
  classical
  by_cases h : ∃ p, x - d p ∈ shell a L
  · obtain ⟨p, hp⟩ := h
    rw [cell_patch_on hd u hp]
    exact Finset.sum_eq_single_of_mem p (ht p hp) fun q _ hqp =>
      hz q fun hq => hqp (cell_separated_unique hd hq.2 hp.2)
  · rw [cell_patch_off u h]
    exact Finset.sum_eq_zero fun p _ => hz p fun hp => h ⟨p, hp⟩
private theorem cell_finite_near_compact {α : Type} {d : α → E3} {r : ℝ}
    (hr : 0 < r) (hd : cell_Separated d r) (C : Set E3) (hC : IsCompact C) :
    ∃ t : Finset α, ∀ x ∈ C, ∀ p, ‖x - d p‖ < r → p ∈ t := by
  classical
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E3)
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : E3) (R + r)).elim_finite_subcover
    (fun z : E3 => Metric.ball z r) (fun _ => Metric.isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, Metric.mem_ball_self hr⟩)
  let U : E3 → Set α := fun z => {p | ‖z - d p‖ < r}
  have hu : ∀ z, (U z).Finite := by
    intro z
    have hsub : (U z).Subsingleton := by
      intro p hp q hq
      exact cell_separated_unique hd hp hq
    exact hsub.finite
  have hfin : (⋃ z ∈ (s : Set E3), U z).Finite :=
    s.finite_toSet.biUnion fun z _ => hu z
  refine ⟨hfin.toFinset, ?_⟩
  intro x hx p hp
  have hxR := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxR
  have hpR : d p ∈ Metric.closedBall (0 : E3) (R + r) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := dist_triangle (d p) x (0 : E3)
    simp only [dist_eq_norm, sub_zero] at ht
    rw [norm_sub_rev (d p) x] at ht
    linarith
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hpR)
  obtain ⟨hzs, hzp⟩ := mem_iUnion.mp hz
  rw [Set.Finite.mem_toFinset]
  refine mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, ?_⟩⟩
  change ‖z - d p‖ < r
  rw [norm_sub_rev, ← dist_eq_norm]
  exact hzp
private theorem cell_shell_grad_zero {a L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) :
    ∀ᵐ x, x ∉ shell a L → G x = 0 := by
  let U : Set E3 := {x | ‖x‖ < a ∨ L * a < ‖x‖}
  have hU : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const continuous_norm)
  have hz : ∀ᵐ x ∂(volume.restrict U), w x = 0 + mulV 0 x := by
    filter_upwards [ae_restrict_of_ae hw.zero_off,
      ae_restrict_mem hU.measurableSet] with x hx hmem
    have hn : x ∉ shell a L := by
      intro hs
      rcases hmem with h | h
      · exact (not_lt_of_ge h.le) hs.1
      · exact (not_lt_of_ge h.le) hs.2
    rw [hx hn, zero_add]
    ext i
    simp [mulV]
  have hG := (ae_restrict_iff' hU.measurableSet).mp
    (hw.weak.eq_of_affine_on hU 0 0 hz)
  have hr (r : ℝ) : ∀ᵐ x : E3, ‖x‖ ≠ r := by
    simpa only [ae_iff, not_not, Metric.sphere, dist_zero_right] using
      Measure.addHaar_sphere (volume : Measure E3) (0 : E3) r
  filter_upwards [hG, hr a, hr (L * a)] with x hx h₁ h₂
  intro hn
  apply hx
  change ‖x‖ < a ∨ L * a < ‖x‖
  by_contra! h
  exact hn ⟨lt_of_le_of_ne h.1 h₁.symm, lt_of_le_of_ne h.2 h₂⟩
private def cell_WholeGrad (w : E3 → E3) (G : E3 → M3) : Prop :=
  IsWeakGrad w G ∧ (∀ i, MemLp (fun x => w x i) 2 volume) ∧
    (∀ i j, MemLp (fun x => G x i j) 2 volume)
private theorem cell_translate {S : Set E3} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma S w G) (c : E3) :
    cell_WholeGrad (fun x => w (x - c)) (fun x => G (x - c)) ∧
      ∀ p : E3 → Prop, (∀ᵐ x, p x) → ∀ᵐ x, p (x - c) := by
  have hm : MeasurePreserving (fun x : E3 => x - c) volume volume := by
    have he : (fun x : E3 => x - c) = (fun x => -c +ᵥ x) := by
      funext x
      rw [vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [he]
    exact measurePreserving_vadd (-c) (volume : Measure E3)
  have hu : ∀ i, MemLp (fun x => w (x - c) i) 2 volume :=
    fun i => (hw.l2_w i).comp_measurePreserving hm
  have hG : ∀ i j, MemLp (fun x => G (x - c) i j) 2 volume :=
    fun i j => (hw.l2_G i j).comp_measurePreserving hm
  refine ⟨⟨?_, hu, hG⟩, fun p hp => hm.quasiMeasurePreserving.ae hp⟩
  constructor
  · exact fun i => (hu i).locallyIntegrable (by norm_num)
  · exact fun i j => (hG i j).locallyIntegrable (by norm_num)
  · intro φ hφ hc i j
    have hφ' : ContDiff ℝ ∞ (fun x : E3 => φ (x + c)) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hc' : HasCompactSupport (fun x : E3 => φ (x + c)) := by
      simpa only [zero_sub, sub_neg_eq_add, add_comm c] using
        hasCompactSupport_reflect (hasCompactSupport_reflect hc c) (0 : E3)
    have hd (x : E3) :
        fderiv ℝ (fun y => φ (y + c)) x = fderiv ℝ φ (x + c) := by
      have h := (hφ.differentiable (by simp) (x + c)).hasFDerivAt
      exact (h.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const c)).fderiv
    have ht (f : E3 → ℝ) : (∫ x, f x) = ∫ x, f (x + c) := by
      have hs : Function.Surjective (fun x : E3 => c +ᵥ x) := by
        intro y
        exact ⟨y - c, by simp [vadd_eq_add]⟩
      have h := (measurePreserving_vadd c (volume : Measure E3)).setIntegral_image_emb
        (measurableEmbedding_const_vadd c) f univ
      rw [image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at h
      simpa only [Function.comp_def, vadd_eq_add, add_comm c] using h
    rw [ht (fun x => w (x - c) i * fderiv ℝ φ x (basisVec j)),
      ht (fun x => G (x - c) i j * φ x)]
    simpa only [hd, add_sub_cancel_right] using
      hw.weak.parts (fun x => φ (x + c)) hφ' hc' i j
private theorem cell_wholeGrad_sum {α : Type} {S : Set E3} {w : E3 → E3}
    {G : E3 → M3} (hw : IsH10Sigma S w G) (d : α → E3) (t : Finset α) :
    cell_WholeGrad (fun x => ∑ p ∈ t, w (x - d p))
      (fun x => ∑ p ∈ t, G (x - d p)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_, ?_, ?_⟩
    · simpa using hw.weak.smul 0
    · intro i
      simpa using (memLp_zero (α := E3) (E := ℝ) (μ := volume) (p := 2))
    · intro i j
      simpa using (memLp_zero (α := E3) (E := ℝ) (μ := volume) (p := 2))
  | @insert p t hp ih =>
    simp only [Finset.sum_insert hp]
    obtain ⟨h, _⟩ := cell_translate hw (d p)
    refine ⟨h.1.add ih.1, ?_, ?_⟩
    · intro i
      exact (h.2.1 i).add (ih.2.1 i)
    · intro i j
      exact (h.2.2 i j).add (ih.2.2 i j)
private theorem cell_patch_local {α : Type} [Countable α] {d : α → E3}
    {a L : ℝ} (hr : 0 < L * a) (hd : cell_Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G)
    (C : Set E3) (hC : IsCompact C) :
    ∃ u A, cell_WholeGrad u A ∧
      ∀ᵐ x, x ∈ C → u x = cell_patch d a L w x ∧ A x = cell_patch d a L G x := by
  classical
  obtain ⟨t, ht⟩ := cell_finite_near_compact hr hd C hC
  refine ⟨_, _, cell_wholeGrad_sum hw d t, ?_⟩
  have hwz : ∀ᵐ x, ∀ p, x - d p ∉ shell a L → w (x - d p) = 0 :=
    ae_all_iff.mpr fun p => (cell_translate hw (d p)).2 _ hw.zero_off
  have hGz : ∀ᵐ x, ∀ p, x - d p ∉ shell a L → G (x - d p) = 0 :=
    ae_all_iff.mpr fun p => (cell_translate hw (d p)).2 _ (cell_shell_grad_zero hw)
  filter_upwards [hwz, hGz] with x hxw hxG
  intro hx
  have htx : ∀ p, x - d p ∈ shell a L → p ∈ t :=
    fun p hp => ht x hx p hp.2
  exact ⟨cell_patch_sum hd w t x htx hxw, cell_patch_sum hd G t x htx hxG⟩
private theorem cell_patch_weak {α : Type} [Countable α] {d : α → E3}
    {a L : ℝ} (hr : 0 < L * a) (hd : cell_Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    IsWeakGrad (cell_patch d a L w) (cell_patch d a L G) := by
  constructor
  · intro i x
    obtain ⟨u, A, hu, he⟩ := cell_patch_local hr hd hw
      (Metric.closedBall x 1) (isCompact_closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    apply ((hu.1.locInt_u i).integrableOn_isCompact (isCompact_closedBall x 1)).congr
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_closedBall]
      with y hy hy'
    exact congrArg (fun v : E3 => v i) (hy hy').1
  · intro i j x
    obtain ⟨u, A, hu, he⟩ := cell_patch_local hr hd hw
      (Metric.closedBall x 1) (isCompact_closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    apply ((hu.1.locInt_G i j).integrableOn_isCompact (isCompact_closedBall x 1)).congr
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_closedBall]
      with y hy hy'
    exact congrArg (fun B : M3 => B i j) (hy hy').2
  · intro φ hφ hc i j
    let ψ := fun x => fderiv ℝ φ x (basisVec j)
    have hψ : HasCompactSupport ψ := hasCompactSupport_dirDeriv hc (basisVec j)
    obtain ⟨u, A, hu, he⟩ := cell_patch_local hr hd hw
      (tsupport φ ∪ tsupport ψ) (hc.union hψ)
    have hl : (∫ x, cell_patch d a L w x i * fderiv ℝ φ x (basisVec j)) =
        ∫ x, u x i * fderiv ℝ φ x (basisVec j) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases hz : ψ x = 0
      · change fderiv ℝ φ x (basisVec j) = 0 at hz
        simp [hz]
      · have hmem : x ∈ tsupport ψ := subset_closure hz
        rw [(hx (Or.inr hmem)).1]
    have hr' : (∫ x, cell_patch d a L G x i j * φ x) =
        ∫ x, A x i j * φ x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases hz : φ x = 0
      · simp [hz]
      · have hmem : x ∈ tsupport φ := subset_closure hz
        rw [(hx (Or.inl hmem)).2]
    rw [hl, hr']
    exact hu.1.parts φ hφ hc i j
private theorem cell_patch_div {α : Type} [Countable α] {d : α → E3}
    {a L : ℝ} (hd : cell_Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    IsSolenoidal (cell_patch d a L G) := by
  have hg : ∀ᵐ x, ∀ p, (G (x - d p)).trace = 0 :=
    ae_all_iff.mpr fun p => (cell_translate hw (d p)).2 _ hw.div
  filter_upwards [hg] with x hx
  by_cases h : ∃ p, x - d p ∈ shell a L
  · obtain ⟨p, hp⟩ := h
    rw [cell_patch_on hd G hp]
    exact hx p
  · rw [cell_patch_off G h]
    simp
private theorem cell_patch_l2 {α : Type} [Countable α] {d : α → E3}
    {a L : ℝ} (hr : 0 < L * a) (hd : cell_Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G)
    {D C : Set E3} (hD : MeasurableSet D) (hDC : D ⊆ C) (hC : IsCompact C) :
    (∀ i, MemLp (fun x => cell_patch d a L w x i) 2 (volume.restrict D)) ∧
      (∀ i j, MemLp (fun x => cell_patch d a L G x i j) 2 (volume.restrict D)) := by
  obtain ⟨u, A, hu, he⟩ := cell_patch_local hr hd hw C hC
  constructor
  · intro i
    refine (memLp_congr_ae ?_).mp ((hu.2.1 i).restrict D)
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hD] with x hx hxd
    exact congrArg (fun v : E3 => v i) (hx (hDC hxd)).1
  · intro i j
    refine (memLp_congr_ae ?_).mp ((hu.2.2 i j).restrict D)
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hD] with x hx hxd
    exact congrArg (fun B : M3 => B i j) (hx (hDC hxd)).2
private theorem cell_compact_cover (b : Module.Basis (Fin 3) ℝ E3) :
    ∃ C : Set E3, IsCompact C ∧ cell b ⊆ C := by
  refine ⟨Metric.closedBall (0 : E3) (∑ i, ‖b i‖), isCompact_closedBall _ _, ?_⟩
  intro x hx
  have hc : ∀ i, 0 ≤ b.repr x i ∧ b.repr x i < 1 := hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc i).2.le
private abbrev cell_Lattice (b : Module.Basis (Fin 3) ℝ E3) :=
  (Submodule.span ℤ (Set.range b)).toAddSubgroup
private abbrev cell_CopyIndex {N : ℕ} (S : BodyCell N) :=
  Fin N × cell_Lattice S.b
private def cell_copyCenter {N : ℕ} (S : BodyCell N) (p : cell_CopyIndex S) : E3 :=
  S.center p.1 + (p.2 : E3)
section Copies
open scoped Pointwise
variable {N : ℕ} (S : BodyCell N) {a L : ℝ}
private theorem cell_copy_separated
    (hsep : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * a) ≤ ‖S.center j + latticeVec S.b m - S.center i‖) :
    cell_Separated (cell_copyCenter S) (L * a) := by
  intro p q hpq
  obtain ⟨m, hm⟩ := exists_latticeVec (q.2 - p.2)
  change (q.2 : E3) - (p.2 : E3) = latticeVec S.b m at hm
  have hne : p.1 ≠ q.1 ∨ m ≠ 0 := by
    by_contra h
    push Not at h
    have hz : (q.2 : E3) - (p.2 : E3) = 0 := by
      rw [hm, h.2]
      simp [latticeVec]
    exact hpq (Prod.ext h.1 (Subtype.ext (sub_eq_zero.mp hz).symm))
  have he : cell_copyCenter S q - cell_copyCenter S p =
      S.center q.1 + latticeVec S.b m - S.center p.1 := by
    unfold cell_copyCenter
    rw [← hm]
    abel
  rw [he]
  exact hsep _ _ _ hne
private theorem cell_patch_periodic {V : Type} [Zero V]
    (hd : cell_Separated (cell_copyCenter S) (L * a)) (u : E3 → V) :
    IsPer S.b (cell_patch (cell_copyCenter S) a L u) := by
  intro m x
  let g : cell_Lattice S.b := ⟨latticeVec S.b m, latticeVec_mem m⟩
  have hadd (p : cell_CopyIndex S) :
      x + latticeVec S.b m - cell_copyCenter S (p.1, p.2 + g) =
        x - cell_copyCenter S p := by
    change x + latticeVec S.b m -
      (S.center p.1 + ((p.2 : E3) + latticeVec S.b m)) =
      x - (S.center p.1 + (p.2 : E3))
    abel
  have hsub (p : cell_CopyIndex S) :
      x - cell_copyCenter S (p.1, p.2 - g) =
        x + latticeVec S.b m - cell_copyCenter S p := by
    change x - (S.center p.1 + ((p.2 : E3) - latticeVec S.b m)) =
      x + latticeVec S.b m - (S.center p.1 + (p.2 : E3))
    abel
  by_cases h : ∃ p, x - cell_copyCenter S p ∈ shell a L
  · obtain ⟨p, hp⟩ := h
    have hp' : x + latticeVec S.b m - cell_copyCenter S (p.1, p.2 + g) ∈
        shell a L := by
      rw [hadd]
      exact hp
    rw [cell_patch_on hd u hp', cell_patch_on hd u hp, hadd]
  · have h' : ¬∃ p, x + latticeVec S.b m - cell_copyCenter S p ∈ shell a L := by
      rintro ⟨p, hp⟩
      apply h
      refine ⟨(p.1, p.2 - g), ?_⟩
      rw [hsub]
      exact hp
    rw [cell_patch_off u h', cell_patch_off u h]
private theorem cell_copy_not_solid (ha : 0 < a) (hL : 1 < L)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hd : cell_Separated (cell_copyCenter S) (L * a))
    {p : cell_CopyIndex S} {x : E3}
    (hp : x - cell_copyCenter S p ∈ shell a L) :
    x ∉ S.solid := by
  intro hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  obtain ⟨y, hy, rfl⟩ := hm
  rw [hball, Metric.mem_closedBall, dist_eq_norm] at hy
  let q : cell_CopyIndex S := (i, ⟨latticeVec S.b m, latticeVec_mem m⟩)
  have hq : ‖y + latticeVec S.b m - cell_copyCenter S q‖ ≤ a := by
    change ‖y + latticeVec S.b m - (S.center i + latticeVec S.b m)‖ ≤ a
    rw [add_sub_add_right_eq_sub]
    exact hy
  have hlt : a < L * a := by nlinarith
  have he := cell_separated_unique hd hp.2 (hq.trans_lt hlt)
  rw [← he] at hq
  exact (not_lt_of_ge hq) hp.1
private theorem cell_patch_zero (ha : 0 < a) (hL : 1 < L)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hd : cell_Separated (cell_copyCenter S) (L * a)) (w : E3 → E3)
    (i : Fin N) :
    ∀ᵐ x ∂(volume.restrict (S.B i)),
      cell_patch (cell_copyCenter S) a L w x = 0 + cross3 0 (x - S.center i) := by
  filter_upwards [ae_restrict_mem (S.compact i).isClosed.measurableSet] with x hx
  have hs : x ∈ S.solid := by
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨0, x, hx, ?_⟩⟩
    simp [latticeVec]
  have hoff : ¬∃ p, x - cell_copyCenter S p ∈ shell a L := by
    rintro ⟨p, hp⟩
    exact cell_copy_not_solid S ha hL hball hd hp hs
  rw [cell_patch_off w hoff, zero_add]
  ext k
  fin_cases k <;> simp [cross3]
private theorem cell_shell_field (ha : 0 < a) (hL : 1 < L)
    (hd : cell_Separated (cell_copyCenter S) (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    IsH1Per S.b (cell_patch (cell_copyCenter S) a L w)
      (cell_patch (cell_copyCenter S) a L G) := by
  have hr : 0 < L * a := mul_pos (by linarith) ha
  obtain ⟨C, hC, hsub⟩ := cell_compact_cover S.b
  obtain ⟨hw₂, hG₂⟩ := cell_patch_l2 hr hd hw measurableSet_cell hsub hC
  exact ⟨cell_patch_weak hr hd hw, cell_patch_periodic S hd w,
    cell_patch_periodic S hd G, hw₂, hG₂⟩
set_option maxHeartbeats 1000000 in
private theorem cell_unfold_shell_integral (ha : 0 < a) (hL : 1 < L)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hd : cell_Separated (cell_copyCenter S) (L * a))
    (F : E3 → ℝ) (g : Fin N → E3 → ℝ)
    (hg : ∀ i, IntegrableOn (g i) (shell a L) volume)
    (hon : ∀ (p : cell_CopyIndex S) x, x - cell_copyCenter S p ∈ shell a L →
      F x = g p.1 (x - cell_copyCenter S p))
    (hoff : ∀ x, (¬∃ p, x - cell_copyCenter S p ∈ shell a L) → F x = 0) :
    (∫ x in S.fluid, F x) = ∑ i, ∫ y in shell a L, g i y := by
  classical
  let B : Fin N → Set E3 := fun i => S.center i +ᵥ shell a L
  let U : Set E3 := ⋃ i, orbit (cell_Lattice S.b) (B i)
  have hB (i : Fin N) : MeasurableSet (B i) :=
    (cell_shell_open a L).measurableSet.const_vadd (S.center i)
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion fun i => measurableSet_orbit (hB i)
  have hmem (i : Fin N) (k : cell_Lattice S.b) (x : E3) :
      x ∈ k +ᵥ B i ↔ x - cell_copyCenter S (i, k) ∈ shell a L := by
    change x ∈ (fun y : E3 => (k : E3) + y) ''
      ((fun y : E3 => S.center i + y) '' shell a L) ↔
        x - (S.center i + (k : E3)) ∈ shell a L
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have he : (k : E3) + (S.center i + y) - (S.center i + (k : E3)) = y := by
        abel
      rwa [he]
    · intro hx
      refine ⟨_, ⟨_, hx, rfl⟩, ?_⟩
      change (k : E3) + (S.center i + (x - (S.center i + (k : E3)))) = x
      rw [← add_assoc, add_comm (k : E3), add_comm (S.center i + (k : E3)),
        sub_add_cancel]
  have hbase (i : Fin N) (x : E3) :
      x ∈ B i ↔ x - cell_copyCenter S (i, 0) ∈ shell a L := by
    simpa using hmem i 0 x
  have horbit (x : E3) :
      x ∈ U ↔ ∃ p, x - cell_copyCenter S p ∈ shell a L := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hi
      exact ⟨(i, k), (hmem i k x).mp hk⟩
    · rintro ⟨⟨i, k⟩, hp⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, (hmem i k x).mpr hp⟩⟩
  have hdis (i j : Fin N) (k : cell_Lattice S.b) (hne : i ≠ j ∨ k ≠ 0) :
      Disjoint (B i) (k +ᵥ B j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have he := cell_separated_unique hd
      ((hbase i x).mp hi).2 ((hmem j k x).mp hj).2
    rcases hne with h | h
    · exact h (congrArg Prod.fst he)
    · exact h (congrArg Prod.snd he).symm
  have hshift (p : cell_CopyIndex S) (k : cell_Lattice S.b) (x : E3)
      (hx : x - cell_copyCenter S p ∈ shell a L) :
      F (k +ᵥ x) = F x := by
    have he : (k +ᵥ x) - cell_copyCenter S (p.1, k + p.2) =
        x - cell_copyCenter S p := by
      change (k : E3) + x - (S.center p.1 + ((k : E3) + (p.2 : E3))) =
        x - (S.center p.1 + (p.2 : E3))
      rw [add_left_comm (S.center p.1) (k : E3), add_sub_add_left_eq_sub]
    have hx' : (k +ᵥ x) - cell_copyCenter S (p.1, k + p.2) ∈ shell a L := by
      rwa [he]
    rw [hon _ _ hx', hon _ _ hx, he]
  have hper (k : cell_Lattice S.b) (x : E3) : F (k +ᵥ x) = F x := by
    by_cases hx : ∃ p, x - cell_copyCenter S p ∈ shell a L
    · obtain ⟨p, hp⟩ := hx
      exact hshift p k x hp
    · by_cases hy : ∃ p, (k +ᵥ x) - cell_copyCenter S p ∈ shell a L
      · obtain ⟨p, hp⟩ := hy
        simpa only [neg_vadd_vadd] using (hshift p (-k) (k +ᵥ x) hp).symm
      · rw [hoff _ hy, hoff _ hx]
  have hpiece (i : Fin N) :
      IntegrableOn F (B i) volume ∧
        (∫ x in B i, F x) = ∫ y in shell a L, g i y := by
    have he : (F ∘ fun x => S.center i +ᵥ x) =ᵐ[volume.restrict (shell a L)] g i := by
      filter_upwards [ae_restrict_mem (cell_shell_open a L).measurableSet] with x hx
      have hdif : (S.center i +ᵥ x) - cell_copyCenter S (i, 0) = x := by
        simp [cell_copyCenter, vadd_eq_add]
      have hm : (S.center i +ᵥ x) - cell_copyCenter S (i, 0) ∈ shell a L := by
        rwa [hdif]
      change F (S.center i +ᵥ x) = g i x
      exact (hon (i, 0) (S.center i +ᵥ x) hm).trans (congrArg (g i) hdif)
    have hmp := measurePreserving_vadd (S.center i) (volume : Measure E3)
    have hemb : MeasurableEmbedding (fun x : E3 => S.center i +ᵥ x) :=
      measurableEmbedding_const_vadd (S.center i)
    constructor
    · exact (hmp.integrableOn_image hemb (f := F) (s := shell a L)).mpr
        ((hg i).congr he.symm)
    · exact (hmp.setIntegral_image_emb hemb F (shell a L)).trans (integral_congr_ae he)
  have he := setIntegral_orbits isAddFundamentalDomain_cell measurableSet_cell
    hB hdis hper (fun i => (hpiece i).1)
  have hfluid : MeasurableSet S.fluid := by
    apply measurableSet_cell.diff
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m =>
      ((S.compact i).image (continuous_id.add
        (continuous_const (y := latticeVec S.b m)))).measurableSet
  have hsub : cell S.b ∩ U ⊆ S.fluid := by
    intro x hx
    obtain ⟨p, hp⟩ := (horbit x).mp hx.2
    exact ⟨hx.1, cell_copy_not_solid S ha hL hball hd hp⟩
  calc
    _ = ∫ x in cell S.b ∩ U, F x := by
      rw [← integral_indicator hfluid,
        ← integral_indicator (measurableSet_cell.inter hU)]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ cell S.b ∩ U
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
      · rw [Set.indicator_of_notMem hx]
        by_cases hy : x ∈ S.fluid
        · rw [Set.indicator_of_mem hy]
          exact hoff x fun hp => hx ⟨hy.1, (horbit x).mpr hp⟩
        · rw [Set.indicator_of_notMem hy]
    _ = ∑ i, ∫ x in B i, F x := he.2
    _ = ∑ i, ∫ y in shell a L, g i y :=
      Finset.sum_congr rfl fun i _ => (hpiece i).2
end Copies
private theorem cell_shell_energy {a L μ : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) :
    (∫ x in shell a L, 2 * μ * frob (symPart (G x)) (symPart (G x))) =
      μ * gradSq G := by
  rw [← integral_indicator (cell_shell_open a L).measurableSet]
  calc
    _ = ∫ x, μ * (2 * frob (symPart (G x)) (symPart (G x))) := by
      apply integral_congr_ae
      filter_upwards [cell_shell_grad_zero hw] with x hx
      by_cases h : x ∈ shell a L
      · rw [Set.indicator_of_mem h]
        ring
      · rw [Set.indicator_of_notMem h, hx h]
        simp [symPart, frob]
    _ = μ * gradSq G := by
      rw [integral_const_mul, korn_identity (cell_shell_bounded a L) hw]
/-- Copies of one test field of the shell around all spheres of the cell and all their images: it vanishes on
the bodies, its dissipation is `N` times that of one copy, and its pairing with a periodic field is the sum
of the pairings in the shells. -/
theorem exists_shell_sum_cell {N : ℕ} (S : BodyCell N) {a L μ : ℝ} (ha : 0 < a) (hL : 1 < L) (hμ : 0 < μ)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hsep : ∀ (i j : Fin N) (m : Fin 3 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * a) ≤ ‖S.center j + latticeVec S.b m - S.center i‖)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    ∃ W K, S.IsRigTest W K (fun _ => 0) (fun _ => 0) ∧
      dissip μ S.fluid K = N * (μ * gradSq G) ∧
      ∀ f : E3 → E3, (∀ i, LocallyIntegrable (fun x => f x i) volume) → IsPer S.b f →
        (∀ i, IntegrableOn (fun x => ⟪f (S.center i + x), w x⟫) (shell a L) volume) →
        ∫ x in S.fluid, ⟪f x, W x⟫ = ∑ i, pairing (shell a L) (fun x => f (S.center i + x)) w := by
  have hd := cell_copy_separated S hsep
  let W := cell_patch (cell_copyCenter S) a L w
  let K := cell_patch (cell_copyCenter S) a L G
  refine ⟨W, K, ⟨cell_shell_field S ha hL hd hw, cell_patch_div hd hw,
    cell_patch_zero S ha hL hball hd w⟩, ?_, ?_⟩
  · have hG : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (shell a L)) :=
      fun i j => (hw.l2_G i j).restrict _
    have hi := integrableOn_frob_symPart hG hG
    let g := fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))
    have hg : IntegrableOn g (shell a L) volume := hi.const_mul _
    have he := cell_unfold_shell_integral S ha hL hball hd
      (fun x => 2 * μ * frob (symPart (K x)) (symPart (K x)))
      (fun _ => g) (fun _ => hg)
      (by
        intro p x hp
        dsimp [K, g]
        rw [cell_patch_on hd G hp])
      (by
        intro x hx
        dsimp [K]
        rw [cell_patch_off G hx]
        simp [symPart, frob])
    change (∫ x in S.fluid, 2 * μ * frob (symPart (K x)) (symPart (K x))) = _
    rw [he]
    simp [g, cell_shell_energy hw]
  · intro f _ hp hi
    unfold pairing
    apply cell_unfold_shell_integral S ha hL hball hd
      (fun x => ⟪f x, W x⟫) (fun i x => ⟪f (S.center i + x), w x⟫) hi
    · intro p x hx
      have he : (p.2 : E3) + (S.center p.1 + (x - cell_copyCenter S p)) = x := by
        unfold cell_copyCenter
        abel
      have hf := hp.vadd p.2 (S.center p.1 + (x - cell_copyCenter S p))
      change f ((p.2 : E3) + (S.center p.1 + (x - cell_copyCenter S p))) =
        f (S.center p.1 + (x - cell_copyCenter S p)) at hf
      rw [he] at hf
      dsimp [W]
      rw [cell_patch_on hd w hx, hf]
    · intro x hx
      dsimp [W]
      rw [cell_patch_off w hx, inner_zero_right]
private theorem cell_inner (x y : E3) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
private theorem cell_component_integrable {a L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) (i : Fin 3) :
    IntegrableOn (fun x => w x i) (shell a L) volume :=
  ((hw.weak.locInt_u i).integrableOn_isCompact
    (isCompact_closedBall (0 : E3) (L * a))).mono_set (cell_shell_subset a L)
private theorem cell_const_integrable {a L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) (v : E3) :
    IntegrableOn (fun x => ⟪v, w x⟫) (shell a L) volume := by
  simp only [cell_inner]
  have h : ∀ i, IntegrableOn (fun x => v i * w x i) (shell a L) volume :=
    fun i => (cell_component_integrable hw i).const_mul _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact (h 0).add ((h 1).add (h 2))
private theorem cell_const_pairing {a L : ℝ} (ha : 0 < a) (hL : 1 < L)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) (v : E3) :
    (∫ x in shell a L, ⟪v, w x⟫) = 0 := by
  let b : ContDiffBump (0 : E3) :=
    ⟨L * a + 1, L * a + 2, by nlinarith, by linarith⟩
  let T : E3 →L[ℝ] ℝ := innerSL ℝ v
  let φ : E3 → ℝ := fun x => b x * T x
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.mul T.contDiff
  have hc : HasCompactSupport φ := by
    apply IsCompact.of_isClosed_subset b.hasCompactSupport isClosed_closure
    apply closure_mono
    intro x hx
    change b x ≠ 0
    intro hz
    exact hx (by simp [φ, hz])
  have hd (x : E3) (hx : x ∈ shell a L) : fderiv ℝ φ x = T := by
    have hm : x ∈ Metric.ball (0 : E3) b.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖x‖ < L * a + 1
      exact hx.2.trans (lt_add_one _)
    have he : φ =ᶠ[𝓝 x] fun y => T y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
      simp only [φ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
    exact (T.hasFDerivAt.congr_of_eventuallyEq he).fderiv
  have hsum (f : Fin 3 → E3 → ℝ) (hf : ∀ i, Integrable (f i) volume) :
      (∫ x, ∑ i, f i x) = ∑ i, ∫ x, f i x := by
    exact integral_finsetSum _ (fun i _ => hf i)
  rw [← integral_indicator (cell_shell_open a L).measurableSet]
  calc
    _ = ∫ x, ∑ i, w x i * fderiv ℝ φ x (basisVec i) := by
      apply integral_congr_ae
      filter_upwards [hw.zero_off] with x hx
      by_cases h : x ∈ shell a L
      · rw [Set.indicator_of_mem h, hd x h]
        change T (w x) = ∑ i, w x i * T (basisVec i)
        conv_lhs => rw [← sum_smul_basisVec (w x)]
        simp only [map_sum, map_smul, smul_eq_mul]
      · rw [Set.indicator_of_notMem h, hx h]
        simp
    _ = -(∫ x, ∑ i, G x i i * φ x) := by
      rw [hsum (fun i x => w x i * fderiv ℝ φ x (basisVec i))
        (fun i => integrable_mul_test (hw.weak.locInt_u i)
          (continuous_dirDeriv hφ _) (hasCompactSupport_dirDeriv hc _)),
        hsum (fun i x => G x i i * φ x)
          (fun i => integrable_mul_test (hw.weak.locInt_G i i) hφ.continuous hc),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hw.weak.parts φ hφ hc i i
    _ = 0 := by
      rw [neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [hw.div] with x hx
      rw [← Finset.sum_mul]
      change (G x).trace * φ x = 0
      rw [hx, zero_mul]
private theorem cell_dilation {a : ℝ} (ha : 0 < a) :
    (∀ f : E3 → ℝ, (∫ x, f x) = a ^ 3 * ∫ x, f (a • x)) ∧
    (∀ f : E3 → ℝ, MemLp f 2 volume → MemLp (fun x => f (a⁻¹ • x)) 2 volume) ∧
    (∀ p : E3 → Prop, (∀ᵐ x, p x) → ∀ᵐ x, p (a⁻¹ • x)) := by
  let e : E3 ≃ᵐ E3 :=
    { toFun := fun x => a⁻¹ • x
      invFun := fun x => a • x
      left_inv := fun x => smul_inv_smul₀ ha.ne' x
      right_inv := fun x => inv_smul_smul₀ ha.ne' x
      measurable_toFun := by
        change Measurable (fun x : E3 => a⁻¹ • x)
        exact measurable_const_smul a⁻¹
      measurable_invFun := by
        change Measurable (fun x : E3 => a • x)
        exact measurable_const_smul a }
  have hm : Measure.map e volume = ENNReal.ofReal (a ^ 3) • (volume : Measure E3) := by
    change Measure.map (fun x : E3 => a⁻¹ • x) volume = _
    rw [Measure.map_addHaar_smul _ (inv_ne_zero ha.ne')]
    simp [abs_of_pos ha, abs_of_pos (pow_pos ha 3)]
  refine ⟨?_, ?_, ?_⟩
  · intro f
    calc
      _ = ∫ x, f (a • e x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => congrArg f (smul_inv_smul₀ ha.ne' x).symm
      _ = ∫ x, f (a • x) ∂Measure.map e volume :=
        (e.measurableEmbedding.integral_map (fun x => f (a • x))).symm
      _ = _ := by
        rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro f hf
    have hf' : MemLp f 2 (Measure.map e volume) := by
      rw [hm]
      exact hf.smul_measure ENNReal.ofReal_ne_top
    exact hf'.comp_of_map e.measurable.aemeasurable
  · intro p hp
    rw [ae_iff] at hp ⊢
    change volume ((fun x : E3 => a⁻¹ • x) ⁻¹' {x | ¬ p x}) = 0
    rw [Measure.addHaar_preimage_smul volume (inv_ne_zero ha.ne'), hp, mul_zero]
private theorem cell_shell_scale {a L : ℝ} (ha : 0 < a) (x : E3) :
    a • x ∈ shell a L ↔ x ∈ shell 1 L := by
  change (a < ‖a • x‖ ∧ ‖a • x‖ < L * a) ↔ (1 < ‖x‖ ∧ ‖x‖ < L * 1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_one, mul_comm a]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨lt_of_mul_lt_mul_right (by simpa using h₁ : 1 * a < ‖x‖ * a) ha.le,
      lt_of_mul_lt_mul_right h₂ ha.le⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa using mul_lt_mul_of_pos_right h₁ ha, mul_lt_mul_of_pos_right h₂ ha⟩
private theorem cell_uIso_scale {a γ : ℝ} (ha : 0 < a) (x : E3) :
    uIso γ a (a • x) = (γ * a) • uIso 1 1 x := by
  by_cases hx : x = 0
  · simp [hx, uIso]
  have hn := norm_pos_iff.mpr hx
  ext i
  simp [uIso, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  field_simp
  <;> ring
private theorem cell_uIso_diff (γ a : ℝ) {x : E3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (uIso γ a) x := by
  have hn := norm_pos_iff.mpr hx
  have hid : DifferentiableAt ℝ (fun y : E3 => y) x := differentiableAt_id
  have hd : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x := by
    first
    | exact hid.norm hx
    | exact hid.norm ℝ hx
    | exact differentiableAt_norm ℝ hx
  have hcoord (i : Fin 3) : DifferentiableAt ℝ (fun y : E3 => y i) x := by
    let p : E3 →L[ℝ] ℝ := innerSL ℝ (basisVec i)
    have he : (fun y : E3 => y i) = (fun y => p y) := by
      funext y
      change y i = ⟪basisVec i, y⟫
      simp [cell_inner, basisVec]
    rw [he]
    exact p.hasFDerivAt.differentiableAt
  have hc (b : ℝ) : DifferentiableAt ℝ (fun _ : E3 => b) x := by fun_prop
  have hv (i : Fin 3) : DifferentiableAt ℝ (fun _ : E3 => basisVec i) x := by fun_prop
  have hxy := (hcoord 0).mul (hcoord 1)
  have h₁ := (hcoord 1).smul (hv 0)
  have h₀ := (hcoord 0).smul (hv 1)
  have hquot {f g : E3 → ℝ} (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
      DifferentiableAt ℝ (fun y => f y / g y) x := by
    have hi : DifferentiableAt ℝ (fun z : ℝ => z⁻¹) (g x) := by
      fun_prop (disch := exact hne)
    simp only [div_eq_mul_inv]
    exact hf.mul (hi.comp x hg)
  have h₅ := hquot ((hc (5 / 2 * a ^ 3)).mul hxy) (hd.pow 5)
    (by exact pow_ne_zero 5 hn.ne')
  have h₇ := hquot ((hc (5 / 2)).mul hxy) (hd.pow 7)
    (by exact pow_ne_zero 7 hn.ne')
  have h₂ := hquot (hc 1) ((hc 2).mul (hd.pow 5))
    (by exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 5 hn.ne'))
  unfold uIso
  exact (hc γ).smul ((h₁.sub (h₅.smul hid)).sub
    ((hc (a ^ 5)).smul ((h₂.smul (h₁.add h₀)).sub (h₇.smul hid))))
private theorem cell_convect_scale {a γ : ℝ} (ha : 0 < a) {x : E3} (hx : x ≠ 0) :
    convect (uIso γ a) (uIso γ a) (a • x) =
      (γ ^ 2 * a) • convect (uIso 1 1) (uIso 1 1) x := by
  let A : E3 →L[ℝ] E3 := a • ContinuousLinearMap.id ℝ E3
  have hd : DifferentiableAt ℝ (uIso γ a) (A x) :=
    cell_uIso_diff γ a (smul_ne_zero ha.ne' hx)
  have he : uIso γ a ∘ A = fun y => (γ * a) • uIso 1 1 y :=
    funext fun y => cell_uIso_scale ha y
  have hc := hd.hasFDerivAt.comp x A.hasFDerivAt
  rw [he] at hc
  have hu := hc.unique ((cell_uIso_diff 1 1 hx).hasFDerivAt.const_smul (γ * a))
  have hv := DFunLike.congr_fun hu (uIso 1 1 x)
  change fderiv ℝ (uIso γ a) (a • x) (a • uIso 1 1 x) =
    (γ * a) • fderiv ℝ (uIso 1 1) x (uIso 1 1 x) at hv
  unfold convect
  rw [cell_uIso_scale ha, mul_smul γ a, map_smul, hv, smul_smul]
  rw [← mul_assoc, ← sq]
private theorem cell_scaled_parts {a : ℝ} (ha : 0 < a)
    (hscale : ∀ f : E3 → ℝ, (∫ x, f x) = a ^ 3 * ∫ x, f (a • x))
    {w : E3 → E3} {G : E3 → M3} (hw : IsWeakGrad w G)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i j : Fin 3) :
    (∫ x, w (a⁻¹ • x) i * fderiv ℝ φ x (basisVec j)) =
      -∫ x, a⁻¹ * G (a⁻¹ • x) i j * φ x := by
  let A : E3 →L[ℝ] E3 := a • ContinuousLinearMap.id ℝ E3
  let ψ : E3 → ℝ := fun x => φ (a • x)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp A.contDiff
  have hcψ : HasCompactSupport ψ := by
    have him : IsCompact ((fun x : E3 => a⁻¹ • x) '' tsupport φ) :=
      IsCompact.image hc (by fun_prop)
    refine him.of_isClosed_subset (isClosed_tsupport ψ) ?_
    refine closure_minimal ?_ him.isClosed
    intro x hx
    exact ⟨a • x, subset_tsupport φ hx, inv_smul_smul₀ ha.ne' x⟩
  have hd (x : E3) : fderiv ℝ ψ x (basisVec j) =
      a * fderiv ℝ φ (a • x) (basisVec j) := by
    have ht := (hφ.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt
    change fderiv ℝ (φ ∘ A) x (basisVec j) = _
    rw [ht.fderiv]
    change fderiv ℝ φ (a • x) (a • basisVec j) = _
    rw [map_smul, smul_eq_mul]
  have he (x : E3) : w x i * fderiv ℝ ψ x (basisVec j) =
      a * (w x i * fderiv ℝ φ (a • x) (basisVec j)) := by
    rw [hd]
    ring
  have hh := hw.parts ψ hψ hcψ i j
  simp_rw [he] at hh
  rw [integral_const_mul] at hh
  simp only [ψ] at hh
  rw [hscale (fun x => w (a⁻¹ • x) i * fderiv ℝ φ x (basisVec j)),
    hscale (fun x => a⁻¹ * G (a⁻¹ • x) i j * φ x)]
  simp only [inv_smul_smul₀ ha.ne', mul_assoc a⁻¹, integral_const_mul]
  rw [← mul_neg, ← mul_neg, ← hh, inv_mul_cancel_left₀ ha.ne']
private theorem cell_rescale {a L ρ γ : ℝ} (ha : 0 < a)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell 1 L) w G) :
    ∃ K, IsH10Sigma (shell a L) (fun x => w (a⁻¹ • x)) K ∧
      gradSq K = a * gradSq G ∧
      pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x)
        (fun x => w (a⁻¹ • x)) =
        ρ * γ ^ 2 * a ^ 4 * pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) w := by
  obtain ⟨hscale, hlp, hae⟩ := cell_dilation ha
  let K : E3 → M3 := fun x => a⁻¹ • G (a⁻¹ • x)
  have hw₂ (i : Fin 3) : MemLp (fun x => w (a⁻¹ • x) i) 2 volume :=
    hlp _ (hw.l2_w i)
  have hK₂ (i j : Fin 3) : MemLp (fun x => K x i j) 2 volume :=
    (hlp _ (hw.l2_G i j)).const_mul a⁻¹
  refine ⟨K, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, hw₂, hK₂, ?_⟩
    · exact fun i => (hw₂ i).locallyIntegrable (by norm_num)
    · exact fun i j => (hK₂ i j).locallyIntegrable (by norm_num)
    · exact fun φ hφ hc i j => cell_scaled_parts ha hscale hw.weak φ hφ hc i j
    · filter_upwards [hae _ hw.zero_off] with x hx
      intro hn
      apply hx
      intro hy
      apply hn
      simpa only [smul_inv_smul₀ ha.ne'] using
        (cell_shell_scale (L := L) ha (a⁻¹ • x)).mpr hy
    · filter_upwards [hae (fun x => (G x).trace = 0) hw.div] with x hx
      change (a⁻¹ • G (a⁻¹ • x)).trace = 0
      rw [Matrix.trace_smul, hx, smul_zero]
  · have hk (x : E3) : frob (K (a • x)) (K (a • x)) =
        (a⁻¹) ^ 2 * frob (G x) (G x) := by
      simp only [K, inv_smul_smul₀ ha.ne', frob, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold gradSq
    rw [hscale (fun x => frob (K x) (K x))]
    simp_rw [hk]
    rw [integral_const_mul]
    field_simp
    <;> ring
  · let f : E3 → ℝ := fun x =>
      ⟪ρ • convect (uIso γ a) (uIso γ a) x, w (a⁻¹ • x)⟫
    let g : E3 → ℝ := fun x => ⟪convect (uIso 1 1) (uIso 1 1) x, w x⟫
    have he (x : E3) : (shell a L).indicator f (a • x) =
        (ρ * (γ ^ 2 * a)) * (shell 1 L).indicator g x := by
      by_cases hx : x ∈ shell 1 L
      · have hx₀ : x ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hx.1)
        rw [Set.indicator_of_mem ((cell_shell_scale ha x).mpr hx),
          Set.indicator_of_mem hx]
        simp only [f, g, inv_smul_smul₀ ha.ne', cell_convect_scale ha hx₀,
          real_inner_smul_left]
        ring
      · rw [Set.indicator_of_notMem (mt (cell_shell_scale ha x).mp hx),
          Set.indicator_of_notMem hx, mul_zero]
    change (∫ x in shell a L, f x) = ρ * γ ^ 2 * a ^ 4 * ∫ x in shell 1 L, g x
    rw [← integral_indicator (cell_shell_open a L).measurableSet,
      ← integral_indicator (cell_shell_open 1 L).measurableSet,
      hscale ((shell a L).indicator f)]
    simp_rw [he]
    rw [integral_const_mul]
    ring
private theorem cell_unit_bounded {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, ∀ x ∈ shell 1 L, ‖wShell L x‖ ≤ C := by
  let K := Metric.closedBall (0 : E3) L ∩ {x : E3 | 1 ≤ ‖x‖}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E3) L).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (wShell L) K := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      have h' : 1 ≤ ‖x‖ := hx.2
      norm_num [h] at h'
    exact (wShell_contDiffAt L hx0).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, fun x hx => hC x ?_⟩
  refine ⟨?_, hx.1.le⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa using hx.2.le
-- Test the two unit-shell weak equations against each other's solutions.
private theorem cell_unit_energy {L : ℝ} (hL : 1 < L)
    {H : E3 → M3}
    (hv : IsH10Sigma (shell 1 L)
      (fun x => open Classical in if x ∈ shell 1 L then wShell L x else 0) H) :
    gradSq H = 4 * Real.pi / 3 * cInFull L := by
  classical
  let v : E3 → E3 := fun x => if x ∈ shell 1 L then wShell L x else 0
  let f := convect (uIso 1 1) (uIso 1 1)
  obtain ⟨u, G, hu, hG, hweak, _, heq⟩ :=
    thm5_iii_shell_optimum (ρ := 1) (γ := 1) (a := 1) (μ := 1)
      one_pos one_pos one_pos one_pos hL
  have hw (z : E3 → E3) (A : E3 → M3) (hz : IsH10Sigma (shell 1 L) z A) :
      (∫ x, frob (G x) (A x)) = pairing (shell 1 L) f z := by
    simpa only [one_mul, one_smul, f] using hweak z A hz
  have hwork : gradSq G = pairing (shell 1 L) f u := hw u G hu
  have he := (heq u G hu hG).mpr
    ⟨1, one_ne_zero, Eventually.of_forall fun x => by simp⟩
  simp only [one_smul, one_mul, one_pow, mul_one, div_one] at he
  change pairing (shell 1 L) f u ^ 2 / gradSq G =
    4 * Real.pi / 3 * cInFull L at he
  rw [← hwork, sq, mul_div_cancel_right₀ _ hG.ne'] at he
  calc
    gradSq H = pairing (shell 1 L) f v :=
      shell_weak_form (w := v) hL hv hv
    _ = ∫ x, frob (G x) (H x) := (hw v H hv).symm
    _ = ∫ x, frob (H x) (G x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [frob, mul_comm]
    _ = pairing (shell 1 L) f u := shell_weak_form (w := v) hL hv hu
    _ = gradSq G := hwork.symm
    _ = 4 * Real.pi / 3 * cInFull L := he
set_option maxHeartbeats 800000 in
private theorem cell_optimizer_bounded {ρ γ a μ L : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hμ : 0 < μ) (hL : 1 < L)
    {w : E3 → E3}
    (heq : ∀ v Gv, IsH10Sigma (shell a L) v Gv → 0 < gradSq Gv →
      (pairing (shell a L) (fun x => ρ • convect (uIso γ a) (uIso γ a) x) v ^ 2 /
          (μ * gradSq Gv) =
        4 * Real.pi / 3 * a ^ 3 * μ * γ ^ 2 * (ρ * γ * a ^ 2 / μ) ^ 2 * cInFull L ↔
      ∃ r : ℝ, r ≠ 0 ∧ v =ᵐ[volume] fun x => r • w x)) :
    ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (shell a L)), ∀ j, ‖w x j‖ ≤ C := by
  classical
  let v : E3 → E3 := fun x => if x ∈ shell 1 L then wShell L x else 0
  obtain ⟨H, hv⟩ : ∃ H, IsH10Sigma (shell 1 L) v H := wShell_mem hL
  have hval := cell_unit_energy hL hv
  have hwork : gradSq H =
      pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) v :=
    shell_weak_form (w := v) hL hv hv
  obtain ⟨K, hK, henergy, hpair⟩ := cell_rescale (ρ := ρ) (γ := γ) ha hv
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  have hKpos : 0 < gradSq K := by
    rw [henergy, hval]
    positivity
  obtain ⟨r, hr, hrw⟩ := (heq _ K hK hKpos).mp (by
    rw [hpair, ← hwork, henergy, hval]
    field_simp
    <;> ring)
  obtain ⟨C, hC⟩ := cell_unit_bounded hL
  have hcoord (z : E3) (j : Fin 3) : ‖z j‖ ≤ ‖z‖ := by
    simpa [cell_inner, basisVec] using
      (norm_inner_le_norm (𝕜 := ℝ) (basisVec j) z)
  refine ⟨C / ‖r‖, ?_⟩
  filter_upwards [ae_restrict_of_ae hrw,
    ae_restrict_mem (cell_shell_open a L).measurableSet] with x hx hmem
  intro j
  have hy : a⁻¹ • x ∈ shell 1 L := by
    apply (cell_shell_scale ha _).mp
    rwa [smul_inv_smul₀ ha.ne']
  have hb : ‖r • w x‖ ≤ C := by
    change v (a⁻¹ • x) = r • w x at hx
    rw [← hx]
    simpa only [v, if_pos hy] using hC _ hy
  apply (le_div_iff₀ (norm_pos_iff.mpr hr)).mpr
  rw [mul_comm, ← norm_mul]
  exact (hcoord (r • w x) j).trans hb
private theorem cell_inner_integrable {a L C : ℝ}
    {w f : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G)
    (hb : ∀ᵐ x ∂(volume.restrict (shell a L)), ∀ j, ‖w x j‖ ≤ C)
    (hf : ∀ j, IntegrableOn (fun x => f x j) (shell a L) volume) :
    IntegrableOn (fun x => ⟪f x, w x⟫) (shell a L) volume := by
  have h : ∀ j, IntegrableOn (fun x => f x j * w x j) (shell a L) volume := by
    intro j
    apply ((hf j).norm.mul_const C).mono'
    · exact (hf j).aestronglyMeasurable.mul
        ((hw.l2_w j).restrict (shell a L)).aestronglyMeasurable
    · filter_upwards [hb] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
  simp only [cell_inner, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact (h 0).add ((h 1).add (h 2))
private theorem cell_local_translate {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (y : E3) (a L : ℝ) :
    IntegrableOn (fun x => f (y + x)) (shell a L) volume := by
  let K := (fun x : E3 => y + x) '' Metric.closedBall (0 : E3) (L * a)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E3) (L * a)).image (continuous_const.add continuous_id)
  have ht : IntegrableOn (fun x => f (y + x))
      (Metric.closedBall (0 : E3) (L * a)) volume :=
    ((measurePreserving_vadd y (volume : Measure E3)).integrableOn_image
      (measurableEmbedding_const_vadd y) (f := f)
      (s := Metric.closedBall (0 : E3) (L * a))).mp (hf.integrableOn_isCompact hK)
  exact ht.mono_set (cell_shell_subset a L)
private theorem cell_periodic_local {b : Module.Basis (Fin 3) ℝ E3}
    {f : E3 → ℝ} (hf : IntegrableOn f (cell b) volume) (hp : IsPer b f) :
    LocallyIntegrable f volume := by
  let z := b.equivFun.symm (fun _ => (1 / 2 : ℝ))
  have hz (i : Fin 3) : b.equivFun z i = 1 / 2 := by
    exact congrFun (b.equivFun.apply_symm_apply (fun _ => (1 / 2 : ℝ))) i
  have hc : Continuous (fun x : E3 => b.equivFun x) :=
    b.equivFun.toLinearMap.continuous_of_finiteDimensional
  have hzn : cell b ∈ 𝓝 z := by
    have h : ∀ᶠ y in 𝓝 z, ∀ i, b.equivFun y i ∈ Ioo (0 : ℝ) 1 := by
      refine eventually_all.mpr fun i => ?_
      have hi : Ioo (0 : ℝ) 1 ∈ 𝓝 (b.equivFun z i) := by
        apply isOpen_Ioo.mem_nhds
        rw [hz]
        norm_num
      exact ((continuous_apply i).comp hc).tendsto z hi
    exact h.mono fun y hy i => ⟨(hy i).1.le, (hy i).2⟩
  intro x
  let v := x - z
  let D := (fun y => v +ᵥ y) '' cell b
  have hi : IntegrableOn f D volume := by
    apply ((measurePreserving_vadd v (volume : Measure E3)).integrableOn_image
      (measurableEmbedding_const_vadd v) (f := f) (s := cell b)).mpr
    simpa only [Function.comp_def, vadd_eq_add, add_comm v] using
      hp.integrableOn_add hf v
  refine ⟨D, ?_, hi⟩
  have ht : Tendsto (fun y : E3 => y - v) (𝓝 x) (𝓝 z) := by
    have he : x - v = z := by
      unfold v
      abel
    have h : Continuous (fun y : E3 => y - v) := continuous_id.sub continuous_const
    simpa only [he] using h.tendsto x
  filter_upwards [ht hzn] with y hy
  exact ⟨y - v, hy, by simp [vadd_eq_add]⟩
private theorem cell_periodic_l2 {b : Module.Basis (Fin 3) ℝ E3}
    {f : E3 → ℝ} (hf : MemLp f 2 (volume.restrict (cell b))) (hp : IsPer b f)
    (c : E3) (a L : ℝ) :
    MemLp (fun x => f (c + x)) 2 (volume.restrict (shell a L)) := by
  have hi := cell_periodic_local (MemLp.integrableOn_cell hf) hp
  have hi₂ : IntegrableOn (fun x => f x ^ 2) (cell b) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hl₂ := cell_periodic_local hi₂ (hp.comp (fun y => y ^ 2))
  exact (memLp_two_iff_integrable_sq
    (cell_local_translate hi c a L).aestronglyMeasurable).mpr
      (cell_local_translate hl₂ c a L)
private theorem cell_continuous_l2 {f : E3 → ℝ} (hf : Continuous f) (a L : ℝ) :
    MemLp f 2 (volume.restrict (shell a L)) := by
  have hK := isCompact_closedBall (0 : E3) (L * a)
  haveI : IsFiniteMeasure (volume.restrict (shell a L)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono (μ := volume) (cell_shell_subset a L)).trans_lt
        hK.measure_lt_top).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (cell_shell_open a L).measurableSet] with x hx
  exact hC x (cell_shell_subset a L hx)
private theorem cell_pairing_estimate {a L e : ℝ} (ha : 0 < a) (hL : 1 < L)
    {w f g u : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G)
    (d : E3)
    (hf : IntegrableOn (fun x => ⟪f x, w x⟫) (shell a L) volume)
    (hg : IntegrableOn (fun x => ⟪g x, w x⟫) (shell a L) volume)
    (hu : IntegrableOn (fun x => ⟪u x, w x⟫) (shell a L) volume)
    (h₁ : DualNormLe (shell a L) (fun x => u x - g x) e)
    (h₂ : DualNormLe (shell a L) (fun x => f x - d - u x) e) :
    pairing (shell a L) g w - 2 * e * Real.sqrt (gradSq G) ≤
      pairing (shell a L) f w := by
  have h₁' := (abs_le.mp (h₁ w G hw)).1
  have h₂' := (abs_le.mp (h₂ w G hw)).1
  have hd := cell_const_integrable hw d
  unfold pairing at *
  simp only [inner_sub_left] at h₁' h₂'
  rw [integral_sub hu hg] at h₁'
  have hfd : IntegrableOn (fun x => ⟪f x, w x⟫ - ⟪d, w x⟫)
      (shell a L) volume := hf.sub hd
  rw [integral_sub hfd hu, integral_sub hf hd,
    cell_const_pairing ha hL hw d] at h₂'
  linarith
private theorem cell_pairing_smul (S : Set E3) (ρ : ℝ) (f w : E3 → E3) :
    pairing S (fun x => ρ • f x) w = ρ * pairing S f w := by
  simp only [pairing, real_inner_smul_left, integral_const_mul]
private theorem cell_square_bound {n B c z I D : ℝ}
    (hn : 0 < n) (hB : 0 < B) (hc : 0 < c) (hD : 0 ≤ D)
    (hi : n * (B * Real.sqrt c * z) ≤ I)
    (hd : I ^ 2 ≤ D * (n * (B * c))) :
    n * B * max z 0 ^ 2 ≤ D := by
  by_cases hz : z ≤ 0
  · rw [max_eq_right hz]
    simpa using hD
  · have hz' : 0 < z := lt_of_not_ge hz
    rw [max_eq_left hz'.le]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ n * (B * Real.sqrt c * z)) hi 2
    apply le_of_mul_le_mul_right _ (by positivity : 0 < n * (B * c))
    calc
      n * B * z ^ 2 * (n * (B * c)) =
          (n * (B * Real.sqrt c * z)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le]
            ring
      _ ≤ I ^ 2 := hsq
      _ ≤ D * (n * (B * c)) := hd
private theorem cell_average_lower {f : ℝ → ℝ} {A D : ℝ}
    (hi : ∀ T, IntervalIntegrable f volume 0 T)
    (hD : HasLongTimeAverage f D) (hA : ∀ᵐ t, A ≤ f t) :
    A ≤ D := by
  unfold HasLongTimeAverage at hD
  apply ge_of_tendsto hD
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hc : IntervalIntegrable (fun _ : ℝ => A) volume 0 T :=
    intervalIntegrable_const
  have he : (∫ _t in (0 : ℝ)..T, A) ≤ ∫ t in (0 : ℝ)..T, f t := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact integral_mono_ae hc.1 (hi T).1 (ae_restrict_of_ae hA)
  calc
    A = T⁻¹ * ∫ _t in (0 : ℝ)..T, A := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul, ← mul_assoc, hT.ne']
    _ ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, f t :=
      mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hT.le)
private theorem cell_ball_volume (x : E3) {a : ℝ} (ha : 0 < a) :
    vol (Metric.closedBall x a) = 4 * Real.pi / 3 * a ^ 3 := by
  unfold vol
  first
  | rw [EuclideanSpace.volume_closedBall_fin_three]
  | rw [Measure.addHaar_closedBall_eq_addHaar_ball,
      EuclideanSpace.volume_ball_fin_three]
  | have hg : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
        Real.Gamma_one_half_eq]
      ring
    have hp : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt Real.pi_pos.le]
    have hr : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_ofNat, hg, hp, hr]
  simp (disch := positivity) only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal]
  <;> field_simp
  <;> ring
private theorem cell_small_error {c d : ℝ} (hc : 0 < c) (hd : d < c) :
    ∃ η : ℝ, 0 < η ∧
      d ≤ max (Real.sqrt c - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 := by
  let s := Real.sqrt c
  let b := 2 * Real.sqrt (3 / (4 * Real.pi))
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hb : 0 < b := by
    unfold b
    positivity
  let η := (c - d) / (2 * s * b)
  have hη : 0 < η := div_pos (sub_pos.mpr hd) (by positivity)
  refine ⟨η, hη, ?_⟩
  have he : 2 * s * b * η = c - d := by
    unfold η
    field_simp
  have hs₂ : s ^ 2 = c := Real.sq_sqrt hc.le
  let m := max (s - b * η) 0
  have hm : s - b * η ≤ m := le_max_left _ _
  have hmul := mul_le_mul_of_nonneg_left hm hs.le
  change d ≤ m ^ 2
  nlinarith only [hs₂, he, hmul, sq_nonneg (m - s)]
namespace ShearedCellFlow
variable {N : ℕ} {ι : Type*} [Fintype ι] (F : ShearedCellFlow N ι)
private def cell_power (a : ℝ) : ℝ :=
  4 * Real.pi / 3 * a ^ 3 * F.μ * F.γ ^ 2 * F.Rep a ^ 2
private theorem cell_power_pos (hρ : 0 < F.ρf) {a : ℝ} (ha : 0 < a) :
    0 < F.cell_power a := by
  have hγ := F.γ_pos
  have hμ := F.μ_pos
  unfold cell_power Rep
  positivity
private theorem cell_mulV (x : E3) :
    mulV F.L x = (F.γ * x 1) • basisVec 0 := by
  ext i
  fin_cases i <;>
    simp [L, mulV, outer, basisVec, Fin.sum_univ_succ]
private theorem cell_acc_data {t : ℝ}
    (hu : IsH1Per (F.geo t).b (F.ut t) (F.Gt t))
    (hd : (∀ i, LocallyIntegrable (fun x => F.dut t x i) volume) ∧
      IsPer (F.geo t).b (F.dut t)) :
    (∀ i, LocallyIntegrable (fun x => F.acc t x i) volume) ∧
      IsPer (F.geo t).b (F.acc t) := by
  constructor
  · intro i
    have h : LocallyIntegrable
        (fun x => (F.γ * F.ut t x 1) * basisVec 0 i) volume := by
      intro x
      obtain ⟨s, hs, hi⟩ := hu.weak.locInt_u 1 x
      exact ⟨s, hs, (hi.const_mul F.γ).mul_const _⟩
    simp only [acc, cell_mulV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (hd.1 i).add h
  · intro m x
    unfold acc
    rw [hd.2 m x, hu.per_u m x]
private theorem cell_rel_integrable {t a L : ℝ}
    (hu : IsH1Per (F.geo t).b (F.ut t) (F.Gt t))
    (i : Fin N) (k : Fin 3) :
    IntegrableOn (fun x => F.relConvect t i x k) (shell a L) volume := by
  let c := (F.geo t).center i
  let A := fun x => F.L + F.Gt t (c + x)
  let v := fun x => mulV F.L (c + x) + F.ut t (c + x) - F.Vel t i
  have hA : ∀ j, MemLp (fun x => A x k j) 2 (volume.restrict (shell a L)) := by
    intro j
    have h₁ := cell_continuous_l2 (f := fun _ => F.L k j) continuous_const a L
    have h₂ := cell_periodic_l2 (hu.l2_G k j)
      (hu.per_G.comp (fun B => B k j)) c a L
    exact h₁.add h₂
  have hv : ∀ j, MemLp (fun x => v x j) 2 (volume.restrict (shell a L)) := by
    intro j
    have hc : Continuous (fun x : E3 => mulV F.L (c + x) j) := by
      simp only [cell_mulV, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
      fun_prop
    have h₁ := cell_continuous_l2 hc a L
    have h₂ := cell_periodic_l2 (hu.l2_u j)
      (hu.per_u.comp (fun y => y j)) c a L
    have h₃ := cell_continuous_l2 (f := fun _ => F.Vel t i j) continuous_const a L
    exact (h₁.add h₂).sub h₃
  have h : ∀ j, IntegrableOn (fun x => A x k j * v x j) (shell a L) volume :=
    fun j => (hA j).integrable_mul (hv j)
  change IntegrableOn (fun x => ∑ j, A x k j * v x j) (shell a L) volume
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact (h 0).add ((h 1).add (h 2))
private theorem cell_factor (hρ : 0 < F.ρf) {a D c : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hc : 0 < c)
    (he : F.μ * D = F.cell_power a * c) :
    F.ρf * (F.γ ^ 2 * a ^ (7 / 2 : ℝ)) * Real.sqrt D =
      F.cell_power a * Real.sqrt c * Real.sqrt (3 / (4 * Real.pi)) := by
  have hγ := F.γ_pos
  have hμ := F.μ_pos
  have hB := F.cell_power_pos hρ ha
  have hp : (a ^ (7 / 2 : ℝ)) ^ 2 = a ^ 7 := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  have hs : (F.ρf * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))) ^ 2 =
      F.cell_power a * F.μ * (3 / (4 * Real.pi)) := by
    rw [mul_pow, mul_pow, hp]
    unfold cell_power Rep
    field_simp
    <;> ring
  have hsq :
      (F.ρf * (F.γ ^ 2 * a ^ (7 / 2 : ℝ)) * Real.sqrt D) ^ 2 =
      (F.cell_power a * Real.sqrt c * Real.sqrt (3 / (4 * Real.pi))) ^ 2 := by
    calc
      _ = F.cell_power a * (F.μ * D) * (3 / (4 * Real.pi)) := by
        rw [mul_pow, hs, Real.sq_sqrt hD.le]
        ring
      _ = (F.cell_power a * Real.sqrt c * Real.sqrt (3 / (4 * Real.pi))) ^ 2 := by
        rw [he, mul_pow, mul_pow, Real.sq_sqrt hc.le,
          Real.sq_sqrt (by positivity : 0 ≤ 3 / (4 * Real.pi))]
        ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
private theorem cell_dual_bound :
    ∀ᵐ t, ∀ W K, (F.geo t).IsRigTest W K (fun _ => 0) (fun _ => 0) →
      (F.ρf * ∫ x in (F.geo t).fluid, ⟪F.acc t x, W x⟫) ^ 2 ≤
        F.viscIn t * dissip F.μ (F.geo t).fluid K := by
  filter_upwards [F.cor5_dual] with t ht
  intro W K hW
  have h := ht.2.1 W K (fun _ => 0) (fun _ => 0) hW
  simpa only [acc, inner_zero_right, add_zero, Finset.sum_const_zero,
    sub_zero, neg_sq, integral_const_mul] using h
private theorem cell_optimizer (hρ : 0 < F.ρf) {a L : ℝ} (ha : 0 < a) (hL : 1 < L) :
    ∃ w G, IsH10Sigma (shell a L) w G ∧ 0 < gradSq G ∧
      F.μ * gradSq G = F.cell_power a * cInFull L ∧
      F.ρf * pairing (shell a L) (convect (uIso F.γ a) (uIso F.γ a)) w =
        F.cell_power a * cInFull L ∧
      ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (shell a L)), ∀ j, ‖w x j‖ ≤ C := by
  obtain ⟨w, G, hw, hG, hweak, _, heq⟩ :=
    thm5_iii_shell_optimum hρ F.γ_pos ha F.μ_pos hL
  have hwork : F.μ * gradSq G =
      pairing (shell a L)
        (fun x => F.ρf • convect (uIso F.γ a) (uIso F.γ a) x) w :=
    hweak w G hw
  have he := (heq w G hw hG).2
    ⟨1, one_ne_zero, Filter.Eventually.of_forall fun x => by simp⟩
  have hpos := mul_pos F.μ_pos hG
  rw [← hwork, sq, mul_div_cancel_right₀ _ hpos.ne'] at he
  have he' : F.μ * gradSq G = F.cell_power a * cInFull L := he
  refine ⟨w, G, hw, hG, he', ?_,
    cell_optimizer_bounded hρ F.γ_pos ha F.μ_pos hL heq⟩
  rw [← cell_pairing_smul, ← hwork, he']
private theorem cell_local_work (hρ : 0 < F.ρf) {t a L η : ℝ}
    (ha : 0 < a) (hL : 1 < L)
    (hu : IsH1Per (F.geo t).b (F.ut t) (F.Gt t))
    (hac : ∀ k, LocallyIntegrable (fun x => F.acc t x k) volume)
    (i : Fin N)
    (hnear : DualNormLe (shell a L)
        (fun r => F.relConvect t i r - convect (uIso F.γ a) (uIso F.γ a) r)
        (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))) ∧
      DualNormLe (shell a L) (F.relUnsteady t i)
        (η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))))
    {w : E3 → E3} {G : E3 → M3} {C : ℝ}
    (hw : IsH10Sigma (shell a L) w G) (hG : 0 < gradSq G)
    (he : F.μ * gradSq G = F.cell_power a * cInFull L)
    (hp : F.ρf * pairing (shell a L) (convect (uIso F.γ a) (uIso F.γ a)) w =
      F.cell_power a * cInFull L)
    (hb : ∀ᵐ x ∂(volume.restrict (shell a L)), ∀ j, ‖w x j‖ ≤ C) :
    IntegrableOn (fun x => ⟪F.acc t ((F.geo t).center i + x), w x⟫) (shell a L) volume ∧
      F.cell_power a * Real.sqrt (cInFull L) *
        (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) ≤
      F.ρf * pairing (shell a L) (fun x => F.acc t ((F.geo t).center i + x)) w := by
  let f := fun x => F.acc t ((F.geo t).center i + x)
  let g := convect (uIso F.γ a) (uIso F.γ a)
  let e := η * (F.γ ^ 2 * a ^ (7 / 2 : ℝ))
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  have hB := F.cell_power_pos hρ ha
  have hf : IntegrableOn (fun x => ⟪f x, w x⟫) (shell a L) volume :=
    cell_inner_integrable hw hb fun j =>
      cell_local_translate (hac j) ((F.geo t).center i) a L
  have hg : IntegrableOn (fun x => ⟪g x, w x⟫) (shell a L) volume := by
    by_contra hn
    have hz : pairing (shell a L) g w = 0 := integral_undef hn
    change F.ρf * pairing (shell a L) g w = _ at hp
    rw [hz, mul_zero] at hp
    exact (mul_pos hB hc).ne' hp.symm
  have hu' : IntegrableOn (fun x => ⟪F.relConvect t i x, w x⟫) (shell a L) volume :=
    cell_inner_integrable hw hb (F.cell_rel_integrable hu i)
  have hest := cell_pairing_estimate ha hL hw
    (F.dVt t i + mulV F.L (F.Vt t i)) hf hg hu' hnear.1 hnear.2
  have hfac := F.cell_factor hρ ha hG hc he
  refine ⟨hf, ?_⟩
  change F.ρf * pairing (shell a L) g w = _ at hp
  calc
    _ = F.cell_power a * cInFull L -
        2 * η * (F.cell_power a * Real.sqrt (cInFull L) *
          Real.sqrt (3 / (4 * Real.pi))) := by
            nlinarith only [congrArg (fun x => F.cell_power a * x)
              (Real.sq_sqrt hc.le)]
    _ = F.ρf * (pairing (shell a L) g w - 2 * e * Real.sqrt (gradSq G)) := by
      rw [← hp, ← hfac]
      unfold e
      ring
    _ ≤ F.ρf * pairing (shell a L) f w :=
      mul_le_mul_of_nonneg_left hest hρ.le
set_option maxHeartbeats 800000 in
private theorem cell_instantaneous (hN : 0 < N) (hρ : 0 < F.ρf) {a L η : ℝ}
    (ha : 0 < a) (hL : 1 < L) (hη : 0 ≤ η)
    (hper : F.IsPeriodicSolution) (hsh : F.HasShells a L)
    (hnear : F.IsNearIsolated a L η) :
    ∀ᵐ t, (N : ℝ) * F.cell_power a *
      max (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 ≤
        F.viscIn t := by
  obtain ⟨w, G, hw, hG, he, hp, C, hb⟩ := F.cell_optimizer hρ ha hL
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  have hB := F.cell_power_pos hρ ha
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  filter_upwards [F.field, hper, hnear, F.cell_dual_bound] with t hu hd hnear' hdual
  obtain ⟨hac, haper⟩ := F.cell_acc_data hu.1 hd
  obtain ⟨hball, hsep⟩ := hsh t
  obtain ⟨W, K, hW, hK, hpair⟩ :=
    exists_shell_sum_cell (F.geo t) ha hL F.μ_pos hball hsep hw
  have hloc := fun i => F.cell_local_work hρ ha hL hu.1 hac i (hnear' i) hw hG he hp hb
  have hsum := hpair (F.acc t) hac haper (fun i => (hloc i).1)
  have hdiss := hdual W K hW
  rw [hK, he] at hdiss
  have hnonneg : 0 ≤ F.viscIn t :=
    dissip_nonneg F.μ_pos.le _ _
  apply cell_square_bound hn hB hc hnonneg _ hdiss
  rw [hsum, Finset.mul_sum]
  have hle := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin N) _ => (hloc i).2)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using hle
private theorem cell_phi {a L : ℝ} (ha : 0 < a) (hsh : F.HasShells a L) :
    (F.geo 0).phi = (N : ℝ) * (4 * Real.pi / 3 * a ^ 3) / F.V₀ := by
  have hv : ∀ i, vol ((F.geo 0).B i) = 4 * Real.pi / 3 * a ^ 3 := by
    intro i
    rw [(hsh 0).1 i, cell_ball_volume _ ha]
  unfold BodyCell.phi
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, F.vol_cell]
private theorem cell_normalize (hN : 0 < N) (hρ : 0 < F.ρf) {a L D b : ℝ}
    (ha : 0 < a) (hsh : F.HasShells a L)
    (hD : (N : ℝ) * F.cell_power a * b ≤ D) :
    b ≤ D / (F.γ ^ 2 * F.V₀) / (F.μ * (F.geo 0).phi * F.Rep a ^ 2) := by
  have hV : 0 < F.V₀ := by
    rw [← F.vol_cell 0]
    exact vol_cell_pos
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hμ := F.μ_pos
  have hγ := F.γ_pos
  have hr : 0 < F.Rep a := by
    unfold Rep
    positivity
  rw [F.cell_phi ha hsh]
  apply (le_div_iff₀ (by positivity)).2
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = (N : ℝ) * F.cell_power a * b := by
      unfold cell_power
      field_simp
      <;> ring
    _ ≤ D := hD
/-- The bound for one flow with an error `η` in both dual norms. -/
theorem cor5_one_flow (hN : 0 < N) (hρ : 0 < F.ρf) {a L η DIn : ℝ} (ha : 0 < a) (hL : 1 < L) (hη : 0 ≤ η)
    (hper : F.IsPeriodicSolution) (hsh : F.HasShells a L) (hnear : F.IsNearIsolated a L η)
    (hIn : HasLongTimeAverage F.viscIn DIn) (iIn : ∀ T, IntervalIntegrable F.viscIn volume 0 T) :
    max (Real.sqrt (cInFull L) - 2 * Real.sqrt (3 / (4 * Real.pi)) * η) 0 ^ 2 ≤
      DIn / (F.γ ^ 2 * F.V₀) / (F.μ * (F.geo 0).phi * F.Rep a ^ 2) := by
  apply F.cell_normalize hN hρ ha hsh
  exact cell_average_lower iIn hIn (F.cell_instantaneous hN hρ ha hL hη hper hsh hnear)
end ShearedCellFlow
/-- Eq. (2.34) in the periodic cell: `Re_p → 0` first (index `n`), distances between all spheres and images to
infinity afterwards (index `k`). -/
theorem cor5_dilute {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ} {ι : κ → ν → Type*}
    [∀ k n, Fintype (ι k n)] (F : ∀ k n, ShearedCellFlow (N k n) (ι k n)) (hN : ∀ k n, 0 < N k n)
    (hρ : ∀ k n, 0 < (F k n).ρf) (a DIn : κ → ν → ℝ) {L : ℝ} (hL : 1 < L) (ha : ∀ k n, 0 < a k n)
    (hper : ∀ k n, (F k n).IsPeriodicSolution) (hsh : ∀ k n, (F k n).HasShells (a k n) L)
    (hnear : ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).IsNearIsolated (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n))
    (iIn : ∀ k n T, IntervalIntegrable (F k n).viscIn volume 0 T) :
    0 < cInFull L ∧ ∀ ε > 0, ∀ᶠ k in l, ∀ᶠ n in l',
      cInFull L - ε ≤ DIn k n / ((F k n).γ ^ 2 * (F k n).V₀) /
        ((F k n).μ * ((F k n).geo 0).phi * (F k n).Rep (a k n) ^ 2) := by
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  refine ⟨hc, ?_⟩
  intro ε hε
  obtain ⟨η, hη, he⟩ := cell_small_error hc (sub_lt_self (cInFull L) hε)
  filter_upwards [hnear η hη] with k hk
  filter_upwards [hk] with n hn
  exact he.trans ((F k n).cor5_one_flow (hN k n) (hρ k n) (ha k n) hL hη.le
    (hper k n) (hsh k n) hn (hIn k n) (iIn k n))
/-- The divergence in the periodic cell, if the hypotheses hold for every shell radius. -/
theorem cor5_divergence {κ ν : Type*} (l : Filter κ) (l' : Filter ν) {N : κ → ν → ℕ} {ι : κ → ν → Type*}
    [∀ k n, Fintype (ι k n)] (F : ∀ k n, ShearedCellFlow (N k n) (ι k n)) (hN : ∀ k n, 0 < N k n)
    (hρ : ∀ k n, 0 < (F k n).ρf) (a DIn : κ → ν → ℝ) (ha : ∀ k n, 0 < a k n) (hper : ∀ k n, (F k n).IsPeriodicSolution)
    (hsh : ∀ L > 1, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).HasShells (a k n) L)
    (hnear : ∀ L > 1, ∀ η > 0, ∀ᶠ k in l, ∀ᶠ n in l', (F k n).IsNearIsolated (a k n) L η)
    (hIn : ∀ k n, HasLongTimeAverage (F k n).viscIn (DIn k n))
    (iIn : ∀ k n T, IntervalIntegrable (F k n).viscIn volume 0 T) :
    ∀ C : ℝ, ∀ᶠ k in l, ∀ᶠ n in l',
      C ≤ DIn k n / ((F k n).γ ^ 2 * (F k n).V₀) /
        ((F k n).μ * ((F k n).geo 0).phi * (F k n).Rep (a k n) ^ 2) := by
  intro C
  obtain ⟨L, hL, hC⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (thm5_iii_unbounded.eventually (eventually_gt_atTop C))).exists
  have hc := (thm5_iii_channels_pos hL).2.2.2.2
  obtain ⟨η, hη, he⟩ := cell_small_error hc hC
  filter_upwards [hsh L hL, hnear L hL η hη] with k hk hk'
  filter_upwards [hk, hk'] with n hs hn
  exact he.trans ((F k n).cor5_one_flow (hN k n) (hρ k n) (ha k n) hL hη.le
    (hper k n) hs hn (hIn k n) (iIn k n))
end SuspensionViscosity