-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.ShellPointwise
public import SuspensionViscosity.Proofs.ShellStokes
public import SuspensionViscosity.Proofs.WeakGrad

/-!
# The shell flow lies in the test space and solves the weak equation
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

private def shellW (L : ℝ) : E3 → E3 :=
  fun x => open Classical in if x ∈ shell 1 L then wShell L x else 0

private def shellJac (u : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => fderiv ℝ u x (basisVec j) i

private lemma mem_shell_one {L : ℝ} {x : E3} :
    x ∈ shell 1 L ↔ 1 < ‖x‖ ∧ ‖x‖ < L := by
  simp [shell]

private lemma shell_open (L : ℝ) : IsOpen (shell 1 L) := by
  change IsOpen ({x : E3 | 1 < ‖x‖} ∩ {x : E3 | ‖x‖ < L * 1})
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

private lemma shell_ne_zero {L : ℝ} {x : E3} (hx : x ∈ shell 1 L) :
    x ≠ 0 := by
  intro h
  have h1 := (mem_shell_one.mp hx).1
  rw [h, norm_zero] at h1
  exact (not_lt_of_ge zero_le_one) h1

private lemma ae_ne_radius (r : ℝ) :
    ∀ᵐ x : E3, ‖x‖ ≠ r := by
  rw [ae_iff]
  simpa [Metric.sphere, dist_zero_right] using
    (Measure.addHaar_sphere (volume : Measure E3) (0 : E3) r)

-- Extend a smooth function away from zero using two radial cutoffs.
private lemma smooth_shell_extension {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : ℝ} (hL : 1 < L) (f : E3 → F)
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ∃ u : E3 → F, ContDiff ℝ ∞ u ∧
      (∀ x, L + 2 < ‖x‖ → u x = 0) ∧
      ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ L → u =ᶠ[𝓝 x] f := by
  let a : ContDiffBump (0 : E3) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : E3) :=
    ⟨L + 1, L + 2, by linarith, by linarith⟩
  let u : E3 → F := fun x => (b x * (1 - a x)) • f x
  refine ⟨u, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      have hc : ContDiffAt ℝ ∞ (fun _ : E3 => (0 : F)) 0 :=
        contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : E3) a.rIn_pos] with y hy
      have ha : a y = 1 :=
        a.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [u, ha]
    · have ha : ContDiffAt ℝ ∞ a x := a.contDiff.contDiffAt
      have hb : ContDiffAt ℝ ∞ b x := b.contDiff.contDiffAt
      exact (hb.mul (contDiffAt_const.sub ha)).smul (hf x hx)
  · intro x hx
    have hb : b x = 0 := by
      apply b.zero_of_le_dist
      rw [dist_zero_right]
      exact hx.le
    simp [u, hb]
  · intro x hx hxl
    have ha : a.rOut < ‖x‖ := by
      change 1 / 2 < ‖x‖
      linarith
    have hb : ‖x‖ < b.rIn := by
      change ‖x‖ < L + 1
      linarith
    have hn : {y : E3 | a.rOut < ‖y‖ ∧ ‖y‖ < b.rIn} ∈ 𝓝 x :=
      (continuous_norm.tendsto x) (Ioo_mem_nhds ha hb)
    filter_upwards [hn] with y hy
    have hay : a y = 0 := by
      apply a.zero_of_le_dist
      rw [dist_zero_right]
      exact hy.1.le
    have hby : b y = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy.2.le
    simp [u, hay, hby]

private lemma compact_of_zero_far {F : Type} [Zero F] {f : E3 → F}
    {R : ℝ} (hf : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  refine (isCompact_closedBall (0 : E3) R).of_isClosed_subset
    isClosed_closure ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h => hx (hf x h))

private lemma square_of_zero_far {f : E3 → ℝ} {R : ℝ}
    (hc : Continuous f) (hf : ∀ x, R < ‖x‖ → f x = 0) :
    MemLp f 2 volume := by
  exact hc.memLp_of_hasCompactSupport (compact_of_zero_far hf)

private lemma fderiv_zero_far {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E3 → F} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) {x : E3} (hx : R < ‖x‖) :
    fderiv ℝ f x = 0 := by
  have hn : {y : E3 | R < ‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have he : f =ᶠ[𝓝 x] fun _ => (0 : F) := by
    filter_upwards [hn] with y hy
    exact hf y hy
  rw [he.fderiv_eq]
  simp

private lemma shellJac_smooth {u : E3 → E3} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => shellJac u x i j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) :=
    hu.fderiv_right (by simp)
  have he : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (basisVec j)) :=
    hd.clm_apply contDiff_const
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp he

-- A radial projection finds a boundary point between the two radii.
private lemma shell_boundary_point {L : ℝ} (hL : 1 < L) {x y : E3}
    (hx : x ∈ shell 1 L) (hy : y ∉ shell 1 L) :
    ∃ z : E3, (‖z‖ = 1 ∨ ‖z‖ = L) ∧ ‖x - z‖ ≤ ‖x - y‖ := by
  obtain ⟨hx1, hxL⟩ := mem_shell_one.mp hx
  have hx0 : 0 < ‖x‖ := by linarith
  obtain ⟨r, hr, hd⟩ :
      ∃ r : ℝ, (r = 1 ∨ r = L) ∧ |‖x‖ - r| ≤ ‖x - y‖ := by
    by_cases hy1 : ‖y‖ ≤ 1
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hx1)]
      exact le_trans (sub_le_sub_left hy1 _) (norm_sub_norm_le x y)
    · have hyL : L ≤ ‖y‖ := by
        by_contra! h
        exact hy (mem_shell_one.mpr ⟨lt_of_not_ge hy1, h⟩)
      refine ⟨L, Or.inr rfl, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hxL), neg_sub]
      have h := norm_sub_norm_le y x
      rw [norm_sub_rev y x] at h
      exact le_trans (sub_le_sub_right hyL _) h
  have hr0 : 0 ≤ r := by
    rcases hr with h | h <;> linarith
  let z : E3 := (r / ‖x‖) • x
  have hz : ‖z‖ = r := by
    dsimp [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 hx0.le),
      div_mul_cancel₀ _ hx0.ne']
  refine ⟨z, by rw [hz]; exact hr, ?_⟩
  have he : x - z = (1 - r / ‖x‖) • x := by
    rw [sub_smul, one_smul]
  calc
    ‖x - z‖ = |1 - r / ‖x‖| * ‖x‖ := by
      rw [he, norm_smul, Real.norm_eq_abs]
    _ = |(1 - r / ‖x‖) * ‖x‖| := by
      rw [abs_mul, abs_of_pos hx0]
    _ = |‖x‖ - r| := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
    _ ≤ ‖x - y‖ := hd

private lemma shellW_lipschitz {L : ℝ} (hL : 1 < L)
    {u : E3 → E3} (hu : ContDiff ℝ ∞ u)
    (he : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ L → u =ᶠ[𝓝 x] wShell L) :
    ∃ K : NNReal, LipschitzWith K (shellW L) := by
  classical
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) :=
    hu.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) L).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hK : 0 ≤ (K : ℝ) := K.property
  have hbound : ∀ x ∈ Metric.closedBall (0 : E3) L,
      ‖fderiv ℝ u x‖ ≤ (K : ℝ) := by
    intro x hx
    exact (hC x hx).trans (le_max_left _ _)
  have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
  have hLip : ∀ x y : E3, ‖x‖ ≤ L → ‖y‖ ≤ L →
      ‖u x - u y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    have hx' : x ∈ Metric.closedBall (0 : E3) L := by
      simpa [Metric.mem_closedBall] using hx
    have hy' : y ∈ Metric.closedBall (0 : E3) L := by
      simpa [Metric.mem_closedBall] using hy
    have h := (convex_closedBall (0 : E3) L).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) hbound hy' hx'
    first
    | exact h
    | rw [norm_sub_rev (u x) (u y), norm_sub_rev x y]
      exact h
  have hin : ∀ x ∈ shell 1 L, shellW L x = u x := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    simp [shellW, hx, (he x h1.le h2.le).eq_of_nhds]
  have hcross : ∀ x y : E3, x ∈ shell 1 L → y ∉ shell 1 L →
      ‖shellW L x - shellW L y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    obtain ⟨z, hz, hdist⟩ := shell_boundary_point hL hx hy
    have hz1 : 1 ≤ ‖z‖ := by
      rcases hz with h | h <;> linarith
    have hzL : ‖z‖ ≤ L := by
      rcases hz with h | h <;> linarith
    have huz : u z = 0 :=
      (he z hz1 hzL).eq_of_nhds.trans (wShell_boundary hL hz)
    have hwy : shellW L y = 0 := by simp [shellW, hy]
    rw [hin x hx, hwy, ← huz]
    exact (hLip x z (mem_shell_one.mp hx).2.le hzL).trans
      (mul_le_mul_of_nonneg_left hdist hK)
  refine ⟨K, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simp only [dist_eq_norm]
  by_cases hx : x ∈ shell 1 L
  · by_cases hy : y ∈ shell 1 L
    · rw [hin x hx, hin y hy]
      exact hLip x y (mem_shell_one.mp hx).2.le (mem_shell_one.mp hy).2.le
    · exact hcross x y hx hy
  · by_cases hy : y ∈ shell 1 L
    · rw [norm_sub_rev (shellW L x) (shellW L y), norm_sub_rev x y]
      exact hcross y x hy hx
    · simp only [shellW, if_neg hx, if_neg hy, sub_zero, norm_zero]
      exact mul_nonneg hK (norm_nonneg _)

private lemma weak_zero_on {u : E3 → E3} {G : E3 → M3}
    (hG : IsWeakGrad u G) {S : Set E3} (hS : IsOpen S)
    (hu : ∀ᵐ x, x ∈ S → u x = 0) :
    ∀ᵐ x, x ∈ S → G x = 0 := by
  apply (ae_restrict_iff' hS.measurableSet).mp
  refine hG.eq_of_affine_on hS 0 0 ?_
  apply (ae_restrict_iff' hS.measurableSet).mpr
  filter_upwards [hu] with x hx hxs
  rw [hx hxs, zero_add]
  ext i
  simp [mulV]

private lemma weak_zero_off_shell {L : ℝ} {u : E3 → E3} {G : E3 → M3}
    (hG : IsWeakGrad u G)
    (hu : ∀ᵐ x, x ∉ shell 1 L → u x = 0) :
    ∀ᵐ x, x ∉ shell 1 L → G x = 0 := by
  let S : Set E3 := {x | ‖x‖ < 1} ∪ {x | L < ‖x‖}
  have hS : IsOpen S :=
    (isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const continuous_norm)
  have hz : ∀ᵐ x, x ∈ S → u x = 0 := by
    filter_upwards [hu] with x hx hxs
    apply hx
    intro h
    obtain ⟨h1, h2⟩ := mem_shell_one.mp h
    change ‖x‖ < 1 ∨ L < ‖x‖ at hxs
    rcases hxs with hxs | hxs <;> linarith
  filter_upwards [weak_zero_on hG hS hz, ae_ne_radius 1, ae_ne_radius L]
    with x hx h1 hL hnot
  apply hx
  change ‖x‖ < 1 ∨ L < ‖x‖
  by_contra! h
  exact hnot (mem_shell_one.mpr
    ⟨lt_of_le_of_ne h.1 (Ne.symm h1), lt_of_le_of_ne h.2 hL⟩)

private lemma weak_shell_inside {L : ℝ} {G : E3 → M3}
    (hG : IsWeakGrad (shellW L) G) {u : E3 → E3}
    (hu : ContDiff ℝ ∞ u)
    (he : ∀ x ∈ shell 1 L, u =ᶠ[𝓝 x] wShell L) :
    ∀ᵐ x, x ∈ shell 1 L → G x = shellJac u x := by
  classical
  have hU : IsWeakGrad u (shellJac u) :=
    isWeakGrad_of_contDiff (hu.of_le (by simp))
  have hd := hG.add (hU.smul (-1))
  have hz : ∀ᵐ x, x ∈ shell 1 L →
      shellW L x + (-1 : ℝ) • u x = 0 := by
    filter_upwards with x hx
    simp [shellW, hx, (he x hx).eq_of_nhds]
  filter_upwards [weak_zero_on hd (shell_open L) hz] with x hx hxs
  simpa only [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using hx hxs

/-- The extension of `wShell` by zero lies in `H¹₀,σ` of the shell. -/
theorem wShell_mem {L : ℝ} (hL : 1 < L) :
    ∃ G, IsH10Sigma (shell 1 L) (fun x => open Classical in if x ∈ shell 1 L then wShell L x else 0) G := by
  classical
  obtain ⟨u, hu, hfar, he⟩ :=
    smooth_shell_extension hL (wShell L) (fun _ hx => wShell_contDiffAt L hx)
  obtain ⟨K, hK⟩ := shellW_lipschitz hL hu he
  let G : E3 → M3 := fun x =>
    Matrix.of fun i j => lineDeriv ℝ (fun y => shellW L y i) x (basisVec j)
  have hG : IsWeakGrad (shellW L) G := isWeakGrad_of_lipschitz hK
  have he' : ∀ x ∈ shell 1 L, u =ᶠ[𝓝 x] wShell L := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    exact he x h1.le h2.le
  have hz : ∀ᵐ x, x ∉ shell 1 L → shellW L x = 0 := by
    filter_upwards with x hx
    simp [shellW, hx]
  have hin := weak_shell_inside hG hu he'
  have hout := weak_zero_off_shell hG hz
  refine ⟨G, ?_⟩
  change IsH10Sigma (shell 1 L) (shellW L) G
  refine ⟨hG, hz, ?_, ?_, ?_⟩
  · intro i
    have hc : Continuous (fun x => u x i) :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hu.continuous
    have hm : MemLp (fun x => u x i) 2 volume := by
      apply square_of_zero_far (R := L + 2) hc
      intro x hx
      simp [hfar x hx]
    have heq : (shell 1 L).indicator (fun x => u x i) =ᵐ[volume]
        (fun x => shellW L x i) := by
      filter_upwards with x
      by_cases hx : x ∈ shell 1 L
      · simp [Set.indicator_of_mem hx, shellW, hx, (he' x hx).eq_of_nhds]
      · simp [Set.indicator_of_notMem hx, shellW, hx]
    exact (memLp_congr_ae heq).mp
      (hm.indicator (shell_open L).measurableSet.nullMeasurableSet)
  · intro i j
    have hm : MemLp (fun x => shellJac u x i j) 2 volume := by
      apply square_of_zero_far (R := L + 2) (shellJac_smooth hu i j).continuous
      intro x hx
      simp [shellJac, fderiv_zero_far hfar hx]
    have heq : (shell 1 L).indicator (fun x => shellJac u x i j) =ᵐ[volume]
        (fun x => G x i j) := by
      filter_upwards [hin, hout] with x hi ho
      by_cases hx : x ∈ shell 1 L
      · simp [Set.indicator_of_mem hx, hi hx]
      · simp [Set.indicator_of_notMem hx, ho hx]
    exact (memLp_congr_ae heq).mp
      (hm.indicator (shell_open L).measurableSet.nullMeasurableSet)
  · unfold IsSolenoidal
    filter_upwards [hin, hout] with x hi ho
    by_cases hx : x ∈ shell 1 L
    · rw [hi hx]
      change ∑ i, fderiv ℝ u x (basisVec i) i = 0
      have hd : fderiv ℝ u x = fderiv ℝ (wShell L) x :=
        (he' x hx).fderiv_eq
      rw [hd]
      exact wShell_div (L := L) (shell_ne_zero hx)
    · simp [ho hx]

private lemma integral_grid (F : Fin 3 → Fin 3 → E3 → ℝ)
    (hF : ∀ i j, Integrable (F i j) volume) :
    (∫ x, ∑ i, ∑ j, F i j x) = ∑ i, ∑ j, ∫ x, F i j x := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finsetSum]
    exact fun j _ => hF i j
  · intro i _
    apply integrable_finsetSum
    exact fun j _ => hF i j

-- Apply the weak gradient identity to a matrix of scalar tests.
private lemma weak_matrix_test {S : Set E3} {v : E3 → E3} {Gv : E3 → M3}
    (hv : IsH10Sigma S v Gv)
    (T : Fin 3 → Fin 3 → E3 → ℝ) (hT : ∀ i j, ContDiff ℝ ∞ (T i j))
    {R : ℝ} (hfar : ∀ i j x, R < ‖x‖ → T i j x = 0) :
    (∫ x, ∑ i, ∑ j, Gv x i j * T i j x) =
      ∫ x, -(∑ i, ∑ j, v x i * fderiv ℝ (T i j) x (basisVec j)) := by
  let A := fun (i j : Fin 3) (x : E3) => Gv x i j * T i j x
  let B := fun (i j : Fin 3) (x : E3) =>
    v x i * fderiv ℝ (T i j) x (basisVec j)
  have hA : ∀ i j, Integrable (A i j) volume := by
    intro i j
    have hm : MemLp (T i j) 2 volume :=
      square_of_zero_far (hT i j).continuous (hfar i j)
    exact (hv.l2_G i j).integrable_mul hm
  have hB : ∀ i j, Integrable (B i j) volume := by
    intro i j
    have hd : ContDiff ℝ ∞ (fderiv ℝ (T i j)) :=
      (hT i j).fderiv_right (by simp)
    have hc : Continuous (fun x => fderiv ℝ (T i j) x (basisVec j)) :=
      hd.continuous.clm_apply continuous_const
    have hm : MemLp (fun x => fderiv ℝ (T i j) x (basisVec j)) 2 volume := by
      apply square_of_zero_far (R := R) hc
      intro x hx
      simp [fderiv_zero_far (hfar i j) hx]
    exact (hv.l2_w i).integrable_mul hm
  change (∫ x, ∑ i, ∑ j, A i j x) = ∫ x, -(∑ i, ∑ j, B i j x)
  rw [integral_neg, integral_grid A hA, integral_grid B hB,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hp : (∫ x, B i j x) = -∫ x, A i j x :=
    hv.weak.parts (T i j) (hT i j) (compact_of_zero_far (hfar i j)) i j
  rw [hp, neg_neg]

-- The pressure is included in the diagonal entries of the test matrix.
private def shellStress (u : E3 → E3) (p : E3 → ℝ) (i j : Fin 3) :
    E3 → ℝ :=
  fun x => shellJac u x i j - if j = i then p x else 0

private lemma shellStress_diag (u : E3 → E3) (p : E3 → ℝ) (i : Fin 3) :
    shellStress u p i i = (fun x => shellJac u x i i) - p := by
  funext x
  simp [shellStress]

private lemma shellStress_off (u : E3 → E3) (p : E3 → ℝ)
    {i j : Fin 3} (h : j ≠ i) :
    shellStress u p i j = fun x => shellJac u x i j := by
  funext x
  simp [shellStress, h]

private lemma shellStress_smooth {u : E3 → E3} {p : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (i j : Fin 3) :
    ContDiff ℝ ∞ (shellStress u p i j) := by
  by_cases h : j = i
  · subst j
    rw [shellStress_diag]
    exact (shellJac_smooth hu i i).sub hp
  · rw [shellStress_off u p h]
    exact shellJac_smooth hu i j

private lemma shellStress_pair (u : E3 → E3) (p : E3 → ℝ) (x : E3)
    (A : M3) (hA : A.trace = 0) :
    (∑ i, ∑ j, A i j * shellStress u p i j x) = frob (shellJac u x) A := by
  have ht : ∑ i, A i i = 0 := hA
  calc
    _ = (∑ i, ∑ j, A i j * shellJac u x i j) - ∑ i, A i i * p x := by
      simp [shellStress, mul_sub, mul_ite, Finset.sum_sub_distrib]
    _ = frob (shellJac u x) A := by
      rw [← Finset.sum_mul, ht, zero_mul, sub_zero]
      simp [frob, mul_comm]

private lemma shellStress_div {L : ℝ} {u : E3 → E3} {P p : E3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hP : ContDiff ℝ ∞ P)
    (he : ∀ x ∈ shell 1 L, u =ᶠ[𝓝 x] wShell L)
    (hep : ∀ x ∈ shell 1 L, P =ᶠ[𝓝 x] p)
    (x : E3) (hx : x ∈ shell 1 L) (i : Fin 3) :
    -(∑ j, fderiv ℝ (shellStress u P i j) x (basisVec j)) =
      -(∑ j, fderiv ℝ (fun y => fderiv ℝ (wShell L) y (basisVec j) i) x (basisVec j))
        + fderiv ℝ p x (basisVec i) := by
  have hpD : fderiv ℝ P x = fderiv ℝ p x := (hep x hx).fderiv_eq
  have hterm (j : Fin 3) :
      fderiv ℝ (shellStress u P i j) x (basisVec j) =
        fderiv ℝ (fun y => fderiv ℝ (wShell L) y (basisVec j) i) x (basisVec j)
          - if j = i then fderiv ℝ p x (basisVec i) else 0 := by
    have hj : (fun y => shellJac u y i j) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (wShell L) y (basisVec j) i) := by
      filter_upwards [(shell_open L).mem_nhds hx] with y hy
      have hd : fderiv ℝ u y = fderiv ℝ (wShell L) y := (he y hy).fderiv_eq
      simp [shellJac, hd]
    have hd : fderiv ℝ (fun y => shellJac u y i j) x =
        fderiv ℝ (fun y => fderiv ℝ (wShell L) y (basisVec j) i) x :=
      hj.fderiv_eq
    by_cases hij : j = i
    · subst j
      have h₁ := ((shellJac_smooth hu i i).differentiable (by simp) x).hasFDerivAt
      have h₂ := (hP.differentiable (by simp) x).hasFDerivAt
      have hsub := (h₁.sub h₂).fderiv
      rw [hd, hpD] at hsub
      rw [shellStress_diag, if_pos (rfl : i = i)]
      exact congrArg (fun d : E3 →L[ℝ] ℝ => d (basisVec i)) hsub
    · rw [shellStress_off u P hij, hd, if_neg hij, sub_zero]
  simp [hterm, Finset.sum_sub_distrib]
  <;> ring

/-- Weak form: test the Stokes equation in the shell with any field of `H¹₀,σ`. -/
theorem shell_weak_form {L : ℝ} (hL : 1 < L) {w : E3 → E3} {G Gv : E3 → M3} {v : E3 → E3}
    (hw : IsH10Sigma (shell 1 L) (fun x => open Classical in if x ∈ shell 1 L then wShell L x else 0) G)
    (hv : IsH10Sigma (shell 1 L) v Gv) :
    ∫ x, frob (G x) (Gv x) = pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) v := by
  classical
  obtain ⟨p, hp, hst⟩ := wShell_stokes hL
  obtain ⟨u, hu, hufar, hue⟩ :=
    smooth_shell_extension hL (wShell L) (fun _ hx => wShell_contDiffAt L hx)
  obtain ⟨P, hP, hPfar, hPe⟩ := smooth_shell_extension hL p hp
  have he : ∀ x ∈ shell 1 L, u =ᶠ[𝓝 x] wShell L := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    exact hue x h1.le h2.le
  have hep : ∀ x ∈ shell 1 L, P =ᶠ[𝓝 x] p := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_shell_one.mp hx
    exact hPe x h1.le h2.le
  have hin := weak_shell_inside hw.weak hu he
  have hout := weak_zero_off_shell hv.weak hv.zero_off
  let T := shellStress u P
  have hT : ∀ i j, ContDiff ℝ ∞ (T i j) := shellStress_smooth hu hP
  have hfar : ∀ i j x, L + 2 < ‖x‖ → T i j x = 0 := by
    intro i j x hx
    simp [T, shellStress, shellJac, fderiv_zero_far hufar hx, hPfar x hx]
  have hbalance : ∀ x ∈ shell 1 L, ∀ i,
      -(∑ j, fderiv ℝ (T i j) x (basisVec j)) =
        convect (uIso 1 1) (uIso 1 1) x i := by
    intro x hx i
    exact (shellStress_div hu hP he hep x hx i).trans
      (hst x (shell_ne_zero hx) i)
  calc
    (∫ x, frob (G x) (Gv x)) =
        ∫ x, ∑ i, ∑ j, Gv x i j * T i j x := by
      apply integral_congr_ae
      filter_upwards [hin, hout, hv.div] with x hi ho ht
      change frob (G x) (Gv x) =
        ∑ i, ∑ j, Gv x i j * shellStress u P i j x
      rw [shellStress_pair u P x (Gv x) ht]
      by_cases hx : x ∈ shell 1 L
      · rw [hi hx]
      · simp [ho hx, frob]
    _ = ∫ x, -(∑ i, ∑ j, v x i * fderiv ℝ (T i j) x (basisVec j)) :=
      weak_matrix_test hv T hT hfar
    _ = pairing (shell 1 L) (convect (uIso 1 1) (uIso 1 1)) v := by
      unfold pairing
      rw [← integral_indicator (shell_open L).measurableSet]
      apply integral_congr_ae
      filter_upwards [hv.zero_off] with x hxv
      by_cases hx : x ∈ shell 1 L
      · rw [Set.indicator_of_mem hx, ← Finset.sum_neg_distrib, PiLp.inner_apply]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← Finset.mul_sum, ← mul_neg, hbalance x hx i]
        simp [RCLike.inner_apply, mul_comm]
      · rw [Set.indicator_of_notMem hx, hxv hx]
        simp

end SuspensionViscosity
