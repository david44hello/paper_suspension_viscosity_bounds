-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.WeakGrad
public import SuspensionViscosity.Proofs.Dissip

/-!
# Test flows in disjoint shells around the spheres
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

private theorem sum_integral_aux {ι : Type} (t : Finset ι) (f : ι → E3 → ℝ)
    (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun x => ∑ i ∈ t, f i x) volume ∧
      (∫ x, ∑ i ∈ t, f i x) = ∑ i ∈ t, ∫ x, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hf i).add ih.1, (integral_add (hf i) ih.1).trans
      (congrArg (fun r : ℝ => (∫ x, f i x) + r) ih.2)⟩

private def dir (i : Fin 3) (φ : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ φ x (basisVec i)

private theorem fderiv_zero_outside {φ : E3 → ℝ} {x : E3}
    (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  rw [h.fderiv_eq]
  simp

private theorem dir_compact {φ : E3 → ℝ} (hc : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (dir i φ) := by
  have h : IsCompact (tsupport φ) := hc
  apply h.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hn
  exact hx (by simp [dir, fderiv_zero_outside hn])

private theorem dir_smooth {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (dir i φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private theorem dir_comm {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) :
    dir i (dir j φ) = dir j (dir i φ) := by
  funext x
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd' := (hd.differentiable (by simp) x).hasFDerivAt
  have hcalc (k l : Fin 3) :
      dir k (dir l φ) x =
        fderiv ℝ (fderiv ℝ φ) x (basisVec k) (basisVec l) := by
    have hc : HasFDerivAt (fun _ : E3 => basisVec l) (0 : E3 →L[ℝ] E3) x :=
      hasFDerivAt_const _ _
    unfold dir
    rw [(hd'.clm_apply hc).fderiv]
    simp
  rw [hcalc, hcalc]
  have hs : IsSymmSndFDerivAt ℝ φ x :=
    hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs _ _

private theorem compact_translate {φ : E3 → ℝ} (hc : HasCompactSupport φ) (c : E3) :
    HasCompactSupport (fun x => φ (x + c)) := by
  have h : IsCompact (tsupport φ) := hc
  have hh := h.image (show Continuous (fun x : E3 => x - c) by fun_prop)
  apply hh.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hh.isClosed
  intro x hx
  exact ⟨x + c, subset_closure (show x + c ∈ Function.support φ from hx),
    add_sub_cancel_right x c⟩

private theorem compact_sub_left {φ : E3 → ℝ} (hc : HasCompactSupport φ) (c : E3) :
    HasCompactSupport (fun x => φ (c - x)) := by
  have h : IsCompact (tsupport φ) := hc
  have hh := h.image (show Continuous (fun x : E3 => c - x) by fun_prop)
  apply hh.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hh.isClosed
  intro x hx
  exact ⟨c - x, subset_closure (show c - x ∈ Function.support φ from hx),
    sub_sub_cancel c x⟩

private theorem dir_sub_left {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 3) (c x : E3) :
    dir i (fun y => φ (c - y)) x = -dir i φ (c - x) := by
  have hc : HasFDerivAt (fun _ : E3 => c) (0 : E3 →L[ℝ] E3) x :=
    hasFDerivAt_const _ _
  have h := ((hφ.differentiable (by simp) (c - x)).hasFDerivAt.comp x
    (hc.sub (hasFDerivAt_id (𝕜 := ℝ) x))).fderiv
  simpa [dir, Function.comp_def] using DFunLike.congr_fun h (basisVec i)

private theorem dir_sub_right {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 3) (c x : E3) :
    dir i (fun y => φ (y - c)) x = dir i φ (x - c) := by
  have h := ((hφ.differentiable (by simp) (x + -c)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (-c))).fderiv
  simpa [dir, Function.comp_def, sub_eq_add_neg] using
    DFunLike.congr_fun h (basisVec i)

private theorem integrable_bounded_support {S : Set E3} (hS : Bornology.IsBounded S)
    {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (hz : ∀ᵐ x, x ∉ closure S → f x = 0) : Integrable f volume := by
  have hc : IsCompact (closure S) := hS.isCompact_closure
  have hi := (integrable_indicator_iff hc.measurableSet).mpr
    (hf.integrableOn_isCompact hc)
  apply hi.congr
  filter_upwards [hz] with x hx
  by_cases h : x ∈ closure S
  · exact Set.indicator_of_mem h _
  · exact (Set.indicator_of_notMem h f).trans (hx h).symm

private theorem field_integrable {S : Set E3} (hS : Bornology.IsBounded S)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma S w G) :
    (∀ i, Integrable (fun x => w x i) volume) ∧
      (∀ i j, Integrable (fun x => G x i j) volume) := by
  have ho : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  have hu : ∀ᵐ x ∂(volume.restrict (closure S)ᶜ),
      w x = (0 : E3) + mulV 0 x := by
    rw [ae_restrict_iff' ho.measurableSet]
    filter_upwards [hw.zero_off] with x hx
    intro hn
    have h : x ∉ S := fun hs => hn (subset_closure hs)
    rw [hx h, zero_add]
    ext i
    simp [mulV]
  have hg := hw.weak.eq_of_affine_on ho 0 0 hu
  rw [ae_restrict_iff' ho.measurableSet] at hg
  constructor
  · intro i
    apply integrable_bounded_support hS (hw.weak.locInt_u i)
    filter_upwards [hw.zero_off] with x hx
    intro hn
    simp [hx (fun hs => hn (subset_closure hs))]
  · intro i j
    apply integrable_bounded_support hS (hw.weak.locInt_G i j)
    filter_upwards [hg] with x hx
    intro hn
    simp [hx hn]

private theorem kernel_integrable {f g k : E3 → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hk : Continuous k) (hc : HasCompactSupport k) :
    Integrable (fun p : E3 × E3 => f p.1 * g p.2 * k (p.1 - p.2))
      (volume.prod volume) := by
  have hp : Integrable (fun p : E3 × E3 => f p.1 * g p.2)
      (volume.prod volume) := hf.mul_prod hg
  have ht : IsCompact (tsupport k) := hc
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuousOn hk.continuousOn
  have hb (x : E3) : ‖k x‖ ≤ max C 0 := by
    by_cases h : k x = 0
    · rw [h, norm_zero]
      exact le_max_right _ _
    · exact (hC x (subset_closure (show x ∈ Function.support k from h))).trans
        (le_max_left _ _)
  have hm : Continuous (fun p : E3 × E3 => k (p.1 - p.2)) :=
    hk.comp (continuous_fst.sub continuous_snd)
  apply (hp.norm.mul_const (max C 0)).mono'
    (hp.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with p
  change ‖f p.1 * g p.2 * k (p.1 - p.2)‖ ≤ ‖f p.1 * g p.2‖ * max C 0
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

private theorem compact_support_factor {f g : E3 → ℝ}
    (hg : HasCompactSupport g) (h : ∀ x, g x = 0 → f x = 0) :
    HasCompactSupport f := by
  have hc : IsCompact (tsupport g) := hg
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx hzero
  exact hx (h x hzero)

private theorem correlation_continuous {v g : E3 → ℝ}
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume) :
    Continuous (fun z : E3 => ∫ x, v x * g (x - z)) := by
  let D : C(E3 × E3, E3) := ⟨fun p => p.2 - p.1, by fun_prop⟩
  let T : C(E3, C(E3, E3)) := D.curry
  have hT (z : E3) : MeasurePreserving (T z) volume volume := by
    change MeasurePreserving (fun x : E3 => x - z) volume volume
    simpa only [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure E3) (-z)
  let V := hv.toLp v
  let G := hg.toLp g
  have hV : Continuous (fun _ : E3 => V) := continuous_const
  have hGc : Continuous (fun _ : E3 => G) := continuous_const
  have hG : Continuous (fun z => Lp.compMeasurePreserving (T z) (hT z) G) :=
    hGc.compMeasurePreservingLp T.continuous hT (by norm_num)
  have hi : Continuous (fun z => ⟪V, Lp.compMeasurePreserving (T z) (hT z) G⟫) := by
    first
    | exact hV.inner ℝ hG
    | exact hV.inner hG
  have he (z : E3) :
      ⟪V, Lp.compMeasurePreserving (T z) (hT z) G⟫ =
        ∫ x, v x * g (x - z) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    have hgp : ∀ᵐ x, G (T z x) = g (T z x) :=
      (hT z).quasiMeasurePreserving.ae hg.coeFn_toLp
    filter_upwards [hv.coeFn_toLp, Lp.coeFn_compMeasurePreserving G (hT z), hgp]
      with x hx hy hz
    change V x = v x at hx
    change Lp.compMeasurePreserving (T z) (hT z) G x = G (T z x) at hy
    change ⟪V x, Lp.compMeasurePreserving (T z) (hT z) G x⟫ =
      v x * g (T z x)
    rw [hx, hy, hz]
    simp [Real.inner_apply, mul_comm]
  simp_rw [← he]
  exact hi

private theorem kernel_to_correlation {v g φ : E3 → ℝ}
    (hv : Integrable v volume) (hg : Integrable g volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x, ∫ y, v x * g y * φ (x - y)) =
      ∫ z, (∫ x, v x * g (x - z)) * φ z := by
  let T : E3 × E3 → E3 × E3 := fun p => (p.1, p.1 - p.2)
  have hT : Measurable T := by
    unfold T
    fun_prop
  have hm : MeasurePreserving T (volume.prod volume) (volume.prod volume) := by
    refine ⟨hT, ?_⟩
    ext s hs
    rw [Measure.map_apply hT hs, Measure.prod_apply (hT hs), Measure.prod_apply hs]
    apply lintegral_congr
    intro x
    have hp := Measure.measurePreserving_sub_left (volume : Measure E3) x
    have hxs : MeasurableSet (Prod.mk x ⁻¹' s) := hs.preimage (by fun_prop)
    change volume ((fun y : E3 => x - y) ⁻¹' (Prod.mk x ⁻¹' s)) =
      volume (Prod.mk x ⁻¹' s)
    rw [← Measure.map_apply hp.measurable hxs, hp.map_eq]
  let F (x z : E3) := v x * g (x - z) * φ z
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hcomp := memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (kernel_integrable hv hg hφ hc)).comp_measurePreserving hm)
    change Integrable (fun p : E3 × E3 =>
      v p.1 * g (p.1 - p.2) * φ (p.1 - (p.1 - p.2)))
      (volume.prod volume) at hcomp
    simp only [sub_sub_cancel] at hcomp
    exact hcomp
  calc
    _ = ∫ x, ∫ z, F x z := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      symm
      simpa only [F, sub_sub_cancel] using
        integral_sub_left_eq_self (fun y : E3 => v x * g y * φ (x - y))
          (volume : Measure E3) x
    _ = ∫ z, ∫ x, F x z := integral_integral_swap hi
    _ = _ := by simp only [F, integral_mul_const]

private theorem continuous_test_zero (f : E3 → ℝ) (hf : Continuous f)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * φ x) = 0) : f 0 = 0 := by
  by_contra hn
  have hp : 0 < f 0 * f 0 := by
    simpa only [pow_two] using sq_pos_of_ne_zero hn
  have ho : IsOpen {x : E3 | 0 < f 0 * f x} :=
    isOpen_lt continuous_const (continuous_const.mul hf)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho 0 hp
  let b : ContDiffBump (0 : E3) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb : ContDiff ℝ ∞ (fun x => b x) := b.contDiff
  have hbc : HasCompactSupport (fun x => b x) := by
    apply (isCompact_closedBall (0 : E3) r).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    rw [b.support_eq]
    exact Metric.ball_subset_closedBall
  have hb0 : b 0 ≠ 0 := by
    change (0 : E3) ∈ Function.support ⇑b
    rw [b.support_eq]
    exact Metric.mem_ball_self hr
  have htest := h (fun x => b x * b x) (hb.mul hb)
    (compact_support_factor hbc (fun x hx => by simp [hx]))
  let F : E3 → ℝ := fun x => f 0 * (f x * (b x * b x))
  have hF : Continuous F :=
    continuous_const.mul (hf.mul (hb.continuous.mul hb.continuous))
  have hFc : HasCompactSupport F :=
    compact_support_factor hbc (fun x hx => by simp [F, hx])
  have hi : Integrable F volume := hF.integrable_of_hasCompactSupport hFc
  have hz : (∫ x, F x) = 0 := by
    dsimp only [F]
    rw [integral_const_mul, htest, mul_zero]
  have hnonneg : 0 ≤ᵐ[volume] F := by
    apply Filter.Eventually.of_forall
    intro x
    change 0 ≤ f 0 * (f x * (b x * b x))
    by_cases hx : x ∈ Metric.ball (0 : E3) r
    · rw [← mul_assoc]
      exact mul_nonneg (le_of_lt (hball hx)) (mul_self_nonneg _)
    · have he : b x = 0 := by
        by_contra hne
        have hs : x ∈ Function.support ⇑b := hne
        rw [b.support_eq] at hs
        exact hx hs
      simp [he]
  have hae : F =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hz
  have hnull : volume (Function.support F) = 0 := ae_iff.mp hae
  have hopen : IsOpen (Function.support F) :=
    (isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl.preimage hF
  have hF0 : F 0 ≠ 0 := mul_ne_zero hn (mul_ne_zero hn (mul_ne_zero hb0 hb0))
  have hpos : 0 < volume (Function.support F) :=
    hopen.measure_pos volume ⟨0, hF0⟩
  exact hpos.ne' hnull

-- Test the continuous correlation at zero.
private theorem diagonal_of_kernel_zero {v g : Fin 3 → E3 → ℝ}
    (hv : ∀ i, MemLp (v i) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hv₁ : ∀ i, Integrable (v i) volume) (hg₁ : ∀ i, Integrable (g i) volume)
    (h : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∑ i, ∫ x, ∫ y, v i x * g i y * φ (x - y)) = 0) :
    (∑ i, ∫ x, v i x * g i x) = 0 := by
  let C (i : Fin 3) (z : E3) := ∫ x, v i x * g i (x - z)
  have hc (i : Fin 3) : Continuous (C i) :=
    correlation_continuous (hv i) (hg i)
  have hsum : Continuous (fun z => ∑ i, C i z) := by
    simp only [Fin.sum_univ_three]
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hz : (∑ i, C i 0) = 0 := by
    apply continuous_test_zero (fun z => ∑ i, C i z) hsum
    intro φ hφ hcompact
    have hi (i : Fin 3) : Integrable (fun z => C i z * φ z) volume := by
      apply ((hc i).mul hφ.continuous).integrable_of_hasCompactSupport
      exact compact_support_factor hcompact (fun z he => by simp [he])
    change (∫ z, (∑ i, C i z) * φ z) = 0
    simp_rw [Finset.sum_mul]
    rw [(sum_integral_aux Finset.univ (fun i z => C i z * φ z) hi).2]
    refine Eq.trans ?_ (h φ hφ hcompact)
    apply Finset.sum_congr rfl
    intro i _
    exact (kernel_to_correlation (hv₁ i) (hg₁ i) hφ.continuous hcompact).symm
  simpa only [C, sub_zero] using hz

private theorem cross_test_zero {S : Set E3} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma S w G) (j : Fin 3) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∑ i, ∫ x, G x i j * dir i φ x) = 0 := by
  have he (i : Fin 3) :
      (∫ x, G x i j * dir i φ x) = ∫ x, G x i i * dir j φ x := by
    have h₁ := hw.weak.parts (dir i φ) (dir_smooth hφ i) (dir_compact hc i) i j
    have h₂ := hw.weak.parts (dir j φ) (dir_smooth hφ j) (dir_compact hc j) i i
    change (∫ x, w x i * dir j (dir i φ) x) = _ at h₁
    change (∫ x, w x i * dir i (dir j φ) x) = _ at h₂
    rw [dir_comm hφ j i] at h₁
    linarith only [h₁, h₂]
  simp_rw [he]
  have hm : MemLp (dir j φ) 2 volume :=
    (dir_smooth hφ j).continuous.memLp_of_hasCompactSupport (dir_compact hc j)
  have hi (i : Fin 3) : Integrable (fun x => G x i i * dir j φ x) volume :=
    (hw.l2_G i i).integrable_mul hm
  rw [← (sum_integral_aux Finset.univ
    (fun i x => G x i i * dir j φ x) hi).2]
  apply integral_eq_zero_of_ae
  filter_upwards [hw.div] with x hx
  rw [← Finset.sum_mul]
  have ht : (∑ i, G x i i) = 0 := hx
  rw [ht, zero_mul]
  rfl

private theorem cross_row_zero {S : Set E3} (hS : Bornology.IsBounded S)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma S w G) (j : Fin 3) :
    (∑ i, ∫ x, G x i j * G x j i) = 0 := by
  obtain ⟨hw₁, hG₁⟩ := field_integrable hS hw
  apply diagonal_of_kernel_zero (v := fun i x => G x i j) (g := fun i x => G x j i)
    (fun i => hw.l2_G i j) (hw.l2_G j) (fun i => hG₁ i j) (hG₁ j)
  intro φ hφ hc
  have hp (x : E3) (i : Fin 3) :
      (∫ y, G y j i * φ (x - y)) = ∫ y, w y j * dir i φ (x - y) := by
    have hs : ContDiff ℝ ∞ (fun y : E3 => φ (x - y)) :=
      hφ.comp (contDiff_const.sub contDiff_id)
    have h := hw.weak.parts _ hs (compact_sub_left hc x) j i
    change (∫ y, w y j * dir i (fun z => φ (x - z)) y) =
      -∫ y, G y j i * φ (x - y) at h
    simp_rw [dir_sub_left hφ, mul_neg, integral_neg] at h
    linarith only [h]
  let F (i : Fin 3) (x y : E3) := G x i j * w y j * dir i φ (x - y)
  have hint (i : Fin 3) :
      Integrable (Function.uncurry (F i)) (volume.prod volume) :=
    kernel_integrable (hG₁ i j) (hw₁ j) (dir_smooth hφ i).continuous (dir_compact hc i)
  have hrev (i : Fin 3) : Integrable (fun y => ∫ x, F i x y) volume := by
    first
    | exact (hint i).integral_prod_right
    | exact (hint i).integral_prod_left
  have hflip (i : Fin 3) :
      (∫ x, ∫ y, G x i j * G y j i * φ (x - y)) = ∫ y, ∫ x, F i x y := by
    calc
      _ = ∫ x, ∫ y, F i x y := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        dsimp only [F]
        simp_rw [mul_assoc, integral_const_mul, hp]
      _ = _ := integral_integral_swap (hint i)
  simp_rw [hflip]
  rw [← (sum_integral_aux Finset.univ (fun i y => ∫ x, F i x y) hrev).2]
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro y
  change (∑ i, ∫ x, F i x y) = 0
  have hs : ContDiff ℝ ∞ (fun x : E3 => φ (x - y)) :=
    hφ.comp (contDiff_id.sub contDiff_const)
  have hcy : HasCompactSupport (fun x : E3 => φ (x - y)) := by
    simpa only [sub_eq_add_neg] using compact_translate hc (-y)
  have he (i : Fin 3) :
      (∫ x, F i x y) = w y j * ∫ x, G x i j * dir i (fun z => φ (z - y)) x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [F]
    rw [dir_sub_right hφ]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, cross_test_zero hw j hs hcy, mul_zero]

private theorem sym_square (A : M3) :
    2 * frob (symPart A) (symPart A) =
      frob A A + ∑ j, ∑ i, A i j * A j i := by
  simp [frob, symPart, Fin.sum_univ_three]
  <;> ring

/-- Korn's first identity: `2 ‖e(w)‖² = ‖∇w‖²` for divergence-free fields with bounded support. -/
theorem korn_identity {S : Set E3} (hS : Bornology.IsBounded S) {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma S w G) :
    ∫ x, 2 * frob (symPart (G x)) (symPart (G x)) = gradSq G := by
  have ha (i j : Fin 3) : Integrable (fun x => G x i j * G x i j) volume :=
    (hw.l2_G i j).integrable_mul (hw.l2_G i j)
  have hb (j i : Fin 3) : Integrable (fun x => G x i j * G x j i) volume :=
    (hw.l2_G i j).integrable_mul (hw.l2_G j i)
  have h₁ : Integrable (fun x => frob (G x) (G x)) volume := by
    exact (sum_integral_aux Finset.univ
      (fun i x => ∑ j, G x i j * G x i j)
      (fun i => (sum_integral_aux Finset.univ
        (fun j x => G x i j * G x i j) (ha i)).1)).1
  have hrow (j : Fin 3) :=
    sum_integral_aux Finset.univ (fun i x => G x i j * G x j i) (hb j)
  have h₂ := sum_integral_aux Finset.univ
    (fun j x => ∑ i, G x i j * G x j i) (fun j => (hrow j).1)
  simp_rw [sym_square]
  rw [integral_add h₁ h₂.1, h₂.2]
  have hz (j : Fin 3) : (∫ x, ∑ i, G x i j * G x j i) = 0 :=
    (hrow j).2.trans (cross_row_zero hS hw j)
  simp [hz, gradSq]

private theorem shell_measurable (a L : ℝ) : MeasurableSet (shell a L) := by
  exact (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

private theorem shell_bounded (a L : ℝ) : Bornology.IsBounded (shell a L) := by
  apply (Metric.isBounded_ball (x := (0 : E3)) (r := L * a)).subset
  intro x hx
  simpa [Metric.mem_ball] using hx.2

private theorem shell_grad_zero {a L : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) :
    ∀ᵐ x, x ∉ shell a L → G x = 0 := by
  let U : Set E3 := {x | ‖x‖ < a ∨ L * a < ‖x‖}
  have ho : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const continuous_norm)
  have hu : ∀ᵐ x ∂(volume.restrict U), w x = (0 : E3) + mulV 0 x := by
    rw [ae_restrict_iff' ho.measurableSet]
    filter_upwards [hw.zero_off] with x hx
    intro h
    have hn : x ∉ shell a L := by
      intro hs
      rcases h with h | h
      · exact (not_lt_of_ge h.le) hs.1
      · exact (not_lt_of_ge h.le) hs.2
    rw [hx hn, zero_add]
    ext i
    simp [mulV]
  have hg := hw.weak.eq_of_affine_on ho 0 0 hu
  rw [ae_restrict_iff' ho.measurableSet] at hg
  have hn (r : ℝ) : ∀ᵐ x : E3, ‖x‖ ≠ r := by
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using
      (volume : Measure E3).addHaar_sphere (0 : E3) r
  filter_upwards [hg, hn a, hn (L * a)] with x hx h₁ h₂
  intro hs
  apply hx
  change ‖x‖ < a ∨ L * a < ‖x‖
  by_contra h
  apply hs
  exact ⟨lt_of_le_of_ne (le_of_not_gt (fun h' => h (Or.inl h'))) (Ne.symm h₁),
    lt_of_le_of_ne (le_of_not_gt (fun h' => h (Or.inr h'))) h₂⟩

private theorem sub_preserving (c : E3) :
    MeasurePreserving (fun x : E3 => x - c) volume volume := by
  simpa only [sub_eq_add_neg] using
    measurePreserving_add_right (volume : Measure E3) (-c)

private theorem weak_translate {S : Set E3} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma S w G) (c : E3) :
    IsWeakGrad (fun x => w (x - c)) (fun x => G (x - c)) := by
  refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
  · exact ((hw.l2_w i).comp_measurePreserving (sub_preserving c)).locallyIntegrable
      (by norm_num)
  · exact ((hw.l2_G i j).comp_measurePreserving (sub_preserving c)).locallyIntegrable
      (by norm_num)
  · intro φ hφ hc i j
    have hs : ContDiff ℝ ∞ (fun x : E3 => φ (x + c)) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have he (x : E3) :
        fderiv ℝ (fun y : E3 => φ (y + c)) x = fderiv ℝ φ (x + c) := by
      have h := ((hφ.differentiable (by simp) (x + c)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).add_const c)).fderiv
      simpa [Function.comp_def] using h
    have hp := hw.weak.parts (fun x => φ (x + c)) hs (compact_translate hc c) i j
    simp_rw [he] at hp
    rw [← integral_add_right_eq_self
      (fun x => w (x - c) i * fderiv ℝ φ x (basisVec j)) c,
      ← integral_add_right_eq_self (fun x => G (x - c) i j * φ x) c]
    simpa only [add_sub_cancel_right] using hp

private def WholeGrad (w : E3 → E3) (G : E3 → M3) : Prop :=
  IsWeakGrad w G ∧ (∀ i, MemLp (fun x => w x i) 2 volume) ∧
    (∀ i j, MemLp (fun x => G x i j) 2 volume)

private theorem wholeGrad_sum {ι : Type} {S : Set E3} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma S w G) (d : ι → E3) (t : Finset ι) :
    WholeGrad (fun x => ∑ p ∈ t, w (x - d p))
      (fun x => ∑ p ∈ t, G (x - d p)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : MemLp (fun _ : E3 => (0 : ℝ)) 2 volume := by simp [MemLp]
    refine ⟨⟨fun _ => hz.locallyIntegrable (by norm_num),
      fun _ _ => hz.locallyIntegrable (by norm_num), ?_⟩, fun _ => hz, fun _ _ => hz⟩
    intros
    simp
  | @insert p t hp ih =>
    simp only [Finset.sum_insert hp]
    refine ⟨(weak_translate hw (d p)).add ih.1, ?_, ?_⟩
    · intro i
      exact ((hw.l2_w i).comp_measurePreserving (sub_preserving (d p))).add (ih.2.1 i)
    · intro i j
      exact ((hw.l2_G i j).comp_measurePreserving (sub_preserving (d p))).add
        (ih.2.2 i j)

private def Separated {ι : Type} (d : ι → E3) (r : ℝ) : Prop :=
  ∀ p q, p ≠ q → 2 * r ≤ ‖d q - d p‖

private theorem separated_unique {ι : Type} {d : ι → E3} {r : ℝ}
    (hd : Separated d r) {p q : ι} {x : E3}
    (hp : ‖x - d p‖ < r) (hq : ‖x - d q‖ < r) : p = q := by
  by_contra h
  have ht := norm_sub_le (x - d p) (x - d q)
  rw [show x - d p - (x - d q) = d q - d p by abel] at ht
  linarith [hd p q h]

private theorem finite_near_compact {ι : Type} {d : ι → E3} {r : ℝ}
    (hr : 0 < r) (hd : Separated d r) (C : Set E3) (hC : IsCompact C) :
    ∃ t : Finset ι, ∀ x ∈ C, ∀ p, ‖x - d p‖ < r → p ∈ t := by
  classical
  let D := (fun z : E3 × E3 => z.1 - z.2) ''
    (C ×ˢ Metric.closedBall (0 : E3) r)
  have hD : IsCompact D :=
    (hC.prod (isCompact_closedBall (0 : E3) r)).image (by fun_prop)
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover
    (fun z : E3 => Metric.ball z r) (fun _ => Metric.isOpen_ball)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have hfin : (⋃ z ∈ (↑t : Set E3), {p : ι | d p ∈ Metric.ball z r}).Finite := by
    apply t.finite_toSet.biUnion
    intro z _
    apply Set.Subsingleton.finite
    intro p hp q hq
    apply separated_unique hd (x := z)
    · rw [← dist_eq_norm, dist_comm]
      exact hp
    · rw [← dist_eq_norm, dist_comm]
      exact hq
  refine ⟨hfin.toFinset, ?_⟩
  intro x hx p hp
  have hm : d p ∈ D := by
    refine ⟨(x, x - d p), ⟨hx, ?_⟩, ?_⟩
    · simpa [Metric.mem_closedBall] using hp.le
    · dsimp
      abel
  obtain ⟨z, hz⟩ := mem_iUnion.mp (ht hm)
  obtain ⟨hzt, hzp⟩ := mem_iUnion.mp hz
  apply hfin.mem_toFinset.mpr
  exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzt, hzp⟩⟩

private def patch {ι V : Type} [Zero V] (d : ι → E3) (a L : ℝ)
    (u : E3 → V) (x : E3) : V := by
  classical
  exact if h : ∃ p, x - d p ∈ shell a L then u (x - d h.choose) else 0

private theorem patch_on {ι V : Type} [Zero V] {d : ι → E3} {a L : ℝ}
    (hd : Separated d (L * a)) (u : E3 → V) {x : E3} {p : ι}
    (hp : x - d p ∈ shell a L) :
    patch d a L u x = u (x - d p) := by
  classical
  have h : ∃ q, x - d q ∈ shell a L := ⟨p, hp⟩
  have he : h.choose = p := separated_unique hd h.choose_spec.2 hp.2
  rw [patch, dif_pos h, he]

private theorem patch_off {ι V : Type} [Zero V] {d : ι → E3} {a L : ℝ}
    (u : E3 → V) {x : E3} (h : ¬∃ p, x - d p ∈ shell a L) :
    patch d a L u x = 0 := by
  classical
  rw [patch, dif_neg h]

private theorem patch_sum {ι V : Type} [AddCommMonoid V] {d : ι → E3}
    {a L : ℝ} (hd : Separated d (L * a)) (u : E3 → V)
    (t : Finset ι) (x : E3)
    (ht : ∀ p, x - d p ∈ shell a L → p ∈ t)
    (hz : ∀ p, x - d p ∉ shell a L → u (x - d p) = 0) :
    (∑ p ∈ t, u (x - d p)) = patch d a L u x := by
  classical
  by_cases h : ∃ p, x - d p ∈ shell a L
  · obtain ⟨p, hp⟩ := h
    rw [patch_on hd u hp]
    apply Finset.sum_eq_single p
    · intro q _ hq
      exact hz q (fun h => hq (separated_unique hd h.2 hp.2))
    · exact fun hn => (hn (ht p hp)).elim
  · rw [patch_off u h]
    exact Finset.sum_eq_zero (fun p _ => hz p (fun hp => h ⟨p, hp⟩))

private theorem patch_local {ι : Type} [Countable ι] {d : ι → E3}
    {a L : ℝ} (hr : 0 < L * a) (hd : Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G)
    (C : Set E3) (hC : IsCompact C) :
    ∃ u A, WholeGrad u A ∧
      ∀ᵐ x, x ∈ C → u x = patch d a L w x ∧ A x = patch d a L G x := by
  obtain ⟨t, ht⟩ := finite_near_compact hr hd C hC
  refine ⟨_, _, wholeGrad_sum hw d t, ?_⟩
  have hz : ∀ᵐ x, ∀ p, (x - d p ∉ shell a L → w (x - d p) = 0) ∧
      (x - d p ∉ shell a L → G (x - d p) = 0) := by
    rw [ae_all_iff]
    intro p
    exact (sub_preserving (d p)).quasiMeasurePreserving.ae
      (hw.zero_off.and (shell_grad_zero hw))
  filter_upwards [hz] with x hx
  intro hxc
  have hmem (p : ι) (hp : x - d p ∈ shell a L) : p ∈ t :=
    ht x hxc p hp.2
  exact ⟨patch_sum hd w t x hmem (fun p => (hx p).1),
    patch_sum hd G t x hmem (fun p => (hx p).2)⟩

private theorem patch_weak {ι : Type} [Countable ι] {d : ι → E3}
    {a L : ℝ} (hr : 0 < L * a) (hd : Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    IsWeakGrad (patch d a L w) (patch d a L G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    obtain ⟨u, A, hu, he⟩ :=
      patch_local hr hd hw _ (isCompact_closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    apply Integrable.congr
      ((hu.1.locInt_u i).integrableOn_isCompact (isCompact_closedBall x 1))
    rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
    filter_upwards [he] with y hy
    intro hym
    rw [(hy hym).1]
  · intro i j x
    obtain ⟨u, A, hu, he⟩ :=
      patch_local hr hd hw _ (isCompact_closedBall x 1)
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    apply Integrable.congr
      ((hu.1.locInt_G i j).integrableOn_isCompact (isCompact_closedBall x 1))
    rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
    filter_upwards [he] with y hy
    intro hym
    rw [(hy hym).2]
  · intro φ hφ hc i j
    obtain ⟨u, A, hu, he⟩ := patch_local hr hd hw (tsupport φ) hc
    have h₁ :
        (∫ x, patch d a L w x i * fderiv ℝ φ x (basisVec j)) =
          ∫ x, u x i * fderiv ℝ φ x (basisVec j) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases h : x ∈ tsupport φ
      · rw [(hx h).1]
      · simp [fderiv_zero_outside h]
    have h₂ :
        (∫ x, patch d a L G x i j * φ x) = ∫ x, A x i j * φ x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      by_cases h : x ∈ tsupport φ
      · rw [(hx h).2]
      · have hz : φ x = 0 := by
          by_contra hn
          exact h (subset_closure (show x ∈ Function.support φ from hn))
        simp [hz]
    rw [h₁, h₂]
    exact hu.1.parts φ hφ hc i j

private theorem patch_div {ι : Type} [Countable ι] {d : ι → E3}
    {a L : ℝ} (hd : Separated d (L * a)) {G : E3 → M3}
    (hg : IsSolenoidal G) : IsSolenoidal (patch d a L G) := by
  have h : ∀ᵐ x, ∀ p, (G (x - d p)).trace = 0 := by
    rw [ae_all_iff]
    intro p
    exact (sub_preserving (d p)).quasiMeasurePreserving.ae hg
  filter_upwards [h] with x hx
  by_cases he : ∃ p, x - d p ∈ shell a L
  · obtain ⟨p, hp⟩ := he
    rw [patch_on hd G hp]
    exact hx p
  · rw [patch_off G he]
    simp

private theorem patch_l2 {ι : Type} [Countable ι] {d : ι → E3}
    {a L : ℝ} (hr : 0 < L * a) (hd : Separated d (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G)
    {D C : Set E3} (hDC : D ⊆ C) (hC : IsCompact C) :
    (∀ i, MemLp (fun x => patch d a L w x i) 2 (volume.restrict D)) ∧
      (∀ i j, MemLp (fun x => patch d a L G x i j) 2 (volume.restrict D)) := by
  obtain ⟨u, A, hu, he⟩ := patch_local hr hd hw C hC
  have he' : ∀ᵐ x ∂(volume.restrict C),
      u x = patch d a L w x ∧ A x = patch d a L G x :=
    (ae_restrict_iff' hC.measurableSet).mpr he
  constructor
  · intro i
    have hm : MemLp (fun x => patch d a L w x i) 2 (volume.restrict C) := by
      have heq : (fun x => u x i) =ᵐ[volume.restrict C]
          (fun x => patch d a L w x i) := by
        filter_upwards [he'] with x hx
        rw [hx.1]
      exact (memLp_congr_ae heq).mp
        ((hu.2.1 i).mono_measure Measure.restrict_le_self)
    exact hm.mono_measure (Measure.restrict_mono hDC le_rfl)
  · intro i j
    have hm : MemLp (fun x => patch d a L G x i j) 2 (volume.restrict C) := by
      have heq : (fun x => A x i j) =ᵐ[volume.restrict C]
          (fun x => patch d a L G x i j) := by
        filter_upwards [he'] with x hx
        rw [hx.2]
      exact (memLp_congr_ae heq).mp
        ((hu.2.2 i j).mono_measure Measure.restrict_le_self)
    exact hm.mono_measure (Measure.restrict_mono hDC le_rfl)

private theorem shift_add (Lx Lz : ℝ) (m n : Fin 2 → ℤ) :
    slabShift Lx Lz (m + n) = slabShift Lx Lz m + slabShift Lx Lz n := by
  simp only [slabShift, Pi.add_apply, Int.cast_add, add_mul, add_smul]
  abel

private theorem shift_sub (Lx Lz : ℝ) (m n : Fin 2 → ℤ) :
    slabShift Lx Lz (m - n) = slabShift Lx Lz m - slabShift Lx Lz n := by
  simp only [slabShift, Pi.sub_apply, Int.cast_sub, sub_mul, sub_smul]
  abel

private theorem shift_x (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 0 = (m 0 : ℝ) * Lx := by
  simp [slabShift, basisVec]

private theorem shift_y (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 1 = 0 := by
  simp [slabShift, basisVec]

private theorem shift_z (Lx Lz : ℝ) (m : Fin 2 → ℤ) :
    slabShift Lx Lz m 2 = (m 1 : ℝ) * Lz := by
  simp [slabShift, basisVec]

private theorem cell_measurable (Lx H Lz : ℝ) :
    MeasurableSet (slabCell Lx H Lz) := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => x i) := by fun_prop
  exact ((isClosed_le continuous_const (hc 0)).measurableSet.inter
    (isOpen_lt (hc 0) continuous_const).measurableSet).inter
    (((isOpen_lt continuous_const (hc 1)).measurableSet.inter
      (isOpen_lt (hc 1) continuous_const).measurableSet).inter
      ((isClosed_le continuous_const (hc 2)).measurableSet.inter
        (isOpen_lt (hc 2) continuous_const).measurableSet))

private theorem cell_compact_cover (Lx H Lz : ℝ) :
    ∃ C : Set E3, IsCompact C ∧ slabCell Lx H Lz ⊆ C := by
  refine ⟨Metric.closedBall 0 (Real.sqrt (Lx ^ 2 + H ^ 2 + Lz ^ 2)),
    isCompact_closedBall _ _, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h₀ := hx.1
  have h₁ := hx.2.1
  have h₂ := hx.2.2
  exact add_le_add (add_le_add
    (pow_le_pow_left₀ h₀.1 h₀.2.le 2)
    (pow_le_pow_left₀ h₁.1.le h₁.2.le 2))
    (pow_le_pow_left₀ h₂.1 h₂.2.le 2)

private theorem coord_abs_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  calc
    |x i| = Real.sqrt (‖x i‖ ^ 2) := by simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    _ ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem fit_interval {P : ℝ} (hP : 0 < P) (b : ℝ) :
    ∃! n : ℤ, 0 ≤ b + (n : ℝ) * P ∧ b + (n : ℝ) * P < P := by
  have he (n : ℤ) :
      (0 ≤ b + (n : ℝ) * P ∧ b + (n : ℝ) * P < P) ↔ ⌊b / P⌋ = -n := by
    rw [Int.floor_eq_iff, le_div_iff₀ hP, div_lt_iff₀ hP, Int.cast_neg]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  refine ⟨-⌊b / P⌋, (he _).mpr (by simp), ?_⟩
  intro n hn
  rw [(he n).mp hn, neg_neg]

private abbrev CopyIndex (N : ℕ) := Fin N × (Fin 2 → ℤ)

private def copyCenter {Lx H Lz : ℝ} {N : ℕ} (S : SlabArrangement Lx H Lz N)
    (p : CopyIndex N) : E3 :=
  S.center p.1 + slabShift Lx Lz p.2

section Copies

variable {Lx H Lz : ℝ} {N : ℕ} (S : SlabArrangement Lx H Lz N)
variable {a L : ℝ}

private theorem copy_separated
    (hsep : ∀ (i j : Fin N) (m : Fin 2 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * a) ≤ ‖S.center j + slabShift Lx Lz m - S.center i‖) :
    Separated (copyCenter S) (L * a) := by
  intro p q hpq
  have h : p.1 ≠ q.1 ∨ q.2 - p.2 ≠ 0 := by
    by_cases he : p.1 = q.1
    · right
      intro h
      exact hpq (Prod.ext he (sub_eq_zero.mp h).symm)
    · exact Or.inl he
  have hh := hsep p.1 q.1 (q.2 - p.2) h
  rw [shift_sub] at hh
  have he :
      S.center q.1 + (slabShift Lx Lz q.2 - slabShift Lx Lz p.2) - S.center p.1 =
        copyCenter S q - copyCenter S p := by
    unfold copyCenter
    abel
  rwa [he] at hh

private theorem patch_periodic {V : Type} [Zero V]
    (hd : Separated (copyCenter S) (L * a)) (u : E3 → V)
    (m : Fin 2 → ℤ) (x : E3) :
    patch (copyCenter S) a L u (x + slabShift Lx Lz m) =
      patch (copyCenter S) a L u x := by
  by_cases h : ∃ p, x - copyCenter S p ∈ shell a L
  · obtain ⟨p, hp⟩ := h
    let q : CopyIndex N := (p.1, p.2 + m)
    have he : x + slabShift Lx Lz m - copyCenter S q = x - copyCenter S p := by
      simp only [q, copyCenter, shift_add]
      abel
    have hq : x + slabShift Lx Lz m - copyCenter S q ∈ shell a L := by
      rwa [he]
    rw [patch_on hd u hq, patch_on hd u hp, he]
  · have h' : ¬∃ p, x + slabShift Lx Lz m - copyCenter S p ∈ shell a L := by
      rintro ⟨p, hp⟩
      let q : CopyIndex N := (p.1, p.2 - m)
      have he : x - copyCenter S q =
          x + slabShift Lx Lz m - copyCenter S p := by
        simp only [q, copyCenter, shift_sub]
        abel
      exact h ⟨q, he.symm ▸ hp⟩
    rw [patch_off u h', patch_off u h]

private theorem copy_height
    (hwall : ∀ i, L * a ≤ S.center i 1 ∧ S.center i 1 + L * a ≤ H)
    (p : CopyIndex N) {y : E3} (hy : y ∈ shell a L) :
    0 < (y + copyCenter S p) 1 ∧ (y + copyCenter S p) 1 < H := by
  have hb := abs_lt.mp ((coord_abs_le y 1).trans_lt hy.2)
  have hh := hwall p.1
  simp only [copyCenter, PiLp.add_apply, shift_y, add_zero]
  constructor <;> linarith

private theorem patch_wall {V : Type} [Zero V] (u : E3 → V)
    (hwall : ∀ i, L * a ≤ S.center i 1 ∧ S.center i 1 + L * a ≤ H)
    (x : E3) (hx : x 1 ≤ 0 ∨ H ≤ x 1) :
    patch (copyCenter S) a L u x = 0 := by
  apply patch_off
  rintro ⟨p, hp⟩
  have hh := copy_height S hwall p hp
  rw [sub_add_cancel] at hh
  rcases hx with hx | hx
  · exact (not_lt_of_ge hx) hh.1
  · exact (not_lt_of_ge hx) hh.2

private theorem copy_not_solid (ha : 0 < a) (hL : 1 < L)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hd : Separated (copyCenter S) (L * a))
    {p : CopyIndex N} {x : E3} (hp : x - copyCenter S p ∈ shell a L) :
    x ∉ S.solid := by
  intro hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hi
  obtain ⟨y, hy, rfl⟩ := hm
  rw [hball, Metric.mem_closedBall, dist_eq_norm] at hy
  let q : CopyIndex N := (i, m)
  have he : y + slabShift Lx Lz m - copyCenter S q = y - S.center i := by
    simp only [copyCenter, q]
    abel
  have hq : ‖y + slabShift Lx Lz m - copyCenter S q‖ ≤ a := by
    rwa [he]
  have hal : a < L * a := by nlinarith
  have heq := separated_unique hd hp.2 (hq.trans_lt hal)
  rw [heq] at hp
  exact (not_lt_of_ge hq) hp.1

private theorem patch_rigid (ha : 0 < a) (hL : 1 < L)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hd : Separated (copyCenter S) (L * a)) (w : E3 → E3) :
    S.IsRigidOn (patch (copyCenter S) a L w) (fun _ => 0) (fun _ => 0) := by
  intro i
  filter_upwards [ae_restrict_mem (S.compact i).measurableSet] with x hx
  have hs : x ∈ S.solid := by
    apply mem_iUnion.mpr
    refine ⟨i, mem_iUnion.mpr ⟨0, x, hx, ?_⟩⟩
    simp [slabShift]
  have hn : ¬∃ p, x - copyCenter S p ∈ shell a L := by
    rintro ⟨p, hp⟩
    exact copy_not_solid S ha hL hball hd hp hs
  rw [patch_off w hn]
  have hz (v : E3) : cross3 0 v = 0 := by
    ext k
    fin_cases k <;> simp [cross3]
  simp [hz]

private theorem fluid_measurable : MeasurableSet S.fluid := by
  apply (cell_measurable Lx H Lz).diff
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro m
  exact ((S.compact i).image
    (show Continuous (fun x : E3 => x + slabShift Lx Lz m) by fun_prop)).measurableSet

private theorem copy_cell_unique (hLx : 0 < Lx) (hLz : 0 < Lz)
    (hwall : ∀ i, L * a ≤ S.center i 1 ∧ S.center i 1 + L * a ≤ H)
    (i : Fin N) {y : E3} (hy : y ∈ shell a L) :
    ∃! m : Fin 2 → ℤ, y + copyCenter S (i, m) ∈ slabCell Lx H Lz := by
  obtain ⟨k, hk, hk'⟩ := fit_interval hLx (y 0 + S.center i 0)
  obtain ⟨l, hl, hl'⟩ := fit_interval hLz (y 2 + S.center i 2)
  have he (m : Fin 2 → ℤ) :
      y + copyCenter S (i, m) ∈ slabCell Lx H Lz ↔
        (0 ≤ y 0 + S.center i 0 + (m 0 : ℝ) * Lx ∧
          y 0 + S.center i 0 + (m 0 : ℝ) * Lx < Lx) ∧
        (0 ≤ y 2 + S.center i 2 + (m 1 : ℝ) * Lz ∧
          y 2 + S.center i 2 + (m 1 : ℝ) * Lz < Lz) := by
    have hh := copy_height S hwall (i, m) hy
    change (_ ∧ (_ ∧ _) ∧ _) ↔ _
    simp only [hh.1, hh.2, true_and]
    simp only [copyCenter, PiLp.add_apply, shift_x, shift_z, add_assoc]
  refine ⟨![k, l], (he _).mpr ⟨hk, hl⟩, ?_⟩
  intro m hm
  have h := (he m).mp hm
  funext j
  fin_cases j
  · exact hk' _ h.1
  · exact hl' _ h.2

private theorem copy_cell_finite (hr : 0 < L * a)
    (hd : Separated (copyCenter S) (L * a)) :
    ∃ t : Finset (Fin 2 → ℤ), ∀ p : CopyIndex N, ∀ y ∈ shell a L,
      y + copyCenter S p ∈ slabCell Lx H Lz → p.2 ∈ t := by
  classical
  obtain ⟨C, hC, hsub⟩ := cell_compact_cover Lx H Lz
  obtain ⟨u, hu⟩ := finite_near_compact hr hd C hC
  refine ⟨u.image Prod.snd, ?_⟩
  intro p y hy hx
  apply Finset.mem_image.mpr
  refine ⟨p, hu _ (hsub hx) p ?_, rfl⟩
  rw [add_sub_cancel_right]
  exact hy.2

private def copyPiece (S : SlabArrangement Lx H Lz N) (a L : ℝ)
    (p : CopyIndex N) : Set E3 :=
  shell a L ∩ (fun y => y + copyCenter S p) ⁻¹' slabCell Lx H Lz

private theorem copyPiece_measurable (a L : ℝ) (p : CopyIndex N) :
    MeasurableSet (copyPiece S a L p) := by
  apply (shell_measurable a L).inter
  exact (cell_measurable Lx H Lz).preimage (by fun_prop)

private theorem unfold_shell_integral (hLx : 0 < Lx) (hLz : 0 < Lz)
    (ha : 0 < a) (hL : 1 < L)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hwall : ∀ i, L * a ≤ S.center i 1 ∧ S.center i 1 + L * a ≤ H)
    (hd : Separated (copyCenter S) (L * a))
    (F : E3 → ℝ) (g : Fin N → E3 → ℝ)
    (hg : ∀ i, IntegrableOn (g i) (shell a L) volume)
    (hon : ∀ (p : CopyIndex N) x, x - copyCenter S p ∈ shell a L →
      F x = g p.1 (x - copyCenter S p))
    (hoff : ∀ x, (¬∃ p, x - copyCenter S p ∈ shell a L) → F x = 0) :
    (∫ x in S.fluid, F x) = ∑ i, ∫ y in shell a L, g i y := by
  classical
  have hr : 0 < L * a := mul_pos (by linarith) ha
  obtain ⟨t, ht⟩ := copy_cell_finite S hr hd
  let T : Finset (CopyIndex N) := Finset.univ ×ˢ t
  let v : CopyIndex N → E3 → ℝ :=
    fun p => (copyPiece S a L p).indicator (g p.1)
  have hv (p : CopyIndex N) : Integrable (v p) volume := by
    apply (integrable_indicator_iff (copyPiece_measurable S a L p)).mpr
    exact (hg p.1).mono_set inter_subset_left
  have hvt (p : CopyIndex N) :
      Integrable (fun x => v p (x - copyCenter S p)) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (hv p)).comp_measurePreserving
        (sub_preserving (copyCenter S p)))
  have hsum : S.fluid.indicator F =
      fun x => ∑ p ∈ T, v p (x - copyCenter S p) := by
    funext x
    by_cases hc : x ∈ slabCell Lx H Lz
    · by_cases h : ∃ p, x - copyCenter S p ∈ shell a L
      · obtain ⟨p, hp⟩ := h
        have hf : x ∈ S.fluid :=
          ⟨hc, copy_not_solid S ha hL hball hd hp⟩
        have hpc : x - copyCenter S p ∈ copyPiece S a L p :=
          ⟨hp, by simpa only [mem_preimage, sub_add_cancel] using hc⟩
        have hpt : p ∈ T :=
          Finset.mem_product.mpr ⟨Finset.mem_univ _, ht p _ hp hpc.2⟩
        rw [Set.indicator_of_mem hf, hon p x hp, Finset.sum_eq_single p]
        · exact (Set.indicator_of_mem hpc (g p.1)).symm
        · intro q _ hq
          have hn : x - copyCenter S q ∉ copyPiece S a L q := by
            intro h
            exact hq (separated_unique hd h.1.2 hp.2)
          exact Set.indicator_of_notMem hn _
        · exact fun hn => (hn hpt).elim
      · have hz : S.fluid.indicator F x = 0 := by
          by_cases hf : x ∈ S.fluid
          · rw [Set.indicator_of_mem hf, hoff x h]
          · exact Set.indicator_of_notMem hf _
        rw [hz]
        symm
        apply Finset.sum_eq_zero
        intro p _
        have hn : x - copyCenter S p ∉ copyPiece S a L p := fun hp => h ⟨p, hp.1⟩
        exact Set.indicator_of_notMem hn _
    · have hf : x ∉ S.fluid := fun h => hc h.1
      rw [Set.indicator_of_notMem hf]
      symm
      apply Finset.sum_eq_zero
      intro p _
      have hn : x - copyCenter S p ∉ copyPiece S a L p := by
        intro hp
        apply hc
        have h := hp.2
        change x - copyCenter S p + copyCenter S p ∈ slabCell Lx H Lz at h
        rwa [sub_add_cancel] at h
      exact Set.indicator_of_notMem hn _
  have htrans (p : CopyIndex N) :
      (∫ x, v p (x - copyCenter S p)) = ∫ y, v p y := by
    simp only [sub_eq_add_neg]
    exact integral_add_right_eq_self (v p) (-copyCenter S p)
  rw [← integral_indicator (fluid_measurable S), hsum,
    (sum_integral_aux T (fun p x => v p (x - copyCenter S p)) hvt).2]
  simp_rw [htrans]
  dsimp only [T]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (sum_integral_aux t (fun m => v (i, m)) (fun m => hv (i, m))).2,
    ← integral_indicator (shell_measurable a L)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (∑ m ∈ t, v (i, m) y) = (shell a L).indicator (g i) y
  by_cases hy : y ∈ shell a L
  · obtain ⟨m, hm, hm'⟩ := copy_cell_unique S hLx hLz hwall i hy
    have hmt : m ∈ t := ht (i, m) y hy hm
    rw [Set.indicator_of_mem hy, Finset.sum_eq_single m]
    · exact Set.indicator_of_mem
        (show y ∈ copyPiece S a L (i, m) from ⟨hy, hm⟩) _
    · intro n _ hn
      have hno : y ∉ copyPiece S a L (i, n) := fun h => hn (hm' n h.2)
      exact Set.indicator_of_notMem hno _
    · exact fun hn => (hn hmt).elim
  · rw [Set.indicator_of_notMem hy]
    apply Finset.sum_eq_zero
    intro m _
    have hn : y ∉ copyPiece S a L (i, m) := fun h => hy h.1
    exact Set.indicator_of_notMem hn _

private theorem shell_slab_field (ha : 0 < a) (hL : 1 < L)
    (hwall : ∀ i, L * a ≤ S.center i 1 ∧ S.center i 1 + L * a ≤ H)
    (hd : Separated (copyCenter S) (L * a))
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    IsSlabField Lx H Lz (patch (copyCenter S) a L w) (patch (copyCenter S) a L G) := by
  have hr : 0 < L * a := mul_pos (by linarith) ha
  obtain ⟨C, hc, hsub⟩ := cell_compact_cover Lx H Lz
  obtain ⟨hw₂, hG₂⟩ := patch_l2 hr hd hw hsub hc
  exact ⟨patch_weak hr hd hw, patch_periodic S hd w, patch_periodic S hd G,
    Filter.Eventually.of_forall (patch_wall S w hwall), hw₂, hG₂⟩

end Copies

private theorem shell_energy {a L μ : ℝ} {w : E3 → E3} {G : E3 → M3}
    (hw : IsH10Sigma (shell a L) w G) :
    (∫ x in shell a L, 2 * μ * frob (symPart (G x)) (symPart (G x))) =
      μ * gradSq G := by
  let e : E3 → ℝ := fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))
  have he : (∫ x in shell a L, e x) = ∫ x, e x := by
    rw [← integral_indicator (shell_measurable a L)]
    apply integral_congr_ae
    filter_upwards [shell_grad_zero hw] with x hx
    by_cases hm : x ∈ shell a L
    · exact Set.indicator_of_mem hm _
    · rw [Set.indicator_of_notMem hm]
      simp [e, hx hm, frob, symPart]
  change (∫ x in shell a L, e x) = _
  rw [he, ← korn_identity (shell_bounded a L) hw, ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  unfold e
  ring

/-- The images of a test flow in the shell `a < |x| < L a`, moved to every sphere and repeated
periodically: if the shells are disjoint and lie in the cell, the sum is a test field that vanishes
on all spheres. Its dissipation is the sum over the spheres, and so is its pairing with a force. -/
theorem exists_shell_sum {Lx H Lz : ℝ} (hLx : 0 < Lx) (hH : 0 < H) (hLz : 0 < Lz) {N : ℕ}
    (S : SlabArrangement Lx H Lz N) {a L μ : ℝ} (ha : 0 < a) (hL : 1 < L) (hμ : 0 < μ)
    (hball : ∀ i, S.B i = Metric.closedBall (S.center i) a)
    (hwall : ∀ i, L * a ≤ S.center i 1 ∧ S.center i 1 + L * a ≤ H)
    (hsep : ∀ (i j : Fin N) (m : Fin 2 → ℤ), (i ≠ j ∨ m ≠ 0) →
      2 * (L * a) ≤ ‖S.center j + slabShift Lx Lz m - S.center i‖)
    {w : E3 → E3} {G : E3 → M3} (hw : IsH10Sigma (shell a L) w G) :
    ∃ W K, S.IsRigTest W K (fun _ => 0) (fun _ => 0) ∧
      dissip μ S.fluid K = N * (μ * gradSq G) ∧
      ∀ f : E3 → E3, (∀ i, LocallyIntegrable (fun x => f x i) volume) →
        (∀ (m : Fin 2 → ℤ) x, f (x + slabShift Lx Lz m) = f x) →
        (∀ i, IntegrableOn (fun x => ⟪f (S.center i + x), w x⟫) (shell a L) volume) →
        ∫ x in S.fluid, ⟪f x, W x⟫ = ∑ i, pairing (shell a L) (fun x => f (S.center i + x)) w := by
  have hd := copy_separated S hsep
  let W := patch (copyCenter S) a L w
  let K := patch (copyCenter S) a L G
  refine ⟨W, K, ⟨shell_slab_field S ha hL hwall hd hw, patch_div hd hw.div,
    patch_rigid S ha hL hball hd w⟩, ?_, ?_⟩
  · let e : E3 → ℝ := fun x => 2 * μ * frob (symPart (G x)) (symPart (G x))
    have hG₂ : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (shell a L)) :=
      fun i j => (hw.l2_G i j).mono_measure Measure.restrict_le_self
    have he : IntegrableOn e (shell a L) volume :=
      (integrableOn_frob_symPart hG₂ hG₂).const_mul (2 * μ)
    have hunfold := unfold_shell_integral S hLx hLz ha hL hball hwall hd
      (fun x => 2 * μ * frob (symPart (K x)) (symPart (K x)))
      (fun _ => e) (fun _ => he)
      (by
        intro p x hp
        dsimp only [K, e]
        rw [patch_on hd G hp])
      (by
        intro x hx
        dsimp only [K]
        rw [patch_off G hx]
        simp [symPart, frob])
    change (∫ x in S.fluid, 2 * μ * frob (symPart (K x)) (symPart (K x))) = _
    rw [hunfold]
    have heq : (∫ x in shell a L, e x) = μ * gradSq G := shell_energy hw
    simp [heq, nsmul_eq_mul]
  · intro f _ hf hi
    unfold pairing
    apply unfold_shell_integral S hLx hLz ha hL hball hwall hd
      (fun x => ⟪f x, W x⟫) (fun i x => ⟪f (S.center i + x), w x⟫) hi
    · intro p x hp
      have he : S.center p.1 + (x - copyCenter S p) + slabShift Lx Lz p.2 = x := by
        unfold copyCenter
        abel
      have hfp : f x = f (S.center p.1 + (x - copyCenter S p)) := by
        calc
          f x = f (S.center p.1 + (x - copyCenter S p) + slabShift Lx Lz p.2) :=
            congrArg f he.symm
          _ = _ := hf p.2 _
      dsimp only [W]
      rw [patch_on hd w hp, hfp]
    · intro x hx
      dsimp only [W]
      rw [patch_off w hx]
      simp

end SuspensionViscosity
