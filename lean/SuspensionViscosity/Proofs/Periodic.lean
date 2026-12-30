-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MeanZero

/-!
# Periodic fields with a weak gradient
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace Pointwise

variable {b : Module.Basis (Fin 3) ℝ E3}

theorem IsPer.comp {X Y : Type*} {f : E3 → X} (hf : IsPer b f) (g : X → Y) :
    IsPer b (fun x => g (f x)) := fun m x => congrArg g (hf m x)

theorem IsH1Per.add {u v : E3 → E3} {G H : E3 → M3} (hu : IsH1Per b u G) (hv : IsH1Per b v H) :
    IsH1Per b (fun x => u x + v x) (fun x => G x + H x) where
  weak := hu.weak.add hv.weak
  per_u m x := by beta_reduce; rw [hu.per_u m x, hv.per_u m x]
  per_G m x := by beta_reduce; rw [hu.per_G m x, hv.per_G m x]
  l2_u i := (hu.l2_u i).add (hv.l2_u i)
  l2_G i j := (hu.l2_G i j).add (hv.l2_G i j)

theorem IsH1Per.smul {u : E3 → E3} {G : E3 → M3} (r : ℝ) (hu : IsH1Per b u G) :
    IsH1Per b (fun x => r • u x) (fun x => r • G x) where
  weak := hu.weak.smul r
  per_u m x := by beta_reduce; rw [hu.per_u m x]
  per_G m x := by beta_reduce; rw [hu.per_G m x]
  l2_u i := (hu.l2_u i).const_smul r
  l2_G i j := (hu.l2_G i j).const_smul r

theorem measurableSet_cell : MeasurableSet (cell b) := ZSpan.fundamentalDomain_measurableSet b

theorem volume_cell_lt_top : volume (cell b) < ⊤ :=
  (ZSpan.fundamentalDomain_isBounded b).measure_lt_top

theorem vol_cell_pos : 0 < vol (cell b) :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) volume_cell_lt_top.ne

theorem isH1Per_const (W : E3) : IsH1Per b (fun _ => W) (fun _ => 0) where
  weak := by
    have h := isWeakGrad_affine W 0
    have h0 : ∀ x : E3, W + mulV 0 x = W := fun x => by ext i; simp [mulV]
    simpa only [h0] using h
  per_u _ _ := rfl
  per_G _ _ := rfl
  l2_u i := by
    have : IsFiniteMeasure (volume.restrict (cell b)) := ⟨by simpa using volume_cell_lt_top⟩
    exact memLp_const (W i)
  l2_G i j := by simp

/-- Every element of the lattice is a lattice vector. -/
theorem exists_latticeVec (g : (Submodule.span ℤ (Set.range b)).toAddSubgroup) :
    ∃ m : Fin 3 → ℤ, (g : E3) = latticeVec b m := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp g.2
  refine ⟨c, ?_⟩
  rw [← hc, latticeVec]
  exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (c i) (b i)).symm

theorem latticeVec_mem (m : Fin 3 → ℤ) :
    latticeVec b m ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

instance : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
  inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem isAddFundamentalDomain_cell :
    IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup (cell b)
      (volume : Measure E3) :=
  ZSpan.isAddFundamentalDomain' b volume

theorem IsPer.vadd {X : Type*} {f : E3 → X} (hf : IsPer b f)
    (g : (Submodule.span ℤ (Set.range b)).toAddSubgroup) (x : E3) : f (g +ᵥ x) = f x := by
  obtain ⟨m, hm⟩ := exists_latticeVec g
  have : g +ᵥ x = x + latticeVec b m := by
    rw [← hm, add_comm]; rfl
  rw [this, hf]

theorem isAddFundamentalDomain_vadd_cell (z : E3) :
    IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup (z +ᵥ cell b)
      (volume : Measure E3) :=
  isAddFundamentalDomain_cell.vadd_of_comm z

/-- The integral of a periodic function over a cell does not change under translations. -/
theorem IsPer.setIntegral_add {f : E3 → ℝ} (hf : IsPer b f) (z : E3) :
    ∫ x in cell b, f (x + z) = ∫ x in cell b, f x := by
  have h1 := (measurePreserving_vadd z (volume : Measure E3)).setIntegral_image_emb
    (measurableEmbedding_const_vadd z) f (cell b)
  have h2 := (isAddFundamentalDomain_vadd_cell (b := b) z).setIntegral_eq
    isAddFundamentalDomain_cell (f := f) hf.vadd
  rw [← h2]
  refine Eq.trans ?_ h1.symm
  simp only [vadd_eq_add, add_comm z]

theorem IsPer.integrableOn_add {f : E3 → ℝ} (hf : IsPer b f) (hi : IntegrableOn f (cell b) volume)
    (z : E3) : IntegrableOn (fun x => f (x + z)) (cell b) volume := by
  have h1 := (measurePreserving_vadd z (volume : Measure E3)).integrableOn_image
    (measurableEmbedding_const_vadd z) (f := f) (s := cell b)
  have h2 := ((isAddFundamentalDomain_vadd_cell (b := b) z).integrableOn_iff
    isAddFundamentalDomain_cell (f := f) hf.vadd).mpr hi
  have h3 := h1.mp h2
  have he : (f ∘ fun x => z +ᵥ x) = fun x => f (x + z) := by
    funext x
    simp only [Function.comp, vadd_eq_add, add_comm z]
  rwa [he] at h3

theorem IsPer.transInv {f : E3 → ℝ} (hf : IsPer b f) (hi : IntegrableOn f (cell b) volume) :
    TransInv (cell b) f where
  int := hf.integrableOn_add hi
  eq := hf.setIntegral_add
  eq_abs := (hf.comp fun r => |r|).setIntegral_add

theorem MemLp.integrableOn_cell {f : E3 → ℝ} (hf : MemLp f 2 (volume.restrict (cell b))) :
    IntegrableOn f (cell b) volume := by
  have : IsFiniteMeasure (volume.restrict (cell b)) := ⟨by simpa using volume_cell_lt_top⟩
  exact hf.integrable (by norm_num)

/-- The mean of the gradient of a periodic field vanishes. -/
theorem IsH1Per.integral_grad_eq_zero {u : E3 → E3} {G : E3 → M3} (hu : IsH1Per b u G)
    (i j : Fin 3) : ∫ x in cell b, G x i j = 0 :=
  integral_weak_deriv_eq_zero (f := fun x => u x i) j (hu.weak.locInt_u i) (hu.weak.locInt_G i j)
    (fun φ hφ hc => hu.weak.parts φ hφ hc i j)
    ((hu.per_u.comp fun w => w i).transInv (MemLp.integrableOn_cell (hu.l2_u i)))
    ((hu.per_G.comp fun A => A i j).transInv (MemLp.integrableOn_cell (hu.l2_G i j)))

/-- The directional derivatives of a test function are test functions. -/
theorem contDiff_dirDeriv {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E3) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ φ x v) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_dirDeriv_comm {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x v w : E3) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  have h (v w : E3) : fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h, h]
  exact second_derivative_symmetric_of_eventually (f := φ) (f' := fderiv ℝ φ)
    (Eventually.of_forall fun y => (hφ.differentiable (by simp) y).hasFDerivAt) hd.hasFDerivAt w v

/-- If the strain vanishes, the weak gradient is constant. -/
theorem IsWeakGrad.grad_const_of_strain_zero {u : E3 → E3} {G : E3 → M3} (hu : IsWeakGrad u G)
    (h : ∀ᵐ x, symPart (G x) = 0) : ∃ A : M3, G =ᵐ[volume] fun _ => A := by
  have hanti (i j : Fin 3) (φ : E3 → ℝ) : ∫ x, G x i j * φ x = - ∫ x, G x j i * φ x := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    have := congrFun (congrFun hx i) j
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.zero_apply] at this
    have h2 : G x i j = - G x j i := by linarith
    rw [h2]; ring
  -- `T i j k = ∫ u_i ∂_j ∂_k φ` is symmetric in `j, k` and antisymmetric in `i, j`
  have hzero (φ : E3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i j k : Fin 3) :
      ∫ x, G x i j * fderiv ℝ φ x (basisVec k) = 0 := by
    have hT (i j k : Fin 3) : ∫ x, G x i j * fderiv ℝ φ x (basisVec k) =
        ∫ x, G x i k * fderiv ℝ φ x (basisVec j) := by
      have h1 := hu.parts _ (contDiff_dirDeriv hφ (basisVec k))
        (hasCompactSupport_dirDeriv hc (basisVec k)) i j
      have h2 := hu.parts _ (contDiff_dirDeriv hφ (basisVec j))
        (hasCompactSupport_dirDeriv hc (basisVec j)) i k
      simp only [fderiv_dirDeriv_comm hφ _ (basisVec k) (basisVec j)] at h1
      linarith
    have a1 := hT i j k
    have a2 := hanti i k (fun x => fderiv ℝ φ x (basisVec j))
    have a3 := hT k i j
    have a4 := hanti k j (fun x => fderiv ℝ φ x (basisVec i))
    have a5 := hT j k i
    have a6 := hanti j i (fun x => fderiv ℝ φ x (basisVec k))
    linarith
  choose A hA using fun i j => ae_const_of_weak_deriv_zero (hu.locInt_G i j)
    (fun φ hφ hc k => hzero φ hφ hc i j k)
  refine ⟨Matrix.of A, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hA i)] with x hx
  ext i j
  exact hx i j

/-- A field whose weak gradient vanishes is constant. -/
theorem IsWeakGrad.const_of_grad_zero {u : E3 → E3} {G : E3 → M3} (hu : IsWeakGrad u G)
    (h : ∀ᵐ x, G x = 0) : ∃ W : E3, u =ᵐ[volume] fun _ => W := by
  choose W hW using fun i => ae_const_of_weak_deriv_zero (hu.locInt_u i) (fun φ hφ hc j => by
    rw [hu.parts φ hφ hc i j, neg_eq_zero, ← integral_zero E3 ℝ (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    simp [hx])
  refine ⟨WithLp.toLp 2 W, ?_⟩
  filter_upwards [ae_all_iff.mpr hW] with x hx
  ext i
  exact hx i

/-- Korn's kernel on the torus: a periodic field without strain is constant. -/
theorem IsH1Per.const_of_strain_zero {u : E3 → E3} {G : E3 → M3} (hu : IsH1Per b u G)
    (h : ∀ᵐ x, symPart (G x) = 0) : (G =ᵐ[volume] fun _ => 0) ∧ ∃ W : E3, u =ᵐ[volume] fun _ => W := by
  obtain ⟨A, hA⟩ := hu.weak.grad_const_of_strain_zero h
  have hA0 : A = 0 := by
    ext i j
    have h1 := hu.integral_grad_eq_zero i j
    have h2 : ∫ x in cell b, G x i j = ∫ _x in cell b, A i j :=
      integral_congr_ae (ae_restrict_of_ae (hA.mono fun x hx => congrArg (fun B : M3 => B i j) hx))
    rw [h1, setIntegral_const, smul_eq_mul] at h2
    have h3 : 0 < (volume : Measure E3).real (cell b) := vol_cell_pos
    simpa [h3.ne'] using h2.symm
  subst hA0
  exact ⟨hA, hu.weak.const_of_grad_zero hA⟩

end SuspensionViscosity
