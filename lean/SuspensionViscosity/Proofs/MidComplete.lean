-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Proofs.MidSpace

/-!
# Completeness of the space of odd fields around a sphere on the midplane, and Riesz' theorem
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {l a : ℝ} {c : E3}

private lemma cross3_add_left (u v x : E3) :
    cross3 (u + v) x = cross3 u x + cross3 v x := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_smul_left (t : ℝ) (u x : E3) :
    cross3 (t • u) x = t • cross3 u x := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma mid_add {u v : E3 → E3} {G H : E3 → M3} {o p : E3}
    (hu : MidField l a c u G o) (hv : MidField l a c v H p) :
    MidField l a c (fun x => u x + v x) (fun x => G x + H x) (o + p) := by
  refine ⟨hu.slab.add hv.slab, ?_, ?_, ?_⟩
  · unfold IsSolenoidal
    filter_upwards [hu.div, hv.div] with x hx hy
    simp [Matrix.trace_add, hx, hy]
  · filter_upwards [hu.odd, hv.odd] with r hr hs
    rw [hr, hs]
    abel
  · filter_upwards [hu.rot, hv.rot] with x hx hy
    rw [hx, hy, cross3_add_left]

private lemma mid_smul (t : ℝ) {u : E3 → E3} {G : E3 → M3} {o : E3}
    (hu : MidField l a c u G o) :
    MidField l a c (fun x => t • u x) (fun x => t • G x) (t • o) := by
  refine ⟨hu.slab.smul t, ?_, ?_, ?_⟩
  · unfold IsSolenoidal
    filter_upwards [hu.div] with x hx
    simp [Matrix.trace_smul, hx]
  · filter_upwards [hu.odd] with r hr
    rw [hr, smul_neg]
  · filter_upwards [hu.rot] with x hx
    rw [hx, cross3_smul_left]

private lemma mid_sub {u v : E3 → E3} {G H : E3 → M3} {o p : E3}
    (hu : MidField l a c u G o) (hv : MidField l a c v H p) :
    MidField l a c (fun x => u x - v x) (fun x => G x - H x) (o - p) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using mid_add hu (mid_smul (-1) hv)

private lemma mid_zero (l a : ℝ) (c : E3) :
    MidField l a c (fun _ => 0) (fun _ => 0) 0 := by
  have hw : IsWeakGrad (fun _ : E3 => (0 : E3)) (fun _ => 0) := by
    have he : (fun x : E3 => (0 : E3) + mulV 0 x) = fun _ => 0 := by
      funext x
      ext i
      simp [mulV]
    rw [← he]
    exact isWeakGrad_affine 0 0
  refine ⟨⟨hw, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun _ _ => rfl
  · intro i
    simpa using (memLp_zero (μ := volume.restrict (slabCell l l l))
      (p := 2) (E := ℝ))
  · intro i j
    simpa using (memLp_zero (μ := volume.restrict (slabCell l l l))
      (p := 2) (E := ℝ))
  · exact Eventually.of_forall fun x => by simp
  · exact Eventually.of_forall fun r => by simp
  · refine Eventually.of_forall fun x => ?_
    ext i
    fin_cases i <;> simp [cross3]

private lemma mid_nonneg (l : ℝ) (G : E3 → M3) : 0 ≤ midE l G G := by
  unfold midE
  apply integral_nonneg
  intro x
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma frob_expansion (A B : M3) (t : ℝ) :
    frob (symPart (A + t • B)) (symPart (A + t • B)) =
      frob (symPart A) (symPart A) + 2 * t * frob (symPart A) (symPart B) +
        t ^ 2 * frob (symPart B) (symPart B) := by
  simp only [frob, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

private lemma mid_expansion {u v : E3 → E3} {G H : E3 → M3} {o p : E3}
    (hu : MidField l a c u G o) (hv : MidField l a c v H p) (t : ℝ) :
    midE l (fun x => G x + t • H x) (fun x => G x + t • H x) =
      midE l G G + 2 * t * midE l G H + t ^ 2 * midE l H H := by
  have hGG := integrableOn_frob_symPart hu.slab.l2_G hu.slab.l2_G
  have hGH := integrableOn_frob_symPart hu.slab.l2_G hv.slab.l2_G
  have hHH := integrableOn_frob_symPart hv.slab.l2_G hv.slab.l2_G
  unfold midE
  simp_rw [frob_expansion]
  rw [integral_add (show IntegrableOn (fun x => frob (symPart (G x)) (symPart (G x)) +
      2 * t * frob (symPart (G x)) (symPart (H x))) (slabCell l l l) volume from
      hGG.add (hGH.const_mul (2 * t))) (hHH.const_mul (t ^ 2)),
    integral_add hGG (hGH.const_mul (2 * t)), integral_const_mul, integral_const_mul]

private lemma integral_frob_eq_sum {G : E3 → M3} {μ : Measure E3}
    (h : ∀ i j, MemLp (fun x => G x i j) 2 μ) :
    (∫ x, frob (G x) (G x) ∂μ) = ∑ i, ∑ j, ∫ x, G x i j ^ 2 ∂μ := by
  simp only [frob, ← pow_two]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ fun j _ => (h i j).integrable_sq
  · intro i _
    exact integrable_finsetSum _ fun j _ => (h i j).integrable_sq

private lemma mid_grad_sum (hl : 0 < l) {u : E3 → E3} {G : E3 → M3} {o : E3}
    (hu : MidField l a c u G o) :
    (∑ i, ∑ j, ∫ x in slabCell l l l, G x i j ^ 2) = 2 * midE l G G := by
  rw [← integral_frob_eq_sum hu.slab.l2_G]
  exact slab_korn hl hl hl hu.slab hu.div

private lemma mid_grad_component (hl : 0 < l) {u : E3 → E3} {G : E3 → M3}
    {o : E3} (hu : MidField l a c u G o) (i j : Fin 3) :
    (∫ x in slabCell l l l, G x i j ^ 2) ≤ 2 * midE l G G := by
  rw [← mid_grad_sum hl hu]
  have hp : ∀ i j, 0 ≤ ∫ x in slabCell l l l, G x i j ^ 2 :=
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact (Finset.single_le_sum (f := fun j => ∫ x in slabCell l l l, G x i j ^ 2)
    (fun j _ => hp i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (f := fun i => ∑ j, ∫ x in slabCell l l l, G x i j ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => hp i j) (Finset.mem_univ i))

private lemma mid_value_component (hl : 0 < l) {u : E3 → E3} {G : E3 → M3}
    {o : E3} (hu : MidField l a c u G o) (i : Fin 3) :
    (∫ x in slabCell l l l, u x i ^ 2) ≤ 8 * l ^ 2 * midE l G G := by
  have hp := slab_poincare hl hl hl hu.slab
  rw [slab_korn hl hl hl hu.slab hu.div] at hp
  have he : (∫ x in slabCell l l l, ‖u x‖ ^ 2) =
      ∑ j, ∫ x in slabCell l l l, u x j ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact integral_finsetSum _ fun j _ => (hu.slab.l2_w j).integrable_sq
  rw [he] at hp
  have hi := Finset.single_le_sum
    (f := fun j => ∫ x in slabCell l l l, u x j ^ 2)
    (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
  unfold midE
  linarith

private lemma angle_limit (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2)
    {w : ℕ → E3 → E3} {G : ℕ → E3 → M3} {om : ℕ → E3}
    (h : ∀ n, MidField l a c (w n) (G n) (om n))
    (hC : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀,
      midE l (fun x => G m x - G n x) (fun x => G m x - G n x) ≤ ε) :
    ∃ o : E3, Tendsto om atTop (𝓝 o) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hC (a ^ 3 * (ε ^ 2 / 2)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hb := ((mid_sub (h m) (h n)).om_bound ha hl hc).trans (hN m hm n hn)
  have hs := le_of_mul_le_mul_left hb (by positivity : 0 < a ^ 3)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (om m - om n)]

private def pointLimit (p : ℕ → ℕ) (u : ℕ → E3 → ℝ) (x : E3) : ℝ :=
  limUnder atTop (fun n => u (p n) x)

private lemma lp_norm_sq {μ : Measure E3} {f g : E3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy hz
  rw [hx, Pi.sub_apply, hy, hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma lp_pair {μ : Measure E3} {f g : E3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, Real.inner_apply, mul_comm]

private lemma common_subsequence {ι : Type} {μ : Measure E3}
    (U : ι → ℕ → Lp ℝ 2 μ) (V : ι → Lp ℝ 2 μ)
    (h : ∀ i, Tendsto (U i) atTop (𝓝 (V i))) (s : Finset ι) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i ∈ s,
      ∀ᵐ x ∂μ, Tendsto (fun n => U i (p n) x) atTop (𝓝 (V i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨id, strictMono_id, by simp⟩
  | @insert i s hi ih =>
      obtain ⟨p, hp, hs⟩ := ih
      have hm : TendstoInMeasure μ (fun n => ⇑(U i (p n))) atTop (V i) := by
        exact tendstoInMeasure_of_tendsto_Lp ((h i).comp hp.tendsto_atTop)
      obtain ⟨q, hq, hq'⟩ := hm.exists_seq_tendsto_ae
      refine ⟨p ∘ q, hp.comp hq, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hq'
      · filter_upwards [hs j hj] with x hx
        exact hx.comp hq.tendsto_atTop

private structure CellLimit (μ : Measure E3) (u : ℕ → E3 → ℝ) (p : ℕ → ℕ) : Prop where
  mem : MemLp (pointLimit p u) 2 μ
  ae : ∀ᵐ x ∂μ, Tendsto (fun n => u (p n) x) atTop (𝓝 (pointLimit p u x))
  sq : Tendsto (fun n => ∫ x, (u n x - pointLimit p u x) ^ 2 ∂μ) atTop (𝓝 0)
  test : ∀ g : E3 → ℝ, MemLp g 2 μ →
    Tendsto (fun n => ∫ x, u n x * g x ∂μ) atTop (𝓝 (∫ x, pointLimit p u x * g x ∂μ))

private lemma cell_limits {ι : Type} [Fintype ι] {μ : Measure E3}
    (u : ι → ℕ → E3 → ℝ) (h2 : ∀ i n, MemLp (u i n) 2 μ)
    (hC : ∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ x, (u i m x - u i n x) ^ 2 ∂μ) ≤ ε) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, CellLimit μ (u i) p := by
  classical
  let U : ι → ℕ → Lp ℝ 2 μ := fun i n => (h2 i n).toLp (u i n)
  have hU : ∀ i, CauchySeq (U i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC i (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hh : ‖U i m - U i n‖ ^ 2 ≤ ε ^ 2 / 2 := by
      rw [show ‖U i m - U i n‖ ^ 2 = _ from lp_norm_sq (h2 i m) (h2 i n)]
      exact hN m hm n hn
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (U i m - U i n)]
  choose V hV using fun i => cauchySeq_tendsto_of_complete (hU i)
  obtain ⟨p, hp, hpa⟩ := common_subsequence U V hV Finset.univ
  refine ⟨p, hp, fun i => ?_⟩
  have hae : ∀ᵐ x ∂μ, Tendsto (fun n => u i (p n) x) atTop (𝓝 (V i x)) := by
    have he : ∀ᵐ x ∂μ, ∀ n, U i (p n) x = u i (p n) x :=
      ae_all_iff.mpr fun n => (h2 i (p n)).coeFn_toLp
    filter_upwards [hpa i (Finset.mem_univ i), he] with x hx hex
    exact hx.congr' (Eventually.of_forall hex)
  have he : (⇑(V i)) =ᵐ[μ] pointLimit p (u i) := by
    filter_upwards [hae] with x hx
    exact hx.limUnder_eq.symm
  have hm : MemLp (pointLimit p (u i)) 2 μ := (memLp_congr_ae he).mp (Lp.memLp (V i))
  have hto : hm.toLp (pointLimit p (u i)) = V i := by
    apply Lp.ext
    exact hm.coeFn_toLp.trans he.symm
  refine ⟨hm, ?_, ?_, ?_⟩
  · filter_upwards [hae, he] with x hx hex
    rw [← hex]
    exact hx
  · have ht : Tendsto (fun n => ‖U i n - V i‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hV i).sub_const (V i)).norm.pow 2
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [← hto]
    exact lp_norm_sq (h2 i n) hm
  · intro g hg
    have ht : Tendsto (fun n => ⟪U i n, hg.toLp g⟫) atTop
        (𝓝 ⟪V i, hg.toLp g⟫) := (hV i).inner tendsto_const_nhds
    rw [← hto, lp_pair hm hg] at ht
    exact ht.congr' (Eventually.of_forall fun n => lp_pair (h2 i n) hg)

private def tileIndex (l : ℝ) (x : E3) : Fin 2 → ℤ :=
  ![-⌊x 0 / l⌋, -⌊x 2 / l⌋]

private lemma tile_iff (hl : 0 < l) (x : E3) (m : Fin 2 → ℤ) :
    x + slabShift l l m ∈ slabCell l l l ↔
      (0 < x 1 ∧ x 1 < l) ∧ m = tileIndex l x := by
  have hcoord (r : ℝ) (k : ℤ) :
      (0 ≤ r + (k : ℝ) * l ∧ r + (k : ℝ) * l < l) ↔ k = -⌊r / l⌋ := by
    have he : k = -⌊r / l⌋ ↔ ⌊r / l⌋ = -k := by omega
    rw [he, Int.floor_eq_iff, le_div_iff₀ hl, div_lt_iff₀ hl, Int.cast_neg]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have h₀ : (x + slabShift l l m) 0 = x 0 + (m 0 : ℝ) * l := by
    simp [slabShift, basisVec]
  have h₁ : (x + slabShift l l m) 1 = x 1 := by
    simp [slabShift, basisVec]
  have h₂ : (x + slabShift l l m) 2 = x 2 + (m 1 : ℝ) * l := by
    simp [slabShift, basisVec]
  simp only [slabCell, Set.mem_setOf_eq, h₀, h₁, h₂, hcoord]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨hb, ?_⟩
    funext i
    fin_cases i
    · exact ha
    · exact hc
  · rintro ⟨hb, rfl⟩
    exact ⟨rfl, hb, rfl⟩

private lemma finite_tiles (l : ℝ) {K : Set E3} (hK : IsCompact K) :
    ∃ s : Finset (Fin 2 → ℤ), ∀ x ∈ K, tileIndex l x ∈ s := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : E3 => |x 0 / l| + |x 2 / l|) (by fun_prop)
  obtain ⟨N, hN⟩ := exists_nat_gt (B + 1)
  let t := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have ht (r : ℝ) (hr : |r| ≤ B) : -⌊r⌋ ∈ t := by
    rw [show t = Finset.Icc (-(N : ℤ)) (N : ℤ) from rfl, Finset.mem_Icc]
    constructor
    · have hh : -(N : ℝ) ≤ -(⌊r⌋ : ℝ) := by
        linarith [Int.floor_le r, (abs_le.mp hr).2]
      exact_mod_cast hh
    · have hh : -(⌊r⌋ : ℝ) ≤ (N : ℝ) := by
        linarith [Int.lt_floor_add_one r, (abs_le.mp hr).1]
      exact_mod_cast hh
  refine ⟨(t ×ˢ t).image (fun z : ℤ × ℤ => ![z.1, z.2]), fun x hx => ?_⟩
  have hb := hB x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
  apply Finset.mem_image.mpr
  refine ⟨(-⌊x 0 / l⌋, -⌊x 2 / l⌋), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
  · exact ht _ (by linarith [abs_nonneg (x 2 / l)])
  · exact ht _ (by linarith [abs_nonneg (x 0 / l)])

private lemma coord_ne_ae (b : ℝ) : ∀ᵐ x : E3, x 1 ≠ b := by
  have h : volume {f : Fin 3 → ℝ | f 1 = b} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane _ _ _
  have h2 := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_null h
  rw [ae_iff]
  exact measure_mono_null (fun x hx => not_not.mp hx) h2

private lemma grad_zero_off {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) :
    ∀ᵐ x, (x 1 ≤ 0 ∨ l ≤ x 1) → G x = 0 := by
  let S : Set E3 := {x | x 1 < 0 ∨ l < x 1}
  have hS : IsOpen S := by
    exact (isOpen_lt (f := fun x : E3 => x 1) (g := fun _ => 0) (by fun_prop) continuous_const).union
      (isOpen_lt (f := fun _ : E3 => l) (g := fun x => x 1) continuous_const (by fun_prop))
  have hz : ∀ᵐ x ∂volume.restrict S, u x = (0 : E3) + mulV 0 x := by
    rw [ae_restrict_iff' hS.measurableSet]
    filter_upwards [hu.zero_off] with x hx
    intro hxs
    have ho : x 1 ≤ 0 ∨ l ≤ x 1 := by
      rcases hxs with hxs | hxs
      · exact Or.inl hxs.le
      · exact Or.inr hxs.le
    rw [hx ho]
    ext i
    simp [mulV]
  have hg := hu.weak.eq_of_affine_on hS 0 0 hz
  rw [ae_restrict_iff' hS.measurableSet] at hg
  filter_upwards [hg, coord_ne_ae 0, coord_ne_ae l] with x hx h₀ hl
  intro ho
  apply hx
  rcases ho with ho | ho
  · exact Or.inl (lt_of_le_of_ne ho h₀)
  · exact Or.inr (lt_of_le_of_ne ho (Ne.symm hl))

private structure ScalarSlab (l : ℝ) (u : E3 → ℝ) : Prop where
  per : ∀ m x, u (x + slabShift l l m) = u x
  off : ∀ᵐ x, (x 1 ≤ 0 ∨ l ≤ x 1) → u x = 0
  mem : MemLp u 2 (volume.restrict (slabCell l l l))

private lemma global_limit (hl : 0 < l) {u : ℕ → E3 → ℝ} {p : ℕ → ℕ}
    (hu : ∀ n, ScalarSlab l (u n))
    (hv : CellLimit (volume.restrict (slabCell l l l)) u p) :
    ScalarSlab l (pointLimit p u) ∧
      ∀ᵐ x, Tendsto (fun n => u (p n) x) atTop (𝓝 (pointLimit p u x)) := by
  have hp : ∀ m x, pointLimit p u (x + slabShift l l m) = pointLimit p u x := by
    intro m x
    unfold pointLimit
    have he : (fun n => u (p n) (x + slabShift l l m)) = fun n => u (p n) x :=
      funext fun n => (hu (p n)).per m x
    rw [he]
  have hz : ∀ᵐ x, ∀ n, (x 1 ≤ 0 ∨ l ≤ x 1) → u (p n) x = 0 :=
    ae_all_iff.mpr fun n => (hu (p n)).off
  have hz' : ∀ᵐ x, (x 1 ≤ 0 ∨ l ≤ x 1) → pointLimit p u x = 0 := by
    filter_upwards [hz] with x hx
    intro ho
    have ht : Tendsto (fun n => u (p n) x) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx n ho).symm)
    exact ht.limUnder_eq
  refine ⟨⟨hp, hz', hv.mem⟩, ?_⟩
  have hcell := (ae_restrict_iff' (vol_slabCell hl hl hl).2.1).mp hv.ae
  have hall : ∀ᵐ x, ∀ m : Fin 2 → ℤ, x + slabShift l l m ∈ slabCell l l l →
      Tendsto (fun n => u (p n) (x + slabShift l l m)) atTop
        (𝓝 (pointLimit p u (x + slabShift l l m))) := by
    apply ae_all_iff.mpr
    intro m
    exact (measurePreserving_add_right (volume : Measure E3)
      (slabShift l l m)).quasiMeasurePreserving.ae hcell
  filter_upwards [hall, hz, hz'] with x hx hxz hxz'
  by_cases h : 0 < x 1 ∧ x 1 < l
  · have ht := hx (tileIndex l x) ((tile_iff hl x _).mpr ⟨h, rfl⟩)
    rw [hp] at ht
    exact ht.congr' (Eventually.of_forall fun n => (hu (p n)).per _ _)
  · have ho : x 1 ≤ 0 ∨ l ≤ x 1 := by
      by_cases h₁ : 0 < x 1
      · exact Or.inr (le_of_not_gt fun h₂ => h ⟨h₁, h₂⟩)
      · exact Or.inl (le_of_not_gt h₁)
    rw [hxz' ho]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hxz n ho).symm)

private def cellPiece (l : ℝ) (u : E3 → ℝ) (m : Fin 2 → ℤ) (x : E3) : ℝ :=
  (slabCell l l l).indicator u (x + slabShift l l m)

private lemma reconstruct (hl : 0 < l) {u : E3 → ℝ} (hu : ScalarSlab l u)
    {K : Set E3} {s : Finset (Fin 2 → ℤ)} (hs : ∀ x ∈ K, tileIndex l x ∈ s) :
    ∀ᵐ x, x ∈ K → u x = ∑ m ∈ s, cellPiece l u m x := by
  filter_upwards [hu.off] with x hx
  intro hxK
  by_cases h : 0 < x 1 ∧ x 1 < l
  · rw [Finset.sum_eq_single_of_mem (tileIndex l x) (hs x hxK)]
    · unfold cellPiece
      rw [Set.indicator_of_mem ((tile_iff hl x _).mpr ⟨h, rfl⟩), hu.per]
    · intro m _ hm
      exact Set.indicator_of_notMem (fun H => hm ((tile_iff hl x m).mp H).2) _
  · have ho : x 1 ≤ 0 ∨ l ≤ x 1 := by
      by_cases h₁ : 0 < x 1
      · exact Or.inr (le_of_not_gt fun h₂ => h ⟨h₁, h₂⟩)
      · exact Or.inl (le_of_not_gt h₁)
    rw [hx ho]
    symm
    apply Finset.sum_eq_zero
    intro m _
    exact Set.indicator_of_notMem (fun H => h ((tile_iff hl x m).mp H).1) _

private lemma cellPiece_integrable (hl : 0 < l) {u : E3 → ℝ}
    (hu : IntegrableOn u (slabCell l l l) volume) (m : Fin 2 → ℤ) :
    Integrable (cellPiece l u m) volume := by
  have hi := (integrable_indicator_iff (vol_slabCell hl hl hl).2.1).mpr hu
  exact (measurePreserving_add_right (volume : Measure E3) (slabShift l l m)).integrable_comp_of_integrable hi

private lemma scalar_loc (hl : 0 < l) {u : E3 → ℝ} (hu : ScalarSlab l u) :
    LocallyIntegrable u volume := by
  haveI : IsFiniteMeasure (volume.restrict (slabCell l l l)) :=
    ⟨by simpa using (vol_slabCell hl hl hl).2.2⟩
  have hi : IntegrableOn u (slabCell l l l) volume :=
    hu.mem.integrable (by norm_num)
  intro x
  let K := Metric.closedBall x 1
  obtain ⟨s, hs⟩ := finite_tiles l (isCompact_closedBall x 1)
  have hsum : Integrable (fun y => ∑ m ∈ s, cellPiece l u m y) volume :=
    integrable_finsetSum _ fun m _ => cellPiece_integrable hl hi m
  refine ⟨K, Metric.closedBall_mem_nhds x (by norm_num), ?_⟩
  refine hsum.integrableOn.congr ?_
  change ∀ᵐ y ∂(volume.restrict (Metric.closedBall x 1)), ∑ m ∈ s, cellPiece l u m y = u y
  rw [ae_restrict_iff' measurableSet_closedBall]
  filter_upwards [reconstruct hl hu hs] with y hy
  exact fun h => (hy h).symm

private lemma shifted_test_mem (hl : 0 < l) {φ : E3 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (z : E3) :
    MemLp (fun x => φ (x - z)) 2 (volume.restrict (slabCell l l l)) := by
  haveI : IsFiniteMeasure (volume.restrict (slabCell l l l)) :=
    ⟨by simpa using (vol_slabCell hl hl hl).2.2⟩
  obtain ⟨B, hB⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  apply MemLp.of_bound (by fun_prop) |B|
  refine Eventually.of_forall fun x => ?_
  by_cases h : φ (x - z) = 0
  · rw [h, norm_zero]
    exact abs_nonneg _
  · exact (hB _ (subset_tsupport φ h)).trans (le_abs_self _)

private lemma fold_test (hl : 0 < l) {u φ : E3 → ℝ} (hu : ScalarSlab l u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {s : Finset (Fin 2 → ℤ)} (hs : ∀ x ∈ tsupport φ, tileIndex l x ∈ s) :
    (∫ x, u x * φ x) =
      ∑ m ∈ s, ∫ x in slabCell l l l, u x * φ (x - slabShift l l m) := by
  let g := fun (m : Fin 2 → ℤ) (x : E3) => u x * φ (x - slabShift l l m)
  have hi : ∀ m, Integrable (cellPiece l (g m) m) volume := by
    intro m
    exact cellPiece_integrable hl
      (hu.mem.integrable_mul (shifted_test_mem hl hφ hc (slabShift l l m))) m
  have he : (fun x => u x * φ x) =ᵐ[volume]
      fun x => ∑ m ∈ s, cellPiece l (g m) m x := by
    filter_upwards [reconstruct hl hu hs] with x hx
    have he' (m : Fin 2 → ℤ) :
        cellPiece l (g m) m x = cellPiece l u m x * φ x := by
      unfold cellPiece
      by_cases h : x + slabShift l l m ∈ slabCell l l l
      · simp [Set.indicator_of_mem h, g]
      · simp [Set.indicator_of_notMem h]
    simp_rw [he']
    rw [← Finset.sum_mul]
    by_cases h : φ x = 0
    · simp [h]
    · rw [hx (subset_tsupport φ h)]
  rw [integral_congr_ae he, integral_finsetSum _ (fun m _ => hi m)]
  apply Finset.sum_congr rfl
  intro m _
  unfold cellPiece
  rw [integral_add_right_eq_self, integral_indicator (vol_slabCell hl hl hl).2.1]

private lemma global_test_limit (hl : 0 < l) {u : ℕ → E3 → ℝ} {p : ℕ → ℕ}
    (hu : ∀ n, ScalarSlab l (u n))
    (hv : CellLimit (volume.restrict (slabCell l l l)) u p)
    {φ : E3 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x, u n x * φ x) atTop (𝓝 (∫ x, pointLimit p u x * φ x)) := by
  obtain ⟨s, hs⟩ := finite_tiles l hc.isCompact
  have hp := (global_limit hl hu hv).1
  rw [fold_test hl hp hφ hc hs]
  have ht : Tendsto
      (fun n => ∑ m ∈ s, ∫ x in slabCell l l l, u n x * φ (x - slabShift l l m))
      atTop (𝓝 (∑ m ∈ s, ∫ x in slabCell l l l,
        pointLimit p u x * φ (x - slabShift l l m))) := by
    apply tendsto_finsetSum
    intro m _
    exact hv.test _ (shifted_test_mem hl hφ hc _)
  exact ht.congr' (Eventually.of_forall fun n => (fold_test hl (hu n) hφ hc hs).symm)

private lemma value_slab {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (i : Fin 3) :
    ScalarSlab l (fun x => u x i) := by
  refine ⟨fun m x => ?_, ?_, hu.l2_w i⟩
  · rw [hu.per_w]
  · filter_upwards [hu.zero_off] with x hx
    intro ho
    simp [hx ho]

private lemma gradient_slab {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) (i j : Fin 3) :
    ScalarSlab l (fun x => G x i j) := by
  refine ⟨fun m x => ?_, ?_, hu.l2_G i j⟩
  · rw [hu.per_G]
  · filter_upwards [grad_zero_off hu] with x hx
    intro ho
    simp [hx ho]

private lemma weak_limit (hl : 0 < l)
    {w : ℕ → E3 → E3} {G : ℕ → E3 → M3} {p : ℕ → ℕ}
    (h : ∀ n, IsSlabField l l l (w n) (G n))
    (hw : ∀ i, CellLimit (volume.restrict (slabCell l l l))
      (fun n x => w n x i) p)
    (hG : ∀ i j, CellLimit (volume.restrict (slabCell l l l))
      (fun n x => G n x i j) p) :
    IsSlabField l l l
      (fun x => WithLp.toLp 2 (fun i => pointLimit p (fun n y => w n y i) x))
      (fun x => Matrix.of fun i j => pointLimit p (fun n y => G n y i j) x) := by
  have sw := fun i => (global_limit hl (fun n => value_slab (h n) i) (hw i)).1
  have sg := fun i j =>
    (global_limit hl (fun n => gradient_slab (h n) i j) (hG i j)).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => scalar_loc hl (sw i)
  · exact fun i j => scalar_loc hl (sg i j)
  · intro φ hφ hc i j
    have ht := global_test_limit hl (fun n => value_slab (h n) i) (hw i)
      (continuous_dirDeriv hφ (basisVec j)) (hasCompactSupport_dirDeriv hc (basisVec j))
    have hs := (global_test_limit hl (fun n => gradient_slab (h n) i j) (hG i j)
      hφ.continuous hc).neg
    apply tendsto_nhds_unique ht
    exact hs.congr' (Eventually.of_forall fun n => ((h n).weak.parts φ hφ hc i j).symm)
  · intro m x
    ext i
    exact (sw i).per m x
  · intro m x
    ext i j
    exact (sg i j).per m x
  · have hz : ∀ᵐ x, ∀ i, (x 1 ≤ 0 ∨ l ≤ x 1) →
        pointLimit p (fun n y => w n y i) x = 0 :=
      ae_all_iff.mpr fun i => (sw i).off
    filter_upwards [hz] with x hx
    intro ho
    ext i
    exact hx i ho
  · exact fun i => (hw i).mem
  · exact fun i j => (hG i j).mem

private lemma limit_solenoidal {G : ℕ → E3 → M3} {H : E3 → M3} {p : ℕ → ℕ}
    (h : ∀ n, IsSolenoidal (G n))
    (ht : ∀ i j, ∀ᵐ x, Tendsto (fun n => G (p n) x i j) atTop (𝓝 (H x i j))) :
    IsSolenoidal H := by
  have hd : ∀ᵐ x, ∀ n, (G (p n) x).trace = 0 :=
    ae_all_iff.mpr fun n => h (p n)
  have hs : ∀ᵐ x, ∀ i, Tendsto (fun n => G (p n) x i i) atTop (𝓝 (H x i i)) :=
    ae_all_iff.mpr fun i => ht i i
  unfold IsSolenoidal
  filter_upwards [hd, hs] with x hx hy
  have htr : Tendsto (fun n => (G (p n) x).trace) atTop (𝓝 (H x).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact tendsto_finsetSum _ fun i _ => hy i
  exact tendsto_nhds_unique htr
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx n).symm))

private lemma limit_odd {w : ℕ → E3 → E3} {v : E3 → E3} {p : ℕ → ℕ}
    (h : ∀ n, ∀ᵐ r, w n (c - r) = -w n (c + r))
    (ht : ∀ i, ∀ᵐ x, Tendsto (fun n => w (p n) x i) atTop (𝓝 (v x i))) :
    ∀ᵐ r, v (c - r) = -v (c + r) := by
  have hall : ∀ᵐ x, ∀ i, Tendsto (fun n => w (p n) x i) atTop (𝓝 (v x i)) :=
    ae_all_iff.mpr ht
  have hplus := (measurePreserving_add_left (volume : Measure E3) c).quasiMeasurePreserving.ae
    hall
  have hn : MeasurePreserving (fun x : E3 => -x) volume volume :=
    ⟨measurable_neg, by simp⟩
  have hminus := hn.quasiMeasurePreserving.ae hplus
  have ho : ∀ᵐ r, ∀ n, w (p n) (c - r) = -w (p n) (c + r) :=
    ae_all_iff.mpr fun n => h (p n)
  filter_upwards [hplus, hminus, ho] with r hr hs he
  ext i
  rw [PiLp.neg_apply, sub_eq_add_neg]
  apply tendsto_nhds_unique (hs i)
  refine (hr i).neg.congr' (Eventually.of_forall fun n => ?_)
  beta_reduce
  rw [← sub_eq_add_neg, he n, PiLp.neg_apply]

private lemma limit_rotation {w : ℕ → E3 → E3} {v : E3 → E3} {p : ℕ → ℕ}
    {om : ℕ → E3} {o : E3} (hp : StrictMono p) (hom : Tendsto om atTop (𝓝 o))
    (h : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.closedBall c a),
      w n x = cross3 (om n) (x - c))
    (ht : ∀ i, ∀ᵐ x, Tendsto (fun n => w (p n) x i) atTop (𝓝 (v x i))) :
    ∀ᵐ x ∂volume.restrict (Metric.closedBall c a), v x = cross3 o (x - c) := by
  have hall : ∀ᵐ x, ∀ i, Tendsto (fun n => w (p n) x i) atTop (𝓝 (v x i)) :=
    ae_all_iff.mpr ht
  have hr : ∀ᵐ x ∂volume.restrict (Metric.closedBall c a), ∀ n,
      w (p n) x = cross3 (om (p n)) (x - c) :=
    ae_all_iff.mpr fun n => h (p n)
  filter_upwards [hr, ae_restrict_of_ae hall] with x hx hy
  ext i
  have hc : Continuous (fun z : E3 => cross3 z (x - c) i) := by
    fin_cases i <;> simp [cross3] <;> fun_prop
  apply tendsto_nhds_unique (hy i)
  refine ((hc.tendsto o).comp (hom.comp hp.tendsto_atTop)).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, hx n]

private lemma energy_limit (hl : 0 < l)
    {w : ℕ → E3 → E3} {G : ℕ → E3 → M3} {om : ℕ → E3}
    {v : E3 → E3} {H : E3 → M3} {o : E3}
    (h : ∀ n, MidField l a c (w n) (G n) (om n))
    (hv : MidField l a c v H o)
    (ht : ∀ i j, Tendsto
      (fun n => ∫ x in slabCell l l l, (G n x i j - H x i j) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => midE l (fun x => G n x - H x) (fun x => G n x - H x))
      atTop (𝓝 0) := by
  have hs : Tendsto
      (fun n => ∑ i, ∑ j, ∫ x in slabCell l l l, (G n x i j - H x i j) ^ 2)
      atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (s := Finset.univ) fun (i : Fin 3) _ =>
      tendsto_finsetSum (s := Finset.univ) fun (j : Fin 3) _ => ht i j
    simpa using hh
  have hd := hs.div_const 2
  rw [zero_div] at hd
  refine hd.congr' (Eventually.of_forall fun n => ?_)
  have he := mid_grad_sum hl (mid_sub (h n) hv)
  simp only [Matrix.sub_apply] at he
  linarith

set_option maxHeartbeats 800000 in
/-- The space of these fields is complete in the energy norm. -/
theorem midField_complete (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2) {w : ℕ → E3 → E3}
    {G : ℕ → E3 → M3} {om : ℕ → E3} (h : ∀ n, MidField l a c (w n) (G n) (om n))
    (hC : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀,
      midE l (fun x => G m x - G n x) (fun x => G m x - G n x) ≤ ε) :
    ∃ w' G' om', MidField l a c w' G' om' ∧
      Tendsto (fun n => midE l (fun x => G n x - G' x) (fun x => G n x - G' x)) atTop (𝓝 0) := by
  have hl' : 0 < l := by linarith
  obtain ⟨o, ho⟩ := angle_limit ha hl hc h hC
  let u : (Fin 3 ⊕ (Fin 3 × Fin 3)) → ℕ → E3 → ℝ
    | .inl i => fun n x => w n x i
    | .inr ij => fun n x => G n x ij.1 ij.2
  have h2 : ∀ i n, MemLp (u i n) 2 (volume.restrict (slabCell l l l)) := by
    rintro (i | ⟨i, j⟩) n
    · exact (h n).slab.l2_w i
    · exact (h n).slab.l2_G i j
  have hcu : ∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (∫ x in slabCell l l l, (u i m x - u i n x) ^ 2) ≤ ε := by
    intro i ε hε
    let C := 8 * l ^ 2 + 2
    have hCp : 0 < C := by unfold C; positivity
    obtain ⟨N, hN⟩ := hC (ε / C) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := mid_sub (h m) (h n)
    have hb := (le_div_iff₀ hCp).mp (hN m hm n hn)
    have he := mid_nonneg l (fun x => G m x - G n x)
    unfold C at hb
    rcases i with i | ⟨i, j⟩
    · have hh := mid_value_component hl' hd i
      simp only [PiLp.sub_apply] at hh
      change (∫ x in slabCell l l l, (w m x i - w n x i) ^ 2) ≤ ε
      linarith
    · have hh := mid_grad_component hl' hd i j
      simp only [Matrix.sub_apply] at hh
      change (∫ x in slabCell l l l, (G m x i j - G n x i j) ^ 2) ≤ ε
      nlinarith [mul_nonneg (sq_nonneg l) he]
  obtain ⟨p, hp, hlim⟩ := cell_limits u h2 hcu
  have hw : ∀ i, CellLimit (volume.restrict (slabCell l l l))
      (fun n x => w n x i) p := fun i => hlim (.inl i)
  have hg : ∀ i j, CellLimit (volume.restrict (slabCell l l l))
      (fun n x => G n x i j) p := fun i j => hlim (.inr (i, j))
  let v : E3 → E3 := fun x =>
    WithLp.toLp 2 (fun i => pointLimit p (fun n y => w n y i) x)
  let H : E3 → M3 := fun x =>
    Matrix.of fun i j => pointLimit p (fun n y => G n y i j) x
  have htv : ∀ i, ∀ᵐ x, Tendsto (fun n => w (p n) x i) atTop (𝓝 (v x i)) :=
    fun i => (global_limit hl' (fun n => value_slab (h n).slab i) (hw i)).2
  have htH : ∀ i j, ∀ᵐ x, Tendsto (fun n => G (p n) x i j) atTop (𝓝 (H x i j)) :=
    fun i j => (global_limit hl' (fun n => gradient_slab (h n).slab i j) (hg i j)).2
  have hv : MidField l a c v H o :=
    ⟨weak_limit hl' (fun n => (h n).slab) hw hg,
      limit_solenoidal (fun n => (h n).div) htH,
      limit_odd (fun n => (h n).odd) htv,
      limit_rotation hp ho (fun n => (h n).rot) htv⟩
  exact ⟨v, H, o, hv, energy_limit hl' h hv (fun i j => (hg i j).sq)⟩

private lemma stationary_quadratic {b d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * d) :
    b = 0 := by
  have hp : 0 < d + 1 := by linarith
  have hh := h (-b / (d + 1))
  field_simp at hh
  nlinarith [mul_nonneg (sq_nonneg b) hd, sq_nonneg b]

private lemma energy_bound_of_sqrt {E K : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (h : E ≤ K * Real.sqrt E) : E ≤ K ^ 2 := by
  have hs := Real.sq_sqrt hE
  nlinarith [sq_nonneg (K - Real.sqrt E)]

private lemma exists_minimizing_sequence {S : Set ℝ} (hs : S.Nonempty)
    (hb : BddBelow S) :
    ∃ z : ℕ → ℝ, (∀ n, z n ∈ S) ∧ Tendsto z atTop (𝓝 (sInf S)) := by
  have hex : ∀ n : ℕ, ∃ z ∈ S, z < sInf S + 1 / ((n : ℝ) + 1) := by
    intro n
    exact exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ (by positivity))
  choose z hz hz' using hex
  refine ⟨z, hz, ?_⟩
  have ht : Tendsto (fun n : ℕ => sInf S + 1 / ((n : ℝ) + 1))
      atTop (𝓝 (sInf S)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => csInf_le hb (hz n)) (fun n => (hz' n).le)

set_option maxHeartbeats 800000 in
/-- Riesz' theorem in this space: a linear functional that is bounded in the energy norm is represented by a
field. -/
theorem midField_riesz (ha : 0 < a) (hl : 4 * a < l) (hc : c 1 = l / 2)
    (f : (E3 → E3) → (E3 → M3) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hadd : ∀ w G om v H ov, MidField l a c w G om → MidField l a c v H ov →
      f (fun x => w x + v x) (fun x => G x + H x) = f w G + f v H)
    (hsmul : ∀ (r : ℝ) w G om, MidField l a c w G om → f (fun x => r • w x) (fun x => r • G x) = r * f w G)
    (hbd : ∀ w G om, MidField l a c w G om → |f w G| ≤ K * Real.sqrt (midE l G G)) :
    ∃ v H ov, MidField l a c v H ov ∧ midE l H H ≤ K ^ 2 ∧
      ∀ w G om, MidField l a c w G om → midE l H G = f w G := by
  classical
  let J := fun (w : E3 → E3) (G : E3 → M3) => midE l G G - 2 * f w G
  let S : Set ℝ := {z | ∃ w G om, MidField l a c w G om ∧ J w G = z}
  have hs : S.Nonempty :=
    ⟨J (fun _ => 0) (fun _ => 0), _, _, _, mid_zero l a c, rfl⟩
  have hb : BddBelow S := by
    refine ⟨-(K ^ 2), ?_⟩
    rintro z ⟨w, G, om, hw, rfl⟩
    have he := mid_nonneg l G
    have hf := (le_abs_self (f w G)).trans (hbd w G om hw)
    have hsq := Real.sq_sqrt he
    unfold J
    nlinarith [sq_nonneg (Real.sqrt (midE l G G) - K)]
  let b := sInf S
  have lower : ∀ w G om, MidField l a c w G om → b ≤ J w G := by
    intro w G om hw
    exact csInf_le hb ⟨w, G, om, hw, rfl⟩
  have line : ∀ u A o v B p, MidField l a c u A o → MidField l a c v B p →
      ∀ t : ℝ, J (fun x => u x + t • v x) (fun x => A x + t • B x) =
        J u A + 2 * t * (midE l A B - f v B) + t ^ 2 * midE l B B := by
    intro u A o v B p hu hv t
    unfold J
    rw [mid_expansion hu hv t, hadd _ _ _ _ _ _ hu (mid_smul t hv),
      hsmul t _ _ _ hv]
    ring
  have interp : ∀ u A o v B p, MidField l a c u A o → MidField l a c v B p →
      ∀ t : ℝ, b ≤ (1 - t) * J u A + t * J v B +
        (t ^ 2 - t) * midE l (fun x => B x - A x) (fun x => B x - A x) := by
    intro u A o v B p hu hv t
    have hd := mid_sub hv hu
    have hh := lower _ _ _ (mid_add hu (mid_smul t hd))
    rw [line _ _ _ _ _ _ hu hd t] at hh
    have he := line _ _ _ _ _ _ hu hd 1
    have eu : (fun x => u x + (1 : ℝ) • (v x - u x)) = v := by
      funext x
      rw [one_smul]
      abel
    have eA : (fun x => A x + (1 : ℝ) • (B x - A x)) = B := by
      funext x
      rw [one_smul]
      abel
    rw [eu, eA] at he
    linear_combination hh - t * he
  obtain ⟨z, hz, hzt⟩ := exists_minimizing_sequence hs hb
  have hex : ∀ n, ∃ w G om, MidField l a c w G om ∧ J w G = z n :=
    fun n => hz n
  choose w G om hw he using hex
  have hseq : Tendsto (fun n => J (w n) (G n)) atTop (𝓝 b) := by
    exact hzt.congr' (Eventually.of_forall fun n => (he n).symm)
  have hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      midE l (fun x => G m x - G n x) (fun x => G m x - G n x) ≤ ε := by
    intro ε hε
    have ht := hseq.eventually
      (gt_mem_nhds (show b < b + ε / 4 by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    refine ⟨N, fun m hm n hn => ?_⟩
    have hi := interp _ _ _ _ _ _ (hw n) (hw m) (1 / 2)
    have hm' : J (w m) (G m) < b + ε / 4 := hN m hm
    have hn' : J (w n) (G n) < b + ε / 4 := hN n hn
    linarith
  obtain ⟨v, H, ov, hv, hlim⟩ := midField_complete ha hl hc hw hC
  have hmin : J v H ≤ b := by
    have ht : Tendsto
        (fun n => 2 * J (w n) (G n) +
          2 * midE l (fun x => G n x - H x) (fun x => G n x - H x))
        atTop (𝓝 (2 * b + 2 * 0)) :=
      (hseq.const_mul 2).add (hlim.const_mul 2)
    have hh : b + J v H ≤ 2 * b + 2 * 0 := by
      apply ge_of_tendsto ht
      refine Eventually.of_forall fun n => ?_
      have hi := interp _ _ _ _ _ _ hv (hw n) 2
      linarith
    linarith
  have repr : ∀ w G om, MidField l a c w G om → midE l H G = f w G := by
    intro u A o hu
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * (midE l H A - f u A) + t ^ 2 * midE l A A := by
      intro t
      have hh := lower _ _ _ (mid_add hv (mid_smul t hu))
      rw [line _ _ _ _ _ _ hv hu t] at hh
      linarith
    exact sub_eq_zero.mp (stationary_quadratic (mid_nonneg l A) hq)
  refine ⟨v, H, ov, hv, ?_, repr⟩
  apply energy_bound_of_sqrt (mid_nonneg l H) hK
  calc
    midE l H H = f v H := repr v H ov hv
    _ ≤ |f v H| := le_abs_self _
    _ ≤ K * Real.sqrt (midE l H H) := hbd v H ov hv

end SuspensionViscosity
