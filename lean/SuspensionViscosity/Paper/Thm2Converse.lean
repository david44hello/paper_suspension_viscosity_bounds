-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.Thm2Graph

/-!
# Theorem 2 (ii): the edge count has no converse in periodic networks
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Winding

private def axes : Module.Basis (Fin 3) ℝ E3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private def wt (i j : Fin 3) : ℝ :=
  if i = j then 1 / 2 else 0

private def vertex (j : Fin 3) : E3 :=
  WithLp.toLp 2 ![(0 : ℝ), wt 1 j, wt 2 j]

private def src : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

private def dst : Fin 6 → Fin 3 := ![1, 1, 2, 2, 0, 0]

private def shift : Fin 6 → ℤ := ![0, 1, 0, 1, 0, 1]

private def step (e : Fin 6) (k : Fin 3) : ℤ :=
  if k = 0 then shift e else 0

private theorem distinct : ∀ e, src e ≠ dst e := by
  decide

private theorem shift_cases : ∀ e, shift e = 0 ∨ shift e = 1 := by
  decide

private theorem edge_unique : ∀ e e' : Fin 6, shift e = shift e' →
    (∀ i : Fin 3, (i = src e ∨ i = dst e) ↔ (i = src e' ∨ i = dst e')) →
    e = e' := by
  decide

private theorem index_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
  decide

private theorem sum_three {A : Type} [AddCommMonoid A] (f : Fin 3 → A) :
    (∑ i, f i) = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ] <;> rfl

private theorem axes_coord (i j : Fin 3) :
    axes i j = if i = j then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ) i j = _
  rw [EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;> rfl

private theorem lat_coord (m : Fin 3 → ℤ) (k : Fin 3) :
    latticeVec axes m k = (m k : ℝ) := by
  rw [latticeVec, sum_three]
  change (m 0 : ℝ) * axes 0 k +
    ((m 1 : ℝ) * axes 1 k + (m 2 : ℝ) * axes 2 k) = (m k : ℝ)
  rcases index_cases k with rfl | rfl | rfl <;>
    norm_num [axes_coord]

private theorem length_sq (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Real.inner_apply, sum_three]
  ring

private theorem component (x : E3) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, length_sq]
  rcases index_cases k with rfl | rfl | rfl <;>
    linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem small_int {n : ℤ} (hl : -1 < (n : ℝ)) (hu : (n : ℝ) < 1) :
    n = 0 := by
  have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
  have hu' : n < (1 : ℤ) := by exact_mod_cast hu
  omega

-- The three transverse coordinates sum to one half.
private def bary (i : Fin 3) (x : E3) : ℝ :=
  if i = 0 then 1 / 2 - x 1 - x 2 else x i

private theorem bary_vertex (i j : Fin 3) :
    bary i (vertex j) = wt i j := by
  fin_cases i <;> fin_cases j <;> norm_num [bary, vertex, wt]

private def Strip (x : E3) : Prop :=
  ∀ k : Fin 3, k ≠ 0 → -1 / 100 < x k ∧ x k < 51 / 100

private theorem vertex_strip (j : Fin 3) : Strip (vertex j) := by
  intro k hk
  have h := bary_vertex k j
  rw [bary, if_neg hk] at h
  rw [h, wt]
  split <;> norm_num

private theorem transverse {x y : E3} {m : Fin 3 → ℤ}
    (hx : Strip x) (hy : Strip y)
    (h : ‖x - (y + latticeVec axes m)‖ ≤ 1 / 50) :
    ∀ k : Fin 3, k ≠ 0 → m k = 0 := by
  intro k hk
  have hc := (component (x - (y + latticeVec axes m)) k).trans h
  change |x k - (y k + latticeVec axes m k)| ≤ 1 / 50 at hc
  rw [lat_coord] at hc
  have hd := abs_le.mp hc
  obtain ⟨hx₁, hx₂⟩ := hx k hk
  obtain ⟨hy₁, hy₂⟩ := hy k hk
  exact small_int (by linarith) (by linarith)

private theorem close_vertex {x : E3} {j : Fin 3} {m : Fin 3 → ℤ}
    (hx : Strip x)
    (h : ‖x - (vertex j + latticeVec axes m)‖ ≤ 1 / 50) :
    (∀ k : Fin 3, k ≠ 0 → m k = 0) ∧
    |x 0 - (m 0 : ℝ)| ≤ 1 / 50 ∧
    23 / 50 ≤ bary j x := by
  have ht := transverse hx (vertex_strip j) h
  have hc (k : Fin 3) :
      |x k - (vertex j k + (m k : ℝ))| ≤ 1 / 50 := by
    have hh := (component (x - (vertex j + latticeVec axes m)) k).trans h
    change |x k - (vertex j k + latticeVec axes m k)| ≤ 1 / 50 at hh
    rwa [lat_coord] at hh
  have hd (k : Fin 3) (hk : k ≠ 0) :
      - (1 / 50 : ℝ) ≤ x k - vertex j k ∧ x k - vertex j k ≤ 1 / 50 := by
    have hh := hc k
    rw [ht k hk, Int.cast_zero, add_zero] at hh
    exact abs_le.mp hh
  refine ⟨ht, ?_, ?_⟩
  · have hh := hc 0
    have hz : vertex j 0 = 0 := rfl
    rwa [hz, zero_add] at hh
  · have hb := bary_vertex j j
    rw [wt, if_pos rfl] at hb
    by_cases hj : j = 0
    · subst j
      simp only [bary, if_true] at hb ⊢
      have h₁ := hd 1 (by decide)
      have h₂ := hd 2 (by decide)
      linarith
    · rw [bary, if_neg hj] at hb ⊢
      have h₁ := hd j hj
      linarith

private theorem spheres_disjoint (i j : Fin 3) (m : Fin 3 → ℤ)
    (h : i ≠ j ∨ m ≠ 0) :
    (1 / 100 : ℝ) + 1 / 100 < ‖vertex j + latticeVec axes m - vertex i‖ := by
  by_contra! hn
  rw [norm_sub_rev] at hn
  obtain ⟨ht, h₀, hb⟩ :=
    close_vertex (j := j) (m := m) (vertex_strip i) (by linarith)
  have hij : j = i := by
    by_contra hji
    rw [bary_vertex, wt, if_neg hji] at hb
    norm_num at hb
  have hz : vertex i 0 = 0 := rfl
  rw [hz] at h₀
  have hh := abs_le.mp h₀
  have hm₀ : m 0 = 0 := small_int (by linarith) (by linarith)
  have hm : m = 0 := by
    funext k
    by_cases hk : k = 0
    · subst k
      exact hm₀
    · exact ht k hk
  exact h.elim (fun hh => hh hij.symm) (fun hh => hh hm)

private def net : Network 3 (Fin 6) where
  b := axes
  c := vertex
  a := fun _ => 1 / 100
  a_pos := by
    intro i
    norm_num
  disjoint := spheres_disjoint
  src := src
  tgt := dst
  m := step
  proper := fun e => Or.inl (distinct e)
  R := fun _ => 1 / 10000
  R_pos := by
    intro e
    norm_num
  R_lt := by
    intro e
    norm_num

private theorem branch_coord (e : Fin 6) (k : Fin 3) :
    net.branch e k = vertex (dst e) k + (step e k : ℝ) - vertex (src e) k := by
  change vertex (dst e) k + latticeVec axes (step e) k - vertex (src e) k = _
  rw [lat_coord]

private theorem branch_short (e : Fin 6) : ‖net.branch e‖ < 2 := by
  have h : ‖net.branch e‖ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [length_sq]
    simp only [branch_coord]
    fin_cases e <;>
      norm_num [vertex, wt, step, shift, src, dst]
  nlinarith [norm_nonneg (net.branch e)]

private def part (a b c : Bool) : Finset (Fin 3) :=
  Finset.univ.filter fun i => ![a, b, c] i = true

private theorem count_cases : ∀ a b c : Bool,
    (Finset.univ.filter fun e => src e ∈ part a b c ∧ dst e ∈ part a b c).card ≤
      3 * (part a b c).card - 3 := by
  decide

private theorem count (T : Finset (Fin 3)) (_hT : T.Nonempty) :
    (Finset.univ.filter fun e => net.src e ∈ T ∧ net.tgt e ∈ T).card ≤
      3 * T.card - 3 := by
  change (Finset.univ.filter fun e => src e ∈ T ∧ dst e ∈ T).card ≤ 3 * T.card - 3
  have ht : T = part (decide (0 ∈ T)) (decide (1 ∈ T)) (decide (2 ∈ T)) := by
    ext i
    fin_cases i <;> simp [part]
  rw [ht]
  exact count_cases _ _ _

-- Divide the forces by the branch lengths.
private def stress (u : Fin 6 → ℝ) (e : Fin 6) : ℝ :=
  ‖net.branch e‖ * u e

private def signs : Fin 6 → ℝ := ![-1, 1, -1, 1, -1, 1]

private theorem action (u : Fin 6 → ℝ) (i k : Fin 3) :
    (net.inc *ᵥ stress u) (i, k) =
      ∑ e, ((if dst e = i then (1 : ℝ) else 0) -
        (if src e = i then 1 else 0)) * net.branch e k * u e := by
  change (∑ e, net.inc (i, k) e * stress u e) = _
  refine Finset.sum_congr rfl ?_
  intro e _
  let a : ℝ := (if dst e = i then 1 else 0) - (if src e = i then 1 else 0)
  change a * ((‖net.branch e‖)⁻¹ * net.branch e k) * (‖net.branch e‖ * u e) =
    a * net.branch e k * u e
  have hp := (net.branch_pos e).ne'
  field_simp <;> ring

private theorem balanced : net.inc *ᵥ stress signs = 0 := by
  funext ik
  rcases ik with ⟨i, k⟩
  rw [action]
  fin_cases i <;> fin_cases k <;>
    norm_num [Fin.sum_univ_succ, branch_coord, vertex, wt, step, shift, src, dst, signs]

private theorem balanced_unique (u : Fin 6 → ℝ) (hu : net.inc *ᵥ stress u = 0) :
    ∃ a : ℝ, u = a • signs := by
  have h (i k : Fin 3) :
      (∑ e, ((if dst e = i then (1 : ℝ) else 0) -
        (if src e = i then 1 else 0)) * net.branch e k * u e) = 0 := by
    rw [← action, hu]
    rfl
  have h₀ := h 0 0
  have h₁ := h 0 1
  have h₂ := h 0 2
  have h₃ := h 1 0
  have h₄ := h 1 2
  norm_num [Fin.sum_univ_succ, branch_coord, vertex, wt, step, shift, src, dst]
    at h₀ h₁ h₂ h₃ h₄
  refine ⟨u 1, ?_⟩
  funext e
  fin_cases e <;> norm_num [signs] <;> linarith

private theorem stress_ne : stress signs ≠ 0 := by
  intro h
  have hh := congrFun h 1
  change ‖net.branch 1‖ * 1 = 0 at hh
  rw [mul_one] at hh
  exact (net.branch_pos 1).ne' hh

private theorem kernel_span :
    LinearMap.ker net.inc.mulVecLin = Submodule.span ℝ {stress signs} := by
  apply le_antisymm
  · intro f hf
    change net.inc *ᵥ f = 0 at hf
    let u : Fin 6 → ℝ := fun e => f e / ‖net.branch e‖
    have he : stress u = f := by
      funext e
      change ‖net.branch e‖ * (f e / ‖net.branch e‖) = f e
      have hp := (net.branch_pos e).ne'
      field_simp
    have hu : net.inc *ᵥ stress u = 0 := by
      rw [he, hf]
    obtain ⟨a, ha⟩ := balanced_unique u hu
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    rw [← he, ha]
    funext e
    change a * (‖net.branch e‖ * signs e) = ‖net.branch e‖ * (a * signs e)
    ring
  · apply Submodule.span_le.mpr
    intro f hf
    have he : f = stress signs := Set.mem_singleton_iff.mp hf
    rw [he]
    exact balanced

open Module Submodule in
private theorem kernel_dim :
    Module.finrank ℝ (LinearMap.ker net.inc.mulVecLin) = 1 := by
  rw [kernel_span]
  apply finrank_span_singleton
  exact stress_ne

private theorem quad_scale (E : M3) (a : ℝ) (v : E3) :
    quad E (a • v) = a ^ 2 * quad E v := by
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  change a * v i * E i j * (a * v j) = a ^ 2 * (v i * E i j * v j)
  ring

private theorem work_term (E : M3) (e : Fin 6) :
    stress signs e * net.elong E e = signs e * quad E (net.branch e) := by
  rw [Network.elong, Network.dir, quad_scale]
  unfold stress
  have hp := (net.branch_pos e).ne'
  field_simp <;> ring

private theorem diag_quad (v : E3) :
    quad (Matrix.diagonal ![1, -1 / 2, -1 / 2]) v =
      v 0 ^ 2 - v 1 ^ 2 / 2 - v 2 ^ 2 / 2 := by
  norm_num [quad, sum_three, Matrix.diagonal_apply] <;> ring

private theorem positive_work :
    0 < stress signs ⬝ᵥ net.elong (Matrix.diagonal ![1, -1 / 2, -1 / 2]) := by
  simp only [dotProduct, work_term, diag_quad]
  norm_num [Fin.sum_univ_succ, branch_coord, vertex, wt, step, shift, src, dst, signs]

-- A lens point is close to an interior point of its branch.
private def Along (e : Fin 6) (x : E3) (t : ℝ) : Prop :=
  1 / 250 < t ∧ t < 249 / 250 ∧
  |x 0 - t * (shift e : ℝ)| < 1 / 10000 ∧
  ∀ i : Fin 3,
    |bary i x - ((1 - t) * wt i (src e) + t * wt i (dst e))| < 1 / 4000

private theorem along_of_coords (e : Fin 6) (x : E3) (t : ℝ)
    (hl : 1 / 250 < t) (hu : t < 249 / 250)
    (h : ∀ k : Fin 3,
      |x k - (vertex (src e) k + t * net.branch e k)| < 1 / 10000) :
    Along e x t := by
  refine ⟨hl, hu, ?_, ?_⟩
  · have hh := h 0
    simpa [branch_coord, vertex, step] using hh
  · have hd (k : Fin 3) (hk : k ≠ 0) :
        |x k - (vertex (src e) k +
          t * (vertex (dst e) k - vertex (src e) k))| < 1 / 10000 := by
      simpa [branch_coord, step, hk] using h k
    intro i
    rw [← bary_vertex i (src e), ← bary_vertex i (dst e)]
    by_cases hi : i = 0
    · subst i
      have h₁ := abs_lt.mp (hd 1 (by decide))
      have h₂ := abs_lt.mp (hd 2 (by decide))
      simp only [bary, if_true]
      apply abs_lt.mpr
      constructor <;> linarith
    · have hh := abs_lt.mp (hd i hi)
      simp only [bary, if_neg hi]
      apply abs_lt.mpr
      constructor <;> linarith

private theorem along_strip {e : Fin 6} {x : E3} {t : ℝ}
    (h : Along e x t) : Strip x := by
  obtain ⟨hl, hu, _, hb⟩ := h
  intro k hk
  specialize hb k
  rw [bary, if_neg hk] at hb
  have hh := abs_lt.mp hb
  unfold wt at hh
  split_ifs at hh <;> constructor <;> linarith

private theorem along_incident {e : Fin 6} {x : E3} {t : ℝ}
    (h : Along e x t) (i : Fin 3) :
    (i = src e ∨ i = dst e) ↔ 1 / 1000 < bary i x := by
  obtain ⟨hl, hu, _, hb⟩ := h
  have hh := abs_lt.mp (hb i)
  have hne := distinct e
  by_cases hs : i = src e
  · subst i
    simp only [wt, if_true, if_neg hne] at hh
    exact iff_of_true (Or.inl rfl) (by linarith)
  · by_cases hd : i = dst e
    · subst i
      simp only [wt, if_true, if_neg hne.symm] at hh
      exact iff_of_true (Or.inr rfl) (by linarith)
    · simp only [wt, if_neg hs, if_neg hd] at hh
      constructor
      · intro hi
        exact (hi.elim hs hd).elim
      · intro hi
        exfalso
        linarith

private theorem axis_norm (g : Gap) (x : E3) (u : ℝ) :
    ‖x - (g.p + u • g.n)‖ ^ 2 =
      g.r x ^ 2 + (g.z x - u) ^ 2 := by
  rw [show x - (g.p + u • g.n) = x - g.p - u • g.n by abel]
  unfold Gap.r Gap.rad Gap.z
  generalize x - g.p = v
  have hc : ⟪g.n, v⟫ = ⟪v, g.n⟫ := real_inner_comm _ _
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hc]
  rw [real_inner_self_eq_norm_sq g.n, g.n_unit]
  ring

private theorem outside_of_height {a b r s : ℝ} (hb : 0 ≤ b)
    (he : b ^ 2 = r ^ 2 + s ^ 2)
    (hs : Real.sqrt (a ^ 2 - r ^ 2) < s) : a < b := by
  have hn := Real.sqrt_nonneg (a ^ 2 - r ^ 2)
  have hh : a ^ 2 - r ^ 2 ≤ Real.sqrt (a ^ 2 - r ^ 2) ^ 2 := by
    rcases le_total 0 (a ^ 2 - r ^ 2) with h | h
    · exact (Real.sq_sqrt h).symm.le
    · exact h.trans (sq_nonneg _)
  have hp := mul_pos (sub_pos.mpr hs)
    (show 0 < s + Real.sqrt (a ^ 2 - r ^ 2) by linarith)
  have hsq : a ^ 2 < b ^ 2 := by
    nlinarith only [he, hh, hp]
  by_contra! h
  have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + b by linarith)
  nlinarith only [hm, hsq]

private theorem lens_data (e : Fin 6) (x : E3) (hx : x ∈ (net.gap e).lens) :
    (∃ t, Along e x t) ∧
    1 / 100 < ‖x - vertex (src e)‖ ∧
    1 / 100 < ‖x - (vertex (dst e) + latticeVec axes (step e))‖ := by
  let g := net.gap e
  let L := ‖net.branch e‖
  let z := g.z x
  let r := g.r x
  let q := Real.sqrt ((1 / 100 : ℝ) ^ 2 - r ^ 2)
  have hL : 0 < L := net.branch_pos e
  have hL₂ : L < 2 := branch_short e
  have hp : g.p = vertex (src e) + (L / 2) • g.n := by
    change vertex (src e) +
      ((1 / 100 : ℝ) + (L - (1 / 100 + 1 / 100)) / 2) • g.n = _
    rw [show (1 / 100 : ℝ) + (L - (1 / 100 + 1 / 100)) / 2 = L / 2 by ring]
  have hn : L • g.n = net.branch e := by
    change L • (L⁻¹ • net.branch e) = _
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hi : g.p + (-(L / 2)) • g.n = vertex (src e) := by
    rw [hp, neg_smul]
    abel
  have hj : g.p + (L / 2) • g.n =
      vertex (dst e) + latticeVec axes (step e) := by
    rw [hp, add_assoc, ← add_smul, show L / 2 + L / 2 = L by ring, hn]
    change vertex (src e) +
      (vertex (dst e) + latticeVec axes (step e) - vertex (src e)) = _
    abel
  obtain ⟨hr, hlo, hhi⟩ := hx
  change r < 1 / 10000 at hr
  change -((L - (1 / 100 + 1 / 100)) / 2 + 1 / 100 - q) < z at hlo
  change z < (L - (1 / 100 + 1 / 100)) / 2 + 1 / 100 - q at hhi
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₂ : r ^ 2 < (1 / 10000 : ℝ) ^ 2 := by
    nlinarith
  have hq₂ : q ^ 2 = (1 / 100 : ℝ) ^ 2 - r ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have hq : (1 / 125 : ℝ) < q := by
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · let t := (L / 2 + z) / L
    have ht₁ : 1 / 250 < t := by
      apply (lt_div_iff₀ hL).2
      linarith only [hlo, hq, hL₂]
    have ht₂ : t < 249 / 250 := by
      apply (div_lt_iff₀ hL).2
      linarith only [hhi, hq, hL₂]
    have hs : t • net.branch e = (L / 2 + z) • g.n := by
      change ((L / 2 + z) / L) • net.branch e =
        (L / 2 + z) • (L⁻¹ • net.branch e)
      rw [div_eq_mul_inv, smul_smul]
    have hd : g.rad x = x - (vertex (src e) + t • net.branch e) := by
      change x - g.p - z • g.n = _
      rw [hp, hs, add_smul]
      abel
    refine ⟨t, along_of_coords e x t ht₁ ht₂ ?_⟩
    intro k
    have hh := (component (g.rad x) k).trans_lt hr
    rw [hd] at hh
    exact hh
  · refine outside_of_height (r := r) (s := g.z x - -(L / 2))
      (norm_nonneg _) ?_ ?_
    · rw [← hi]
      exact axis_norm g x _
    · change q < z - -(L / 2)
      linarith only [hlo]
  · refine outside_of_height (r := r) (s := -(g.z x - L / 2))
      (norm_nonneg _) ?_ ?_
    · rw [← hj, neg_sq]
      exact axis_norm g x _
    · change q < -(z - L / 2)
      linarith only [hhi]

-- A nearby sphere must be one of the two actual endpoints.
private theorem lens_fluid (e : Fin 6) :
    (net.gap e).lens ⊆ net.solidᶜ := by
  intro x hx
  obtain ⟨⟨t, ha⟩, hs, hd⟩ := lens_data e x hx
  change x ∉ (⋃ j : Fin 3, ⋃ m : Fin 3 → ℤ,
    Metric.closedBall (vertex j + latticeVec axes m) (1 / 100))
  intro h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hj
  rw [Metric.mem_closedBall, dist_eq_norm] at hm
  obtain ⟨ht, h₀, hb⟩ :=
    close_vertex (j := j) (m := m) (along_strip ha) (by linarith)
  have hm₀ := abs_le.mp h₀
  have ht₁ := ha.1
  have ht₂ := ha.2.1
  have hax := abs_lt.mp ha.2.2.1
  have hne := distinct e
  have he := (along_incident ha j).mpr (by linarith)
  rcases he with he | he
  · subst j
    have hw := abs_lt.mp (ha.2.2.2 (src e))
    simp only [wt, if_true, if_neg hne] at hw
    have hz : m 0 = 0 := by
      rcases shift_cases e with hsh | hsh <;>
        rw [hsh] at hax <;>
        simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one] at hax <;>
        exact small_int (by linarith) (by linarith)
    have hmz : m = 0 := by
      funext k
      by_cases hk : k = 0
      · subst k
        exact hz
      · exact ht k hk
    have hl : latticeVec axes 0 = 0 := by
      simp [latticeVec]
    rw [hmz, hl, add_zero] at hm
    exact hs.not_ge hm
  · subst j
    have hw := abs_lt.mp (ha.2.2.2 (dst e))
    simp only [wt, if_true, if_neg hne.symm] at hw
    have hz : m 0 = shift e := by
      have hrel : -(1 : ℝ) < (m 0 : ℝ) - (shift e : ℝ) ∧
          (m 0 : ℝ) - (shift e : ℝ) < 1 := by
        rcases shift_cases e with hsh | hsh <;>
          rw [hsh] at hax ⊢ <;>
          simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one] at hax ⊢ <;>
          constructor <;> linarith
      apply sub_eq_zero.mp
      apply small_int
      · rw [Int.cast_sub]
        exact hrel.1
      · rw [Int.cast_sub]
        exact hrel.2
    have hms : m = step e := by
      funext k
      by_cases hk : k = 0
      · subst k
        simpa [step] using hz
      · simp [step, hk, ht k hk]
    rw [hms] at hm
    exact hd.not_ge hm

private theorem bary_translate (y : E3) (m : Fin 3 → ℤ)
    (ht : ∀ k : Fin 3, k ≠ 0 → m k = 0) (i : Fin 3) :
    bary i (y + latticeVec axes m) = bary i y := by
  have hc (k : Fin 3) (hk : k ≠ 0) :
      (y + latticeVec axes m) k = y k := by
    change y k + latticeVec axes m k = _
    rw [lat_coord, ht k hk, Int.cast_zero, add_zero]
  unfold bary
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi, hc 1 (by decide), hc 2 (by decide)]
  · rw [if_neg hi, if_neg hi, hc i hi]

private theorem axis_unique {y t u : ℝ} {s s' n : ℤ}
    (hs : s = 0 ∨ s = 1) (hs' : s' = 0 ∨ s' = 1)
    (ht₁ : 1 / 250 < t) (ht₂ : t < 249 / 250)
    (hu₁ : 1 / 250 < u) (hu₂ : u < 249 / 250)
    (hx : |y + (n : ℝ) - t * (s : ℝ)| < 1 / 10000)
    (hy : |y - u * (s' : ℝ)| < 1 / 10000) :
    s = s' ∧ n = 0 := by
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    norm_num at hx' hy'
  all_goals
    have hn : n = 0 := small_int (by linarith) (by linarith)
    subst n
    norm_num at hx' hy' ⊢ <;> linarith

private theorem lenses_disjoint : net.LensesDisjoint := by
  refine ⟨lens_fluid, ?_⟩
  intro e e' m h
  apply Set.disjoint_left.mpr
  rintro _ hx ⟨y, hy, rfl⟩
  change y + latticeVec axes m ∈ (net.gap e).lens at hx
  obtain ⟨⟨t, ha⟩, _, _⟩ := lens_data e (y + latticeVec axes m) hx
  obtain ⟨⟨u, ha'⟩, _, _⟩ := lens_data e' y hy
  have ht := transverse (m := m) (along_strip ha) (along_strip ha')
    (by rw [sub_self, norm_zero]; norm_num)
  have hb (i : Fin 3) :
      (i = src e ∨ i = dst e) ↔ (i = src e' ∨ i = dst e') := by
    rw [along_incident ha i, along_incident ha' i, bary_translate y m ht i]
  have hax := ha.2.2.1
  change |y 0 + latticeVec axes m 0 - t * (shift e : ℝ)| < 1 / 10000 at hax
  rw [lat_coord] at hax
  obtain ⟨hsh, hm₀⟩ := axis_unique (shift_cases e) (shift_cases e')
    ha.1 ha.2.1 ha'.1 ha'.2.1 hax ha'.2.2.1
  have he := edge_unique e e' hsh hb
  have hm : m = 0 := by
    funext k
    by_cases hk : k = 0
    · subst k
      exact hm₀
    · exact ht k hk
  exact h.elim (fun hh => hh he) (fun hh => hh hm)

end Winding

/-- A winding triangle: three spheres with six gaps, two between each pair (one of them shifted by a lattice
vector). No set of spheres carries more than `3|T| - 3` gaps, and still there is a one-dimensional space of
balanced forces, and the force bound is positive for the strain rate `diag(1, -1/2, -1/2)`. All lenses are
disjoint. -/
theorem thm2_ii_no_converse : ∃ K : Network 3 (Fin 6), K.LensesDisjoint ∧
    (∀ T : Finset (Fin 3), T.Nonempty →
      (Finset.univ.filter fun e => K.src e ∈ T ∧ K.tgt e ∈ T).card ≤ 3 * T.card - 3) ∧
    Module.finrank ℝ (LinearMap.ker (K.inc).mulVecLin) = 1 ∧
    ∃ f : Fin 6 → ℝ, (K.inc) *ᵥ f = 0 ∧
      0 < f ⬝ᵥ K.elong (Matrix.diagonal ![1, -1 / 2, -1 / 2]) := by
  exact ⟨Winding.net, Winding.lenses_disjoint, Winding.count, Winding.kernel_dim,
    Winding.stress Winding.signs, Winding.balanced, Winding.positive_work⟩

end SuspensionViscosity
