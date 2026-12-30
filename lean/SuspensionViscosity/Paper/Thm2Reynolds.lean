-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.LensRadial

/-!
# Theorem 2 (iii): narrow gaps, with and without slip

The radii are fixed and the width `h` of the gap tends to zero. Limits are written with `ε` and `δ`,
uniformly in the position of the gap and in the radius `R` of the lens within the stated range.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

namespace Gap

variable (g : Gap)

private def arc (a s : ℝ) := Real.sqrt (a ^ 2 - s ^ 2)

private def slope (i j s : ℝ) := 1 / arc i s + 1 / arc j s

private def bend (i j s : ℝ) := 1 / arc i s ^ 3 + 1 / arc j s ^ 3

private def tilt (i j s : ℝ) := (1 / arc j s - 1 / arc i s) / 2

private def shape (i j s : ℝ) := 1 / (i + arc i s) + 1 / (j + arc j s)

private def harmonic (i j : ℝ) := 2 * i * j / (i + j)

private lemma arc_cont (a : ℝ) : Continuous (arc a) := by
  unfold arc
  fun_prop

private lemma arc_pos {a s : ℝ} (hs : 0 ≤ s) (ha : s < a) : 0 < arc a s := by
  apply Real.sqrt_pos.mpr
  nlinarith

private lemma arc_deriv {a s : ℝ} (hs : 0 ≤ s) (ha : s < a) :
    HasDerivAt (arc a) (-s / arc a s) s := by
  have hp : 0 < a ^ 2 - s ^ 2 := by nlinarith
  have hd := ((hasDerivAt_const s (a ^ 2)).sub ((hasDerivAt_id' s).pow 2)).sqrt hp.ne'
  convert hd using 1 <;> try rfl
  simp [arc] <;> ring

private lemma arc_difference {a s : ℝ} (hs : 0 ≤ s) (ha : s < a) :
    a - arc a s = s ^ 2 / (a + arc a s) := by
  have hp := arc_pos hs ha
  have h : 0 < a := lt_of_le_of_lt hs ha
  have he : arc a s ^ 2 = a ^ 2 - s ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  apply (eq_div_iff (show a + arc a s ≠ 0 by positivity)).2
  nlinarith

private lemma slope_pos {i j s : ℝ} (hi : 0 < arc i s) (hj : 0 < arc j s) :
    0 < slope i j s := by
  unfold slope
  positivity

private lemma shape_pos {i j : ℝ} (hi : 0 < i) (hj : 0 < j) (s : ℝ) :
    0 < shape i j s := by
  unfold shape arc
  positivity

private lemma slope_cont {i j s : ℝ} (hi : 0 < arc i s) (hj : 0 < arc j s) :
    ContinuousAt (slope i j) s := by
  unfold slope
  exact (continuousAt_const.div (arc_cont i).continuousAt hi.ne').add
    (continuousAt_const.div (arc_cont j).continuousAt hj.ne')

private lemma bend_cont {i j s : ℝ} (hi : 0 < arc i s) (hj : 0 < arc j s) :
    ContinuousAt (bend i j) s := by
  unfold bend
  exact (continuousAt_const.div ((arc_cont i).continuousAt.pow 3) (pow_ne_zero 3 hi.ne')).add
    (continuousAt_const.div ((arc_cont j).continuousAt.pow 3) (pow_ne_zero 3 hj.ne'))

private lemma tilt_cont {i j s : ℝ} (hi : 0 < arc i s) (hj : 0 < arc j s) :
    ContinuousAt (tilt i j) s := by
  unfold tilt
  exact ((continuousAt_const.div (arc_cont j).continuousAt hj.ne').sub
    (continuousAt_const.div (arc_cont i).continuousAt hi.ne')).div_const 2

private lemma shape_cont {i j : ℝ} (hi : 0 < i) (hj : 0 < j) :
    Continuous (shape i j) := by
  unfold shape
  have hi' : ∀ s, i + arc i s ≠ 0 := by
    intro s
    unfold arc
    positivity
  have hj' : ∀ s, j + arc j s ≠ 0 := by
    intro s
    unfold arc
    positivity
  exact (continuous_const.div (continuous_const.add (arc_cont i)) hi').add
    (continuous_const.div (continuous_const.add (arc_cont j)) hj')

private lemma inv_arc_deriv {a s : ℝ} (hs : 0 ≤ s) (ha : s < a) :
    HasDerivAt (fun x => 1 / arc a x) (s / arc a s ^ 3) s := by
  have hp := arc_pos hs ha
  have hd := (hasDerivAt_const s (1 : ℝ)).div (arc_deriv hs ha) hp.ne'
  convert hd using 1 <;> field_simp <;> ring

private lemma slope_deriv {i j s : ℝ} (hs : 0 ≤ s) (hi : s < i) (hj : s < j) :
    HasDerivAt (slope i j) (s * bend i j s) s := by
  convert (inv_arc_deriv hs hi).add (inv_arc_deriv hs hj) using 1 <;> try rfl
  unfold bend
  ring

private lemma arcs {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    0 < arc g.ai s ∧ 0 < arc g.aj s :=
  ⟨arc_pos hs.1 (hs.2.trans_lt g.R_lt_ai),
    arc_pos hs.1 (hs.2.trans_lt g.R_lt_aj)⟩

private lemma contH : Continuous g.H := by
  unfold H zi zj
  fun_prop

private lemma lowerH (s : ℝ) : g.h ≤ g.H s := by
  have hi : Real.sqrt (g.ai ^ 2 - s ^ 2) ≤ g.ai := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨g.ai_pos.le, by nlinarith [sq_nonneg s]⟩
  have hj : Real.sqrt (g.aj ^ 2 - s ^ 2) ≤ g.aj := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨g.aj_pos.le, by nlinarith [sq_nonneg s]⟩
  unfold H zi zj
  linarith

private lemma posH (s : ℝ) : 0 < g.H s := g.h_pos.trans_le (g.lowerH s)

private lemma zeroH : g.H 0 = g.h := by
  simp [H, zi, zj, Real.sqrt_sq g.ai_pos.le, Real.sqrt_sq g.aj_pos.le]
  <;> ring

private lemma upperH {s : ℝ} (hs : s ∈ Icc 0 g.R) : g.H s ≤ g.H g.R := by
  have hh := pow_le_pow_left₀ hs.1 hs.2 2
  have hi := Real.sqrt_le_sqrt (sub_le_sub_left hh (g.ai ^ 2))
  have hj := Real.sqrt_le_sqrt (sub_le_sub_left hh (g.aj ^ 2))
  unfold H zi zj
  linarith

private lemma expandH {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    g.H s = g.h + s ^ 2 * shape g.ai g.aj s := by
  have hi := arc_difference hs.1 (hs.2.trans_lt g.R_lt_ai)
  have hj := arc_difference hs.1 (hs.2.trans_lt g.R_lt_aj)
  change g.h / 2 + g.ai - arc g.ai s + (g.h / 2 + g.aj - arc g.aj s) = _
  unfold shape
  calc
    _ = g.h + (g.ai - arc g.ai s) + (g.aj - arc g.aj s) := by ring
    _ = _ := by rw [hi, hj]; ring

private lemma strictH : g.H 0 < g.H g.R := by
  rw [g.zeroH, g.expandH ⟨g.R_pos.le, le_rfl⟩]
  have ha := shape_pos g.ai_pos g.aj_pos g.R
  have hr := g.R_pos
  exact lt_add_of_pos_right _ (by positivity)

private lemma derivH {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    HasDerivAt g.H (s * slope g.ai g.aj s) s := by
  have hi := (hasDerivAt_const s (g.h / 2 + g.ai)).sub
    (arc_deriv hs.1 (hs.2.trans_lt g.R_lt_ai))
  have hj := (hasDerivAt_const s (g.h / 2 + g.aj)).sub
    (arc_deriv hs.1 (hs.2.trans_lt g.R_lt_aj))
  convert hi.add hj using 1 <;> try rfl
  unfold slope
  ring

private lemma derivMid {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    HasDerivAt g.zmid (s * tilt g.ai g.aj s) s := by
  have hi := (hasDerivAt_const s (g.h / 2 + g.ai)).sub
    (arc_deriv hs.1 (hs.2.trans_lt g.R_lt_ai))
  have hj := (hasDerivAt_const s (g.h / 2 + g.aj)).sub
    (arc_deriv hs.1 (hs.2.trans_lt g.R_lt_aj))
  convert (hj.sub hi).div_const 2 using 1 <;> try rfl
  unfold tilt
  ring

private lemma mid_inside (s : ℝ) : -g.zi s < g.zmid s ∧ g.zmid s < g.zj s := by
  have hp := g.posH s
  unfold H at hp
  unfold zmid
  constructor <;> linarith

private lemma eff_inside {bi bj : ℝ} (hi : 0 ≤ bi) (hj : 0 ≤ bj) (s : ℝ) :
    -g.zi s < g.zeff bi bj s ∧ g.zeff bi bj s < g.zj s := by
  have hp := g.posH s
  have hd : 0 < g.H s + bi + bj := by positivity
  have hl : -1 < (bj - bi) / (g.H s + bi + bj) := by
    apply (lt_div_iff₀ hd).2
    linarith
  have hu : (bj - bi) / (g.H s + bi + bj) < 1 := by
    apply (div_lt_iff₀ hd).2
    linarith
  have hl' := mul_lt_mul_of_pos_left hl (half_pos hp)
  have hu' := mul_lt_mul_of_pos_left hu (half_pos hp)
  have he : g.H s = g.zi s + g.zj s := rfl
  unfold zeff zmid
  constructor <;> linarith

private def Regular (f : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ s ∈ Icc 0 g.R, HasDerivWithinAt f (d s) (Icc 0 g.R) s) ∧
    ContinuousOn d (Icc 0 g.R)

private lemma Regular.ct {g : Gap} {f : ℝ → ℝ} (h : g.Regular f) :
    ContinuousOn f (Icc 0 g.R) := by
  obtain ⟨d, hd, _⟩ := h
  exact fun s hs => (hd s hs).continuousWithinAt

private lemma reg_const (c : ℝ) : g.Regular (fun _ => c) := by
  exact ⟨fun _ => 0, fun s _ => (hasDerivAt_const s c).hasDerivWithinAt,
    continuousOn_const⟩

private lemma reg_id : g.Regular (fun s => s) := by
  exact ⟨fun _ => 1, fun s _ => (hasDerivAt_id' s).hasDerivWithinAt,
    continuousOn_const⟩

private lemma Regular.add {g : Gap} {f k : ℝ → ℝ} (hf : g.Regular f) (hk : g.Regular k) :
    g.Regular (fun s => f s + k s) := by
  obtain ⟨d, hd, cd⟩ := hf
  obtain ⟨e, he, ce⟩ := hk
  exact ⟨fun s => d s + e s, fun s hs => (hd s hs).add (he s hs), cd.add ce⟩

private lemma Regular.sub {g : Gap} {f k : ℝ → ℝ} (hf : g.Regular f) (hk : g.Regular k) :
    g.Regular (fun s => f s - k s) := by
  obtain ⟨d, hd, cd⟩ := hf
  obtain ⟨e, he, ce⟩ := hk
  exact ⟨fun s => d s - e s, fun s hs => (hd s hs).sub (he s hs), cd.sub ce⟩

private lemma Regular.neg {g : Gap} {f : ℝ → ℝ} (hf : g.Regular f) :
    g.Regular (fun s => -f s) := by
  obtain ⟨d, hd, cd⟩ := hf
  exact ⟨fun s => -d s, fun s hs => (hd s hs).neg, cd.neg⟩

private lemma Regular.mul {g : Gap} {f k : ℝ → ℝ} (hf : g.Regular f) (hk : g.Regular k) :
    g.Regular (fun s => f s * k s) := by
  have cf := hf.ct
  have ck := hk.ct
  obtain ⟨d, hd, cd⟩ := hf
  obtain ⟨e, he, ce⟩ := hk
  exact ⟨fun s => d s * k s + f s * e s, fun s hs => (hd s hs).mul (he s hs),
    (cd.mul ck).add (cf.mul ce)⟩

private lemma Regular.div {g : Gap} {f k : ℝ → ℝ} (hf : g.Regular f) (hk : g.Regular k)
    (hn : ∀ s ∈ Icc 0 g.R, k s ≠ 0) : g.Regular (fun s => f s / k s) := by
  have cf := hf.ct
  have ck := hk.ct
  obtain ⟨d, hd, cd⟩ := hf
  obtain ⟨e, he, ce⟩ := hk
  refine ⟨fun s => (d s * k s - f s * e s) / k s ^ 2,
    fun s hs => (hd s hs).div (he s hs) (hn s hs), ?_⟩
  exact ((cd.mul ck).sub (cf.mul ce)).div (ck.pow 2)
    (fun s hs => pow_ne_zero _ (hn s hs))

private lemma Regular.pow {g : Gap} {f : ℝ → ℝ} (hf : g.Regular f) (n : ℕ) :
    g.Regular (fun s => f s ^ n) := by
  induction n with
  | zero => simpa using g.reg_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma regSlope : g.Regular (slope g.ai g.aj) := by
  refine ⟨fun s => s * bend g.ai g.aj s, ?_, ?_⟩
  · intro s hs
    exact (slope_deriv hs.1 (hs.2.trans_lt g.R_lt_ai)
      (hs.2.trans_lt g.R_lt_aj)).hasDerivWithinAt
  · intro s hs
    obtain ⟨hi, hj⟩ := g.arcs hs
    exact (continuousAt_id.mul (bend_cont hi hj)).continuousWithinAt

private lemma regH : g.Regular g.H := by
  refine ⟨fun s => s * slope g.ai g.aj s,
    fun s hs => (g.derivH hs).hasDerivWithinAt, ?_⟩
  exact continuousOn_id.mul g.regSlope.ct

private lemma regMid : g.Regular g.zmid := by
  refine ⟨fun s => s * tilt g.ai g.aj s,
    fun s hs => (g.derivMid hs).hasDerivWithinAt, ?_⟩
  intro s hs
  obtain ⟨hi, hj⟩ := g.arcs hs
  exact (continuousAt_id.mul (tilt_cont hi hj)).continuousWithinAt

private lemma mid_zero : HasDerivWithinAt g.zmid 0 (Icc 0 g.R) 0 := by
  have hd := g.derivMid (s := 0) ⟨le_rfl, g.R_pos.le⟩
  simpa using hd.hasDerivWithinAt (s := Icc 0 g.R)

private lemma regEff {bi bj : ℝ} (hi : 0 ≤ bi) (hj : 0 ≤ bj) :
    g.Regular (g.zeff bi bj) := by
  have hd := (g.regH.add (g.reg_const bi)).add (g.reg_const bj)
  have hp : ∀ s ∈ Icc 0 g.R, g.H s + bi + bj ≠ 0 := by
    intro s _
    have := g.posH s
    positivity
  exact g.regMid.add ((g.regH.div (g.reg_const 2) (by norm_num)).mul
    ((g.reg_const (bj - bi)).div hd hp))

private lemma eff_zero {bi bj : ℝ} (hi : 0 ≤ bi) (hj : 0 ≤ bj) :
    HasDerivWithinAt (g.zeff bi bj) 0 (Icc 0 g.R) 0 := by
  have hs : (0 : ℝ) ∈ Icc 0 g.R := ⟨le_rfl, g.R_pos.le⟩
  have hm : HasDerivAt g.zmid 0 0 := by simpa using g.derivMid hs
  have hh : HasDerivAt g.H 0 0 := by simpa using g.derivH hs
  have hp := g.posH 0
  have hn : g.H 0 + bi + bj ≠ 0 := by positivity
  have hd := (hasDerivAt_const (0 : ℝ) (bj - bi)).div
    ((hh.add_const bi).add_const bj) hn
  have he := hm.add ((hh.div_const 2).mul hd)
  simp only [zero_div, zero_mul, mul_zero, sub_zero, add_zero] at he
  exact he.hasDerivWithinAt

private lemma scaled_mem {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    s / g.R ∈ Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg hs.1 g.R_pos.le, (div_le_one g.R_pos).2 hs.2⟩

private lemma regCut (X : Cutoff) : g.Regular (fun s => X.chi (s / g.R)) := by
  have hm : MapsTo (fun s => s / g.R) (Icc 0 g.R) (Icc 0 1) :=
    fun _ hs => g.scaled_mem hs
  have hc : ContinuousOn X.dchi (Icc 0 1) :=
    fun s hs => (X.h2 s hs).continuousWithinAt
  refine ⟨fun s => X.dchi (s / g.R) * (1 / g.R), ?_, ?_⟩
  · intro s hs
    exact (X.h1 _ (hm hs)).comp s
      (((hasDerivAt_id' s).div_const g.R).hasDerivWithinAt) hm
  · exact (hc.comp (by fun_prop : ContinuousOn (fun s => s / g.R) (Icc 0 g.R)) hm).mul
      continuousOn_const

private lemma positive_integral {a b c : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hac : a < c) (hcb : c < b) (hp : 0 < f c) :
    0 < ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le (hac.trans hcb).le]
  have hi : IntegrableOn f (Ioc a b) volume :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hn x (Ioc_subset_Icc_self hx)
  apply (integral_pos_iff_support_of_nonneg_ae hae hi).2
  rw [Measure.restrict_apply' measurableSet_Ioc]
  have hfc : ContinuousAt f c := hc.continuousAt (Icc_mem_nhds hac hcb)
  have hsup : Function.support f ∈ 𝓝 c := by
    filter_upwards [hfc (Ioi_mem_nhds hp)] with x hx
    exact ne_of_gt hx
  have hpos : 0 < (volume : Measure ℝ) (Function.support f ∩ Ioc a b) :=
    Measure.measure_pos_of_mem_nhds (volume : Measure ℝ) (x := c)
      (inter_mem hsup (Ioc_mem_nhds hac hcb))
  first | exact hpos | exact hpos.ne'

private lemma derivative_unique {f k : ℝ → ℝ} {s u v : ℝ} (hs : s ∈ Icc 0 g.R)
    (hf : HasDerivWithinAt f u (Icc 0 g.R) s)
    (hk : HasDerivWithinAt k v (Icc 0 g.R) s)
    (he : ∀ x ∈ Icc 0 g.R, f x = k x) : u = v := by
  have hu := uniqueDiffOn_Icc g.R_pos s hs
  have hf' : HasDerivWithinAt k u (Icc 0 g.R) s :=
    hf.congr (fun x hx => (he x hx).symm) (he s hs).symm
  exact (hf'.derivWithin hu).symm.trans (hk.derivWithin hu)

private lemma makeProfile (W Z : ℝ → ℝ) (hw : g.Regular W)
    (hn : ∀ s ∈ Icc 0 g.R, 0 ≤ W s) (hp : 0 < W 0) (hr : W g.R = 0)
    (hz : g.Regular Z) (hz0 : HasDerivWithinAt Z 0 (Icc 0 g.R) 0)
    (hin : ∀ s ∈ Icc 0 g.R, -g.zi s < Z s ∧ Z s < g.zj s) :
    ∃ q : g.Profile, (∀ s ∈ Icc 0 g.R, q.P s = ∫ t in g.R..s, -(t * W t)) ∧
      q.dP = (fun s => -(s * W s)) ∧ q.zm = Z := by
  let k : ℝ → ℝ := fun s => max 0 (min s g.R)
  have km : ∀ s, k s ∈ Icc 0 g.R := by
    intro s
    exact ⟨le_max_left _ _, max_le g.R_pos.le (min_le_right _ _)⟩
  have ke : ∀ s ∈ Icc 0 g.R, k s = s := by
    intro s hs
    simp [k, min_eq_left hs.2, max_eq_right hs.1]
  have kc : Continuous k := by unfold k; fun_prop
  have wc : Continuous (fun s => W (k s)) :=
    hw.ct.comp_continuous kc km
  let f : ℝ → ℝ := fun s => -(s * W (k s))
  have cf : Continuous f := (continuous_id.mul wc).neg
  let P : ℝ → ℝ := fun s => ∫ t in g.R..s, f t
  have hPa : ∀ s, HasDerivAt P (f s) s := by
    intro s
    exact intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable g.R s)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have hP : ∀ s ∈ Icc 0 g.R,
      HasDerivWithinAt P (-(s * W s)) (Icc 0 g.R) s := by
    intro s hs
    have he : f s = -(s * W s) := by simp [f, ke s hs]
    rw [← he]
    exact (hPa s).hasDerivWithinAt
  have cp : Continuous P := continuous_iff_continuousAt.mpr
    (fun s => (hPa s).continuousAt)
  have rep : ∀ s ∈ Icc 0 g.R, P s = ∫ t in g.R..s, -(t * W t) := by
    intro s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge hs.2] at ht
    have ht' : t ∈ Icc 0 g.R := ⟨hs.1.trans ht.1, ht.2⟩
    simp [f, ke t ht']
  have rep' : ∀ s ∈ Icc 0 g.R, P s = ∫ t in s..g.R, t * W t := by
    intro s hs
    rw [rep s hs, intervalIntegral.integral_symm, intervalIntegral.integral_neg, neg_neg]
  have hpn : ∀ s ∈ Icc 0 g.R, 0 ≤ P s := by
    intro s hs
    rw [rep' s hs]
    apply intervalIntegral.integral_nonneg hs.2
    intro t ht
    exact mul_nonneg (hs.1.trans ht.1) (hn t ⟨hs.1.trans ht.1, ht.2⟩)
  have hp' : 0 < W (k 0) := by
    rw [ke 0 ⟨le_rfl, g.R_pos.le⟩]
    exact hp
  have hnear : {s | 0 < W (k s)} ∈ 𝓝 (0 : ℝ) :=
    wc.continuousAt (Ioi_mem_nhds hp')
  obtain ⟨c, hc, hcw⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioo_mem_nhdsGT g.R_pos) (mem_nhdsWithin_of_mem_nhds hnear))
  have hc' : c ∈ Icc 0 g.R := ⟨hc.1.le, hc.2.le⟩
  change 0 < W (k c) at hcw
  rw [ke c hc'] at hcw
  have hhalf : c / 2 ∈ Icc 0 g.R := by
    constructor <;> linarith [hc.1, hc.2]
  have hpp : 0 < P (c / 2) := by
    rw [rep' _ hhalf]
    have hsub : Icc (c / 2) g.R ⊆ Icc 0 g.R :=
      fun _ hx => ⟨hhalf.1.trans hx.1, hx.2⟩
    apply positive_integral (c := c) (continuousOn_id.mul (hw.ct.mono hsub))
    · intro t ht
      exact mul_nonneg (hsub ht).1 (hn t (hsub ht))
    · linarith [hc.1]
    · exact hc.2
    · exact mul_pos hc.1 hcw
  have hforce : 0 < ∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s * P s := by
    apply positive_integral (c := c / 2)
    · fun_prop
    · intro s hs
      exact mul_nonneg (mul_nonneg (by positivity) hs.1) (hpn s hs)
    · linarith [hc.1]
    · linarith [hc.1, hc.2]
    · have hc0 := hc.1
      positivity
  obtain ⟨dd, hdd, cdd⟩ := (g.reg_id.mul hw).neg
  obtain ⟨dz, hdz, cdz⟩ := hz
  have hdz0 : dz 0 = 0 :=
    g.derivative_unique ⟨le_rfl, g.R_pos.le⟩
      (hdz 0 ⟨le_rfl, g.R_pos.le⟩) hz0 (fun _ _ => rfl)
  let q : g.Profile :=
    { P := P
      dP := fun s => -(s * W s)
      ddP := dd
      zm := Z
      dzm := dz
      hP := hP
      hdP := hdd
      cont := cdd
      hzm := hdz
      cont_dzm := cdz
      dP_zero := by simp
      P_R := by simp [P]
      dP_R := by simp [hr]
      dzm_zero := hdz0
      inside := hin
      force_pos := hforce }
  exact ⟨q, rep, rfl, rfl⟩

private def reyW (s : ℝ) :=
  2 * slope g.ai g.aj s * (1 - g.H s / g.H g.R) / g.H s ^ 3

private def reyP (s : ℝ) := ((g.H s)⁻¹ - (g.H g.R)⁻¹) ^ 2

private lemma regRey : g.Regular g.reyW := by
  have ht := (g.reg_const 1).sub
    (g.regH.div (g.reg_const (g.H g.R)) (fun _ _ => (g.posH g.R).ne'))
  exact (((g.reg_const 2).mul g.regSlope).mul ht).div (g.regH.pow 3)
    (fun s _ => pow_ne_zero _ (g.posH s).ne')

private lemma rey_deriv {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    HasDerivAt g.reyP (-(s * g.reyW s)) s := by
  have hh := g.posH s
  have hr := g.posH g.R
  have hd := (((g.derivH hs).inv hh.ne').sub_const (g.H g.R)⁻¹).pow 2
  convert hd using 1 <;> try rfl
  simp [reyW] <;> field_simp <;> ring

private lemma reynolds_exists : ∃ q : g.Profile, q.IsReynolds := by
  have hn : ∀ s ∈ Icc 0 g.R, 0 ≤ g.reyW s := by
    intro s hs
    obtain ⟨hi, hj⟩ := g.arcs hs
    have hb := slope_pos hi hj
    have hh := g.posH s
    have ht := sub_nonneg.mpr ((div_le_one (g.posH g.R)).2 (g.upperH hs))
    unfold reyW
    positivity
  have hp : 0 < g.reyW 0 := by
    obtain ⟨hi, hj⟩ := g.arcs (s := 0) ⟨le_rfl, g.R_pos.le⟩
    have hb := slope_pos hi hj
    have hh := g.posH 0
    have ht := sub_pos.mpr ((div_lt_one (g.posH g.R)).2 g.strictH)
    unfold reyW
    positivity
  have hr : g.reyW g.R = 0 := by
    simp [reyW, div_self (g.posH g.R).ne']
  obtain ⟨q, hq, _, hz⟩ := g.makeProfile g.reyW g.zmid g.regRey hn hp hr
    g.regMid g.mid_zero (fun s _ => g.mid_inside s)
  refine ⟨q, ?_⟩
  intro s hs
  refine ⟨?_, by rw [hz]⟩
  rw [hq s hs]
  have hsub : uIcc g.R s ⊆ Icc 0 g.R := by
    rw [uIcc_of_ge hs.2]
    exact fun _ ht => ⟨hs.1.trans ht.1, ht.2⟩
  have hd : ∀ x ∈ uIcc g.R s, HasDerivAt g.reyP (-(x * g.reyW x)) x :=
    fun x hx => g.rey_deriv (hsub hx)
  have hc : ContinuousOn (fun x => -(x * g.reyW x)) (uIcc g.R s) :=
    (continuousOn_id.mul g.regRey.ct).neg.mono hsub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [reyP]

private lemma perm_pos {bi bj H : ℝ} (hi : 0 ≤ bi) (hj : 0 ≤ bj) (hh : 0 < H) :
    0 < permeability bi bj H := by
  unfold permeability
  positivity

private lemma regPerm {bi bj : ℝ} (hi : 0 ≤ bi) (hj : 0 ≤ bj) :
    g.Regular (fun s => permeability bi bj (g.H s)) := by
  have h1 := (g.regH.pow 2).div (g.reg_const 12) (by norm_num)
  have h2 := ((g.regH.pow 2).add
    (((g.reg_const 4).mul g.regH).mul (g.reg_const (bi + bj)))).add
      (g.reg_const (12 * bi * bj))
  have h3 := (g.regH.add (g.reg_const bi)).add (g.reg_const bj)
  apply h1.mul
  apply h2.div h3
  intro s _
  have := g.posH s
  positivity

private lemma hocking_exists (X : Cutoff) {b : ℝ} (hb : 0 ≤ b) :
    ∃ q : g.Profile, q.IsHocking X b := by
  let W : ℝ → ℝ := fun s => X.chi (s / g.R) / (g.H s ^ 2 * (g.H s + 6 * b))
  have hw : g.Regular W := by
    apply (g.regCut X).div ((g.regH.pow 2).mul (g.regH.add (g.reg_const (6 * b))))
    intro s _
    have := g.posH s
    positivity
  have hn : ∀ s ∈ Icc 0 g.R, 0 ≤ W s := by
    intro s hs
    have hc := X.nonneg _ (g.scaled_mem hs)
    have hh := g.posH s
    unfold W
    positivity
  have hp : 0 < W 0 := by
    have hh := g.posH 0
    simp only [W, zero_div, X.zero]
    positivity
  have hr : W g.R = 0 := by
    simp [W, div_self g.R_pos.ne', X.one]
  obtain ⟨q, _, hd, hz⟩ := g.makeProfile W g.zmid hw hn hp hr
    g.regMid g.mid_zero (fun s _ => g.mid_inside s)
  refine ⟨q, 1, one_pos, ?_⟩
  intro s _
  rw [hd, hz]
  exact ⟨by simp [W, mul_div_assoc, neg_div], rfl⟩

private lemma vinogradova_exists (X : Cutoff) {bi bj : ℝ} (hi : 0 ≤ bi) (hj : 0 ≤ bj) :
    ∃ q : g.Profile, q.IsVinogradova X bi bj := by
  let W : ℝ → ℝ := fun s => X.chi (s / g.R) / permeability bi bj (g.H s)
  have hw : g.Regular W :=
    (g.regCut X).div (g.regPerm hi hj)
      (fun s _ => (perm_pos hi hj (g.posH s)).ne')
  have hn : ∀ s ∈ Icc 0 g.R, 0 ≤ W s := by
    intro s hs
    exact div_nonneg (X.nonneg _ (g.scaled_mem hs)) (perm_pos hi hj (g.posH s)).le
  have hp : 0 < W 0 := by
    simp only [W, zero_div, X.zero]
    exact div_pos one_pos (perm_pos hi hj (g.posH 0))
  have hr : W g.R = 0 := by
    simp [W, div_self g.R_pos.ne', X.one]
  obtain ⟨q, _, hd, hz⟩ := g.makeProfile W (g.zeff bi bj) hw hn hp hr
    (g.regEff hi hj) (g.eff_zero hi hj) (fun s _ => g.eff_inside hi hj s)
  refine ⟨q, 1, one_pos, ?_⟩
  intro s _
  rw [hd, hz]
  exact ⟨by simp [W, mul_div_assoc, neg_div], rfl⟩

/-- The three profiles exist for every gap. -/
theorem thm2_iii_profiles_exist (X : Cutoff) :
    (∃ q : g.Profile, q.IsReynolds) ∧ (∀ b, 0 ≤ b → ∃ q : g.Profile, q.IsHocking X b) ∧
    ∀ bi bj, 0 ≤ bi → 0 ≤ bj → ∃ q : g.Profile, q.IsVinogradova X bi bj := by
  exact ⟨g.reynolds_exists, fun _ hb => g.hocking_exists X hb,
    fun _ _ hi hj => g.vinogradova_exists X hi hj⟩

-- The normalized radial coordinate is 1 - h/H.
private def coord (s : ℝ) := 1 - g.h / g.H s

private def weight (s : ℝ) := g.h * s * slope g.ai g.aj s / g.H s ^ 2

private def ratio := g.h / g.H g.R

private lemma coord_cont : Continuous g.coord := by
  exact continuous_const.sub (continuous_const.div g.contH (fun s => (g.posH s).ne'))

private lemma coord_deriv {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    HasDerivAt g.coord (g.weight s) s := by
  have hp := g.posH s
  have hd := (hasDerivAt_const s (1 : ℝ)).sub
    ((hasDerivAt_const s g.h).div (g.derivH hs) hp.ne')
  convert hd using 1 <;> try rfl
  unfold weight
  ring

private lemma weight_cont : ContinuousOn g.weight (Icc 0 g.R) := by
  exact ((continuousOn_const.mul continuousOn_id).mul g.regSlope.ct).div
    (g.contH.continuousOn.pow 2) (fun s _ => pow_ne_zero _ (g.posH s).ne')

private lemma weight_nonneg {s : ℝ} (hs : s ∈ Icc 0 g.R) : 0 ≤ g.weight s := by
  obtain ⟨hi, hj⟩ := g.arcs hs
  have hb := slope_pos hi hj
  have hh := g.h_pos
  have hs0 := hs.1
  unfold weight
  positivity

private lemma coord_shape {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    g.coord s / shape g.ai g.aj s = s ^ 2 / g.H s := by
  have ha := shape_pos g.ai_pos g.aj_pos s
  have hp := g.posH s
  unfold coord
  field_simp
  nlinarith [g.expandH hs]

private def lapTerm (s B D v u : ℝ) :=
  (2 * B + s ^ 2 * D) * (1 - v) - u * B ^ 2 * (3 - 2 * v)

private def reySecond (s : ℝ) :=
  -2 * ((slope g.ai g.aj s + s ^ 2 * bend g.ai g.aj s) *
    (1 - g.H s / g.H g.R) -
    (s ^ 2 / g.H s) * slope g.ai g.aj s ^ 2 * (3 - 2 * (g.H s / g.H g.R))) /
    g.H s ^ 3

private def reyLap (s : ℝ) :=
  -2 * lapTerm s (slope g.ai g.aj s) (bend g.ai g.aj s)
    (g.H s / g.H g.R) (s ^ 2 / g.H s) / g.H s ^ 3

set_option maxHeartbeats 800000 in
private lemma rey_second_deriv {s : ℝ} (hs : s ∈ Icc 0 g.R) :
    HasDerivAt (fun t => -(t * g.reyW t)) (g.reySecond s) s := by
  have hp := g.posH s
  have hr := g.posH g.R
  have hh := g.derivH hs
  have hb := slope_deriv hs.1 (hs.2.trans_lt g.R_lt_ai) (hs.2.trans_lt g.R_lt_aj)
  have hv := (hasDerivAt_const s (1 : ℝ)).sub (hh.div_const (g.H g.R))
  have hw := ((hb.const_mul 2).mul hv).div (hh.pow 3) (pow_ne_zero _ hp.ne')
  have hd := ((hasDerivAt_id' s).mul hw).neg
  convert hd using 1 <;> try rfl
  simp [reySecond, reyW] <;> field_simp <;> ring

private lemma rey_derivatives (q : g.Profile) (hq : q.IsReynolds) :
    ∀ s ∈ Icc 0 g.R, q.dP s = -(s * g.reyW s) ∧
      q.lap s = g.reyLap s ∧ q.dzm s = s * tilt g.ai g.aj s := by
  have hd : ∀ s ∈ Icc 0 g.R, q.dP s = -(s * g.reyW s) := by
    intro s hs
    exact g.derivative_unique hs (q.hP s hs) (g.rey_deriv hs).hasDerivWithinAt
      (fun t ht => (hq t ht).1)
  intro s hs
  have hdd : q.ddP s = g.reySecond s :=
    g.derivative_unique hs (q.hdP s hs) (g.rey_second_deriv hs).hasDerivWithinAt hd
  have hdz : q.dzm s = s * tilt g.ai g.aj s :=
    g.derivative_unique hs (q.hzm s hs) (g.derivMid hs).hasDerivWithinAt
      (fun t ht => (hq t ht).2)
  refine ⟨hd s hs, ?_, hdz⟩
  by_cases he : s = 0
  · subst s
    simp [Profile.lap, hdd, reySecond, reyLap, lapTerm]
    <;> ring
  · rw [Profile.lap, if_neg he, hdd, hd s hs]
    unfold reySecond reyW reyLap lapTerm
    have hp := g.posH s
    have hr := g.posH g.R
    field_simp
    ring

private lemma vertical_integral (H p l z : ℝ) :
    (∫ x in (-(H / 2))..(H / 2),
      (2 * x ^ 2 * p ^ 2 + 2 / 3 * (-(x ^ 2 / 2 * l) + x * z * p) ^ 2)) =
      H ^ 3 / 6 * p ^ 2 * (1 + z ^ 2 / 3) + H ^ 5 / 480 * l ^ 2 := by
  let F : ℝ → ℝ := fun x =>
    (2 * p ^ 2 + 2 / 3 * (z * p) ^ 2) / 3 * x ^ 3 -
    l * z * p / 6 * x ^ 4 + l ^ 2 / 30 * x ^ 5
  let f : ℝ → ℝ := fun x =>
    2 * x ^ 2 * p ^ 2 + 2 / 3 * (-(x ^ 2 / 2 * l) + x * z * p) ^ 2
  have hd : ∀ x ∈ uIcc (-(H / 2)) (H / 2), HasDerivAt F (f x) x := by
    intro x _
    have hx := hasDerivAt_id' x
    have hd' := (((hx.pow 3).const_mul ((2 * p ^ 2 + 2 / 3 * (z * p) ^ 2) / 3)).sub
      ((hx.pow 4).const_mul (l * z * p / 6))).add ((hx.pow 5).const_mul (l ^ 2 / 30))
    convert hd' using 1 <;> simp [F, f] <;> ring
  have hc : Continuous f := by unfold f; fun_prop
  change (∫ x in (-(H / 2))..(H / 2), f x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  unfold F
  ring

-- The four entries are s, 1 - h/H, H/H(R), and H(R).
private abbrev State := ℝ × ℝ × ℝ × ℝ

private def state (s : ℝ) : State := (s, g.coord s, g.H s / g.H g.R, g.H g.R)

private def domain (S U a : ℝ) : Set State :=
  (Icc 0 S ×ˢ (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 U))) ∩
    {x : State | x.1 ^ 2 ≤ a * (x.2.2.1 * x.2.2.2)}

private lemma domain_compact (S U a : ℝ) : IsCompact (domain S U a) := by
  unfold domain
  apply IsCompact.inter_right
  · exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  · exact isClosed_le (by fun_prop) (by fun_prop)

private lemma domain_zero {S U a : ℝ} {x : State} (hx : x ∈ domain S U a)
    (hv : x.2.2.1 = 0) : x.1 = 0 := by
  have h := hx.2
  change x.1 ^ 2 ≤ a * (x.2.2.1 * x.2.2.2) at h
  rw [hv, zero_mul, mul_zero] at h
  nlinarith [sq_nonneg x.1]

private lemma state_cont : Continuous g.state := by
  exact continuous_id.prodMk (g.coord_cont.prodMk
    ((g.contH.div_const (g.H g.R)).prodMk continuous_const))

private lemma state_mem {S U a : ℝ} (ha : 0 < a) (hS : g.R ≤ S) (hU : g.H g.R ≤ U)
    (hl : ∀ s ∈ Icc 0 g.R, g.h + s ^ 2 / a ≤ g.H s) :
    MapsTo g.state (Icc 0 g.R) (domain S U a) := by
  intro s hs
  have hp := g.posH s
  have hr := g.posH g.R
  have ht : g.coord s ∈ Icc (0 : ℝ) 1 := by
    unfold coord
    constructor
    · exact sub_nonneg.mpr ((div_le_one hp).2 (g.lowerH s))
    · exact sub_le_self _ (div_nonneg g.h_pos.le hp.le)
  have hv : g.H s / g.H g.R ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp.le hr.le, (div_le_one hr).2 (g.upperH hs)⟩
  refine ⟨⟨⟨hs.1, hs.2.trans hS⟩, ht, hv, hr.le, hU⟩, ?_⟩
  change s ^ 2 ≤ a * (g.H s / g.H g.R * g.H g.R)
  rw [div_mul_cancel₀ _ hr.ne', mul_comm]
  apply (div_le_iff₀ ha).mp
  linarith [hl s hs, g.h_pos]

private def forceDensity (i j : ℝ) (x : State) :=
  2 * Real.pi / slope i j x.1 * (1 - x.2.2.1) ^ 2

private def complianceCore (μ B z v u H l : ℝ) :=
  Real.pi / (μ * B) *
    (2 / 3 * u * B ^ 2 * (1 - v) ^ 2 * (1 + z ^ 2 / 3) + H / 120 * l ^ 2)

private def complianceDensity (i j μ : ℝ) (x : State) :=
  let s := x.1
  let v := x.2.2.1
  let u := x.2.1 / shape i j s
  complianceCore μ (slope i j s) (s * tilt i j s) v u (v * x.2.2.2)
    (lapTerm s (slope i j s) (bend i j s) v u)

private def average (f : State → ℝ) :=
  ∫ s in (0 : ℝ)..g.R, g.weight s * f (g.state s)

private lemma avg_force (q : g.Profile) (hq : q.IsReynolds) :
    g.h * q.force = g.average (forceDensity g.ai g.aj) := by
  unfold Profile.force average
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le g.R_pos.le] at hs
  dsimp only
  rw [(hq s hs).1]
  obtain ⟨hi, hj⟩ := g.arcs hs
  have hb := slope_pos hi hj
  have hp := g.posH s
  have hr := g.posH g.R
  simp only [weight, forceDensity, state]
  field_simp <;> ring

set_option maxHeartbeats 800000 in
private lemma compliance_algebra (h H s B z v l μ : ℝ)
    (hH : 0 < H) (hB : 0 < B) (hμ : 0 < μ) :
    h * (1 / (2 * μ)) *
      (2 * Real.pi * s *
        (H ^ 3 / 6 * (-(s * (2 * B * (1 - v) / H ^ 3))) ^ 2 * (1 + z ^ 2 / 3) +
          H ^ 5 / 480 * (-2 * l / H ^ 3) ^ 2)) =
      h * s * B / H ^ 2 * complianceCore μ B z v (s ^ 2 / H) H l := by
  unfold complianceCore
  field_simp
  ring

private lemma avg_compliance {μ : ℝ} (hμ : 0 < μ) (q : g.Profile) (hq : q.IsReynolds) :
    g.h * q.compliance μ 0 0 = g.average (complianceDensity g.ai g.aj μ) := by
  rw [q.compliance_radial hμ le_rfl le_rfl]
  simp only [zero_div, zero_mul, add_zero]
  unfold average
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le g.R_pos.le] at hs
  have hz := (hq s hs).2
  have hl : -g.zi s - q.zm s = -(g.H s / 2) := by
    rw [hz]
    unfold zmid H
    ring
  have hu : g.zj s - q.zm s = g.H s / 2 := by
    rw [hz]
    unfold zmid H
    ring
  dsimp only
  rw [hl, hu]
  simp only [Profile.excess]
  rw [vertical_integral]
  obtain ⟨hd, hL, hm⟩ := g.rey_derivatives q hq s hs
  rw [hd, hL, hm]
  obtain ⟨hi, hj⟩ := g.arcs hs
  have hb := slope_pos hi hj
  simp only [complianceDensity, state, g.coord_shape hs,
    div_mul_cancel₀ _ (g.posH g.R).ne']
  exact compliance_algebra g.h (g.H s) s (slope g.ai g.aj s)
    (s * tilt g.ai g.aj s) (g.H s / g.H g.R)
    (lapTerm s (slope g.ai g.aj s) (bend g.ai g.aj s)
      (g.H s / g.H g.R) (s ^ 2 / g.H s)) μ (g.posH s) hb hμ

private lemma fixed_arcs {i j ρ s : ℝ} (hi : 0 < i) (hj : 0 < j) (hρ : 0 < ρ)
    (hs : s ∈ Icc 0 ((1 - ρ) * min i j)) :
    0 < arc i s ∧ 0 < arc j s := by
  have hm : 0 < min i j := lt_min hi hj
  have ht : (1 - ρ) * min i j < min i j := by nlinarith
  have h := hs.2.trans_lt ht
  exact ⟨arc_pos hs.1 (lt_of_lt_of_le h (min_le_left _ _)),
    arc_pos hs.1 (lt_of_lt_of_le h (min_le_right _ _))⟩

private lemma forceDensity_cont {i j ρ U a : ℝ} (hi : 0 < i) (hj : 0 < j) (hρ : 0 < ρ) :
    ContinuousOn (forceDensity i j) (domain ((1 - ρ) * min i j) U a) := by
  intro x hx
  obtain ⟨hi', hj'⟩ := fixed_arcs hi hj hρ hx.1.1
  have hb := slope_pos hi' hj'
  have hc : ContinuousAt (fun y : State => slope i j y.1) x :=
    (slope_cont hi' hj').comp continuousAt_fst
  apply ContinuousAt.continuousWithinAt
  unfold forceDensity
  exact (continuousAt_const.div hc hb.ne').mul (by fun_prop)

private lemma complianceDensity_cont {i j μ ρ U a : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ContinuousOn (complianceDensity i j μ) (domain ((1 - ρ) * min i j) U a) := by
  intro x hx
  obtain ⟨hi', hj'⟩ := fixed_arcs hi hj hρ hx.1.1
  have hb := slope_pos hi' hj'
  have ha := shape_pos hi hj x.1
  have cb : ContinuousAt (fun y : State => slope i j y.1) x :=
    (slope_cont hi' hj').comp continuousAt_fst
  have cd : ContinuousAt (fun y : State => bend i j y.1) x :=
    (bend_cont hi' hj').comp continuousAt_fst
  have cz : ContinuousAt (fun y : State => tilt i j y.1) x :=
    (tilt_cont hi' hj').comp continuousAt_fst
  have ca : ContinuousAt (fun y : State => shape i j y.1) x :=
    (shape_cont hi hj).continuousAt.comp continuousAt_fst
  have cu : ContinuousAt (fun y : State => y.2.1 / shape i j y.1) x :=
    (by fun_prop : ContinuousAt (fun y : State => y.2.1) x).div ca ha.ne'
  have cp : ContinuousAt (fun y : State => Real.pi / (μ * slope i j y.1)) x :=
    continuousAt_const.div (continuousAt_const.mul cb) (mul_pos hμ hb).ne'
  apply ContinuousAt.continuousWithinAt
  unfold complianceDensity complianceCore lapTerm
  dsimp only
  fun_prop (disch := positivity)

private lemma zero_geometry {i j : ℝ} (hi : 0 < i) (hj : 0 < j) :
    slope i j 0 = 2 / harmonic i j ∧ shape i j 0 = 1 / harmonic i j := by
  simp only [slope, shape, arc, harmonic, zero_pow (by decide : 2 ≠ 0),
    sub_zero, Real.sqrt_sq hi.le, Real.sqrt_sq hj.le]
  constructor <;> field_simp <;> ring

private lemma forceDensity_zero {i j S U a : ℝ} (hi : 0 < i) (hj : 0 < j)
    {x : State} (hx : x ∈ domain S U a) (hv : x.2.2.1 = 0) :
    forceDensity i j x = Real.pi * harmonic i j + 0 * x.2.1 := by
  have hs := domain_zero hx hv
  have ha : 0 < harmonic i j := by unfold harmonic; positivity
  unfold forceDensity
  rw [hs, hv, (zero_geometry hi hj).1]
  field_simp
  ring

private lemma complianceDensity_zero {i j μ S U a : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hμ : 0 < μ)
    {x : State} (hx : x ∈ domain S U a) (hv : x.2.2.1 = 0) :
    complianceDensity i j μ x = 0 + (4 * Real.pi / (3 * μ)) * x.2.1 := by
  have hs := domain_zero hx hv
  have ha : 0 < harmonic i j := by unfold harmonic; positivity
  simp only [complianceDensity, complianceCore, hs, hv, (zero_geometry hi hj).1,
    (zero_geometry hi hj).2, zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0),
    add_zero, zero_add, sub_zero, one_pow, mul_one]
  field_simp
  ring

-- Compactness controls the error away from H/H(R) = 0.
private lemma compact_error {K : Set State} (hK : IsCompact K) {f : State → ℝ}
    (hf : ContinuousOn f K) (hz : ∀ x ∈ K, x.2.2.1 = 0 → f x = 0)
    {e : ℝ} (he : 0 < e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, |f x| ≤ e + L * x.2.2.1 ^ 2 := by
  let p : State → ℝ × ℝ := fun x => (x.2.2.1 ^ 2, |f x|)
  let T := p '' K ∩ {y : ℝ × ℝ | e ≤ y.2}
  have cp : ContinuousOn p K :=
    (by fun_prop : ContinuousOn (fun x : State => x.2.2.1 ^ 2) K).prodMk hf.abs
  have hT : IsCompact T :=
    (hK.image_of_continuousOn cp).inter_right (isClosed_le continuous_const continuous_snd)
  have ht : ∀ y ∈ T, 0 < y.1 := by
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    change e ≤ |f x| at hy
    change 0 < x.2.2.1 ^ 2
    apply sq_pos_of_ne_zero
    intro hzero
    rw [hz x hx hzero, abs_zero] at hy
    exact he.not_ge hy
  by_cases hne : T.Nonempty
  · have hc : ContinuousOn (fun y : ℝ × ℝ => y.2 / y.1) T :=
      continuous_snd.continuousOn.div continuous_fst.continuousOn
        (fun y hy => (ht y hy).ne')
    obtain ⟨y, hy, hmax⟩ := hT.exists_isMaxOn hne hc
    refine ⟨max 0 (y.2 / y.1), le_max_left _ _, ?_⟩
    intro x hx
    by_cases hx' : e ≤ |f x|
    · have hp : p x ∈ T := ⟨⟨x, hx, rfl⟩, hx'⟩
      have hb : (p x).2 / (p x).1 ≤ max 0 (y.2 / y.1) :=
        le_trans (hmax hp) (le_max_right _ _)
      have hh := (div_le_iff₀ (ht _ hp)).mp hb
      change |f x| ≤ max 0 (y.2 / y.1) * x.2.2.1 ^ 2 at hh
      linarith
    · have hl : 0 ≤ max 0 (y.2 / y.1) * x.2.2.1 ^ 2 :=
        mul_nonneg (le_max_left _ _) (sq_nonneg _)
      linarith
  · refine ⟨0, le_rfl, ?_⟩
    intro x hx
    have hh : ¬e ≤ |f x| := fun h => hne ⟨p x, ⟨x, hx, rfl⟩, h⟩
    simpa using (lt_of_not_ge hh).le

private def envelope (c d k s : ℝ) :=
  g.weight s * (c + d * g.coord s + k * (g.H s / g.H g.R) ^ 2)

private def total (c d k r : ℝ) :=
  c * (1 - r) + d / 2 * (1 - r) ^ 2 + k * (r - r ^ 2)

private lemma envelope_cont (c d k : ℝ) :
    ContinuousOn (g.envelope c d k) (Icc 0 g.R) := by
  have hw := g.weight_cont
  have ht := g.coord_cont
  have hh := g.contH
  unfold envelope
  fun_prop

private lemma envelope_integral (c d k : ℝ) :
    (∫ s in (0 : ℝ)..g.R, g.envelope c d k s) = total c d k g.ratio := by
  let F : ℝ → ℝ := fun s => c * g.coord s + d / 2 * g.coord s ^ 2 +
    k * g.h / g.H g.R ^ 2 * g.H s
  have hr := g.posH g.R
  have hd : ∀ s ∈ uIcc 0 g.R, HasDerivAt F (g.envelope c d k s) s := by
    intro s hs
    rw [uIcc_of_le g.R_pos.le] at hs
    have hp := g.posH s
    have ht := g.coord_deriv hs
    have hd' := ((ht.const_mul c).add ((ht.pow 2).const_mul (d / 2))).add
      ((g.derivH hs).const_mul (k * g.h / g.H g.R ^ 2))
    convert hd' using 1 <;> simp [F, envelope, weight] <;> field_simp <;> ring
  have hc : ContinuousOn (g.envelope c d k) (uIcc 0 g.R) := by
    rw [uIcc_of_le g.R_pos.le]
    exact g.envelope_cont c d k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have hh := g.h_pos
  simp only [F, coord, g.zeroH, div_self hh.ne', total, ratio]
  field_simp
  ring

private lemma integral_comparison {S U a c d e L : ℝ} (ha : 0 < a)
    (f : State → ℝ) (hf : ContinuousOn f (domain S U a))
    (herr : ∀ x ∈ domain S U a, |f x - (c + d * x.2.1)| ≤ e + L * x.2.2.1 ^ 2)
    (hS : g.R ≤ S) (hU : g.H g.R ≤ U)
    (hl : ∀ s ∈ Icc 0 g.R, g.h + s ^ 2 / a ≤ g.H s) :
    total (c - e) d (-L) g.ratio ≤ g.average f ∧
      g.average f ≤ total (c + e) d L g.ratio := by
  have hm := g.state_mem ha hS hU hl
  have hc : ContinuousOn (fun s => g.weight s * f (g.state s)) (Icc 0 g.R) :=
    g.weight_cont.mul (hf.comp g.state_cont.continuousOn hm)
  have hi : IntervalIntegrable (fun s => g.weight s * f (g.state s)) volume 0 g.R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.R_pos.le]
    exact hc
  have he : ∀ b k, IntervalIntegrable (g.envelope b d k) volume 0 g.R := by
    intro b k
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.R_pos.le]
    exact g.envelope_cont b d k
  have hb : ∀ s ∈ Icc 0 g.R,
      g.envelope (c - e) d (-L) s ≤ g.weight s * f (g.state s) ∧
      g.weight s * f (g.state s) ≤ g.envelope (c + e) d L s := by
    intro s hs
    have h := abs_le.mp (herr _ (hm hs))
    change -(e + L * (g.H s / g.H g.R) ^ 2) ≤ f (g.state s) - (c + d * g.coord s) ∧
      f (g.state s) - (c + d * g.coord s) ≤ e + L * (g.H s / g.H g.R) ^ 2 at h
    constructor
    · apply mul_le_mul_of_nonneg_left _ (g.weight_nonneg hs)
      linarith
    · apply mul_le_mul_of_nonneg_left _ (g.weight_nonneg hs)
      linarith
  rw [← g.envelope_integral (c - e) d (-L), ← g.envelope_integral (c + e) d L]
  unfold average
  constructor
  · exact intervalIntegral.integral_mono_on g.R_pos.le (he _ _) hi
      (fun s hs => (hb s hs).1)
  · exact intervalIntegral.integral_mono_on g.R_pos.le hi (he _ _)
      (fun s hs => (hb s hs).2)

private lemma radial_limit {S U a c d : ℝ} (ha : 0 < a) (f : State → ℝ)
    (hf : ContinuousOn f (domain S U a))
    (hz : ∀ x ∈ domain S U a, x.2.2.1 = 0 → f x = c + d * x.2.1) :
    ∀ ε > 0, ∃ η > 0, ∀ g : Gap, g.R ≤ S → g.H g.R ≤ U →
      (∀ s ∈ Icc 0 g.R, g.h + s ^ 2 / a ≤ g.H s) → g.ratio < η →
        |g.average f - (c + d / 2)| < ε := by
  intro ε hε
  have hc : ContinuousOn (fun x : State => f x - (c + d * x.2.1)) (domain S U a) :=
    hf.sub (by fun_prop)
  have hzero : ∀ x ∈ domain S U a, x.2.2.1 = 0 → f x - (c + d * x.2.1) = 0 := by
    intro x hx hv
    rw [hz x hx hv, sub_self]
  obtain ⟨L, _, herr⟩ := compact_error (domain_compact S U a) hc hzero (half_pos hε)
  have hlo : ContinuousAt (total (c - ε / 2) d (-L)) 0 := by
    unfold total
    fun_prop
  have hhi : ContinuousAt (total (c + ε / 2) d L) 0 := by
    unfold total
    fun_prop
  have hl0 : c + d / 2 - ε < total (c - ε / 2) d (-L) 0 := by
    simp [total]
    <;> linarith
  have hu0 : total (c + ε / 2) d L 0 < c + d / 2 + ε := by
    simp [total]
    <;> linarith
  have hnear : ∀ᶠ r : ℝ in 𝓝 0,
      c + d / 2 - ε < total (c - ε / 2) d (-L) r ∧
      total (c + ε / 2) d L r < c + d / 2 + ε :=
    (hlo.eventually (Ioi_mem_nhds hl0)).and (hhi.eventually (Iio_mem_nhds hu0))
  obtain ⟨η, hη, hn⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨η, hη, ?_⟩
  intro g hS hU hl hr
  have hp : 0 < g.ratio := div_pos g.h_pos (g.posH _)
  have hdist : dist g.ratio 0 < η := by
    simpa [Real.dist_eq, abs_of_pos hp] using hr
  have hbounds := hn hdist
  have hcomp := g.integral_comparison ha f hf herr hS hU hl
  exact abs_lt.mpr ⟨by linarith [hcomp.1, hbounds.1],
    by linarith [hcomp.2, hbounds.2]⟩

private lemma small_ratio {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hl : g.h + g.R ^ 2 / a ≤ g.H g.R)
    (hR : (1 + 1 / η) * Real.sqrt (a * g.h) ≤ g.R) :
    g.ratio < η := by
  let M := 1 + 1 / η
  have hh := g.h_pos
  have hm : 1 < M := by
    unfold M
    exact lt_add_of_pos_right _ (by positivity)
  have hm0 : 0 < M := by linarith
  have he : η * M = η + 1 := by
    unfold M
    field_simp
  have he' : 1 < η * M ^ 2 := by
    have h1 : 1 < η * M := by linarith
    nlinarith [mul_lt_mul_of_pos_left hm (show 0 < η * M by positivity)]
  have hs : (M * Real.sqrt (a * g.h)) ^ 2 ≤ g.R ^ 2 :=
    pow_le_pow_left₀ (by positivity) hR 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  have hb : M ^ 2 * g.h ≤ g.R ^ 2 / a := by
    apply (le_div_iff₀ ha).2
    nlinarith
  have hb' : M ^ 2 * g.h ≤ g.H g.R := by linarith
  unfold ratio
  apply (div_lt_iff₀ (g.posH _)).2
  calc
    g.h < η * M ^ 2 * g.h := by nlinarith [mul_lt_mul_of_pos_right he' hh]
    _ = η * (M ^ 2 * g.h) := by ring
    _ ≤ η * g.H g.R := mul_le_mul_of_nonneg_left hb' hη.le

private lemma normalized_resistance {μ a : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    ∀ ε > 0, ∃ e > 0, ∀ F C h : ℝ, 0 < h →
      |h * F - (Real.pi * a + 0 / 2)| < e →
      |h * C - (0 + (4 * Real.pi / (3 * μ)) / 2)| < e →
      |h * (F ^ 2 / C) / (3 * Real.pi / 2 * μ * a ^ 2) - 1| ≤ ε := by
  let x : ℝ × ℝ := (Real.pi * a + 0 / 2, 0 + (4 * Real.pi / (3 * μ)) / 2)
  let D := 3 * Real.pi / 2 * μ * a ^ 2
  let f : ℝ × ℝ → ℝ := fun y => y.1 ^ 2 / y.2 / D
  have hc : 0 < x.2 := by
    dsimp [x]
    positivity
  have hd : 0 < D := by unfold D; positivity
  have hf : ContinuousAt f x := by
    exact ((continuousAt_fst.pow 2).div continuousAt_snd hc.ne').div_const D
  have hfx : f x = 1 := by
    dsimp [f, x, D]
    have hp := Real.pi_pos
    field_simp
    ring
  intro ε hε
  obtain ⟨e, he, he'⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine ⟨e, he, ?_⟩
  intro F C h hh hF hC
  have hdist : dist (h * F, h * C) x < e := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq, x] using hF, by simpa [Real.dist_eq, x] using hC⟩
  have hn := he' hdist
  rw [Real.dist_eq, hfx] at hn
  have heq : f (h * F, h * C) = h * (F ^ 2 / C) / D := by
    dsimp only [f]
    by_cases hC0 : C = 0
    · simp [hC0]
    · field_simp
  rw [heq] at hn
  exact hn.le

end Gap

/-- Eq. (2.14), no slip: `h R_lb → (3π/2) μ a_hm²`, Reynolds' law, if `R / √(a_hm h) → ∞` and `R` keeps
a fixed margin from the smaller radius. -/
theorem thm2_iii_reynolds {ai aj μ rho : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (h0 : 0 < rho)
    (h1 : rho < 1) : ∀ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj →
      g.h ≤ δ → M * Real.sqrt (g.ahm * g.h) ≤ g.R → g.R ≤ (1 - rho) * min ai aj → q.IsReynolds →
      |g.h * q.resistance μ 0 0 / (3 * Real.pi / 2 * μ * g.ahm ^ 2) - 1| ≤ ε := by
  intro ε hε
  let a := Gap.harmonic ai aj
  let S := (1 - rho) * min ai aj
  let U := 1 + ai + aj
  have ha : 0 < a := by unfold a Gap.harmonic; positivity
  obtain ⟨e, he, hclose⟩ := Gap.normalized_resistance ha hμ ε hε
  have hFc : ContinuousOn (Gap.forceDensity ai aj) (Gap.domain S U a) :=
    Gap.forceDensity_cont hai haj h0
  have hCc : ContinuousOn (Gap.complianceDensity ai aj μ) (Gap.domain S U a) :=
    Gap.complianceDensity_cont hai haj hμ h0
  obtain ⟨ηF, hηF, hF⟩ :=
    Gap.radial_limit (c := Real.pi * a) (d := 0) ha (Gap.forceDensity ai aj) hFc
      (fun _ hx hv => Gap.forceDensity_zero hai haj hx hv) e he
  obtain ⟨ηC, hηC, hC⟩ :=
    Gap.radial_limit (c := 0) (d := 4 * Real.pi / (3 * μ)) ha
      (Gap.complianceDensity ai aj μ) hCc
      (fun _ hx hv => Gap.complianceDensity_zero hai haj hμ hx hv) e he
  let η := min ηF ηC
  have hη : 0 < η := lt_min hηF hηC
  refine ⟨1, one_pos, 1 + 1 / η, ?_⟩
  intro g q hi hj hh hR hS hq
  have hag : g.ahm = a := by
    simp [Gap.ahm, a, Gap.harmonic, hi, hj]
  have hU : g.H g.R ≤ U := by
    unfold Gap.H Gap.zi Gap.zj U
    rw [hi, hj]
    linarith [Real.sqrt_nonneg (ai ^ 2 - g.R ^ 2),
      Real.sqrt_nonneg (aj ^ 2 - g.R ^ 2)]
  obtain ⟨_, _, hb⟩ := Gap.H_bounds hai haj h0 h1
  have hl : ∀ s ∈ Icc 0 g.R, g.h + s ^ 2 / a ≤ g.H s := by
    intro s hs
    rw [← hag]
    exact (hb g hi hj s hs.1 (hs.2.trans hS)).1
  rw [hag] at hR
  have hr := g.small_ratio ha hη (hl g.R ⟨g.R_pos.le, le_rfl⟩) hR
  have hf := hF g hS hU hl (hr.trans_le (min_le_left _ _))
  have hc := hC g hS hU hl (hr.trans_le (min_le_right _ _))
  have ef := g.avg_force q hq
  have ec := g.avg_compliance hμ q hq
  rw [hi, hj] at ef ec
  rw [← ef] at hf
  rw [← ec] at hc
  rw [hag]
  exact hclose q.force (q.compliance μ 0 0) g.h g.h_pos hf hc

end SuspensionViscosity
