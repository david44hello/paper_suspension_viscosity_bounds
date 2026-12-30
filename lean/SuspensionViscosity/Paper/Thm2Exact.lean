-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Thm2Reynolds
public import SuspensionViscosity.Paper.Thm2Hocking
public import SuspensionViscosity.Paper.Thm2LensForce
public import SuspensionViscosity.Proofs.GapGreen
/-!
# Theorem 2 (iii): the exact resistance of two spheres with fixed slip
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
private theorem small_log {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (C : ℝ) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ →
      0 < Real.log (a / h) ∧ C ≤ ε * Real.log (a / h) := by
  let L := max 1 (C / ε)
  refine ⟨a / Real.exp L, by positivity, ?_⟩
  intro h hh hd
  have hl : L ≤ Real.log (a / h) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity : 0 < a / h)]
    apply (le_div_iff₀ hh).2
    simpa [mul_comm] using (le_div_iff₀ (Real.exp_pos L)).1 hd
  have hL : 1 ≤ L := le_max_left _ _
  have hc : C / ε ≤ L := le_max_right _ _
  refine ⟨by linarith, ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).1 (hc.trans hl)
private theorem fixed_log_error {ai aj μ rho b R0 a : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (h0 : 0 < rho) (h1 : rho < 1)
    (hb : 0 < b) (hR0 : 0 < R0) (ha : 0 < a) (haeq : 2 * ai * aj / (ai + aj) = a)
    (X : Cutoff) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj →
      g.h ≤ δ → R0 ≤ g.R → g.R ≤ (1 - rho) * min ai aj → q.IsHocking X b →
      |q.resistance μ b b - Real.pi * μ * a ^ 2 / (2 * b) * Real.log (a / g.h)| ≤ C := by
  obtain ⟨δ, hd, C, hC⟩ := thm2_iii_fixed_slip hai haj hμ h0 h1 hb hR0 X
  let A := Real.pi * μ * a ^ 2 / (2 * b)
  refine ⟨δ, hd, C + |A * (Real.log (6 * b) - Real.log a)|, ?_⟩
  intro g q hi hj hh hr hr' hq
  have h := hC g q hi hj hh hr hr' hq
  have hag : g.ahm = a := by rw [Gap.ahm, hi, hj, haeq]
  rw [hag] at h
  have hl : Real.log (6 * b / g.h) =
      Real.log (a / g.h) + (Real.log (6 * b) - Real.log a) := by
    rw [Real.log_div (by positivity) g.h_pos.ne', Real.log_div ha.ne' g.h_pos.ne']
    ring
  change |q.resistance μ b b - A * Real.log (a / g.h)| ≤ _
  calc
    _ = |(q.resistance μ b b - A * Real.log (6 * b / g.h)) +
        A * (Real.log (6 * b) - Real.log a)| := by
          rw [hl]
          congr 1
          ring
    _ ≤ |q.resistance μ b b - A * Real.log (6 * b / g.h)| +
        |A * (Real.log (6 * b) - Real.log a)| := abs_add_le _ _
    _ ≤ _ := add_le_add_left h _
namespace Gap
variable (g : Gap)
private theorem width_pos (s : ℝ) : 0 < g.H s := by
  have hi := Real.sqrt_le_sqrt (sub_le_self (g.ai ^ 2) (sq_nonneg s))
  have hj := Real.sqrt_le_sqrt (sub_le_self (g.aj ^ 2) (sq_nonneg s))
  rw [Real.sqrt_sq g.ai_pos.le] at hi
  rw [Real.sqrt_sq g.aj_pos.le] at hj
  unfold H zi zj
  linarith [g.h_pos]
private theorem width_cont : Continuous g.H := by
  unfold H zi zj
  fun_prop
private theorem lens_sub_exterior : g.lens ⊆ g.exterior := by
  intro x hx
  rcases hx with ⟨_, hi, hj⟩
  have hp : ⟪g.rad x, g.n⟫ = 0 := by
    rw [rad, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, g.n_unit]
    unfold z
    ring
  have hs (t : ℝ) :
      ‖x - (g.p + t • g.n)‖ ^ 2 = g.r x ^ 2 + (g.z x - t) ^ 2 := by
    rw [show x - (g.p + t • g.n) = g.rad x + (g.z x - t) • g.n by
      unfold rad
      module]
    rw [norm_add_sq_real, real_inner_smul_right, hp, norm_smul, Real.norm_eq_abs,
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
  change x ∉ Metric.closedBall g.ci g.ai ∪ Metric.closedBall g.cj g.aj
  rintro (hc | hc)
  · rw [ci, sub_eq_add_neg, ← neg_smul] at hc
    have h := hb _ _ hc
    unfold zi at hi
    linarith [le_abs_self (g.z x - -(g.h / 2 + g.ai))]
  · rw [cj] at hc
    have h := hb _ _ hc
    unfold zj at hj
    linarith [neg_le_abs (g.z x - (g.h / 2 + g.aj))]
private theorem lens_bound :
    g.lens ⊆ Metric.closedBall g.p (g.R + (g.h / 2 + g.ai + g.aj)) := by
  intro x hx
  rcases hx with ⟨hr, hi, hj⟩
  have hz : |g.z x| ≤ g.h / 2 + g.ai + g.aj := by
    rw [abs_le]
    unfold zi at hi
    unfold zj at hj
    constructor
    · linarith [g.aj_pos, Real.sqrt_nonneg (g.ai ^ 2 - g.r x ^ 2)]
    · linarith [g.ai_pos, Real.sqrt_nonneg (g.aj ^ 2 - g.r x ^ 2)]
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖x - g.p‖ = ‖g.rad x + g.z x • g.n‖ := by rw [rad, sub_add_cancel]
    _ ≤ ‖g.rad x‖ + ‖g.z x • g.n‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, g.n_unit, mul_one]
      exact add_le_add hr.le hz
private theorem width_integrable :
    IntegrableOn (fun x => (g.H (g.r x))⁻¹ ^ 2) g.lens volume := by
  have hr : Continuous g.r := by
    unfold r rad z
    fun_prop
  have hc : Continuous (fun x => (g.H (g.r x))⁻¹ ^ 2) :=
    ((g.width_cont.comp hr).inv₀ (fun x => (g.width_pos (g.r x)).ne')).pow 2
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_closedBall g.p (g.R + (g.h / 2 + g.ai + g.aj)))).mono_set g.lens_bound
private theorem width_integral :
    (∫ x in g.lens, (g.H (g.r x))⁻¹ ^ 2) =
      2 * Real.pi * ∫ s in (0 : ℝ)..g.R, s / g.H s := by
  rw [g.lens_integral_radial (fun s _ => (g.H s)⁻¹ ^ 2) g.width_integrable,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show g.zj s - -g.zi s = g.H s by unfold H; ring]
  have hn := (g.width_pos s).ne'
  field_simp
  <;> ring
private theorem frob_nonneg (A : M3) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)
private theorem dissipation_integrable {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) (μ : ℝ) :
    Integrable (fun x => 2 * μ * frob (symPart (G x)) (symPart (G x)))
      (volume.restrict g.exterior) := by
  have hs (i j : Fin 3) :
      MemLp (fun x => symPart (G x) i j) 2 (volume.restrict g.exterior) := by
    change MemLp (fun x => (1 / 2 : ℝ) * (G x i j + G x j i)) 2 _
    exact ((hu.l2_G i j).add (hu.l2_G j i)).const_mul (1 / 2 : ℝ)
  apply Integrable.const_mul
  unfold frob
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (hs i j).integrable_mul (hs i j)
private theorem dissip_nonneg {μ : ℝ} (hμ : 0 < μ) (S : Set E3) (G : E3 → M3) :
    0 ≤ dissip μ S G := by
  unfold dissip
  exact integral_nonneg fun x => mul_nonneg (by positivity) (frob_nonneg _)
private theorem lens_dissip_le {μ : ℝ} (hμ : 0 < μ) {u : E3 → E3} {G : E3 → M3}
    {tri trj : E3 → E3} (hu : g.IsSqueezeFlow u G tri trj) :
    dissip μ g.lens G ≤ dissip μ g.exterior G := by
  unfold dissip
  apply setIntegral_mono_set (g.dissipation_integrable hu μ)
  · exact ae_of_all _ fun x => mul_nonneg (by positivity) (frob_nonneg _)
  · exact Eventually.of_forall fun _ hx => g.lens_sub_exterior hx
private def hoopVector (x : E3) : E3 :=
  let w := cross3 g.n (g.rad x)
  (Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))⁻¹ • w
private theorem hoopVector_sq (x : E3) :
    g.hoopVector x 0 ^ 2 + g.hoopVector x 1 ^ 2 + g.hoopVector x 2 ^ 2 ≤ 1 := by
  let w := cross3 g.n (g.rad x)
  let t := w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2
  have ht : 0 ≤ t := by unfold t; positivity
  change ((Real.sqrt t)⁻¹ * w 0) ^ 2 + ((Real.sqrt t)⁻¹ * w 1) ^ 2 +
    ((Real.sqrt t)⁻¹ * w 2) ^ 2 ≤ 1
  rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, inv_pow, Real.sq_sqrt ht]
  change t⁻¹ * t ≤ 1
  by_cases h : t = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]
set_option maxHeartbeats 800000 in
private theorem hoop_matrix (A : M3) (v : E3) (w : ℝ) (hA : A.trace = 0)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1) :
    3 * w * quad A v - 3 / 4 * w ^ 2 ≤ 2 * frob A A := by
  let t := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  let B := A - (3 * w / 4) • (outer v v - (1 / 3 : ℝ) • (1 : M3))
  have hid : 2 * frob B B =
      2 * frob A A - 3 * w * quad A v + w * A.trace +
        9 / 8 * w ^ 2 * (t ^ 2 - 2 / 3 * t + 1 / 3) := by
    simp [B, t, frob, quad, outer, Matrix.trace, Matrix.one_apply, Fin.sum_univ_succ]
    <;> ring
  have ht : 0 ≤ t := by unfold t; positivity
  change t ≤ 1 at hv
  have he : t ^ 2 - 2 / 3 * t + 1 / 3 ≤ 2 / 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ t + 1 / 3 by linarith)]
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 9 / 8 * w ^ 2 by positivity)
  rw [hA, mul_zero] at hid
  nlinarith only [hid, he', frob_nonneg B]
private theorem radial_cont : Continuous g.r := by
  unfold r rad z
  fun_prop
private theorem coord_inner (v w : E3) :
    ⟪v, w⟫ = ∑ i, v i * w i := by
  exact Network.inner_coordinates v w
private theorem rad_perp (x : E3) : ⟪g.rad x, g.n⟫ = 0 := by
  rw [rad, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, g.n_unit]
  unfold z
  ring
private theorem turn_perp (x : E3) :
    ⟪g.turn x, g.rad x⟫ = 0 ∧ ⟪g.turn x, g.n⟫ = 0 := by
  constructor <;> rw [coord_inner] <;>
    simp [turn, cross3, Fin.sum_univ_succ] <;> ring
private theorem turn_sq (x : E3) :
    g.turn x 0 ^ 2 + g.turn x 1 ^ 2 + g.turn x 2 ^ 2 = g.r x ^ 2 := by
  have h :
      g.turn x 0 ^ 2 + g.turn x 1 ^ 2 + g.turn x 2 ^ 2 =
        ‖g.n‖ ^ 2 * ‖g.rad x‖ ^ 2 - ⟪g.rad x, g.n⟫ ^ 2 := by
    rw [coord_inner]
    simp [turn, cross3, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    ring
  rw [h, g.rad_perp x, g.n_unit]
  unfold r
  ring
private theorem turn_zero (x : E3) (hx : g.r x = 0) : g.turn x = 0 := by
  have hr : g.rad x = 0 := norm_eq_zero.mp hx
  unfold turn
  rw [hr]
  ext i
  fin_cases i <;> simp [cross3]
private theorem hoop_zero (x : E3) (hx : g.r x = 0) : g.hoopVector x = 0 := by
  change (Real.sqrt (g.turn x 0 ^ 2 + g.turn x 1 ^ 2 + g.turn x 2 ^ 2))⁻¹ •
    g.turn x = 0
  rw [g.turn_zero x hx, smul_zero]
private theorem turn_quad (x : E3) (A : M3) :
    quad A (g.turn x) = g.r x ^ 2 * quad A (g.hoopVector x) := by
  have he : g.turn x = g.r x • g.hoopVector x := by
    by_cases hx : g.r x = 0
    · rw [hx, zero_smul, g.turn_zero x hx]
    · change g.turn x = g.r x •
        ((Real.sqrt (g.turn x 0 ^ 2 + g.turn x 1 ^ 2 + g.turn x 2 ^ 2))⁻¹ • g.turn x)
      rw [g.turn_sq, Real.sqrt_sq (show 0 ≤ g.r x from norm_nonneg _), smul_inv_smul₀ hx]
  rw [he]
  simp [quad, Fin.sum_univ_succ]
  ring
private def traction (T : E3 → M3) (c : E3) (a : ℝ) (x : E3) : E3 :=
  mulV (T x) (a⁻¹ • (x - c))
private def wallTraction (T : E3 → M3) (c : E3) (a : ℝ) (x : E3) : E3 :=
  let nu := a⁻¹ • (x - c)
  traction T c a x - ⟪traction T c a x, nu⟫ • nu
private theorem cap_traction (c : E3) {a : ℝ} (ha : 0 < a) (D : Set E3) (S : E3 → M3) (v : E3 → E3) :
    sphereInt c a (D.indicator fun x => ⟪traction S c a x, v (a⁻¹ • (x - c))⟫) =
      Network.surfaceWork a (Network.capLoad c a D S) (fun ν => v ν) := by
  unfold sphereInt Network.surfaceWork
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun ν => ?_
  by_cases h : c + a • (ν : E3) ∈ D
  · have h' : Network.spherePoint c a ν ∈ D := h
    simp only [indicator_of_mem h, Network.capLoad, indicator_of_mem h', traction, add_sub_cancel_left,
      inv_smul_smul₀ ha.ne', Network.spherePoint]
  · have h' : Network.spherePoint c a ν ∉ D := h
    simp only [indicator_of_notMem h, Network.capLoad, indicator_of_notMem h', Network.mulV_zero_matrix,
      inner_zero_left]
private theorem cap_wall (c : E3) {a : ℝ} (ha : 0 < a) (D : Set E3) (S : E3 → M3) (v : E3 → E3)
    (hv : ∀ᵐ (nu : Metric.sphere (0 : E3) 1) ∂((volume : Measure E3).toSphere), ⟪v (nu : E3), (nu : E3)⟫ = 0) :
    sphereInt c a (D.indicator fun x => ⟪wallTraction S c a x, v (a⁻¹ • (x - c))⟫) =
      Network.surfaceWork a (Network.capLoad c a D S) (fun ν => v ν) := by
  rw [← cap_traction c ha D S v]
  unfold sphereInt
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with ν hν
  by_cases h : c + a • (ν : E3) ∈ D
  · simp only [indicator_of_mem h, wallTraction, add_sub_cancel_left, inv_smul_smul₀ ha.ne']
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (v (ν : E3)) (ν : E3), hν, mul_zero, sub_zero]
  · simp only [indicator_of_notMem h]
-- Green's formula for a radially equilibrated tensor with zero side traction.
private theorem column_green {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj)
    (T : E3 → M3) (P K D L m dm : ℝ → ℝ)
    (he : T = g.columnTensor P K D L m dm)
    (hP : ContinuousOn P (Icc 0 g.R)) (hK : Continuous K)
    (hD : ContinuousOn D (Icc 0 g.R)) (hL : ContinuousOn L (Icc 0 g.R))
    (hm : ContinuousOn m (Icc 0 g.R)) (hdm : ContinuousOn dm (Icc 0 g.R))
    (hp : ∀ s ∈ Ioo 0 g.R, HasDerivAt P (s * (K s - D s)) s)
    (hd : ∀ s ∈ Ioo 0 g.R, HasDerivAt D ((L s - 2 * D s) / s) s)
    (hz : ∀ s ∈ Ioo 0 g.R, HasDerivAt m (dm s) s)
    (hpR : P g.R = 0) (hdR : D g.R = 0) (hL0 : L 0 = 2 * D 0) :
    sphereInt g.cj g.aj (g.capj.indicator fun x => ⟪traction T g.cj g.aj x, g.n⟫) =
      (∫ x in g.lens, frob (devPart (T x)) (symPart (G x))) +
        (sphereInt g.ci g.ai (g.capi.indicator fun x =>
          ⟪wallTraction T g.ci g.ai x, tri (g.ai⁻¹ • (x - g.ci))⟫) +
         sphereInt g.cj g.aj (g.capj.indicator fun x =>
          ⟪wallTraction T g.cj g.aj x, trj (g.aj⁻¹ • (x - g.cj)) + g.n⟫)) := by
  have hf : g.OuterField u G tri trj := ⟨hu.l2_u, hu.l2_G, hu.l2_tri, hu.l2_trj, hu.green⟩
  obtain ⟨h1, -, hj, -⟩ := hf.column_green hP hK hD hL hm hdm hp hd hz hpR hdR hL0
  rw [← he] at h1 hj
  have hsym (x : E3) : (T x)ᵀ = T x := by
    rw [he]
    ext i j
    by_cases hij : i = j
    · rw [hij]; rfl
    · simp only [columnTensor, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        outer, Matrix.of_apply, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
      ring
  have hvol : (∫ x in g.lens, frob (devPart (T x)) (symPart (G x))) = ∫ x in g.lens, frob (T x) (G x) := by
    apply integral_congr_ae
    have hle : volume.restrict g.lens ≤ volume.restrict g.exterior :=
      Measure.restrict_mono g.lens_sub_exterior le_rfl
    filter_upwards [ae_mono hle hu.div] with x hx
    have hid : frob (devPart (T x)) (symPart (G x)) =
        frob (T x) (symPart (G x)) - (T x).trace / 3 * (G x).trace := by
      simp [frob, devPart, symPart, Matrix.trace, Matrix.one_apply, Fin.sum_univ_succ]
      ring
    rw [hid, hx, mul_zero, sub_zero, Network.frob_sym_right _ _ (hsym x)]
  have htj (k : Fin 3) := (hu.l2_trj k).integrable (by norm_num)
  have hadd : Network.surfaceWork g.aj (Network.capLoad g.cj g.aj g.capj T) (fun ν => trj ν + g.n) =
      Network.surfaceWork g.aj (Network.capLoad g.cj g.aj g.capj T) (fun ν => trj ν) +
        Network.surfaceWork g.aj (Network.capLoad g.cj g.aj g.capj T) (fun _ => g.n) := by
    unfold Network.surfaceWork
    simp only [inner_add_right]
    rw [integral_add (hj _ htj) (hj (fun _ => g.n) fun k => integrable_const _), mul_add]
  rw [cap_traction g.cj g.aj_pos g.capj T (fun _ => g.n), hvol, cap_wall g.ci g.ai_pos g.capi T tri hu.imperm_i,
    cap_wall g.cj g.aj_pos g.capj T (fun ν => trj ν + g.n) hu.imperm_j, h1, hadd]
  ring
private def angularTensor (P K : ℝ → ℝ) (x : E3) : M3 :=
  P (g.r x) • (1 : M3) + K (g.r x) • outer (g.turn x) (g.turn x)
private theorem angular_traction (P K : ℝ → ℝ) (t a : ℝ) (x : E3) :
    traction (g.angularTensor P K) (g.p + t • g.n) a x =
      P (g.r x) • (a⁻¹ • (x - (g.p + t • g.n))) := by
  let nu := a⁻¹ • (x - (g.p + t • g.n))
  have hperp : ⟪g.turn x, nu⟫ = 0 := by
    unfold nu
    rw [show x - (g.p + t • g.n) = g.rad x + (g.z x - t) • g.n by
      unfold rad
      module]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
      (g.turn_perp x).1, (g.turn_perp x).2]
    ring
  rw [coord_inner] at hperp
  ext i
  change (∑ j, g.angularTensor P K x i j * nu j) = P (g.r x) * nu i
  simp only [angularTensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    outer, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have hzero : (∑ j, K (g.r x) * (g.turn x i * g.turn x j) * nu j) = 0 := by
    calc
      _ = K (g.r x) * g.turn x i * ∑ j, g.turn x j * nu j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hperp, mul_zero]
  rw [hzero, add_zero]
  simp [Matrix.one_apply]
private theorem angular_wall (P K : ℝ → ℝ) (t a : ℝ) (ha : 0 < a)
    (S : Set E3) (B : E3 → E3) :
    sphereInt (g.p + t • g.n) a (S.indicator fun x =>
      ⟪wallTraction (g.angularTensor P K) (g.p + t • g.n) a x,
        B (a⁻¹ • (x - (g.p + t • g.n)))⟫) = 0 := by
  let c := g.p + t • g.n
  have hz (om : Metric.sphere (0 : E3) 1) :
      wallTraction (g.angularTensor P K) c a (c + a • (om : E3)) = 0 := by
    have hn : ‖(om : E3)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using om.property
    unfold wallTraction
    dsimp only [c]
    rw [g.angular_traction, add_sub_cancel_left, inv_smul_smul₀ ha.ne',
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    simp
  unfold sphereInt
  have he : (fun om : Metric.sphere (0 : E3) 1 =>
      S.indicator (fun x => ⟪wallTraction (g.angularTensor P K) c a x,
        B (a⁻¹ • (x - c))⟫) (c + a • (om : E3))) = 0 := by
    funext om
    by_cases h : c + a • (om : E3) ∈ S
    · simp only [indicator_of_mem h, hz, inner_zero_left, Pi.zero_apply]
    · simp only [indicator_of_notMem h, Pi.zero_apply]
  change a ^ 2 * (∫ om : Metric.sphere (0 : E3) 1,
    S.indicator (fun x => ⟪wallTraction (g.angularTensor P K) c a x,
      B (a⁻¹ • (x - c))⟫) (c + a • (om : E3)) ∂((volume : Measure E3).toSphere)) = 0
  rw [he]
  simp
private theorem angular_load (P K : ℝ → ℝ) (hP : Continuous P) :
    sphereInt g.cj g.aj (g.capj.indicator fun x =>
      ⟪traction (g.angularTensor P K) g.cj g.aj x, g.n⟫) =
      ∫ s in (0 : ℝ)..g.R, -(2 * Real.pi * s * P s) := by
  let f := fun s : ℝ => P s * (g.aj⁻¹ * -Real.sqrt (g.aj ^ 2 - s ^ 2))
  have hc : Continuous f := by unfold f; fun_prop
  have he : (g.capj.indicator fun x =>
      ⟪traction (g.angularTensor P K) g.cj g.aj x, g.n⟫) =
      g.capj.indicator (fun x => f (g.r x)) := by
    funext x
    by_cases hx : x ∈ g.capj
    · rw [indicator_of_mem hx, indicator_of_mem hx, cj, g.angular_traction,
        real_inner_smul_left, real_inner_smul_left]
      rw [show x - (g.p + (g.h / 2 + g.aj) • g.n) =
        (x - g.p) - (g.h / 2 + g.aj) • g.n by module]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, g.n_unit]
      change P (g.r x) * (g.aj⁻¹ * (g.z x - (g.h / 2 + g.aj) * 1 ^ 2)) = _
      rw [hx.2]
      unfold f zj
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [he, (g.cap_integral_radial f hc.continuousOn).2]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le g.R_pos.le] at hs
  have hlt := hs.2.trans_lt g.R_lt_aj
  have hroot : 0 < Real.sqrt (g.aj ^ 2 - s ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [hs.1])
  have ha := g.aj_pos
  unfold f
  field_simp
  <;> ring
private theorem angular_frob (A : M3) (w : E3) (p k : ℝ) (ha : A.trace = 0) :
    frob (devPart (p • (1 : M3) + k • outer w w)) A = k * quad A w := by
  have hid (B : M3) (c : ℝ) :
      frob (B - c • (1 : M3)) A = frob B A - c * A.trace := by
    simp [frob, Matrix.trace, Matrix.one_apply, Fin.sum_univ_succ]
    ring
  rw [devPart, hid, ha, mul_zero, sub_zero]
  have he : frob (p • (1 : M3) + k • outer w w) A =
      p * A.trace + k * quad A w := by
    simp [frob, quad, outer, Matrix.trace, Matrix.one_apply, Fin.sum_univ_succ]
    ring
  rw [he, ha, mul_zero, zero_add]
private theorem angular_primitive (K : ℝ → ℝ) (hK : Continuous K) :
    ∃ P : ℝ → ℝ, Continuous P ∧ P g.R = 0 ∧
      (∀ s : ℝ, HasDerivAt P (s * K s) s) ∧
      (∫ s in (0 : ℝ)..g.R, -(2 * Real.pi * s * P s)) =
        Real.pi * ∫ s in (0 : ℝ)..g.R, s ^ 3 * K s := by
  let f := fun s : ℝ => s * K s
  let P := fun s : ℝ => ∫ t in g.R..s, f t
  have hf : Continuous f := continuous_id.mul hK
  have hd (s : ℝ) : HasDerivAt P (s * K s) s := by
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable g.R s)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hr : P g.R = 0 := by simp [P]
  refine ⟨P, hc, hr, hd, ?_⟩
  let F := fun s : ℝ => Real.pi * s ^ 2 * P s
  let a := fun s : ℝ => 2 * Real.pi * s * P s
  let b := fun s : ℝ => Real.pi * (s ^ 3 * K s)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hF (s : ℝ) : HasDerivAt F (a s + b s) s := by
    unfold F a b
    convert (((hasDerivAt_id' s).pow 2).const_mul Real.pi).mul (hd s) using 1
    <;> norm_num <;> ring
  have hi : (∫ s in (0 : ℝ)..g.R, a s + b s) = F g.R - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      ((ha.add hb).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _)
    (hb.intervalIntegrable _ _)] at hi
  simp only [F, hr, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at hi
  rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  change -(∫ s in (0 : ℝ)..g.R, a s) = ∫ s in (0 : ℝ)..g.R, b s
  linarith
private theorem angular_identity {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) (K : ℝ → ℝ) (hK : Continuous K) :
    (∫ x in g.lens, (g.r x ^ 2 * K (g.r x)) *
      quad (symPart (G x)) (g.hoopVector x)) =
      Real.pi * ∫ s in (0 : ℝ)..g.R, s ^ 3 * K s := by
  obtain ⟨P, hP, hr, hd, hi⟩ := g.angular_primitive K hK
  have he : g.angularTensor P K = g.columnTensor P K 0 0 0 0 := by
    funext x
    simp [angularTensor, columnTensor]
  have hw := g.column_green hu (g.angularTensor P K) P K 0 0 0 0 he
    hP.continuousOn hK continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const
    (by intro s _; simpa using hd s)
    (by intro s _; simpa using (hasDerivAt_const s (0 : ℝ)))
    (by intro s _; exact hasDerivAt_const s (0 : ℝ)) hr rfl (by simp)
  have hwi := g.angular_wall P K (-(g.h / 2 + g.ai)) g.ai g.ai_pos g.capi tri
  rw [neg_smul, ← sub_eq_add_neg] at hwi
  change sphereInt g.ci g.ai (g.capi.indicator fun x =>
    ⟪wallTraction (g.angularTensor P K) g.ci g.ai x, tri (g.ai⁻¹ • (x - g.ci))⟫) = 0 at hwi
  have hwj := g.angular_wall P K (g.h / 2 + g.aj) g.aj g.aj_pos g.capj
    (fun nu => trj nu + g.n)
  change sphereInt g.cj g.aj (g.capj.indicator fun x =>
    ⟪wallTraction (g.angularTensor P K) g.cj g.aj x, trj (g.aj⁻¹ • (x - g.cj)) + g.n⟫) = 0 at hwj
  rw [g.angular_load P K hP, hi, hwi, hwj, zero_add, add_zero] at hw
  rw [hw]
  apply integral_congr_ae
  have hm : volume.restrict g.lens ≤ volume.restrict g.exterior :=
    Measure.restrict_mono g.lens_sub_exterior le_rfl
  filter_upwards [ae_mono hm hu.div] with x hx
  have htr : (symPart (G x)).trace = 0 := by
    simp [symPart, Matrix.trace_smul, Matrix.trace_add, hx]
  unfold angularTensor
  rw [angular_frob _ _ _ _ htr, g.turn_quad]
  ring
private def angularFactor (n : ℕ) (s : ℝ) : ℝ :=
  s ^ 2 / max (s ^ 2) (1 / ((n : ℝ) + 1))
private theorem angular_factor_cont (n : ℕ) : Continuous (angularFactor n) := by
  unfold angularFactor
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro s
    exact (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1))
      (le_max_right _ _)).ne'
private theorem angular_factor_bounds (n : ℕ) (s : ℝ) :
    0 ≤ angularFactor n s ∧ angularFactor n s ≤ 1 := by
  have hp : 0 < max (s ^ 2) (1 / ((n : ℝ) + 1)) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  exact ⟨div_nonneg (sq_nonneg _) hp.le, (div_le_one hp).2 (le_max_left _ _)⟩
private theorem angular_limit {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℝ} (hf : Integrable f m) (r : α → ℝ) (hr : Measurable r)
    (hz : ∀ x, r x = 0 → f x = 0) :
    Tendsto (fun n : ℕ => ∫ x, angularFactor n (r x) * f x ∂m)
      atTop (𝓝 (∫ x, f x ∂m)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    exact (((angular_factor_cont n).measurable.comp hr).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    apply ae_of_all
    intro x
    obtain ⟨h0, h1⟩ := angular_factor_bounds n (r x)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · apply ae_of_all
    intro x
    by_cases hx : r x = 0
    · simp [hz x hx]
    · have hp : 0 < r x ^ 2 := sq_pos_of_ne_zero hx
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
      simp only [angularFactor, max_eq_left hn.le, div_self hp.ne', one_mul]
private theorem hoop_integrable {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) :
    Integrable (fun x => (g.H (g.r x))⁻¹ * quad (symPart (G x)) (g.hoopVector x))
      (volume.restrict g.lens) := by
  have hm : volume.restrict g.lens ≤ volume.restrict g.exterior :=
    Measure.restrict_mono g.lens_sub_exterior le_rfl
  have hd := (g.dissipation_integrable hu 1).mono_measure hm
  have hw : Integrable (fun x => (g.H (g.r x))⁻¹ ^ 2) (volume.restrict g.lens) :=
    g.width_integrable
  apply (hd.add hw).mono'
  · have hG (i j : Fin 3) : AEStronglyMeasurable (fun x => G x i j)
        (volume.restrict g.lens) :=
      ((hu.l2_G i j).mono_measure hm).aestronglyMeasurable
    have hv (i : Fin 3) : AEStronglyMeasurable (fun x => g.hoopVector x i)
        (volume.restrict g.lens) := by
      apply Measurable.aestronglyMeasurable
      change Measurable (fun x => (Real.sqrt
        (g.turn x 0 ^ 2 + g.turn x 1 ^ 2 + g.turn x 2 ^ 2))⁻¹ * g.turn x i)
      have ht (j : Fin 3) : Continuous (fun x => g.turn x j) := by
        fin_cases j <;> simp [turn, cross3, rad, z] <;> fun_prop
      exact (((((ht 0).pow 2).add ((ht 1).pow 2)).add
        ((ht 2).pow 2)).sqrt.measurable.inv).mul (ht i).measurable
    have hH : AEStronglyMeasurable (fun x => (g.H (g.r x))⁻¹)
        (volume.restrict g.lens) :=
      (g.width_cont.comp g.radial_cont).measurable.inv.aestronglyMeasurable
    apply hH.mul
    unfold quad
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    have hs : AEStronglyMeasurable (fun x => symPart (G x) i j)
        (volume.restrict g.lens) := by
      change AEStronglyMeasurable (fun x => (1 / 2 : ℝ) * (G x i j + G x j i)) _
      exact aestronglyMeasurable_const.mul ((hG i j).add (hG j i))
    exact ((hv i).mul hs).mul (hv j)
  · filter_upwards [ae_mono hm hu.div] with x hx
    have htr : (symPart (G x)).trace = 0 := by
      simp [symPart, Matrix.trace_smul, Matrix.trace_add, hx]
    have hp := hoop_matrix (symPart (G x)) (g.hoopVector x) (g.H (g.r x))⁻¹
      htr (g.hoopVector_sq x)
    have hn := hoop_matrix (symPart (G x)) (g.hoopVector x) (-(g.H (g.r x))⁻¹)
      htr (g.hoopVector_sq x)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith only [hp, hn, frob_nonneg (symPart (G x)),
      sq_nonneg (g.H (g.r x))⁻¹]
-- The weighted angular strain identity from Green's formula.
private theorem hoop_test {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) :
    (∫ x in g.lens, (g.H (g.r x))⁻¹ * quad (symPart (G x)) (g.hoopVector x)) =
      Real.pi * ∫ s in (0 : ℝ)..g.R, s / g.H s := by
  let f := fun x => (g.H (g.r x))⁻¹ * quad (symPart (G x)) (g.hoopVector x)
  let h := fun s : ℝ => s / g.H s
  have hf : Integrable f (volume.restrict g.lens) := g.hoop_integrable hu
  have hc : Continuous h :=
    continuous_id.div g.width_cont (fun s => (g.width_pos s).ne')
  have hh : Integrable h (volume.restrict (Ioc 0 g.R)) :=
    (hc.intervalIntegrable 0 g.R).1
  have ht := angular_limit hf g.r g.radial_cont.measurable (by
    intro x hx
    simp [f, g.hoop_zero x hx, quad])
  have ht' := angular_limit hh id measurable_id (by
    intro s hs
    change s = 0 at hs
    simp [h, hs])
  rw [intervalIntegral.integral_of_le g.R_pos.le]
  apply tendsto_nhds_unique ht
  apply (tendsto_const_nhds.mul ht').congr'
  apply Eventually.of_forall
  intro n
  let K := fun s : ℝ =>
    (g.H s)⁻¹ / max (s ^ 2) (1 / ((n : ℝ) + 1))
  have hK : Continuous K := by
    apply Continuous.div
    · exact g.width_cont.inv₀ (fun s => (g.width_pos s).ne')
    · fun_prop
    · intro s
      exact (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1))
        (le_max_right _ _)).ne'
  have he := g.angular_identity hu K hK
  rw [intervalIntegral.integral_of_le g.R_pos.le] at he
  calc
    Real.pi * (∫ s in Ioc 0 g.R, angularFactor n (id s) * h s) =
        Real.pi * (∫ s in Ioc 0 g.R, s ^ 3 * K s) := by
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro s
      simp only [angularFactor, id_eq, h, K, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← he]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [f, K, angularFactor, div_eq_mul_inv]
      ring
/-- The hoop strain: whatever the slip, the fluid that leaves the gap stretches around the axis. The
diagonal part of the strain in cylindrical directions dissipates at least
`(3π/2) μ ∫₀ᴿ r/H(r) dr`. -/
theorem hoop_floor {μ : ℝ} (hμ : 0 < μ) {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) :
    3 * Real.pi * μ / 2 * ∫ s in (0 : ℝ)..g.R, s / g.H s ≤ dissip μ g.lens G := by
  have hm : volume.restrict g.lens ≤ volume.restrict g.exterior :=
    Measure.restrict_mono g.lens_sub_exterior le_rfl
  have hd := (g.dissipation_integrable hu μ).mono_measure hm
  have hw : Integrable (fun x => (g.H (g.r x))⁻¹ ^ 2) (volume.restrict g.lens) :=
    g.width_integrable
  have hi :
      3 * μ * (∫ x in g.lens, (g.H (g.r x))⁻¹ * quad (symPart (G x)) (g.hoopVector x)) ≤
        dissip μ g.lens G + 3 * μ / 4 * (∫ x in g.lens, (g.H (g.r x))⁻¹ ^ 2) := by
    unfold dissip
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add hd (hw.const_mul (3 * μ / 4))]
    by_cases ht : Integrable
        (fun x => 3 * μ * ((g.H (g.r x))⁻¹ * quad (symPart (G x)) (g.hoopVector x)))
        (volume.restrict g.lens)
    · apply integral_mono_ae ht (hd.add (hw.const_mul (3 * μ / 4)))
      filter_upwards [ae_mono hm hu.div] with x hx
      have htr : (symPart (G x)).trace = 0 := by
        simp [symPart, Matrix.trace_smul, Matrix.trace_add, hx]
      have h := hoop_matrix (symPart (G x)) (g.hoopVector x) (g.H (g.r x))⁻¹
        htr (g.hoopVector_sq x)
      simp only [Pi.add_apply]
      nlinarith only [mul_le_mul_of_nonneg_left h hμ.le]
    · rw [integral_undef ht]
      apply integral_nonneg
      intro x
      exact add_nonneg (mul_nonneg (by positivity) (frob_nonneg _)) (by positivity)
  rw [g.hoop_test hu, g.width_integral] at hi
  nlinarith only [hi]
private theorem radial_log_lower {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hb : ∀ s ∈ Icc 0 g.R, g.h + s ^ 2 / a ≤ g.H s ∧
      g.H s ≤ g.h + s ^ 2 / a + C * s ^ 4) :
    a / 2 * Real.log (a / g.h) +
      (a / 2 * (Real.log (g.R ^ 2 / a) - Real.log a) - C * a ^ 2 / 2 * g.R ^ 2) ≤
      ∫ s in (0 : ℝ)..g.R, s / g.H s := by
  let f := fun s : ℝ => s / (g.h + s ^ 2 / a) - C * a ^ 2 * s
  let F := fun s : ℝ => a / 2 * Real.log (g.h + s ^ 2 / a) - C * a ^ 2 / 2 * s ^ 2
  have hp (s : ℝ) : 0 < g.h + s ^ 2 / a := by
    have := g.h_pos
    positivity
  have hf : Continuous f := by
    have hc : Continuous (fun s : ℝ => g.h + s ^ 2 / a) := by fun_prop
    exact (continuous_id.div hc (fun s => (hp s).ne')).sub
      (continuous_const.mul continuous_id)
  have hF (s : ℝ) : HasDerivAt F (f s) s := by
    have hs := (hasDerivAt_id' s).pow 2
    have hd := ((((hs.div_const a).const_add g.h).log (hp s).ne').const_mul (a / 2)).sub
      (hs.const_mul (C * a ^ 2 / 2))
    unfold F f
    convert hd using 1 <;> norm_num <;> field_simp <;> ring
  have he : (∫ s in (0 : ℝ)..g.R, f s) = F g.R - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (hf.intervalIntegrable _ _)
  have hcomp : ∀ s ∈ Icc 0 g.R, f s ≤ s / g.H s := by
    intro s hs
    let y := g.h + s ^ 2 / a
    have hy : 0 < y := hp s
    have hH := g.width_pos s
    obtain ⟨hl, hu⟩ := hb s hs
    change y ≤ g.H s at hl
    change g.H s ≤ y + C * s ^ 4 at hu
    have hsy : s ^ 2 ≤ a * y := by
      have heq : a * y = a * g.h + s ^ 2 := by
        unfold y
        field_simp
        <;> ring
      rw [heq]
      exact le_add_of_nonneg_left (mul_nonneg ha.le g.h_pos.le)
    have hs4 : s ^ 4 ≤ a ^ 2 * y * g.H s := by
      calc
        s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ ≤ (a * y) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsy 2
        _ = a ^ 2 * y * y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    have hdiff : 1 / y - 1 / g.H s ≤ C * a ^ 2 := by
      rw [show 1 / y - 1 / g.H s = (g.H s - y) / (y * g.H s) by
        field_simp
        <;> ring]
      rw [div_le_iff₀ (mul_pos hy hH)]
      nlinarith only [hu, mul_le_mul_of_nonneg_left hs4 hC.le]
    change s / y - C * a ^ 2 * s ≤ s / g.H s
    have ht := mul_le_mul_of_nonneg_left hdiff hs.1
    simp only [div_eq_mul_inv, one_mul] at ht ⊢
    nlinarith only [ht]
  have hc : Continuous (fun s => s / g.H s) :=
    continuous_id.div g.width_cont (fun s => (g.width_pos s).ne')
  have hi₁ : IntervalIntegrable f volume 0 g.R := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun s => s / g.H s) volume 0 g.R :=
    hc.intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on g.R_pos.le hi₁ hi₂ hcomp
  rw [he] at hm
  have hlog : Real.log (g.R ^ 2 / a) ≤ Real.log (g.h + g.R ^ 2 / a) := by
    have := g.R_pos
    exact Real.log_le_log (by positivity) (le_add_of_nonneg_left g.h_pos.le)
  rw [Real.log_div ha.ne' g.h_pos.ne']
  unfold F at hm
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, mul_zero, sub_zero] at hm
  nlinarith only [hm, mul_le_mul_of_nonneg_left hlog (show 0 ≤ a / 2 by positivity)]
private def wallDissip (μ b : ℝ) (tri trj : E3 → E3) : ℝ :=
  μ / b *
    (sphereInt g.ci g.ai (fun x => ‖tri ((g.ai)⁻¹ • (x - g.ci))‖ ^ 2) +
      sphereInt g.cj g.aj fun x => ‖trj ((g.aj)⁻¹ • (x - g.cj)) + g.n‖ ^ 2)
private theorem wall_nonneg {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) (tri trj : E3 → E3) :
    0 ≤ g.wallDissip μ b tri trj := by
  unfold wallDissip sphereInt
  apply mul_nonneg (by positivity)
  apply add_nonneg
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
private def bulkCost {g : Gap} (q : g.Profile) (μ : ℝ) : ℝ :=
  1 / (2 * μ) *
    ∫ x in g.lens, frob (devPart (q.stress x)) (devPart (q.stress x))
-- A quadratic form of Cauchy–Schwarz that is preserved by integration.
private def Paired (a b c : ℝ) : Prop :=
  ∀ s t : ℝ, 2 * s * t * c ≤ s ^ 2 * a + t ^ 2 * b
private theorem paired_sq {a b c : ℝ} (h : Paired a b c) : c ^ 2 ≤ a * b := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hb : 0 ≤ b := by simpa using h 0 1
  rcases hb.eq_or_lt with he | hp
  · have h' := h c (a + 1)
    rw [← he] at h' ⊢
    nlinarith only [h', mul_nonneg ha (sq_nonneg c)]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h b c]
private theorem paired_add {a b c d e f : ℝ} (h : Paired a b c) (h' : Paired d e f) :
    Paired (a + d) (b + e) (c + f) := by
  intro s t
  nlinarith only [h s t, h' s t]
private theorem paired_scale {a b c k : ℝ} (hk : 0 ≤ k) (h : Paired a b c) :
    Paired (k * a) (k * b) (k * c) := by
  intro s t
  nlinarith only [mul_le_mul_of_nonneg_left (h s t) hk]
private theorem paired_integral {α : Type*} [MeasurableSpace α] {m : Measure α}
    {a b c : α → ℝ} (ha : Integrable a m) (hb : Integrable b m)
    (h : ∀ x, Paired (a x) (b x) (c x)) :
    Paired (∫ x, a x ∂m) (∫ x, b x ∂m) (∫ x, c x ∂m) := by
  intro s t
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ha.const_mul (s ^ 2)) (hb.const_mul (t ^ 2))]
  by_cases hc : Integrable (fun x => 2 * s * t * c x) m
  · apply integral_mono hc ((ha.const_mul (s ^ 2)).add (hb.const_mul (t ^ 2)))
    intro x
    exact h x s t
  · rw [integral_undef hc]
    apply integral_nonneg
    intro x
    have hax : 0 ≤ a x := by simpa using h x 1 0
    have hbx : 0 ≤ b x := by simpa using h x 0 1
    exact add_nonneg (mul_nonneg (sq_nonneg _) hax) (mul_nonneg (sq_nonneg _) hbx)
set_option maxHeartbeats 800000 in
private theorem paired_frob (A B : M3) :
    Paired (frob A A) (frob B B) (frob A B) := by
  intro s t
  have h := frob_nonneg (s • A - t • B)
  simp [frob, Fin.sum_univ_succ] at h ⊢
  linear_combination h
private theorem paired_vector (A B : E3) :
    Paired (‖A‖ ^ 2) (‖B‖ ^ 2) ⟪A, B⟫ := by
  intro s t
  have h := sq_nonneg ‖s • A - t • B‖
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at h
  nlinarith only [h]
private theorem slip_integrable (f : E3 → E3) (v : E3)
    (hf : ∀ k, MemLp (fun om : Metric.sphere (0 : E3) 1 => f (om : E3) k) 2
      ((volume : Measure E3).toSphere)) :
    Integrable (fun om : Metric.sphere (0 : E3) 1 => ‖f (om : E3) + v‖ ^ 2)
      ((volume : Measure E3).toSphere) := by
  have hc (k : Fin 3) :
      MemLp (fun om : Metric.sphere (0 : E3) 1 => f (om : E3) k + v k) 2
        ((volume : Measure E3).toSphere) :=
    (hf k).add (memLp_const (v k))
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, pow_two]
  apply integrable_finsetSum
  intro i _
  exact (hc i).integrable_mul (hc i)
private def capSquareIntegrable (S : Set E3) (c : E3) (a : ℝ) (A : E3 → E3) : Prop :=
  Integrable (fun om : Metric.sphere (0 : E3) 1 =>
    S.indicator (fun x => ‖A x‖ ^ 2) (c + a • (om : E3))) ((volume : Measure E3).toSphere)
private def capWork (S : Set E3) (c : E3) (a : ℝ) (A B : E3 → E3) : ℝ :=
  sphereInt c a (S.indicator fun x => ⟪A x, B (a⁻¹ • (x - c))⟫)
private theorem paired_cap (S : Set E3) (c : E3) (a : ℝ) (ha : 0 < a)
    (A B : E3 → E3) (hA : capSquareIntegrable S c a A)
    (hB : Integrable (fun om : Metric.sphere (0 : E3) 1 => ‖B (om : E3)‖ ^ 2)
      ((volume : Measure E3).toSphere)) :
    Paired (sphereInt c a (S.indicator fun x => ‖A x‖ ^ 2))
      (sphereInt c a (fun x => ‖B (a⁻¹ • (x - c))‖ ^ 2))
      (capWork S c a A B) := by
  have hB' : Integrable (fun om : Metric.sphere (0 : E3) 1 =>
      ‖B (a⁻¹ • (c + a • (om : E3) - c))‖ ^ 2) ((volume : Measure E3).toSphere) := by
    simpa only [add_sub_cancel_left, inv_smul_smul₀ ha.ne'] using hB
  unfold capWork sphereInt
  apply paired_scale (sq_nonneg a)
  unfold capSquareIntegrable at hA
  apply paired_integral hA hB'
  intro om
  by_cases hx : c + a • (om : E3) ∈ S
  · simp only [indicator_of_mem hx]
    exact paired_vector _ _
  · simp only [indicator_of_notMem hx]
    intro s t
    simp only [mul_zero, zero_add]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
private def axialLoad (q : g.Profile) : ℝ :=
  ∑ k, g.n k * sphereInt g.cj g.aj (g.capj.indicator fun x =>
    mulV (q.stress x) ((g.aj)⁻¹ • (x - g.cj)) k)
private theorem axial_load_eq (q : g.Profile) : g.axialLoad q = q.force := by
  have hn : ∑ k, g.n k ^ 2 = 1 := by
    have hs := EuclideanSpace.norm_sq_eq g.n
    rw [g.n_unit] at hs
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using hs.symm
  unfold axialLoad
  calc
    _ = ∑ k, q.force * (g.n k ^ 2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [(thm2_i_force q k).2]
      ring
    _ = _ := by rw [← Finset.mul_sum, hn, mul_one]
private def radialSlope (q : g.Profile) (s : ℝ) : ℝ :=
  if s = 0 then q.ddP 0 else q.dP s / s
private theorem radialSlope_mul (q : g.Profile) (s : ℝ) :
    s * g.radialSlope q s = q.dP s := by
  by_cases hs : s = 0
  · simp [hs, q.dP_zero]
  · rw [radialSlope, if_neg hs, mul_div_cancel₀ _ hs]
private theorem radialSlope_cont (q : g.Profile) :
    ContinuousOn (g.radialSlope q) (Icc 0 g.R) := by
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    have ht := hasDerivWithinAt_iff_tendsto_slope.mp (q.hdP 0 hs)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t ht' hdist
    by_cases ht0 : t = 0
    · simpa [ht0] using hε
    · have h := hd (show t ∈ Icc 0 g.R \ {0} from ⟨ht', ht0⟩) hdist
      simpa [radialSlope, ht0, slope_def_field, q.dP_zero] using h
  · have hc : ContinuousWithinAt (fun t => q.dP t / t) (Icc 0 g.R) s :=
      (q.hdP s hs).continuousWithinAt.div continuousWithinAt_id hs0
    apply hc.congr_of_eventuallyEq
    · filter_upwards [eventually_ne_nhds hs0 |>.filter_mono nhdsWithin_le_nhds] with t ht
      simp [radialSlope, ht]
    · simp [radialSlope, hs0]
private theorem lap_cont (q : g.Profile) : ContinuousOn q.lap (Icc 0 g.R) := by
  have he : q.lap = fun s => q.ddP s + g.radialSlope q s := by
    funext s
    by_cases hs : s = 0
    · simp [Profile.lap, radialSlope, hs, two_mul]
    · simp [Profile.lap, radialSlope, hs]
  rw [he]
  exact q.cont.add (g.radialSlope_cont q)
private theorem radialSlope_deriv (q : g.Profile) (s : ℝ) (hs : s ∈ Ioo 0 g.R) :
    HasDerivAt (g.radialSlope q) ((q.lap s - 2 * g.radialSlope q s) / s) s := by
  have hn := hs.1.ne'
  have hd := (q.hdP s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have he : g.radialSlope q =ᶠ[𝓝 s] (fun t => q.dP t / t) := by
    filter_upwards [eventually_ne_nhds hn] with t ht
    simp [radialSlope, ht]
  have h := (hd.div (hasDerivAt_id' s) hn).congr_of_eventuallyEq he
  convert h using 1
  rw [Profile.lap, if_neg hn, radialSlope, if_neg hn]
  field_simp
  <;> ring
private theorem stress_column (q : g.Profile) :
    q.stress = g.columnTensor (fun s => -q.P s) 0 (g.radialSlope q) q.lap q.zm q.dzm := by
  funext x
  have ht :
      (q.zeta x * g.radialSlope q (g.r x)) •
        (outer (g.rad x) g.n + outer g.n (g.rad x)) =
      (q.zeta x * (q.dP (g.r x) / g.r x)) •
        (outer (g.rad x) g.n + outer g.n (g.rad x)) := by
    by_cases hr : g.r x = 0
    · have hz : g.rad x = 0 := norm_eq_zero.mp hr
      ext i j
      simp [hz, outer]
    · rw [radialSlope, if_neg hr]
  unfold columnTensor
  dsimp only
  rw [g.radialSlope_mul]
  change q.stress x =
    -q.P (g.r x) • (1 : M3) + (0 : ℝ) • outer (g.turn x) (g.turn x) +
      (q.zeta x * g.radialSlope q (g.r x)) •
        (outer (g.rad x) g.n + outer g.n (g.rad x)) +
      (-(q.zeta x ^ 2 / 2 * q.lap (g.r x)) +
        q.zeta x * q.dzm (g.r x) * q.dP (g.r x)) • outer g.n g.n
  rw [ht, zero_smul, add_zero]
  ext i j
  simp only [Profile.stress, Profile.szz, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring
private theorem stress_cont (q : g.Profile) (i j : Fin 3) :
    ContinuousOn (fun x => q.stress x i j) {x | g.r x ≤ g.R} := by
  let S := {x | g.r x ≤ g.R}
  have hr : MapsTo g.r S (Icc 0 g.R) := fun x hx => ⟨norm_nonneg _, hx⟩
  have hc : ContinuousOn g.r S := g.radial_cont.continuousOn
  have hp : ContinuousOn q.P (Icc 0 g.R) :=
    fun s hs => (q.hP s hs).continuousWithinAt
  have hm : ContinuousOn q.zm (Icc 0 g.R) :=
    fun s hs => (q.hzm s hs).continuousWithinAt
  have hP : ContinuousOn (fun x => q.P (g.r x)) S := hp.comp hc hr
  have hD : ContinuousOn (fun x => g.radialSlope q (g.r x)) S :=
    (g.radialSlope_cont q).comp hc hr
  have hL : ContinuousOn (fun x => q.lap (g.r x)) S := (g.lap_cont q).comp hc hr
  have hM : ContinuousOn (fun x => q.zm (g.r x)) S := hm.comp hc hr
  have hdM : ContinuousOn (fun x => q.dzm (g.r x)) S := q.cont_dzm.comp hc hr
  have hz : Continuous g.z := by unfold z; fun_prop
  have hv (k : Fin 3) : Continuous (fun x => g.rad x k) := by
    unfold rad z
    fun_prop
  change ContinuousOn (fun x => q.stress x i j) S
  have hzS : ContinuousOn (fun x => g.z x - q.zm (g.r x)) S := hz.continuousOn.sub hM
  have hrS : ContinuousOn (fun x => g.r x * g.radialSlope q (g.r x)) S := hc.mul hD
  have hsh : ContinuousOn (fun x => g.rad x i * g.n j + g.n i * g.rad x j) S :=
    (((hv i).mul continuous_const).add (continuous_const.mul (hv j))).continuousOn
  have hall : ContinuousOn (fun x => -q.P (g.r x) * (1 : M3) i j +
      (g.z x - q.zm (g.r x)) * g.radialSlope q (g.r x) * (g.rad x i * g.n j + g.n i * g.rad x j) +
      (-((g.z x - q.zm (g.r x)) * (g.z x - q.zm (g.r x)) / 2 * q.lap (g.r x)) +
        (g.z x - q.zm (g.r x)) * q.dzm (g.r x) * (g.r x * g.radialSlope q (g.r x))) * (g.n i * g.n j)) S :=
    ((hP.neg.mul continuousOn_const).add ((hzS.mul hD).mul hsh)).add
      (((((hzS.mul hzS).div_const 2).mul hL).neg.add ((hzS.mul hdM).mul hrS)).mul continuousOn_const)
  refine hall.congr fun x _ => ?_
  rw [g.stress_column q]
  simp only [columnTensor, Pi.zero_apply, zero_smul, add_zero, Matrix.add_apply,
    Matrix.smul_apply, outer, Matrix.of_apply, smul_eq_mul]
  ring
private theorem cap_integrable_of_cont {S : Set E3} (hS : MeasurableSet S)
    (hsub : S ⊆ {x | g.r x ≤ g.R}) (c : E3) (a : ℝ) (f : E3 → ℝ)
    (hf : ContinuousOn f {x | g.r x ≤ g.R}) :
    Integrable (fun om : Metric.sphere (0 : E3) 1 =>
      S.indicator f (c + a • (om : E3))) ((volume : Measure E3).toSphere) := by
  let e := fun om : Metric.sphere (0 : E3) 1 => c + a • (om : E3)
  have he : Continuous e := by unfold e; fun_prop
  have hclosed : IsClosed {x | g.r x ≤ g.R} := isClosed_le g.radial_cont continuous_const
  have hcompact : IsCompact (e ⁻¹' {x | g.r x ≤ g.R}) :=
    (hclosed.preimage he).isCompact
  have hc : ContinuousOn (f ∘ e) (e ⁻¹' {x | g.r x ≤ g.R}) :=
    hf.comp he.continuousOn (fun _ hx => hx)
  have hi : IntegrableOn (f ∘ e) (e ⁻¹' S) ((volume : Measure E3).toSphere) :=
    (hc.integrableOn_compact hcompact).mono_set (preimage_mono hsub)
  have h := (integrable_indicator_iff (hS.preimage he.measurable)).mpr hi
  have heq : (fun om => S.indicator f (e om)) = (e ⁻¹' S).indicator (f ∘ e) := by
    funext om
    by_cases hx : e om ∈ S
    · simp [hx]
    · simp [hx]
  change Integrable (fun om => S.indicator f (e om)) _
  rw [heq]
  exact h
private theorem caps_measurable : MeasurableSet g.capi ∧ MeasurableSet g.capj := by
  have hr := g.radial_cont
  have hz : Continuous g.z := by unfold z; fun_prop
  have hi : Continuous (fun x => -g.zi (g.r x)) := by unfold zi; fun_prop
  have hj : Continuous (fun x => g.zj (g.r x)) := by unfold zj; fun_prop
  have hlt := (isOpen_lt hr (continuous_const (y := g.R))).measurableSet
  exact ⟨hlt.inter (isClosed_eq hz hi).measurableSet,
    hlt.inter (isClosed_eq hz hj).measurableSet⟩
private theorem traction_cont (q : g.Profile) (c : E3) (a : ℝ) (k : Fin 3) :
    ContinuousOn (fun x => traction q.stress c a x k) {x | g.r x ≤ g.R} := by
  have ht := g.stress_cont q
  change ContinuousOn (fun x => ∑ j, q.stress x k j * (a⁻¹ • (x - c)) j)
    {x | g.r x ≤ g.R}
  simp only [Fin.sum_univ_succ]
  fun_prop
private theorem wall_square_cont (q : g.Profile) (c : E3) (a : ℝ) :
    ContinuousOn (fun x => ‖wallTraction q.stress c a x‖ ^ 2) {x | g.r x ≤ g.R} := by
  have ht := g.traction_cont q c a
  have hn (j : Fin 3) : Continuous (fun x : E3 => (a⁻¹ • (x - c)) j) := by fun_prop
  have hi : ContinuousOn (fun x => ⟪traction q.stress c a x, a⁻¹ • (x - c)⟫)
      {x | g.r x ≤ g.R} := by
    simp only [coord_inner, Fin.sum_univ_succ]
    fun_prop
  have hw (j : Fin 3) : ContinuousOn (fun x => wallTraction q.stress c a x j)
      {x | g.r x ≤ g.R} := by
    change ContinuousOn (fun x => traction q.stress c a x j -
      ⟪traction q.stress c a x, a⁻¹ • (x - c)⟫ * (a⁻¹ • (x - c)) j) _
    exact (ht j).sub (hi.mul (hn j).continuousOn)
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  fun_prop
private theorem stress_square_integrable (q : g.Profile) :
    Integrable (fun x => frob (devPart (q.stress x)) (devPart (q.stress x)))
      (volume.restrict g.lens) := by
  let S := {x | g.r x ≤ g.R}
  let B := Metric.closedBall g.p (g.R + (g.h / 2 + g.ai + g.aj))
  have hB : IsCompact B := isCompact_closedBall _ _
  have hS : IsClosed S := isClosed_le g.radial_cont continuous_const
  have hsub : g.lens ⊆ B ∩ S := fun x hx => ⟨g.lens_bound hx, hx.1.le⟩
  have ht (i j : Fin 3) : ContinuousOn (fun x => q.stress x i j) S :=
    g.stress_cont q i j
  have htr : ContinuousOn (fun x => (q.stress x).trace) S := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]
    fun_prop
  have hd (i j : Fin 3) : ContinuousOn (fun x => devPart (q.stress x) i j) S := by
    simp only [devPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hf : ContinuousOn
      (fun x => frob (devPart (q.stress x)) (devPart (q.stress x))) S := by
    simp only [frob, Fin.sum_univ_succ]
    fun_prop
  exact ((hf.mono inter_subset_right).integrableOn_compact
    (hB.inter_right hS)).mono_set hsub
private theorem axial_load_integral (q : g.Profile) :
    g.axialLoad q =
      sphereInt g.cj g.aj (g.capj.indicator fun x => ⟪traction q.stress g.cj g.aj x, g.n⟫) := by
  let e := fun om : Metric.sphere (0 : E3) 1 => g.cj + g.aj • (om : E3)
  let f := fun (k : Fin 3) (om : Metric.sphere (0 : E3) 1) =>
    g.capj.indicator (fun x => traction q.stress g.cj g.aj x k) (e om)
  have hi (k : Fin 3) : Integrable (f k) ((volume : Measure E3).toSphere) :=
    g.cap_integrable_of_cont g.caps_measurable.2 (fun _ hx => hx.1.le)
      g.cj g.aj _ (g.traction_cont q g.cj g.aj k)
  change (∑ k, g.n k * (g.aj ^ 2 * ∫ om, f k om ∂((volume : Measure E3).toSphere))) =
    g.aj ^ 2 * ∫ om : Metric.sphere (0 : E3) 1,
      g.capj.indicator (fun x => ⟪traction q.stress g.cj g.aj x, g.n⟫) (e om)
        ∂((volume : Measure E3).toSphere)
  calc
    _ = g.aj ^ 2 * ∑ k, ∫ om, g.n k * f k om ∂((volume : Measure E3).toSphere) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul]
      ring
    _ = _ := by
      rw [← integral_finsetSum _ (fun k _ => (hi k).const_mul (g.n k))]
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro om
      by_cases hx : e om ∈ g.capj
      · simp only [f, indicator_of_mem hx, coord_inner]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · simp [f, hx]
-- Green's formula for the stress extended through the caps.
private theorem stress_green (q : g.Profile) {u : E3 → E3} {G : E3 → M3}
    {tri trj : E3 → E3} (hu : g.IsSqueezeFlow u G tri trj) :
    let A := fun x => devPart (q.stress x)
    let Ti := fun x => q.tanTraction ((g.ai)⁻¹ • (x - g.ci)) x
    let Tj := fun x => q.tanTraction ((g.aj)⁻¹ • (x - g.cj)) x
    Integrable (fun x => frob (A x) (A x)) (volume.restrict g.lens) ∧
      capSquareIntegrable g.capi g.ci g.ai Ti ∧
      capSquareIntegrable g.capj g.cj g.aj Tj ∧
      g.axialLoad q = (∫ x in g.lens, frob (A x) (symPart (G x))) +
        (capWork g.capi g.ci g.ai Ti tri +
          capWork g.capj g.cj g.aj Tj (fun nu => trj nu + g.n)) := by
  have hp : ContinuousOn q.P (Icc 0 g.R) :=
    fun s hs => (q.hP s hs).continuousWithinAt
  have hm : ContinuousOn q.zm (Icc 0 g.R) :=
    fun s hs => (q.hzm s hs).continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioo 0 g.R) :
      HasDerivAt (fun t => -q.P t) (s * ((0 : ℝ → ℝ) s - g.radialSlope q s)) s := by
    have h := ((q.hP s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).neg
    rw [Pi.zero_apply, zero_sub, mul_neg, g.radialSlope_mul]
    exact h
  have hR : g.radialSlope q g.R = 0 := by
    rw [radialSlope, if_neg g.R_pos.ne', q.dP_R, zero_div]
  have hwork := g.column_green hu q.stress (fun s => -q.P s) 0
    (g.radialSlope q) q.lap q.zm q.dzm (g.stress_column q)
    hp.neg continuous_const (g.radialSlope_cont q) (g.lap_cont q) hm q.cont_dzm
    hd (g.radialSlope_deriv q)
    (fun s hs => (q.hzm s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (by simp [q.P_R]) hR (by simp [Profile.lap, radialSlope])
  rw [← g.axial_load_integral q] at hwork
  refine ⟨g.stress_square_integrable q, ?_, ?_, hwork⟩
  · exact g.cap_integrable_of_cont g.caps_measurable.1 (fun _ hx => hx.1.le)
      g.ci g.ai _ (g.wall_square_cont q g.ci g.ai)
  · exact g.cap_integrable_of_cont g.caps_measurable.2 (fun _ hx => hx.1.le)
      g.cj g.aj _ (g.wall_square_cont q g.cj g.aj)
private theorem wall_work_bound {A B C D V μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b)
    (hB : 0 ≤ B) (hD : 0 ≤ μ / b * D) (hv : V ^ 2 ≤ (A + C) * D) :
    V ^ 2 ≤ (B + b / μ * A + b / μ * C) * (μ / b * D) := by
  apply hv.trans
  calc
    _ = (b / μ * A + b / μ * C) * (μ / b * D) := by
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hB]) hD
-- The two terms are the bulk work and the work against slip.
private theorem stress_work {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b)
    (q : g.Profile) {u : E3 → E3} {G : E3 → M3} {tri trj : E3 → E3}
    (hu : g.IsSqueezeFlow u G tri trj) :
    ∃ U V : ℝ, q.force = U + V ∧
      U ^ 2 ≤ bulkCost q μ * dissip μ g.exterior G ∧
      V ^ 2 ≤ q.compliance μ b b * g.wallDissip μ b tri trj := by
  let Ti := fun x => q.tanTraction ((g.ai)⁻¹ • (x - g.ci)) x
  let Tj := fun x => q.tanTraction ((g.aj)⁻¹ • (x - g.cj)) x
  obtain ⟨hA, hTi, hTj, hwork⟩ := g.stress_green q hu
  rw [g.axial_load_eq q] at hwork
  have hbulk : 0 ≤ bulkCost q μ := by
    unfold bulkCost
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => frob_nonneg _)
  refine ⟨_, _, hwork, ?_, ?_⟩
  · have hm : volume.restrict g.lens ≤ volume.restrict g.exterior :=
      Measure.restrict_mono g.lens_sub_exterior le_rfl
    have hE : Integrable (fun x => frob (symPart (G x)) (symPart (G x)))
        (volume.restrict g.lens) := by
      simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using
        (g.dissipation_integrable hu (1 / 2)).mono_measure hm
    have hp := paired_integral
      (c := fun x => frob (devPart (q.stress x)) (symPart (G x)))
      hA hE (fun x => paired_frob _ _)
    apply (paired_sq hp).trans
    calc
      _ = bulkCost q μ * dissip μ g.lens G := by
        unfold bulkCost dissip
        rw [integral_const_mul]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (g.lens_dissip_le hμ hu) hbulk
  · have hi := paired_cap g.capi g.ci g.ai g.ai_pos Ti tri hTi
      (by simpa only [add_zero] using slip_integrable tri 0 hu.l2_tri)
    have hj := paired_cap g.capj g.cj g.aj g.aj_pos Tj (fun nu => trj nu + g.n) hTj
      (slip_integrable trj g.n hu.l2_trj)
    have hd := g.wall_nonneg hμ hb tri trj
    unfold wallDissip at hd
    exact wall_work_bound hμ hb hbulk hd (paired_sq (paired_add hi hj))
private theorem interval_upper {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hf : ∀ x ∈ Ioo a b, f x ≤ C) :
    (∫ x in a..b, f x) ≤ (b - a) * C := by
  by_cases hi : IntervalIntegrable f volume a b
  · have hc : IntervalIntegrable (fun _ : ℝ => C) volume a b :=
      continuous_const.intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hab hi hc hf
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  · have hn : ¬ IntegrableOn f (Ioc a b) volume := by
      intro h
      exact hi ⟨h, by simp [Ioc_eq_empty_of_le hab]⟩
    rw [intervalIntegral.integral_of_le hab, integral_undef hn]
    exact mul_nonneg (sub_nonneg.mpr hab) hC
-- The scaled variables are t = s²/H and v = ζ/H.
private def bulkShape (y t v r c d i j w : ℝ) : ℝ :=
  let L := -(2 * c + r * d) * w + t * (i + j) * c * (2 * w + y * w ^ 2)
  let E := -(v ^ 2 / 2 * L) - v * t * ((j - i) / 2) * c * w
  2 * v ^ 2 * t * (c * w) ^ 2 + 2 / 3 * y * E ^ 2
set_option maxHeartbeats 800000 in
private theorem bulk_shape_eq {s y W R M c d i j P D z : ℝ}
    (hs : 0 < s) (hy : 0 < y) (hW : 0 < W) (hR : 0 < R)
    (hp : P = -(M * s * c) / (y ^ 2 * W))
    (hd : D * y ^ 2 + P * (2 * y * (s * (i + j))) =
      (-(M * c + M * s * (d * (1 / R))) * W -
        -(M * s * c) * (s * (i + j))) / W ^ 2) :
    y * (2 * z ^ 2 * P ^ 2 + 2 / 3 *
      (-(z ^ 2 / 2 * (D + P / s)) + z * (s * ((j - i) / 2)) * P) ^ 2) =
      M ^ 2 * bulkShape y (s ^ 2 / y) (z / y) (s / R) c d i j W⁻¹ := by
  let L := -(2 * c + s / R * d) * W⁻¹ +
    s ^ 2 / y * (i + j) * c * (2 * W⁻¹ + y * W⁻¹ ^ 2)
  have hL : y ^ 2 * (D + P / s) = M * L := by
    calc
      _ = (D * y ^ 2 + P * (2 * y * (s * (i + j)))) -
          P * (2 * y * (s * (i + j))) + y ^ 2 * (P / s) := by ring
      _ = M * L := by
        rw [hd, hp]
        unfold L
        field_simp
        <;> ring
  have he : -(z ^ 2 / 2 * (D + P / s)) + z * (s * ((j - i) / 2)) * P =
      M * (-((z / y) ^ 2 / 2 * L) -
        z / y * (s ^ 2 / y) * ((j - i) / 2) * c * W⁻¹) := by
    rw [show z ^ 2 / 2 * (D + P / s) =
      (z / y) ^ 2 / 2 * (y ^ 2 * (D + P / s)) by field_simp <;> ring]
    rw [hL, hp]
    field_simp
    <;> ring
  have hshear : y * (2 * z ^ 2 * P ^ 2) =
      M ^ 2 * (2 * (z / y) ^ 2 * (s ^ 2 / y) * (c * W⁻¹) ^ 2) := by
    rw [hp]
    field_simp
    <;> ring
  rw [mul_add, hshear, he]
  unfold bulkShape
  change M ^ 2 * (2 * (z / y) ^ 2 * (s ^ 2 / y) * (c * W⁻¹) ^ 2) +
    y * (2 / 3 * (M * (-((z / y) ^ 2 / 2 * L) -
      z / y * (s ^ 2 / y) * ((j - i) / 2) * c * W⁻¹)) ^ 2) =
    M ^ 2 * (2 * (z / y) ^ 2 * (s ^ 2 / y) * (c * W⁻¹) ^ 2 +
      2 / 3 * y * (-((z / y) ^ 2 / 2 * L) -
        z / y * (s ^ 2 / y) * ((j - i) / 2) * c * W⁻¹) ^ 2)
  ring
private theorem bulk_scale (q : g.Profile) (X : Cutoff) {b M s i j : ℝ} (hb : 0 < b)
    (hq : ∀ r ∈ Icc 0 g.R, q.dP r =
      -(M * r * X.chi (r / g.R)) / (g.H r ^ 2 * (g.H r + 6 * b)) ∧
      q.zm r = g.zmid r)
    (hs : s ∈ Ioo 0 g.R)
    (hH : HasDerivAt g.H (s * (i + j)) s)
    (hz : HasDerivAt g.zmid (s * ((j - i) / 2)) s) (zt : ℝ) :
    g.H s * (2 * zt ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s zt ^ 2) =
      M ^ 2 * bulkShape (g.H s) (s ^ 2 / g.H s) (zt / g.H s) (s / g.R)
        (X.chi (s / g.R)) (X.dchi (s / g.R)) i j (g.H s + 6 * b)⁻¹ := by
  have hmem : s ∈ Icc 0 g.R := ⟨hs.1.le, hs.2.le⟩
  have hn := Icc_mem_nhds hs.1 hs.2
  have harg : s / g.R ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hs.1 g.R_pos, (div_lt_one g.R_pos).2 hs.2⟩
  have hχ := (X.h1 _ ⟨harg.1.le, harg.2.le⟩).hasDerivAt
    (Icc_mem_nhds harg.1 harg.2)
  have hr := (hasDerivAt_id' s).div_const g.R
  have hnum := (((hasDerivAt_id' s).const_mul M).mul (hχ.comp s hr)).neg
  have hW : 0 < g.H s + 6 * b := add_pos (g.width_pos s) (by positivity)
  have hright := hnum.div (hH.add_const (6 * b)) hW.ne'
  have hleft := ((q.hdP s hmem).hasDerivAt hn).mul (hH.pow 2)
  have heq : (fun r => q.dP r * g.H r ^ 2) =ᶠ[𝓝 s]
      (fun r => -(M * r * X.chi (r / g.R)) / (g.H r + 6 * b)) := by
    filter_upwards [hn] with r hr'
    rw [(hq r hr').1]
    have hy := g.width_pos r
    have hw : 0 < g.H r + 6 * b := by positivity
    field_simp
    <;> ring
  have hd := hleft.unique (hright.congr_of_eventuallyEq heq)
  have hzeq : q.zm =ᶠ[𝓝 s] g.zmid := by
    filter_upwards [hn] with r hr'
    exact (hq r hr').2
  have hzm := ((q.hzm s hmem).hasDerivAt hn).unique
    (hz.congr_of_eventuallyEq hzeq)
  rw [Profile.excess, Profile.lap, if_neg hs.1.ne', hzm]
  apply bulk_shape_eq hs.1 (g.width_pos s) hW g.R_pos (hq s hmem).1
  simpa [Function.comp_def] using hd
set_option maxHeartbeats 800000 in
private theorem bulk_shape_bound {ai aj b R a : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hb : 0 < b) (ha : 0 < a)
    (hR : 0 < R) (hRi : R < ai) (hRj : R < aj) (X : Cutoff) :
    ∃ K > 0, ∀ s y t v : ℝ, s ∈ Icc 0 R → y ∈ Icc 0 (1 + ai + aj) →
      t ∈ Icc 0 a → v ∈ Icc (-1 : ℝ) 1 →
      bulkShape y t v (s / R) (X.chi (s / R)) (X.dchi (s / R))
        (Real.sqrt (ai ^ 2 - s ^ 2))⁻¹ (Real.sqrt (aj ^ 2 - s ^ 2))⁻¹
        (y + 6 * b)⁻¹ ≤ K := by
  let B : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 R ×ˢ
    (Icc 0 (1 + ai + aj) ×ˢ (Icc 0 a ×ˢ Icc (-1 : ℝ) 1))
  let F := fun p : ℝ × ℝ × ℝ × ℝ =>
    bulkShape p.2.1 p.2.2.1 p.2.2.2 (p.1 / R)
      (X.chi (p.1 / R)) (X.dchi (p.1 / R))
      (Real.sqrt (ai ^ 2 - p.1 ^ 2))⁻¹ (Real.sqrt (aj ^ 2 - p.1 ^ 2))⁻¹
      (p.2.1 + 6 * b)⁻¹
  have hB : IsCompact B :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hne : B.Nonempty :=
    ⟨(0, 0, 0, 0), ⟨le_rfl, hR.le⟩, ⟨le_rfl, by positivity⟩,
      ⟨le_rfl, ha.le⟩, ⟨by norm_num, by norm_num⟩⟩
  have hr : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => p.1 / R) B := by fun_prop
  have harg : MapsTo (fun p : ℝ × ℝ × ℝ × ℝ => p.1 / R) B (Icc (0 : ℝ) 1) := by
    intro p hp
    exact ⟨div_nonneg hp.1.1 hR.le, (div_le_one hR).2 hp.1.2⟩
  have hc : ContinuousOn X.chi (Icc 0 1) :=
    fun s hs => (X.h1 s hs).continuousWithinAt
  have hd : ContinuousOn X.dchi (Icc 0 1) :=
    fun s hs => (X.h2 s hs).continuousWithinAt
  have hχ := hc.comp hr harg
  have hdχ := hd.comp hr harg
  have hinv (A : ℝ) (hA : R < A) :
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => (Real.sqrt (A ^ 2 - p.1 ^ 2))⁻¹) B := by
    apply ContinuousOn.inv₀
    · fun_prop
    · intro p hp
      have hs : p.1 ∈ Icc 0 R := hp.1
      have hlt := hs.2.trans_lt hA
      exact (Real.sqrt_pos.2 (by nlinarith [hs.1])).ne'
  have hi := hinv ai hRi
  have hj := hinv aj hRj
  have hw : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1 + 6 * b)⁻¹) B := by
    apply ContinuousOn.inv₀
    · fun_prop
    · intro p hp
      have hy : 0 ≤ p.2.1 := hp.2.1.1
      positivity
  have hy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1) B := by fun_prop
  have ht : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) B := by fun_prop
  have hv : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) B := by fun_prop
  have h2 : ContinuousOn (fun _ : ℝ × ℝ × ℝ × ℝ => (2 : ℝ)) B := continuousOn_const
  have h23 : ContinuousOn (fun _ : ℝ × ℝ × ℝ × ℝ => (2 / 3 : ℝ)) B := continuousOn_const
  have hL := (((h2.mul hχ).add (hr.mul hdχ)).neg.mul hw).add
    (((ht.mul (hi.add hj)).mul hχ).mul ((h2.mul hw).add (hy.mul (hw.pow 2))))
  have hE := (((hv.pow 2).div_const 2).mul hL).neg.sub
    ((((hv.mul ht).mul ((hj.sub hi).div_const 2)).mul hχ).mul hw)
  have hF : ContinuousOn F B :=
    (((h2.mul (hv.pow 2)).mul ht).mul ((hχ.mul hw).pow 2)).add
      ((h23.mul hy).mul (hE.pow 2))
  obtain ⟨p, _, hp⟩ := hB.exists_isMaxOn hne hF
  refine ⟨|F p| + 1, by positivity, ?_⟩
  intro s y t v hs hy' ht' hv'
  have hm : F (s, y, t, v) ≤ F p :=
    hp (show (s, y, t, v) ∈ B from ⟨hs, hy', ht', hv'⟩)
  exact hm.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
-- At fixed slip the bulk compliance stays bounded after normalizing the profile.
private theorem hocking_bulk_bound {ai aj μ b R : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b)
    (hR : 0 < R) (hRi : R < ai) (hRj : R < aj) (X : Cutoff) :
    ∃ K > 0, ∀ (g : Gap) (q : g.Profile) (M : ℝ), g.ai = ai → g.aj = aj →
      g.R = R → g.h ≤ 1 → 0 < M →
      (∀ s ∈ Icc 0 g.R, q.dP s =
        -(M * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + 6 * b)) ∧
        q.zm s = g.zmid s) →
      bulkCost q μ ≤ K * M ^ 2 := by
  let a := 2 * ai * aj / (ai + aj)
  have ha : 0 < a := by unfold a; positivity
  have hRm : R < min ai aj := lt_min hRi hRj
  have hm := hR.trans hRm
  let rho := 1 - R / min ai aj
  have h0 : 0 < rho := sub_pos.mpr ((div_lt_one hm).2 hRm)
  have h1 : rho < 1 := sub_lt_self _ (div_pos hR hm)
  have hrr : (1 - rho) * min ai aj = R := by
    unfold rho
    rw [sub_sub_cancel, div_mul_cancel₀ _ hm.ne']
  obtain ⟨_, _, hwidth⟩ := Gap.H_bounds hai haj h0 h1
  obtain ⟨K, hK, hbound⟩ := bulk_shape_bound hai haj hb ha hR hRi hRj X
  refine ⟨1 / (2 * μ) * (R * (2 * Real.pi * R * K)), by positivity, ?_⟩
  intro g q M hi hj hr hh hM hq
  have hag : g.ahm = a := by
    unfold ahm a
    rw [hi, hj]
  let f := fun s zt : ℝ => 2 * zt ^ 2 * q.dP s ^ 2 + 2 / 3 * q.excess s zt ^ 2
  have hinner (s : ℝ) (hs : s ∈ Ioo 0 g.R) :
      (∫ zt in (-g.zi s - q.zm s)..(g.zj s - q.zm s), f s zt) ≤ K * M ^ 2 := by
    have hsR : s ≤ R := hs.2.le.trans hr.le
    have hs' : s ∈ Icc 0 g.R := ⟨hs.1.le, hs.2.le⟩
    have hw := hwidth g hi hj s hs.1.le (hsR.trans hrr.ge)
    have hy := g.width_pos s
    have hy' : g.H s ≤ 1 + ai + aj := by
      unfold H zi zj
      rw [hi, hj]
      linarith [Real.sqrt_nonneg (ai ^ 2 - s ^ 2), Real.sqrt_nonneg (aj ^ 2 - s ^ 2)]
    have ht : s ^ 2 / g.H s ≤ a := by
      have hl := hw.1
      rw [hag] at hl
      have hl' : s ^ 2 / a ≤ g.H s := by linarith [g.h_pos]
      rw [div_le_iff₀ hy, mul_comm a]
      exact (div_le_iff₀ ha).1 hl'
    let i := (Real.sqrt (ai ^ 2 - s ^ 2))⁻¹
    let j := (Real.sqrt (aj ^ 2 - s ^ 2))⁻¹
    have hH : HasDerivAt g.H (s * (i + j)) s := by
      convert hw.2.2.2.1 using 1
      <;> simp only [i, j, div_eq_mul_inv]
      <;> ring
    have hz : HasDerivAt g.zmid (s * ((j - i) / 2)) s := by
      convert hw.2.2.2.2 using 1
      <;> simp only [i, j, div_eq_mul_inv]
      <;> ring
    have hlen : (g.zj s - q.zm s) - (-g.zi s - q.zm s) = g.H s := by
      unfold H
      ring
    have hab : -g.zi s - q.zm s ≤ g.zj s - q.zm s := by linarith
    calc
      _ ≤ ((g.zj s - q.zm s) - (-g.zi s - q.zm s)) * (K * M ^ 2 / g.H s) := by
        apply interval_upper hab (by positivity)
        intro zt hzt
        have hv : zt / g.H s ∈ Icc (-1 : ℝ) 1 := by
          obtain ⟨hl, hu⟩ := hzt
          rw [(hq s hs').2] at hl hu
          unfold zmid at hl hu
          constructor
          · apply (le_div_iff₀ hy).2
            unfold H at hy ⊢
            linarith
          · apply (div_le_iff₀ hy).2
            unfold H at hy ⊢
            linarith
        apply (le_div_iff₀ hy).2
        rw [mul_comm (f s zt)]
        unfold f
        rw [g.bulk_scale q X hb hq hs hH hz zt, mul_comm K, hr]
        exact mul_le_mul_of_nonneg_left
          (hbound s (g.H s) (s ^ 2 / g.H s) (zt / g.H s)
            ⟨hs.1.le, hsR⟩ ⟨hy.le, hy'⟩ ⟨by positivity, ht⟩ hv) (sq_nonneg M)
      _ = K * M ^ 2 := by rw [hlen, mul_div_cancel₀ _ hy.ne']
  have hout :
      (∫ s in (0 : ℝ)..g.R, 2 * Real.pi * s *
        ∫ zt in (-g.zi s - q.zm s)..(g.zj s - q.zm s), f s zt) ≤
      (g.R - 0) * (2 * Real.pi * R * (K * M ^ 2)) := by
    apply interval_upper g.R_pos.le (by positivity)
    intro s hs
    have hs0 := hs.1
    calc
      _ ≤ 2 * Real.pi * s * (K * M ^ 2) :=
        mul_le_mul_of_nonneg_left (hinner s hs) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs.2.le.trans hr.le) (by positivity)) (by positivity)
  have heq : bulkCost q μ = q.compliance μ 0 0 := by
    simp [bulkCost, Profile.compliance]
  rw [heq, q.compliance_radial hμ le_rfl le_rfl]
  simp only [zero_div, zero_mul, add_zero]
  calc
    _ ≤ 1 / (2 * μ) * ((g.R - 0) * (2 * Real.pi * R * (K * M ^ 2))) :=
      mul_le_mul_of_nonneg_left hout (by positivity)
    _ = _ := by rw [hr]; ring
private theorem hocking_force_lower {ai aj b R a : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hb : 0 < b) (ha : 0 < a)
    (hR : 0 < R) (hRR : R ≤ (1 - (1 / 2 : ℝ)) * min ai aj) (X : Cutoff) :
    ∃ δ > 0, ∃ k > 0, ∀ (g : Gap) (q : g.Profile) (M : ℝ), g.ai = ai → g.aj = aj →
      g.R = R → g.h ≤ δ → 0 < M →
      (∀ s ∈ Icc 0 g.R, q.dP s =
        -(M * s * X.chi (s / g.R)) / (g.H s ^ 2 * (g.H s + 6 * b)) ∧
        q.zm s = g.zmid s) →
      k * M * Real.log (a / g.h) ≤ q.force := by
  obtain ⟨C, hC, hc⟩ := Gap.H_bounds hai haj (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hcont := (X.h1 0 (by constructor <;> norm_num)).continuousWithinAt
  obtain ⟨r, hr, hχ⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
  let T := min R (r * R / 2)
  have hT : 0 < T := lt_min hR (by positivity)
  have hTR : T ≤ R := min_le_left _ _
  have hTr : T ≤ r * R / 2 := min_le_right _ _
  let B := (1 + C) ^ 2 * ((1 + C) * R ^ 2 + 6 * b)
  have hB : 0 < B := by unfold B; positivity
  let k := Real.pi / (2 * B)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨δ, hd, hδ⟩ := small_log ha (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.log a - 2 * Real.log T)
  refine ⟨min δ (T ^ 2), lt_min hd (by positivity), k / 4, by positivity, ?_⟩
  intro g q M hi hj hgr hh hM hq
  have hd' := (le_min_iff.mp hh).1
  have hhT := (le_min_iff.mp hh).2
  have hroot : Real.sqrt g.h ≤ T := by
    have h := Real.sqrt_le_sqrt hhT
    rwa [Real.sqrt_sq hT.le] at h
  have hroot0 := Real.sqrt_pos.2 g.h_pos
  have hlog := (hδ g.h g.h_pos hd').2
  have hlog' : Real.log (a / g.h) / 4 ≤ Real.log T - Real.log (Real.sqrt g.h) := by
    rw [Real.log_div ha.ne' g.h_pos.ne'] at hlog ⊢
    rw [Real.log_sqrt g.h_pos.le]
    linarith
  let f := fun s : ℝ => -(Real.pi * s ^ 2 * q.dP s)
  have hfc : ContinuousOn f (Icc 0 g.R) := by
    have hc' : ContinuousOn q.dP (Icc 0 g.R) :=
      fun s hs => (q.hdP s hs).continuousWithinAt
    exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hc').neg
  have harg (s : ℝ) (hs : s ∈ Icc 0 g.R) : s / g.R ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg hs.1 g.R_pos.le, (div_le_one g.R_pos).2 hs.2⟩
  have hfe (s : ℝ) (hs : s ∈ Icc 0 g.R) :
      f s = Real.pi * M * s ^ 3 * X.chi (s / g.R) /
        (g.H s ^ 2 * (g.H s + 6 * b)) := by
    unfold f
    rw [(hq s hs).1]
    ring
  have hfn (s : ℝ) (hs : s ∈ Icc 0 g.R) : 0 ≤ f s := by
    rw [hfe s hs]
    have := X.nonneg _ (harg s hs)
    have := g.width_pos s
    have := hs.1
    positivity
  have hsub : Icc (Real.sqrt g.h) T ⊆ Icc 0 g.R := by
    intro s hs
    exact ⟨hroot0.le.trans hs.1, hs.2.trans (hTR.trans hgr.ge)⟩
  have hcomp : ∀ s ∈ Icc (Real.sqrt g.h) T, k * M / s ≤ f s := by
    intro s hs
    have hs' := hsub hs
    have hs0 := hroot0.trans_le hs.1
    have hsR := hs.2.trans hTR
    have hχ' : 1 / 2 ≤ X.chi (s / g.R) := by
      have hdist : dist (s / g.R) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hs0 g.R_pos)]
        apply (div_lt_iff₀ g.R_pos).2
        rw [hgr]
        nlinarith [hs.2, mul_pos hr hR]
      have hhχ := hχ (harg s hs') hdist
      rw [Real.dist_eq, X.zero, abs_lt] at hhχ
      linarith
    have hsq : g.h ≤ s ^ 2 := by
      have h := pow_le_pow_left₀ hroot0.le hs.1 2
      rwa [Real.sq_sqrt g.h_pos.le] at h
    have hHs : g.H s ≤ (1 + C) * s ^ 2 := by
      have h := (hc g hi hj s hs0.le (hsR.trans hRR)).2.1
      nlinarith
    have hH := g.width_pos s
    have hdB : g.H s ^ 2 * (g.H s + 6 * b) ≤ B * s ^ 4 := by
      have hs2 := pow_le_pow_left₀ hs0.le hsR 2
      have hHs' : g.H s + 6 * b ≤ (1 + C) * R ^ 2 + 6 * b :=
        add_le_add_left (hHs.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))) _
      calc
        _ ≤ ((1 + C) * s ^ 2) ^ 2 * ((1 + C) * R ^ 2 + 6 * b) :=
          mul_le_mul (pow_le_pow_left₀ hH.le hHs 2) hHs' (by positivity) (by positivity)
        _ = B * s ^ 4 := by unfold B; ring
    rw [hfe s hs']
    calc
      k * M / s = (Real.pi * M * s ^ 3 * (1 / 2)) / (B * s ^ 4) := by
        unfold k
        field_simp
        <;> ring
      _ ≤ Real.pi * M * s ^ 3 * X.chi (s / g.R) /
          (g.H s ^ 2 * (g.H s + 6 * b)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hχ' (by positivity)) hdB
          (by positivity) (mul_nonneg (by positivity) (X.nonneg _ (harg s hs')))
  have hfi : IntervalIntegrable f volume 0 g.R :=
    hfc.intervalIntegrable_of_Icc g.R_pos.le
  have hfi' : IntervalIntegrable f volume (Real.sqrt g.h) T :=
    (hfc.mono hsub).intervalIntegrable_of_Icc hroot
  have hki : IntervalIntegrable (fun s : ℝ => k * M / s) volume (Real.sqrt g.h) T := by
    have hcont' : ContinuousOn (fun s : ℝ => k * M / s) (Icc (Real.sqrt g.h) T) := by
      exact continuousOn_const.div continuousOn_id fun s hs => (hroot0.trans_le hs.1).ne'
    exact hcont'.intervalIntegrable_of_Icc hroot
  have hprim : (∫ s in Real.sqrt g.h..T, k * M / s) =
      k * M * (Real.log T - Real.log (Real.sqrt g.h)) := by
    rw [mul_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => k * M * Real.log s) _ hki
    intro s hs
    rw [uIcc_of_le hroot] at hs
    have hsp := hroot0.trans_le hs.1
    convert (Real.hasDerivAt_log hsp.ne').const_mul (k * M) using 1
    <;> simp [div_eq_mul_inv]
  have hm := intervalIntegral.integral_mono_on hroot hki hfi' hcomp
  rw [hprim] at hm
  have hmono : (∫ s in Real.sqrt g.h..T, f s) ≤ ∫ s in (0 : ℝ)..g.R, f s := by
    rw [intervalIntegral.integral_of_le hroot, intervalIntegral.integral_of_le g.R_pos.le]
    apply setIntegral_mono_set hfi.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hfn s ⟨hs.1.le, hs.2⟩
    · exact Eventually.of_forall fun s hs =>
        ⟨hroot0.trans hs.1, hs.2.trans (hTR.trans hgr.ge)⟩
  rw [q.force_eq, ← intervalIntegral.integral_neg]
  change k / 4 * M * Real.log (a / g.h) ≤ ∫ s in (0 : ℝ)..g.R, f s
  apply le_trans _ (hm.trans hmono)
  nlinarith only [mul_le_mul_of_nonneg_left hlog' (mul_pos hk hM).le]
private theorem bulk_force_bound {ai aj μ b R a : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b) (ha : 0 < a)
    (hR : 0 < R) (hRi : R < ai) (hRj : R < aj)
    (hRR : R ≤ (1 - (1 / 2 : ℝ)) * min ai aj) (X : Cutoff) :
    ∃ δ > 0, ∃ K > 0, ∀ (g : Gap) (q : g.Profile), g.ai = ai → g.aj = aj →
      g.R = R → g.h ≤ δ → q.IsHocking X b → 0 < Real.log (a / g.h) →
      bulkCost q μ * Real.log (a / g.h) ^ 2 ≤ K * q.force ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hocking_bulk_bound hai haj hμ hb hR hRi hRj X
  obtain ⟨δ, hd, k, hk, hf⟩ := hocking_force_lower hai haj hb ha hR hRR X
  refine ⟨min δ 1, lt_min hd zero_lt_one, C / k ^ 2, by positivity, ?_⟩
  intro g q hi hj hr hh hq hl
  obtain ⟨M, hM, hq⟩ := hq
  have h1 := hc g q M hi hj hr (le_min_iff.mp hh).2 hM hq
  have h2 := hf g q M hi hj hr (le_min_iff.mp hh).1 hM hq
  calc
    _ ≤ C * M ^ 2 * Real.log (a / g.h) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = C / k ^ 2 * (k * M * Real.log (a / g.h)) ^ 2 := by
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2)
      (by positivity)
private theorem work_algebra {F U V C B D W K A L d : ℝ}
    (hD : 0 ≤ D) (hW : 0 ≤ W) (hK : 0 < K) (hL : 0 < L) (hd : 0 < d)
    (hf : F = U + V) (hu : U ^ 2 ≤ B * D) (hv : V ^ 2 ≤ C * W)
    (hb : B * L ^ 2 ≤ K * F ^ 2) (hr : F ^ 2 / C ≤ (A + 1) * L)
    (hs : (1 + d) * K * (A + 1) ≤ d ^ 2 * L) :
    F ^ 2 / C ≤ d * D + (1 + d) * W := by
  by_cases hc : 0 < C
  · have hF := (div_le_iff₀ hc).1 hr
    have hB : (1 + d) * B ≤ d ^ 2 * C := by
      apply le_of_mul_le_mul_right _ (show 0 < L ^ 2 by positivity)
      calc
        _ = (1 + d) * (B * L ^ 2) := by ring
        _ ≤ (1 + d) * (K * F ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ (1 + d) * (K * ((A + 1) * L * C)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hK.le) (by positivity)
        _ = ((1 + d) * K * (A + 1)) * (L * C) := by ring
        _ ≤ (d ^ 2 * L) * (L * C) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring
    have hsq : d * F ^ 2 ≤ (1 + d) * U ^ 2 + d * (1 + d) * V ^ 2 := by
      rw [hf]
      nlinarith only [sq_nonneg (U - d * V)]
    apply (div_le_iff₀ hc).2
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ (1 + d) * U ^ 2 + d * (1 + d) * V ^ 2 := hsq
      _ ≤ (1 + d) * (B * D) + d * (1 + d) * (C * W) :=
        add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
          (mul_le_mul_of_nonneg_left hv (by positivity))
      _ = (1 + d) * B * D + d * (1 + d) * (C * W) := by ring
      _ ≤ d ^ 2 * C * D + d * (1 + d) * (C * W) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hB hD) _
      _ = _ := by ring
  · exact le_trans (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hc))
      (by positivity)
private theorem fixed_radius_lower {ai aj μ b R a d : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b) (ha : 0 < a)
    (haeq : 2 * ai * aj / (ai + aj) = a)
    (hR : 0 < R) (hRi : R < ai) (hRj : R < aj)
    (hRR : R ≤ (1 - (1 / 2 : ℝ)) * min ai aj) (hd : 0 < d) (X : Cutoff) :
    ∃ δ > 0, ∃ E : ℝ, ∀ (g : Gap), g.ai = ai → g.aj = aj → g.R = R → g.h ≤ δ →
      ∀ (u : E3 → E3) (G : E3 → M3) (tri trj : E3 → E3), g.IsSqueezeFlow u G tri trj →
      (Real.pi * μ * a ^ 2 / (2 * b) + 3 * Real.pi * μ * a / 4) * Real.log (a / g.h) - E ≤
        (1 + d) * g.squeezeDissip μ b G tri trj := by
  let A := Real.pi * μ * a ^ 2 / (2 * b)
  let P := 3 * Real.pi * μ / 2
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨δ₁, hδ₁, C, hc⟩ := fixed_log_error hai haj hμ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hb hR ha haeq X
  obtain ⟨δ₂, hδ₂, K, hK, hk⟩ :=
    bulk_force_bound hai haj hμ hb ha hR hRi hRj hRR X
  obtain ⟨δ₃, hδ₃, hl₃⟩ := small_log ha (by norm_num : (0 : ℝ) < 1) C
  obtain ⟨δ₄, hδ₄, hl₄⟩ := small_log ha (show 0 < d ^ 2 by positivity)
    ((1 + d) * K * (A + 1))
  obtain ⟨Q, hQ, hwidth⟩ := Gap.H_bounds hai haj
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let J := a / 2 * (Real.log (R ^ 2 / a) - Real.log a) - Q * a ^ 2 / 2 * R ^ 2
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄), C - P * J, ?_⟩
  intro g hi hj hr hh u G tri trj hu
  obtain ⟨hh₁₂, hh₃₄⟩ := le_min_iff.mp hh
  obtain ⟨hh₁, hh₂⟩ := le_min_iff.mp hh₁₂
  obtain ⟨hh₃, hh₄⟩ := le_min_iff.mp hh₃₄
  obtain ⟨q, hq⟩ := (g.thm2_iii_profiles_exist X).2.1 b hb.le
  have hgR := hr.le.trans hRR
  have he := hc g q hi hj hh₁ hr.ge hgR hq
  have hL := (hl₃ g.h g.h_pos hh₃).1
  have hCL := (hl₃ g.h g.h_pos hh₃).2
  have hKL := (hl₄ g.h g.h_pos hh₄).2
  have hbulk := hk g q hi hj hr hh₂ hq hL
  have hres : q.force ^ 2 / q.compliance μ b b ≤ (A + 1) * Real.log (a / g.h) := by
    change q.resistance μ b b ≤ _
    change |q.resistance μ b b - A * Real.log (a / g.h)| ≤ C at he
    nlinarith only [(abs_le.mp he).2, hCL]
  obtain ⟨U, V, hforce, hU, hV⟩ := g.stress_work hμ hb q hu
  have hw := work_algebra (dissip_nonneg hμ g.exterior G) (g.wall_nonneg hμ hb tri trj)
    hK hL hd hforce hU hV hbulk hres hKL
  change q.resistance μ b b ≤
    d * dissip μ g.exterior G + (1 + d) * g.wallDissip μ b tri trj at hw
  have hag : g.ahm = a := by rw [ahm, hi, hj, haeq]
  have hrad := g.radial_log_lower ha hQ (by
    intro s hs
    have h := hwidth g hi hj s hs.1 (hs.2.trans hgR)
    rw [hag] at h
    exact ⟨h.1, h.2.2.1⟩)
  rw [hr] at hrad
  change a / 2 * Real.log (a / g.h) + J ≤ _ at hrad
  have hdiss := (g.hoop_floor hμ hu).trans (g.lens_dissip_le hμ hu)
  rw [hr] at hdiss
  have hhoop := (mul_le_mul_of_nonneg_left hrad hP.le).trans hdiss
  change |q.resistance μ b b - A * Real.log (a / g.h)| ≤ C at he
  have hlow := (abs_le.mp he).1
  change (A + 3 * Real.pi * μ * a / 4) * Real.log (a / g.h) - (C - P * J) ≤
    (1 + d) * (dissip μ g.exterior G + g.wallDissip μ b tri trj)
  unfold P at hhoop ⊢
  nlinarith only [hlow, hw, hhoop]
private theorem exact_lower_uniform {ai aj μ b a d : ℝ}
    (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b) (ha : 0 < a)
    (haeq : 2 * ai * aj / (ai + aj) = a) (hd : 0 < d) (X : Cutoff) :
    ∃ δ > 0, ∃ E : ℝ, ∀ (g : Gap) (Rex : ℝ), g.ai = ai → g.aj = aj → g.h ≤ δ →
      g.IsExactResistance μ b Rex →
      (Real.pi * μ * a ^ 2 / (2 * b) + 3 * Real.pi * μ * a / 4) * Real.log (a / g.h) - E ≤
        (1 + d) * Rex := by
  let R := min ai aj / 2
  have hm : 0 < min ai aj := lt_min hai haj
  have hR : 0 < R := by unfold R; positivity
  have hRi : R < ai := by
    unfold R
    linarith [min_le_left ai aj]
  have hRj : R < aj := by
    unfold R
    linarith [min_le_right ai aj]
  have hRR : R ≤ (1 - (1 / 2 : ℝ)) * min ai aj := by
    unfold R
    exact le_of_eq (by ring)
  obtain ⟨δ, hδ, E, he⟩ :=
    fixed_radius_lower hai haj hμ hb ha haeq hR hRi hRj hRR hd X
  refine ⟨δ, hδ, E, ?_⟩
  intro g Rex hi hj hh hex
  let g' : Gap := { g with
    R := R
    R_pos := hR
    R_lt_ai := by rw [hi]; exact hRi
    R_lt_aj := by rw [hj]; exact hRj }
  have hp : 0 < 1 + d := by positivity
  rw [mul_comm (1 + d), ← div_le_iff₀ hp]
  apply hex.2
  rintro D ⟨u, G, tri, trj, hu, rfl⟩
  have hu' : g'.IsSqueezeFlow u G tri trj :=
    ⟨hu.l2_u, hu.l2_G, hu.l2_tri, hu.l2_trj, hu.green, hu.div, hu.imperm_i, hu.imperm_j⟩
  apply (div_le_iff₀ hp).2
  rw [mul_comm _ (1 + d)]
  exact he g' hi hj rfl hh u G tri trj hu'
end Gap
private theorem exact_lower {ai aj μ b : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : Gap) (Rex : ℝ), g.ai = ai → g.aj = aj → g.h ≤ δ →
      g.IsExactResistance μ b Rex →
      Real.pi * μ * g.ahm ^ 2 / (2 * b) + 3 * Real.pi * μ * g.ahm / 4 - ε ≤
        Rex / Real.log (g.ahm / g.h) := by
  intro ε he
  let a := 2 * ai * aj / (ai + aj)
  have ha : 0 < a := by unfold a; positivity
  let T := Real.pi * μ * a ^ 2 / (2 * b) + 3 * Real.pi * μ * a / 4
  have hT : 0 < T := by unfold T; positivity
  let d := ε / (2 * T)
  have hd : 0 < d := by unfold d; positivity
  have heq : d * T = ε / 2 := by
    unfold d
    field_simp
    <;> ring
  obtain ⟨δ₁, hδ₁, E, hlow⟩ := Gap.exact_lower_uniform hai haj hμ hb ha rfl hd Cutoff.quadratic
  obtain ⟨δ₂, hδ₂, hlog⟩ := small_log ha (show 0 < ε / 2 by positivity) E
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro g Rex hi hj hh hex
  obtain ⟨hh₁, hh₂⟩ := le_min_iff.mp hh
  have h := hlow g Rex hi hj hh₁ hex
  obtain ⟨hl, hE⟩ := hlog g.h g.h_pos hh₂
  have hag : g.ahm = a := by rw [Gap.ahm, hi, hj]
  rw [hag]
  change T - ε ≤ Rex / Real.log (a / g.h)
  change T * Real.log (a / g.h) - E ≤ (1 + d) * Rex at h
  have ht : (1 + d) * (T - ε) ≤ T - ε / 2 := by
    nlinarith only [heq, mul_pos hd he]
  apply (le_div_iff₀ hl).2
  apply le_of_mul_le_mul_left _ (show 0 < 1 + d by positivity)
  calc
    _ = (1 + d) * (T - ε) * Real.log (a / g.h) := by ring
    _ ≤ (T - ε / 2) * Real.log (a / g.h) :=
      mul_le_mul_of_nonneg_right ht hl.le
    _ ≤ T * Real.log (a / g.h) - E := by nlinarith only [hE]
    _ ≤ _ := h
/-- The exact resistance at fixed equal slip `b > 0`: its lower limit divided by `ln (a_hm/h)` is at
least `π μ a_hm²/(2b) + 3π μ a_hm/4`. -/
theorem thm2_iii_exact {ai aj μ b : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : Gap) (Rex : ℝ), g.ai = ai → g.aj = aj → g.h ≤ δ → g.h < g.ahm →
      g.IsExactResistance μ b Rex →
      Real.pi * μ * g.ahm ^ 2 / (2 * b) + 3 * Real.pi * μ * g.ahm / 4 - ε ≤
        Rex / Real.log (g.ahm / g.h) := by
  intro ε he
  obtain ⟨δ, hδ, h⟩ := exact_lower hai haj hμ hb ε he
  exact ⟨δ, hδ, fun g Rex hi hj hh _ hex => h g Rex hi hj hh hex⟩

private theorem capture_algebra {A T t ε L Q R : ℝ}
    (hT : 0 < T) (ht : 0 < t) (he : 0 < ε) (hl : 0 < L)
    (hAt : A = t * T)
    (hq : Q ≤ (A + ε * T / (2 * (1 + t + ε))) * L)
    (hr : T - ε * T / (2 * (1 + t + ε)) ≤ R / L) :
    Q / R ≤ t + ε := by
  let d := ε * T / (2 * (1 + t + ε))
  have hd : 0 < d := by unfold d; positivity
  have hdT : d < T := by
    unfold d
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + t + ε))]
    nlinarith [mul_pos hT ht, mul_pos hT he]
  have hde : d * (1 + t + ε) = ε * T / 2 := by
    unfold d
    field_simp
    <;> ring
  change T - d ≤ R / L at hr
  change Q ≤ (A + d) * L at hq
  have hr' := (le_div_iff₀ hl).1 hr
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (sub_pos.mpr hdT) hl) hr'
  have hc : A + d ≤ (t + ε) * (T - d) := by
    nlinarith only [hAt, hde, mul_pos he hT]
  apply (div_le_iff₀ hR).2
  calc
    Q ≤ (A + d) * L := hq
    _ ≤ (t + ε) * (T - d) * L := mul_le_mul_of_nonneg_right hc hl.le
    _ = (t + ε) * ((T - d) * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
/-- The capture ceiling: at fixed equal slip the family of stress fields reaches in the limit at most
the fraction `(1 + 3b/(2 a_hm))⁻¹ < 1` of the exact resistance. -/
theorem thm2_iii_capture {ai aj μ b rho R0 : ℝ} (hai : 0 < ai) (haj : 0 < aj) (hμ : 0 < μ) (hb : 0 < b)
    (h0 : 0 < rho) (h1 : rho < 1) (hR0 : 0 < R0) (X : Cutoff) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : Gap) (q : g.Profile) (Rex : ℝ), g.ai = ai → g.aj = aj → g.h ≤ δ →
      R0 ≤ g.R → g.R ≤ (1 - rho) * min ai aj → q.IsHocking X b → g.IsExactResistance μ b Rex →
      q.resistance μ b b / Rex ≤ (1 + 3 * b / (2 * g.ahm))⁻¹ + ε ∧ (1 + 3 * b / (2 * g.ahm))⁻¹ < 1 := by
  intro ε he
  let a := 2 * ai * aj / (ai + aj)
  have ha : 0 < a := by unfold a; positivity
  let A := Real.pi * μ * a ^ 2 / (2 * b)
  let T := A + 3 * Real.pi * μ * a / 4
  let t := (1 + 3 * b / (2 * a))⁻¹
  have hA : 0 < A := by unfold A; positivity
  have hT : 0 < T := by unfold T; positivity
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by
    unfold t
    apply inv_lt_one_of_one_lt₀
    exact lt_add_of_pos_right _ (by positivity)
  have hAt : A = t * T := by
    have hp : 0 < 1 + 3 * b / (2 * a) := by positivity
    unfold t T A
    field_simp
    <;> ring
  let d := ε * T / (2 * (1 + t + ε))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ₁, hδ₁, C, hc⟩ := fixed_log_error hai haj hμ h0 h1 hb hR0 ha rfl X
  obtain ⟨δ₂, hδ₂, hex⟩ := exact_lower hai haj hμ hb d hd
  obtain ⟨δ₃, hδ₃, hlog⟩ := small_log ha hd C
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro g q Rex hi hj hh hr hr' hq hrex
  obtain ⟨hh₁, hh₂₃⟩ := le_min_iff.mp hh
  obtain ⟨hh₂, hh₃⟩ := le_min_iff.mp hh₂₃
  have hq' := hc g q hi hj hh₁ hr hr' hq
  have hrx := hex g Rex hi hj hh₂ hrex
  obtain ⟨hl, hC⟩ := hlog g.h g.h_pos hh₃
  have hag : g.ahm = a := by rw [Gap.ahm, hi, hj]
  rw [hag] at hrx ⊢
  change T - d ≤ Rex / Real.log (a / g.h) at hrx
  change |q.resistance μ b b - A * Real.log (a / g.h)| ≤ C at hq'
  have hupper : q.resistance μ b b ≤ (A + d) * Real.log (a / g.h) := by
    nlinarith only [(abs_le.mp hq').2, hC]
  exact ⟨capture_algebra hT ht he hl hAt hupper hrx, ht1⟩
end SuspensionViscosity