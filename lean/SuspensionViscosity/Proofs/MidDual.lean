-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Proofs.MidBranch
public import SuspensionViscosity.Proofs.Lattice
/-!
# The convective force of the cell flow in the dual norm of a shell
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
private theorem frob_self_nn (A : M3) : 0 ≤ frob A A := by
  unfold frob
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
private theorem normF_sq (A : M3) : normF A ^ 2 = frob A A := by
  exact Real.sq_sqrt (frob_self_nn A)
private theorem gradSq_nn (G : E3 → M3) : 0 ≤ gradSq G := by
  exact integral_nonneg fun x => frob_self_nn (G x)
private theorem e3_norm_sq (x : E3) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
private theorem coord_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [e3_norm_sq]
    exact Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]
private theorem mulV_norm_bound (A : M3) (x : E3) :
    ‖mulV A x‖ ≤ normF A * ‖x‖ := by
  have h : ‖mulV A x‖ ^ 2 ≤ (normF A * ‖x‖) ^ 2 := by
    rw [e3_norm_sq, mul_pow, normF_sq, e3_norm_sq]
    unfold frob
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    change (∑ j, A i j * x j) ^ 2 ≤
      (∑ j, A i j * A i j) * ∑ j, x j ^ 2
    simp only [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hn : 0 ≤ normF A := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hn (norm_nonneg x), norm_nonneg (mulV A x)]
private theorem inner_mulV_bound (A : M3) (u w : E3) :
    ‖⟪mulV A u, w⟫‖ ≤ normF A * ‖u‖ * ‖w‖ := by
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (mulV_norm_bound A u) (norm_nonneg w))
private theorem int_frob_self {μ : Measure E3} {G : E3 → M3}
    (hG : ∀ i j, MemLp (fun x => G x i j) 2 μ) :
    Integrable (fun x => frob (G x) (G x)) μ := by
  have h : ∀ i j, Integrable (fun x => G x i j * G x i j) μ := by
    intro i j
    simpa only [sq] using (hG i j).integrable_sq
  unfold frob
  simp only [Fin.sum_univ_three]
  exact (((h 0 0).add (h 0 1)).add (h 0 2) |>.add
    (((h 1 0).add (h 1 1)).add (h 1 2))).add
      (((h 2 0).add (h 2 1)).add (h 2 2))
private theorem inner_mulV_meas {μ : Measure E3} {G : E3 → M3} {u w : E3 → E3}
    (hG : ∀ i j, AEStronglyMeasurable (fun x => G x i j) μ)
    (hu : ∀ i, AEStronglyMeasurable (fun x => u x i) μ)
    (hw : ∀ i, AEStronglyMeasurable (fun x => w x i) μ) :
    AEStronglyMeasurable (fun x => ⟪mulV (G x) (u x), w x⟫) μ := by
  have hm : ∀ i, AEStronglyMeasurable (fun x => mulV (G x) (u x) i) μ := by
    intro i
    change AEStronglyMeasurable (fun x => ∑ j, G x i j * u x j) μ
    simp only [Fin.sum_univ_three]
    exact (((hG i 0).mul (hu 0)).add ((hG i 1).mul (hu 1))).add
      ((hG i 2).mul (hu 2))
  have h : ∀ x, ⟪mulV (G x) (u x), w x⟫ =
      ∑ i, w x i * mulV (G x) (u x) i := by
    intro x
    simp [PiLp.inner_apply, Real.inner_apply, mul_comm]
  simp_rw [h, Fin.sum_univ_three]
  exact (((hw 0).mul (hm 0)).add ((hw 1).mul (hm 1))).add
    ((hw 2).mul (hm 2))
private theorem meas_norm_six {μ : Measure E3} {u : E3 → E3}
    (hu : ∀ i, AEStronglyMeasurable (fun x => u x i) μ) :
    AEStronglyMeasurable (fun x => ‖u x‖ ^ 6) μ := by
  have h : ∀ x, ‖u x‖ ^ 6 = (∑ i, u x i ^ 2) ^ 3 := by
    intro x
    rw [← e3_norm_sq]
    ring
  simp_rw [h, Fin.sum_univ_three]
  exact ((((hu 0).pow 2).add ((hu 1).pow 2)).add ((hu 2).pow 2)).pow 3
private theorem shell_open (a L : ℝ) : IsOpen (shell a L) := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
private theorem shell_volume {a L : ℝ} (ha : 0 < a) (hL : 1 < L) :
    volume (shell a L) < ⊤ ∧ vol (shell a L) ≤ (2 * L) ^ 3 * a ^ 3 := by
  have hR : 0 < L * a := mul_pos (by linarith) ha
  let z : E3 := WithLp.toLp 2 (fun _ => L * a)
  let t := 2 * (L * a)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hvol, hmeas, hfin⟩ := vol_slabCell ht ht ht
  have hsub : shell a L ⊆ (fun x => z + x) ⁻¹' slabCell t t t := by
    intro x hx
    have hcoord : ∀ i, 0 < L * a + x i ∧ L * a + x i < t := by
      intro i
      have hi := abs_lt.mp ((coord_le_norm x i).trans_lt hx.2)
      unfold t
      constructor <;> linarith [hi.1, hi.2]
    change (0 ≤ L * a + x 0 ∧ L * a + x 0 < t) ∧
      (0 < L * a + x 1 ∧ L * a + x 1 < t) ∧
      (0 ≤ L * a + x 2 ∧ L * a + x 2 < t)
    exact ⟨⟨(hcoord 0).1.le, (hcoord 0).2⟩, hcoord 1,
      ⟨(hcoord 2).1.le, (hcoord 2).2⟩⟩
  have hle : volume (shell a L) ≤ volume (slabCell t t t) := by
    refine (measure_mono hsub).trans_eq ?_
    exact (measurePreserving_add_left volume z).measure_preimage hmeas.nullMeasurableSet
  refine ⟨hle.trans_lt hfin, ?_⟩
  calc
    vol (shell a L) ≤ vol (slabCell t t t) :=
      ENNReal.toReal_mono hfin.ne hle
    _ = t * t * t := hvol
    _ = (2 * L) ^ 3 * a ^ 3 := by unfold t; ring
private theorem sqrt_six {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ 6 = x ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hx]
private theorem le_large_six {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (x + 1) ^ 6 := by
  have h : 1 ≤ (x + 1) ^ 5 := one_le_pow₀ (by linarith)
  calc
    x ≤ x + 1 := by linarith
    _ ≤ (x + 1) ^ 5 * (x + 1) := le_mul_of_one_le_left (by linarith) h
    _ = (x + 1) ^ 6 := by ring
private theorem product_young (g u w : ℝ) :
    g * u * w ≤ g ^ 2 + u ^ 6 + w ^ 6 + 1 := by
  nlinarith only [sq_nonneg (g - u * w), sq_nonneg (u ^ 2 - w ^ 2),
    sq_nonneg (u ^ 3 - u), sq_nonneg (w ^ 3 - w),
    sq_nonneg (u ^ 2 - 1), sq_nonneg (w ^ 2 - 1),
    sq_nonneg g, sq_nonneg u, sq_nonneg w,
    sq_nonneg (u ^ 3), sq_nonneg (w ^ 3)]
private theorem product_young_scaled {b P Q W : ℝ}
    (hb : 0 < b) (hP : 0 < P) (hQ : 0 < Q) (hW : 0 < W)
    (g u w : ℝ) :
    g * u * w ≤ b * P * Q * W *
      ((Q ^ 2)⁻¹ * g ^ 2 + (P ^ 6)⁻¹ * u ^ 6 +
        (W ^ 6)⁻¹ * w ^ 6 + (b ^ 6)⁻¹) := by
  have h := mul_le_mul_of_nonneg_left
    (product_young (b ^ 3 * g / Q) (b * u / P) (b * w / W))
    (show 0 ≤ P * Q * W / b ^ 5 by positivity)
  calc
    g * u * w = P * Q * W / b ^ 5 *
        (b ^ 3 * g / Q * (b * u / P) * (b * w / W)) := by
          field_simp
          <;> ring
    _ ≤ P * Q * W / b ^ 5 *
        ((b ^ 3 * g / Q) ^ 2 + (b * u / P) ^ 6 +
          (b * w / W) ^ 6 + 1) := h
    _ = b * P * Q * W *
        ((Q ^ 2)⁻¹ * g ^ 2 + (P ^ 6)⁻¹ * u ^ 6 +
          (W ^ 6)⁻¹ * w ^ 6 + (b ^ 6)⁻¹) := by
          field_simp
          <;> ring
private theorem product_integral_pos {μ : Measure E3} [IsFiniteMeasure μ]
    {f g u w : E3 → ℝ} {b V P Q W : ℝ}
    (hb : 0 < b) (hP : 0 < P) (hQ : 0 < Q) (hW : 0 < W)
    (hv : (μ univ).toReal ≤ V * b ^ 6)
    (hf : AEStronglyMeasurable f μ)
    (hpoint : ∀ x, ‖f x‖ ≤ g x * u x * w x)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hu : Integrable (fun x => u x ^ 6) μ)
    (hw : Integrable (fun x => w x ^ 6) μ)
    (hg' : ∫ x, g x ^ 2 ∂μ ≤ Q ^ 2)
    (hu' : ∫ x, u x ^ 6 ∂μ ≤ P ^ 6)
    (hw' : ∫ x, w x ^ 6 ∂μ ≤ W ^ 6) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ (3 + V) * b * P * Q * W := by
  let d : E3 → ℝ := fun x =>
    (Q ^ 2)⁻¹ * g x ^ 2 + (P ^ 6)⁻¹ * u x ^ 6 +
      (W ^ 6)⁻¹ * w x ^ 6 + (b ^ 6)⁻¹
  have h₁ := hg.const_mul ((Q ^ 2)⁻¹)
  have h₂ := hu.const_mul ((P ^ 6)⁻¹)
  have h₃ := hw.const_mul ((W ^ 6)⁻¹)
  have h₄ : Integrable (fun _ : E3 => (b ^ 6)⁻¹) μ := integrable_const _
  have hd : Integrable d μ := ((h₁.add h₂).add h₃).add h₄
  have hdom : ∀ x, ‖f x‖ ≤ b * P * Q * W * d x := by
    intro x
    exact (hpoint x).trans (product_young_scaled hb hP hQ hW _ _ _)
  have hfi : Integrable f μ :=
    (hd.const_mul (b * P * Q * W)).mono' hf (ae_of_all _ hdom)
  have hdi : ∫ x, d x ∂μ ≤ 3 + V := by
    have hg₁ : (Q ^ 2)⁻¹ * (∫ x, g x ^ 2 ∂μ) ≤ 1 := by
      calc
        _ ≤ (Q ^ 2)⁻¹ * Q ^ 2 :=
          mul_le_mul_of_nonneg_left hg' (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hu₁ : (P ^ 6)⁻¹ * (∫ x, u x ^ 6 ∂μ) ≤ 1 := by
      calc
        _ ≤ (P ^ 6)⁻¹ * P ^ 6 :=
          mul_le_mul_of_nonneg_left hu' (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hw₁ : (W ^ 6)⁻¹ * (∫ x, w x ^ 6 ∂μ) ≤ 1 := by
      calc
        _ ≤ (W ^ 6)⁻¹ * W ^ 6 :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hv₁ : (μ univ).toReal * (b ^ 6)⁻¹ ≤ V := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hv
    have h₁₂ : Integrable (fun x =>
        (Q ^ 2)⁻¹ * g x ^ 2 + (P ^ 6)⁻¹ * u x ^ 6) μ := h₁.add h₂
    have h₁₂₃ : Integrable (fun x =>
        (Q ^ 2)⁻¹ * g x ^ 2 + (P ^ 6)⁻¹ * u x ^ 6 +
          (W ^ 6)⁻¹ * w x ^ 6) μ := h₁₂.add h₃
    unfold d
    rw [integral_add h₁₂₃ h₄,
      integral_add h₁₂ h₃, integral_add h₁ h₂,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul]
    change (Q ^ 2)⁻¹ * (∫ x, g x ^ 2 ∂μ) +
      (P ^ 6)⁻¹ * (∫ x, u x ^ 6 ∂μ) +
      (W ^ 6)⁻¹ * (∫ x, w x ^ 6 ∂μ) +
      (μ univ).toReal * (b ^ 6)⁻¹ ≤ 3 + V
    linarith
  refine ⟨hfi, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, b * P * Q * W * d x ∂μ :=
      integral_mono hfi.norm (hd.const_mul _) hdom
    _ = b * P * Q * W * ∫ x, d x ∂μ := integral_const_mul _ _
    _ ≤ b * P * Q * W * (3 + V) :=
      mul_le_mul_of_nonneg_left hdi (by positivity)
    _ = (3 + V) * b * P * Q * W := by ring
private theorem product_integral {μ : Measure E3} [IsFiniteMeasure μ]
    {f g u w : E3 → ℝ} {b V P Q W : ℝ}
    (hb : 0 < b) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hv : (μ univ).toReal ≤ V * b ^ 6)
    (hf : AEStronglyMeasurable f μ)
    (hpoint : ∀ x, ‖f x‖ ≤ g x * u x * w x)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hu : Integrable (fun x => u x ^ 6) μ)
    (hw : Integrable (fun x => w x ^ 6) μ)
    (hg' : ∫ x, g x ^ 2 ∂μ ≤ Q ^ 2)
    (hu' : ∫ x, u x ^ 6 ∂μ ≤ P ^ 6)
    (hw' : ∫ x, w x ^ 6 ∂μ ≤ W ^ 6) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ (3 + V) * b * P * Q * W := by
  have H : ∀ t : ℝ, 0 < t →
      Integrable f μ ∧ |∫ x, f x ∂μ| ≤
        (3 + V) * b * (P + t) * (Q + t) * (W + t) := by
    intro t ht
    exact product_integral_pos hb (by linarith : 0 < P + t)
      (by linarith : 0 < Q + t) (by linarith : 0 < W + t)
      hv hf hpoint hg hu hw
      (hg'.trans (pow_le_pow_left₀ hQ (by linarith) 2))
      (hu'.trans (pow_le_pow_left₀ hP (by linarith) 6))
      (hw'.trans (pow_le_pow_left₀ hW (by linarith) 6))
  refine ⟨(H 1 one_pos).1, ?_⟩
  have ht : Tendsto
      (fun t : ℝ => (3 + V) * b * (P + t) * (Q + t) * (W + t))
      (𝓝[>] 0) (𝓝 ((3 + V) * b * P * Q * W)) := by
    have hc : Continuous
        (fun t : ℝ => (3 + V) * b * (P + t) * (Q + t) * (W + t)) := by
      fun_prop
    simpa only [ContinuousWithinAt, add_zero] using
      hc.continuousWithinAt (x := 0) (s := Ioi 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (H t ht').2
/-- Hölder's and Sobolev's inequality on a shell: a gradient in `L²` times a velocity in `L⁶`. -/
theorem shell_dual_bound {L : ℝ} (hL : 1 < L) : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ), 0 < a →
    ∀ (u : E3 → E3) (G : E3 → M3) (P Q : ℝ), 0 ≤ P → 0 ≤ Q →
      (∀ i, AEStronglyMeasurable (fun x => u x i) (volume.restrict (shell a L))) →
      (∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict (shell a L))) →
      IntegrableOn (fun x => ‖u x‖ ^ 6) (shell a L) volume →
      ∫ x in shell a L, ‖u x‖ ^ 6 ≤ P ^ 6 → ∫ x in shell a L, frob (G x) (G x) ≤ Q ^ 2 →
      (∀ w Gw, IsH10Sigma (shell a L) w Gw → IntegrableOn (fun x => ⟪mulV (G x) (u x), w x⟫) (shell a L) volume) ∧
      DualNormLe (shell a L) (fun x => mulV (G x) (u x)) (C * a ^ (1 / 2 : ℝ) * P * Q) := by
  obtain ⟨S, hS, hsob⟩ := shell_sobolev
  have hL₀ : 0 < L := by linarith
  refine ⟨(3 + (2 * L) ^ 3) * (S + 1), by positivity, ?_⟩
  intro a ha u G P Q hP hQ hu hG hui hub hGb
  let μ := volume.restrict (shell a L)
  obtain ⟨hfin, hvol⟩ := shell_volume ha hL
  have hμ : μ univ = volume (shell a L) := by
    simp [μ]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact hfin⟩
  have hv : (μ univ).toReal ≤ (2 * L) ^ 3 * Real.sqrt a ^ 6 := by
    rw [hμ, sqrt_six ha.le]
    exact hvol
  have hgi : Integrable (fun x => normF (G x) ^ 2) μ := by
    simp_rw [normF_sq]
    exact int_frob_self hG
  have hgb : ∫ x, normF (G x) ^ 2 ∂μ ≤ Q ^ 2 := by
    simp_rw [normF_sq]
    exact hGb
  have H : ∀ w Gw, IsH10Sigma (shell a L) w Gw →
      Integrable (fun x => ⟪mulV (G x) (u x), w x⟫) μ ∧
      |∫ x, ⟪mulV (G x) (u x), w x⟫ ∂μ| ≤
        (3 + (2 * L) ^ 3) * Real.sqrt a * P * Q *
          ((S + 1) * Real.sqrt (gradSq Gw)) := by
    intro w Gw hw
    obtain ⟨hwi, hwb⟩ := hsob a L w Gw hw
    have hwm : ∀ i, AEStronglyMeasurable (fun x => w x i) μ := by
      intro i
      exact (hw.l2_w i).aestronglyMeasurable.restrict
    have hw₆ : ∫ x, ‖w x‖ ^ 6 ∂μ ≤ ((S + 1) * Real.sqrt (gradSq Gw)) ^ 6 := by
      calc
        _ ≤ ∫ x, ‖w x‖ ^ 6 :=
          integral_mono_measure Measure.restrict_le_self
            (ae_of_all _ fun x => by positivity) hwi
        _ ≤ S * gradSq Gw ^ 3 := hwb
        _ ≤ (S + 1) ^ 6 * gradSq Gw ^ 3 :=
          mul_le_mul_of_nonneg_right (le_large_six hS.le)
            (pow_nonneg (gradSq_nn Gw) _)
        _ = ((S + 1) * Real.sqrt (gradSq Gw)) ^ 6 := by
          rw [mul_pow, sqrt_six (gradSq_nn Gw)]
    exact product_integral
      (g := fun x => normF (G x)) (u := fun x => ‖u x‖)
      (w := fun x => ‖w x‖) (Real.sqrt_pos.2 ha) hP hQ
      (show 0 ≤ (S + 1) * Real.sqrt (gradSq Gw) by positivity)
      hv (inner_mulV_meas (fun i j => (hG i j).aestronglyMeasurable) hu hwm)
      (fun x => inner_mulV_bound _ _ _) hgi hui hwi.integrableOn hgb hub hw₆
  refine ⟨fun w Gw hw => (H w Gw hw).1, ?_⟩
  intro w Gw hw
  unfold pairing
  refine (H w Gw hw).2.trans_eq ?_
  rw [← Real.sqrt_eq_rpow]
  ring
private structure ShellVelocity (s : Set E3) (u : E3 → E3) (P : ℝ) : Prop where
  nonneg : 0 ≤ P
  meas : ∀ i, AEStronglyMeasurable (fun x => u x i) (volume.restrict s)
  int : IntegrableOn (fun x => ‖u x‖ ^ 6) s volume
  bound : ∫ x in s, ‖u x‖ ^ 6 ≤ P ^ 6
private structure ShellGradient (s : Set E3) (G : E3 → M3) (Q : ℝ) : Prop where
  nonneg : 0 ≤ Q
  mem : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict s)
  bound : ∫ x in s, frob (G x) (G x) ≤ Q ^ 2
private structure ShellForce (s : Set E3) (f : E3 → E3) (B : ℝ) : Prop where
  int : ∀ w G, IsH10Sigma s w G →
    IntegrableOn (fun x => ⟪f x, w x⟫) s volume
  bound : DualNormLe s f B
private theorem ShellForce.add {s : Set E3} {f g : E3 → E3} {B C : ℝ}
    (hf : ShellForce s f B) (hg : ShellForce s g C) :
    ShellForce s (fun x => f x + g x) (B + C) := by
  constructor
  · intro w G hw
    simp only [inner_add_left]
    exact (hf.int w G hw).add (hg.int w G hw)
  · intro w G hw
    have h₁ := hf.bound w G hw
    have h₂ := hg.bound w G hw
    unfold pairing at *
    simp only [inner_add_left]
    rw [integral_add (hf.int w G hw) (hg.int w G hw), add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
private theorem dual_of_ae_le {s : Set E3} {f g : E3 → E3} {B C : ℝ}
    (hf : DualNormLe s f B) (heq : ∀ᵐ x ∂(volume.restrict s), g x = f x)
    (hle : B ≤ C) : DualNormLe s g C := by
  intro w G hw
  have he : pairing s g w = pairing s f w := by
    unfold pairing
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  rw [he]
  exact (hf w G hw).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
private def ShellProductBound (L C : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (u : E3 → E3) (G : E3 → M3) (P Q : ℝ),
    ShellVelocity (shell a L) u P → ShellGradient (shell a L) G Q →
    ShellForce (shell a L) (fun x => mulV (G x) (u x))
      (C * Real.sqrt a * P * Q)
private theorem exists_shell_product_bound {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ShellProductBound L C := by
  obtain ⟨C, hC, h⟩ := shell_dual_bound hL
  refine ⟨C, hC, ?_⟩
  intro a ha u G P Q hu hG
  obtain ⟨hi, hb⟩ :=
    h a ha u G P Q hu.nonneg hG.nonneg hu.meas hG.mem hu.int hu.bound hG.bound
  exact ⟨hi, by simpa only [Real.sqrt_eq_rpow] using hb⟩
private theorem mulV_add_left' (A B : M3) (u : E3) :
    mulV (A + B) u = mulV A u + mulV B u := by
  ext i
  simp [mulV, add_mul, Finset.sum_add_distrib]
private theorem mulV_add_right' (A : M3) (u v : E3) :
    mulV A (u + v) = mulV A u + mulV A v := by
  simpa only [mulVL_apply] using (mulVL A).map_add u v
private theorem convect_sub_expand (A D : M3) (u d : E3) :
    mulV (A + D) (u + d) - mulV A u =
      mulV D u + mulV A d + mulV D d := by
  rw [mulV_add_left', mulV_add_right', mulV_add_right']
  abel
private theorem shell_difference_bound {L a C P Q p q : ℝ}
    {u d f : E3 → E3} {A D : E3 → M3}
    (hC : ShellProductBound L C) (ha : 0 < a)
    (hu : ShellVelocity (shell a L) u P)
    (hA : ShellGradient (shell a L) A Q)
    (hd : ShellVelocity (shell a L) d p)
    (hD : ShellGradient (shell a L) D q)
    (heq : ∀ᵐ x ∂(volume.restrict (shell a L)),
      f x = mulV (A x + D x) (u x + d x) - mulV (A x) (u x)) :
    DualNormLe (shell a L) f (C * Real.sqrt a * (P * q + p * Q + p * q)) := by
  have h₁ := hC a ha u D P q hu hD
  have h₂ := hC a ha d A p Q hd hA
  have h₃ := hC a ha d D p q hd hD
  apply dual_of_ae_le ((h₁.add h₂).add h₃).bound
  · filter_upwards [heq] with x hx
    rw [hx, convect_sub_expand]
  · exact le_of_eq (by ring)
private theorem slab_sub {l : ℝ} {u v : E3 → E3} {G H : E3 → M3}
    (hv : IsSlabField l l l v H) (hu : IsSlabField l l l u G) :
    IsSlabField l l l (fun x => v x - u x) (fun x => H x - G x) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hv.add (hu.smul (-1 : ℝ))
private theorem translated_meas {f : E3 → ℝ} (hf : LocallyIntegrable f volume)
    (c : E3) (s : Set E3) :
    AEStronglyMeasurable (fun x => f (c + x)) (volume.restrict s) := by
  exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_add_left volume c).quasiMeasurePreserving).restrict
section
open scoped Pointwise
private def horizontalShift (l : ℝ) : (Fin 2 → ℤ) →+ E3 where
  toFun := slabShift l l
  map_zero' := by simp [slabShift]
  map_add' := by
    intro m n
    simp [slabShift, add_mul, add_smul]
    <;> abel
private theorem horizontal_coords (l : ℝ) (m : Fin 2 → ℤ) :
    slabShift l l m 0 = (m 0 : ℝ) * l ∧
    slabShift l l m 1 = 0 ∧
    slabShift l l m 2 = (m 1 : ℝ) * l := by
  simp [slabShift, basisVec]
private theorem horizontal_small {l : ℝ} (hl : 0 < l)
    (g : (horizontalShift l).range)
    (h₀ : |(g : E3) 0| < l) (h₂ : |(g : E3) 2| < l) : g = 0 := by
  have hz (z : ℤ) (h : |(z : ℝ) * l| < l) : z = 0 := by
    rw [abs_mul, abs_of_pos hl] at h
    have h' : |(z : ℝ)| < 1 := by
      by_contra! hn
      exact (not_lt_of_ge (le_mul_of_one_le_left hl.le hn)) h
    have h'' : (-1 : ℤ) < z ∧ z < 1 := by
      exact_mod_cast abs_lt.mp h'
    omega
  obtain ⟨m, hm⟩ := g.property
  change slabShift l l m = (g : E3) at hm
  apply Subtype.ext
  change (g : E3) = (0 : E3)
  rw [← hm] at h₀ h₂ ⊢
  rw [(horizontal_coords l m).1] at h₀
  rw [(horizontal_coords l m).2.2] at h₂
  simp [slabShift, hz (m 0) h₀, hz (m 1) h₂]
private def horizontalCell (l : ℝ) : Set E3 :=
  {x | (0 ≤ x 0 ∧ x 0 < l) ∧ (0 ≤ x 2 ∧ x 2 < l)}
private theorem measurable_horizontalCell (l : ℝ) :
    MeasurableSet (horizontalCell l) := by
  have hm (i : Fin 3) : Measurable (fun x : E3 => x i) :=
    (show Continuous (fun x : E3 => x i) by fun_prop).measurable
  have h (i : Fin 3) : MeasurableSet {x : E3 | 0 ≤ x i ∧ x i < l} :=
    (hm i) measurableSet_Ico
  exact (h 0).inter (h 2)
private theorem horizontal_fundamental {l : ℝ} (hl : 0 < l)
    [Countable (horizontalShift l).range] :
    IsAddFundamentalDomain (horizontalShift l).range (horizontalCell l)
      (volume : Measure E3) where
  nullMeasurableSet := (measurable_horizontalCell l).nullMeasurableSet
  ae_covers := by
    refine ae_of_all _ fun x => ?_
    let m : Fin 2 → ℤ := ![-⌊x 0 / l⌋, -⌊x 2 / l⌋]
    refine ⟨⟨horizontalShift l m, ⟨m, rfl⟩⟩, ?_⟩
    change slabShift l l m + x ∈ horizontalCell l
    have ht (u : ℝ) :
        0 ≤ -(⌊u / l⌋ : ℝ) * l + u ∧ -(⌊u / l⌋ : ℝ) * l + u < l := by
      have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (u / l))
      have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (u / l))
      constructor <;> linarith
    simp only [horizontalCell, mem_setOf_eq, PiLp.add_apply,
      (horizontal_coords l m).1, (horizontal_coords l m).2.2]
    simpa [m] using And.intro (ht (x 0)) (ht (x 2))
  aedisjoint := by
    intro g h hne
    apply Disjoint.aedisjoint
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have hg := mem_vadd_set_iff_neg_vadd_mem.mp hx
    have hh := mem_vadd_set_iff_neg_vadd_mem.mp hy
    change -(g : E3) + x ∈ horizontalCell l at hg
    change -(h : E3) + x ∈ horizontalCell l at hh
    have hcoord (i : Fin 3)
        (hg' : 0 ≤ (-(g : E3) + x) i ∧ (-(g : E3) + x) i < l)
        (hh' : 0 ≤ (-(h : E3) + x) i ∧ (-(h : E3) + x) i < l) :
        |((g - h : (horizontalShift l).range) : E3) i| < l := by
      change |((g : E3) - (h : E3)) i| < l
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] at hg' hh' ⊢
      exact abs_lt.mpr ⟨by linarith [hg'.1, hh'.2], by linarith [hg'.2, hh'.1]⟩
    exact hne (sub_eq_zero.mp (horizontal_small hl (g - h)
      (hcoord 0 hg.1 hh.1) (hcoord 2 hg.2 hh.2)))
private theorem slab_shell_integral {L a l : ℝ} {c : E3}
    (hL : 1 < L) (ha : 0 < a) (hl : 4 * L * a < l) (hc : c 1 = l / 2)
    (f : E3 → ℝ) (hf : AEStronglyMeasurable f volume)
    (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ (m : Fin 2 → ℤ) x, f (x + slabShift l l m) = f x)
    (hi : IntegrableOn f (slabCell l l l) volume) :
    IntegrableOn (fun x => f (c + x)) (shell a L) volume ∧
      ∫ x in shell a L, f (c + x) ≤ ∫ x in slabCell l l l, f x := by
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < l := lt_trans (by positivity) hl
  letI : Countable (horizontalShift l).range :=
    (Set.countable_range (horizontalShift l)).to_subtype
  let B : Set E3 := c +ᵥ shell a L
  have hB : MeasurableSet B := (shell_open a L).measurableSet.const_vadd c
  have hcoord (x : E3) (hx : x ∈ B) (i : Fin 3) :
      -(L * a) < x i - c i ∧ x i - c i < L * a := by
    have hr := mem_vadd_set_iff_neg_vadd_mem.mp hx
    change -c + x ∈ shell a L at hr
    have ht := abs_lt.mp ((coord_le_norm (-c + x) i).trans_lt hr.2)
    simp only [PiLp.add_apply, PiLp.neg_apply] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hdis : ∀ g : (horizontalShift l).range, g ≠ 0 → Disjoint B (g +ᵥ B) := by
    intro g hg
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    have hy := mem_vadd_set_iff_neg_vadd_mem.mp hx'
    change -(g : E3) + x ∈ B at hy
    have hgi (i : Fin 3) : |(g : E3) i| < l := by
      have h₁ := hcoord x hx i
      have h₂ := hcoord _ hy i
      simp only [PiLp.add_apply, PiLp.neg_apply] at h₂
      apply abs_lt.mpr
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    exact hg (horizontal_small hl₀ g (hgi 0) (hgi 2))
  have hper : ∀ (g : (horizontalShift l).range) x, f (g +ᵥ x) = f x := by
    intro g x
    obtain ⟨m, hm⟩ := g.property
    change slabShift l l m = (g : E3) at hm
    change f ((g : E3) + x) = f x
    rw [← hm, add_comm]
    exact hp m x
  have hsub : horizontalCell l ∩ orbit (horizontalShift l).range B ⊆
      slabCell l l l := by
    intro x hx
    obtain ⟨g, hg⟩ := mem_iUnion.mp hx.2
    have hy := mem_vadd_set_iff_neg_vadd_mem.mp hg
    change -(g : E3) + x ∈ B at hy
    obtain ⟨m, hm⟩ := g.property
    change slabShift l l m = (g : E3) at hm
    have hg₁ : (g : E3) 1 = 0 := by
      rw [← hm]
      exact (horizontal_coords l m).2.1
    have ht := hcoord _ hy 1
    simp only [PiLp.add_apply, PiLp.neg_apply, hg₁, neg_zero, zero_add, hc] at ht
    exact ⟨hx.1.1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hx.1.2⟩
  obtain ⟨hint, heq⟩ := setIntegral_orbit (horizontal_fundamental hl₀)
    (measurable_horizontalCell l) hB hdis hper
  have hiB : IntegrableOn f B volume := hint.mp (hi.mono_set hsub)
  have htr := measurePreserving_vadd c (volume : Measure E3)
  constructor
  · exact (htr.integrableOn_image (measurableEmbedding_const_vadd c)
      (f := f) (s := shell a L)).mp hiB
  · calc
      _ = ∫ x in B, f x :=
        (htr.setIntegral_image_emb (measurableEmbedding_const_vadd c) f
          (shell a L)).symm
      _ = ∫ x in horizontalCell l ∩ orbit (horizontalShift l).range B, f x :=
        heq.symm
      _ ≤ ∫ x in slabCell l l l, f x :=
        integral_mono_measure (Measure.restrict_mono hsub le_rfl)
          (ae_of_all _ hn) hi
end
private theorem slab_shell_gradient {L a l : ℝ} {c : E3}
    {d : E3 → E3} {D : E3 → M3} {e : ℝ}
    (hL : 1 < L) (ha : 0 < a) (hl : 4 * L * a < l) (hc : c 1 = l / 2)
    (hd : IsSlabField l l l d D) (he : 0 ≤ e)
    (hb : ∫ x in slabCell l l l, frob (D x) (D x) ≤ e ^ 2) :
    ShellGradient (shell a L) (fun x => D (c + x)) e := by
  have hm : ∀ i j, AEStronglyMeasurable (fun x => D x i j) volume :=
    fun i j => (hd.weak.locInt_G i j).aestronglyMeasurable
  have hmi : ∀ i j, MemLp (fun x => D (c + x) i j) 2
      (volume.restrict (shell a L)) := by
    intro i j
    have h := slab_shell_integral hL ha hl hc (fun x => D x i j ^ 2)
      ((hm i j).pow 2) (fun x => sq_nonneg _)
      (fun m x => by rw [hd.per_G m x]) (hd.l2_G i j).integrable_sq
    exact (memLp_two_iff_integrable_sq
      (translated_meas (hd.weak.locInt_G i j) c (shell a L))).2 h.1
  have hfm : AEStronglyMeasurable (fun x => frob (D x) (D x)) volume := by
    have h : ∀ i j, AEStronglyMeasurable (fun x => D x i j * D x i j) volume :=
      fun i j => (hm i j).mul (hm i j)
    unfold frob
    simp only [Fin.sum_univ_three]
    exact (((h 0 0).add (h 0 1)).add (h 0 2) |>.add
      (((h 1 0).add (h 1 1)).add (h 1 2))).add
        (((h 2 0).add (h 2 1)).add (h 2 2))
  have h := slab_shell_integral hL ha hl hc (fun x => frob (D x) (D x))
    hfm (fun x => frob_self_nn _) (fun m x => by rw [hd.per_G m x])
    (int_frob_self hd.l2_G)
  exact ⟨he, hmi, h.2.trans hb⟩
private theorem slab_shell_bounds {L : ℝ} (hL : 1 < L) :
    ∃ N : ℝ, 0 < N ∧ ∀ (a l : ℝ) (c : E3) (d : E3 → E3) (D : E3 → M3) (e : ℝ),
      0 < a → 4 * L * a < l → c 1 = l / 2 → IsSlabField l l l d D → 0 ≤ e →
      (∫ x in slabCell l l l, frob (D x) (D x) ≤ e ^ 2) →
      ShellVelocity (shell a L) (fun x => d (c + x)) (N * e) ∧
      ShellGradient (shell a L) (fun x => D (c + x)) e := by
  obtain ⟨S, hS, hsob⟩ := slab_sobolev
  refine ⟨S + 1, by positivity, ?_⟩
  intro a l c d D e ha hl hc hd he hb
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < l := lt_trans (by positivity) hl
  obtain ⟨hi, h₆⟩ := hsob l hl₀ d D hd
  have hm : ∀ i, AEStronglyMeasurable (fun x => d x i) volume :=
    fun i => (hd.weak.locInt_u i).aestronglyMeasurable
  have h := slab_shell_integral hL ha hl hc (fun x => ‖d x‖ ^ 6)
    (meas_norm_six hm) (fun x => by positivity)
    (fun m x => by rw [hd.per_w m x]) hi
  refine ⟨⟨by positivity, fun i => translated_meas (hd.weak.locInt_u i) c _,
    h.1, ?_⟩, slab_shell_gradient hL ha hl hc hd he hb⟩
  have hn : 0 ≤ ∫ x in slabCell l l l, frob (D x) (D x) :=
    integral_nonneg fun x => frob_self_nn _
  calc
    _ ≤ ∫ x in slabCell l l l, ‖d x‖ ^ 6 := h.2
    _ ≤ S * (∫ x in slabCell l l l, frob (D x) (D x)) ^ 3 := h₆
    _ ≤ S * (e ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hb 3) hS.le
    _ ≤ (S + 1) ^ 6 * (e ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_right (le_large_six hS.le) (by positivity)
    _ = ((S + 1) * e) ^ 6 := by ring
private def jacobian3 (u : E3 → E3) (x : E3) : M3 :=
  Matrix.of fun i j => fderiv ℝ u x (basisVec j) i
private theorem jacobian3_apply (u : E3 → E3) (x v : E3) :
    mulV (jacobian3 u x) v = fderiv ℝ u x v := by
  have h : ∀ j, mulVL (jacobian3 u x) (basisVec j) =
      fderiv ℝ u x (basisVec j) := by
    intro j
    ext i
    rw [mulVL_apply, mulV_basisVec]
    rfl
  rw [← mulVL_apply]
  calc
    mulVL (jacobian3 u x) v =
        mulVL (jacobian3 u x) (∑ j, v j • basisVec j) := by
          rw [sum_smul_basisVec]
    _ = fderiv ℝ u x (∑ j, v j • basisVec j) := by
      simp only [map_sum, map_smul, h]
    _ = fderiv ℝ u x v := by rw [sum_smul_basisVec]
private theorem shear_mulV (γ : ℝ) (x : E3) :
    mulV (SlabArrangement.shearGrad γ) x = (γ * x 1) • basisVec 0 := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [mulV, SlabArrangement.shearGrad, outer, basisVec,
      Fin.sum_univ_three]
  · simp [mulV, SlabArrangement.shearGrad, outer, basisVec,
      Fin.sum_univ_three, hi, Ne.symm hi]
private theorem weak_sub {u v : E3 → E3} {A B : E3 → M3}
    (hu : IsWeakGrad u A) (hv : IsWeakGrad v B) :
    IsWeakGrad (fun x => u x - v x) (fun x => A x - B x) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.smul (-1 : ℝ))
private theorem weak_midRel {l γ : ℝ} {u : E3 → E3} {G : E3 → M3}
    (hu : IsSlabField l l l u G) :
    IsWeakGrad (midRel γ l u) (fun x => SlabArrangement.shearGrad γ + G x) := by
  have h := (isWeakGrad_affine (-((γ * l / 2) • basisVec 0))
    (SlabArrangement.shearGrad γ)).add hu.weak
  have he : (fun x => -((γ * l / 2) • basisVec 0) +
      mulV (SlabArrangement.shearGrad γ) x + u x) = midRel γ l u := by
    funext x
    rw [shear_mulV]
    unfold midRel
    abel
  rw [he] at h
  exact h
private theorem weak_translate_smooth {v : E3 → E3} (hv : ContDiff ℝ 1 v) (c : E3) :
    IsWeakGrad (fun x => v (x - c)) (fun x => jacobian3 v (x - c)) := by
  have hc : ContDiff ℝ 1 (fun x : E3 => x - c) :=
    contDiff_id.sub contDiff_const
  have h := isWeakGrad_of_contDiff (hv.comp hc)
  have he : ∀ x, fderiv ℝ (v ∘ fun y => y - c) x = fderiv ℝ v (x - c) := by
    intro x
    have hh := ((hv.differentiable (by norm_num)) (x - c)).hasFDerivAt.comp
      x ((hasFDerivAt_id x).sub_const c)
    simpa using hh.fderiv
  unfold jacobian3
  simp_rw [he] at h
  exact h
private theorem mid_rel_and_gradient {L a l γ : ℝ} {c : E3}
    {ut d v : E3 → E3} {Gt D : E3 → M3}
    (hl : 4 * L * a < l) (hc : c 1 = l / 2)
    (hu : IsSlabField l l l ut Gt) (hd : IsSlabField l l l d D)
    (hv : ContDiff ℝ 1 v)
    (hve : ∀ r ∈ shell a L, v r = uIso γ a r)
    (he : ∀ᵐ x, a ≤ ‖x - c‖ → ‖x - c‖ ≤ l / 4 →
      ut x = uIso γ a (x - c) - (γ * (x - c) 1) • basisVec 0 + d x) :
    ∀ᵐ r ∂(volume.restrict (shell a L)),
      midRel γ l ut (c + r) = v r + d (c + r) ∧
      SlabArrangement.shearGrad γ + Gt (c + r) =
        jacobian3 v r + D (c + r) := by
  let s := (fun x => x - c) ⁻¹' shell a L
  have hs : IsOpen s := (shell_open a L).preimage (continuous_id.sub continuous_const)
  have hrel : ∀ᵐ x, x ∈ s → midRel γ l ut x = v (x - c) + d x := by
    filter_upwards [he] with x hx
    intro hxs
    change x - c ∈ shell a L at hxs
    have hx' := hx hxs.1.le (by linarith [hxs.2])
    unfold midRel
    rw [hx', ← hve (x - c) hxs]
    have hsc : γ * x 1 = γ * (x - c) 1 + γ * l / 2 := by
      simp only [PiLp.sub_apply, hc]
      ring
    rw [hsc, add_smul]
    abel
  have hw := weak_sub (weak_sub (weak_midRel (γ := γ) hu) hd.weak)
    (weak_translate_smooth hv c)
  have hz : ∀ᵐ x ∂(volume.restrict s),
      midRel γ l ut x - d x - v (x - c) = (0 : E3) + mulV 0 x := by
    filter_upwards [ae_restrict_of_ae hrel, ae_restrict_mem hs.measurableSet] with x hx hxs
    rw [hx hxs]
    have hzero : mulV (0 : M3) x = 0 := by
      ext i
      simp [mulV]
    rw [hzero]
    abel
  have hgrad := hw.eq_of_affine_on hs 0 0 hz
  have hg : ∀ᵐ x, x ∈ s →
      SlabArrangement.shearGrad γ + Gt x = jacobian3 v (x - c) + D x := by
    rw [ae_restrict_iff' hs.measurableSet] at hgrad
    filter_upwards [hgrad] with x hx
    intro hxs
    have hh := hx hxs
    change SlabArrangement.shearGrad γ + Gt x - D x - jacobian3 v (x - c) = 0 at hh
    exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hh)
  have htr := (measurePreserving_add_left volume c).quasiMeasurePreserving
  have hr' := htr.ae hrel
  have hg' := htr.ae hg
  filter_upwards [ae_restrict_of_ae hr', ae_restrict_of_ae hg',
    ae_restrict_mem (shell_open a L).measurableSet] with r hr hgr hrs
  have hs' : c + r ∈ s := by
    change c + r - c ∈ shell a L
    simpa only [add_sub_cancel_left] using hrs
  constructor
  · simpa only [add_sub_cancel_left] using hr hs'
  · simpa only [add_sub_cancel_left] using hgr hs'
private theorem uIso_scale {a : ℝ} (ha : 0 < a) (γ : ℝ) {x : E3} (hx : x ≠ 0) :
    uIso γ a x = (γ * a) • uIso 1 1 (a⁻¹ • x) := by
  have hn := norm_pos_iff.mpr hx
  ext i
  simp only [uIso, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
    smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  field_simp
  <;> ring
private theorem smooth_iso_profile :
    ∃ F : E3 → E3, ContDiff ℝ 1 F ∧
      ∀ x : E3, 1 < ‖x‖ → F x = uIso 1 1 x := by
  let b := bumpAt 1 one_pos
  have hb : ContDiff ℝ 1 (fun x : E3 => b x) := b.contDiff
  have hc (i : Fin 3) : ContDiff ℝ 1 (fun x : E3 => x i) := by
    let T : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun x => x i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact T.contDiff
  let r₂ : E3 → ℝ := fun x => ‖x‖ ^ 2 + b x ^ 2
  have hr₂ : ContDiff ℝ 1 r₂ := by
    unfold r₂
    simp only [e3_norm_sq]
    simp only [Fin.sum_univ_three, sq]
    exact (((hc 0).mul (hc 0) |>.add ((hc 1).mul (hc 1))).add
      ((hc 2).mul (hc 2))).add (hb.mul hb)
  have hpos (x : E3) : 0 < r₂ x := by
    by_cases hx : x = 0
    · subst x
      have hzero : b 0 = 1 := by
        apply b.one_of_mem_closedBall
        norm_num [Metric.mem_closedBall, b, bumpAt]
      simp [r₂, hzero]
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) 2)
        (sq_nonneg _)
  let R : E3 → ℝ := fun x => Real.sqrt (r₂ x)
  have hR : ContDiff ℝ 1 R := hr₂.sqrt (fun x => (hpos x).ne')
  have hRp (x : E3) : 0 < R x := Real.sqrt_pos.2 (hpos x)
  have hpow (n : ℕ) : ContDiff ℝ 1 (fun x => R x ^ n) := by
    fun_prop
  have hnum : ContDiff ℝ 1 (fun x : E3 => (5 / 2 : ℝ) * (x 0 * x 1)) :=
    contDiff_const.mul ((hc 0).mul (hc 1))
  have hquot (n : ℕ) : ContDiff ℝ 1
      (fun x : E3 => (5 / 2 : ℝ) * (x 0 * x 1) / R x ^ n) :=
    hnum.div (hpow n) (fun x => pow_ne_zero _ (hRp x).ne')
  have hinv : ContDiff ℝ 1 (fun x : E3 => (1 : ℝ) / (2 * R x ^ 5)) :=
    contDiff_const.div (contDiff_const.mul (hpow 5))
      (fun x => mul_ne_zero (by norm_num) (pow_ne_zero _ (hRp x).ne'))
  let F : E3 → E3 := fun x =>
    x 1 • basisVec 0 - (5 / 2 * (x 0 * x 1) / R x ^ 5) • x -
      ((1 / (2 * R x ^ 5)) • (x 1 • basisVec 0 + x 0 • basisVec 1) -
        (5 / 2 * (x 0 * x 1) / R x ^ 7) • x)
  have h₀ : ContDiff ℝ 1 (fun x : E3 => x 1 • basisVec 0) :=
    (hc 1).smul contDiff_const
  have h₁ : ContDiff ℝ 1 (fun x : E3 => x 0 • basisVec 1) :=
    (hc 0).smul contDiff_const
  have hF : ContDiff ℝ 1 F :=
    (h₀.sub ((hquot 5).smul contDiff_id)).sub
      ((hinv.smul (h₀.add h₁)).sub ((hquot 7).smul contDiff_id))
  refine ⟨F, hF, ?_⟩
  intro x hx
  have hbx : b x = 0 := by
    apply b.zero_of_le_dist
    rw [dist_zero_right]
    exact hx.le
  have he : R x = ‖x‖ := by
    simp [R, r₂, hbx, Real.sqrt_sq (norm_nonneg x)]
  simp [F, uIso, he]
private theorem smooth_profile_bound {L : ℝ} (hL : 1 < L)
    {F : E3 → E3} (hF : ContDiff ℝ 1 F) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : E3, ‖x‖ ≤ L →
      ‖F x‖ ≤ B ∧ frob (jacobian3 F x) (jacobian3 F x) ≤ B ^ 2 := by
  have hd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hm : ∀ i j, Continuous (fun x => jacobian3 F x i j) := by
    intro i j
    change Continuous (fun x => fderiv ℝ F x (basisVec j) i)
    fun_prop
  have hf : Continuous (fun x => frob (jacobian3 F x) (jacobian3 F x)) := by
    unfold frob
    simp only [Fin.sum_univ_three]
    fun_prop
  have hcont : Continuous (fun x => ‖F x‖ + normF (jacobian3 F x)) :=
    hF.continuous.norm.add hf.sqrt
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : E3) L).bddAbove_image hcont.continuousOn
  refine ⟨|b| + 1, by positivity, ?_⟩
  intro x hx
  have hx' : x ∈ Metric.closedBall (0 : E3) L := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hle : ‖F x‖ + normF (jacobian3 F x) ≤ b := hb ⟨x, hx', rfl⟩
  have hn : 0 ≤ normF (jacobian3 F x) := Real.sqrt_nonneg _
  constructor
  · linarith [le_abs_self b]
  · rw [← normF_sq]
    exact pow_le_pow_left₀ hn (by linarith [norm_nonneg (F x), le_abs_self b]) 2
private theorem scaled_jacobian {F : E3 → E3} (hF : ContDiff ℝ 1 F)
    {a : ℝ} (ha : 0 < a) (γ : ℝ) (x : E3) :
    jacobian3 (fun y => (γ * a) • F (a⁻¹ • y)) x =
      γ • jacobian3 F (a⁻¹ • x) := by
  let T : E3 →L[ℝ] E3 := a⁻¹ • ContinuousLinearMap.id ℝ E3
  have hT : HasFDerivAt (fun y : E3 => a⁻¹ • y) T x := T.hasFDerivAt
  have h := (((hF.differentiable (by norm_num)) (a⁻¹ • x)).hasFDerivAt.comp
    x hT).const_smul (γ * a)
  have he : fderiv ℝ (fun y => (γ * a) • F (a⁻¹ • y)) x =
      (γ * a) • (fderiv ℝ F (a⁻¹ • x)).comp T := h.fderiv
  ext i j
  change (fderiv ℝ (fun y => (γ * a) • F (a⁻¹ • y)) x (basisVec j)) i =
    γ * (fderiv ℝ F (a⁻¹ • x) (basisVec j)) i
  rw [he]
  change ((γ * a) • (fderiv ℝ F (a⁻¹ • x) (a⁻¹ • basisVec j))) i = _
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
  field_simp
  <;> ring
private theorem frob_smul_self (r : ℝ) (A : M3) :
    frob (r • A) (r • A) = r ^ 2 * frob A A := by
  unfold frob
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
private theorem iso_extension {L : ℝ} (hL : 1 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ a γ : ℝ, 0 < a → 0 < γ →
      ∃ v : E3 → E3, ContDiff ℝ 1 v ∧
        (∀ x ∈ shell a L, v x = uIso γ a x) ∧
        (∀ x ∈ shell a L, ‖v x‖ ≤ B * γ * a) ∧
        (∀ x ∈ shell a L, frob (jacobian3 v x) (jacobian3 v x) ≤ (B * γ) ^ 2) := by
  obtain ⟨F, hF, he⟩ := smooth_iso_profile
  obtain ⟨B, hB, hb⟩ := smooth_profile_bound hL hF
  refine ⟨B, hB, ?_⟩
  intro a γ ha hγ
  let v : E3 → E3 := fun x => (γ * a) • F (a⁻¹ • x)
  have hv : ContDiff ℝ 1 v := by
    have hi : ContDiff ℝ 1 (fun _ : E3 => a⁻¹) := contDiff_const
    have ho : ContDiff ℝ 1 (fun _ : E3 => γ * a) := contDiff_const
    have hs : ContDiff ℝ 1 (fun x : E3 => a⁻¹ • x) :=
      hi.smul contDiff_id
    exact ho.smul (hF.comp hs)
  have hx : ∀ x ∈ shell a L, 1 < ‖a⁻¹ • x‖ ∧ ‖a⁻¹ • x‖ ≤ L := by
    intro x h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      inv_mul_eq_div]
    exact ⟨(lt_div_iff₀ ha).2 (by simpa using h.1),
      (div_le_iff₀ ha).2 h.2.le⟩
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro x h
    have hn : x ≠ 0 := norm_pos_iff.mp (ha.trans h.1)
    unfold v
    rw [he _ (hx x h).1, uIso_scale ha γ hn]
  · intro x h
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hγ ha)]
    calc
      _ ≤ γ * a * B :=
        mul_le_mul_of_nonneg_left (hb _ (hx x h).2).1 (by positivity)
      _ = B * γ * a := by ring
  · intro x h
    unfold v
    rw [scaled_jacobian hF ha, frob_smul_self]
    calc
      _ ≤ γ ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left (hb _ (hx x h).2).2 (sq_nonneg _)
      _ = (B * γ) ^ 2 := by ring
private theorem smooth_shell_bounds {L a γ B : ℝ} {v : E3 → E3}
    (hL : 1 < L) (ha : 0 < a) (hγ : 0 < γ) (hB : 0 < B)
    (hv : ContDiff ℝ 1 v)
    (hu : ∀ x ∈ shell a L, ‖v x‖ ≤ B * γ * a)
    (hg : ∀ x ∈ shell a L,
      frob (jacobian3 v x) (jacobian3 v x) ≤ (B * γ) ^ 2) :
    ShellVelocity (shell a L) v
      (B * ((2 * L) ^ 3 + 1) * (γ * a * Real.sqrt a)) ∧
    ShellGradient (shell a L) (jacobian3 v)
      (B * ((2 * L) ^ 3 + 1) * (γ * a * Real.sqrt a)) := by
  obtain ⟨hfin, hvol⟩ := shell_volume ha hL
  have hL₀ : 0 < L := by linarith
  let μ := volume.restrict (shell a L)
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  have hmem : ∀ i j, MemLp (fun x => jacobian3 v x i j) 2 μ := by
    intro i j
    have hd : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by norm_num)
    have hh : Continuous (fun x => jacobian3 v x i j) := by
      change Continuous (fun x => fderiv ℝ v x (basisVec j) i)
      fun_prop
    have hsub : shell a L ⊆ Metric.closedBall (0 : E3) (L * a) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2.le
    apply (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).2
    exact ((hh.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) (L * a))).mono_set hsub
  have hvm : ∀ i, AEStronglyMeasurable (fun x => v x i) μ := by
    intro i
    have hvc := hv.continuous
    exact (show Continuous (fun x => v x i) by fun_prop).aestronglyMeasurable
  have hvdom : ∀ᵐ x ∂μ, ‖‖v x‖ ^ 6‖ ≤ (B * γ * a) ^ 6 := by
    filter_upwards [ae_restrict_mem (shell_open a L).measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu x hx) 6
  have hvi : Integrable (fun x => ‖v x‖ ^ 6) μ :=
    (integrable_const ((B * γ * a) ^ 6)).mono' (meas_norm_six hvm) hvdom
  have hμ : (μ univ).toReal = vol (shell a L) := by
    simp [μ, vol]
  have hV : 0 ≤ (2 * L) ^ 3 := by positivity
  constructor
  · refine ⟨by positivity, hvm, hvi, ?_⟩
    calc
      _ ≤ ∫ _ : E3, (B * γ * a) ^ 6 ∂μ := by
        apply integral_mono_ae hvi (integrable_const _)
        filter_upwards [ae_restrict_mem (shell_open a L).measurableSet] with x hx
        exact pow_le_pow_left₀ (norm_nonneg _) (hu x hx) 6
      _ = vol (shell a L) * (B * γ * a) ^ 6 := by
        rw [integral_const, smul_eq_mul]
        exact congrArg (fun t => t * (B * γ * a) ^ 6) hμ
      _ ≤ ((2 * L) ^ 3 + 1) ^ 6 * a ^ 3 * (B * γ * a) ^ 6 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hvol.trans (mul_le_mul_of_nonneg_right (le_large_six hV) (by positivity))
      _ = (B * ((2 * L) ^ 3 + 1) * (γ * a * Real.sqrt a)) ^ 6 := by
        simp only [mul_pow, sqrt_six ha.le]
        ring
  · refine ⟨by positivity, hmem, ?_⟩
    calc
      _ ≤ ∫ _ : E3, (B * γ) ^ 2 ∂μ := by
        apply integral_mono_ae (int_frob_self hmem) (integrable_const _)
        filter_upwards [ae_restrict_mem (shell_open a L).measurableSet] with x hx
        exact hg x hx
      _ = vol (shell a L) * (B * γ) ^ 2 := by
        rw [integral_const, smul_eq_mul]
        exact congrArg (fun t => t * (B * γ) ^ 2) hμ
      _ ≤ ((2 * L) ^ 3 + 1) ^ 2 * a ^ 3 * (B * γ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply hvol.trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg ((2 * L) ^ 3)]
      _ = (B * ((2 * L) ^ 3 + 1) * (γ * a * Real.sqrt a)) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt ha.le]
        ring
private theorem iso_convect_eq {L a γ : ℝ} {v : E3 → E3}
    (he : ∀ x ∈ shell a L, v x = uIso γ a x)
    {x : E3} (hx : x ∈ shell a L) :
    convect (uIso γ a) (uIso γ a) x = mulV (jacobian3 v x) (v x) := by
  have h : v =ᶠ[𝓝 x] uIso γ a := by
    filter_upwards [(shell_open a L).mem_nhds hx] with y hy
    exact he y hy
  rw [jacobian3_apply, h.fderiv_eq, he x hx]
  rfl
private theorem mid_stokes_expansion {L a l γ : ℝ} {c : E3}
    {ut d v : E3 → E3} {Gt D : E3 → M3}
    (hl : 4 * L * a < l) (hc : c 1 = l / 2)
    (hu : IsSlabField l l l ut Gt) (hd : IsSlabField l l l d D)
    (hv : ContDiff ℝ 1 v)
    (hve : ∀ r ∈ shell a L, v r = uIso γ a r)
    (he : ∀ᵐ x, a ≤ ‖x - c‖ → ‖x - c‖ ≤ l / 4 →
      ut x = uIso γ a (x - c) - (γ * (x - c) 1) • basisVec 0 + d x) :
    ∀ᵐ r ∂(volume.restrict (shell a L)),
      midConvect γ l c ut Gt r - convect (uIso γ a) (uIso γ a) r =
        mulV (jacobian3 v r + D (c + r)) (v r + d (c + r)) -
          mulV (jacobian3 v r) (v r) := by
  filter_upwards [mid_rel_and_gradient hl hc hu hd hv hve he,
    ae_restrict_mem (shell_open a L).measurableSet] with r hr hrs
  change mulV (SlabArrangement.shearGrad γ + Gt (c + r)) (midRel γ l ut (c + r)) -
    convect (uIso γ a) (uIso γ a) r = _
  rw [hr.1, hr.2, iso_convect_eq hve hrs]
private theorem rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num
private theorem rpow_seven_halves {x : ℝ} (hx : 0 < x) :
    x ^ (7 / 2 : ℝ) = x ^ 3 * Real.sqrt x := by
  rw [show (7 / 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]
private theorem stokes_energy_scale {a l γ K : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hK : 0 < K) :
    K * γ ^ 2 * a ^ 6 / l ^ 3 =
      (Real.sqrt K * (γ * a * Real.sqrt a) * (a / l) ^ (3 / 2 : ℝ)) ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, mul_pow, Real.sq_sqrt ha.le,
    rpow_three_halves_sq (by positivity)]
  field_simp
  <;> ring
private theorem stokes_scalar_bound {a γ C B N k t : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hC : 0 < C) (hB : 0 < B)
    (hN : 0 < N) (hk : 0 < k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let R := γ * a * Real.sqrt a
    let e := k * R * t
    C * Real.sqrt a * (B * R * e + N * e * (B * R) + N * e * e) ≤
      C * (B * k + N * k * B + N * k ^ 2) * t *
        (γ ^ 2 * a ^ (7 / 2 : ℝ)) := by
  dsimp only
  rw [rpow_seven_halves ha]
  have ht₂ : t ^ 2 ≤ t := by nlinarith
  have hs : (γ * a * Real.sqrt a) ^ 2 = γ ^ 2 * a ^ 3 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
    ring
  calc
    _ = C * Real.sqrt a * (γ * a * Real.sqrt a) ^ 2 *
        ((B * k + N * k * B) * t + N * k ^ 2 * t ^ 2) := by ring
    _ ≤ C * Real.sqrt a * (γ * a * Real.sqrt a) ^ 2 *
        ((B * k + N * k * B) * t + N * k ^ 2 * t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_left ht₂ (by positivity)) _
    _ = C * (B * k + N * k * B + N * k ^ 2) * t *
        (γ ^ 2 * (a ^ 3 * Real.sqrt a)) := by rw [hs]; ring
/-- If the flow in the cell differs from that of the isolated sphere near the sphere by a field `d` with gradient
norm `O(γ a³ l^{-3/2})`, the convective forces differ by `O((a/l)^{3/2}) γ² a^{7/2}` in the dual norm. -/
theorem mid_dual_stokes {L : ℝ} (hL : 1 < L) (K : ℝ) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧
    ∀ (a l γ : ℝ) (c : E3) (ut d : E3 → E3) (Gt D : E3 → M3), 0 < a → 4 * L * a < l → 0 < γ → c 1 = l / 2 →
      IsSlabField l l l ut Gt → IsSlabField l l l d D →
      (∀ᵐ x, a ≤ ‖x - c‖ → ‖x - c‖ ≤ l / 4 →
        ut x = uIso γ a (x - c) - (γ * (x - c) 1) • basisVec 0 + d x) →
      ∫ x in slabCell l l l, frob (D x) (D x) ≤ K * γ ^ 2 * a ^ 6 / l ^ 3 →
      DualNormLe (shell a L) (fun r => midConvect γ l c ut Gt r - convect (uIso γ a) (uIso γ a) r)
        (C * (a / l) ^ (3 / 2 : ℝ) * (γ ^ 2 * a ^ (7 / 2 : ℝ))) := by
  obtain ⟨C, hC, hprod⟩ := exists_shell_product_bound hL
  obtain ⟨N, hN, hslab⟩ := slab_shell_bounds hL
  obtain ⟨B, hB, hiso⟩ := iso_extension hL
  have hL₀ : 0 < L := by linarith
  let U := B * ((2 * L) ^ 3 + 1)
  let k := Real.sqrt K
  have hU : 0 < U := by unfold U; positivity
  have hk : 0 < k := Real.sqrt_pos.2 hK
  refine ⟨C * (U * k + N * k * U + N * k ^ 2), by positivity, ?_⟩
  intro a l γ c ut d Gt D ha hl hγ hc hu hd he hb
  have hl₀ : 0 < l := lt_trans (by positivity) hl
  have hal : a < l := by nlinarith [mul_lt_mul_of_pos_right hL ha]
  let t := (a / l) ^ (3 / 2 : ℝ)
  let R := γ * a * Real.sqrt a
  let e := k * R * t
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    unfold t
    exact Real.rpow_le_one (by positivity)
      ((div_le_one hl₀).2 hal.le) (by norm_num)
  have hR : 0 < R := by unfold R; positivity
  have he₀ : 0 ≤ e := by unfold e; positivity
  have heb : ∫ x in slabCell l l l, frob (D x) (D x) ≤ e ^ 2 := by
    exact hb.trans_eq (stokes_energy_scale ha hl₀ hK)
  obtain ⟨hdv, hdg⟩ := hslab a l c d D e ha hl hc hd he₀ heb
  obtain ⟨v, hv, hve, hvb, hgb⟩ := hiso a γ ha hγ
  obtain ⟨hvu, hvg⟩ := smooth_shell_bounds hL ha hγ hB hv hvb hgb
  have hforce := shell_difference_bound hprod ha hvu hvg hdv hdg
    (mid_stokes_expansion hl hc hu hd hv hve he)
  intro w G hw
  refine (hforce w G hw).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact stokes_scalar_bound ha hγ hC hU hN hk ht ht'
private theorem norm_add_six (u v : E3) :
    ‖u + v‖ ^ 6 ≤ 64 * (‖u‖ ^ 6 + ‖v‖ ^ 6) := by
  rcases le_total ‖u‖ ‖v‖ with h | h
  · calc
      _ ≤ (2 * ‖v‖) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) 6
      _ ≤ 64 * (‖u‖ ^ 6 + ‖v‖ ^ 6) := by
        nlinarith [show 0 ≤ ‖u‖ ^ 6 by positivity]
  · calc
      _ ≤ (2 * ‖u‖) ^ 6 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) 6
      _ ≤ 64 * (‖u‖ ^ 6 + ‖v‖ ^ 6) := by
        nlinarith [show 0 ≤ ‖v‖ ^ 6 by positivity]
private theorem int_norm_add_six {μ : Measure E3} {u v : E3 → E3}
    (hum : ∀ i, AEStronglyMeasurable (fun x => u x i) μ)
    (hvm : ∀ i, AEStronglyMeasurable (fun x => v x i) μ)
    (hui : Integrable (fun x => ‖u x‖ ^ 6) μ)
    (hvi : Integrable (fun x => ‖v x‖ ^ 6) μ) :
    Integrable (fun x => ‖u x + v x‖ ^ 6) μ := by
  have hm : ∀ i, AEStronglyMeasurable (fun x => (u x + v x) i) μ := by
    intro i
    exact (hum i).add (hvm i)
  apply ((hui.add hvi).const_mul 64).mono' (meas_norm_six hm)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_add_six (u x) (v x)
private theorem shell_velocity_of_int {s : Set E3} {u : E3 → E3}
    (hm : ∀ i, AEStronglyMeasurable (fun x => u x i) (volume.restrict s))
    (hi : IntegrableOn (fun x => ‖u x‖ ^ 6) s volume) :
    ∃ P : ℝ, ShellVelocity s u P := by
  let p := ∫ x in s, ‖u x‖ ^ 6
  have hp : 0 ≤ p := integral_nonneg fun x => by positivity
  exact ⟨p + 1, ⟨by positivity, hm, hi, le_large_six hp⟩⟩
private theorem shell_gradient_of_mem {s : Set E3} {G : E3 → M3}
    (hm : ∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict s)) :
    ∃ Q : ℝ, ShellGradient s G Q := by
  let q := ∫ x in s, frob (G x) (G x)
  have hq : 0 ≤ q := integral_nonneg fun x => frob_self_nn _
  exact ⟨Real.sqrt q, Real.sqrt_nonneg _, hm, (Real.sq_sqrt hq).ge⟩
private theorem mid_base_bounds {L a l γ : ℝ} {c : E3}
    {ut : E3 → E3} {Gt : E3 → M3}
    (hL : 1 < L) (ha : 0 < a) (hl : 4 * L * a < l) (hc : c 1 = l / 2)
    (hu : IsSlabField l l l ut Gt) :
    ∃ P Q : ℝ,
      ShellVelocity (shell a L) (fun r => midRel γ l ut (c + r)) P ∧
      ShellGradient (shell a L)
        (fun r => SlabArrangement.shearGrad γ + Gt (c + r)) Q := by
  obtain ⟨N, _, hs⟩ := slab_shell_bounds hL
  let E := ∫ x in slabCell l l l, frob (Gt x) (Gt x)
  have hE : 0 ≤ E := integral_nonneg fun x => frob_self_nn _
  obtain ⟨hv, hg⟩ := hs a l c ut Gt (Real.sqrt E) ha hl hc hu
    (Real.sqrt_nonneg _) (Real.sq_sqrt hE).ge
  let μ := volume.restrict (shell a L)
  have hfin := (shell_volume ha hL).1
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  let b : E3 → E3 := fun r =>
    (γ * (c + r) 1) • basisVec 0 - (γ * l / 2) • basisVec 0
  have hbc : Continuous b := by
    unfold b
    fun_prop
  have hbm : ∀ i, AEStronglyMeasurable (fun r => b r i) μ := by
    intro i
    exact (show Continuous (fun r => b r i) by fun_prop).aestronglyMeasurable
  have hbi : Integrable (fun r => ‖b r‖ ^ 6) μ := by
    have hsub : shell a L ⊆ Metric.closedBall (0 : E3) (L * a) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2.le
    exact ((hbc.norm.pow 6).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) (L * a))).mono_set hsub
  have he : (fun r => midRel γ l ut (c + r)) = (fun r => b r + ut (c + r)) := by
    funext r
    unfold midRel b
    abel
  have hvm : ∀ i, AEStronglyMeasurable (fun r => (b r + ut (c + r)) i) μ := by
    intro i
    exact (hbm i).add (hv.meas i)
  obtain ⟨P, hP⟩ := shell_velocity_of_int hvm
    (int_norm_add_six hbm hv.meas hbi hv.int)
  have hgm : ∀ i j, MemLp
      (fun r => (SlabArrangement.shearGrad γ + Gt (c + r)) i j) 2 μ := by
    intro i j
    have hconst : MemLp (fun _ : E3 => SlabArrangement.shearGrad γ i j) 2 μ :=
      memLp_const _
    exact hconst.add (hg.mem i j)
  obtain ⟨Q, hQ⟩ := shell_gradient_of_mem hgm
  exact ⟨P, Q, by rw [he]; exact hP, hQ⟩
private theorem mid_diff_expansion (γ l : ℝ) (c : E3)
    (ut vt : E3 → E3) (Gt Gv : E3 → M3) (r : E3) :
    midConvect γ l c vt Gv r - midConvect γ l c ut Gt r =
      mulV ((SlabArrangement.shearGrad γ + Gt (c + r)) + (Gv (c + r) - Gt (c + r)))
        (midRel γ l ut (c + r) + (vt (c + r) - ut (c + r))) -
      mulV (SlabArrangement.shearGrad γ + Gt (c + r)) (midRel γ l ut (c + r)) := by
  have hG : SlabArrangement.shearGrad γ + Gt (c + r) + (Gv (c + r) - Gt (c + r)) =
      SlabArrangement.shearGrad γ + Gv (c + r) := by abel
  have hu : midRel γ l ut (c + r) + (vt (c + r) - ut (c + r)) =
      midRel γ l vt (c + r) := by
    unfold midRel
    abel
  rw [hG, hu]
  rfl
private theorem diff_scalar_bound {C a P Q N e : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hN : 0 < N) (he : 0 ≤ e) :
    C * Real.sqrt a * (P * e + N * e * Q + N * e * e) ≤
      (C * Real.sqrt a * (P + N * Q + N) + 1) * (e + e ^ 2) := by
  have h₁ : 0 ≤ C * Real.sqrt a * (P + N * Q) * e ^ 2 := by positivity
  have h₂ : 0 ≤ C * Real.sqrt a * N * e := by positivity
  have h₃ : 0 ≤ e ^ 2 := sq_nonneg _
  linarith only [h₁, h₂, h₃, he]
/-- The convective force depends continuously on the flow. -/
theorem mid_dual_diff {L a l γ : ℝ} (hL : 1 < L) (ha : 0 < a) (hl : 4 * L * a < l) {c : E3}
    (hc : c 1 = l / 2) {ut : E3 → E3} {Gt : E3 → M3} (hu : IsSlabField l l l ut Gt) :
    ∃ M : ℝ, 0 < M ∧ ∀ (vt : E3 → E3) (Gv : E3 → M3) (e : ℝ), 0 ≤ e → IsSlabField l l l vt Gv →
      ∫ x in slabCell l l l, frob (Gv x - Gt x) (Gv x - Gt x) ≤ e ^ 2 →
      DualNormLe (shell a L) (fun r => midConvect γ l c vt Gv r - midConvect γ l c ut Gt r)
        (M * (e + e ^ 2)) := by
  obtain ⟨C, hC, hprod⟩ := exists_shell_product_bound hL
  obtain ⟨N, hN, hs⟩ := slab_shell_bounds hL
  obtain ⟨P, Q, hP, hQ⟩ := mid_base_bounds (γ := γ) hL ha hl hc hu
  have hp := hP.nonneg
  have hq := hQ.nonneg
  refine ⟨C * Real.sqrt a * (P + N * Q + N) + 1, by positivity, ?_⟩
  intro vt Gv e he hv hb
  obtain ⟨hd, hD⟩ := hs a l c (fun x => vt x - ut x) (fun x => Gv x - Gt x)
    e ha hl hc (slab_sub hv hu) he hb
  have hforce := shell_difference_bound
    (f := fun r => midConvect γ l c vt Gv r - midConvect γ l c ut Gt r)
    hprod ha hP hQ hd hD
    (ae_of_all _ (mid_diff_expansion γ l c ut vt Gt Gv))
  intro w G hw
  exact (hforce w G hw).trans
    (mul_le_mul_of_nonneg_right (diff_scalar_bound hC ha hp hq hN he)
      (Real.sqrt_nonneg _))
end SuspensionViscosity