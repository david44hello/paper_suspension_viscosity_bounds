-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.EffectiveTensorSpheres
public import SuspensionViscosity.Paper.Thm4Flow

/-!
# Theorem 4 (i): the average over the orientation for spheres in contact
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace ENNReal

variable {N : ℕ} {ι : Type*} [Fintype ι] (R : RoughCell N ι) {μ : ℝ}

/-- For a coupled solution without friction the extended viscosity is the stress power divided by `2|E|²`. -/
theorem thm4_i_contactViscosity (hμ : 0 < μ) {E : M3} (hE : IsStrainRate E) {ut : E3 → E3} {Gt : E3 → M3}
    {Vel om F : Fin N → E3} {M : Fin N → M3} {fn : ι → ℝ} {ft : ι → E3}
    (h : R.IsCoupledSolution μ 0 E ut Gt Vel om F M fn ft) :
    R.contactViscosity μ E = ENNReal.ofReal (frob (R.totalStress μ E M fn ft) E / (2 * frob E E)) := by
  have hp : 0 < 2 * frob E E := mul_pos (by norm_num) hE.ne_zero
  obtain ⟨⟨vt, Gv, hv, hd⟩, hmin⟩ := (thm4_i_signorini R hμ hE h).1
  apply le_antisymm
  · rw [hd]
    exact iInf_le_of_le vt (iInf_le_of_le Gv (iInf_le _ hv))
  · refine le_iInf fun w => le_iInf fun K => le_iInf fun hw => ?_
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hmin ⟨w, K, hw, rfl⟩) hp.le)

private lemma frob_rotate {Q E : M3} (hQ : Qᵀ * Q = 1) : frob (Q * E * Qᵀ) (Q * E * Qᵀ) = frob E E := by
  have h (A : M3) : frob A A = (Aᵀ * A).trace := by
    simp [frob, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [h, h]
  have h1 : (Q * E * Qᵀ)ᵀ * (Q * E * Qᵀ) = Q * (Eᵀ * E) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = Q * Eᵀ * (Qᵀ * Q) * E * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- The bound of Hashin and Shtrikman for the viscosity with contacts, averaged over the orientations of the
loading. An orientation at which touching spheres are pushed into each other counts as `∞`. The published input
is the inequality `trace` of Milton and Kohn for the arrangement without contact forces, and `flows` is the
existence of its Stokes flows. -/
theorem thm4_i_orientation_contacts (hN : 0 < N) (hμ : 0 < μ)
    (flows : ∀ E ∈ TracelessSym, ∃ u G, R.IsFreeFlow μ E u G)
    (trace : ∀ (C : M3 → ℝ) (mu : Fin 5 → ℝ), Nonempty (PrincipalViscosities C mu) →
      (∀ E ∈ TracelessSym, ∀ u G, R.IsFreeFlow μ E u G → R.meanDissip μ E G = C E) →
      ∑ k, (mu k - μ)⁻¹ ≤ 5 / (muHS μ R.phi - μ))
    {nu : Measure M3} (hnu : IsRotationInvariant nu) {E : M3} (hE : IsStrainRate E) :
    ENNReal.ofReal (muHS μ R.phi) ≤ ∫⁻ Q, R.contactViscosity μ (Q * E * Qᵀ) ∂nu := by
  obtain ⟨C, mu, hp, hc, _, _⟩ := R.toSphereCell.effective_tensor hN hμ flows
  have hmem (Q : M3) (hQ : Qᵀ * Q = 1) : Q * E * Qᵀ ∈ TracelessSym := by
    constructor
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE.symm, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, one_mul, hE.trace_zero]
  have hb := R.toSphereCell.orientation_spheres hN hμ flows trace hnu hE (D := fun Q => C (Q * E * Qᵀ))
    (fun Q hQ u G hf => (hc _ (hmem Q hQ) u G hf).symm)
  have hpos : 0 < 2 * frob E E := mul_pos (by norm_num) hE.ne_zero
  have hnn : 0 ≤ᵐ[nu] fun Q => C (Q * E * Qᵀ) / (2 * frob E E) := by
    filter_upwards [hnu.orth] with Q hQ
    obtain ⟨u, G, hf⟩ := flows _ (hmem Q hQ)
    rw [← hc _ (hmem Q hQ) u G hf]
    exact div_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (dissip_nonneg hμ.le _ _)) hpos.le
  have hφ := R.toSphereCell.phi_lt_one
  have hφ0 : 0 ≤ R.phi := by
    unfold SphereCell.phi SphereCell.V vol
    exact div_nonneg (Finset.sum_nonneg fun i _ => by have := (R.a_pos i).le; positivity) ENNReal.toReal_nonneg
  have hHS : 0 < muHS μ R.phi := by
    unfold muHS
    have : 0 < 1 - R.phi := sub_pos.mpr hφ
    positivity
  have hint : Integrable (fun Q => C (Q * E * Qᵀ) / (2 * frob E E)) nu := by
    by_contra hn
    rw [integral_undef hn] at hb
    exact absurd hb (not_le.mpr hHS)
  calc
    ENNReal.ofReal (muHS μ R.phi) ≤ ENNReal.ofReal (∫ Q, C (Q * E * Qᵀ) / (2 * frob E E) ∂nu) :=
      ENNReal.ofReal_le_ofReal hb
    _ = ∫⁻ Q, ENNReal.ofReal (C (Q * E * Qᵀ) / (2 * frob E E)) ∂nu :=
      ofReal_integral_eq_lintegral_ofReal hint hnn
    _ ≤ ∫⁻ Q, R.contactViscosity μ (Q * E * Qᵀ) ∂nu := by
      refine lintegral_mono_ae ?_
      filter_upwards [hnu.orth] with Q hQ
      refine le_iInf fun v => le_iInf fun K => le_iInf fun hv => ?_
      obtain ⟨V, O, hv', _⟩ := hv
      obtain ⟨u, G, hf⟩ := flows _ (hmem Q hQ)
      have he := hc _ (hmem Q hQ) u G hf
      obtain ⟨Vf, omf, Mf, h1, h2, h3⟩ := hf
      rw [frob_rotate hQ, ← he]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (R.free_least hμ ⟨h1, h2, h3⟩ hv') hpos.le)

end SuspensionViscosity
