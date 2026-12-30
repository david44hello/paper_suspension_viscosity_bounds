-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import SuspensionViscosity.Paper.Thm1WeakShear
public import SuspensionViscosity.Paper.Thm1Energy
/-!
# Theorem 1 (iii): the phase of the cell and the free energy

The variational principle is stated at one phase of the cell. Here its data are taken from a solution on the time
axis. Hypothesis (d) of the principle is then what the paper says: `γ⁻² d(ℱ - ℱ_eq)/dt → 0`.
-/
@[expose] public section
noncomputable section
namespace SuspensionViscosity
open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace
/-- The stress power, the entropy production and the reversible power of the phase are those of the solution. If the
partition functions `Z k` of the components obey Reynolds' transport theorem at the time `t` (`hZ'`), the difference
in hypothesis (d) of the variational principle is the rate of change of `ℱ - ℱ_eq`. -/
theorem thm1_iii_freeEnergy {N : ℕ} {κ : Type*} [Fintype κ] {P : PhaseSlice N κ} {S : BrownianState N} {t γ : ℝ}
    (hγ : 0 < γ) (hS : S.IsSmoluchowski) (h : IsPhaseOf P S t γ) (Z : κ → ℝ → ℝ) (hZ : ∀ k, Z k t = P.Zc k)
    (hZ' : ∀ k, HasDerivAt (Z k)
      ((∫ Q in P.domC k, -(S.kT)⁻¹ * Real.exp (-S.U t Q / S.kT) * deriv (fun t' => S.U t' Q) t)
        - ∫ Q in {Q | P.comp Q = k}, Real.exp (-S.U t Q / S.kT) * S.vaff t Q ∂(S.bd t)) t) :
    P.power γ (S.Psi t) = S.thermalPower t ∧ P.production (S.Psi t) = S.entropyProd t ∧
    (∀ k, HasDerivAt (Z k) (γ * P.ZdotC k) t) ∧
    HasDerivAt (eqFreeEnergy S.kT P.massC Z) (γ * P.reversible) t ∧
    HasDerivAt (fun t' => S.freeEnergy t' - eqFreeEnergy S.kT P.massC Z t')
      ((P.power γ (S.Psi t) - P.production (S.Psi t)) - γ * P.reversible) t := by
  have hg (Q : Cfg N) : gradX P.Fi (fun Q' => P.kT * Real.log (S.Psi t Q') + P.U Q') Q = S.gradPhi t Q := by
    rw [h.Fi, h.kT, h.U]
    rfl
  have hpow : P.power γ (S.Psi t) = S.thermalPower t := by
    unfold PhaseSlice.power BrownianState.thermalPower
    simp only [hg]
    simp only [h.Udot, h.vH, h.cH, h.dom, h.bd, h.kT]
  have hprod : P.production (S.Psi t) = S.entropyProd t := by
    unfold PhaseSlice.production BrownianState.entropyProd
    simp only [hg]
    simp only [h.dom, h.Mob]
  have hd (k : κ) : HasDerivAt (Z k) (γ * P.ZdotC k) t := by
    refine (hZ' k).congr_deriv ?_
    unfold PhaseSlice.ZdotC
    rw [mul_sub, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    simp only [h.kT, h.U, h.bd, ← h.Udot, ← h.vH]
    congr 1 <;> · congr 1; funext Q; ring
  have hk (k : κ) : HasDerivAt (fun t' => P.massC k * Real.log (P.massC k / Z k t'))
      (-γ * (P.massC k * (P.ZdotC k / P.Zc k))) t := by
    have h0 := (P.massC_pos k).ne'
    have h1 := (P.Zc_pos k).ne'
    have h2 : Z k t ≠ 0 := by rw [hZ]; exact h1
    have h3 := (((hasDerivAt_const t (P.massC k)).fun_div (hd k) h2).log (div_ne_zero h0 h2)).const_mul (P.massC k)
    refine h3.congr_deriv ?_
    rw [hZ]
    field_simp
    ring
  have he : HasDerivAt (eqFreeEnergy S.kT P.massC Z) (γ * P.reversible) t := by
    refine ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hk k).const_mul S.kT).congr_deriv ?_
    unfold PhaseSlice.reversible
    rw [← Finset.mul_sum, h.kT]
    ring
  refine ⟨hpow, hprod, hd, he, ?_⟩
  rw [hpow, hprod]
  exact (S.thm1_i_freeEnergy hS t).sub he
/-- For the invariant law of a stationary process: the expected entropy production vanishes exactly if
`∇Φ = 0` almost everywhere, almost surely. -/
theorem thm1_i_zero_invariant {N : ℕ} {Om : Type*} [MeasurableSpace Om] (P : Measure Om)
    [IsProbabilityMeasure P] (S : Om → BrownianState N)
    (hi : Integrable (fun om => (S om).entropyProd 0) P) :
    ∫ om, (S om).entropyProd 0 ∂P = 0 ↔
      ∀ᵐ om ∂P, ∀ᵐ Q ∂(volume.restrict ((S om).dom 0)), (S om).gradPhi 0 Q = 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun om => (S om).entropyProd_nonneg 0) hi]
  constructor
  · intro h
    filter_upwards [h] with om hom
    exact ((S om).entropyProd_eq_zero_iff 0).mp hom
  · intro h
    filter_upwards [h] with om hom
    exact ((S om).entropyProd_eq_zero_iff 0).mpr hom
end SuspensionViscosity