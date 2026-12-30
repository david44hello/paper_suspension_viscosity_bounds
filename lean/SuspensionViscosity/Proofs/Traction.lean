-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Paper.Thm2Lens
public import SuspensionViscosity.Proofs.BallGauss

/-!
# The tangential traction of the stress field of a gap is square integrable over a sphere
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

private theorem stress_action_continuousOn {g : Gap} (q : g.Profile) {P : Set Direction} {X : Direction → E3}
    (hX : ContinuousOn X P) (hP : MapsTo X P (stressBox g)) :
    ContinuousOn (fun v : Direction => mulV (q.stress (X v)) (v : E3)) P := by
  have hN : ContinuousOn (fun v : Direction => (v : E3)) P := continuous_subtype_val.continuousOn
  have hS (i j : Fin 3) : ContinuousOn (fun v => q.stress (X v) i j) P := (stress_continuousOn q i j).comp hX hP
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
  refine continuousOn_finsetSum _ fun j _ => (hS i j).mul ?_
  exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn hN

private theorem tangential_continuousOn {P : Set Direction} {V : Direction → E3} (hV : ContinuousOn V P) :
    ContinuousOn (fun v : Direction => ‖V v - ⟪V v, (v : E3)⟫ • (v : E3)‖ ^ 2) P := by
  have hN : ContinuousOn (fun v : Direction => (v : E3)) P := continuous_subtype_val.continuousOn
  have hF : Continuous fun p : E3 × E3 => ‖p.1 - ⟪p.1, p.2⟫ • p.2‖ ^ 2 := by fun_prop
  have h := hF.comp_continuousOn (hV.prodMk hN)
  simpa only [Function.comp_def] using h

/-- The square of the tangential traction is integrable over the part of a sphere that lies in `D`. -/
theorem tanTraction_sq_integrable {g : Gap} (q : g.Profile) (c : E3) {a : ℝ} {D : Set E3} (ha : 0 < a)
    (hd : MeasurableSet D) (hD : ∀ x ∈ D, g.r x ≤ g.R ∧ |g.z x| ≤ g.h + g.ai + g.aj) :
    Integrable (fun v : Direction =>
      (D.indicator fun x => ‖q.tanTraction (a⁻¹ • (x - c)) x‖ ^ 2) (c + a • (v : E3))) dirMeasure := by
  let X : Direction → E3 := fun v => c + a • (v : E3)
  have hX : Continuous X := continuous_const.add (continuous_subtype_val.const_smul a)
  haveI : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have hP : IsCompact (X ⁻¹' stressBox g) := ((stressBox_compact g).isClosed.preimage hX).isCompact
  have hc : ContinuousOn (fun v : Direction => ‖q.tanTraction (v : E3) (X v)‖ ^ 2) (X ⁻¹' stressBox g) := by
    have h := tangential_continuousOn (stress_action_continuousOn q (P := X ⁻¹' stressBox g) hX.continuousOn
      fun v hv => hv)
    simpa only [Gap.Profile.tanTraction] using h
  have hsub : X ⁻¹' D ⊆ X ⁻¹' stressBox g := fun v hv => mem_stressBox (hD _ hv).1 (hD _ hv).2
  have hi := (integrable_indicator_iff (hd.preimage hX.measurable)).mpr
    ((hc.integrableOn_compact (μ := dirMeasure) hP).mono_set hsub)
  refine hi.congr (Eventually.of_forall fun v => ?_)
  beta_reduce
  by_cases hv : v ∈ X ⁻¹' D
  · have hx : c + a • (v : E3) ∈ D := hv
    have hm : a⁻¹ • (c + a • (v : E3) - c) = (v : E3) := by rw [add_sub_cancel_left, inv_smul_smul₀ ha.ne']
    rw [indicator_of_mem hv, indicator_of_mem hx, hm]
  · have hx : c + a • (v : E3) ∉ D := hv
    rw [indicator_of_notMem hv, indicator_of_notMem hx]

end SuspensionViscosity
