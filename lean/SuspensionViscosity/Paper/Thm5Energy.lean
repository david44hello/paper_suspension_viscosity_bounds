-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SuspensionViscosity.Defs
public import SuspensionViscosity.Proofs.SlabFlux

/-!
# Theorem 5 (i): the balance of energy between two walls

The flow itself is a test flow with the velocity `γ H e_x` at the upper wall. Green's formula then gives the
power of the wall. The weight of the fluid enters through the mean vertical velocity of the bodies.
-/

@[expose] public section

noncomputable section

namespace SuspensionViscosity

open MeasureTheory Set Filter Topology
open scoped Matrix ContDiff RealInnerProductSpace

variable {N : ℕ}

private theorem inner_vertical (g : ℝ) (v : E3) : ⟪-g • basisVec 1, v⟫ = -g * v 1 := by
  rw [real_inner_smul_left, basisVec, EuclideanSpace.inner_single_left]
  simp

private theorem body_term (m g : ℝ) (a f v : E3) :
    ⟪m • (a - -g • basisVec 1) - f, v⟫ = m * ⟪a, v⟫ + m * g * v 1 - ⟪f, v⟫ := by
  rw [inner_sub_left, real_inner_smul_left, inner_sub_left, inner_vertical]
  ring

/-- The power of the inertial functional on the flow itself. -/
private theorem inertial_self (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3} {t : ℝ}
    (hu : (F.arr t).IsCouetteField F.γ (F.ut t) (F.Gt t) (F.Vel t) (F.om t))
    (hi : IntegrableOn (fun x => ⟪acc t x, (F.γ * x 1) • basisVec 0 + F.ut t x⟫) (F.arr t).fluid volume) :
    (F.arr t).inertial F.ρf F.ρp (acc t) (-F.grav • basisVec 1) (dV t) (dL t) (F.Fc t) (F.Tc t)
        (fun x => (F.γ * x 1) • basisVec 0 + F.ut t x) (F.Vel t) (F.om t) =
      -F.kineticRate acc dV dL t
        - F.grav * ∑ i, (F.ρp i - F.ρf) * vol ((F.arr t).B i) * F.Vel t i 1
        + ∑ i, (⟪F.Fc t i, F.Vel t i⟫ + ⟪F.Tc t i, F.om t i⟫) := by
  obtain ⟨hw, hflux⟩ := (F.arr t).integral_vertical_fluid F.Lx_pos F.H_pos F.Lz_pos hu
  have he : (fun x => F.ρf * ⟪acc t x - -F.grav • basisVec 1, (F.γ * x 1) • basisVec 0 + F.ut t x⟫) =
      fun x => F.ρf * ⟪acc t x, (F.γ * x 1) • basisVec 0 + F.ut t x⟫ + F.ρf * F.grav * F.ut t x 1 := by
    funext x
    have h1 : ((F.γ * x 1) • basisVec 0 + F.ut t x) 1 = F.ut t x 1 := by simp [basisVec]
    rw [inner_sub_left, inner_vertical, h1]
    ring
  have hfluid : ∫ x in (F.arr t).fluid,
      F.ρf * ⟪acc t x - -F.grav • basisVec 1, (F.γ * x 1) • basisVec 0 + F.ut t x⟫ =
      (∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x, (F.γ * x 1) • basisVec 0 + F.ut t x⟫) -
        F.ρf * F.grav * ∑ i, vol ((F.arr t).B i) * F.Vel t i 1 := by
    rw [he, integral_add (hi.const_mul _) (hw.const_mul _), integral_const_mul (F.ρf * F.grav), hflux]
    ring
  have hbody : ∑ i, (⟪(F.ρp i * vol ((F.arr t).B i)) • (dV t i - -F.grav • basisVec 1) - F.Fc t i, F.Vel t i⟫ +
      ⟪dL t i - F.Tc t i, F.om t i⟫) =
      ∑ i, (F.ρp i * vol ((F.arr t).B i) * ⟪dV t i, F.Vel t i⟫ + ⟪dL t i, F.om t i⟫) +
        F.grav * ∑ i, F.ρp i * vol ((F.arr t).B i) * F.Vel t i 1 -
        ∑ i, (⟪F.Fc t i, F.Vel t i⟫ + ⟪F.Tc t i, F.om t i⟫) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [body_term, inner_sub_left]
    ring
  have hweight : ∑ i, (F.ρp i - F.ρf) * vol ((F.arr t).B i) * F.Vel t i 1 =
      ∑ i, F.ρp i * vol ((F.arr t).B i) * F.Vel t i 1 -
        F.ρf * ∑ i, vol ((F.arr t).B i) * F.Vel t i 1 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold SlabArrangement.inertial CouetteFlow.kineticRate
  rw [hfluid, hbody, hweight]
  ring

/-- Section 7, Step 1: the balance of energy. At almost every instant the kinetic energy changes by the power of the
upper wall minus the viscous dissipation, the work rate of the collisions and the power against the excess weight
of the bodies. Integrated over time this is the balance of the mechanical energy on every interval `[0,T]`. -/
theorem thm5_i_energy (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3} {Fw : ℝ → ℝ}
    (hS : F.HasStorage acc dV dL Fw) :
    (∀ᵐ t, F.kineticRate acc dV dL t = F.Pwall t - F.visc t - F.Dcoll t
      - F.grav * ∑ i, (F.ρp i - F.ρf) * vol ((F.arr t).B i) * F.Vel t i 1) ∧
    F.HasEnergyBalance := by
  have hrate : ∀ᵐ t, F.kineticRate acc dV dL t = F.Pwall t - F.visc t - F.Dcoll t
      - F.grav * ∑ i, (F.ρp i - F.ρf) * vol ((F.arr t).B i) * F.Vel t i 1 := by
    filter_upwards [F.field, hS.motion, hS.wall] with t hu hm hw
    obtain ⟨hi, h⟩ := hm _ _ _ _ _ hu
    rw [inertial_self F hu hi] at h
    change F.visc t = _ at h
    unfold CouetteFlow.Dcoll
    rw [hw, h]
    ring
  refine ⟨hrate, ⟨?_, hS.int_coll, hS.collisions, hS.storage, hS.storage_coll, hS.finite_kinetic⟩⟩
  intro T hT
  have hv : ∀ T, IntervalIntegrable F.visc volume 0 T := F.int_visc
  have hterm : ∀ i, IntervalIntegrable
      (fun t => (F.ρp i - F.ρf) * vol ((F.arr 0).B i) * F.Vel t i 1) volume 0 T :=
    fun i => (hS.int_vel i T).const_mul _
  have hsum : IntervalIntegrable
      (fun t => ∑ i, (F.ρp i - F.ρf) * vol ((F.arr 0).B i) * F.Vel t i 1) volume 0 T := by
    have h := IntervalIntegrable.sum Finset.univ fun i _ => hterm i
    simpa only [Finset.sum_fn] using h
  have hpot : F.potential T - F.potential 0 =
      F.grav * ∫ t in (0 : ℝ)..T, ∑ i, (F.ρp i - F.ρf) * vol ((F.arr 0).B i) * F.Vel t i 1 := by
    rw [intervalIntegral.integral_finsetSum fun i _ => hterm i, Finset.mul_sum]
    unfold CouetteFlow.potential
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, ← hS.centers i T hT, F.vol_const T i]
    ring
  have hkin : F.kinetic T - F.kinetic 0 = (∫ t in (0 : ℝ)..T, (F.Pwall t - F.visc t))
      - (∫ t in (0 : ℝ)..T, F.Dcoll t)
      - F.grav * ∫ t in (0 : ℝ)..T, ∑ i, (F.ρp i - F.ρf) * vol ((F.arr 0).B i) * F.Vel t i 1 := by
    rw [hS.transport T hT, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((F.int_wall T).sub (hv T)) (hS.int_coll T),
      ← intervalIntegral.integral_sub (((F.int_wall T).sub (hv T)).sub (hS.int_coll T)) (hsum.const_mul _)]
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hrate] with t ht
    rw [ht]
    simp only [F.vol_const t]
  rw [intervalIntegral.integral_sub ((F.int_wall T).sub (hv T)) (F.int_diss T)]
  have hc := hS.collisions T hT
  linear_combination hkin + hpot - hc

/-- Green's formula with the upper wall holds for every solution of the weak form: one test flow with `s ≠ 0`, the
flow itself, determines the force, and all others differ from a multiple of it by a test field that vanishes at the
walls. So `HasWallForce` asks for no more than the weak form and the integrability of the acceleration. -/
theorem thm5_i_wallForce (F : CouetteFlow N) {acc : ℝ → E3 → E3} {dV dL : ℝ → Fin N → E3}
    (hNS : ∀ᵐ t, (F.arr t).IsNavierStokes F.μ F.γ F.ρf F.ρp (F.Gt t) (acc t) (-F.grav • basisVec 1)
      (dV t) (dL t) (F.Fc t) (F.Tc t))
    (hacc : ∀ᵐ t, ∀ s w G W Om, (F.arr t).IsCouetteField s w G W Om →
      IntegrableOn (fun x => ⟪acc t x, (s * x 1) • basisVec 0 + w x⟫) (F.arr t).fluid volume) :
    ∃ Fw : ℝ → ℝ, F.HasWallForce acc dV dL Fw := by
  let J : ℝ → (E3 → E3) → (Fin N → E3) → (Fin N → E3) → ℝ := fun t w W Om =>
    (F.arr t).inertial F.ρf F.ρp (acc t) (-F.grav • basisVec 1) (dV t) (dL t) (F.Fc t) (F.Tc t) w W Om
  let u : ℝ → E3 → E3 := fun t x => (F.γ * x 1) • basisVec 0 + F.ut t x
  refine ⟨fun t => (F.γ * F.H)⁻¹ * (F.visc t - J t (u t) (F.Vel t) (F.om t)), ?_⟩
  filter_upwards [F.field, hNS, hacc] with t hu hn ha s w G W Om hw
  refine ⟨ha _ _ _ _ _ hw, ?_⟩
  have hγ := F.γ_pos.ne'
  have hH := F.H_pos.ne'
  let r := s / F.γ
  have hr : r * F.γ = s := div_mul_cancel₀ s hγ
  -- the difference vanishes at the walls and moves rigidly with the bodies
  have hd : (F.arr t).IsRigTest (fun x => w x - r • F.ut t x) (fun x => G x - r • F.Gt t x)
      (fun i => W i - r • F.Vel t i) (fun i => Om i - r • F.om t i) := by
    refine ⟨?_, ?_, ?_⟩
    · have h := hw.1.add (hu.1.smul (-r))
      simpa only [neg_smul, ← sub_eq_add_neg] using h
    · filter_upwards [hw.2.1, hu.2.1] with x hx hy
      rw [Matrix.trace_sub, Matrix.trace_smul, hx, hy, smul_zero, sub_zero]
    · intro i
      filter_upwards [hw.2.2 i, hu.2.2 i] with x hx hy
      have hs : (s * x 1) • basisVec 0 = r • ((F.γ * x 1) • basisVec 0) := by
        rw [smul_smul, ← mul_assoc, hr]
      have hc : cross3 (Om i - r • F.om t i) (x - (F.arr t).center i) =
          cross3 (Om i) (x - (F.arr t).center i) - r • cross3 (F.om t i) (x - (F.arr t).center i) := by
        ext k
        fin_cases k <;> simp [cross3] <;> ring
      calc
        w x - r • F.ut t x =
            ((s * x 1) • basisVec 0 + w x) - r • ((F.γ * x 1) • basisVec 0 + F.ut t x) := by
          rw [hs, smul_add]
          abel
        _ = (W i + cross3 (Om i) (x - (F.arr t).center i)) -
            r • (F.Vel t i + cross3 (F.om t i) (x - (F.arr t).center i)) := by
          exact congrArg₂ (fun a b : E3 => a - r • b) hx hy
        _ = _ := by
          rw [hc, smul_add]
          abel
  have hform := hn _ _ _ _ hd
  -- integrability of the weight terms
  have hvert : ∀ {s' w' G' W' Om'}, (F.arr t).IsCouetteField s' w' G' W' Om' →
      IntegrableOn (fun x => F.ρf * ⟪acc t x - -F.grav • basisVec 1, (s' * x 1) • basisVec 0 + w' x⟫)
        (F.arr t).fluid volume := by
    intro s' w' G' W' Om' h'
    have h1 := ha _ _ _ _ _ h'
    have h2 := ((F.arr t).integral_vertical_fluid F.Lx_pos F.H_pos F.Lz_pos h').1
    refine ((h1.add (h2.const_mul F.grav)).const_mul F.ρf).congr (ae_of_all _ fun x => ?_)
    have h3 : ((s' * x 1) • basisVec 0 + w' x) 1 = w' x 1 := by simp [basisVec]
    simp only [Pi.add_apply]
    rw [inner_sub_left, inner_vertical, h3]
    ring
  have hJ : J t (fun x => (s * x 1) • basisVec 0 + w x) W Om =
      J t (fun x => w x - r • F.ut t x) (fun i => W i - r • F.Vel t i) (fun i => Om i - r • F.om t i) +
        r * J t (u t) (F.Vel t) (F.om t) := by
    have hint : (∫ x in (F.arr t).fluid,
        F.ρf * ⟪acc t x - -F.grav • basisVec 1, w x - r • F.ut t x⟫) =
        (∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x - -F.grav • basisVec 1, (s * x 1) • basisVec 0 + w x⟫) -
          r * ∫ x in (F.arr t).fluid, F.ρf * ⟪acc t x - -F.grav • basisVec 1, u t x⟫ := by
      rw [← integral_const_mul, ← integral_sub (hvert hw) ((hvert hu).const_mul r)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hs : w x - r • F.ut t x = ((s * x 1) • basisVec 0 + w x) - r • u t x := by
        change _ = ((s * x 1) • basisVec 0 + w x) - r • ((F.γ * x 1) • basisVec 0 + F.ut t x)
        rw [smul_add, smul_smul, ← mul_assoc, hr]
        abel
      simp only [hs, inner_sub_right, real_inner_smul_right]
      ring
    have hsum : ∑ i, (⟪(F.ρp i * vol ((F.arr t).B i)) • (dV t i - -F.grav • basisVec 1) - F.Fc t i,
          W i - r • F.Vel t i⟫ + ⟪dL t i - F.Tc t i, Om i - r • F.om t i⟫) =
        ∑ i, (⟪(F.ρp i * vol ((F.arr t).B i)) • (dV t i - -F.grav • basisVec 1) - F.Fc t i, W i⟫ +
          ⟪dL t i - F.Tc t i, Om i⟫) -
        r * ∑ i, (⟪(F.ρp i * vol ((F.arr t).B i)) • (dV t i - -F.grav • basisVec 1) - F.Fc t i, F.Vel t i⟫ +
          ⟪dL t i - F.Tc t i, F.om t i⟫) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      ring
    simp only [J, SlabArrangement.inertial]
    rw [hint, hsum]
    ring
  -- the dissipation is linear in the test flow
  have hD : dissipB F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gt t x)
      (fun x => SlabArrangement.shearGrad s + G x) =
      dissipB F.μ (F.arr t).fluid (fun x => SlabArrangement.shearGrad F.γ + F.Gt t x)
        (fun x => G x - r • F.Gt t x) + r * F.visc t := by
    have hfin : IsFiniteMeasure (volume.restrict (F.arr t).fluid) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact (measure_mono diff_subset).trans_lt (vol_slabCell F.Lx_pos F.H_pos F.Lz_pos).2.2
    have hl2 : ∀ {G' : E3 → M3}, (∀ i j, MemLp (fun x => G' x i j) 2
        (volume.restrict (slabCell F.Lx F.H F.Lz))) → ∀ i j, MemLp (fun x => G' x i j) 2
          (volume.restrict (F.arr t).fluid) := fun h i j =>
      (h i j).mono_measure (Measure.restrict_mono diff_subset le_rfl)
    have hU : ∀ i j, MemLp (fun x => (SlabArrangement.shearGrad F.γ + F.Gt t x) i j) 2
        (volume.restrict (F.arr t).fluid) := fun i j =>
      (memLp_const (SlabArrangement.shearGrad F.γ i j)).add (hl2 hu.1.l2_G i j)
    have hsG : SlabArrangement.shearGrad s = r • SlabArrangement.shearGrad F.γ := by
      unfold SlabArrangement.shearGrad
      rw [smul_smul, hr]
    have h1 := (integrableOn_frob_symPart hU (hl2 hd.1.l2_G)).const_mul (2 * F.μ)
    have h2 := ((integrableOn_frob_symPart hU hU).const_mul (2 * F.μ)).const_mul r
    change (∫ x in (F.arr t).fluid, _) = (∫ x in (F.arr t).fluid, _) + r * ∫ x in (F.arr t).fluid, _
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_add h1 h2)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hsG, frob, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hD, hform]
  change J t _ _ _ + r * F.visc t = J t _ _ _ + _
  rw [hJ]
  have hs' : s * F.H * ((F.γ * F.H)⁻¹ * (F.visc t - J t (u t) (F.Vel t) (F.om t))) =
      r * (F.visc t - J t (u t) (F.Vel t) (F.om t)) := by
    rw [← hr]
    field_simp
  rw [hs']
  ring

end SuspensionViscosity
