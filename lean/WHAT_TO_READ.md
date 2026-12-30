# How to read the proofs

Dave Goel · Version 1

The numbering follows version 1 of the [paper](https://doi.org/10.5281/zenodo.25773980). The [claim map](CLAIM_MAP.tsv) links each printed claim to one Lean declaration. In it, `PROVED` means that the hypotheses are those of the paper's setup, and `PROVED GIVEN` that a result of the literature or a classical fact of analysis enters as a further hypothesis, which the note names. The [axiom report](AUDIT.md) lists what each mapped theorem depends on in Lean's kernel. Hypotheses, also those in fields of structures, stand in the types and not in that report.

The comments above the compared theorems name their main hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Where things are

* [Defs.lean](SuspensionViscosity/Defs.lean) holds all definitions that the statements use, in the order of the laws.
* `SuspensionViscosity/Paper` holds the statements of the paper, one or more files for each theorem.
* `SuspensionViscosity/Proofs` holds the lemmas behind them.
* [RegistryChallenge.lean](RegistryChallenge.lean) repeats the definitions word for word, followed by the compared statements. It imports Mathlib only. It is the shortest way to read what is claimed.

## Conventions

* A velocity field is a function on `ℝ³` with a weak gradient, `G x i j = ∂ⱼ uᵢ`. A periodic field is periodic under the lattice of the cell and square integrable on one cell. Inside a rigid particle without slip the field is continued by the rigid motion of the particle.
* The Stokes and Navier–Stokes equations stand in weak form, tested with divergence-free fields. The pressure drops out of this form. Where the paper uses the traction on a particle, Lean has its force and its first moment, defined by Green's formula with test fields that are affine on the particle.
* Boundary values on spheres and drops are square integrable functions on the surface that satisfy Green's formula with all smooth test functions of compact support.
* A long-time average is the limit of `T⁻¹ ∫₀ᵀ`. Each theorem assumes that the averages it names exist, as the paper does.
* Each theorem holds for every solution with the stated properties. Existence is proved where the claim map says so, for example in Lemma 7.1, for the profiles of Theorem 2 and for the optimal flow in the shell.

## Theorem 1, Brownian particles

Definitions: `BrownianState`, `PhaseSlice` and `SphereCell`. Statements: [EffectiveTensorSpheres](SuspensionViscosity/Paper/EffectiveTensorSpheres.lean), [Thm1Energy](SuspensionViscosity/Paper/Thm1Energy.lean), [Thm1Soft](SuspensionViscosity/Paper/Thm1Soft.lean), [Thm1Pair](SuspensionViscosity/Paper/Thm1Pair.lean), [Thm1WeakShear](SuspensionViscosity/Paper/Thm1WeakShear.lean), [Thm1Phase](SuspensionViscosity/Paper/Thm1Phase.lean).

`BrownianState` is a solution on the time axis in comoving coordinates. Its fields give the flow map, a positive density of class C¹ with total mass one, a potential of class C¹, the drift `C : E` of class C¹, and a continuous mobility that is positive definite on the admissible set and may degenerate at contact. These fields are regular up to the boundary: they are given as functions on the whole configuration space, and their values outside the closed admissible set enter no integral. For the drift in model (a) this asks for more than the paper, which there assumes only that the terms of the integration by parts are integrable.

* The thermal stress power is defined by the constitutive law (3.1), the standing hypothesis of the paper.
* The set of admissible configurations and the surface measure of its boundary are data. Two integral identities about them are fields: the divergence theorem (`gauss`) and Reynolds' transport theorem (`reynolds`), in which the boundary moves with the normal speed of the affine flow at contact. `thm1_contact_speed` proves that a contact face of two spheres has this speed (Section 3, Step 2). That the boundary of the admissible set consists of such faces is part of the data. For soft particles there is no boundary, and `soft_domain_facts` proves both.
* The Smoluchowski equation with the condition of no flux through the moving boundary is the weak form `IsSmoluchowski`.
* The mobility and the drift are arbitrary data with these properties. Their construction from the Stokes equations is not part of the files.
* In the general ceiling (2.4) the two constants bound the contracted quantities, `∂ₜU + (C : E) · ∇U` and `∇ · (C : E)`, divided by `abs(E)`.
* For pair potentials the sums of the potential and of the virial converge at every configuration (`IsPairPotential`). `thm1_ii_virial` assumes besides that the sum of the potential may be differentiated in time term by term (`IsTermwise`). For potentials of finite range, `thm1_ii_pair`, this is proved.
* For the dilute pair, `IsPairState` asks for a positive distribution of class C¹ whose flux is of class C¹, besides the printed conditions.
* For a solution that is periodic modulo the shift of the cell, `thm1_i_zero` uses what this gives for the entropy production: it is continuous and periodic in time.
* The averages over the orientation concern one arrangement. For a frozen distribution of arrangements they are averaged once more.
* The variational principle `thm1_iii_principle` stands at one phase of the cell, with the printed hypotheses (a) to (d). Its test functions are smooth and periodic on each component, as in the paper. Lean takes the supremum over these functions, which are dense in the completed space of the paper, and states the dual side as an attained minimum. `thm1_iii_freeEnergy` connects hypothesis (d) with the rate of change of the free energies, given the transport theorem for the partition function of each component. For the pair of hard spheres, `thm1_iii_hard_spheres`, the test functions are continuously differentiable outside the contact sphere and decay like `1/r`, with gradient like `1/r²`.
* The last sentence on soft particles in part (iii), proved in Step 5b of Section 3 of the paper, is not formalized.

## Theorem 2, narrow gaps and slip

Definitions: `SphereCell`, `Gap`, `Gap.Profile` and `Network`. Statements: the files `Thm2…`.

* [Thm2Lens](SuspensionViscosity/Paper/Thm2Lens.lean) and [Thm2LensForce](SuspensionViscosity/Paper/Thm2LensForce.lean) treat the stress field (2.11). The equilibrium holds at every point of the lens. The divergence is taken along an orthonormal frame whose last vector is the axis, because `σ_zz` contains the second derivative of the profile and is differentiated along the axis only.
* [Thm2Network](SuspensionViscosity/Paper/Thm2Network.lean) proves the bound (2.13) for every weak solution with slip. The hypothesis (H-disj) is `LensesDisjoint`.
* The limits in [Thm2Reynolds](SuspensionViscosity/Paper/Thm2Reynolds.lean), [Thm2Hocking](SuspensionViscosity/Paper/Thm2Hocking.lean), [Thm2Unequal](SuspensionViscosity/Paper/Thm2Unequal.lean) and [Thm2Exact](SuspensionViscosity/Paper/Thm2Exact.lean) are written with ε and δ. The two radii are fixed, where the paper fixes their ratio, and the bounds are uniform in the rim radius within the printed margin. The cutoff `χ` is nonnegative, which the paper does not say. The simplest one, `1 - s²`, is `Cutoff.quadratic`.
* The exact resistance is the infimum of the dissipation over all admissible flows around the two spheres with unit speed of approach.
* [Thm2SlipExample](SuspensionViscosity/Paper/Thm2SlipExample.lean) gives two unit spheres at distance `d` with slip length `d⁵` in a cell of volume `64 d⁶` (in the proof a cube of side `4d²`), whose viscosity lies below the harmonic bound for all large `d`.
* [Thm2Clusters](SuspensionViscosity/Paper/Thm2Clusters.lean) proves the bound for clusters with one universal constant.

## Theorem 3, emulsions

Definitions: `DropCell` and `EmulsionHistory`. Statements: [Thm3Split](SuspensionViscosity/Paper/Thm3Split.lean), [Thm3Uniqueness](SuspensionViscosity/Paper/Thm3Uniqueness.lean), [Thm3Ball](SuspensionViscosity/Paper/Thm3Ball.lean), [Thm3Sheet](SuspensionViscosity/Paper/Thm3Sheet.lean), [EffectiveTensor](SuspensionViscosity/Paper/EffectiveTensor.lean), [Orientation](SuspensionViscosity/Paper/Orientation.lean).

* The surface of a drop enters through its area measure, unit normal and mean curvature. The divergence theorem in the drop and the divergence theorem on the closed surface characterize them, and both are fields of `DropCell`.
* Each index stands for one drop. The structure does not require that a drop is connected, but the lifting in `thm3_i_rest` holds for connected drops only.
* The splitting `thm3_i_splitting` takes the flow without surface tension as given and constructs the relaxation flow from it.
* For bubbles the flow is continued into the bubble as a divergence-free field, and such a continuation is part of the data. The part inside does not dissipate. The excess stress is written as an integral over the bubbles. The paper writes an integral over the matrix, and the two agree because the mean of the strain of a periodic field is zero.
* Uniqueness is stated for the velocities, up to one constant velocity, and exactly for fields with the same mean. For bubbles it concerns the matrix, under the hypothesis that the matrix with all its images is connected. This is the paper's assumption on the matrix.
* `thm3_i_rest` uses the lifting of a normal velocity for the direction from no dissipation to constant curvature. The other direction does not need it.
* The averages over the orientation use a probability measure on the orthogonal matrices that is invariant under rotations from both sides, such as the Haar measure of the rotation group.

## Theorem 4, contacts with friction

Definitions: `ContactNetwork` and `RoughCell`. Statements: [Thm4Cone](SuspensionViscosity/Paper/Thm4Cone.lean), [Thm4Flow](SuspensionViscosity/Paper/Thm4Flow.lean), [Thm4Rolling](SuspensionViscosity/Paper/Thm4Rolling.lean), [Thm4Orientation](SuspensionViscosity/Paper/Thm4Orientation.lean), [Orientation](SuspensionViscosity/Paper/Orientation.lean).

* The bounds over the Coulomb cone are algebraic and hold for every finite set of contacts that obey Coulomb's law. As in the paper, the examples for their sharpness are force systems and not equilibria of many particles.
* `RoughCell` lists touching pairs. It does not require that the list is complete. The theorems hold for every such list.
* In part (i) the coupled solution without friction is compared with every flow that does not push touching spheres into each other. `RoughCell.contactViscosity` is the least dissipation as an extended number, which is infinite if there is no such flow. With it `thm4_i_orientation_contacts` states the average over all orientations, the infeasible ones included.
* Among the coupled flows of `RoughCell`, rolling couples appear in `thm4_iii_rolling` only, with the power balance and the cancellation of the antisymmetric stresses. The contact stress of `ContactNetwork` in part (ii) carries an arbitrary antisymmetric contribution of rolling couples.
* The rotational resistance `R_ΩΩ^tot` is given by its quadratic form, the least dissipation of a flow in which all spheres rotate with the same angular velocity.

## Theorem 5, Corollary 6 and Lemma 7.1, inertia

Definitions: `CouetteFlow`, `ShearedCellFlow`, `shell` and `wShell`. Statements: the files `Thm5…`, `Cor5…` and `Lem5…`.

* `CouetteFlow` is a flow on the time axis together with the Stokes flow of the same arrangement. `HasStorage` holds the hypotheses of Section 2.6 on the solution and its energies: the equations of motion, the stress power of the upper wall, the formula for the rate of change of the kinetic energy, the motion of the centers of mass, the splitting of the collision work, and stored energies that do not grow on average. From these `thm5_i_energy` proves the integrated balance of energy (Section 7, Step 1), which `HasEnergyBalance` states.
* The force of the upper wall is defined by Green's formula, as the forces on the bodies are (`HasWallForce`): the weak form is tested also with flows that have a constant velocity at the upper wall. `thm5_i_wallForce` proves that this force exists for every weak solution, so it is no further hypothesis.
* The densities may be zero. So the creeping flow with `Re_p = 0` is included, also as the reference flow in `thm5_i_reduction`. The theorems of part (iii) divide by `Re_p²` and ask for a positive density of the fluid.
* The bodies are disjoint from each other and from the walls at every time, where the paper allows exceptional times of measure zero.
* `thm5_i_hashin_shtrikman` takes as hypothesis that the mean Stokes viscosities of the family obey the bound of Hashin and Shtrikman in the limit. That the family homogenizes to an isotropic medium is part of this hypothesis.
* `thm5_ii_dual` is the dual formula (2.33) at one instant. The accelerations enter as given fields that are integrable against all test fields. In the theorems on dilute families the acceleration is also locally integrable, and in Corollary 6 the material derivative of the fluctuation is integrable against all periodic fields of class H¹.
* [Thm5Shell](SuspensionViscosity/Paper/Thm5Shell.lean) proves the exact optimum over all divergence-free flows of finite energy in the shell. It has no hypotheses beyond positive parameters and `L > 1`. [Thm5Channels](SuspensionViscosity/Paper/Thm5Channels.lean) and [Thm5Closed](SuspensionViscosity/Paper/Thm5Closed.lean) give its four parts, its values and its growth.
* The dilute limits in [Thm5Dilute](SuspensionViscosity/Paper/Thm5Dilute.lean) are ordered: the inner filter carries the Reynolds number to zero, the outer one the distances to infinity. The hypotheses on the convective force and on the unsteady term are those of the paper, in the dual norm of the shell.
* In Corollary 6 ([Cor5LeesEdwards](SuspensionViscosity/Paper/Cor5LeesEdwards.lean), [Cor5Dilute](SuspensionViscosity/Paper/Cor5Dilute.lean)) the accelerations of the fluid and of the bodies are given fields. The formula for the rate of change of the whole kinetic energy, which connects them with the velocities, is the field `transport` of `HasStorage`. The condition of zero total momentum is not needed. One finite set numbers the contacts at all times. A contact that is not active carries no force and no couple. `cor5_hashin_shtrikman` is the bound for states whose frozen Stokes tensor is isotropic at almost every instant. `cor5_hashin_shtrikman_invariant` is the bound for an ensemble of flows with a rotation-invariant distribution of the geometry. The invariance enters as it is used: the mean of the frozen Stokes tensors does not change if the strain rate is rotated. The mean over the ensemble and the average over time may be exchanged, which is a hypothesis. The storage identities and the bounds on the stored energies are asked on the whole time axis, also for negative times.
* [Lem5Midplane](SuspensionViscosity/Paper/Lem5Midplane.lean) proves existence of the steady flow for one neutrally buoyant sphere, its uniqueness near the Stokes flow among flows that are odd about the center of the sphere, which is the class of the paper's proof, and the limits. [Lem5Family](SuspensionViscosity/Paper/Lem5Family.lean) builds from it one family of flows that satisfies all hypotheses of the divergence statement.

## Sources of the inputs

* G. W. Milton and R. V. Kohn (1988): the trace bound for the principal viscosities, used in `orientation_spheres`, `thm3_i_orientation`, `thm3_i_orientation_drops`, `thm4_i_orientation`, `thm4_i_orientation_contacts`, `cor5_hashin_shtrikman` and `cor5_hashin_shtrikman_invariant`.
* Z. Hashin and S. Shtrikman (1963): the bound for isotropic media, used in `thm5_i_hashin_shtrikman`.
* G. P. Galdi (2011): the lifting of a normal velocity by Bogovskii's operator, used in `thm3_i_rest`.
* Reynolds' transport theorem on a moving fluid domain (see Galdi 2002): used in `thm5_i_energy`, `thm5_i_pythagoras`, `thm5_i_reduction`, `thm5_i_hashin_shtrikman`, `cor5_energy`, `cor5_pythagoras`, `cor5_hashin_shtrikman` and `cor5_hashin_shtrikman_invariant`, and for hard particles in the rows of Theorem 1 that name it.
* Lax and Milgram: existence of the Stokes flows, used in `effective_tensor`, `orientation_spheres`, `thm3_i_effective_tensor`, `thm3_i_orientation_drops`, `thm3_i_splitting` and `thm4_i_orientation_contacts`.

The full references are in the paper.

## Checks

Lean's kernel checks every proof during the build. Comparator checks that the theorems of the library have exactly the statements of [RegistryChallenge.lean](RegistryChallenge.lean), with the same definitions, and that they use the three standard axioms only. The configuration is [comparator.json](comparator.json). In the same run nanoda, a separate implementation of the rules of Lean's logic, checks the exported proofs. None of these checks can tell whether a definition describes the physical object that the paper means. That needs a reader, and the statement file is made for this purpose.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
