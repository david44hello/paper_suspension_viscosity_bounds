<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved given the cited theorems of Milton and Kohn, of Hashin and Shtrikman, and of Galdi, and classical facts of analysis (listed below; zero custom Lean axioms). One sentence of Theorem 1 (iii) is not formalized: that its hypotheses hold unconditionally for smooth, uniformly elliptic soft particles.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every proof is complete and rests on Lean's three standard axioms | passed |
| nanoda | an independent proof checker accepts the same proofs | passed |
| Comparator | the 134 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_suspension_viscosity_bounds/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Beyond Einstein's (1906) Formula: Force Chains and Inertia Bound the Viscosity of 3D Suspensions from Below

Dave Goel

[Paper](https://doi.org/10.5281/zenodo.25773980) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_suspension_viscosity_bounds).

## What is not in Lean

* **Theorem 1 (iii), one sentence.** For smooth, uniformly elliptic soft particles the paper shows in Section 3, Step 5b, that hypotheses (a) to (d) and the uniform integrability hold unconditionally. That step needs the existence of the periodic solution and parabolic estimates that are uniform in the shear rate. Lean proves the variational principle under (a) to (d), as the theorem states it.
* **Theorem 1, hard spheres with hydrodynamics (model (a)).** Lean asks that the drift `C : E` is of class C¹ up to contact. The paper asks there only that the terms of the integration by parts are integrable. Lubrication can make the drift less regular at contact.
* The numerical tests and the comparison with experiments in Section 8, and the remarks of the paper except for the parts named in the claim map.

## What is proved

| Statement | Content in Lean |
| --- | --- |
| Theorem 1, Brownian particles | The balance of free energy, the splitting of the viscosity with its nonnegative thermal part, all ceilings for soft particles, the exact identity, the two ceilings and the limit for a pair, the contribution of the contact layer, the variational principle for weak shear, and the value 12/5 for hard spheres. |
| Theorem 2, narrow gaps and slip | The explicit stress field in the gap with its equilibrium, forces and torques. The lower bound by force chains at every finite gap width. The laws of Reynolds and Hocking for fixed radii, unequal slip, the exact resistance at fixed slip and the capture ceiling. The slip profiles use a nonnegative cutoff. Forests, chains, a winding triangle, an example with slip below the harmonic bound, and the bound for separated clusters. |
| Theorem 3, emulsions | The splitting of the flow, its uniqueness (for bubbles in a connected matrix), the energy identities, the floor of Reuss, the variational formula with the curvature, the ceiling for surface tension at every viscosity ratio with bubbles included, the constant 25/6 with its equality case, and flat layers in three dimensions. |
| Theorem 4, contacts with friction | The minimum principle without friction, its average over all orientations, all bounds over the Coulomb cone with their sharpness, the friction certificates, the partition of the dissipation, and the bound for the antisymmetric stress. |
| Theorem 5, inertia | The balance of energy with the power of the upper wall, orthogonality, the splitting of the viscosity, the dual formula, the exact optimum over all flows in a spherical shell with its closed form and its growth, the bound for dilute families and the divergence. |
| Corollary 6, sheared periodic cell | The balance of power and energy, orthogonality, the splitting of the viscosity, the bound of Hashin and Shtrikman for isotropic states and for rotation-invariant ensembles, the dual formula, the bound for dilute families and the divergence, in the periodic cell with contacts across its boundary. |
| Lemma 7.1, one sphere in the midplane | Existence of the steady Navier–Stokes flow at small Reynolds number, its local uniqueness among flows that are odd about the center of the sphere, its limits, and a family of flows that satisfies all hypotheses of Theorem 5 (iii). |

## What is assumed

Results of the literature and classical facts that enter as hypotheses, each in the type of the theorem that uses it:

1. **The trace bound of Milton and Kohn (1988)** for the five principal viscosities of a mixture, in the averages over the orientation of the strain rate in Theorems 1 (i), 3 (i) and 4 (i) and in both cases of the bound in Corollary 6. Lean proves the step from this bound to the averages.
2. **The bound of Hashin and Shtrikman for isotropic media**, in the bulk limit of Theorem 5 (i). Lean assumes the bound for the mean Stokes viscosities of the family in the limit. That the family homogenizes to an isotropic medium is part of this hypothesis.
3. **The lifting of a normal velocity** to a divergence-free field (Bogovskii's operator, see Galdi 2011), for one direction of the statement on constant curvature in Theorem 3 (i).
4. **Existence of the Stokes flow for every strain rate** (Lax and Milgram), in the statements on the effective viscosity tensor and its averages in Theorems 1 (i), 3 (i) and 4 (i), and existence of the flow without surface tension in the splitting of Theorem 3 (i).
5. **The divergence theorem and Reynolds' transport theorem on the moving set of admissible configurations** of hard particles in Theorem 1. The transport theorem is stated with the normal speed of the affine flow at contact. That a contact face of two spheres has this speed is proved (`thm1_contact_speed`). Part (iii) takes the same transport theorem for the partition function of each component. For soft particles Lean proves both theorems on the whole box. In Theorem 5 (i) and in Corollary 6 the formula for the rate of change of the whole kinetic energy, which is Reynolds' transport theorem for the fluid and the rigid motion of the bodies (see Galdi 2002). Lean proves the balance of energy from this formula and the equations of motion.

The theorems speak about solutions with the standing hypotheses of Section 2 of the paper. These stand in Lean as fields of structures or as hypotheses: the constitutive law (3.1) for the thermal stress, the regularity of the densities, of the drift and of the mobility up to contact, the convergence of the lattice sums of pair potentials and, for infinite range, their differentiation term by term, the existence of the long-time averages, storage terms that do not grow on average, accelerations that are integrable against the test fields, and the splitting of the collision work into an elastic and a dissipative part. Lean does not prove that such solutions exist in general. Flows around bubbles come with a divergence-free continuation into the bubbles. [The proof guide](WHAT_TO_READ.md) lists these hypotheses for each law and says where the form in Lean differs from the printed one.

## How to verify

Run these commands from this directory with Elan, Python 3 and a POSIX system with Bash and GNU coreutils. Lean and Mathlib are pinned to 4.37.1. The first run downloads the pinned dependencies.

```bash
./scripts/check.sh
lake --no-cache comparator
./scripts/kernel_replay.sh
```

The first command verifies the source hashes, builds the library and compares Lean's report on [PrintAxioms.lean](PrintAxioms.lean) with the published [axiom report](AUDIT.md). It ends with `PASS mapped declarations and kernel dependencies`. The second compares all 134 statements of the claim map with [RegistryChallenge.lean](RegistryChallenge.lean), a file that imports Mathlib only and contains the definitions and the statements with open proofs. It ends with `Your solution is okay!`. The third replays the compiled library with the checkers that come with the toolchain.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
