# Beyond Einstein's (1906) Formula: Force Chains and Inertia Bound the Viscosity of 3D Suspensions from Below

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/PBDNZ.KJWPJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25773980  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773979

## Abstract

Paint, fresh concrete, magma and emulsions are fluids that carry particles, drops or bubbles. Beyond very dilute and slow flows, their viscosity is mostly predicted by asymptotic formulas, simulations and empirical fits. We prove bounds and exact splittings for it in three dimensions, under explicitly stated hypotheses. The main results rest on new explicit constructions. First, for rigid spheres of arbitrary sizes, with or without Navier slip at their surfaces, we construct a stress field in exact equilibrium inside the narrow gaps between neighboring spheres. If the gap regions are disjoint, it gives a lower bound for the effective viscosity at every finite gap width. The bound is positive exactly when some set of balanced forces along the lines of centers does nonzero work on the imposed strain. For small gaps it recovers Reynolds' lubrication law without slip and, when the slip length scales with the gap, Hocking's law. Second, at every particle Reynolds number $`\mathrm{Re}_p`$, the viscosity of a sheared suspension is the mean Stokes viscosity of its changing arrangements plus two nonnegative terms, one from inertia and one from collisions, which we assume to create no energy. For small $`\mathrm{Re}_p`$ and an isolated sphere we compute in closed form the best lower bound for the inertial term that test flows in a concentric shell can give. It grows linearly with the radius of the shell. Hence, for one neutrally buoyant sphere in the middle of a shear cell, the inertial viscosity divided by $`\phi\,\mathrm{Re}_p^2`$, where $\phi$ is the volume fraction, tends to infinity when first $`\mathrm{Re}_p\to0`$ and then the cell grows in all directions. Further results treat Brownian particles with smooth soft interactions, whose thermal viscosity falls at least like the inverse square of the shear rate if the interactions and the mobility stay fixed and the drift is free of divergence; emulsions, where the effect of surface tension has an explicit upper bound in terms of the area of the surfaces at every viscosity ratio, bubbles included; and rough particles in contact, where sharp bounds on the contact stresses give lower bounds for the friction coefficient. The proofs rest on energy balances, on orthogonal splittings of the dissipation and on explicit test fields. Numerical solutions illustrate the bounds. Published data serve as context; they do not test the new bounds.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_suspension_viscosity_bounds/tree/main/lean (checked with lake comparator and nanoda).

The formalization is partial (`134` compared statements: `110` unconditional and `24` conditional, with no custom Lean axioms and no step of this paper's own proof assumed). The formalized main results of Theorems 1–5, Corollary 6, and Lemma 7.1 are proved given explicitly stated cited theorems of Milton and Kohn (1988), Hashin and Shtrikman (1963), and Galdi (2002, 2011), Lax–Milgram periodic Stokes existence, and classical divergence and Reynolds' transport theorems on moving domains. Not formalized: one sentence of Theorem 1 (iii) (that its hypotheses and uniform integrability hold unconditionally for smooth, uniformly elliptic soft particles) and the numerical tests and experimental comparisons of Section 8; in Theorem 1, model (a), Lean also requires a $C^1$ drift up to contact rather than the paper's $L^1$ integrability assumption. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the complete item-by-item map.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_suspension_viscosity_bounds/

## Contents

- `paper/suspension_viscosity_bounds_v1.pdf`: the paper (v1, 64 pages).
- `paper/suspension_viscosity_bounds_v1.tex`: its LaTeX source.
- `paper/fig1_thm1_brownian.pdf, paper/fig2_thm2_lubrication.pdf, paper/fig3_thm3_emulsion.pdf, paper/fig4_thm4_thm5_friction_inertia.pdf`: the figures.
- `lean/`: the Lean 4 formalization (partial).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The original Lean 4 files, verification scripts, and documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_suspension_viscosity_bounds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_suspension_viscosity_bounds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 02:55:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982245** (`2026-12-30 03:07:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_suspension_viscosity_bounds/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_suspension_viscosity_bounds/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (95 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 11:48:13 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 11:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
