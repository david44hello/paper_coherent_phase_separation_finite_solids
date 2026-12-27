# No Misfit Strain, However Large, Can Stop Spinodal Decomposition in a Large Enough Free-Standing Crystal

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/QLDCC.HDSVR  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679121  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25673935

## Abstract

When a solid separates into two phases on one coherent crystal lattice, the misfit between the phases costs elastic energy. In an unbounded isotropic solid with equal misfit in all directions this energy depends only on the variance of the composition (Bitter, Crum, Cahn), and a large misfit can suppress spinodal decomposition altogether. We study finite bodies with a free surface, in three-dimensional linear elasticity with a misfit strain proportional to the composition. A composition that varies linearly in space costs no elastic energy, whatever the shape of the body and whatever its elastic constants. Therefore the misfit, however large, can raise the critical size for spinodal decomposition at most by a factor that depends only on the shape and on the gradient energy. For a ball with isotropic gradient energy the increase is at most 7.43 percent, and for isotropic elasticity and equal misfit in all directions we derive the exact equation for its threshold. In this isotropic case the strain cannot be removed completely, however: every two-phase pattern in a ball keeps at least the fraction 19(1 − ν)/(64(7 + 5ν)) of the Bitter–Crum energy, where ν is Poisson's ratio. The proof starts from an exact splitting of the isotropic energy on every bounded Lipschitz domain, by which only the harmonic part of the composition can relax at the surface. We determine this relaxation for half-spaces, balls and spherical cavities, prove bounds for anisotropic and two-phase crystals, and show for stiffness independent of composition that the uniform state attracts every energy-dissipating solution of the Cahn–Hilliard–Larché equations exponentially fast, if the second derivative of the chemical energy stays above the negative of the threshold at all admissible compositions.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/tree/main/lean (checked with lake comparator and nanoda).

Partial formalization covering parts of Theorems 1 to 6, Corollary 1, and the rank-1 remark of the paper (31 mapped theorems in `lean/CLAIM_MAP.tsv`: 16 without external literature interfaces—four taking paper-derived scalar bounds as explicit hypotheses—and 15 conditional on explicit typed interfaces, using only standard Lean axioms; 5 unmapped rows). For the three compared theorems from Theorem 1 (1)–(2) in `lean/RegistryChallenge.lean`, concrete `H02Space D` and distributional `harmonicBergman D` are constructed in Lean and only the cited `ElasticSobolevSetup` interface is assumed (no steps of this paper's own proof are assumed in the compared three); the remaining 28 proved library theorems stay in `lean/CoherentPhaseLaw/Paper/Statements.lean` and include six library-only interfaces and scalar hypotheses packaging cited literature results together with openly disclosed steps of this paper's own proof (see [`lean/README.md`](lean/README.md) for the complete list of scope exceptions and assumptions).

## Contents

- `paper/coherent_phase_separation_in_finite_solids_v2.pdf`: the paper (v2, 35 pages).
- `paper/coherent_phase_separation_in_finite_solids_v2.tex`: its LaTeX source.
- `paper/fig3_spinodal_ceiling_and_bathtub.pdf, paper/fig1_curvature_dichotomy.pdf, paper/fig2_3d_fem_janus_splitting.pdf, paper/fig4_gpu_chl_and_materials.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License
- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files (`lean/`, prior to `v1.02`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New or modified files from `v1.02` on (`lean/CLAIM_MAP.tsv`, `lean/CoherentPhaseLaw.lean`, `lean/CoherentPhaseLaw/Defs.lean`, `lean/CoherentPhaseLaw/Inputs/Witness.lean`, and 9 other files added or updated in `lean/` in `v1.02`) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v1.01/SHA256SUMS.txt) (27 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 06:23:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981802** (`2026-12-27 06:59:39 UTC`)
- **`v1.02-lean`** — [`timestamps/v1.02-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v1.02-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.02-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v1.02-lean/SHA256SUMS.txt) (28 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 15:24:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981863** (`2026-12-27 15:48:37 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 02:59:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981784** (`2026-12-27 03:17:11 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_coherent_phase_separation_finite_solids/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:00:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981812** (`2026-12-27 08:07:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
