# Certified Closed-Form Global Nonlinear Diffraction Tomography & Quantitative 3D Inverse Scattering (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone Mathlib-only package, 2026-12-21.

> **AI disclosure.** The Lean proofs, manuscripts, and verification scripts in this package were developed with AI assistance under the author's direction. The results are asserted only because the Lean 4 kernel checks every proof from scratch (`#print axioms` shows strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry`, zero `native_decide`, zero custom axioms).

## Overview

This standalone Mathlib-only Lean 4 package (`leanprover/lean4:v4.36.0`, `344` verbatim modules under `MathlibExt/`, zero `cslib`/`Physlib` dependencies) contains the complete verified Lean 4 formalization backing two companion manuscripts under `papers/`:

1. **Quantitative 3D Inverse Scattering & Calderón Advances (`papers/quantitative_inverse_scattering/main.tex`):**
   - **Explicit single-logarithmic (`1/8` exponent) single-far-field cuboid shape stability** (`SingleFarFieldCuboidPerCorner3D.lean`, `ExplicitSingleFarFieldShapeStability3D.lean`, `ExplicitCornerScattering3D.lean`): bypasses physical-space exterior unique continuation via 1-variable complex-sphere Hadamard continuation at $\varphi = 0$ onto an anisotropic corner CGO wave, upgrading Blåsten–Liu's (2021) double-logarithmic estimate to an explicit closed-form single-logarithmic bound $(\log(C_{\min}/\varepsilon_{\mathrm{ff}}))^{-1/8}$ (zero Lambert $W$) with independent per-corner contrast non-vanishing and direct Lippmann–Schwinger `totalField` instantiation.
   - **Multi-scale dyadic Richardson CGO extrapolation** (`MultiScaleCGORichardson3D.lean`, `MultiScaleCGOLogExponent3D.lean`): algebraic order-$m$ Faddeev inverse-symbol expansion across scales $s_r = 2^r s$ ($\ell^1$ weight $\le 2^m - 1$), explicit linear-in-regularity stability exponent $\mu_U(2, 6, 1/10) = 2400/2057 > 1$ (complementing Novikov 2011), and uniform $m$-independent matched-space Mandache bracket ratio $\le 21(1+\gamma)^2$ on $\mathcal{S}_{2m+4,M}(X)$.
   - **Sharp 3D linearized Calderón stability constants** (`LinearizedCalderon3DSharpStability.lean`, `SingleFarFieldCuboidPerCorner3D.lean`): 3D vs. 2D radial Hilbert–Schmidt divergence $\sum (2n+1)/n^2 = \infty$, sharp dipole $H^{1/2}$ bounds $(2\ell+3)/(2\ell+1) \in (1, 3]$, exact $K=1$ radial Gram eigenvalue $(32-\sqrt{964})/120 \ge 1/128$, and optimal $-\alpha$ log-stability directly from the bilinear $L^2(Q_L)$ gradient-norm bound.
2. **Closed-Form Global Nonlinear Diffraction Tomography Monograph (`papers/lean4_diffraction_tomography/main.tex`):**
   - End-to-end 3D and 2D Lippmann–Schwinger scattering, Sylvester–Uhlmann & Bukhgeim CGO inversion, dual-Runge continuation, limited-aperture cap/arc continuation, choice-free $L^2$ reconstruction, elementary closed-form constants, and nonlinear Mandache optimality (`PhysicalDiffractionTomographyTrueClosure.lean`, 83-clause `AG7` closure; `ExtendedClosedFormTomographyCapstone.lean`, `AH7`).
   - Physical & lab-noise extensions (`AH8`–`AH17`, `AH25`–`AH27`): elementary $L^2$/$L^p$ CGO inversion, Waves 1–3 lab-noise tightening ($81\times$–$2{,}366\times$), partial-direction Ewald visible-wedge stability, real-resonance ITE separation & meromorphic Fredholm–Laurent contour recovery, full 3D homogeneous & inhomogeneous vector Maxwell scattering (Stratton–Chu box identity, Kerker conditions, bistatic TE/TM $(\varepsilon,\mu)$ inversion), Isakov flat-face reflection, anisotropic & rough 3D Calderón, and 3D boundary rigidity / tensor X-ray / Herglotz Abel inversion.

### Honest Scope & Prior-Art Boundaries

- Single-log single-far-field stability (`1/8` exponent) holds for **axis-aligned 3D cuboids** with Lipschitz-near-corners source $k^2 \eta_j u_j$ (vs. Blåsten–Liu 2021 arbitrarily rotated cuboids / $C^\alpha$, $\alpha > 1/4$, which obtains double-log without closed-form constants).
- Multi-scale Richardson CGO credits **Novikov (2011)** and **Novikov–Santacesaria (2010)** for first surpassing the $<1$ exponent barrier; the small-noise threshold $\delta_U > 0$ in `MultiScaleCGOLogExponent3D.lean` is proved existentially (while $C_m$ and the $m=1$ threshold are elementary closed forms).
- The formalization monograph (`AG7` + `AH1`–`AH17`) formalizes classical inverse-scattering theory with full transparency on remaining scope boundaries (see Table 2 in `papers/lean4_diffraction_tomography/main.tex`).

## Quick Verification

### 1. Zero-dependency numerical & exact-arithmetic check (< 1 second, no Lean needed)

```bash
python3 papers/quantitative_inverse_scattering/verify_paper2_numerics.py
```

Verifies the concrete two-cuboid plane-wave non-vacuity witness, exact rational dyadic Richardson weights and $\ell^1 \le 2^m - 1$ bounds ($m=1,\dots,8$), $\mu_U(2,6,1/10) = 2400/2057 > 1$, matched-space Mandache ratio $\le 21(1+\gamma)^2$, and exact 3D linearized Calderón $K=0$/$K=1$ constants.

### 2. Full Lean 4 + manifest + axiom verification (`leanprover/lean4:v4.36.0`, Mathlib only)

```bash
python3 check.py
```

Verifies `MANIFEST.sha256`, runs `verify_paper2_numerics.py`, fetches Mathlib cache, builds `DiffractionTomography`, `Palomar.Solution`, and `AxiomAudit`, and checks all 29 declarations in `AUDIT.txt` (4 `Palomar.Solution` targets + 25 library capstones) depend strictly on `{propext, Classical.choice, Quot.sound}`.

## Palomar Registry Scaffold

This repository includes a complete [Palomar Registry](https://github.com/PalomarRegistry/PalomarSubmission) mechanical preflight scaffold (`Palomar/Challenge.lean`, `Palomar/Solution.lean`, `Palomar/comparator.json`, `Palomar/formalization.yaml`, and `.github/workflows/palomar-preflight.yml`) with `enable_nanoda: true` and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`, exposing four self-contained Mathlib-only target theorems:

- `DiffractionTomographyChallenge.linearized_calderon_3d_opt_log_stability`
- `DiffractionTomographyChallenge.radial_calderon_3d_vs_2d_sharp_separation`
- `DiffractionTomographyChallenge.multiscale_richardson_cgo_beats_single_scale`
- `DiffractionTomographyChallenge.single_farField_cuboid_uniqueness_3D`

## Licensing & Provenance

See `LICENSE`, `LICENSE.atlas`, and `NOTICE`. All 335 original Lean 4 files (331 original modules under `MathlibExt/`, plus `DiffractionTomography.lean`, `AxiomAudit.lean`, `Palomar/Challenge.lean`, and `Palomar/Solution.lean`) as well as the manuscripts, verification scripts, and manifest are Copyright (c) 2026 Skyler Niedzielski (`@ChironTheCentaur`) under the Apache License, Version 2.0 (`LICENSE`). Exactly 13 upstream helper modules under `MathlibExt/` are included byte-for-byte verbatim from `facebookresearch/atlas-lean` (commit `6176a122d4`), Copyright (c) Meta Platforms, Inc. and affiliates., with their original Meta headers and `LICENSE.atlas` preserved intact (see `NOTICE` for the complete list).
