/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
public import MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D
public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D
public import MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D
public import MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
public import MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D
public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
public import MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
public import MathlibExt.Analysis.Scattering.ElementaryConstants2D
public import MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
public import MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality
public import MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
public import MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D
public import MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
public import MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
public import MathlibExt.Analysis.Scattering.ElementaryWiring2D
public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D
public import MathlibExt.Analysis.Scattering.NoisyDualRunge3D
public import MathlibExt.Analysis.Scattering.ElementaryConstants3D
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D
public import MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon

/-!
# True closure of physical diffraction tomography: version 4, Track AF and Track AG

`PhysicalDiffractionTomographyMasterClosureV4` (#865) joined the physical diffraction tomography
results through Track AD into one capstone. The twelve rungs of Track AF (thirteen modules) have
landed since (#870, #873-#877, #879, #881, #883-#886), and then the three rungs of Track AG
(#892-#894), plus AG5 (`ElementaryWiring3D`, #899) and AG6 (`ElementaryMandacheAndRecon`, #900);
this module folds all of their headline results in. It is pure assembly, built the same
way as version 4: every clause is `type_of% (theorem applied to the shared configuration)`, so
it cannot drift from the theorem it cites, and the proof is the list of those theorems.

The shared configuration and the hypotheses are exactly those of the version-4 closure
(`physical_diffraction_tomography_master_closure_v4`). The 3D clauses are specialised to
`k, X3, R3_rad` (and to the box side `L3` where the cited result takes one), the 2D clauses to
the wavenumber `k2`; every other parameter of a cited result stays quantified in its clause. The
AG2 cutoff clauses take `R3_rad` as their radius `R`, and the AG3 frame clauses take no
configuration parameter. The two abstract AF5a clauses are stated at the universe levels
`u, v` of this declaration.

## Clauses

1. The whole version-4 closure (which contains versions 3 and 2, the physical master theorem and
   Track AD), as `type_of%` of `physical_diffraction_tomography_master_closure_v4`.

Weighted-`L²` admissibility in 3D (#879, AF1a, `NoisyReconstructionL2Admissible3D`):

2. `norm_dataReconL2_sub_fourier_le_omega`: with the approximate `h`-solution in the face-weighted
   class `L²(B_Ξ, w_i dξ)`, the error of `dataReconL2` is at most the NS-5c modulus `ω(δ)`.
3. `tendsto_dataReconL2_sub_fourier`: that error tends to `0` as `δ → 0⁺` (cutoff cubes
   `a > 10R`).

Choice-free grid Tikhonov solver in 3D (#883, AF1b, `NoisyReconstructionChoiceFree3D`):

4. `exists_norm_dataReconChoiceFree_sub_fourier_le`: at fixed `δ`, on every grid finer than some
   `n₀`, `|dataReconChoiceFree(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ 48 · reconErrBound(…)`.
5. `tendsto_dataReconChoiceFree_sub_fourier`: for every `γ > 0` and all small `δ > 0`, the error
   is `≤ γ` on every grid finer than some `n₀(δ)`.

Choice-free spatial contrast inversion in `L²(ℝ³)` (#885, AF2, `SpatialL2ContrastInversion3D`):

6. `tendsto_spatialReconChoiceFree_sub`: under an `H^α` bound on `1_X η`, for every `γ > 0` and
   all small `δ > 0`, `(∫ ‖u_rec - 1_X η‖²)^{1/2} ≤ γ` for `n ≥ n₀(δ)`.
7. `tendsto_eLpNorm_spatialReconChoiceFree_sub`: the same for `eLpNorm (u_rec - 1_X η) 2`.

Choice-free cap-to-sphere continuation (#884, AF3a, `ChoiceFreeCapContinuation3D`):

8. `capContinueChoiceFree_congr`: the continuation map reads the data only on the caps
   `C₁ × C₂` (at finitely many samples there).
9. `capContinue_capstone`: the continued datum is jointly continuous, reads only the caps, is
   within `capContinueRate δ` of the far field on `S² × S²`, and `capContinueRate δ → 0`.

Choice-free limited-aperture reconstruction (#886, AF3b, `ChoiceFreeLimitedApertureRecon3D`):

10. `capSpatialReconChoiceFree_congr`: the spatial reconstruction reads the data only on
    `C₁ × C₂`.
11. `choiceFree_limitedAperture_capstone`: cap locality, pointwise convergence to
    `𝓕(1_X η)(ξ₀/2π)` and spatial `L²(ℝ³)` convergence, from noisy open-cap data alone.

Elementary closed-form 2D constants (#874, AF4a, `SmoothRadialCutoff2D`,
`ElementaryConstants2D`, at the 2D wavenumber `k2`):

12. `norm_lsResolvent2D_le_elem`: `‖(1 - V_k η)⁻¹‖ ≤ elemResolventBound2D k R M` for passive
    contrasts with `|η| ≤ M`.
13. `shellM₁2D_le_elem`: the gradient supremum of the explicit `C^∞` shell cutoff is at most the
    closed form `elemShellM₁2D ρ`.
14. `shellM₂2D_le_elem`: its Laplacian supremum is at most `elemShellM₂2D ρ`.
15. `integral_norm_sq_sub_le_log_rate_elementary`: full-aperture 2D noisy log stability with a
    closed-form constant and noise level.
16. `integral_norm_sq_sub_le_log_of_arcs_elementary`: the same from two open arcs of `S¹`.

Data-only noisy reconstruction in 2D (#873, AF4b, `NoisyDataReconstruction2D`, at `k2`):

17. `integral_norm_sq_recon2D_sub_le`: for `η` supported in `D_{ρ₀}`, `ρ₀ < ρ`, and data within
    `δ` of its far field on `S¹ × S¹`,
    `∫ |recon2D δ A - η|² ≤ explicitStabilityConst2D (2L) (2M) (log (3δ)⁻¹)^{-1/22}`.
18. `integral_norm_sq_recon2DArcs_sub_le`: the same from data on two open arcs only.
19. `tendsto_reconRate`: `C (log (3δ)⁻¹)^{-1/22} → 0` as `δ → 0⁺`.

Abstract Mandache metric-entropy optimality (#870, AF5a, `MandacheMetricEntropyOptimality`):

20. `mandache_entropy_log_minimax_lower_bound`: for any forward map `F : E → Y` of pseudometric
    spaces, an `exp(c₁ n^p)` packing at separation `c₂ n^{-α}` and an `exp(C₃ (log (C₄/δ))^q)`
    covering give a logarithmic minimax lower bound for every reconstruction map.
21. `mandache_entropy_rules_out_every_holder_rate`: under the same hypotheses no reconstruction
    map has a Hölder rate `C δ^γ`, `γ > 0`.

Nonlinear physical Mandache optimality in 3D (#875, AF5b, `NonlinearMandacheOptimality3D`):

22. `nonlinear_mandache_log_lower_bound_3D`: on the `Cᵐ` ball `smoothClass X m M` there are two
    contrasts with nonlinear far fields `δ`-close on `S² × S²` and `L²` distance at least
    `c (log (C/δ))^{-7m/3}`; every reconstruction map from data on any direction sets errs by
    half that.
23. `nonlinear_no_holder_from_directions_3D`: no Hölder stability estimate holds on that class,
    for data on any direction sets `C₁ × C₂` (caps included).
24. `nonlinear_no_holder_reconstruction_3D`: no reconstruction map from such data has a Hölder
    rate.

Nonlinear physical Mandache optimality in 2D (#876, AF5c, `MandacheNonlinearOptimality2D`, at
`k2`):

25. `mandache2D_log_lower_bound`: on the #854 class there are two contrasts with far fields
    `δ`-close on `S¹ × S¹` and `L²` distance at least `mandacheConst2D (log (C₄/δ))^{-5/2}`;
    every reconstruction map errs by half that.
26. `mandache2D_no_holder`: no Hölder stability `(∫ |η₁ - η₂|²)^{1/2} ≤ C δ^γ`, `γ > 0`.
27. `mandache2D_arcs_log_lower_bound`: the lower bound of clause 25 from data on open arcs.
28. `mandache2D_arcs_no_holder`: clause 26 from data on open arcs.
29. `logType_sharp2D`: on the same class, the #854 upper bound `C (log 1/δ)^{-1/22}` and the lower
    bound `c² (log (C₄/δ))^{-5}` for `∫ |η₁ - η₂|²`: logarithmic stability is optimal in type.

Active media at every non-resonant `k > 0` (#877, AF6, `ActiveNonResonantStabilityRecon3D`):

30. `noisy_dataOnly_active_3D`: for any sign of `Im η`, with `1 - V_k η` invertible and
    `‖(1 - V_k η)⁻¹‖ ≤ Λ`, the data-only map `dataReconOf` is within `ω_Λ(δ)`, and
    `ω_Λ(δ) → 0`.
31. `noisy_dataOnly_active_ball`: for `k` outside the real resonance set of `η₀`, the same
    uniformly on the `L^∞`-ball of radius `ballRadius` around `η₀`, with
    `Λ = 2 ‖(1 - V_k η₀)⁻¹‖`.
32. `noisy_dataOnly_damped_3D`: for `Im η ≥ γ > 0` a.e., the same with the closed form
    `Λ = dampedResolventBound k R M γ = 2 + 2 k⁴ R⁴ M³ / (3γ)`.

Sobolev-scaling stability exponents (#881, AF7, `SobolevScalingStabilityExponent`):

33. `integral_weighted_fourier_sub_le_full2D`: in the 2D `H^α` class at `k2`, for `0 ≤ s ≤ α`,
    `∫ ‖ζ‖^{2s} ‖𝓕(η₁ - η₂) ζ‖² ≤ C (log 1/δ)^{-2θ(1 - s/α)}` from full-aperture data,
    `θ = theta2D = 1/44`.
34. `integral_weighted_fourier_sub_le_arcs2D`: the same from data on two open arcs.
35. `integral_weighted_fourier_sub_le_full3D`: the 3D form at `(k, X3, R3_rad, L3)`, with
    `θ = rateExponent α γ = 2α/((2α+3)(1+γ)²)`.
36. `sobolevLogStabilityBound_full2D`: the 2D full-aperture `L²` bound in the common
    `SobolevLogStabilityBound` shape, exponent `theta2D`.
37. `sobolevLogStabilityBound_arcs2D`: the same from two open arcs.
38. `sobolevLogStabilityBound_full3D`: the 3D full-aperture `L²` bound, exponent
    `rateExponent α γ`.
39. `sobolevLogStabilityBound_caps3D`: the same from two open caps.

Elementary 2D constants wired downstream (#892, AG1, `ElementaryWiring2D`, at `k2`):

40. `integral_norm_sq_recon2D_sub_le_elementary`: clause 17 with the closed forms:
    `3δ ≤ elemNoiseLevel2D k2 ρ (2M)` gives
    `∫ |recon2D δ A - η|² ≤ elemStabilityConst2D k2 ρ (2L) (2M) (log (3δ)⁻¹)^{-1/22}`.
41. `integral_norm_sq_recon2DArcs_sub_le_elementary`: clause 18 with the closed forms
    `elemArcNoiseLevel2D`, `elemArcStabilityConst2D`.
42. `norm_contrastLp_recon2D_sub_sq_le_elementary`: the bound of clause 40 for the `L²(D_ρ)`
    distance of the `contrastLp` classes.
43. `norm_contrastLp_recon2DArcs_sub_sq_le_elementary`: the same from two open arcs.
44. `logType_sharp2D_elementary`: clause 29 with `elemStabilityConst2D` and `elemNoiseLevel2D`
    in the upper bound.
45. `logType_sharp2D_arcs_elementary`: the open-arc form, with the elementary open-arc upper
    bound and the full-aperture Mandache pair as the lower bound.
46. `integral_weighted_fourier_sub_le_full2D_elementary`: clause 33 with the constant
    `elemStabilityConst2D k2 ρ L M + (2 S_H)²` and noise level `elemNoiseLevel2D k2 ρ M`.
47. `integral_weighted_fourier_sub_le_arcs2D_elementary`: clause 34 with the closed forms.
48. `sobolevLogStabilityBound_full2D_elementary`: clause 36 with constant
    `√(elemStabilityConst2D k2 ρ L M)` and noise level `elemNoiseLevel2D k2 ρ M`.
49. `sobolevLogStabilityBound_arcs2D_elementary`: clause 37 with the closed forms.

Elementary 3D cutoff and resolvent constants (#894, AG2, `SmoothRadialCutoff3D`,
`NoisyDualRunge3D`, `ElementaryConstants3D`):

50. `NoisyDualRunge3D.shellM₁_le_elem`: the 3D dual Runge cutoff is now the explicit `C^∞`
    radial cutoff, and its gradient supremum `shellM₁ hR3 hd` is at most
    `elemShellM₁3D (R3_rad + d) d`.
51. `NoisyDualRunge3D.shellM₂_le_elem`: its Laplacian supremum `shellM₂ hR3 hd` is at most
    `elemShellM₂3D (R3_rad + d) d`.
52. `explicitResolventBound_le_elem`: `explicitResolventBound k hR3 M ≤
    elemResolventBound3D k R3_rad M` for `M ≥ 0`, a closed form built from rational arithmetic,
    `π`, `√`, `exp`, `log`, real powers, `max`, `min` and `|·|`.
53. `norm_lsResolvent_le_elem_3D`: `‖(1 - V_k η)⁻¹‖ ≤ elemResolventBound3D k R3_rad M` for
    passive `η` with `‖η‖_∞ ≤ M`.
54. `physical_diffraction_tomography_3D_rate_elementary`: the explicit 3D capstone at
    `(k, X3, R3_rad, L3)`, with its clause 9 in the elementary form
    `Λ = elemResolventBound3D k R3_rad M`.

Explicit CGO frame (#893, AG3, `FaddeevCGOInversion3D`):

55. `cgoFrame_zero`: `cgoFrame 0` is the standard basis.
56. `cgoFrame_of_ne_zero`: for `ξ ≠ 0`, `cgoFrame ξ` is the explicit frame
    `(u₀, u₁, u₀ × u₁)` with `u₀ = cgoUnit ξ` and `u₁ = cgoPerp ξ`; no choice operator selects it.
57. `cgoFrame_inner_zero`: `⟪ξ, cgoFrame ξ 0⟫ = ‖ξ‖`.
58. `cgoFrame_inner_one`: `⟪ξ, cgoFrame ξ 1⟫ = 0`.
59. `cgoFrame_inner_two`: `⟪ξ, cgoFrame ξ 2⟫ = 0`.

Elementary 3D constants wired downstream (#899, AG5, `ElementaryWiring3D`):

60. `elemNoiseThreshold3D_le_explicit`: `elemNoiseThreshold3D k R3_rad L3 M α γ ≤
    explicitNoiseThreshold k hR3 hRL3 M α γ` for every `M ≥ 0`, `γ > 0`.
61. `norm_sub_le_rate_of_noisy_farField_elemThreshold`: 3D full-aperture noisy log stability below
    the elementary threshold `elemNoiseThreshold3D`.
62. `norm_farFieldData_sub_le_elemCapRate`: 3D limited-aperture cap continuation with elementary
    `elemCapRate3D` (eliminating `Nat.ceil` and `explicitResolventBound`).
63. `norm_sub_le_rate_of_caps_elem`: 3D limited-aperture noisy log stability below
    `elemCapNoiseThreshold3D`.
64. `integral_weighted_fourier_sub_le_full3D_elementary`: 3D full-aperture `Ḣ^s` stability below
    `elemFullNoiseLevel3D`.
65. `integral_weighted_fourier_sub_le_caps3D_elementary`: 3D limited-aperture `Ḣ^s` stability below
    `elemCapsNoiseLevel3D` with elementary `elemCapsConst3D`.
66. `sobolevLogStabilityBound_full3D_elementary`: 3D full-aperture `SobolevLogStabilityBound` with
    elementary noise level.
67. `sobolevLogStabilityBound_caps3D_elementary`: 3D limited-aperture `SobolevLogStabilityBound`
    with elementary noise level and constant.
68. `norm_capContinueChoiceFree_sub_le_elementary`: choice-free 3D cap continuation with elementary
    error rate `elemCapContinueRate3D`.
69. `tendsto_elemCapContinueRate3D`: `elemCapContinueRate3D k R3_rad M ε₁ ε₂ δ → 0` as `δ → 0⁺`.
70. `norm_noisyCapRecon_sub_fourier_le_elemThreshold`: 3D data-only limited-aperture reconstruction
    below the elementary threshold `elemCapDataThreshold3D`.
71. `physical_diffraction_tomography_3D_closed_form`: 10-clause 3D closed-form capstone adding the
    elementary full-aperture stability threshold to clause 54.

Elementary 2D forward/Mandache and zero-existential 3D Mandache (#900, AG6,
`ElementaryMandacheAndRecon`):

72. `fwdConst_le_elem`: `fwdConst k2 hR X M ≤ elemFwdConst2D k2 R M`, removing `greenL2Mass`,
    `volume`, `‖farFieldCoeff2D‖` and `explicitResolventBound2D`.
73. `norm_ffData_sub_le_elemFwd`: 2D forward Lipschitz bound with `elemFwdConst2D`.
74. `integral_norm_sq_elemRecon2D_sub_le`: 2D full-aperture data-only reconstruction using the
    elementary grid step `elemNetStep2D`, elementary threshold and elementary stability constant.
75. `integral_norm_sq_elemRecon2DArcs_sub_le`: the same from data on two open arcs.
76. `mandache2D_log_lower_bound_elementary`: 2D full-aperture nonlinear Mandache log lower bound
    with elementary constants and threshold (`elemMandacheConst2D`, `elemMandacheC4_2D`,
    `elemMandacheNoise2D`).
77. `mandache2D_arcs_log_lower_bound_elementary`: the same lower bound from two open arcs.
78. `logType_sharp2D_full_elementary`: two-sided 2D logarithmic sharpness with elementary upper
    and lower constants and thresholds (full aperture).
79. `logType_sharp2D_arcs_full_elementary`: the same on two open arcs.
80. `norm_iteratedFDeriv_elemPolyBump3D_le`: explicit radial polynomial `Cᵐ` bump in 3D with
    uniform derivative bound `elemBumpConst3D m = (18 · 2^m)^{m+1}`.
81. `nonlinear_mandache_log_lower_bound_3D_closed_form`: 3D nonlinear Mandache log lower bound with
    zero existential constants (`elemBumpConst3D m ≤ M`), elementary `elemNlLogConst3D`,
    `elemTailConst3D` and `elemNlNoiseThreshold3D`.
82. `nonlinear_no_holder_from_directions_3D_closed_form`: no Hölder stability from any direction
    sets `C₁ × C₂` under the zero-existential hypothesis `elemBumpConst3D m ≤ M`.
83. `nonlinear_no_holder_reconstruction_3D_closed_form`: no reconstruction map has a Hölder rate
    from any direction sets under `elemBumpConst3D m ≤ M`.

## Scope

Nothing here is new mathematics and nothing is proved beyond the cited theorems. The conclusion
uses no Fourier-uncertainty norm hypothesis and no masked spectra, and it cites no deprecated
declaration (the module builds with zero warnings). What the cited theorems leave open stays
open. Clause 1 keeps every limitation listed in the version-4 closure.

Track AG closes three gaps: the 2D closed-form constants of AF4a now reach the data-only
reconstruction, the Mandache upper bound and the Sobolev-scaling bounds (AG1, clauses 40-49);
the 3D shell cutoff suprema and the 3D resolvent bound have closed forms (AG2, clauses 50-53,
and clause 9 of the capstone in clause 54); and the CGO frame `cgoFrame ξ₀` is an explicit
algebraic construction, not a choice from an existence proof (AG3, clauses 55-59). What remains
open, from Track AF:

* clauses 2-3 (AF1a) hold in the face-weighted space `L²(B_Ξ, w_i dξ)`, not in the Lebesgue
  space `L²(B_Ξ)`, which the upstream bounds on `K_i` do not control; `dataReconL2` still
  selects its `h`-solution by choice;
* clauses 4-7 and 10-11 (AF1b, AF2, AF3b): the grid size `n₀` comes from uniform continuity and
  depends on `η`, and "all small `δ`" is not explicit, so there is no rate in `n` or in `δ`; the
  `H^α` bound is a hypothesis; "choice-free" means no data-dependent selection: since AG3 the
  CGO frame `cgoFrame ξ₀` is explicit, but the definitions still reach a choice operator
  through Mathlib's foundations;
* clauses 8-9 (AF3a): the fit is an exhaustive search over an explicit net, not a practical
  solver, and `capContinueRate` is a very slow Hölder-type rate with exponent `κ₁κ₂`;
* clauses 12-16 (AF4a): the closed forms are upper bounds for the named constants of #854 and
  #861, with no claim of sharpness; the exponent stays `1/22`;
* clauses 17-19 (AF4b): the class needs strict interior support `ρ₀ < ρ`; the bound uses the
  named constants `explicitStabilityConst2D`, `arcStabilityConst2D` at `(2L, 2M)` (clauses 40-43
  compose it with the AF4a closed forms); the first-fit search over the enumerated family is not
  claimed to be efficient;
* clauses 22-24 (AF5b): the class is a `Cᵐ` ball, not an `H^α` ball; the exponent `-7m/3` is not
  sharp; `bumpConst m` is not explicit;
* clauses 25-29 (AF5c): the covering uses Taylor (monomial) modes, entropy exponent `5`; the
  exponents do not match (lower `-5/2` against upper `-1/44` for the `L²` norm, that is `-5`
  against `-1/22` for its square), so only the logarithmic type is shown optimal;
* clauses 30-32 (AF6): the data-only map is the choice-based #849 map run at the inflated mass
  `M_Λ ≥ M`, and `ω_Λ` is not optimal; the radius of the ball in clause 31 is explicit in
  `Λ₀ = ‖(1 - V_k η₀)⁻¹‖`, but `Λ₀` has no explicit bound at an active non-resonant `(k, η₀)`,
  and the upstream frequency neighbourhood is only qualitative; the damped bound blows up as
  `γ → 0⁺`;
* clauses 33-39 (AF7): the 2D `L²` exponent is the fixed Bukhgeim exponent `1/22` (`1/44` for
  the norm) for every `α`; only the `Ḣ^s` exponents scale with `α`; the 3D limited-aperture
  `Ḣ^s` form is not stated.

From Track AG:

* clauses 40-49 (AG1): only the constants and noise levels change, with no claim of sharpness;
  every exponent stays as upstream (`1/22` for `∫ |η₁ - η₂|²`, `1/44` for the `L²` norm, the
  fixed Bukhgeim exponent of AF7). `recon2D` and `recon2DArcs` are unchanged: they still need
  `ρ₀ < ρ`, their candidates lie in the class at `(2L, 2M)`, and their grid width still
  contains the forward constant `fwdConst` (a lintegral), which fixes the net but enters neither
  the rate nor the noise level. The Mandache lower-bound constants `mandacheConst2D`,
  `mandacheC₄`, `mandacheNoise2D` are not made elementary, the exponent gap of AF5c stays, and
  the lower-bound pair of clause 45 is the full-aperture pair, not an arc-specific one. The
  Sobolev bounds keep the interpolation term `(2 S_H)²`;
* clauses 50-54 (AG2): the closed forms are upper bounds, with no claim of sharpness. In clause
  54 only the resolvent constant `Λ` of clause 9 is elementary; its clauses 1-8 are unchanged
  and keep the existential thresholds and constants (`∃ δ₀ C_opt`, the `δ₀` of
  `NoisyPlaneWaveStabilityRatePassive`) and the noisy dual Runge modulus
  `noisyDualRungeModulus`, which still contains the infimum `dualRungeModulus`, the source-mass
  constant `sourceMassConst` and the CGO shell integral `cgoShellMass`;
* clauses 55-59 (AG3) remove the choice from the frame only; they give no rate in `n` or `δ`
  for clauses 4-7 and 10-11;
* clauses 60-83 (AG5, #899 and AG6, #900) close the remaining non-elementary constant gaps across
  both 2D and 3D: every stability threshold, cap continuation rate, Sobolev noise level, 2D
  forward Lipschitz constant and grid step, 2D Mandache lower/upper constant, 3D polynomial `Cᵐ`
  bump constant and 3D Mandache lower bound/threshold is now a 100% elementary closed form (no
  `sSup`, `⨆`, `⨅`, `∫`, `ContDiffBump`, `Nat.ceil`, `Nat.factorial`, `volume`, or existential
  `bumpConst`). Honest caveats that remain open:
  * Mandache upper and lower log exponents still do not match (in 2D, `-5` vs `-1/22` on the
    squared `L²` norm; in 3D, `-7m/3` is not sharp);
  * the 3D Mandache packing ball is `Cᵐ` (`smoothClass`), not `H^α`;
  * `recon2D`/`elemRecon2D` grid search (`Nat.find`), `dataReconL2`, `noisyCapRecon` and the
    choice-free `n₀(η)` remain non-computable (no explicit rate in `n`);
  * the active non-resonant resolvent norm `Λ₀ = ‖(1 - V_k η₀)⁻¹‖` has no explicit bound;
  * `capOmega` in clause 70 still depends on the domain `X` via `sqrtVol X` and `physTotalBound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
  (physical_diffraction_tomography_master_closure_v4)

/-- **TRUE CLOSURE OF PHYSICAL DIFFRACTION TOMOGRAPHY.** Same configuration and hypotheses as
`physical_diffraction_tomography_master_closure_v4`. Clause 1 is the whole version-4 closure;
clauses 2-39 are the headline results of Track AF: weighted-`L²` admissibility (AF1a, #879),
the choice-free Tikhonov solver (AF1b, #883), spatial `L²(ℝ³)` inversion (AF2, #885), cap
continuation (AF3a, #884), limited-aperture reconstruction (AF3b, #886), elementary 2D
constants (AF4a, #874), 2D data-only reconstruction (AF4b, #873), abstract, 3D and 2D Mandache
optimality (AF5a-c, #870, #875, #876), active non-resonant media (AF6, #877) and
Sobolev-scaling exponents (AF7, #881). Clauses 40-59 are the headline results of Track AG:
elementary 2D constants in the reconstruction, Mandache and Sobolev bounds (AG1, #892),
elementary 3D cutoff and resolvent bounds (AG2, #894) and the explicit CGO frame (AG3, #893).
Clauses 60-71 wire elementary 3D constants downstream (AG5, #899), and clauses 72-83 supply the
elementary 2D forward/Mandache constants and zero-existential 3D Mandache bounds (AG6, #900).
Each clause is the statement of the landed result it cites, specialised to this
configuration. -/
theorem physical_diffraction_tomography_true_closure
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    -- 1. The version-4 grand master closure, all its clauses (#865)
    type_of% (physical_diffraction_tomography_master_closure_v4
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2) ∧
    -- 2. AF1a: face-weighted L² admissible reconstruction within ω(δ) (#879)
    type_of%
      (@NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 3. AF1a: the weighted-L² reconstruction error tends to 0 (#879)
    type_of%
      (@NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 4. AF1b: choice-free grid Tikhonov solver, fixed δ (#883)
    type_of%
      (@NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 5. AF1b: choice-free grid Tikhonov solver, convergence (#883)
    type_of%
      (@NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 6. AF2: choice-free spatial L²(ℝ³) inversion, integral form (#885)
    type_of%
      (@SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub
        k hk X3 hX3 R3_rad hR3 hX3sub) ∧
    -- 7. AF2: choice-free spatial L²(ℝ³) inversion, eLpNorm form (#885)
    type_of%
      (@SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub
        k hk X3 hX3 R3_rad hR3 hX3sub) ∧
    -- 8. AF3a: the choice-free continuation reads only the cap samples (#884)
    type_of% (@ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr k R3_rad) ∧
    -- 9. AF3a: cap continuation capstone (#884)
    type_of%
      (@ChoiceFreeCapContinuation3D.capContinue_capstone X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 10. AF3b: the spatial cap reconstruction reads the data only on the caps (#886)
    (∀ (a M : ℝ), type_of%
      (@ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr
        k a R3_rad hR3 M X3)) ∧
    -- 11. AF3b: choice-free limited-aperture capstone (#886)
    type_of%
      (@ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 12. AF4a: elementary 2D resolvent bound (#874)
    type_of% (@ElementaryConstants2D.norm_lsResolvent2D_le_elem k2 hk2) ∧
    -- 13. AF4a: elementary bound on the cutoff gradient supremum (#874)
    type_of% @NoisyDualRungeDisc2D.shellM₁2D_le_elem ∧
    -- 14. AF4a: elementary bound on the cutoff Laplacian supremum (#874)
    type_of% @NoisyDualRungeDisc2D.shellM₂2D_le_elem ∧
    -- 15. AF4a: 2D full-aperture log stability, elementary constants (#874)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary k2 ρ hk2)) ∧
    -- 16. AF4a: 2D open-arc log stability, elementary constants (#874)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary k2 ρ hk2)) ∧
    -- 17. AF4b: 2D data-only noisy reconstruction, full aperture (#873)
    (∀ {ρ : ℝ}, type_of%
      (@NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le k2 ρ hk2)) ∧
    -- 18. AF4b: 2D data-only noisy reconstruction, two open arcs (#873)
    (∀ {ρ : ℝ}, type_of%
      (@NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le k2 ρ hk2)) ∧
    -- 19. AF4b: the 2D reconstruction rate tends to 0 (#873)
    type_of% @NoisyDataReconstruction2D.tendsto_reconRate ∧
    -- 20. AF5a: abstract Mandache log minimax lower bound (#870)
    type_of% @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound.{u, v} ∧
    -- 21. AF5a: abstract Mandache, no Hölder rate for any reconstruction map (#870)
    type_of%
      @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate.{u, v} ∧
    -- 22. AF5b: 3D nonlinear Mandache log lower bound (#875)
    type_of%
      (@NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 23. AF5b: 3D nonlinear, no Hölder stability from any direction sets (#875)
    type_of%
      (@NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 24. AF5b: 3D nonlinear, no Hölder reconstruction map (#875)
    type_of%
      (@NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 25. AF5c: 2D nonlinear Mandache log lower bound, full aperture (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_log_lower_bound k2 ρ hk2)) ∧
    -- 26. AF5c: 2D nonlinear, no Hölder stability, full aperture (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_no_holder k2 ρ hk2)) ∧
    -- 27. AF5c: 2D nonlinear Mandache log lower bound, open arcs (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound k2 ρ hk2)) ∧
    -- 28. AF5c: 2D nonlinear, no Hölder stability, open arcs (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder k2 ρ hk2)) ∧
    -- 29. AF5c: 2D logarithmic stability is optimal in type (#876)
    (∀ {ρ : ℝ}, type_of%
      (@MandacheNonlinearOptimality2D.logType_sharp2D k2 ρ hk2)) ∧
    -- 30. AF6: active data-only reconstruction at every non-resonant k > 0 (#877)
    type_of%
      (@ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 31. AF6: uniform on the L^∞-ball around a non-resonant contrast (#877)
    type_of%
      (@ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 32. AF6: strictly damped media, closed-form resolvent bound (#877)
    type_of%
      (@ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 33. AF7: 2D Ḣ^s stability, full aperture (#881)
    (∀ {ρ : ℝ} {L M : NNReal} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}, type_of%
      (@SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D
        ρ L M α S_H η₁ η₂ k2 hk2)) ∧
    -- 34. AF7: 2D Ḣ^s stability, two open arcs (#881)
    (∀ {ρ : ℝ} {L M : NNReal} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}, type_of%
      (@SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D
        ρ L M α S_H η₁ η₂ k2 hk2)) ∧
    -- 35. AF7: 3D Ḣ^s stability, full aperture (#881)
    type_of%
      (@SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 36. AF7: 2D log-type L² bound, full aperture (#881)
    (∀ {ρ : ℝ}, type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D ρ k2 hk2)) ∧
    -- 37. AF7: 2D log-type L² bound, two open arcs (#881)
    (∀ {ρ : ℝ}, type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D ρ k2 hk2)) ∧
    -- 38. AF7: 3D log-type L² bound, full aperture (#881)
    type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 39. AF7: 3D log-type L² bound, two open caps (#881)
    type_of%
      (@SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 40. AG1: 2D data-only reconstruction, full aperture, elementary constants (#892)
    (∀ {ρ ρ₀ : ℝ}, type_of%
      (@ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary k2 ρ ρ₀ hk2)) ∧
    -- 41. AG1: 2D data-only reconstruction, two open arcs, elementary constants (#892)
    (∀ {ρ ρ₀ : ℝ}, type_of%
      (@ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary k2 ρ ρ₀ hk2)) ∧
    -- 42. AG1: the full-aperture reconstruction error in L²(D_ρ), elementary constants (#892)
    (∀ {ρ ρ₀ : ℝ}, type_of%
      (@ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary k2 ρ ρ₀ hk2)) ∧
    -- 43. AG1: the open-arc reconstruction error in L²(D_ρ), elementary constants (#892)
    (∀ {ρ ρ₀ : ℝ}, type_of%
      (@ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary k2 ρ ρ₀ hk2)) ∧
    -- 44. AG1: 2D log stability is optimal in type, elementary upper constants (#892)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryWiring2D.logType_sharp2D_elementary k2 ρ hk2)) ∧
    -- 45. AG1: the same from two open arcs (#892)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryWiring2D.logType_sharp2D_arcs_elementary k2 ρ hk2)) ∧
    -- 46. AG1: 2D Ḣ^s stability, full aperture, elementary constants (#892)
    (∀ {ρ : ℝ} {L M : NNReal} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}, type_of%
      (@ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary
        k2 ρ L M α S_H η₁ η₂ hk2)) ∧
    -- 47. AG1: 2D Ḣ^s stability, two open arcs, elementary constants (#892)
    (∀ {ρ : ℝ} {L M : NNReal} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}, type_of%
      (@ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary
        k2 ρ L M α S_H η₁ η₂ hk2)) ∧
    -- 48. AG1: 2D log-type L² bound, full aperture, elementary constants (#892)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary k2 ρ hk2)) ∧
    -- 49. AG1: 2D log-type L² bound, two open arcs, elementary constants (#892)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary k2 ρ hk2)) ∧
    -- 50. AG2: elementary bound on the 3D cutoff gradient supremum (#894)
    (∀ {d : ℝ}, type_of% (@NoisyDualRunge3D.shellM₁_le_elem R3_rad d hR3)) ∧
    -- 51. AG2: elementary bound on the 3D cutoff Laplacian supremum (#894)
    (∀ {d : ℝ}, type_of% (@NoisyDualRunge3D.shellM₂_le_elem R3_rad d hR3)) ∧
    -- 52. AG2: the explicit 3D resolvent bound is at most its elementary closed form (#894)
    (∀ {M : ℝ}, type_of%
      (@ElementaryConstants3D.explicitResolventBound_le_elem k R3_rad M hk hR3)) ∧
    -- 53. AG2: elementary 3D resolvent bound for passive contrasts (#894)
    type_of%
      (@ElementaryConstants3D.norm_lsResolvent_le_elem_3D X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 54. AG2: the explicit 3D capstone with an elementary resolvent bound (#894)
    type_of%
      (@ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 55. AG3: the CGO frame at ξ = 0 is the standard basis (#893)
    type_of% @FaddeevCGOInversion3D.cgoFrame_zero ∧
    -- 56. AG3: the CGO frame at ξ ≠ 0 is the explicit algebraic frame (#893)
    type_of% @FaddeevCGOInversion3D.cgoFrame_of_ne_zero ∧
    -- 57. AG3: the first frame vector is aligned with ξ (#893)
    type_of% @FaddeevCGOInversion3D.cgoFrame_inner_zero ∧
    -- 58. AG3: the second frame vector is orthogonal to ξ (#893)
    type_of% @FaddeevCGOInversion3D.cgoFrame_inner_one ∧
    -- 59. AG3: the third frame vector is orthogonal to ξ (#893)
    type_of% @FaddeevCGOInversion3D.cgoFrame_inner_two ∧
    -- 60. AG5: elementary 3D full-aperture noise threshold ≤ explicitNoiseThreshold (#899)
    (∀ {M α γ : ℝ}, type_of%
      (@ElementaryWiring3D.elemNoiseThreshold3D_le_explicit k R3_rad L3 M α γ hk hR3 hRL3)) ∧
    -- 61. AG5: 3D full-aperture noisy log stability below elemNoiseThreshold3D (#899)
    type_of%
      (@ElementaryWiring3D.norm_sub_le_rate_of_noisy_farField_elemThreshold
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 62. AG5: 3D limited-aperture cap continuation with elemCapRate3D (#899)
    type_of%
      (@ElementaryWiring3D.norm_farFieldData_sub_le_elemCapRate X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 63. AG5: 3D limited-aperture log stability below elemCapNoiseThreshold3D (#899)
    type_of%
      (@ElementaryWiring3D.norm_sub_le_rate_of_caps_elem
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 64. AG5: 3D full-aperture Ḣ^s stability, elementary noise level (#899)
    type_of%
      (@ElementaryWiring3D.integral_weighted_fourier_sub_le_full3D_elementary
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 65. AG5: 3D limited-aperture Ḣ^s stability, elementary noise level & constant (#899)
    type_of%
      (@ElementaryWiring3D.integral_weighted_fourier_sub_le_caps3D_elementary
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 66. AG5: 3D full-aperture SobolevLogStabilityBound, elementary noise level (#899)
    type_of%
      (@ElementaryWiring3D.sobolevLogStabilityBound_full3D_elementary
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 67. AG5: 3D limited-aperture SobolevLogStabilityBound, elementary constants (#899)
    type_of%
      (@ElementaryWiring3D.sobolevLogStabilityBound_caps3D_elementary
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 68. AG5: choice-free 3D cap continuation, elementary error rate (#899)
    type_of%
      (@ElementaryWiring3D.norm_capContinueChoiceFree_sub_le_elementary
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 69. AG5: elemCapContinueRate3D → 0 as δ → 0⁺ (#899)
    type_of% (@ElementaryWiring3D.tendsto_elemCapContinueRate3D k R3_rad) ∧
    -- 70. AG5: 3D data-only limited-aperture recon below elemCapDataThreshold3D (#899)
    type_of%
      (@ElementaryWiring3D.norm_noisyCapRecon_sub_fourier_le_elemThreshold
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 71. AG5: 10-clause 3D closed-form diffraction tomography capstone (#899)
    type_of%
      (@ElementaryWiring3D.physical_diffraction_tomography_3D_closed_form
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 72. AG6: elementary 2D forward Lipschitz constant dominates fwdConst (#900)
    type_of% (@ElementaryMandacheAndRecon.fwdConst_le_elem k2 hk2) ∧
    -- 73. AG6: 2D forward Lipschitz bound with elemFwdConst2D (#900)
    type_of% (@ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd k2 hk2) ∧
    -- 74. AG6: 2D full-aperture data-only recon, elementary grid step & rate (#900)
    (∀ {ρ ρ₀ : ℝ}, type_of%
      (@ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le k2 ρ ρ₀ hk2)) ∧
    -- 75. AG6: 2D open-arc data-only recon, elementary grid step & rate (#900)
    (∀ {ρ ρ₀ : ℝ}, type_of%
      (@ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le k2 ρ ρ₀ hk2)) ∧
    -- 76. AG6: 2D full-aperture nonlinear Mandache lower bound, elementary constants (#900)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary k2 ρ hk2)) ∧
    -- 77. AG6: 2D open-arc nonlinear Mandache lower bound, elementary constants (#900)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary k2 ρ hk2)) ∧
    -- 78. AG6: two-sided 2D log-type sharpness, full aperture, elementary (#900)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryMandacheAndRecon.logType_sharp2D_full_elementary k2 ρ hk2)) ∧
    -- 79. AG6: two-sided 2D log-type sharpness, two open arcs, elementary (#900)
    (∀ {ρ : ℝ}, type_of%
      (@ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary k2 ρ hk2)) ∧
    -- 80. AG6: explicit 3D radial polynomial Cᵐ bump derivative bound (#900)
    type_of% @ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le ∧
    -- 81. AG6: 3D nonlinear Mandache log lower bound, zero existential constants (#900)
    type_of%
      (@ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 82. AG6: 3D nonlinear no-Hölder from any directions, zero existential constants (#900)
    type_of%
      (@ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 83. AG6: 3D nonlinear no-Hölder reconstruction, zero existential constants (#900)
    type_of%
      (@ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form
        X3 k hk hX3 R3_rad hR3 hX3sub) :=
  ⟨physical_diffraction_tomography_master_closure_v4
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    @NoisyReconstructionL2Admissible3D.norm_dataReconL2_sub_fourier_le_omega
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NoisyReconstructionL2Admissible3D.tendsto_dataReconL2_sub_fourier
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NoisyReconstructionChoiceFree3D.exists_norm_dataReconChoiceFree_sub_fourier_le
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @NoisyReconstructionChoiceFree3D.tendsto_dataReconChoiceFree_sub_fourier
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @SpatialL2ContrastInversion3D.tendsto_spatialReconChoiceFree_sub
      k hk X3 hX3 R3_rad hR3 hX3sub,
    @SpatialL2ContrastInversion3D.tendsto_eLpNorm_spatialReconChoiceFree_sub
      k hk X3 hX3 R3_rad hR3 hX3sub,
    @ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr k R3_rad,
    @ChoiceFreeCapContinuation3D.capContinue_capstone X3 k hk hX3 R3_rad hR3 hX3sub,
    fun a M =>
      @ChoiceFreeLimitedApertureRecon3D.capSpatialReconChoiceFree_congr
        k a R3_rad hR3 M X3,
    @ChoiceFreeLimitedApertureRecon3D.choiceFree_limitedAperture_capstone
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @ElementaryConstants2D.norm_lsResolvent2D_le_elem k2 hk2,
    @NoisyDualRungeDisc2D.shellM₁2D_le_elem,
    @NoisyDualRungeDisc2D.shellM₂2D_le_elem,
    fun {ρ} =>
      @ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary k2 ρ hk2,
    fun {ρ} =>
      @ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary k2 ρ hk2,
    fun {ρ} => @NoisyDataReconstruction2D.integral_norm_sq_recon2D_sub_le k2 ρ hk2,
    fun {ρ} => @NoisyDataReconstruction2D.integral_norm_sq_recon2DArcs_sub_le k2 ρ hk2,
    @NoisyDataReconstruction2D.tendsto_reconRate,
    @MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound.{u, v},
    @MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate.{u, v},
    @NonlinearMandacheOptimality3D.nonlinear_mandache_log_lower_bound_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NonlinearMandacheOptimality3D.nonlinear_no_holder_from_directions_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NonlinearMandacheOptimality3D.nonlinear_no_holder_reconstruction_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_log_lower_bound k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_no_holder k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_arcs_log_lower_bound k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.mandache2D_arcs_no_holder k2 ρ hk2,
    fun {ρ} => @MandacheNonlinearOptimality2D.logType_sharp2D k2 ρ hk2,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D
      X3 k hk hX3 R3_rad hR3 hX3sub,
    fun {ρ L M α S_H η₁ η₂} =>
      @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D
        ρ L M α S_H η₁ η₂ k2 hk2,
    fun {ρ L M α S_H η₁ η₂} =>
      @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D
        ρ L M α S_H η₁ η₂ k2 hk2,
    @SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    fun {ρ} => @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D ρ k2 hk2,
    fun {ρ} => @SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D ρ k2 hk2,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    fun {ρ ρ₀} =>
      @ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary k2 ρ ρ₀ hk2,
    fun {ρ ρ₀} =>
      @ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary k2 ρ ρ₀ hk2,
    fun {ρ ρ₀} =>
      @ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary k2 ρ ρ₀ hk2,
    fun {ρ ρ₀} =>
      @ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary k2 ρ ρ₀ hk2,
    fun {ρ} => @ElementaryWiring2D.logType_sharp2D_elementary k2 ρ hk2,
    fun {ρ} => @ElementaryWiring2D.logType_sharp2D_arcs_elementary k2 ρ hk2,
    fun {ρ L M α S_H η₁ η₂} =>
      @ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary
        k2 ρ L M α S_H η₁ η₂ hk2,
    fun {ρ L M α S_H η₁ η₂} =>
      @ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary
        k2 ρ L M α S_H η₁ η₂ hk2,
    fun {ρ} => @ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary k2 ρ hk2,
    fun {ρ} => @ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary k2 ρ hk2,
    fun {d} => @NoisyDualRunge3D.shellM₁_le_elem R3_rad d hR3,
    fun {d} => @NoisyDualRunge3D.shellM₂_le_elem R3_rad d hR3,
    fun {M} => @ElementaryConstants3D.explicitResolventBound_le_elem k R3_rad M hk hR3,
    @ElementaryConstants3D.norm_lsResolvent_le_elem_3D X3 k hk hX3 R3_rad hR3 hX3sub,
    @ElementaryConstants3D.physical_diffraction_tomography_3D_rate_elementary
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @FaddeevCGOInversion3D.cgoFrame_zero,
    @FaddeevCGOInversion3D.cgoFrame_of_ne_zero,
    @FaddeevCGOInversion3D.cgoFrame_inner_zero,
    @FaddeevCGOInversion3D.cgoFrame_inner_one,
    @FaddeevCGOInversion3D.cgoFrame_inner_two,
    fun {M α γ} =>
      @ElementaryWiring3D.elemNoiseThreshold3D_le_explicit k R3_rad L3 M α γ hk hR3 hRL3,
    @ElementaryWiring3D.norm_sub_le_rate_of_noisy_farField_elemThreshold
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryWiring3D.norm_farFieldData_sub_le_elemCapRate X3 k hk hX3 R3_rad hR3 hX3sub,
    @ElementaryWiring3D.norm_sub_le_rate_of_caps_elem X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryWiring3D.integral_weighted_fourier_sub_le_full3D_elementary
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryWiring3D.integral_weighted_fourier_sub_le_caps3D_elementary
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryWiring3D.sobolevLogStabilityBound_full3D_elementary
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryWiring3D.sobolevLogStabilityBound_caps3D_elementary
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryWiring3D.norm_capContinueChoiceFree_sub_le_elementary X3 k hk hX3 R3_rad hR3 hX3sub,
    @ElementaryWiring3D.tendsto_elemCapContinueRate3D k R3_rad,
    @ElementaryWiring3D.norm_noisyCapRecon_sub_fourier_le_elemThreshold
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ElementaryWiring3D.physical_diffraction_tomography_3D_closed_form
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3,
    @ElementaryMandacheAndRecon.fwdConst_le_elem k2 hk2,
    @ElementaryMandacheAndRecon.norm_ffData_sub_le_elemFwd k2 hk2,
    fun {ρ ρ₀} => @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2D_sub_le k2 ρ ρ₀ hk2,
    fun {ρ ρ₀} =>
      @ElementaryMandacheAndRecon.integral_norm_sq_elemRecon2DArcs_sub_le k2 ρ ρ₀ hk2,
    fun {ρ} => @ElementaryMandacheAndRecon.mandache2D_log_lower_bound_elementary k2 ρ hk2,
    fun {ρ} => @ElementaryMandacheAndRecon.mandache2D_arcs_log_lower_bound_elementary k2 ρ hk2,
    fun {ρ} => @ElementaryMandacheAndRecon.logType_sharp2D_full_elementary k2 ρ hk2,
    fun {ρ} => @ElementaryMandacheAndRecon.logType_sharp2D_arcs_full_elementary k2 ρ hk2,
    @ElementaryMandacheAndRecon.norm_iteratedFDeriv_elemPolyBump3D_le,
    @ElementaryMandacheAndRecon.nonlinear_mandache_log_lower_bound_3D_closed_form
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ElementaryMandacheAndRecon.nonlinear_no_holder_from_directions_3D_closed_form
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @ElementaryMandacheAndRecon.nonlinear_no_holder_reconstruction_3D_closed_form
      X3 k hk hX3 R3_rad hR3 hX3sub⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
