/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV2
public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
public import MathlibExt.Analysis.Scattering.LimitedApertureStability3D

/-!
# Grand master closure of physical diffraction tomography, version 3

`PhysicalDiffractionTomographyMasterClosureV2` (#831) joined the physical diffraction tomography
results on `main` into one capstone with 29 clauses. Three lines have landed since; this module
folds them in. It is pure assembly, built the same way: every clause is
`type_of% (theorem applied to the shared configuration)`, so it cannot drift from the theorem it
cites, and the proof is the list of those theorems.

The shared configuration and the hypotheses are exactly those of the version-2 closure
(`physical_diffraction_tomography_master_closure_v2`).

## Clauses

1. The whole version-2 closure (its 29 clauses), as `type_of%` of
   `physical_diffraction_tomography_master_closure_v2` applied to the shared configuration.

Explicit 2D noisy stability (#854, `NoisyPlaneWaveExplicitConstant2D`, at the 2D wavenumber
`k2` of the configuration):

2. `integral_norm_sq_sub_le_log_rate_explicit_const`: for passive Lipschitz contrasts supported
   in the disc of radius `ρ`, far fields within `δ` on `S¹ × S¹` with
   `0 < δ ≤ explicitNoiseLevel2D` give
   `∫ ‖η₁ - η₂‖² ≤ explicitStabilityConst2D · (log 1/δ)^{-1/22}`. The constant `C` and the noise
   level `δ₀` are named definitions (through the explicit resolvent bound `Λ`); no existential.

Noisy data-only reconstruction in 3D (#849, `NoisyReconstructionChoice3D`):

3. `norm_dataRecon_sub_fourier_le_omega`: for a passive `η ∈ L^∞(X)` with `‖η‖ ≤ M` and any
   measurable `A` within `δ` of its far field on `S² × S²`, the data-only map `dataRecon` with
   the parameter choice `s = t(δ)`, `Ξ = t(δ)²` is within `ω(δ)` of `𝓕(1_X η)(ξ₀/2π)`.
4. `tendsto_omega`: for cutoff cubes `a > 10R`, `ω(δ) → 0` as `δ → 0⁺` (on the same `X`, `R`).

Limited-aperture stability in 3D (#827, `LimitedApertureStability3D`):

5. `norm_sub_le_rate_of_caps`: far fields within `δ` on a cap of observation directions times a
   cap of incidence directions, `δ < capNoiseThreshold`, give the explicit log rate in `L²` at
   level `capRate δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}`.

## Scope

Nothing here is new mathematics and nothing is proved beyond the cited theorems. The conclusion
uses no Fourier-uncertainty norm hypothesis and no masked spectra, and it cites no deprecated
declaration (the module builds with zero warnings). What the cited theorems leave open stays
open:

* clause 2 is for passive Lipschitz contrasts; the constant still contains the derivative sups of
  the R3 shell cutoff and the norms `‖oneLp‖`, `‖lsOp2D oneLp‖`; the exponent `1/22` is not sharp;
* clauses 3-4 are for passive `L^∞` contrasts and need `a > 10R` for `ω → 0`; the rate is of order
  `(log 1/δ)^{-1/3}` up to the explicit constants and is not claimed optimal;
* clause 5 is for passive `L^∞` contrasts with an `H^α` bound; its rate inherits the doubly
  exponential `Λ(k, R, M)`;
* no noisy data-only statement from limited-aperture data and none for active contrasts is made
  (no such theorem is on `main` yet); the 2D statements are stability, not reconstruction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV2
  (physical_diffraction_tomography_master_closure_v2)

/-- **GRAND MASTER CLOSURE OF PHYSICAL DIFFRACTION TOMOGRAPHY, VERSION 3.** Same configuration
and hypotheses as `physical_diffraction_tomography_master_closure_v2`. Clause 1 is the whole
version-2 closure; clause 2 is the explicit 2D noisy log stability (#854); clauses 3-4 are the
noisy data-only reconstruction in 3D with its rate `ω(δ) → 0` (#849); clause 5 is the
limited-aperture log stability (#827). Each clause is the statement of the landed theorem it
cites, specialised to this configuration. -/
theorem physical_diffraction_tomography_master_closure_v3
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    -- 1. The version-2 master closure, all 29 clauses (#831)
    type_of% (physical_diffraction_tomography_master_closure_v2
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2) ∧
    -- 2. 2D noisy log stability with explicit C and δ₀, every disc radius ρ (#854)
    (∀ {ρ : ℝ}, type_of%
      (@NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const
        k2 ρ hk2)) ∧
    -- 3. 3D noisy data-only reconstruction within ω(δ) (#849)
    type_of%
      (@NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 4. ω(δ) → 0 as δ → 0⁺ for cutoff cubes a > 10R (#849)
    (∀ {a M : ℝ} (hM : 0 ≤ M), type_of%
      (@NoisyReconstructionChoice3D.tendsto_omega k hk a R3_rad hR3 M hM X3)) ∧
    -- 5. Limited-aperture log stability from two caps (#827)
    type_of%
      (@LimitedApertureStability3D.norm_sub_le_rate_of_caps
        X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3) :=
  ⟨physical_diffraction_tomography_master_closure_v2
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    fun {ρ} =>
      @NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const
        k2 ρ hk2,
    @NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega
      X3 k hk hX3 R3_rad hR3 hX3sub,
    fun {a M} hM => @NoisyReconstructionChoice3D.tendsto_omega k hk a R3_rad hR3 M hM X3,
    @LimitedApertureStability3D.norm_sub_le_rate_of_caps
      X3 k hk hX3 R3_rad hR3 hX3sub L3 hRL3⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3
