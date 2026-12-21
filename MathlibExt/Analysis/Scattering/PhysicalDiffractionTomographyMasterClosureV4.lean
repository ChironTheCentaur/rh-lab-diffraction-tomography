/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3
public import MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D
public import MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D
public import MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
public import MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D

/-!
# Grand master closure of physical diffraction tomography, version 4

`PhysicalDiffractionTomographyMasterClosureV3` (#859) joined the physical diffraction tomography
results on `main` into one capstone. The four rungs of Track AD have landed since (#858, #860,
#861, #863); this module folds them in. It is pure assembly, built the same way: every clause is
`type_of% (theorem applied to the shared configuration)`, so it cannot drift from the theorem it
cites, and the proof is the list of those theorems.

The shared configuration and the hypotheses are exactly those of the version-3 closure
(`physical_diffraction_tomography_master_closure_v3`).

## Clauses

1. The whole version-3 closure (which contains the version-2 closure), as `type_of%` of
   `physical_diffraction_tomography_master_closure_v3` applied to the shared configuration.

Noisy data-only reconstruction from limited-aperture caps in 3D (#858, AD2,
`NoisyDataOnlyLimitedAperture3D`):

2. `noisyCapRecon_congr`: the reconstruction `noisyCapRecon` reads the data only on the caps
   `C₁ × C₂`.
3. `norm_noisyCapRecon_sub_fourier_le`: for passive `‖η‖_∞ ≤ M` and data within `δ` of its far
   field on the caps, `|noisyCapRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ capOmega δ = ω(capRate (2δ))`.
4. `tendsto_capOmega`: `capOmega δ → 0` as `δ → 0⁺` for cutoff cubes `a > 10R`.

Noisy data-only reconstruction for active contrasts on a uniform band in 3D (#860, AD3,
`NoisyDataOnlyActiveBand3D`):

5. `norm_dataRecon_sub_fourier_le_omega_activeBand`: any sign of `Im η`, `‖η‖₂ ≤ M₂`,
   `‖η‖_∞ ≤ M`, `0 < k < activeNoisyBandRadius R M₂`: the same `ω(δ)` bound as #849.
6. `noisy_dataOnly_activeBand_3D`: that bound uniformly over the class, with `ω(δ) → 0`.

Limited aperture in 2D (#861, AD4, `LimitedAperture2DUniquenessAndStability`, at the 2D
wavenumber `k2` of the configuration, every disc radius `ρ`):

7. `limitedAperture_uniqueness2D_of_isBddc`: bounded passive contrasts with equal far fields on
   two open arcs of `S¹` are equal a.e.
8. `integral_norm_sq_sub_le_log_of_arcs`: arc closeness `δ ≤ arcNoiseLevel2D` gives
   `∫ ‖η₁ - η₂‖² ≤ arcStabilityConst2D · (log 1/δ)^{-1/22}`, all constants named.

Born branch from caps and instability in 3D (#863, AD5, `LimitedApertureBornAndInstability3D`):

9. `limitedAperture_born_and_instability_3D`: on the Born ball of a class visible through the
   Ewald ball (no passivity), uniqueness and Hölder stability from caps; and for cap data of the
   linearised far field, a Mandache log lower bound and no Hölder rate for any cap-data map.
   Its finite-volume hypothesis is discharged from `X ⊆ B̄(0, R)`.

## Scope

Nothing here is new mathematics and nothing is proved beyond the cited theorems. The conclusion
uses no Fourier-uncertainty norm hypothesis and no masked spectra, and it cites no deprecated
declaration (the module builds with zero warnings). What the cited theorems leave open stays
open:

* clauses 2-4 use choice twice (the cap fit and the `h`-equation solution), so the map is not
  constructive; the rate is `(κ₁κ₂ log 1/δ)^{-1/3}` with very small `κᵢ`, not claimed optimal;
* clauses 5-6 hold only on the band `k < (2/√5) k₀(R, M₂)`; above it no resolvent bound for active
  media is available, so active noisy reconstruction at general `k` is not closed;
* clauses 7-8 are conditional stability (both data exact far fields of the class), `1/22` is not
  sharp, and no 2D instability witness is proved;
* in clause 9 the Hölder half and the lower bounds are for different a-priori classes, and the
  lower bounds are for the linearised (Born) cap data, not the nonlinear physical data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV3
  (physical_diffraction_tomography_master_closure_v3)

/-- **GRAND MASTER CLOSURE OF PHYSICAL DIFFRACTION TOMOGRAPHY, VERSION 4.** Same configuration
and hypotheses as `physical_diffraction_tomography_master_closure_v3`. Clause 1 is the whole
version-3 closure; clauses 2-4 are noisy data-only reconstruction from caps (#858); clauses 5-6
are noisy data-only reconstruction for active contrasts on a uniform band (#860); clauses 7-8 are
2D limited-aperture uniqueness and log stability (#861); clause 9 is the Born branch from caps
with the cap-data instability witnesses (#863). Each clause is the statement of the
landed theorem it cites, specialised to this configuration. -/
theorem physical_diffraction_tomography_master_closure_v4
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    -- 1. The version-3 grand master closure, all its clauses (#859)
    type_of% (physical_diffraction_tomography_master_closure_v3
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2) ∧
    -- 2. The noisy cap reconstruction reads the data only on the caps (#858)
    (∀ (a : ℝ), type_of%
      (@NoisyDataOnlyLimitedAperture3D.noisyCapRecon_congr
        X3 k a hX3 R3_rad hR3 hX3sub)) ∧
    -- 3. Noisy data-only reconstruction from caps within capOmega δ (#858)
    type_of%
      (@NoisyDataOnlyLimitedAperture3D.norm_noisyCapRecon_sub_fourier_le
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 4. capOmega δ → 0 as δ → 0⁺ for cutoff cubes a > 10R (#858)
    (∀ {a M : ℝ} (hM : 0 < M), type_of%
      (@NoisyDataOnlyLimitedAperture3D.tendsto_capOmega k hk a R3_rad hR3 M hM X3)) ∧
    -- 5. Active contrasts on the uniform band: data-only map within ω(δ) (#860)
    type_of%
      (@NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_activeBand
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 6. Active band capstone: uniform bound and ω(δ) → 0 (#860)
    type_of%
      (@NoisyDataOnlyActiveBand3D.noisy_dataOnly_activeBand_3D
        X3 R3_rad k hk hX3 hR3 hX3sub) ∧
    -- 7. 2D limited aperture: uniqueness from two open arcs, bounded passive contrasts (#861)
    (∀ {ρ : ℝ}, type_of%
      (@LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc
        k2 ρ hk2)) ∧
    -- 8. 2D limited aperture: log stability from two open arcs, explicit constants (#861)
    (∀ {ρ : ℝ}, type_of%
      (@LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs
        k2 ρ hk2)) ∧
    -- 9. Born branch from caps (no passivity) + cap-data instability witnesses (#863)
    type_of%
      (@LimitedApertureBornAndInstability3D.limitedAperture_born_and_instability_3D
        X3 k hk.ne' hX3 ((measure_mono hX3sub).trans_lt measure_closedBall_lt_top).ne
        R3_rad hR3 hX3sub) :=
  ⟨physical_diffraction_tomography_master_closure_v3
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    fun a =>
      @NoisyDataOnlyLimitedAperture3D.noisyCapRecon_congr
        X3 k a hX3 R3_rad hR3 hX3sub,
    @NoisyDataOnlyLimitedAperture3D.norm_noisyCapRecon_sub_fourier_le
      X3 k hk hX3 R3_rad hR3 hX3sub,
    fun {a M} hM =>
      @NoisyDataOnlyLimitedAperture3D.tendsto_capOmega k hk a R3_rad hR3 M hM X3,
    @NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_activeBand
      X3 R3_rad k hk hX3 hR3 hX3sub,
    @NoisyDataOnlyActiveBand3D.noisy_dataOnly_activeBand_3D
      X3 R3_rad k hk hX3 hR3 hX3sub,
    fun {ρ} =>
      @LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc
        k2 ρ hk2,
    fun {ρ} =>
      @LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs
        k2 ρ hk2,
    @LimitedApertureBornAndInstability3D.limitedAperture_born_and_instability_3D
      X3 k hk.ne' hX3 ((measure_mono hX3sub).trans_lt measure_closedBall_lt_top).ne
      R3_rad hR3 hX3sub⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV4
