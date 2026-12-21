/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D
public import MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
public import MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D
public import MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
public import MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D

/-!
# Master closure of physical diffraction tomography, version 2

`PhysicalDiffractionTomographyMasterClosure3D2D` (#817) joined the physical diffraction
tomography results then on `main` into one non-deprecated capstone. Four results have landed
since; this module folds them in. It is pure assembly, built the same way: every clause is
`type_of% (theorem applied to the shared configuration)`, so it cannot drift from the theorem it
cites, and the proof is the list of those theorems.

The shared configuration and the hypotheses are exactly those of the version-1 closure
(`physical_diffraction_tomography_master_closure_3D_2D`).

## Clauses

1, 3-16: the clauses of the version-1 closure, citing the same theorems.

2. `physical_diffraction_tomography_3D_rate_threshold` (#814) in place of
   `physical_diffraction_tomography_3D_rate_explicit`: clauses 1-9 of that theorem are the old
   clause 2 verbatim, and its clause 10 adds that the noisy log rate holds for every
   `0 < δ < explicitNoiseThreshold k R L M α γ`, a closed form (the threshold `δ₀` was existential
   in version 1).

Data-only reconstruction without passivity (#818, `NovikovDataOnlyActiveAndL23D`):

17. `physical_diffraction_tomography_dataOnly_active_3D`: any `η ∈ L^∞(X)` at a non-resonant
   `k > 0`: Fourier limit, rate and exact value of the data-only map on its own far field.
18. `physical_diffraction_tomography_dataOnly_active_sphere_3D`: the same for any `A` equal to that
   far field on `S² × S²`.
19. `physical_diffraction_tomography_dataOnly_generic_3D`: exact for every `k > 0` off a countable
   closed set, finite in every window, depending on `η`.
20. - 21. `physical_diffraction_tomography_dataOnly_uniformBand_3D` and `..._LInf_3D`: one threshold
   and one rate uniformly over the class on the low band `0 < k < k₀(R, M)`.
22. - 24. `physical_diffraction_tomography_dataOnly_L2_3D`, `..._L2_generic_3D`,
   `..._L2_uniformBand_3D`: the same three for `L²` contrasts with an essential bound `B`.

Limited aperture (#812):

25. `limitedAperture_dataOnly_reconstruction_3D`: for passive `η ∈ L^∞(X)`, the map
   `capReconstruction` reads `A` only on a cap of observation directions times a cap of incidence
   directions, extends it to `S² × S²` exactly, and returns `𝓕(1_X η)(ξ₀/2π)`.

Noisy pairings and face tails (#811, `NoisyFacePairBounds3D`, rung NS-2 of the noisy data-only
line):

26. `norm_noisyPair_uniformCut_sub_cwPair_le`: at one cut `N_S(δ)`, every complex-wave pairing
   read off data within `δ` of the far field is within an explicit bound of the true pairing,
   uniformly over directions of size `≤ S`.
27. `tendsto_uniformPairBound`: that bound tends to `0` as `δ → 0⁺`.
28. `norm_faceIntegral_tail_le`: the face integrals of the `h`-equation beyond radius `Ξ` are
   bounded by `C e^{-πdΞ/4}` times explicit constants.
29. `tendsto_faceTailBound`: that tail bound tends to `0` as `Ξ → ∞`.

## Scope

Nothing here is new mathematics and nothing is proved beyond the cited theorems. The conclusion
uses no Fourier-uncertainty norm hypothesis and no masked spectra, and it cites no deprecated
declaration (the module builds with zero warnings). What the cited theorems leave open stays
open:

* the noisy rate (clause 2) is for passive `L^∞` contrasts with an `H^α` bound; its threshold is
  explicit but not sharp (it inherits the doubly exponential `Λ(k, R, M)`);
* clauses 3, 17-25 are for exact data; the noisy data-only reconstruction is not closed: clauses
  26-29 bound the coefficients and tails of the `h`-equation, and the step from perturbed
  coefficients to a perturbed solution (NS-3 to NS-5) is not on `main`;
* clauses 22-24 need an essential bound on the `L²` contrast; genuinely unbounded `L²` contrasts
  are not covered by any data-only clause;
* clause 25 is exact Taylor continuation, which is exponentially unstable; no noisy limited-aperture
  statement is made;
* clauses 4-8 and the 2D pillar are uniqueness without a rate, and the 2D pillar is for bounded
  measurable passive contrasts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV2

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- **MASTER CLOSURE OF PHYSICAL DIFFRACTION TOMOGRAPHY, VERSION 2.** Same configuration and
hypotheses as `physical_diffraction_tomography_master_closure_3D_2D`. Clauses 1 and 3-16 are those
of version 1; clause 2 adds the explicit noise threshold (#814); clauses 17-24 are data-only
reconstruction for active and `L²` contrasts (#818); clause 25 is limited-aperture data-only
reconstruction (#812); clauses 26-29 are the uniform noisy pairings and face tails (#811). Each
clause is the statement of the landed theorem it cites, specialised to this configuration. -/
theorem physical_diffraction_tomography_master_closure_v2
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    -- 1. Physical master conclusion + 2D pillar for bounded measurable passive contrasts
    type_of% (PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded ν hν hk hX3
      hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2) ∧
    -- 2. Physical 3D capstone with explicit resolvent bound and explicit noise threshold (#814)
    type_of% (ExplicitNoisyStabilityThreshold3D.physical_diffraction_tomography_3D_rate_threshold
      hk hX3 hR3 hX3sub hRL3) ∧
    -- 3. Data-only reconstruction from far-field data on S² × S²
    type_of% (@NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_sphere_3D
      X3 R3_rad k hk hR3) ∧
    -- 4. Limited aperture: far fields on two caps determine a passive contrast
    type_of% (@LimitedApertureFarField3D.limitedAperture_uniqueness_of_passive X3 k hk hX3 R3_rad
      hR3 hX3sub) ∧
    -- 5. Any L² contrast, active allowed: uniqueness off a countable set of wavenumbers
    type_of% (@ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_generic_L2 X3 hX3
      R3_rad hR3 hX3sub) ∧
    -- 6. Resonance-free band uniform over the L² ball of radius M
    type_of% (@ForwardFieldUniformBandL23DND.exists_uniform_resonanceFree_band X3 hX3 R3_rad hR3
      hX3sub) ∧
    -- 7. Uniqueness at one wavenumber in the uniform band
    type_of% (@ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_uniform_band X3 hX3
      R3_rad hR3 hX3sub) ∧
    -- 8. Local uniformity of uniqueness above the band
    type_of% (@ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_near X3 hX3 R3_rad hR3
      hX3sub) ∧
    -- 9. Box duality for the physical total field, bounded contrasts
    type_of% (@PhysicalFieldRegularity3D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical
      X3 hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 10. Cauchy-data uniqueness for the physical total field, bounded contrasts
    type_of% (@PhysicalFieldRegularity3D.farField_cgo_eq_of_matching_box_cauchy_data_3D_physical
      X3 hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 11. Boundary stability for the physical total field, bounded contrasts
    type_of%
      (@PhysicalFieldRegularity3D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical
        X3 hX3 R3_rad hR3 hX3sub L3) ∧
    -- 12. Box duality, L² contrasts
    type_of% (@PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2
      X3 hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 13. Cauchy-data uniqueness, L² contrasts
    type_of% (@PhysicalFieldRegularityL23D.farField_cgo_eq_of_matching_box_cauchy_data_3D_L2
      X3 hX3 R3_rad hR3 hX3sub L3 hRL3) ∧
    -- 14. Boundary stability, L² contrasts
    type_of% (@PhysicalFieldRegularityL23D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2
      X3 hX3 R3_rad hR3 hX3sub L3) ∧
    -- 15. Damped non-resonance for every passive L² contrast, every damping γ > 0
    (∀ {γ : ℝ} (hγ : 0 < γ), type_of%
      (@PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive
        k γ R3_rad hk hγ X3 hX3 hR3 hX3sub)) ∧
    -- 16. No Lippmann–Schwinger resonance in Re w > 0, Im w ≥ 0, passive bounded contrasts
    (∀ η : LInfR3 X3, type_of%
      (@PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive X3 hX3 R3_rad hR3 hX3sub
        η)) ∧
    -- 17. Active bounded contrasts, non-resonant k: data-only map with rate (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_3D
        X3 R3_rad k hk hR3) ∧
    -- 18. Active bounded contrasts: any A equal to the far field on S² × S² (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_sphere_3D
        X3 R3_rad k hk hR3) ∧
    -- 19. Any bounded contrast: exact off a countable closed set of k (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_generic_3D
        X3 R3_rad hR3 hX3 hX3sub) ∧
    -- 20. Uniform over ‖η‖₂ ≤ M, ‖η‖_∞ ≤ B on the band k < k₀(R, M) (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_3D
        X3 R3_rad k hk hR3) ∧
    -- 21. Uniform over ‖η‖_∞ ≤ B on the band (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D
        X3 R3_rad k hk hR3) ∧
    -- 22. Essentially bounded L² contrasts, non-resonant k (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_3D
        X3 R3_rad k hk hR3) ∧
    -- 23. Essentially bounded L² contrasts: off a countable closed set (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_generic_3D
        X3 R3_rad hR3 hX3 hX3sub) ∧
    -- 24. Essentially bounded L² contrasts, uniform on the band (#818)
    type_of%
      (@NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_uniformBand_3D
        X3 R3_rad k hk hR3) ∧
    -- 25. Limited aperture: a map reading A only on two caps (#812)
    type_of%
      (@LimitedApertureReconstruction3D.limitedAperture_dataOnly_reconstruction_3D
        X3 R3_rad k hk hR3) ∧
    -- 26. Noisy pairings at one cut, uniform over directions of size ≤ S (#811)
    type_of%
      (@NoisyFacePairBounds3D.norm_noisyPair_uniformCut_sub_cwPair_le
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 27. The uniform pairing bound tends to 0 as δ → 0⁺ (#811)
    type_of%
      (@NoisyFacePairBounds3D.tendsto_uniformPairBound
        k hk R3_rad X3) ∧
    -- 28. Face tails of the h-equation integrals (#811)
    type_of%
      (@NoisyFacePairBounds3D.norm_faceIntegral_tail_le
        X3 k hk hX3 R3_rad hR3 hX3sub) ∧
    -- 29. The face tail bound tends to 0 as Ξ → ∞ (#811)
    type_of%
      (@NoisyFacePairBounds3D.tendsto_faceTailBound) :=
  ⟨PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded ν hν hk hX3 hR3 hX3sub
      hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    ExplicitNoisyStabilityThreshold3D.physical_diffraction_tomography_3D_rate_threshold hk hX3 hR3
      hX3sub hRL3,
    @NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_sphere_3D X3 R3_rad
      k hk hR3,
    @LimitedApertureFarField3D.limitedAperture_uniqueness_of_passive X3 k hk hX3 R3_rad hR3
      hX3sub,
    @ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_generic_L2 X3 hX3 R3_rad hR3
      hX3sub,
    @ForwardFieldUniformBandL23DND.exists_uniform_resonanceFree_band X3 hX3 R3_rad hR3 hX3sub,
    @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_uniform_band X3 hX3 R3_rad hR3
      hX3sub,
    @ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_near X3 hX3 R3_rad hR3 hX3sub,
    @PhysicalFieldRegularity3D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical X3 hX3
      R3_rad hR3 hX3sub L3 hRL3,
    @PhysicalFieldRegularity3D.farField_cgo_eq_of_matching_box_cauchy_data_3D_physical X3 hX3
      R3_rad hR3 hX3sub L3 hRL3,
    @PhysicalFieldRegularity3D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical X3
      hX3 R3_rad hR3 hX3sub L3,
    @PhysicalFieldRegularityL23D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 X3 hX3
      R3_rad hR3 hX3sub L3 hRL3,
    @PhysicalFieldRegularityL23D.farField_cgo_eq_of_matching_box_cauchy_data_3D_L2 X3 hX3 R3_rad
      hR3 hX3sub L3 hRL3,
    @PhysicalFieldRegularityL23D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2 X3 hX3
      R3_rad hR3 hX3sub L3,
    fun {_} hγ =>
      @PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive k _
        R3_rad hk hγ X3 hX3 hR3 hX3sub,
    fun η =>
      @PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive X3 hX3 R3_rad hR3 hX3sub
        η,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_3D
      X3 R3_rad k hk hR3,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_sphere_3D
      X3 R3_rad k hk hR3,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_generic_3D
      X3 R3_rad hR3 hX3 hX3sub,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_3D
      X3 R3_rad k hk hR3,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D
      X3 R3_rad k hk hR3,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_3D
      X3 R3_rad k hk hR3,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_generic_3D
      X3 R3_rad hR3 hX3 hX3sub,
    @NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_uniformBand_3D
      X3 R3_rad k hk hR3,
    @LimitedApertureReconstruction3D.limitedAperture_dataOnly_reconstruction_3D
      X3 R3_rad k hk hR3,
    @NoisyFacePairBounds3D.norm_noisyPair_uniformCut_sub_cwPair_le
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NoisyFacePairBounds3D.tendsto_uniformPairBound
      k hk R3_rad X3,
    @NoisyFacePairBounds3D.norm_faceIntegral_tail_le
      X3 k hk hX3 R3_rad hR3 hX3sub,
    @NoisyFacePairBounds3D.tendsto_faceTailBound⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosureV2
