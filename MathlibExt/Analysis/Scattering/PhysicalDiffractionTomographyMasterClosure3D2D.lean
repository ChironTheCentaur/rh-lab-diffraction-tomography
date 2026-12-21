/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem
public import MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
public import MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
public import MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
public import MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
public import MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND
public import MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D
public import MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D
public import MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND

/-!
# Master closure of physical diffraction tomography, 3D and 2D

One non-deprecated capstone that joins the physical diffraction-tomography results now on `main`.
It is pure assembly: every clause of the conclusion is the statement of a landed theorem,
written as `type_of% (theorem applied to the shared configuration)`, so the clause cannot drift
from the theorem it cites and the proof is the list of those theorems.

Shared configuration: one wavenumber `k > 0`, one bounded measurable support
`X3 ⊆ closedBall 0 R3_rad`, one box side `L3 > 2 R3_rad`, together with the parameters of
`physical_master_theorem_with_2D_bounded` (the `d ≥ 3` pillar and the 2D wavenumber `k2 > 0`).

Clauses of the conclusion, each with the theorem it cites:

1. `physical_master_theorem_with_2D_bounded`: the four-pillar physical master conclusion (Born
   branch on the physical far fields over `S² × S²`) and the 2D Helmholtz pillar for bounded
   measurable passive contrasts.
2. `physical_diffraction_tomography_3D_rate_explicit`: clauses 1-8 of the physical 3D capstone
   (forward problem, uniqueness, CGO transform, Fourier limit, Born branch, noisy stability and
   log rates) and clause 9, the explicit resolvent bound `Λ(k, R, M)` for passive media.
3. `physical_diffraction_tomography_dataOnly_sphere_3D`: every `A` equal to the far field on
   `S² × S²` reconstructs `𝓕(1_X η)(ξ₀ / 2π)` through the data-only map `dataReconstruction`.
4. `limitedAperture_uniqueness_of_passive`: far fields on a cap of observation directions times
   a cap of incidence directions determine a passive `L^∞` contrast.
5. `planeWave_farField_uniqueness_generic_L2`: any `L²` contrast, active allowed, is determined
   by its plane-wave far fields at one `k > 0` off a countable exceptional set.
6. `exists_uniform_resonanceFree_band`: a resonance-free band uniform over `‖η‖₂ ≤ M`.
7. `planeWave_farField_uniqueness_uniform_band`: uniqueness at one `k` in that band.
8. `planeWave_farField_uniqueness_near`: uniqueness is locally uniform above the band.
9. - 11. `PhysicalFieldRegularity3D`: box duality, Cauchy-data uniqueness and boundary stability
   for the physical total field of a bounded contrast (`*_3D_physical`).
12. - 14. `PhysicalFieldRegularityL23D`: the same three for `L²` contrasts (`*_3D_L2`).
15. `isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive`: damped non-resonance for every
   passive `L²` contrast and every damping `γ > 0`.
16. `not_mem_lsResonanceSet_of_passive`: no Lippmann–Schwinger resonance with `Re w > 0`,
   `Im w ≥ 0` for a passive bounded contrast.

## Scope

Nothing here is new mathematics and nothing is proved beyond the cited theorems. The conclusion
uses no Fourier-uncertainty norm hypothesis and no masked spectra, and it cites no deprecated
declaration (the module builds with zero warnings). What the cited theorems leave open stays open:
clause 2's noisy-rate threshold is existential; clauses 4-8 and the 2D pillar are uniqueness
without a rate; clause 3 needs exact data on all of `S² × S²`; clauses 1 and 3 are for passive
`L^∞` contrasts where they say so, and the 2D pillar is for bounded measurable passive contrasts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- **MASTER CLOSURE OF PHYSICAL DIFFRACTION TOMOGRAPHY (3D + 2D).** For one wavenumber `k > 0`,
one bounded measurable support `X3 ⊆ closedBall 0 R3_rad` and one box side `L3 > 2 R3_rad`
(plus the `d ≥ 3` and 2D parameters of `physical_master_theorem_with_2D_bounded`), clauses 1-16
of the module docstring hold. Each clause is the statement of the landed theorem it cites,
specialised to this configuration. -/
theorem physical_diffraction_tomography_master_closure_3D_2D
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
    -- 2. Physical 3D capstone with the explicit resolvent bound Λ(k, R, M)
    type_of% (ExplicitResolventBound3D.physical_diffraction_tomography_3D_rate_explicit hk hX3
      hR3 hX3sub hRL3) ∧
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
        η)) :=
  ⟨PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded ν hν hk hX3 hR3 hX3sub
      hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    ExplicitResolventBound3D.physical_diffraction_tomography_3D_rate_explicit hk hX3 hR3 hX3sub
      hRL3,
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
        η⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyMasterClosure3D2D
