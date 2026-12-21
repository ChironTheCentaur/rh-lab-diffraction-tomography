/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
public import MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
public import MathlibExt.Analysis.Scattering.BukhgeimBoundedUniqueness2D

/-!
# The Diffraction Tomography Master Theorem with a 2D Helmholtz Pillar (DT link 5, rung R6)

`GlobalNonlinearDiffractionTomography.closedForm_nonlinear_diffraction_tomography_master_theorem`
advertises all dimensions `d ≥ 2`, but its only `d = 2` pillar is the quasiconformal / Beltrami
(conductivity-side) one; its CGO pillar requires `d ≥ 3`. This module adds the missing 2D
*Helmholtz* (fixed-energy inverse scattering) pillar and a companion master theorem.

## Main results

* `nonlinear_diffraction_tomography_2D_helmholtz_pillar`: for every wavenumber `k > 0` in `ℝ²`,
  - (H1) the 2D Lippmann-Schwinger operator `1 - V_k η` on `L²(X)` is invertible, and the
    equation `u - V_k η u = f` uniquely solvable, for every bounded passive (`Im η ≥ 0`) contrast
    `η ∈ L²(X)`, `X` bounded measurable (`PassiveNonResonance2D`);
  - (H2) the 2D Rellich lemma: a volume potential `Φ_k * s` whose far field vanishes on `S¹`
    vanishes outside the support ball (`RellichVolumePotential2D`);
  - (H3) equal exterior (Cauchy) data determine a `C¹_c` contrast (`BukhgeimCauchyData2D`,
    Bukhgeim's quadratic-phase CGO route);
  - (H4) equal plane-wave far fields `A(θ'; θ)` on `S¹ × S¹` determine a passive `C¹_c` contrast
    (`PlaneWaveFarFieldUniqueness2D`), with no non-resonance hypothesis.
* `nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded` (rung R6b): (H1), (H2) as above,
  and (H3), (H4) for **bounded measurable** contrasts vanishing outside `D_ρ` (`IsBddc`, no
  regularity), with conclusion `η₁ = η₂` almost everywhere (`BukhgeimBoundedUniqueness2D`).
* `closedForm_nonlinear_diffraction_tomography_master_theorem_with_2D_helmholtz`: the master
  theorem's statement, copied verbatim (same binders, same four pillars), conjoined with the 2D
  Helmholtz pillar at an extra wavenumber `k2 > 0`. The original master theorem is untouched.

## Scope

The 2D Helmholtz pillar is single-frequency and full aperture. Uniqueness holds for bounded
measurable contrasts vanishing outside `D_ρ`, up to a null set
(`nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded`, rung R6b); the Lipschitz
(`..._pillar_lipschitz`, rung L1) and `C¹_c` (original) pillars state pointwise equality for their
classes. No stability estimate in 2D. The companion master theorem below copies the original master
theorem's Born-branch norm hypothesis verbatim; for a nonzero contrast that hypothesis needs a
masked spectrum (some `Y j = ∅`), not real-aperture far-field data, so it is deprecated (atlas-lean
PR #728); the bounded pillar is conjoined instead with the physical far-field master theorem,
`PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_bounded`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/-! ### The 2D Helmholtz pillar -/

/-- **Pillar A3 (`d = 2` Helmholtz inverse scattering at fixed energy):** forward
Lippmann-Schwinger solvability for passive bounded `L²` contrasts, the 2D Rellich lemma,
exterior-data uniqueness and plane-wave far-field uniqueness for passive `C¹_c` contrasts. -/
theorem nonlinear_diffraction_tomography_2D_helmholtz_pillar {k2 : ℝ} (hk2 : 0 < k2) :
    -- (H1) Forward problem: unique LS solvability for every bounded passive L² contrast
    (∀ {X : Set R2} (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R2) R),
      0 ≤ R → ∀ (η : Lp ℂ 2 (volX X)) {B : ℝ},
        (∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) → (∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) →
        IsUnit (1 - lsOp2D hk2 hX hXsub η) ∧
        ∀ f : Lp ℂ 2 (volX X), ∃! u : Lp ℂ 2 (volX X), u - lsOp2D hk2 hX hXsub η u = f) ∧
    -- (H2) 2D Rellich: a volume potential with zero far field on S¹ vanishes outside
    (∀ {s : R2 → ℂ}, Integrable s → MemLp s 2 → ∀ {R : ℝ}, 0 ≤ R → (∀ y : R2, R < ‖y‖ → s y = 0) →
      (∀ θ : R2, ‖θ‖ = 1 → HankelGreen2D.farField2D k2 s θ = 0) →
      ∀ x : R2, R < ‖x‖ → HankelGreen2D.volumePotential2D k2 s x = 0) ∧
    -- (H3) Exterior (Cauchy) data uniqueness for C¹_c contrasts (Bukhgeim + weak Alessandrini)
    (∀ {ρ : ℝ}, 0 < ρ → ∀ {η₁ η₂ : ℂ → ℂ}, IsC1c ρ η₁ → IsC1c ρ η₂ →
      ExteriorDataSubset ρ (helmholtzPot k2 η₁) (helmholtzPot k2 η₂) → η₁ = η₂) ∧
    -- (H4) Plane-wave far-field uniqueness on S¹ × S¹ for passive C¹_c contrasts
    (∀ {ρ : ℝ} (_hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}, IsC1c ρ η₁ → IsC1c ρ η₂ →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        lsFarField2D k2 (contrastLp ρ η₁) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ' =
        lsFarField2D k2 (contrastLp ρ η₂) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ') →
      η₁ = η₂) := by
  refine ⟨fun hX _ hXsub hR η _ hB hp =>
      ⟨PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk2 hX hXsub hR η hB hp,
        PassiveNonResonance2D.existsUnique_lippmannSchwinger2D_of_passive hk2 hX hXsub hR η hB hp⟩,
    fun hs hs2 _ hR hsupp hff x hx =>
      RellichVolumePotential2D.rellich_volumePotential2D hk2 hs hs2 hR hsupp hff hx,
    fun hρ _ _ h₁ h₂ hd => eq_of_exteriorData_helmholtz hρ hk2.ne' h₁ h₂ hd,
    fun hρ _ _ h₁ h₂ hp₁ hp₂ hff => planeWave_farField_uniqueness2D hk2 hρ h₁ h₂ hp₁ hp₂ hff⟩

/-- **Pillar A3 for Lipschitz contrasts (rung L1):** as
`nonlinear_diffraction_tomography_2D_helmholtz_pillar`, with exterior-data and plane-wave far-field
uniqueness for (passive) Lipschitz contrasts with compact support in `D_ρ`, a class containing
`C¹_c(D_ρ)` (`IsC1c.isLipc`). -/
theorem nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz {k2 : ℝ} (hk2 : 0 < k2) :
    -- (H1) Forward problem: unique LS solvability for every bounded passive L² contrast
    (∀ {X : Set R2} (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R2) R),
      0 ≤ R → ∀ (η : Lp ℂ 2 (volX X)) {B : ℝ},
        (∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) → (∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) →
        IsUnit (1 - lsOp2D hk2 hX hXsub η) ∧
        ∀ f : Lp ℂ 2 (volX X), ∃! u : Lp ℂ 2 (volX X), u - lsOp2D hk2 hX hXsub η u = f) ∧
    -- (H2) 2D Rellich: a volume potential with zero far field on S¹ vanishes outside
    (∀ {s : R2 → ℂ}, Integrable s → MemLp s 2 → ∀ {R : ℝ}, 0 ≤ R → (∀ y : R2, R < ‖y‖ → s y = 0) →
      (∀ θ : R2, ‖θ‖ = 1 → HankelGreen2D.farField2D k2 s θ = 0) →
      ∀ x : R2, R < ‖x‖ → HankelGreen2D.volumePotential2D k2 s x = 0) ∧
    -- (H3) Exterior (Cauchy) data uniqueness for Lipschitz contrasts (Bukhgeim + weak Alessandrini)
    (∀ {ρ : ℝ}, 0 < ρ → ∀ {η₁ η₂ : ℂ → ℂ}, IsLipc ρ η₁ → IsLipc ρ η₂ →
      ExteriorDataSubset ρ (helmholtzPot k2 η₁) (helmholtzPot k2 η₂) → η₁ = η₂) ∧
    -- (H4) Plane-wave far-field uniqueness on S¹ × S¹ for passive Lipschitz contrasts
    (∀ {ρ : ℝ} (_hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}, IsLipc ρ η₁ → IsLipc ρ η₂ →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        lsFarField2D k2 (contrastLp ρ η₁) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ' =
        lsFarField2D k2 (contrastLp ρ η₂) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ') →
      η₁ = η₂) := by
  refine ⟨fun hX _ hXsub hR η _ hB hp =>
      ⟨PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk2 hX hXsub hR η hB hp,
        PassiveNonResonance2D.existsUnique_lippmannSchwinger2D_of_passive hk2 hX hXsub hR η hB hp⟩,
    fun hs hs2 _ hR hsupp hff x hx =>
      RellichVolumePotential2D.rellich_volumePotential2D hk2 hs hs2 hR hsupp hff hx,
    fun hρ _ _ h₁ h₂ hd => eq_of_exteriorData_helmholtz_of_isLipc hρ hk2.ne' h₁ h₂ hd,
    fun hρ _ _ h₁ h₂ hp₁ hp₂ hff =>
      planeWave_farField_uniqueness2D_of_isLipc hk2 hρ h₁ h₂ hp₁ hp₂ hff⟩

/-- **Pillar A3 for bounded contrasts (rung R6b):** as
`nonlinear_diffraction_tomography_2D_helmholtz_pillar`, with exterior-data and plane-wave far-field
uniqueness for (passive) bounded measurable contrasts vanishing outside `D_ρ` (`IsBddc`), a class
containing the Lipschitz and `C¹_c` ones (`isBddc_of_isLipc`). The conclusion is equality almost
everywhere, the strongest possible for a class of measurable functions. -/
theorem nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded {k2 : ℝ} (hk2 : 0 < k2) :
    -- (H1) Forward problem: unique LS solvability for every bounded passive L² contrast
    (∀ {X : Set R2} (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R2) R),
      0 ≤ R → ∀ (η : Lp ℂ 2 (volX X)) {B : ℝ},
        (∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) → (∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) →
        IsUnit (1 - lsOp2D hk2 hX hXsub η) ∧
        ∀ f : Lp ℂ 2 (volX X), ∃! u : Lp ℂ 2 (volX X), u - lsOp2D hk2 hX hXsub η u = f) ∧
    -- (H2) 2D Rellich: a volume potential with zero far field on S¹ vanishes outside
    (∀ {s : R2 → ℂ}, Integrable s → MemLp s 2 → ∀ {R : ℝ}, 0 ≤ R → (∀ y : R2, R < ‖y‖ → s y = 0) →
      (∀ θ : R2, ‖θ‖ = 1 → HankelGreen2D.farField2D k2 s θ = 0) →
      ∀ x : R2, R < ‖x‖ → HankelGreen2D.volumePotential2D k2 s x = 0) ∧
    -- (H3) Exterior (Cauchy) data uniqueness for bounded contrasts, almost everywhere
    (∀ {ρ : ℝ}, 0 < ρ → ∀ {η₁ η₂ : ℂ → ℂ}, IsBddc ρ η₁ → IsBddc ρ η₂ →
      ExteriorDataSubset ρ (helmholtzPot k2 η₁) (helmholtzPot k2 η₂) → η₁ =ᵐ[volume] η₂) ∧
    -- (H4) Plane-wave far-field uniqueness on S¹ × S¹, passive bounded contrasts, a.e.
    (∀ {ρ : ℝ} (_hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}, IsBddc ρ η₁ → IsBddc ρ η₂ →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        lsFarField2D k2 (contrastLp ρ η₁) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ' =
        lsFarField2D k2 (contrastLp ρ η₂) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ') →
      η₁ =ᵐ[volume] η₂) := by
  refine ⟨fun hX _ hXsub hR η _ hB hp =>
      ⟨PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk2 hX hXsub hR η hB hp,
        PassiveNonResonance2D.existsUnique_lippmannSchwinger2D_of_passive hk2 hX hXsub hR η hB hp⟩,
    fun hs hs2 _ hR hsupp hff x hx =>
      RellichVolumePotential2D.rellich_volumePotential2D hk2 hs hs2 hR hsupp hff hx,
    fun hρ _ _ h₁ h₂ hd => ?_,
    fun hρ _ _ h₁ h₂ hp₁ hp₂ hff =>
      planeWave_farField_uniqueness2D_of_isBddc hk2 hρ h₁ h₂ hp₁ hp₂ hff⟩
  obtain ⟨M, hM₁, hM₂⟩ := exists_nnreal_bound_isBddc h₁ h₂
  exact BukhgeimBoundedUniqueness2D.ae_eq_of_exteriorData_helmholtz_of_bounded hρ hk2.ne'
    h₁.measurable h₂.measurable hM₁ hM₂ h₁.eq_zero h₂.eq_zero hd

/-! ### Companion master theorem -/

/-- **Master theorem with the 2D Helmholtz pillar:** the statement of
`closedForm_nonlinear_diffraction_tomography_master_theorem` verbatim (Pillars 1-4), together with
Pillar 5, the 2D Helmholtz pillar `nonlinear_diffraction_tomography_2D_helmholtz_pillar` at an
independent wavenumber `k2 > 0`.

**DEPRECATED 2026-12-17.** Pillars 1-4 are copied from
`closedForm_nonlinear_diffraction_tomography_master_theorem`, so this theorem carries its
hypothesis `hnorm : ‖P_X P_{jointMask Y}‖ ≤ α_fup < 1`, which is false for every bounded (Ewald)
aperture and support of positive volume
(`RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald`, atlas-lean PR #728). Use
`PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_helmholtz`: no `hnorm`, Born
branch from the physical far fields on `S² × S²`, and the 2D pillar for Lipschitz contrasts. -/
@[deprecated "carries the refuted hypothesis hnorm of \
closedForm_nonlinear_diffraction_tomography_master_theorem (false for every bounded aperture, \
atlas-lean PR #728). Use PhysicalFarFieldMasterTheorem.physical_master_theorem_with_2D_helmholtz."
  (since := "2026-12-17")]
theorem closedForm_nonlinear_diffraction_tomography_master_theorem_with_2D_helmholtz
    -- 2D quasiconformal & Fock parameters
    (ν : ℝ) (hν : 0 < ν)
    -- 3D multi-angle hybrid scattering parameters
    {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) (hθ : ∀ j, ‖θ j‖ = 1)
    {X3 : Set R3} (hX3 : MeasurableSet X3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X3 hX3 * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤
      α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {η_weak : SupportedL2 X3 hX3}
    (hη_weak : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3)
    -- General d ≥ 3 arbitrary-contrast CGO & box DtN parameters
    {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))} (hXd : MeasurableSet Xd)
    {Rd_rad : ℝ} (hRd : 0 < Rd_rad) (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
    {Ld : ℝ} (hRLd : 2 * Rd_rad < Ld)
    -- Shared wavenumber, contrast, Sobolev & noise-exponent parameters
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c)
    -- 2D Helmholtz wavenumber
    {k2 : ℝ} (hk2 : 0 < k2) :
    (-- Pillar 1: 2D Quasiconformal FUP, sharp 1.547 L^p, Heat-Beurling & Berger-Coburn dichotomy
    ((∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
        ∀ (h : ℝ) (X Y2 : Set R2) (_hX : MeasurableSet X) (hY2 : MeasurableSet Y2),
          h ∈ Set.Ioo 0 hStar → X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
          Y2 ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y2 →
          ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
            ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
            ‖mulR2CLM μ * beurlingR2CLM * spectralProj Y2 hY2‖ ≤ 1 / 2 ∧
            ‖((mulR2CLM μ).restrictScalars ℝ).comp
                (conjR2CLM.comp
                  ((beurlingR2CLM.restrictScalars ℝ).comp
                    ((spectralProj Y2 hY2).restrictScalars ℝ)))‖ ≤ 1 / 2) ∧
      (∀ p' : ℝ, 1 < p' → IsBound p' ((1547 / 1000 : ℝ) * (pstar p' - 1))) ∧
      (∀ {t : ℝ} (ht : 0 ≤ t),
        heatFlowR2 t ht * beurlingR2CLM = beurlingR2CLM * heatFlowR2 t ht) ∧
      (∃ g : ℂ → ℂ, Measurable g ∧
        (∀ a : ℂ, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
        ToeplitzBounded g ∧ ¬ MemLp g ∞ (volume : Measure ℂ) ∧
        ¬ (∃ C : ℝ, ∀ z : ℂ, ‖heatTransform g z‖ ≤ C))) ∧
    -- Pillar 2: 3D Hybrid Born-CGO + Distributional PDE + Sommerfeld + S²↔S²_ℂ + 6-Face ∂Q_L
    (let S := multiAngleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub;
      let K := multiAnglePapoulisGerchbergCLM hX3 Y hY (hnorm.trans_lt hα1);
      let u := S.totalField η_weak;
      (∀ (j : ι) (φ : 𝓢(R3, ℂ)),
        ∫ x : R3, totalWavefield3D (k j) (θ j) η_weak (u j) x *
            (Δ φ x + (k j : ℂ) ^ 2 * (1 + X3.indicator (η_weak : L2R 3) x) * φ x) = 0) ∧
      S.invBornSum K (S.forwardMap η_weak) = η_weak ∧
      (∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η_weak‖ ≤ δ →
          ‖invBornPartialSum S
              (multiAnglePapoulisGerchbergTruncCLM hX3 Y hY (optimalTruncOrder α_fup δ)) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) - η_weak‖ ≤ C_opt * δ) ∧
      (∀ (η : LInfR3 X3) (ξ : R3) {s : ℝ} (hs : 0 < s),
        farFieldComplexL23D k₀ η (cgoWavefieldL2 hX3 hR3 hX3sub ξ k₀ η hs hRL3)
            (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k₀ s)) =
          ((4 * Real.pi : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX3 hR3 hX3sub k₀ η ξ s hRL3) ∧
      (∀ (η : LInfR3 X3) (ξ : R3) {s : ℝ} (_hs : 0 < s) {u_cl : R3 → ℂ} (hu : ContDiff ℝ 2 u_cl),
        (∀ x ∈ boxSetND (cgoFrame ξ) L3,
          laplacian u_cl x + (k₀ : ℂ) ^ 2 * u_cl x +
            (((k₀ ^ 2 : ℝ) : ℂ) * contrastExt X3 η x) * u_cl x = 0) →
        farFieldComplexExt3D k₀ (lInfToSupportedL2 hX3 hR3 hX3sub η)
          (contDiffToLInfR3 hX3 hX3sub hu)
            (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k₀ s)) =
          -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
            boxBoundaryFluxND (cgoFrame ξ) L3
              (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k₀ s)))) u_cl)) ∧
    -- Pillar 3: All-dimension d ≥ 3 arbitrary-contrast CGO + Box Green-Alessandrini-DtN
    ((∀ η : LInfRd (m + 1) Xd, ∀ ξ : Rd (m + 1), Tendsto (fun s : ℝ =>
        ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hXd hRd hXdsub k₀ η ξ s hRLd)
        atTop (𝓝 (𝓕 (contrastExtND Xd η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
      (∀ η₁ η₂ : LInfRd (m + 1) Xd,
        (∀ ξ : Rd (m + 1), ∀ᶠ s in atTop,
          cgoScatteringTransformND hd hXd hRd hXdsub k₀ η₁ ξ s hRLd =
            cgoScatteringTransformND hd hXd hRd hXdsub k₀ η₂ ξ s hRLd) → η₁ = η₂) ∧
      (∀ (ξ : Rd (m + 1)) (s : ℝ) {q u_cl : Rd (m + 1) → ℂ}, ContDiff ℝ 2 u_cl →
        (∀ x ∈ boxSetND (cgoFrameND hd ξ) Ld,
          laplacian u_cl x + (k₀ : ℂ) ^ 2 * u_cl x + q x * u_cl x = 0) →
        ∫ x in boxSetND (cgoFrameND hd ξ) Ld,
            Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k₀ s) x) * q x * u_cl x =
          -boxBoundaryFluxND (cgoFrameND hd ξ) Ld
            (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k₀ s))) u_cl) ∧
      (let X₁ : Set (Rd (m + 1)) := Metric.closedBall (0 : Rd (m + 1)) 1;
        let hX₁ : MeasurableSet X₁ := isClosed_closedBall.measurableSet;
        ∃ (η₀ : LInfRd (m + 1) X₁) (S_H : ℝ), 0 ≤ S_H ∧
          B < ‖(memLp_two_contrastExtND hX₁ zero_lt_one Subset.rfl η₀).toLp
              (contrastExtND X₁ η₀)‖ ∧
          Integrable (fun ζ : Rd (m + 1) =>
            ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X₁ η₀) ζ‖ ^ 2) volume ∧
          (∫ ζ : Rd (m + 1), ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X₁ η₀) ζ‖ ^ 2 ≤ S_H ^ 2))) ∧
    -- Pillar 4: Three-tier stability rate separation O(δ) ≪ O(δ^γ) ≪ O((log(1/δ))^{-γ})
    (let γ := stabilityExponent α_s (m + 1);
      0 < γ ∧ γ < 1 ∧
      Tendsto (fun δ : ℝ => δ / δ ^ γ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => δ ^ γ / (Real.log (1 / δ)) ^ (-γ)) (𝓝[>] 0) (𝓝 0))) ∧
    -- Pillar 5: 2D Helmholtz inverse scattering (forward LS, Rellich, exterior data, far field)
    (-- (H1) Forward problem: unique LS solvability for every bounded passive L² contrast
    (∀ {X : Set R2} (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R2) R),
      0 ≤ R → ∀ (η : Lp ℂ 2 (volX X)) {B : ℝ},
        (∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) → (∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) →
        IsUnit (1 - lsOp2D hk2 hX hXsub η) ∧
        ∀ f : Lp ℂ 2 (volX X), ∃! u : Lp ℂ 2 (volX X), u - lsOp2D hk2 hX hXsub η u = f) ∧
    -- (H2) 2D Rellich: a volume potential with zero far field on S¹ vanishes outside
    (∀ {s : R2 → ℂ}, Integrable s → MemLp s 2 → ∀ {R : ℝ}, 0 ≤ R → (∀ y : R2, R < ‖y‖ → s y = 0) →
      (∀ θ : R2, ‖θ‖ = 1 → HankelGreen2D.farField2D k2 s θ = 0) →
      ∀ x : R2, R < ‖x‖ → HankelGreen2D.volumePotential2D k2 s x = 0) ∧
    -- (H3) Exterior (Cauchy) data uniqueness for C¹_c contrasts (Bukhgeim + weak Alessandrini)
    (∀ {ρ : ℝ}, 0 < ρ → ∀ {η₁ η₂ : ℂ → ℂ}, IsC1c ρ η₁ → IsC1c ρ η₂ →
      ExteriorDataSubset ρ (helmholtzPot k2 η₁) (helmholtzPot k2 η₂) → η₁ = η₂) ∧
    -- (H4) Plane-wave far-field uniqueness on S¹ × S¹ for passive C¹_c contrasts
    (∀ {ρ : ℝ} (_hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}, IsC1c ρ η₁ → IsC1c ρ η₂ →
      (∀ z, 0 ≤ (η₁ z).im) → (∀ z, 0 ≤ (η₂ z).im) →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        lsFarField2D k2 (contrastLp ρ η₁) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ' =
        lsFarField2D k2 (contrastLp ρ η₂) (totalField2D hk2 (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k2 θ)) θ') →
      η₁ = η₂)) :=
  set_option linter.deprecated false in
  ⟨closedForm_nonlinear_diffraction_tomography_master_theorem ν hν k θ hθ hX3 Y hY hR3 hX3sub
      hnorm hα0 hα1 hρ0 hρ1 hη_weak hRL3 hd hXd hRd hXdsub hRLd hk₀ hM hB hαs hc,
    nonlinear_diffraction_tomography_2D_helmholtz_pillar hk2⟩

end MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz
