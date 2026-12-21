/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem
public import MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
public import MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz

/-!
# Master theorem of diffraction tomography without `hnorm`, Born branch on physical far fields

`closedForm_nonlinear_diffraction_tomography_master_theorem` (and its 2D companion
`closedForm_nonlinear_diffraction_tomography_master_theorem_with_2D_helmholtz`) assume
`hnorm : ‖P_X P_{jointMask Y}‖ ≤ α_fup < 1`. For every family of views whose observed bands lie in
a bounded (Ewald) ball and every support of positive volume this is false
(`RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald`, atlas-lean PR #728); it
holds with a nonzero contrast only when some view observes the whole frequency space. Both are
deprecated. Their Born branch also takes as data masked spectra `P_{(Y j)ᶜ} (η u^θ)` on sets of
positive measure, which no single plane-wave experiment records.

This file states the master theorem with neither:

* `PhysicalMasterConclusion`: Pillars 1, 3, 4 of `VisibleMasterConclusion` verbatim, and Pillar 2
  rebuilt on the physical scattering problem at one wavenumber `k > 0`: clauses 1-4 of
  `physical_diffraction_tomography_3D` (forward problem, plane-wave uniqueness for passive `L^∞`
  contrasts, CGO transform determined by plane-wave data, CGO Fourier limit with rate), the Born
  branch as clauses 5′/5″ of `physical_diffraction_tomography_3D_farField` (stability and
  uniqueness from the physical far fields `A_η(ω; θ)` on `S² × S²`, for any class visible through
  the Ewald ball and for voxel classes with an explicit constant), and the weak box-duality and
  stability clauses of `VisibleMasterConclusion`. No `hnorm`, no aperture masks `Y`, no masked
  spectra: clause 5 of `physical_diffraction_tomography_3D` (masked spectra) is left out.
* `physical_master_theorem`: the conclusion, for every `k > 0`.
* `physical_master_theorem_with_2D_helmholtz`: the conclusion together with the 2D Helmholtz
  pillar for Lipschitz contrasts (`nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz`)
  at an independent wavenumber `k2 > 0`. Replaces the deprecated 2D companion.
* `physical_master_theorem_with_2D_bounded`: the same with the 2D pillar for bounded measurable
  passive contrasts (`nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded`, conclusion
  `η₁ = η₂` almost everywhere), which contains the Lipschitz class.

## Scope

As before, this is uniqueness and stability, not a reconstruction algorithm from measured data:
the CGO clauses (Pillar 2 clauses 3-4 and the complex-angle far-field identities, Pillar 3) are
stated through `cgoScatteringTransform`, which is built from the contrast; clause 5′ gives an
existential stability radius; Pillar 2's Born branch uses sup-norm far-field differences. The 2D
pillar is uniqueness only. All of it is standard mathematics; no novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem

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
open scoped ENNReal
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality
open MathlibExt.Analysis.Scattering.RoughContrastStability
open MathlibExt.Analysis.Scattering.RealApertureFUPObstruction
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass
open MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography2DHelmholtz
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/-! ### The conclusion -/

/-- **Four-pillar conclusion of the master theorem on the physical scattering problem.** Pillars
1, 3, 4 as in `VisibleMasterConclusion`; Pillar 2 is the physical 3D scattering problem at one
wavenumber `k`: forward problem, plane-wave uniqueness, CGO data and Fourier limit, the Born branch
from the physical far fields on `S² × S²` (any class visible through the Ewald ball, voxel classes
with an explicit constant), and weak box duality. No aperture masks and no `hnorm`. -/
def PhysicalMasterConclusion (ν M B α_s k : ℝ) {X3 : Set R3} (hX3 : MeasurableSet X3) {R3_rad : ℝ}
    (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad) {L3 : ℝ}
    (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) (δb : ℝ) : Prop :=
  -- Pillar 1: 2D Quasiconformal FUP, sharp 1.547 L^p, Heat-Beurling & Berger-Coburn dichotomy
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
  -- Pillar 2: physical 3D scattering at one wavenumber, Born branch from far fields on S² × S²
    -- 1. Forward problem: unique total field, which solves the Helmholtz equation
  ((∀ η : SupportedL2 X3 hX3, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X3, u = incidentPlaneWave k θ X3 + helmholtzVolumeBilin k hX3 hR3 hX3sub η u) ∧
      totalField k hX3 hR3 hX3sub η θ = incidentPlaneWave k θ X3 +
        helmholtzVolumeBilin k hX3 hR3 hX3sub η (totalField k hX3 hR3 hX3sub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX3 hR3 hX3sub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X3.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive contrast
    (∀ η₁ η₂ : LInfR3 X3, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX3 hR3 hX3sub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the CGO scattering transform
    (∀ η₁ η₂ : LInfR3 X3, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX3 hR3 hX3sub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransform hX3 hR3 hX3sub k η₁ ξ s hRL3 =
          cgoScatteringTransform hX3 hR3 hX3sub k η₂ ξ s hRL3) ∧
    -- 4. Closed-form Fourier inversion of the CGO transform, with explicit rate
    (∀ (η : LInfR3 X3) (ξ : R3),
      Tendsto (fun s : ℝ =>
          ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX3 hR3 hX3sub k η ξ s hRL3)
        atTop (𝓝 (𝓕 (contrastExt X3 η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L3 * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX3 hR3 hX3sub k η ξ s hRL3 -
            𝓕 (contrastExt X3 η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L3 ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L3 * k ^ 2 * ‖η‖)) ∧
    -- 5′. Born branch from the physical far fields on S² × S², any visible class
    (∀ {V : Submodule ℂ (L2R 3)} {c : ℝ}, 0 < c →
      (∀ g ∈ V, c * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖) →
      ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X3 hX3, (η₁ : L2R 3) ∈ V → (η₂ : L2R 3) ∈ V →
        ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
        (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖farFieldAmplitude3D k η₁ (totalField k hX3 hR3 hX3sub η₁ θ) ω -
            farFieldAmplitude3D k η₂ (totalField k hX3 hR3 hX3sub η₂ θ) ω‖ ≤ M) →
        ‖η₁ - η₂‖ ≤ 2 * ewaldConst k / c * M) ∧
    -- 5″. voxel classes, explicit constant
    (∀ {κ : Type} [Fintype κ] {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ},
      Function.Injective n → Real.sqrt 3 / (2 * h) ≤ k / Real.pi →
      ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X3 hX3, (η₁ : L2R 3) ∈ voxelClass hh n →
        (η₂ : L2R 3) ∈ voxelClass hh n → ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
        (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖farFieldAmplitude3D k η₁ (totalField k hX3 hR3 hX3sub η₁ θ) ω -
            farFieldAmplitude3D k η₂ (totalField k hX3 hR3 hX3sub η₂ θ) ω‖ ≤ M) →
        ‖η₁ - η₂‖ ≤ 2 * (Real.pi / 2) ^ 3 * ewaldConst k * M) ∧
    -- weak far-field/flux box duality and box stability (as in `VisibleMasterConclusion`)
    (∀ (η : LInfR3 X3) (ξ : R3) {s : ℝ} (hs : 0 < s),
      farFieldComplexL23D k η (cgoWavefieldL2 hX3 hR3 hX3sub ξ k η hs hRL3)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
        ((4 * Real.pi : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX3 hR3 hX3sub k η ξ s hRL3) ∧
    (∀ (η : LInfR3 X3) (ξ : R3) {s : ℝ} (_hs : 0 < s) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u),
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrame ξ) L3)) k
        (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X3 η x) u →
      farFieldComplexExt3D k (lInfToSupportedL2 hX3 hR3 hX3sub η)
          (continuousToLInfR3 hX3 hX3sub hu.continuous)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
        -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
          boxBoundaryFluxND (cgoFrame ξ) L3
            (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s)))) u) ∧
    (∀ {η₁ η₂ : LInfR3 X3} (ξ : R3) {s : ℝ} (_hs : 0 < s) {u₁ u₂ : R3 → ℂ}
      (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) {δD δN : ℝ},
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrame ξ) L3)) k
        (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X3 η₁ x) u₁ →
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrame ξ) L3)) k
        (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X3 η₂ x) u₂ →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L3 →
        ‖u₁ (boxPoint (cgoFrame ξ) j (L3 / 2) y) - u₂ (boxPoint (cgoFrame ξ) j (L3 / 2) y)‖ ≤
            δD ∧
        ‖u₁ (boxPoint (cgoFrame ξ) j (-L3 / 2) y) -
            u₂ (boxPoint (cgoFrame ξ) j (-L3 / 2) y)‖ ≤ δD) →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L3 →
        ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x)
            (boxPoint (cgoFrame ξ) j (L3 / 2) y)‖ ≤ δN ∧
        ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x)
            (boxPoint (cgoFrame ξ) j (-L3 / 2) y)‖ ≤ δN) →
      ‖farFieldComplexExt3D k (lInfToSupportedL2 hX3 hR3 hX3sub η₁)
          (continuousToLInfR3 hX3 hX3sub hu₁.continuous)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) -
        farFieldComplexExt3D k (lInfToSupportedL2 hX3 hR3 hX3sub η₂)
          (continuousToLInfR3 hX3 hX3sub hu₂.continuous)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s))‖ ≤
        3 * L3 ^ 2 / (2 * Real.pi) *
          (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
          Real.exp ((L3 / 2) * cgoBeta ξ s))) ∧
  -- Pillar 3: All-dimension d ≥ 3 arbitrary-contrast CGO + weak box Green representation
  ((∀ η : LInfRd (m + 1) Xd, ∀ ξ : Rd (m + 1), Tendsto (fun s : ℝ =>
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hXd hRd hXdsub k η ξ s hRLd)
      atTop (𝓝 (𝓕 (contrastExtND Xd η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
    (∀ η₁ η₂ : LInfRd (m + 1) Xd,
      (∀ ξ : Rd (m + 1), ∀ᶠ s in atTop,
        cgoScatteringTransformND hd hXd hRd hXdsub k η₁ ξ s hRLd =
          cgoScatteringTransformND hd hXd hRd hXdsub k η₂ ξ s hRLd) → η₁ = η₂) ∧
    (∀ (ξ : Rd (m + 1)) (s : ℝ) {Mq : ℝ} {q u : Rd (m + 1) → ℂ}, ContDiff ℝ 1 u →
      AEStronglyMeasurable q volume → (∀ᵐ x ∂volume, ‖q x‖ ≤ Mq) →
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrameND hd ξ) Ld)) k q u →
      ∫ x in boxSetND (cgoFrameND hd ξ) Ld,
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) * q x * u x =
        -boxBoundaryFluxND (cgoFrameND hd ξ) Ld
          (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u) ∧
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
    Tendsto (fun δ : ℝ => δ ^ γ / (Real.log (1 / δ)) ^ (-γ)) (𝓝[>] 0) (𝓝 0))


/-! ### The master theorem -/

/-- **MASTER THEOREM OF DIFFRACTION TOMOGRAPHY, PHYSICAL FAR-FIELD FORM.** For every wavenumber
`k > 0`, every bounded measurable support `X3` and every box `L3 > 2 R3`, the four-pillar
conclusion holds. In place of the refuted `hnorm` and of masked-spectrum data, the Born branch is
stated on the physical far fields `A_η(ω; θ)` over `S² × S²`. -/
theorem physical_master_theorem
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb) :
    PhysicalMasterConclusion ν M B α_s k hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd δb := by
  have hXfin : volume X3 ≠ ⊤ :=
    ((measure_mono hX3sub).trans_lt measure_closedBall_lt_top).ne
  have hp2 := nonlinear_diffraction_tomography_2D_quasiconformal_pillar ν hν M hM
  have hpnd := nonlinear_diffraction_tomography_ND_unified_pillar hd hXd hRd hXdsub hk.ne'
    hM hB hαs hRLd hc
  have hrate := tomography_three_tier_rate_separation hαs (by omega : 1 ≤ m + 1)
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5', h5''⟩ :=
    physical_diffraction_tomography_3D_farField hk hX3 hXfin hR3 hX3sub hRL3
  have hLd : 0 < Ld := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hsup, hsharp, hcomm, g, hg1, hg2, hg3, hg4, hg5, -⟩ := hp2
    exact ⟨hsup, hsharp, hcomm, ⟨g, hg1, hg2, hg3, hg4, hg5⟩⟩
  · exact ⟨h1, h2, h3, h4, h5', h5'',
      fun η ξ {s} hs =>
        (physical_farField_to_cgo_inversion_capstone_3D hX3 hR3 hX3sub hk.ne' hRL3 η ξ hs).2.2.1,
      fun η ξ {s} hs {u} hu hweak =>
        farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX3 hR3 hX3sub hRL3 hδb hk.ne' η ξ
          hs hu hweak,
      fun {η₁ η₂} ξ {s} hs {u₁ u₂} hu₁ hu₂ {δD δN} hweak₁ hweak₂ hD hN =>
        norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak hX3 hR3 hX3sub hRL3 hδb hk.ne'
          ξ hs hu₁ hu₂ hweak₁ hweak₂ hD hN⟩
  · exact ⟨hpnd.1.2.1, hpnd.1.2.2.1,
      fun ξ s {Mq q u} hu hq hqM hweak =>
        cgo_scattering_eq_neg_boxBoundaryFlux_ND_weak hd ξ k s hLd hδb hu hq hqM hweak,
      hpnd.1.2.2.2⟩
  · exact ⟨hrate.1, hrate.2.1, hrate.2.2.2.2.2.1, hrate.2.2.2.2.2.2⟩

/-- **MASTER THEOREM WITH THE 2D HELMHOLTZ PILLAR, PHYSICAL FAR-FIELD FORM.** The conclusion of
`physical_master_theorem`, together with Pillar 5: the 2D Helmholtz pillar for Lipschitz contrasts
(`nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz`: forward problem for bounded
passive `L²` contrasts, 2D Rellich, exterior-data and plane-wave far-field uniqueness on
`S¹ × S¹`) at an independent wavenumber `k2 > 0`. Replaces the deprecated
`closedForm_nonlinear_diffraction_tomography_master_theorem_with_2D_helmholtz`, which carries
`hnorm`. -/
theorem physical_master_theorem_with_2D_helmholtz
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    PhysicalMasterConclusion ν M B α_s k hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd δb ∧
    type_of% (nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz hk2) :=
  ⟨physical_master_theorem ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb,
    nonlinear_diffraction_tomography_2D_helmholtz_pillar_lipschitz hk2⟩

/-- **MASTER THEOREM WITH THE BOUNDED-CONTRAST 2D HELMHOLTZ PILLAR, PHYSICAL FAR-FIELD FORM.** The
conclusion of `physical_master_theorem`, together with Pillar 5 for bounded measurable contrasts
(`nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded`: forward problem for bounded passive
`L²` contrasts, 2D Rellich, and exterior-data and plane-wave far-field uniqueness on `S¹ × S¹` for
passive bounded measurable contrasts vanishing outside `D_ρ`, almost everywhere) at an independent
wavenumber `k2 > 0`. No `hnorm`, no masked spectra. -/
theorem physical_master_theorem_with_2D_bounded
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    PhysicalMasterConclusion ν M B α_s k hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd δb ∧
    type_of% (nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded hk2) :=
  ⟨physical_master_theorem ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb,
    nonlinear_diffraction_tomography_2D_helmholtz_pillar_bounded hk2⟩

end MathlibExt.Analysis.Scattering.PhysicalFarFieldMasterTheorem
