/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
public import MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND

/-!
# Data-only reconstruction for active and `L²` contrasts

`NovikovDataOnlyReconstruction3D` proves
`dataReconstruction … (farFieldData η) ξ₀ = 𝓕(1_X η)(ξ₀/2π)` for **passive** `η ∈ L^∞(X)`.
Passivity enters that proof at exactly one place: it gives the invertibility of `1 - V_k(η)`
(`isUnit_of_passive`), i.e. existence of the forward field. Everything downstream (Novikov's volume
equation, the `h`-equation, the data coefficients) needs only that invertibility and the threshold
`s > L k² ‖η‖_∞ / 2π`. This file removes passivity.

## Main results

Active bounded contrasts (any sign of `Im η`):

* `physical_diffraction_tomography_hEquation_3D_of_isUnit`, `dataCGO_eq_of_isUnit`,
  `norm_dataCGO_sub_fourier_le_of_isUnit`: the `NovikovHEquation3D` / NB-4 statements with the
  hypothesis `IsPassive η` replaced by non-resonance `IsUnit (1 - V_k η)`.
* `physical_diffraction_tomography_dataOnly_active_3D` (and `_sphere_`): for **every** `η ∈ L^∞(X)`
  at a non-resonant `k > 0`, the same data-only reconstruction and rate.
* `physical_diffraction_tomography_dataOnly_generic_3D`: for every `η ∈ L^∞(X)` there is a countable
  closed set `S` of real frequencies, finite in every bounded window (#782), such that the data-only
  reconstruction is exact at every `k > 0`, `k ∉ S`.
* `physical_diffraction_tomography_dataOnly_uniformBand_3D`: **uniformly** over the class
  `{η : ‖η‖₂ ≤ M, ‖η‖_∞ ≤ B}` and over the band `0 < k < k₀(R, M)` of #795, the reconstruction is
  exact and `‖dataCGO … s - 𝓕(1_X η)(ξ₀/2π)‖ ≤ L⁴ k² B² / (2πs - L k² B)` for all `s > L k² B / 2π`:
  one threshold and one rate for the whole class.

`L²` contrasts (the class `SupportedL2` of #773/#782):

* `l2FarFieldData k η`: the plane-wave far-field pattern of `η ∈ L²(X)`, read off the forward
  field of #749/#782 (`farFieldData` is its restriction to `L^∞(X)`).
* `exists_lInf_eq_of_ae_norm_le`: an `L²(X)` contrast that is essentially bounded by `B` is the
  image of an `L^∞(X)` contrast of norm `≤ B`.
* `physical_diffraction_tomography_dataOnly_L2_3D`: for every `η ∈ L²(X)` with `|η| ≤ B` a.e. and
  every non-resonant `k > 0` of `η` (in #782's sense, no sign condition), the data-only map applied
  to `l2FarFieldData k η` returns `𝓕η(ξ₀/2π)`, with rate in terms of `B`.
* `physical_diffraction_tomography_dataOnly_L2_uniformBand_3D`: the same uniformly over
  `{‖η‖₂ ≤ M, |η| ≤ B a.e.}` on the band `0 < k < k₀(R, M)`.

## Honest scope

* The `L²` results need an **essential bound** `B` on the contrast. For a genuinely unbounded
  `η ∈ L²(X)` the forward problem is solved (#782) but the data-only reconstruction is **not**
  proved here: the CGO step (`novikov_volume_equation`, Hähner's Faddeev solution) is a Neumann
  series with contraction constant `L k² ‖η‖_∞ / (2π s)`; it multiplies by `η` on `L²` of the
  torus, which is unbounded for unbounded `η`. Extending it needs `L^p` Carleman / Faddeev
  estimates for `η ∈ L^{3/2}` or `L²` (Jerison–Kenig, Chanillo type), which are not in Mathlib or
  in this repository. NOT ATTACKED.
* Exact data only; noise is the NS-1..NS-5 line (#809) and is not touched here.
* The resonance set of an active contrast is in general nonempty; the generic statement is off a
  countable set depending on `η`, and the only uniformity proved is the low band of #795.
* This is formalization of a known result (Novikov's data-only route), not new mathematics.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
open MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND

variable {X : Set R3} {R : ℝ}

/-! ### Section 1: the `h`-equation and the data-only value under non-resonance only -/

section NonResonant

/-- `physical_diffraction_tomography_hEquation_3D` with `IsPassive η` replaced by
non-resonance. -/
theorem physical_diffraction_tomography_hEquation_3D_of_isUnit {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ₀ : R3) :
    ∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      (∃ g : Fin 6 → R2 → ℂ, GrowthClass k R g ∧
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g) ∧
      (∀ g g' : Fin 6 → R2 → ℂ, GrowthClass k R g →
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g →
        GrowthClass k R g' →
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g' →
        ∀ i, g i =ᵐ[volume] g' i) ∧
      (∀ g : Fin 6 → R2 → ℂ, GrowthClass k R g →
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g →
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) =
          ((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
            ∑ i : Fin 6, ∫ ξ : R2, faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
              (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
                (((k ^ 2 : ℝ) : ℂ) * g i ξ)))) ∧
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
          cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) -
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  intro s hs hsb
  have hRL2 : 2 * R < L := by linarith
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hζ := cdot_cgoVec2_self ξ₀ k s
  obtain ⟨⟨V, hV, -⟩, -⟩ := novikov_volume_equation hX hR hXsub η hunit hadm hL hRL2 hsb
  refine ⟨⟨hSol k hX hR hXsub η V, growthClass_hSol hX hR hXsub η hunit V,
    hEquation_hSol hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η hunit V hV⟩,
    fun g g' hg hgE hg' hg'E i => ?_,
    fun g hg hgE => cgoScatteringTransform_eq_hEquation hk hX hR hXsub η hunit ξ₀ hs hL hRL hsb
      hr hrL hχ hχc hχs hχa hRa g hg hgE, ?_⟩
  · filter_upwards [hSol_unique hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η hunit
      hsb V hV g hg hgE i, hSol_unique hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η
      hunit hsb V hV g' hg' hg'E i] with ξ h1 h2
    rw [h1, h2]
  · exact ((physical_diffraction_tomography_3D hk hX hR hXsub hRL2).2.2.2.1 η ξ₀).2 s hs hsb

/-- **The data-only CGO value is `(k²)⁻¹ t_η`** above the threshold, for any non-resonant
bounded contrast (no passivity). -/
theorem dataCGO_eq_of_isUnit {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (hsb : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) := by
  obtain ⟨⟨g, hg, hgE⟩, huniq, ht, -⟩ := physical_diffraction_tomography_hEquation_3D_of_isUnit
    hk hX hR hXsub hL hRL hr hrL hχ hχc hχs hχa hRa η hunit ξ₀ s hs hsb
  rw [dataCGO, dite_eq_left_of_eq_true (eq_true hs),
    dataA₀_farFieldData hk hX hR hXsub η hunit (cdot_cgoVec2_self ξ₀ k s),
    dataB_farFieldData hk hX hR hXsub η hunit,
    solveCGO_eq hg hgE (fun g' hg' hg'E i => huniq g' g hg' hg'E hg hgE i), ht g hg hgE,
    dataPair_farFieldData hk hX hR hXsub η hunit (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_cgoVec2_self ξ₀ k s)]
  have hP : ∀ (i : Fin 6) (ξ : R2), dataPair k (farFieldData k hX hR hXsub η) (cgoVec1Neg ξ₀ k s)
      (faceVec k (faceIso i) ξ) = cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s)
        (faceVec k (faceIso i) ξ) := fun i ξ =>
    dataPair_farFieldData hk hX hR hXsub η hunit (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ)
  simp only [hP]
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hk2, one_mul]

/-- **Rate** for a non-resonant bounded contrast (no passivity). -/
theorem norm_dataCGO_sub_fourier_le_of_isUnit {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L)
    {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (hsb : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  rw [dataCGO_eq_of_isUnit hk hX hR hXsub hL hRL hr hrL hχ hχc hχs hχa hRa η hunit ξ₀ hs hsb]
  exact (physical_diffraction_tomography_hEquation_3D_of_isUnit hk hX hR hXsub hL hRL hr hrL hχ
    hχc hχs hχa hRa η hunit ξ₀ s hs hsb).2.2.2

/-- The rate `L⁴ k² e² / (2πs - L k² e)` is monotone in `e` below the threshold. -/
theorem rate_le_of_le {L k s e B : ℝ} (hL : 0 < L) (he : 0 ≤ e) (heB : e ≤ B)
    (hsB : L * k ^ 2 * B / (2 * Real.pi) < s) :
    L ^ 4 * k ^ 2 * e ^ 2 / (2 * Real.pi * s - L * k ^ 2 * e) ≤
      L ^ 4 * k ^ 2 * B ^ 2 / (2 * Real.pi * s - L * k ^ 2 * B) := by
  have hpi := Real.pi_pos
  have hB : L * k ^ 2 * B < 2 * Real.pi * s := by
    rw [div_lt_iff₀ (by positivity)] at hsB; linarith
  have hkB : L * k ^ 2 * e ≤ L * k ^ 2 * B :=
    mul_le_mul_of_nonneg_left heB (by positivity)
  refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
  have : e ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ he heB 2
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- The threshold `L k² e / 2π` is monotone in `e`. -/
theorem threshold_lt_of_le {L k s e B : ℝ} (hL : 0 < L) (heB : e ≤ B)
    (hsB : L * k ^ 2 * B / (2 * Real.pi) < s) : L * k ^ 2 * e / (2 * Real.pi) < s := by
  refine lt_of_le_of_lt ?_ hsB
  have hpi := Real.pi_pos
  gcongr

/-- **DATA-ONLY RECONSTRUCTION FOR ACTIVE BOUNDED CONTRASTS.** Same parameters as
`physical_diffraction_tomography_dataOnly_3D`, but `η ∈ L^∞(X)` is arbitrary (any sign of
`Im η`) and `k` is non-resonant for it. Then the `s`-family of data-only values converges to
`𝓕(1_X η)(ξ₀/2π)` with the explicit rate, and `dataReconstruction` returns that value. -/
theorem physical_diffraction_tomography_dataOnly_active_3D {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ₀ : R3) :
    Tendsto (dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀) atTop
        (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀))) ∧
      (∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
            FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
      dataReconstruction k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ =
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) := by
  have hrate : ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := fun s hs hsb =>
    norm_dataCGO_sub_fourier_le_of_isUnit hk hX hR hXsub hL hRL hr hrL hχ hχc hχs hχa hRa η
      hunit ξ₀ hs hsb
  have hlim : Tendsto (dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀) atTop
      (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_rate L k ‖η‖)
    filter_upwards [eventually_gt_atTop 0,
      eventually_gt_atTop (L * k ^ 2 * ‖η‖ / (2 * Real.pi))] with s hs hsb
    exact hrate s hs hsb
  exact ⟨hlim, hrate, hlim.limUnder_eq⟩

/-- **Active contrasts, measurable data on `S² × S²`.** -/
theorem physical_diffraction_tomography_dataOnly_active_sphere_3D {k : ℝ} (hk : 0 < k)
    (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (A : R3 → R3 → ℂ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → A ω θ = farFieldData k hX hR hXsub η ω θ)
    (ξ₀ : R3) :
    dataReconstruction k R hL a χ A ξ₀ =
      FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) := by
  rw [dataReconstruction_congr hk hL a χ hA ξ₀]
  exact (physical_diffraction_tomography_dataOnly_active_3D hk hR hL hRL hr hrL hχ hχc hχs hχa
    hRa hX hXsub η hunit ξ₀).2.2

/-- **Generic frequency, any bounded contrast.** For every `η ∈ L^∞(X)` there is a countable
closed set `S` of real frequencies, finite in every bounded window, such that the data-only
reconstruction is exact at every `k > 0` outside `S`. -/
theorem physical_diffraction_tomography_dataOnly_generic_3D (hR : 0 < R) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    ∃ S : Set ℝ, S.Countable ∧ IsClosed S ∧ (∀ ρ : ℝ, (S ∩ closedBall 0 ρ).Finite) ∧
      ∀ k : ℝ, 0 < k → k ∉ S → ∀ {L : ℝ} (hL : 0 < L), 4 * R < L → ∀ {r : ℝ}, 0 < r →
        r < L / 2 → ∀ {χ : R3 → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
        tsupport χ ⊆ ball 0 r → ∀ {a : ℝ}, (∀ y ∈ openCube a, χ y = 1) → 2 * R < a →
        ∀ ξ₀ : R3, dataReconstruction k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ =
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) := by
  refine ⟨realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η),
    countable_realResonanceSet hX hR hXsub _, isClosed_realResonanceSet hX hR hXsub _,
    finite_realResonanceSet_inter_closedBall hX hR hXsub _, ?_⟩
  intro k hk hkS L hL hRL r hr hrL χ hχ hχc hχs a hχa hRa ξ₀
  exact (physical_diffraction_tomography_dataOnly_active_3D hk hR hL hRL hr hrL hχ hχc hχs hχa
    hRa hX hXsub η (isUnit_of_not_mem_realResonanceSet hX hR hXsub _ hkS) ξ₀).2.2

/-- **Uniform over a class, on #795's band.** For every `k` with `0 < k < k₀(R, M)` and every
`η ∈ L^∞(X)` with `‖η‖₂ ≤ M` and `‖η‖_∞ ≤ B` (any sign): exact reconstruction, and for all
`s > L k² B / 2π` the class-uniform rate `L⁴ k² B² / (2πs - L k² B)`. -/
theorem physical_diffraction_tomography_dataOnly_uniformBand_3D {k : ℝ} (hk : 0 < k)
    (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) {M B : ℝ} (hM : 0 ≤ M)
    (hkM : k < uniformBandRadius R M) (η : LInfR3 X)
    (hη2 : ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ M) (hηB : ‖η‖ ≤ B) (ξ₀ : R3) :
    dataReconstruction k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ =
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * B / (2 * Real.pi) < s →
        ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
            FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
          L ^ 4 * k ^ 2 * B ^ 2 / (2 * Real.pi * s - L * k ^ 2 * B) := by
  have hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) :=
    isUnit_one_sub_helmholtzVolumeBilin_of_norm_le hX hR hXsub _ hη2
      (sq_mul_lt_one_of_abs_lt hM (by rw [abs_of_pos hk]; exact hkM))
  obtain ⟨-, hrate, hrec⟩ := physical_diffraction_tomography_dataOnly_active_3D hk hR hL hRL hr
    hrL hχ hχc hχs hχa hRa hX hXsub η hunit ξ₀
  refine ⟨hrec, fun s hs hsB => ?_⟩
  exact (hrate s hs (threshold_lt_of_le hL hηB hsB)).trans
    (rate_le_of_le hL (norm_nonneg _) hηB hsB)

/-- The `L²` norm of the zero extension is at most `√(4πR³/3) ‖η‖_∞`. -/
theorem norm_lInfToSupportedL2_le (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖ :=
  norm_contrastExtL2_le hX hR hXsub η

/-- **Uniform over an `L^∞` ball.** On the band `0 < k < k₀(R, √(4πR³/3) B)`, every
`η ∈ L^∞(X)` with `‖η‖_∞ ≤ B` is reconstructed exactly from its far field, with the uniform
rate of `physical_diffraction_tomography_dataOnly_uniformBand_3D`. -/
theorem physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D {k : ℝ} (hk : 0 < k)
    (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) {B : ℝ} (hB : 0 ≤ B)
    (hkB : k < uniformBandRadius R (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * B)) (η : LInfR3 X)
    (hηB : ‖η‖ ≤ B) (ξ₀ : R3) :
    dataReconstruction k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ =
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * B / (2 * Real.pi) < s →
        ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
            FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
          L ^ 4 * k ^ 2 * B ^ 2 / (2 * Real.pi * s - L * k ^ 2 * B) :=
  physical_diffraction_tomography_dataOnly_uniformBand_3D hk hR hL hRL hr hrL hχ hχc hχs hχa hRa
    hX hXsub (by positivity) hkB η
    ((norm_lInfToSupportedL2_le hX hR hXsub η).trans
      (mul_le_mul_of_nonneg_left hηB (Real.sqrt_nonneg _))) hηB ξ₀

end NonResonant

/-! ### Section 2: `L²` contrasts -/

section L2

/-- The plane-wave far-field pattern `A(ω; θ)` of an `L²(X)` contrast at `k`, read off the forward
field of #749/#782. -/
def l2FarFieldData (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (ω θ : R3) : ℂ :=
  farFieldAmplitude3D k η (totalField k hX hR hXsub η θ) ω

theorem farFieldData_eq_l2FarFieldData (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    farFieldData k hX hR hXsub η = l2FarFieldData k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) :=
  rfl

/-- An element of `L²_X` vanishes a.e. off `X`. -/
theorem ae_eq_zero_off (hX : MeasurableSet X) (η : SupportedL2 X hX) :
    ∀ᵐ y ∂(volume : Measure R3), y ∉ X → ((η : L2R 3) : R3 → ℂ) y = 0 := by
  have h := spatialProj_apply_of_mem_supportedL2 X hX η
  have h1 : ((spatialProj X hX (η : L2R 3) : L2R 3) : R3 → ℂ) =ᵐ[volume]
      X.indicator ((η : L2R 3) : R3 → ℂ) :=
    ((Lp.memLp (η : L2R 3)).indicator hX.nullMeasurableSet).coeFn_toLp
  rw [h] at h1
  filter_upwards [h1] with y hy hyX
  rw [hy, Set.indicator_of_notMem hyX]

/-- **An essentially bounded `L²` contrast comes from `L^∞`.** -/
theorem exists_lInf_eq_of_ae_norm_le (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) : R3 → ℂ) y‖ ≤ B) :
    ∃ η' : LInfR3 X, lInfToSupportedL2 hX hR hXsub η' = η ∧ ‖η'‖ ≤ B := by
  have hmeas : AEStronglyMeasurable ((η : L2R 3) : R3 → ℂ) ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict
  have hmem : MemLp ((η : L2R 3) : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) :=
    memLp_top_of_bound hmeas B hB
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · apply Subtype.ext
    rw [lInfToSupportedL2_coe]
    apply Lp.ext
    have hc := hmem.coeFn_toLp
    have hoff := ae_eq_zero_off hX η
    rw [Filter.EventuallyEq, ae_restrict_iff' hX] at hc
    filter_upwards [contrastExtL2_coeFn hX hR hXsub (hmem.toLp _), hc, hoff] with y h1 h2 h3
    rw [h1, contrastExt]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, h2 hy]
    · rw [Set.indicator_of_notMem hy, h3 hy]
  · have he : eLpNorm ((η : L2R 3) : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) ≤
        ENNReal.ofReal B := by
      rw [eLpNorm_exponent_top hmeas]
      exact eLpNormEssSup_le_of_ae_bound hB
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hB0 he

/-- The Fourier transform of `1_X η'` equals that of the `L²` contrast it represents. -/
theorem fourier_contrastExt_eq (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η' : LInfR3 X) (ξ : R3) :
    FourierTransform.fourier (contrastExt X η') ξ =
      FourierTransform.fourier
        (((lInfToSupportedL2 hX hR hXsub η' : SupportedL2 X hX) : L2R 3) : R3 → ℂ) ξ := by
  have h := contrastExtL2_coeFn hX hR hXsub η'
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [lInfToSupportedL2_coe, hy]

/-- **DATA-ONLY RECONSTRUCTION FOR `L²` CONTRASTS (essentially bounded).** For every
`η ∈ L²(X)` with `|η| ≤ B` a.e. on `X` (any sign of `Im η`) and every `k > 0` outside the
resonance set of #782, the data-only map applied to the `L²` far-field pattern returns
`𝓕η(ξ₀/2π)`, and the `s`-family converges at the rate `L⁴ k² B² / (2πs - L k² B)` for all
`s > L k² B / 2π`. -/
theorem physical_diffraction_tomography_dataOnly_L2_3D {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) : R3 → ℂ) y‖ ≤ B)
    (hkS : k ∉ realResonanceSet hX hR hXsub η) (ξ₀ : R3) :
    dataReconstruction k R hL a χ (l2FarFieldData k hX hR hXsub η) ξ₀ =
        FourierTransform.fourier ((η : L2R 3) : R3 → ℂ) ((2 * Real.pi)⁻¹ • ξ₀) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * B / (2 * Real.pi) < s →
        ‖dataCGO k R hL a χ (l2FarFieldData k hX hR hXsub η) ξ₀ s -
            FourierTransform.fourier ((η : L2R 3) : R3 → ℂ) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
          L ^ 4 * k ^ 2 * B ^ 2 / (2 * Real.pi * s - L * k ^ 2 * B) := by
  obtain ⟨η', rfl, hη'⟩ := exists_lInf_eq_of_ae_norm_le hX hR hXsub η hB0 hB
  rw [← farFieldData_eq_l2FarFieldData, ← fourier_contrastExt_eq hX hR hXsub η']
  obtain ⟨-, hrate, hrec⟩ := physical_diffraction_tomography_dataOnly_active_3D hk hR hL hRL hr
    hrL hχ hχc hχs hχa hRa hX hXsub η' (isUnit_of_not_mem_realResonanceSet hX hR hXsub _ hkS) ξ₀
  exact ⟨hrec, fun s hs hsB => (hrate s hs (threshold_lt_of_le hL hη' hsB)).trans
    (rate_le_of_le hL (norm_nonneg _) hη' hsB)⟩

/-- **`L²` contrasts, generic frequency:** for every essentially bounded `η ∈ L²(X)` the data-only
reconstruction is exact at every `k > 0` outside a countable closed set, finite in every bounded
window. -/
theorem physical_diffraction_tomography_dataOnly_L2_generic_3D (hR : 0 < R)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) : R3 → ℂ) y‖ ≤ B) :
    ∃ S : Set ℝ, S.Countable ∧ IsClosed S ∧ (∀ ρ : ℝ, (S ∩ closedBall 0 ρ).Finite) ∧
      ∀ k : ℝ, 0 < k → k ∉ S → ∀ {L : ℝ} (hL : 0 < L), 4 * R < L → ∀ {r : ℝ}, 0 < r →
        r < L / 2 → ∀ {χ : R3 → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
        tsupport χ ⊆ ball 0 r → ∀ {a : ℝ}, (∀ y ∈ openCube a, χ y = 1) → 2 * R < a →
        ∀ ξ₀ : R3, dataReconstruction k R hL a χ (l2FarFieldData k hX hR hXsub η) ξ₀ =
          FourierTransform.fourier ((η : L2R 3) : R3 → ℂ) ((2 * Real.pi)⁻¹ • ξ₀) := by
  refine ⟨realResonanceSet hX hR hXsub η, countable_realResonanceSet hX hR hXsub _,
    isClosed_realResonanceSet hX hR hXsub _, finite_realResonanceSet_inter_closedBall hX hR hXsub _,
    ?_⟩
  intro k hk hkS L hL hRL r hr hrL χ hχ hχc hχs a hχa hRa ξ₀
  exact (physical_diffraction_tomography_dataOnly_L2_3D hk hR hL hRL hr hrL hχ hχc hχs hχa hRa
    hX hXsub η hB0 hB hkS ξ₀).1

/-- **`L²` contrasts, uniform on #795's band:** for `0 < k < k₀(R, M)`, every `η ∈ L²(X)` with
`‖η‖₂ ≤ M` and `|η| ≤ B` a.e. is reconstructed exactly from its far field, with one threshold and
one rate for the whole class. -/
theorem physical_diffraction_tomography_dataOnly_L2_uniformBand_3D {k : ℝ} (hk : 0 < k)
    (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) {M B : ℝ} (hM : 0 ≤ M)
    (hB0 : 0 ≤ B) (hkM : k < uniformBandRadius R M) (η : SupportedL2 X hX) (hη2 : ‖η‖ ≤ M)
    (hB : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) : R3 → ℂ) y‖ ≤ B)
    (ξ₀ : R3) :
    dataReconstruction k R hL a χ (l2FarFieldData k hX hR hXsub η) ξ₀ =
        FourierTransform.fourier ((η : L2R 3) : R3 → ℂ) ((2 * Real.pi)⁻¹ • ξ₀) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * B / (2 * Real.pi) < s →
        ‖dataCGO k R hL a χ (l2FarFieldData k hX hR hXsub η) ξ₀ s -
            FourierTransform.fourier ((η : L2R 3) : R3 → ℂ) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
          L ^ 4 * k ^ 2 * B ^ 2 / (2 * Real.pi * s - L * k ^ 2 * B) :=
  physical_diffraction_tomography_dataOnly_L2_3D hk hR hL hRL hr hrL hχ hχc hχs hχa hRa hX hXsub
    η hB0 hB (not_not_intro (isUnit_one_sub_helmholtzVolumeBilin_of_norm_le hX hR hXsub η hη2
      (sq_mul_lt_one_of_abs_lt hM (by rw [abs_of_pos hk]; exact hkM)))) ξ₀

end L2

end MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D
