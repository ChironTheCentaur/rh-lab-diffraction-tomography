/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
public import MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D

/-!
# Choice-free limited-aperture pointwise and spatial `L²` reconstruction (3D, rung AF3b)

`NoisyDataOnlyLimitedAperture3D` (#858) reconstructs `𝓕(1_X η)(ξ₀/2π)` from noisy far-field data
`A` read only on open caps `C₁ × C₂ = (B(p₁, ε₁) ∩ S²) × (B(p₂, ε₂) ∩ S²)`. It does so through
two choice-based steps: `capFit` (a contrast selected to fit the caps) and `dataRecon` (an
admissible solution selected from an existence proof). This file replaces **both** steps by
the explicit maps of AF3a and AF1b/AF2, and upgrades the result to the full spatial contrast
in `L²(ℝ³)`.

## The maps

* **Continued noise level.** `δ_c = capContinueRate δ` (AF3a). It is strictly positive for
  `δ > 0` (`capContinueRate_pos`) and tends to `0`, so `δ_c → 0⁺` as `δ → 0⁺`
  (`tendsto_capContinueRate_nhdsGT`).
* **Pointwise.** `capDataReconChoiceFree … δ n A` is AF1b's `dataReconChoiceFree` at noise level
  `δ_c`, applied to the continued datum `capContinue δ A` (AF3a).
* **Spatial.** `capSpatialReconChoiceFree … δ F m n A` is AF2's `spatialReconChoiceFree` at noise
  level `δ_c`, applied to `capContinue δ A`. Its frequency estimator at a cell centre `ζ` is the
  pointwise reconstruction at `ξ₀ = 2πζ` (`pointEst_capContinue`).
* **Schedule.** AF1a's schedule at the continued level: `s = capSched δ = max (t(δ_c), 1)`,
  `Ξ = s²`; for the spatial field also AF2's cutoff `F = cutF α S_H γ` and mesh
  `m = cutM R M X F γ`.

No definition in this file selects anything from an existence proof (see the honest scope for
what the upstream definitions still select).

## Main results

* `capDataReconChoiceFree_congr`, `capSpatialReconChoiceFree_congr`: both reconstructions read
  `A` only on `C₁ × C₂`.
* `measurable_uncurry_capContinue`: the continued datum is measurable for **every** `A`, so no
  measurability of the data is assumed anywhere.
* `exists_norm_capDataReconChoiceFree_sub_fourier_le` (**fixed `δ`**): for `0 < δ ≤ 1` with
  `δ_c ≤ 1`, on every grid finer than some `n₀`, the error is at most AF1b's bound
  `ptErr(δ_c)`.
* `tendsto_capDataReconChoiceFree_sub_fourier` (**headline, pointwise**): for every `γ > 0` and
  all small `δ > 0`, `|capDataReconChoiceFree(A δ) - 𝓕(1_X η)(ξ₀/2π)| ≤ γ` for `n ≥ n₀(δ)`.
* `exists_norm_capSpatialReconChoiceFree_sub_le` (**fixed `δ`**): AF2's Plancherel bound with
  `gridErr(δ_c)`.
* `tendsto_capSpatialReconChoiceFree_sub`, `tendsto_eLpNorm_capSpatialReconChoiceFree_sub`
  (**headline, spatial**): `(∫ ‖u_rec - 1_X η‖²)^{1/2} ≤ γ` and `eLpNorm (u_rec - 1_X η) 2 ≤ γ`
  for all small `δ > 0` and `n ≥ n₀(δ)`, from noisy open-cap data alone.
* `choiceFree_limitedAperture_capstone`: cap locality, pointwise convergence and spatial
  `L²(ℝ³)` convergence together.

## Honest scope

* **`n₀` is not explicit.** It is AF1b's grid size (for the spatial field the largest over the
  `(m + 1)³` cell centres). It comes from uniform continuity and depends on `η`; an explicit
  modulus is NOT ATTACKED.
* **The `δ`-threshold is not explicit.** "All small `δ`" combines `δ_c → 0` with AF1a's
  thresholds on `t(δ_c)`. A rate in `δ` for the composed map is NOT ATTACKED; it would compose
  AF1a's `ω` with the very slow `capContinueRate` (Hölder exponent `κ₁κ₂`, doubly exponential
  constant).
* **A priori parameters.** The maps use the a priori data `k, R, M, X, L, χ, a` and (spatially)
  `α, S_H` through AF1b's `trueHBound`, `trueResid`, `noiseErr` and AF2's `cutF`, `cutM`, as in
  AF1b/AF2. The `H^α` bound is a hypothesis. Nondegeneracy `M > 0`, `|X| > 0`, `a > 10R` is
  AF1b's.
* **"Choice-free" means: no data-dependent selection.** The source of this file contains no
  choice operator, and both choice-based steps of #858 (`capFit`, `dataRecon`) are gone.
  Transitively the definitions still reach a choice operator in two kinds of places:
  Mathlib's foundations (`Real.pi`, `sSup` on `ℝ`, the Bochner integral and `L²` classes,
  `tsum`, `fderivWithin`, the floor on `ℝ`), and the CGO frame `cgoFrame ξ₀` of
  `FaddeevCGOInversion3D`, selected from the existence proof `exists_cgoFrame ξ₀` and used by
  AF1b's coefficients (`cgoVec2`, `cgoVec1Neg`). That frame depends only on `ξ₀`, not on the
  data or on `η`.
  Replacing it by an explicit frame is NOT ATTACKED. `#print axioms` lists `Classical.choice`,
  and the proofs use choice freely.
* **The spatial field is an `L²` class**, as in AF2. The continued datum is compared with the far
  field only on `S² × S²`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D
open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D
open MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
open MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D

/-! ### Section 1: the continued noise level -/

section Level

theorem rateCc_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 < rateCc k hR M := by
  have := coeffBound_nonneg hk hR hM
  unfold rateCc
  positivity

theorem contConst_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M Cc : ℝ} (hM : 0 ≤ M)
    (hCc : 0 < Cc) : 0 < contConst k hR M Cc := by
  have h1 := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have h2 := totalOpBound_pos hk hR hM
  have h3 := stripConst_pos k R
  have h4 : 0 < polyStrip k R Cc := by unfold polyStrip; positivity
  unfold contConst farFieldFunctionalBound
  positivity

theorem capContArcErr_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) :
    0 < capContArcErr k hR M ε₁ ε₂ δ := by
  have hA := approxErr_nonneg hk hR hM (schedDeg k R δ)
  have hC := rateCc_pos hk hR hM
  have hB := coeffBound_nonneg hk hR hM
  have hh : 0 < schedStep ε₁ ε₂ δ :=
    lt_min (lt_min hδ (by norm_num)) (div_pos (lt_min hε₁ hε₂) (by norm_num))
  unfold capContArcErr
  positivity

/-- **The continued noise level is strictly positive** for `δ > 0`. -/
theorem capContinueRate_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) :
    0 < capContinueRate k hR M ε₁ ε₂ δ := by
  have hC := contConst_pos hk hR hM (rateCc_pos hk hR hM)
  have hE := capContArcErr_pos hk hR hM hε₁ hε₂ hδ
  unfold capContinueRate holderStep
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hE _)
    (Real.rpow_pos_of_pos hC _)) _) (Real.rpow_pos_of_pos hC _)

/-- **`δ_c → 0⁺` as `δ → 0⁺`.** -/
theorem tendsto_capContinueRate_nhdsGT {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    Tendsto (capContinueRate k hR M ε₁ ε₂) (𝓝[>] 0) (𝓝[>] 0) := by
  have e : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_capContinueRate hR M hε₁ hε₂,
    e.mono fun _ hδ => capContinueRate_pos hk hR hM hε₁ hε₂ hδ⟩

/-- **The continued datum is measurable for every data `A`.** -/
theorem measurable_uncurry_capContinue (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (p₁ p₂ : R3)
    (ε₁ ε₂ δ : ℝ) (A : R3 → R3 → ℂ) :
    Measurable (Function.uncurry (capContinue k hR M p₁ p₂ ε₁ ε₂ δ A)) :=
  measurable_uncurry_capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ _ A

theorem capContinue_congr (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) {p₁ p₂ : R3} {ε₁ ε₂ : ℝ}
    (δ : ℝ) {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ) :
    capContinue k hR M p₁ p₂ ε₁ ε₂ δ A = capContinue k hR M p₁ p₂ ε₁ ε₂ δ A' :=
  capContinueChoiceFree_congr k R _ hAA

/-- **AF1a's schedule at the continued noise level:** `s = max (t(δ_c), 1)`,
`δ_c = capContinueRate δ`. The reconstructions use `s` and `Ξ = s²`. -/
def capSched (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : ℝ :=
  max (choiceT (capContinueRate k hR M ε₁ ε₂ δ)) 1

theorem capSched_pos (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) :
    0 < capSched k hR M ε₁ ε₂ δ := by
  unfold capSched
  exact lt_max_of_lt_right one_pos

end Level

/-! ### Section 2: AF1a's schedule, uniformly in the data -/

section Schedule

variable {R : ℝ}

/-- AF1a's schedule `s = max (t(δ), 1)`, `Ξ = s²` meets AF1b's parameter conditions for all
small `δ > 0`. -/
theorem eventually_sched_admissible (k L M : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧ L * k ^ 2 * M / Real.pi ≤ max (choiceT δ) 1 ∧
      k / Real.pi ≤ max (choiceT δ) 1 ^ 2 := by
  have e1 := tendsto_choiceT.eventually (eventually_ge_atTop (choiceT₀ k L M))
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
  filter_upwards [e1, e4, e5] with δ h1 hδ hδ1
  have hmax : max (choiceT δ) 1 = choiceT δ := max_eq_left ((one_le_choiceT₀ k L M).trans h1)
  have hsM : L * k ^ 2 * M / Real.pi ≤ max (choiceT δ) 1 := by
    rw [hmax]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have hkπ : k / Real.pi ≤ max (choiceT δ) 1 := by
    rw [hmax]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans h1
  have h1' : 1 ≤ max (choiceT δ) 1 := le_max_right _ _
  exact ⟨hδ, hδ1, hsM, hkπ.trans (by nlinarith)⟩

/-- **AF1b's error bound under AF1a's schedule tends to zero** (data-free form): for every
`γ > 0` and all small `δ > 0`, `ptErr(s(δ), s(δ)², δ) < γ`. -/
theorem eventually_ptErr_sched_lt {k : ℝ} (hk : 0 < k) (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (X : Set R3) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (h10 : 10 * R < a) {Cχ : ℝ}
    (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ptErr k a R hR M X hL χ
      (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2) δ ξ₀ <
        γ := by
  have hRa : 2 * R < a := by linarith
  have hCχ : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  have e1 := tendsto_choiceT.eventually (eventually_ge_atTop (choiceT₀ k L M))
  have e6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 48 * omega k a R hR M X L r Cχ ξ₀ δ < γ := by
    have h := (tendsto_omega hk hR hM.le X hL hr.le hCχ ξ₀ h10).const_mul 48
    rw [mul_zero] at h
    exact h.eventually (eventually_lt_nhds hγ)
  filter_upwards [eventually_sched_admissible k L M, e1, e6] with δ hS h1 h6
  obtain ⟨hδ, -, hsM, hΞ⟩ := hS
  have hmax : max (choiceT δ) 1 = choiceT δ := max_eq_left ((one_le_choiceT₀ k L M).trans h1)
  have hb := reconErrBound_le_omegaSX hk hR hM.le X ξ₀ (lt_max_of_lt_right one_pos) hL hsM hr
    hrL hχ hχc hχs hRa hΔ hD hΞ hδ
  have homega : omegaSX k a R hR M X L r Cχ ξ₀ (max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2) δ =
      omega k a R hR M X L r Cχ ξ₀ δ := by
    unfold omega; rw [hmax]
  unfold ptErr
  linarith

end Schedule

/-! ### Section 3: the choice-free pointwise reconstruction from cap data -/

section Pointwise

variable {X : Set R3} {R : ℝ}

/-- **The choice-free limited-aperture reconstruction** of `𝓕(1_X η)(ξ₀/2π)`: AF1b's
`dataReconChoiceFree` at the continued noise level `δ_c = capContinueRate δ`, applied to the
continued datum `capContinue δ A` (parameters `s`, `Ξ`, grid resolution `n`). -/
def capDataReconChoiceFree (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ) (n : ℕ)
    (A : R3 → R3 → ℂ) : ℂ :=
  dataReconChoiceFree k a R hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
    (trueResid k a R hR M X hL χ ξ₀ hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) (capContinueRate k hR M ε₁ ε₂ δ)))
    (uniformCut k (dirBound k Ξ ξ₀ s) (capContinueRate k hR M ε₁ ε₂ δ)) n
    (capContinue k hR M p₁ p₂ ε₁ ε₂ δ A)

/-- **Open-cap locality:** the reconstruction reads `A` only on `C₁ × C₂`. -/
theorem capDataReconChoiceFree_congr (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) {p₁ p₂ : R3}
    {ε₁ ε₂ : ℝ} (δ : ℝ) (n : ℕ) {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ) :
    capDataReconChoiceFree k a R hR M X hL χ ξ₀ hs Ξ p₁ p₂ ε₁ ε₂ δ n A =
      capDataReconChoiceFree k a R hR M X hL χ ξ₀ hs Ξ p₁ p₂ ε₁ ε₂ δ n A' := by
  unfold capDataReconChoiceFree
  rw [capContinue_congr k hR M δ hAA]

/-- **HEADLINE (fixed noise level).** For a passive contrast `‖η‖_∞ ≤ M` (`M > 0`, `|X| > 0`)
and data `A` within `δ ∈ (0, 1]` of its far field **on the open caps only** (no measurability,
nothing off the caps), with `δ_c = capContinueRate δ ≤ 1` and AF1b's parameter conditions on
`s`, `Ξ`: on every grid finer than some `n₀`, the error is at most AF1b's bound `ptErr(δ_c)`. -/
theorem exists_norm_capDataReconChoiceFree_sub_fourier_le {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc1 : capContinueRate k hR M ε₁ ε₂ δ ≤ 1) {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖capDataReconChoiceFree k a R hR M X hL χ ξ₀ hs Ξ p₁ p₂ ε₁ ε₂ δ n A -
          𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        ptErr k a R hR M X hL χ hs Ξ (capContinueRate k hR M ε₁ ε₂ δ) ξ₀ :=
  exists_norm_dataReconChoiceFree_sub_fourier_le hk hX hR hXsub hM hvol η hp hηM ξ₀ hs hL hRL
    hsM hr hrL hχ hχc hχs hχa hRa hΞ (measurable_uncurry_capContinue k hR M p₁ p₂ ε₁ ε₂ δ A)
    (capContinueRate_pos hk hR hM.le hε₁ hε₂ hδ) hc1
    (norm_capContinueChoiceFree_sub_le hk hX hR hXsub hM.le η hp hηM hq₁ hq₂ hε₁ hε₂ hδ hδ1 hA)

/-- **HEADLINE (pointwise convergence from open-cap data).** For cutoff cubes `a > 10R`,
`M > 0`, `|X| > 0`, and **any** family `A δ` (no measurability) within `δ` of the far field on
the open caps `C₁ × C₂`, with AF1a's schedule at the continued level, `s = capSched δ`,
`Ξ = s²`: for every `γ > 0`, for all small `δ > 0` the choice-free reconstruction is within
`γ` of `𝓕(1_X η)(ξ₀/2π)` on every grid finer than some `n₀(δ)`. -/
theorem tendsto_capDataReconChoiceFree_sub_fourier {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M)
    (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {A : ℝ → R3 → R3 → ℂ}
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖capDataReconChoiceFree k a R hR M X hL χ ξ₀ (capSched_pos k hR M ε₁ ε₂ δ)
          (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ n (A δ) -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤ γ := by
  intro γ hγ
  have hc := tendsto_capContinueRate_nhdsGT hk hR hM.le hε₁ hε₂
  have e1 := hc.eventually (eventually_sched_admissible k L M)
  have e2 := hc.eventually
    (eventually_ptErr_sched_lt hk hR hM X ξ₀ hL hr hrL hχ hχc hχs h10 hΔ hD hγ)
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
  filter_upwards [e1, e2, e3, e4] with δ h1 h2 hδ hδ1
  obtain ⟨-, hc1, hsM, hΞ⟩ := h1
  obtain ⟨n₀, hn₀⟩ := exists_norm_capDataReconChoiceFree_sub_fourier_le hk hX hR hXsub hM hvol η
    hp hηM ξ₀ (capSched_pos k hR M ε₁ ε₂ δ) hL hRL hsM hr hrL hχ hχc hχs hχa (by linarith) hΞ
    hq₁ hq₂ hε₁ hε₂ hδ hδ1 hc1 (hA δ hδ)
  exact ⟨n₀, fun n hn => (hn₀ n hn).trans h2.le⟩

end Pointwise

/-! ### Section 4: the choice-free spatial `L²(ℝ³)` reconstruction from cap data -/

section Spatial

variable {X : Set R3} {R : ℝ}

/-- **The choice-free limited-aperture spatial reconstruction** of the contrast in `L²(ℝ³)`:
AF2's `spatialReconChoiceFree` at the continued noise level `δ_c = capContinueRate δ`, applied
to `capContinue δ A` (frequency cutoff `F`, frequency grid `(m + 1)³`, AF1b grid `n`). -/
def capSpatialReconChoiceFree (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ F : ℝ)
    (m n : ℕ) (A : R3 → R3 → ℂ) : L2R 3 :=
  spatialReconChoiceFree k a R hR M X hL χ hs Ξ (capContinueRate k hR M ε₁ ε₂ δ) F m n
    (capContinue k hR M p₁ p₂ ε₁ ε₂ δ A)

/-- The frequency estimator of the spatial reconstruction at a cell centre `ζ` is the pointwise
reconstruction at `ξ₀ = 2πζ`. -/
theorem pointEst_capContinue (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    (n : ℕ) (A : R3 → R3 → ℂ) (ζ : R3) :
    pointEst k a R hR M X hL χ hs Ξ (capContinueRate k hR M ε₁ ε₂ δ) n
        (capContinue k hR M p₁ p₂ ε₁ ε₂ δ A) ζ =
      capDataReconChoiceFree k a R hR M X hL χ ((2 * Real.pi) • ζ) hs Ξ p₁ p₂ ε₁ ε₂ δ n A :=
  rfl

/-- **Open-cap locality:** the spatial reconstruction reads `A` only on `C₁ × C₂`. -/
theorem capSpatialReconChoiceFree_congr (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) {p₁ p₂ : R3} {ε₁ ε₂ : ℝ}
    (δ F : ℝ) (m n : ℕ) {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ) :
    capSpatialReconChoiceFree k a R hR M X hL χ hs Ξ p₁ p₂ ε₁ ε₂ δ F m n A =
      capSpatialReconChoiceFree k a R hR M X hL χ hs Ξ p₁ p₂ ε₁ ε₂ δ F m n A' := by
  unfold capSpatialReconChoiceFree
  rw [capContinue_congr k hR M δ hAA]

/-- **HEADLINE (spatial, fixed noise level).** Under the hypotheses of
`exists_norm_capDataReconChoiceFree_sub_fourier_le` and the `H^α` bound
`∫ ‖ζ‖^{2α} ‖𝓕(1_X η)‖² ≤ S_H²`: for every cutoff `F > 0` and frequency grid `(m + 1)³` there
is `n₀` such that for all `n ≥ n₀`,
`‖u_rec - 1_X η‖_{L²} ≤ √(4π/3) (gridErr(δ_c) + Lip · 2F/(m+1)) F^{3/2} + S_H/F^α`. -/
theorem exists_norm_capSpatialReconChoiceFree_sub_le {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc1 : capContinueRate k hR M ε₁ ε₂ δ ≤ 1) {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {F : ℝ} (hF : 0 < F) (m : ℕ) {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖capSpatialReconChoiceFree k a R hR M X hL χ hs Ξ p₁ p₂ ε₁ ε₂ δ F m n A -
          (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤
        Real.sqrt (4 * Real.pi / 3) *
            (gridErr k a R hR M X hL χ hs Ξ (capContinueRate k hR M ε₁ ε₂ δ) F m +
              fourierLip R X η * (2 * F / (m + 1))) * F ^ ((3 : ℝ) / 2) + S_H / F ^ α :=
  exists_norm_spatialReconChoiceFree_sub_le hk hX hR hXsub hM hvol η hp hηM hs hL hRL hsM hr
    hrL hχ hχc hχs hχa hRa hΞ (measurable_uncurry_capContinue k hR M p₁ p₂ ε₁ ε₂ δ A)
    (capContinueRate_pos hk hR hM.le hε₁ hε₂ hδ) hc1
    (norm_capContinueChoiceFree_sub_le hk hX hR hXsub hM.le η hp hηM hq₁ hq₂ hε₁ hε₂ hδ hδ1 hA)
    hF m hα hSH hsob_int hsob_le

/-- **Spatial convergence for a given cutoff and mesh.** With AF1a's schedule at the continued
level: if `S_H ≤ (γ/2) F^α` and `8 √(4π/3) Lip F F^{3/2} ≤ γ (m + 1)`, then for all small
`δ > 0` the spatial `L²` error from open-cap data is at most `γ` for all `n ≥ n₀(δ)`. -/
theorem eventually_norm_capSpatialReconChoiceFree_sub_le {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {A : ℝ → R3 → R3 → ℂ}
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {γ : ℝ} (hγ : 0 < γ) {F : ℝ} (hF : 0 < F) (hFα : S_H ≤ γ / 2 * F ^ α) (m : ℕ)
    (hmesh : 8 * Real.sqrt (4 * Real.pi / 3) * fourierLip R X η * F * F ^ ((3 : ℝ) / 2) ≤
      γ * (m + 1)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖capSpatialReconChoiceFree k a R hR M X hL χ (capSched_pos k hR M ε₁ ε₂ δ)
          (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ F m n (A δ) -
        (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤ γ := by
  have hπ := Real.pi_pos
  have hS : 0 < Real.sqrt (4 * Real.pi / 3) := Real.sqrt_pos.2 (by positivity)
  have hT : 0 < F ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hF _
  have hFa : 0 < F ^ α := Real.rpow_pos_of_pos hF _
  have hn1 : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨γ', hγ'⟩ : ∃ γ', γ' = γ / (4 * (Real.sqrt (4 * Real.pi / 3) * F ^ ((3 : ℝ) / 2))) :=
    ⟨_, rfl⟩
  have hγ'0 : 0 < γ' := by rw [hγ']; positivity
  have hc := tendsto_capContinueRate_nhdsGT hk hR hM.le hε₁ hε₂
  have hcell : ∀ c : Fin 3 → Fin (m + 1), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ptErr k a R hR M X hL χ (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1)
        (max (choiceT δ) 1 ^ 2) δ ((2 * Real.pi) • cubePt F m c) < γ' := fun c =>
    eventually_ptErr_sched_lt hk hR hM X _ hL hr hrL hχ hχc hχs h10 hΔ hD hγ'0
  have e1 := hc.eventually (eventually_sched_admissible k L M)
  have e2 := hc.eventually (eventually_all.2 hcell)
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
  filter_upwards [e1, e2, e3, e4] with δ h1 h2 hδ hδ1
  obtain ⟨-, hc1, hsM, hΞ⟩ := h1
  obtain ⟨n₀, hn₀⟩ := exists_norm_capSpatialReconChoiceFree_sub_le hk hX hR hXsub hM hvol η hp
    hηM (capSched_pos k hR M ε₁ ε₂ δ) hL hRL hsM hr hrL hχ hχc hχs hχa (by linarith) hΞ hq₁
    hq₂ hε₁ hε₂ hδ hδ1 hc1 (hA δ hδ) hF m hα hSH hsob_int hsob_le
  have hE : gridErr k a R hR M X hL χ (capSched_pos k hR M ε₁ ε₂ δ)
      (capSched k hR M ε₁ ε₂ δ ^ 2) (capContinueRate k hR M ε₁ ε₂ δ) F m ≤ γ' := by
    unfold gridErr
    exact Finset.sup'_le _ _ fun c _ => (h2 c).le
  have h1 : Real.sqrt (4 * Real.pi / 3) * γ' * F ^ ((3 : ℝ) / 2) = γ / 4 := by
    rw [hγ']
    field_simp
  have hL2 : Real.sqrt (4 * Real.pi / 3) * (fourierLip R X η * (2 * F / (m + 1))) *
      F ^ ((3 : ℝ) / 2) ≤ γ / 4 := by
    have e : Real.sqrt (4 * Real.pi / 3) * (fourierLip R X η * (2 * F / (m + 1))) *
        F ^ ((3 : ℝ) / 2) = 8 * Real.sqrt (4 * Real.pi / 3) * fourierLip R X η * F *
          F ^ ((3 : ℝ) / 2) / (4 * (m + 1)) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have h3 : S_H / F ^ α ≤ γ / 2 := by
    rw [div_le_iff₀ hFa]
    exact hFα
  have e2 : Real.sqrt (4 * Real.pi / 3) * (γ' + fourierLip R X η * (2 * F / (m + 1))) *
      F ^ ((3 : ℝ) / 2) = Real.sqrt (4 * Real.pi / 3) * γ' * F ^ ((3 : ℝ) / 2) +
        Real.sqrt (4 * Real.pi / 3) * (fourierLip R X η * (2 * F / (m + 1))) *
          F ^ ((3 : ℝ) / 2) := by ring
  have hfin : Real.sqrt (4 * Real.pi / 3) * (γ' + fourierLip R X η * (2 * F / (m + 1))) *
      F ^ ((3 : ℝ) / 2) + S_H / F ^ α ≤ γ := by
    linarith
  refine ⟨n₀, fun n hn => (hn₀ n hn).trans (le_trans ?_ hfin)⟩
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) hS.le) hT.le) le_rfl

/-- **HEADLINE (spatial `L²(ℝ³)` convergence from open-cap data).** For cutoff cubes `a > 10R`,
`M > 0`, `|X| > 0`, **any** family `A δ` (no measurability) within `δ` of the far field on the
open caps `C₁ × C₂`, AF1a's schedule at the continued level, and the `H^α` bound: for every
`γ > 0`, with AF2's explicit cutoff `F = cutF α S_H γ` and mesh `m = cutM R M X F γ`, for all
small `δ > 0` there is `n₀` such that for all `n ≥ n₀`, `(∫ ‖u_rec(x) - 1_X η(x)‖² dx)^{1/2} ≤ γ`.
-/
theorem tendsto_capSpatialReconChoiceFree_sub {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M)
    (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {A : ℝ → R3 → R3 → ℂ}
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Real.sqrt (∫ x, ‖(capSpatialReconChoiceFree k a R hR M X hL χ
          (capSched_pos k hR M ε₁ ε₂ δ) (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ
          (cutF α S_H γ) (cutM R M X (cutF α S_H γ) γ) n (A δ) : R3 → ℂ) x -
            contrastExt X η x‖ ^ 2) ≤ γ := by
  intro γ hγ
  have hF := cutF_pos (α := α) hSH hγ
  filter_upwards [eventually_norm_capSpatialReconChoiceFree_sub_le hk hX hR hXsub hM hvol η hp
    hηM hL hRL hr hrL hχ hχc hχs hχa h10 hΔ hD hq₁ hq₂ hε₁ hε₂ hA hα hSH hsob_int hsob_le hγ hF
    (le_cutF_rpow hα hSH hγ) _ (mesh_cutM hX hR hXsub η hηM hF hγ)] with δ hδ
  obtain ⟨n₀, hn₀⟩ := hδ
  refine ⟨n₀, fun n hn => ?_⟩
  rw [integral_norm_sub_sq_eq _ (memLp_two_contrastExt hX hR hXsub η),
    Real.sqrt_sq (norm_nonneg _)]
  exact hn₀ n hn

/-- **HEADLINE (spatial convergence, `eLpNorm` form).** Same hypotheses and explicit `F`, `m` as
`tendsto_capSpatialReconChoiceFree_sub`: `eLpNorm (u_rec - 1_X η) 2 ≤ γ` for all small `δ > 0`
and all `n ≥ n₀(δ)`. -/
theorem tendsto_eLpNorm_capSpatialReconChoiceFree_sub {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {A : ℝ → R3 → R3 → ℂ}
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      eLpNorm ((capSpatialReconChoiceFree k a R hR M X hL χ
          (capSched_pos k hR M ε₁ ε₂ δ) (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ
          (cutF α S_H γ) (cutM R M X (cutF α S_H γ) γ) n (A δ) : R3 → ℂ) -
            contrastExt X η) 2 volume ≤ ENNReal.ofReal γ := by
  intro γ hγ
  have hF := cutF_pos (α := α) hSH hγ
  filter_upwards [eventually_norm_capSpatialReconChoiceFree_sub_le hk hX hR hXsub hM hvol η hp
    hηM hL hRL hr hrL hχ hχc hχs hχa h10 hΔ hD hq₁ hq₂ hε₁ hε₂ hA hα hSH hsob_int hsob_le hγ hF
    (le_cutF_rpow hα hSH hγ) _ (mesh_cutM hX hR hXsub η hηM hF hγ)] with δ hδ
  obtain ⟨n₀, hn₀⟩ := hδ
  refine ⟨n₀, fun n hn => ?_⟩
  rw [eLpNorm_sub_eq _ (memLp_two_contrastExt hX hR hXsub η)]
  exact ENNReal.ofReal_le_ofReal (hn₀ n hn)

end Spatial

/-! ### Section 5: capstone -/

section Capstone

variable {X : Set R3} {R : ℝ}

/-- **CAPSTONE: choice-free limited-aperture reconstruction** (3D, passive `H^α` contrasts).
For noisy far-field data read only on open caps `C₁ × C₂` (no measurability assumed):
(1) both reconstructions depend on the data only through its values on `C₁ × C₂`;
(2) every Fourier coefficient `𝓕(1_X η)(ξ₀/2π)` is recovered in the limit;
(3) the contrast `1_X η` is recovered in `L²(ℝ³)`, in integral and in `eLpNorm` form. -/
theorem choiceFree_limitedAperture_capstone {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M)
    (hvol : 0 < sqrtVol X) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {A : ℝ → R3 → R3 → ℂ}
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    (∀ (ξ₀ : R3) (s : ℝ) (hs : 0 < s) (Ξ δ : ℝ) (n : ℕ) (B B' : R3 → R3 → ℂ),
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → B ω θ = B' ω θ) →
      capDataReconChoiceFree k a R hR M X hL χ ξ₀ hs Ξ p₁ p₂ ε₁ ε₂ δ n B =
        capDataReconChoiceFree k a R hR M X hL χ ξ₀ hs Ξ p₁ p₂ ε₁ ε₂ δ n B') ∧
    (∀ (s : ℝ) (hs : 0 < s) (Ξ δ F : ℝ) (m n : ℕ) (B B' : R3 → R3 → ℂ),
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → B ω θ = B' ω θ) →
      capSpatialReconChoiceFree k a R hR M X hL χ hs Ξ p₁ p₂ ε₁ ε₂ δ F m n B =
        capSpatialReconChoiceFree k a R hR M X hL χ hs Ξ p₁ p₂ ε₁ ε₂ δ F m n B') ∧
    (∀ ξ₀ : R3, ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖capDataReconChoiceFree k a R hR M X hL χ ξ₀ (capSched_pos k hR M ε₁ ε₂ δ)
          (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ n (A δ) -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤ γ) ∧
    (∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Real.sqrt (∫ x, ‖(capSpatialReconChoiceFree k a R hR M X hL χ
          (capSched_pos k hR M ε₁ ε₂ δ) (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ
          (cutF α S_H γ) (cutM R M X (cutF α S_H γ) γ) n (A δ) : R3 → ℂ) x -
            contrastExt X η x‖ ^ 2) ≤ γ) ∧
    (∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      eLpNorm ((capSpatialReconChoiceFree k a R hR M X hL χ
          (capSched_pos k hR M ε₁ ε₂ δ) (capSched k hR M ε₁ ε₂ δ ^ 2) p₁ p₂ ε₁ ε₂ δ
          (cutF α S_H γ) (cutM R M X (cutF α S_H γ) γ) n (A δ) : R3 → ℂ) -
            contrastExt X η) 2 volume ≤ ENNReal.ofReal γ) :=
  ⟨fun ξ₀ _ hs Ξ δ n _ _ hBB =>
      capDataReconChoiceFree_congr k a R hR M X hL χ ξ₀ hs Ξ δ n hBB,
    fun _ hs Ξ δ F m n _ _ hBB =>
      capSpatialReconChoiceFree_congr k a R hR M X hL χ hs Ξ δ F m n hBB,
    fun ξ₀ => tendsto_capDataReconChoiceFree_sub_fourier hk hX hR hXsub hM hvol η hp hηM ξ₀ hL
      hRL hr hrL hχ hχc hχs hχa h10 hΔ hD hq₁ hq₂ hε₁ hε₂ hA,
    tendsto_capSpatialReconChoiceFree_sub hk hX hR hXsub hM hvol η hp hηM hL hRL hr hrL hχ hχc
      hχs hχa h10 hΔ hD hq₁ hq₂ hε₁ hε₂ hA hα hSH hsob_int hsob_le,
    tendsto_eLpNorm_capSpatialReconChoiceFree_sub hk hX hR hXsub hM hvol η hp hηM hL hRL hr hrL
      hχ hχc hχs hχa h10 hΔ hD hq₁ hq₂ hε₁ hε₂ hA hα hSH hsob_int hsob_le⟩

end Capstone

end MathlibExt.Analysis.Scattering.ChoiceFreeLimitedApertureRecon3D
