/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D
public import MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/-!
# Full spatial `L²(ℝ³)` contrast inversion from noisy far-field data (rung AF2)

`NoisyReconstructionChoiceFree3D` (AF1b) reconstructs one Fourier coefficient
`𝓕(1_X η)(ξ₀/2π)` of the contrast from noisy far-field data `A`, with an explicit (choice-free)
grid Tikhonov solver. This file turns these scalar estimates into a **spatial contrast field in
`L²(ℝ³)`** and proves that it converges to `1_X η` in `L²(ℝ³)` under an `H^α` a priori bound.

## The reconstruction

* **Frequency grid.** The cube `[-F, F]³` in the Fourier variable `ζ` (`ξ₀ = 2πζ`) is cut into
  `(m + 1)³` cubes (`cubeCell`, coordinatewise AF1b's `sqIdx`) with centres `cubePt`. Every
  `ζ ∈ B_F` is within `2F/(m + 1)` of the centre of its cell (`dist_cubePt_le`).
* **Piecewise-constant spectrum.** `freqApprox F m est` takes on each cell the value of a
  frequency estimator `est` at the cell centre. It takes finitely many values, so
  `1_{B_F} · freqApprox` is in `L²` with no hypothesis (`memLp_freqApprox`).
* **Spatial field.** `freqRecon F m est = 𝓕⁻(1_{B_F} · freqApprox F m est) ∈ L²(ℝ³)`, the
  band-limited reconstruction `cgoBandlimitedRecon` of `NoisyFaddeevCGOInversion3D`.
* **Data version.** `spatialReconChoiceFree … δ F m n A` uses AF1b's estimator `pointEst`
  (`dataReconChoiceFree` at `ξ₀ = 2π ζ_c`, with AF1b's a priori parameters). The estimator is
  evaluated only at the `(m + 1)³` cell centres. No definition in the chain `cubeCell`,
  `freqApprox`, `freqRecon`, `pointEst`, `spatialReconChoiceFree` selects anything from an
  existence proof.

## Main results

* `norm_freqRecon_sub_le` (**Plancherel step**): if `est` is within `E` of `𝓕(1_X η)` at every
  cell centre, then `‖freqRecon - 1_X η‖_{L²} ≤ √(4π/3) (E + Lip · 2F/(m+1)) F^{3/2} + S_H/F^α`,
  `Lip = 2πR ‖1_X η‖_{L¹}` the Lipschitz constant of `𝓕(1_X η)` (`norm_fourier_contrastExt_sub_le`).
* `exists_norm_spatialReconChoiceFree_sub_le` (**headline, fixed `δ`**): for fixed `(δ, F, m)`
  there is `n₀` such that for all `n ≥ n₀` the spatial error is at most the bound above with
  `E = gridErr`, the largest AF1b bound `48 · reconErrBound(…)` over the cell centres.
* `eventually_norm_spatialReconChoiceFree_sub_le`: with AF1a's schedule `s = max(t(δ), 1)`,
  `Ξ = s²`, for every `γ > 0`, every cutoff `F` with `S_H ≤ (γ/2) F^α` and every mesh `m` with
  `8 √(4π/3) Lip F F^{3/2} ≤ γ (m + 1)`: for all small `δ > 0` the spatial `L²` error is `≤ γ`
  for all `n ≥ n₀(δ)`.
* `tendsto_spatialReconChoiceFree_sub`, `tendsto_eLpNorm_spatialReconChoiceFree_sub`
  (**headline, convergence**): the same with the explicit cutoff `F = cutF α S_H γ` and mesh
  `m = cutM R M X F γ` (from `R`, `M`, `|X|` only), in the forms
  `(∫ ‖u_rec - 1_X η‖²)^{1/2} ≤ γ` and `eLpNorm (u_rec - 1_X η) 2 ≤ γ`.

## Honest scope

* **`n₀` is not explicit.** It is the largest of AF1b's grid sizes over the `(m + 1)³` cell
  centres, and AF1b's `n₀` comes from uniform continuity (NOT ATTACKED there either).
* **`δ` is not explicit.** "All small `δ`" is the intersection of AF1b's finitely many
  `∀ᶠ δ` statements, one per cell centre. A rate in `δ` is NOT ATTACKED.
* **The `H^α` bound is a hypothesis** (`hsob_int`, `hsob_le`), as in
  `norm_contrastL2_le_of_fourier_ball`; `S_H` and `α` enter the explicit cutoff `cutF`.
* **The spatial field is an `L²` class.** `freqRecon` is the `L²` inverse Fourier transform of
  an `L¹ ∩ L²` spectrum. Its pointwise identification with the inverse Fourier integral is NOT
  ATTACKED; the headlines are stated for its `L²` representative.
* The nondegeneracy assumptions (`M > 0`, `|X| > 0`, cutoff cubes `a > 10R`) are AF1b's.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D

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

/-! ### Section 1: the frequency grid on `[-F, F]³` -/

section Grid

/-- The cube cell of `ζ ∈ [-F, F]³`: `(m + 1)³` cells of side `2F/(m + 1)` (coordinatewise
`sqIdx`; points outside the cube go to a boundary cell). -/
def cubeCell (F : ℝ) (m : ℕ) (ζ : R3) : Fin 3 → Fin (m + 1) :=
  fun j => sqIdx F m (ζ j)

/-- The centre of a cube cell. -/
def cubePt (F : ℝ) (m : ℕ) (c : Fin 3 → Fin (m + 1)) : R3 :=
  WithLp.toLp 2 fun j => sqMid F m (c j)

theorem measurable_cubeCell (F : ℝ) (m : ℕ) : Measurable (cubeCell F m) :=
  Measurable.of_eval fun j =>
    (measurable_sqIdx F m).comp (EuclideanSpace.proj j).continuous.measurable

/-- **Mesh of the cube grid.** Every `ζ ∈ B_F` is within `2F/(m + 1)` of the centre of its
cell (`√3 F/(m + 1)`, rounded up). -/
theorem dist_cubePt_le {F : ℝ} (hF : 0 < F) (m : ℕ) {ζ : R3}
    (hζ : ζ ∈ closedBall (0 : R3) F) :
    dist ζ (cubePt F m (cubeCell F m ζ)) ≤ 2 * F / (m + 1) := by
  have hn : (0 : ℝ) < m + 1 := by positivity
  have hζF : ‖ζ‖ ≤ F := by simpa [mem_closedBall, dist_zero_right] using hζ
  have hj : ∀ j : Fin 3,
      dist (ζ j) (cubePt F m (cubeCell F m ζ) j) ^ 2 ≤ (F / (m + 1)) ^ 2 := by
    intro j
    have h1 : |ζ j| ≤ F := by
      have h3 : |ζ j| ≤ ‖ζ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ j
      linarith
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_sqMid_le hF m h1) 2
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  have e : (2 * F / (m + 1)) ^ 2 = 4 * (F / (m + 1)) ^ 2 := by ring
  rw [e]
  nlinarith [hj 0, hj 1, hj 2, sq_nonneg (F / (m + 1))]

end Grid

/-! ### Section 2: the piecewise-constant spectrum and the spatial field -/

section Recon

/-- **The piecewise-constant spectrum.** On the cell of `ζ`, the value of the frequency
estimator `est` at the cell centre. Only the `(m + 1)³` values `est (cubePt F m c)` are used. -/
def freqApprox (F : ℝ) (m : ℕ) (est : R3 → ℂ) (ζ : R3) : ℂ :=
  est (cubePt F m (cubeCell F m ζ))

theorem measurable_freqApprox (F : ℝ) (m : ℕ) (est : R3 → ℂ) :
    Measurable (freqApprox F m est) :=
  (measurable_of_countable fun c => est (cubePt F m c)).comp (measurable_cubeCell F m)

theorem norm_freqApprox_le (F : ℝ) (m : ℕ) (est : R3 → ℂ) (ζ : R3) :
    ‖freqApprox F m est ζ‖ ≤ ∑ c, ‖est (cubePt F m c)‖ :=
  Finset.single_le_sum (f := fun c => ‖est (cubePt F m c)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (cubeCell F m ζ))

/-- The frequency-truncated piecewise-constant spectrum is in `L²(ℝ³)` (no hypothesis). -/
theorem memLp_freqApprox (F : ℝ) (m : ℕ) (est : R3 → ℂ) :
    MemLp ((closedBall (0 : R3) F).indicator (freqApprox F m est)) 2 (volume : Measure R3) := by
  have hball : MeasurableSet (closedBall (0 : R3) F) := isClosed_closedBall.measurableSet
  have hfin : volume (closedBall (0 : R3) F) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hdom : MemLp ((closedBall (0 : R3) F).indicator fun _ => ∑ c, ‖est (cubePt F m c)‖) 2
      (volume : Measure R3) :=
    memLp_indicator_const 2 hball.nullMeasurableSet _ (Or.inr hfin)
  refine hdom.mono' ((measurable_freqApprox F m est).aestronglyMeasurable.indicator hball)
    (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ closedBall (0 : R3) F
  · rw [indicator_of_mem hζ, indicator_of_mem hζ]
    exact norm_freqApprox_le F m est ζ
  · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, norm_zero]

/-- **The spatial reconstruction** from a frequency estimator:
`𝓕⁻(1_{B_F} · freqApprox F m est) ∈ L²(ℝ³)`. -/
def freqRecon (F : ℝ) (m : ℕ) (est : R3 → ℂ) : L2R 3 :=
  cgoBandlimitedRecon F (freqApprox F m est) (memLp_freqApprox F m est)

end Recon

/-! ### Section 3: the Plancherel bound -/

section Plancherel

/-- The Lipschitz constant `2πR ‖1_X η‖_{L¹}` of `𝓕(1_X η)`. -/
def fourierLip (R : ℝ) (X : Set R3) (η : LInfR3 X) : ℝ :=
  2 * Real.pi * R * ∫ x, ‖contrastExt X η x‖

theorem fourierLip_nonneg {R : ℝ} (hR : 0 ≤ R) (X : Set R3) (η : LInfR3 X) :
    0 ≤ fourierLip R X η := by
  unfold fourierLip
  have : 0 ≤ ∫ x, ‖contrastExt X η x‖ := integral_nonneg fun _ => norm_nonneg _
  positivity

theorem contrastExt_eq_zero_of_lt {X : Set R3} {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (y : R3) (hy : R < ‖y‖) : contrastExt X η y = 0 := by
  unfold contrastExt
  refine indicator_of_notMem (fun hyX => ?_) _
  have h := hXsub hyX
  rw [mem_closedBall, dist_zero_right] at h
  linarith

/-- **`𝓕(1_X η)` is Lipschitz** with constant `2πR ‖1_X η‖_{L¹}`. -/
theorem norm_fourier_contrastExt_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ ζ' : R3) :
    ‖𝓕 (contrastExt X η) ζ - 𝓕 (contrastExt X η) ζ'‖ ≤ fourierLip R X η * ‖ζ - ζ'‖ :=
  norm_fourier_sub_le (integrable_contrastExt hX hR hXsub η)
    (contrastExt_eq_zero_of_lt hXsub η) ζ ζ'

/-- `‖1_X η‖_{L¹} ≤ M |X|` for `‖η‖_∞ ≤ M`. -/
theorem integral_norm_contrastExt_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {M : ℝ} (hηM : ‖η‖ ≤ M) :
    ∫ x, ‖contrastExt X η x‖ ≤ M * (volume X).toReal := by
  have hint := (integrable_contrastExt hX hR hXsub η).norm
  have hfin : volume X < ⊤ := (measure_mono hXsub).trans_lt measure_closedBall_lt_top
  have hconst : Integrable (X.indicator fun _ : R3 => M) (volume : Measure R3) :=
    (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hX
  have hae := (ae_restrict_iff' hX).1 (ae_norm_le_LInfR3_norm η)
  calc ∫ x, ‖contrastExt X η x‖ ≤ ∫ x, X.indicator (fun _ : R3 => M) x := by
        refine integral_mono_ae hint hconst ?_
        filter_upwards [hae] with x hx
        by_cases hxX : x ∈ X
        · rw [contrastExt, indicator_of_mem hxX, indicator_of_mem hxX]
          exact (hx hxX).trans hηM
        · rw [contrastExt, indicator_of_notMem hxX, indicator_of_notMem hxX, norm_zero]
    _ = M * (volume X).toReal := by
        rw [integral_indicator_const _ hX, smul_eq_mul, Measure.real, mul_comm]

theorem fourierLip_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {M : ℝ} (hηM : ‖η‖ ≤ M) :
    fourierLip R X η ≤ 2 * Real.pi * R * (M * (volume X).toReal) := by
  unfold fourierLip
  have := integral_norm_contrastExt_le hX hR hXsub η hηM
  have h0 : 0 ≤ 2 * Real.pi * R := by positivity
  exact mul_le_mul_of_nonneg_left this h0

/-- **Spatial `L²` error of the grid reconstruction (Plancherel step).** If the estimator is
within `E` of `𝓕(1_X η)` at every cell centre and `∫ ‖ζ‖^{2α} ‖𝓕(1_X η)‖² ≤ S_H²`, then
`‖freqRecon F m est - 1_X η‖_{L²} ≤ √(4π/3) (E + Lip · 2F/(m+1)) F^{3/2} + S_H/F^α`. -/
theorem norm_freqRecon_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : ℝ} (hF : 0 < F) (m : ℕ)
    (est : R3 → ℂ) {E α S_H : ℝ} (hE : 0 ≤ E) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hest : ∀ c, ‖est (cubePt F m c) - 𝓕 (contrastExt X η) (cubePt F m c)‖ ≤ E)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖freqRecon F m est - (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤
      Real.sqrt (4 * Real.pi / 3) * (E + fourierLip R X η * (2 * F / (m + 1))) *
        F ^ ((3 : ℝ) / 2) + S_H / F ^ α := by
  have hL0 := fourierLip_nonneg hR.le X η
  have hε : 0 ≤ E + fourierLip R X η * (2 * F / (m + 1)) := by positivity
  have herr : ∀ ζ ∈ closedBall (0 : R3) F, ‖freqApprox F m est ζ - 𝓕 (contrastExt X η) ζ‖ ≤
      E + fourierLip R X η * (2 * F / (m + 1)) := by
    intro ζ hζ
    have h1 := hest (cubeCell F m ζ)
    have h2 := norm_fourier_contrastExt_sub_le hX hR hXsub η (cubePt F m (cubeCell F m ζ)) ζ
    have h3 : ‖cubePt F m (cubeCell F m ζ) - ζ‖ ≤ 2 * F / (m + 1) := by
      rw [← dist_eq_norm, dist_comm]
      exact dist_cubePt_le hF m hζ
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hL0)
    calc ‖freqApprox F m est ζ - 𝓕 (contrastExt X η) ζ‖
        = ‖(est (cubePt F m (cubeCell F m ζ)) -
              𝓕 (contrastExt X η) (cubePt F m (cubeCell F m ζ))) +
            (𝓕 (contrastExt X η) (cubePt F m (cubeCell F m ζ)) -
              𝓕 (contrastExt X η) ζ)‖ := by
          rw [sub_add_sub_cancel]; rfl
      _ ≤ _ := norm_add_le _ _
      _ ≤ E + fourierLip R X η * (2 * F / (m + 1)) := add_le_add h1 h4
  have hband := norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hF hε
    (measurable_freqApprox F m est).aestronglyMeasurable herr
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hF
    hsob_int hsob_le
  simp only at hband htail
  set η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
  set P := spectralProj (closedBall (0 : R3) F)
    (isClosed_closedBall (x := (0 : R3)) (ε := F) |>.measurableSet) η_L2
  calc ‖freqRecon F m est - η_L2‖ = ‖(freqRecon F m est - P) + (P - η_L2)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖freqRecon F m est - P‖ + ‖P - η_L2‖ := norm_add_le _ _
    _ ≤ _ := by
        rw [norm_sub_rev P η_L2]
        exact add_le_add hband htail

/-- `∫ ‖u - g‖² = ‖u - g‖²_{L²}` for `u ∈ L²(ℝ³)`, `g ∈ L²`. -/
theorem integral_norm_sub_sq_eq (u : L2R 3) {g : R3 → ℂ} (hg : MemLp g 2 volume) :
    ∫ x, ‖(u : R3 → ℂ) x - g x‖ ^ 2 = ‖u - hg.toLp g‖ ^ 2 := by
  rw [norm_sq_eq_integral_norm_sq_L2R3]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u (hg.toLp g), hg.coeFn_toLp] with x h1 h2
  rw [h1, Pi.sub_apply, h2]

/-- `eLpNorm (u - g) 2 = ‖u - g‖_{L²}` for `u ∈ L²(ℝ³)`, `g ∈ L²`. -/
theorem eLpNorm_sub_eq (u : L2R 3) {g : R3 → ℂ} (hg : MemLp g 2 volume) :
    eLpNorm ((u : R3 → ℂ) - g) 2 volume = ENNReal.ofReal ‖u - hg.toLp g‖ := by
  have hae : ((u - hg.toLp g : L2R 3) : R3 → ℂ) =ᵐ[volume] (u : R3 → ℂ) - g := by
    filter_upwards [Lp.coeFn_sub u (hg.toLp g), hg.coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
  rw [Lp.norm_def, ← eLpNorm_congr_ae hae, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

end Plancherel

/-! ### Section 4: the data reconstruction -/

section Data

/-- **AF1b's estimator at the Fourier point `ζ`** (`ξ₀ = 2πζ`), with AF1b's a priori
parameters `G = trueHBound`, `ε = trueResid`, `N = uniformCut` at noise level `δ`. -/
def pointEst (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) {s : ℝ} (hs : 0 < s) (Ξ δ : ℝ) (n : ℕ) (A : R3 → R3 → ℂ) (ζ : R3) : ℂ :=
  dataReconChoiceFree k a R hL χ ((2 * Real.pi) • ζ) hs Ξ
    (trueHBound R L M X (cgoVec2 ((2 * Real.pi) • ζ) k s) Ξ)
    (trueResid k a R hR M X hL χ ((2 * Real.pi) • ζ) hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ((2 * Real.pi) • ζ) s) δ))
    (uniformCut k (dirBound k Ξ ((2 * Real.pi) • ζ) s) δ) n A

/-- **The choice-free spatial `L²(ℝ³)` reconstruction** of the contrast from far-field data
`A`: frequency cutoff `F`, frequency grid `(m + 1)³`, AF1b grid resolution `n`. -/
def spatialReconChoiceFree (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) {s : ℝ} (hs : 0 < s) (Ξ δ F : ℝ) (m n : ℕ) (A : R3 → R3 → ℂ) : L2R 3 :=
  freqRecon F m (pointEst k a R hR M X hL χ hs Ξ δ n A)

/-- AF1b's error bound `48 · reconErrBound(…)` at `ξ₀`. -/
def ptErr (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ)
    {s : ℝ} (hs : 0 < s) (Ξ δ : ℝ) (ξ₀ : R3) : ℝ :=
  48 * reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
    (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
    (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
    (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
    (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
    (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
    (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)

/-- The largest AF1b error bound over the `(m + 1)³` cell centres. -/
def gridErr (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ)
    {s : ℝ} (hs : 0 < s) (Ξ δ F : ℝ) (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun c : Fin 3 → Fin (m + 1) =>
    ptErr k a R hR M X hL χ hs Ξ δ ((2 * Real.pi) • cubePt F m c)

theorem inv_smul_two_pi_smul (ζ : R3) : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) = ζ := by
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **HEADLINE (AF2, fixed noise level).** Under AF1b's hypotheses at fixed `(s, Ξ, δ)`, for
every frequency cutoff `F > 0` and frequency grid `(m + 1)³` there is `n₀` such that for all
`n ≥ n₀` the choice-free spatial reconstruction satisfies
`‖u_rec - 1_X η‖_{L²(ℝ³)} ≤ √(4π/3) (gridErr + Lip · 2F/(m+1)) F^{3/2} + S_H/F^α`. -/
theorem exists_norm_spatialReconChoiceFree_sub_le {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {F : ℝ} (hF : 0 < F) (m : ℕ) {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖spatialReconChoiceFree k a R hR M X hL χ hs Ξ δ F m n A -
          (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤
        Real.sqrt (4 * Real.pi / 3) *
            (gridErr k a R hR M X hL χ hs Ξ δ F m + fourierLip R X η * (2 * F / (m + 1))) *
          F ^ ((3 : ℝ) / 2) + S_H / F ^ α := by
  have hcell : ∀ c : Fin 3 → Fin (m + 1), ∀ᶠ n in atTop,
      ‖pointEst k a R hR M X hL χ hs Ξ δ n A (cubePt F m c) -
          𝓕 (contrastExt X η) (cubePt F m c)‖ ≤
        ptErr k a R hR M X hL χ hs Ξ δ ((2 * Real.pi) • cubePt F m c) := by
    intro c
    obtain ⟨n₀, hn₀⟩ := exists_norm_dataReconChoiceFree_sub_fourier_le hk hX hR hXsub hM hvol η
      hp hηM ((2 * Real.pi) • cubePt F m c) hs hL hRL hsM hr hrL hχ hχc hχs hχa hRa hΞ hAm hδ
      hδ1 hA
    refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
    have h := hn₀ n hn
    rw [inv_smul_two_pi_smul] at h
    exact h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_all.2 hcell)
  refine ⟨n₀, fun n hn => ?_⟩
  have hall := hn₀ n hn
  have hsup : ∀ c : Fin 3 → Fin (m + 1),
      ptErr k a R hR M X hL χ hs Ξ δ ((2 * Real.pi) • cubePt F m c) ≤
        gridErr k a R hR M X hL χ hs Ξ δ F m := fun c =>
    Finset.le_sup' (fun c : Fin 3 → Fin (m + 1) =>
      ptErr k a R hR M X hL χ hs Ξ δ ((2 * Real.pi) • cubePt F m c)) (Finset.mem_univ c)
  have hE0 : 0 ≤ gridErr k a R hR M X hL χ hs Ξ δ F m :=
    (norm_nonneg _).trans ((hall fun _ => 0).trans (hsup fun _ => 0))
  exact norm_freqRecon_sub_le hX hR hXsub η hF m _ hE0 hα hSH
    (fun c => (hall c).trans (hsup c)) hsob_int hsob_le

/-- **Convergence for a given cutoff and mesh.** With AF1a's schedule `s = max(t(δ), 1)`,
`Ξ = s²`: if `S_H ≤ (γ/2) F^α` and `8 √(4π/3) Lip F F^{3/2} ≤ γ (m + 1)`, then for all small
`δ > 0` the spatial `L²` error is at most `γ` for all `n ≥ n₀(δ)`. -/
theorem eventually_norm_spatialReconChoiceFree_sub_le {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : ℝ → R3 → R3 → ℂ} (hAm : ∀ δ, Measurable (Function.uncurry (A δ)))
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {γ : ℝ} (hγ : 0 < γ) {F : ℝ} (hF : 0 < F) (hFα : S_H ≤ γ / 2 * F ^ α) (m : ℕ)
    (hmesh : 8 * Real.sqrt (4 * Real.pi / 3) * fourierLip R X η * F * F ^ ((3 : ℝ) / 2) ≤
      γ * (m + 1)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖spatialReconChoiceFree k a R hR M X hL χ
          (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
          δ F m n (A δ) - (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)‖ ≤ γ := by
  have hπ := Real.pi_pos
  have hS : 0 < Real.sqrt (4 * Real.pi / 3) := Real.sqrt_pos.2 (by positivity)
  have hT : 0 < F ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hF _
  have hFa : 0 < F ^ α := Real.rpow_pos_of_pos hF _
  have hn1 : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨γ', hγ'⟩ : ∃ γ', γ' = γ / (4 * (Real.sqrt (4 * Real.pi / 3) * F ^ ((3 : ℝ) / 2))) :=
    ⟨_, rfl⟩
  have hγ'0 : 0 < γ' := by rw [hγ']; positivity
  have hcell : ∀ c : Fin 3 → Fin (m + 1), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      ‖pointEst k a R hR M X hL χ (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1)
          (max (choiceT δ) 1 ^ 2) δ n (A δ) (cubePt F m c) -
        𝓕 (contrastExt X η) (cubePt F m c)‖ ≤ γ' := by
    intro c
    have h := tendsto_dataReconChoiceFree_sub_fourier hk hX hR hXsub hM hvol η hp hηM
      ((2 * Real.pi) • cubePt F m c) hL hRL hr hrL hχ hχc hχs hχa h10 hΔ hD hAm hA γ' hγ'0
    filter_upwards [h] with δ hδ
    obtain ⟨n₀, hn₀⟩ := hδ
    refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
    have h' := hn₀ n hn
    rw [inv_smul_two_pi_smul] at h'
    exact h'
  filter_upwards [eventually_all.2 hcell] with δ hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_all.2 hδ)
  refine ⟨n₀, fun n hn => ?_⟩
  have hb := norm_freqRecon_sub_le hX hR hXsub η hF m _ hγ'0.le hα hSH (hn₀ n hn) hsob_int
    hsob_le
  refine hb.trans ?_
  have h1 : Real.sqrt (4 * Real.pi / 3) * γ' * F ^ ((3 : ℝ) / 2) = γ / 4 := by
    rw [hγ']
    field_simp
  have h2 : Real.sqrt (4 * Real.pi / 3) * (fourierLip R X η * (2 * F / (m + 1))) *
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
  rw [e2]
  linarith

/-- **The explicit frequency cutoff** `F = (2 S_H/γ + 1)^{1/α}`, so that `S_H/F^α ≤ γ/2`. -/
def cutF (α S_H γ : ℝ) : ℝ := (2 * S_H / γ + 1) ^ α⁻¹

/-- **The explicit frequency mesh** `m = ⌈8 √(4π/3) (2πR M |X|) F^{5/2} / γ⌉`, from a priori
data only (`R`, `M`, `|X|`). -/
def cutM (R M : ℝ) (X : Set R3) (F γ : ℝ) : ℕ :=
  ⌈8 * Real.sqrt (4 * Real.pi / 3) * (2 * Real.pi * R * (M * (volume X).toReal)) * F *
    F ^ ((3 : ℝ) / 2) / γ⌉₊

theorem cutF_pos {α S_H γ : ℝ} (hSH : 0 ≤ S_H) (hγ : 0 < γ) : 0 < cutF α S_H γ := by
  unfold cutF
  exact Real.rpow_pos_of_pos (by positivity) _

theorem le_cutF_rpow {α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    S_H ≤ γ / 2 * cutF α S_H γ ^ α := by
  unfold cutF
  rw [Real.rpow_inv_rpow (by positivity) hα.ne']
  have e : γ / 2 * (2 * S_H / γ + 1) = S_H + γ / 2 := by
    field_simp
  rw [e]
  linarith

theorem mesh_cutM {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {M : ℝ} (hηM : ‖η‖ ≤ M) {F γ : ℝ}
    (hF : 0 < F) (hγ : 0 < γ) :
    8 * Real.sqrt (4 * Real.pi / 3) * fourierLip R X η * F * F ^ ((3 : ℝ) / 2) ≤
      γ * (cutM R M X F γ + 1) := by
  have hT : 0 < F ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hF _
  have hS : 0 ≤ Real.sqrt (4 * Real.pi / 3) := Real.sqrt_nonneg _
  have hLip := fourierLip_le hX hR hXsub η hηM
  have h1 : 8 * Real.sqrt (4 * Real.pi / 3) * fourierLip R X η * F * F ^ ((3 : ℝ) / 2) ≤
      8 * Real.sqrt (4 * Real.pi / 3) * (2 * Real.pi * R * (M * (volume X).toReal)) * F *
        F ^ ((3 : ℝ) / 2) := by
    gcongr
  have h2 := Nat.le_ceil (8 * Real.sqrt (4 * Real.pi / 3) *
    (2 * Real.pi * R * (M * (volume X).toReal)) * F * F ^ ((3 : ℝ) / 2) / γ)
  rw [div_le_iff₀ hγ] at h2
  have h3 : (⌈8 * Real.sqrt (4 * Real.pi / 3) * (2 * Real.pi * R * (M * (volume X).toReal)) *
      F * F ^ ((3 : ℝ) / 2) / γ⌉₊ : ℝ) * γ ≤ γ * (cutM R M X F γ + 1) := by
    unfold cutM
    nlinarith
  linarith

/-- **HEADLINE (AF2, convergence).** For cutoff cubes `a > 10R`, `M > 0`, `|X| > 0`, data
families `A δ` within `δ` of the far field, AF1a's schedule `s = max(t(δ), 1)`, `Ξ = s²`, and
the `H^α` bound `∫ ‖ζ‖^{2α} ‖𝓕(1_X η)‖² ≤ S_H²`: for every `γ > 0`, with the explicit cutoff
`F = cutF α S_H γ` and mesh `m = cutM R M X F γ`, for all small `δ > 0` there is `n₀` such
that for all `n ≥ n₀`, `(∫ ‖u_rec(x) - 1_X η(x)‖² dx)^{1/2} ≤ γ`. -/
theorem tendsto_spatialReconChoiceFree_sub {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : ℝ → R3 → R3 → ℂ} (hAm : ∀ δ, Measurable (Function.uncurry (A δ)))
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Real.sqrt (∫ x, ‖(spatialReconChoiceFree k a R hR M X hL χ
          (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
          δ (cutF α S_H γ) (cutM R M X (cutF α S_H γ) γ) n (A δ) : R3 → ℂ) x -
            contrastExt X η x‖ ^ 2) ≤ γ := by
  intro γ hγ
  have hF := cutF_pos (α := α) hSH hγ
  filter_upwards [eventually_norm_spatialReconChoiceFree_sub_le hk hX hR hXsub hM hvol η hp
    hηM hL hRL hr hrL hχ hχc hχs hχa h10 hΔ hD hAm hA hα hSH hsob_int hsob_le hγ hF
    (le_cutF_rpow hα hSH hγ) _ (mesh_cutM hX hR hXsub η hηM hF hγ)] with δ hδ
  obtain ⟨n₀, hn₀⟩ := hδ
  refine ⟨n₀, fun n hn => ?_⟩
  rw [integral_norm_sub_sq_eq _ (memLp_two_contrastExt hX hR hXsub η),
    Real.sqrt_sq (norm_nonneg _)]
  exact hn₀ n hn

/-- **HEADLINE (AF2, convergence, `eLpNorm` form).** Same hypotheses and explicit `F`, `m` as
`tendsto_spatialReconChoiceFree_sub`: `eLpNorm (u_rec - 1_X η) 2 ≤ γ` for all small `δ > 0`
and all `n ≥ n₀(δ)`. -/
theorem tendsto_eLpNorm_spatialReconChoiceFree_sub {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : ℝ → R3 → R3 → ℂ} (hAm : ∀ δ, Measurable (Function.uncurry (A δ)))
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      eLpNorm ((spatialReconChoiceFree k a R hR M X hL χ
          (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
          δ (cutF α S_H γ) (cutM R M X (cutF α S_H γ) γ) n (A δ) : R3 → ℂ) -
            contrastExt X η) 2 volume ≤ ENNReal.ofReal γ := by
  intro γ hγ
  have hF := cutF_pos (α := α) hSH hγ
  filter_upwards [eventually_norm_spatialReconChoiceFree_sub_le hk hX hR hXsub hM hvol η hp
    hηM hL hRL hr hrL hχ hχc hχs hχa h10 hΔ hD hAm hA hα hSH hsob_int hsob_le hγ hF
    (le_cutF_rpow hα hSH hγ) _ (mesh_cutM hX hR hXsub η hηM hF hγ)] with δ hδ
  obtain ⟨n₀, hn₀⟩ := hδ
  refine ⟨n₀, fun n hn => ?_⟩
  rw [eLpNorm_sub_eq _ (memLp_two_contrastExt hX hR hXsub η)]
  exact ENNReal.ofReal_le_ofReal (hn₀ n hn)

end Data

end MathlibExt.Analysis.Scattering.SpatialL2ContrastInversion3D
