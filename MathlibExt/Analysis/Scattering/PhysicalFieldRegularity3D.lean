/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.RoughContrastStability
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Regularity of the Physical 3D Total Field for a Bounded Contrast

The rough box duality (`farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak`,
`farField_cgo_eq_of_matching_box_cauchy_data_3D_weak`,
`norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak`) asks for a `C¹` total field that
solves `Δu + k² u + k² (1_X η) u = 0` in the gradient weak form (`IsWeakHelmholtzOn`). What is
proved about the physical total field
`u_tot(x) = e^{i k ⟨x, θ⟩} + k² ∫_X G_k(x - y) η(y) u(y) dy` is weaker: only the Laplacian-tested
distributional equation (`helmholtz_lippmannSchwinger_distributional_pde`), and no derivative at
all inside the scatterer. So the rough duality had no physical field to act on.

This file closes that gap for every bounded contrast, with no hypothesis on the field:

* `contDiff_volumePotential`: the Helmholtz volume potential `∫_X G_k(x - y) f(y) dy` of a bounded
  measurable density `f` is `C¹` on all of `ℝ³`, with gradient `∫_X f(y) ∇G_k(x - y) dy`
  (Gilbarg–Trudinger Lemma 4.1 for the Helmholtz kernel: cut the kernel off smoothly at radius
  `ε`, differentiate under the integral, and pass to the uniform limit of the gradients, which
  differ from the singular one by `O(ε)` because `∫_{B(0, 2ε)} ‖z‖⁻² dz = 8 π ε`).
* `isWeakHelmholtzOn_of_distributional`: a `C¹` function solving the Laplacian-tested
  distributional equation with a bounded potential solves the gradient weak form (one
  integration by parts against the test function).
* `contDiff_totalWavefield3D` and `isWeakHelmholtzOn_totalWavefield3D`: the physical total field
  of any `η ∈ L^∞(X)` and any Lippmann–Schwinger solution `u ∈ L^∞(X)` meets both hypotheses of
  the rough duality, on every set.
* `farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical`,
  `farField_cgo_eq_of_matching_box_cauchy_data_3D_physical` and
  `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical`: the box duality, Cauchy-data
  uniqueness and boundary stability for the physical total field itself, with the far field
  evaluated at the Lippmann–Schwinger solution `u`.

The field is in fact `W^{2,p}_loc` for every `p < ∞`; only the `C¹` regularity the duality uses
is formalized here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality
open MathlibExt.Analysis.Scattering.RoughContrastStability

/-! ### Section 1: `‖z‖⁻²` kernel estimates -/

section KernelBounds

/-- Translate of the exact ball integral `∫_{B(0, ρ)} ‖z‖⁻² dz = 4 π ρ`. -/
theorem lintegral_inv_norm_sub_sq_ball (x : R3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y in ball x ρ, ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) = ENNReal.ofReal (4 * Real.pi * ρ) := by
  rw [← lintegral_inv_norm_sq_ball_R3 hρ]
  have h1 := lintegral_indicator (μ := (volume : Measure R3))
    (f := fun y : R3 => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) (measurableSet_ball (x := x) (ε := ρ))
  have h2 := lintegral_indicator (μ := (volume : Measure R3))
    (f := fun z : R3 => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
    (measurableSet_ball (x := (0 : R3)) (ε := ρ))
  rw [← h1, ← h2, ← lintegral_sub_left_eq_self (μ := (volume : Measure R3))
    ((ball (0 : R3) ρ).indicator fun z : R3 => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) x]
  refine lintegral_congr fun y => ?_
  have hiff : y ∈ ball x ρ ↔ x - y ∈ ball (0 : R3) ρ := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_zero, norm_sub_rev]
  by_cases hy : y ∈ ball x ρ
  · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hiff.mpr h))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Core estimate: a bounded density against a kernel bounded by `A ‖x - y‖⁻²` on `B(x, ρ)` and
vanishing off it has `∫⁻ ≤ M A 4 π ρ`. -/
theorem lintegral_smul_kernel_le {X : Set R3} (hX : MeasurableSet X) {f : R3 → ℂ} {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) (Φ : R3 → E)
    (x : R3) {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ∀ y ∈ X, ‖Φ (x - y)‖ ≤ (ball x ρ).indicator (fun y => A * (‖x - y‖ ^ 2)⁻¹) y) :
    ∫⁻ y in X, ENNReal.ofReal ‖f y • Φ (x - y)‖ ≤ ENNReal.ofReal (M * A * (4 * Real.pi * ρ)) := by
  have hpt : ∀ᵐ y ∂(volume.restrict X), ENNReal.ofReal ‖f y • Φ (x - y)‖ ≤
      ENNReal.ofReal (M * A) *
        (ball x ρ).indicator (fun y => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y := by
    filter_upwards [hfb, ae_restrict_mem hX] with y hfy hyX
    have hΦy := hΦ y hyX
    rw [norm_smul]
    by_cases hy : y ∈ ball x ρ
    · rw [indicator_of_mem hy] at hΦy ⊢
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖f y‖ * ‖Φ (x - y)‖ ≤ M * (A * (‖x - y‖ ^ 2)⁻¹) :=
            mul_le_mul hfy hΦy (norm_nonneg _) hM
        _ = M * A * (‖x - y‖ ^ 2)⁻¹ := by ring
    · rw [indicator_of_notMem hy] at hΦy ⊢
      have h0 : ‖Φ (x - y)‖ = 0 := le_antisymm hΦy (norm_nonneg _)
      rw [h0, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
  calc ∫⁻ y in X, ENNReal.ofReal ‖f y • Φ (x - y)‖
      ≤ ∫⁻ y in X, ENNReal.ofReal (M * A) *
          (ball x ρ).indicator (fun y => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y :=
        lintegral_mono_ae hpt
    _ ≤ ∫⁻ y, ENNReal.ofReal (M * A) *
          (ball x ρ).indicator (fun y => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (M * A) * ENNReal.ofReal (4 * Real.pi * ρ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball,
          lintegral_inv_norm_sub_sq_ball x hρ]
    _ = ENNReal.ofReal (M * A * (4 * Real.pi * ρ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]

/-- Norm form of `lintegral_smul_kernel_le`. -/
theorem norm_setIntegral_smul_kernel_le {X : Set R3} (hX : MeasurableSet X) {f : R3 → ℂ}
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M)
    [NormedSpace ℝ E] (Φ : R3 → E) (x : R3) {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ∀ y ∈ X, ‖Φ (x - y)‖ ≤ (ball x ρ).indicator (fun y => A * (‖x - y‖ ^ 2)⁻¹) y) :
    ‖∫ y in X, f y • Φ (x - y)‖ ≤ M * A * (4 * Real.pi * ρ) :=
  (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (lintegral_smul_kernel_le hX hM hA hfb Φ x hρ hΦ))

/-- Integrability form of `lintegral_smul_kernel_le`. -/
theorem integrable_smul_kernel {X : Set R3} (hX : MeasurableSet X) {f : R3 → ℂ} {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) (Φ : R3 → E) (x : R3)
    (hΦm : AEStronglyMeasurable (fun y => Φ (x - y)) (volume.restrict X)) {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ∀ y ∈ X, ‖Φ (x - y)‖ ≤ (ball x ρ).indicator (fun y => A * (‖x - y‖ ^ 2)⁻¹) y) :
    Integrable (fun y => f y • Φ (x - y)) (volume.restrict X) :=
  ⟨hfm.smul hΦm, (hasFiniteIntegral_iff_norm _).2
    ((lintegral_smul_kernel_le hX hM hA hfb Φ x hρ hΦ).trans_lt ENNReal.ofReal_lt_top)⟩

/-- A bounded set lies in a ball around any point. -/
theorem subset_ball_of_subset_closedBall {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (x : R3) : X ⊆ ball x (‖x‖ + |R| + 1) := by
  intro y hy
  have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hy
  rw [mem_ball, dist_eq_norm]
  calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
    _ < ‖x‖ + |R| + 1 := by linarith [le_abs_self R]

/-- Pass from a pointwise `A ‖x - y‖⁻²` bound on `X ⊆ B(x, ρ)` to the indicator form. -/
theorem indicator_bound_of_subset {E : Type*} [NormedAddCommGroup E] {X : Set R3} {Φ : R3 → E}
    {x : R3} {ρ A : ℝ} (hXρ : X ⊆ ball x ρ) (hΦ : ∀ y ∈ X, ‖Φ (x - y)‖ ≤ A * (‖x - y‖ ^ 2)⁻¹) :
    ∀ y ∈ X, ‖Φ (x - y)‖ ≤ (ball x ρ).indicator (fun y => A * (‖x - y‖ ^ 2)⁻¹) y := by
  intro y hy
  rw [indicator_of_mem (hXρ hy)]
  exact hΦ y hy

/-- From a radial `C ‖z‖⁻²` bound supported on `B̄(0, r)` to the indicator form on `B(x, 2r)`. -/
theorem indicator_bound_of_closedBall {E : Type*} [NormedAddCommGroup E] {X : Set R3}
    {Φ : R3 → E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hΦ : ∀ z, ‖Φ z‖ ≤ (closedBall (0 : R3) r).indicator (fun z => C * (‖z‖ ^ 2)⁻¹) z)
    (x : R3) :
    ∀ y ∈ X, ‖Φ (x - y)‖ ≤ (ball x (2 * r)).indicator (fun y => C * (‖x - y‖ ^ 2)⁻¹) y := by
  intro y _
  have h := hΦ (x - y)
  by_cases hm : x - y ∈ closedBall (0 : R3) r
  · rw [indicator_of_mem hm] at h
    have hb : y ∈ ball x (2 * r) := by
      rw [mem_closedBall, dist_zero_right] at hm
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith
    rw [indicator_of_mem hb]; exact h
  · rw [indicator_of_notMem hm] at h
    exact h.trans (indicator_nonneg (fun _ _ => by positivity) _)

end KernelBounds

/-! ### Section 2: pointwise bounds on the Helmholtz kernel and its gradient -/

section GreenBounds

theorem norm_helmholtzGreen3D_le_inv_sq (k : ℝ) {z : R3} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    ‖helmholtzGreen3D k z‖ ≤ ρ * (‖z‖ ^ 2)⁻¹ := by
  rw [norm_helmholtzGreen3D]
  rcases (norm_nonneg z).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have h4 : ‖z‖ ≤ 4 * Real.pi * ‖z‖ := by nlinarith [Real.pi_gt_three]
    calc (4 * Real.pi * ‖z‖)⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ hpos h4
      _ = ‖z‖ * (‖z‖ ^ 2)⁻¹ := by field_simp
      _ ≤ ρ * (‖z‖ ^ 2)⁻¹ := by gcongr

theorem greenFDeriv1_zero (k : ℝ) : greenFDeriv1 k 0 = 0 := by
  ext v
  simp [greenFDeriv1]

theorem norm_greenFDeriv1_le_inv_sq (k : ℝ) {z : R3} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) :
    ‖greenFDeriv1 k z‖ ≤ (|k| * ρ + 1) * (‖z‖ ^ 2)⁻¹ := by
  rcases (norm_nonneg z).eq_or_lt with h0 | hpos
  · have hz0 : z = 0 := norm_eq_zero.mp h0.symm
    rw [hz0, greenFDeriv1_zero, norm_zero]
    simp
  · have hb := norm_greenFDeriv1_le k hpos le_rfl
    have h4 : ‖z‖ ≤ 4 * Real.pi * ‖z‖ := by nlinarith [Real.pi_gt_three]
    calc ‖greenFDeriv1 k z‖ ≤ (4 * Real.pi * ‖z‖)⁻¹ * (|k| + ‖z‖⁻¹) := hb
      _ ≤ ‖z‖⁻¹ * (|k| + ‖z‖⁻¹) := by gcongr
      _ = (|k| * ‖z‖ + 1) * (‖z‖ ^ 2)⁻¹ := by field_simp
      _ ≤ (|k| * ρ + 1) * (‖z‖ ^ 2)⁻¹ := by gcongr

theorem helmholtzGreen3D_eq_mul (k : ℝ) :
    helmholtzGreen3D k = fun z : R3 =>
      Complex.exp (Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) * (((4 * Real.pi * ‖z‖)⁻¹ : ℝ) : ℂ) := by
  funext z
  unfold helmholtzGreen3D
  rw [div_eq_mul_inv, Complex.ofReal_inv]

theorem contDiffAt_helmholtzGreen3D (k : ℝ) {z : R3} (hz : z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (helmholtzGreen3D k) z := by
  rw [helmholtzGreen3D_eq_mul]
  have hn : ContDiffAt ℝ n (fun z : R3 => ‖z‖) z := contDiffAt_norm ℝ hz
  have hnC : ContDiffAt ℝ n (fun z : R3 => ((‖z‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
  have hexp : ContDiffAt ℝ n (fun z : R3 => Complex.exp (Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)))
      z :=
    Complex.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hnC)
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : ContDiffAt ℝ n (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹) z :=
    (contDiffAt_const.mul hn).inv (by positivity)
  exact hexp.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hinv)

end GreenBounds

/-! ### Section 3: the smoothly cut-off kernel -/

section Cutoff

/-- Smooth radial cutoff: `0` for `‖z‖ ≤ ε`, `1` for `‖z‖ ≥ 2 ε`. -/
def cutoff (ε : ℝ) (z : R3) : ℝ := Real.smoothTransition (ε⁻¹ * ‖z‖ - 1)

/-- The Helmholtz kernel cut off smoothly near the origin. -/
def cutGreen (k ε : ℝ) (z : R3) : ℂ := ((cutoff ε z : ℝ) : ℂ) * helmholtzGreen3D k z

variable {k ε : ℝ}

theorem cutoff_eq_zero (hε : 0 < ε) {z : R3} (hz : ‖z‖ ≤ ε) : cutoff ε z = 0 := by
  unfold cutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : ε⁻¹ * ‖z‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hε]; linarith
  linarith

theorem cutoff_eq_one (hε : 0 < ε) {z : R3} (hz : 2 * ε ≤ ‖z‖) : cutoff ε z = 1 := by
  unfold cutoff
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 ≤ ε⁻¹ * ‖z‖ := by
    rw [le_inv_mul_iff₀ hε]; linarith
  linarith

theorem cutoff_nonneg (ε : ℝ) (z : R3) : 0 ≤ cutoff ε z := Real.smoothTransition.nonneg _

theorem cutoff_le_one (ε : ℝ) (z : R3) : cutoff ε z ≤ 1 := Real.smoothTransition.le_one _

theorem cutGreen_eventuallyEq_zero (hε : 0 < ε) {z : R3} (hz : ‖z‖ < ε) :
    cutGreen k ε =ᶠ[𝓝 z] fun _ => 0 := by
  have hmem : ball (0 : R3) ε ∈ 𝓝 z := isOpen_ball.mem_nhds (by simpa using hz)
  filter_upwards [hmem] with w hw
  have hw' : ‖w‖ ≤ ε := by simpa using (mem_ball_zero_iff.mp hw).le
  simp [cutGreen, cutoff_eq_zero hε hw']

theorem cutGreen_eventuallyEq_green (hε : 0 < ε) {z : R3} (hz : 2 * ε < ‖z‖) :
    cutGreen k ε =ᶠ[𝓝 z] helmholtzGreen3D k := by
  have hmem : {w : R3 | 2 * ε < ‖w‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hz
  filter_upwards [hmem] with w hw
  simp [cutGreen, cutoff_eq_one hε (le_of_lt hw)]

theorem contDiff_smoothTransition_one : ContDiff ℝ 1 Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := 1)

theorem contDiffAt_cutoff {z : R3} (hz : z ≠ 0) : ContDiffAt ℝ 1 (cutoff ε) z := by
  have h : ContDiffAt ℝ 1 (fun w : R3 => ε⁻¹ * ‖w‖ - 1) z :=
    (contDiffAt_const.mul (contDiffAt_norm ℝ hz)).sub contDiffAt_const
  exact contDiff_smoothTransition_one.contDiffAt.comp z h

theorem contDiff_cutGreen (hε : 0 < ε) : ContDiff ℝ 1 (cutGreen k ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < ε
  · exact contDiffAt_const.congr_of_eventuallyEq (cutGreen_eventuallyEq_zero hε hz)
  · have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; exact hz hε
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_cutoff hz0)).mul
      (contDiffAt_helmholtzGreen3D k hz0)

theorem norm_cutGreen_le (z : R3) : ‖cutGreen k ε z‖ ≤ ‖helmholtzGreen3D k z‖ := by
  unfold cutGreen
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg ε z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one ε z)

/-- The cut-off kernel is bounded by `(4 π ε)⁻¹` everywhere. -/
theorem norm_cutGreen_le_const (hε : 0 < ε) (z : R3) :
    ‖cutGreen k ε z‖ ≤ (4 * Real.pi * ε)⁻¹ := by
  by_cases hz : ‖z‖ < ε
  · have h0 : cutGreen k ε z = 0 := (cutGreen_eventuallyEq_zero hε hz).self_of_nhds
    rw [h0, norm_zero]; positivity
  · refine (norm_cutGreen_le z).trans ?_
    rw [norm_helmholtzGreen3D]
    exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])

/-- `‖K_ε - G‖ ≤ 2 ε ‖z‖⁻²` on `B̄(0, 2ε)` and `0` off it. -/
theorem norm_cutGreen_sub_le (hε : 0 < ε) (z : R3) :
    ‖cutGreen k ε z - helmholtzGreen3D k z‖ ≤
      (closedBall (0 : R3) (2 * ε)).indicator (fun z => 2 * ε * (‖z‖ ^ 2)⁻¹) z := by
  by_cases hz : 2 * ε < ‖z‖
  · have hnot : z ∉ closedBall (0 : R3) (2 * ε) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    rw [indicator_of_notMem hnot, (cutGreen_eventuallyEq_green hε hz).self_of_nhds, sub_self,
      norm_zero]
  · have hmem : z ∈ closedBall (0 : R3) (2 * ε) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    rw [indicator_of_mem hmem]
    have hsub : cutGreen k ε z - helmholtzGreen3D k z =
        (((cutoff ε z : ℝ) : ℂ) - 1) * helmholtzGreen3D k z := by
      unfold cutGreen; ring
    rw [hsub, norm_mul]
    have hc : ‖((cutoff ε z : ℝ) : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [cutoff_nonneg ε z, cutoff_le_one ε z]
    calc ‖((cutoff ε z : ℝ) : ℂ) - 1‖ * ‖helmholtzGreen3D k z‖ ≤ 1 * (2 * ε * (‖z‖ ^ 2)⁻¹) :=
          mul_le_mul hc (norm_helmholtzGreen3D_le_inv_sq k (not_lt.mp hz)) (norm_nonneg _)
            zero_le_one
      _ = 2 * ε * (‖z‖ ^ 2)⁻¹ := one_mul _

/-- The derivative of `smoothTransition` is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    contDiff_smoothTransition_one.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with h | h
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.mp h)] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.mp h)] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_max_right _ _

/-- Derivative of the cutoff away from the origin. -/
def cutoffDeriv (ε : ℝ) (z : R3) : R3 →L[ℝ] ℝ :=
  deriv Real.smoothTransition (ε⁻¹ * ‖z‖ - 1) • (ε⁻¹ • (‖z‖⁻¹ • innerSL ℝ z))

theorem hasFDerivAt_cutoff {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (cutoff ε) (cutoffDeriv ε z) z := by
  have hlin : HasFDerivAt (fun w : R3 => ε⁻¹ * ‖w‖ - 1) (ε⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)) z :=
    ((hasFDerivAt_norm_R3 hz).const_mul ε⁻¹).sub_const 1
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (ε⁻¹ * ‖z‖ - 1))
      (ε⁻¹ * ‖z‖ - 1) :=
    (contDiff_smoothTransition_one.differentiable one_ne_zero _).hasDerivAt
  exact hst.comp_hasFDerivAt z hlin

theorem norm_cutoffDeriv_le (hε : 0 < ε) {D : ℝ}
    (hD : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D) (z : R3) :
    ‖cutoffDeriv ε z‖ ≤ D * ε⁻¹ := by
  unfold cutoffDeriv
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
    norm_inv, norm_norm, innerSL_apply_norm]
  have h1 : ‖z‖⁻¹ * ‖z‖ ≤ 1 := by
    rcases (norm_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [inv_mul_cancel₀ hpos.ne']
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  calc |deriv Real.smoothTransition (ε⁻¹ * ‖z‖ - 1)| * (ε⁻¹ * (‖z‖⁻¹ * ‖z‖))
      ≤ D * (ε⁻¹ * 1) :=
        mul_le_mul (hD _) (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le))
          (by positivity) hD0
    _ = D * ε⁻¹ := by ring

theorem hasFDerivAt_cutGreen {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (cutGreen k ε)
      (((cutoff ε z : ℝ) : ℂ) • greenFDeriv1 k z +
        helmholtzGreen3D k z • (Complex.ofRealCLM.comp (cutoffDeriv ε z))) z := by
  have hc : HasFDerivAt (fun w : R3 => ((cutoff ε w : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (cutoffDeriv ε z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_cutoff hz)
  exact hc.mul (hasFDerivAt_helmholtzGreen3D k hz)

/-- **Gradient defect of the cut-off kernel.** `‖∇K_ε(z) - ∇G_k(z)‖ ≤ C ‖z‖⁻²` on `B̄(0, 2ε)` and
`= 0` off it, with `C = |k| + 1 + 2D` independent of `ε ≤ 1/2`. -/
theorem norm_fderiv_cutGreen_sub_le (hε : 0 < ε) (hε2 : 2 * ε ≤ 1) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D) (z : R3) :
    ‖fderiv ℝ (cutGreen k ε) z - greenFDeriv1 k z‖ ≤
      (closedBall (0 : R3) (2 * ε)).indicator
        (fun z => (|k| + 1 + 2 * D) * (‖z‖ ^ 2)⁻¹) z := by
  by_cases hfar : 2 * ε < ‖z‖
  · have hnot : z ∉ closedBall (0 : R3) (2 * ε) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hfar; linarith
    rw [indicator_of_notMem hnot, (cutGreen_eventuallyEq_green hε hfar).fderiv_eq,
      (hasFDerivAt_helmholtzGreen3D k hz0).fderiv, sub_self, norm_zero]
  · have hmem : z ∈ closedBall (0 : R3) (2 * ε) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    rw [indicator_of_mem hmem]
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have hG1 := norm_greenFDeriv1_le_inv_sq k hz1
    rw [mul_one] at hG1
    have hsq : 0 ≤ (‖z‖ ^ 2)⁻¹ := by positivity
    by_cases hnear : ‖z‖ < ε
    · rw [(cutGreen_eventuallyEq_zero hε hnear).fderiv_eq, fderiv_const_apply, zero_sub,
        norm_neg]
      calc ‖greenFDeriv1 k z‖ ≤ (|k| + 1) * (‖z‖ ^ 2)⁻¹ := hG1
        _ ≤ (|k| + 1 + 2 * D) * (‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hsq
    · have hεz : ε ≤ ‖z‖ := not_lt.mp hnear
      have hpos : 0 < ‖z‖ := lt_of_lt_of_le hε hεz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hpos
      rw [(hasFDerivAt_cutGreen hz0).fderiv]
      have hrw : ((cutoff ε z : ℝ) : ℂ) • greenFDeriv1 k z +
            helmholtzGreen3D k z • (Complex.ofRealCLM.comp (cutoffDeriv ε z)) - greenFDeriv1 k z =
          (((cutoff ε z : ℝ) : ℂ) - 1) • greenFDeriv1 k z +
            helmholtzGreen3D k z • (Complex.ofRealCLM.comp (cutoffDeriv ε z)) := by
        ext v
        simp only [add_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrw]
      have hc : ‖((cutoff ε z : ℝ) : ℂ) - 1‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> linarith [cutoff_nonneg ε z, cutoff_le_one ε z]
      have hcd : ‖Complex.ofRealCLM.comp (cutoffDeriv ε z)‖ ≤ D * ε⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [Complex.ofRealCLM_norm, one_mul]
        exact norm_cutoffDeriv_le hε hD z
      have hεinv : ε⁻¹ ≤ 2 * ‖z‖⁻¹ := by
        rw [inv_le_comm₀ hε (by positivity), mul_inv, inv_inv]
        linarith
      have hG : ‖helmholtzGreen3D k z‖ ≤ ‖z‖⁻¹ := by
        rw [norm_helmholtzGreen3D]
        exact inv_anti₀ hpos (by nlinarith [Real.pi_gt_three])
      calc ‖(((cutoff ε z : ℝ) : ℂ) - 1) • greenFDeriv1 k z +
              helmholtzGreen3D k z • (Complex.ofRealCLM.comp (cutoffDeriv ε z))‖
          ≤ ‖((cutoff ε z : ℝ) : ℂ) - 1‖ * ‖greenFDeriv1 k z‖ +
              ‖helmholtzGreen3D k z‖ * ‖Complex.ofRealCLM.comp (cutoffDeriv ε z)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul]
        _ ≤ 1 * ((|k| + 1) * (‖z‖ ^ 2)⁻¹) + ‖z‖⁻¹ * (D * (2 * ‖z‖⁻¹)) :=
            add_le_add (mul_le_mul hc hG1 (norm_nonneg _) zero_le_one)
              (mul_le_mul hG (hcd.trans (mul_le_mul_of_nonneg_left hεinv hD0)) (norm_nonneg _)
                (by positivity))
        _ = (|k| + 1 + 2 * D) * (‖z‖ ^ 2)⁻¹ := by field_simp

/-- Global bound on `∇K_ε`. -/
theorem norm_fderiv_cutGreen_le (hε : 0 < ε) (hε2 : 2 * ε ≤ 1) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D) (z : R3) :
    ‖fderiv ℝ (cutGreen k ε) z‖ ≤
      (|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ + (4 * Real.pi * ε)⁻¹ * (|k| + ε⁻¹) := by
  have hB : 0 ≤ (|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ + (4 * Real.pi * ε)⁻¹ * (|k| + ε⁻¹) := by
    positivity
  by_cases hnear : ‖z‖ < ε
  · rw [(cutGreen_eventuallyEq_zero hε hnear).fderiv_eq, fderiv_const_apply, norm_zero]
    exact hB
  · have hεz : ε ≤ ‖z‖ := not_lt.mp hnear
    have hpos : 0 < ‖z‖ := lt_of_lt_of_le hε hεz
    have h1 := norm_fderiv_cutGreen_sub_le (k := k) hε hε2 hD0 hD z
    have h2 := norm_greenFDeriv1_le k hε hεz
    have h3 : (closedBall (0 : R3) (2 * ε)).indicator
        (fun z => (|k| + 1 + 2 * D) * (‖z‖ ^ 2)⁻¹) z ≤ (|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ := by
      by_cases hm : z ∈ closedBall (0 : R3) (2 * ε)
      · rw [indicator_of_mem hm]
        gcongr
      · rw [indicator_of_notMem hm]; positivity
    calc ‖fderiv ℝ (cutGreen k ε) z‖
        = ‖(fderiv ℝ (cutGreen k ε) z - greenFDeriv1 k z) + greenFDeriv1 k z‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖fderiv ℝ (cutGreen k ε) z - greenFDeriv1 k z‖ + ‖greenFDeriv1 k z‖ := norm_add_le _ _
      _ ≤ (|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ + (4 * Real.pi * ε)⁻¹ * (|k| + ε⁻¹) :=
          add_le_add (h1.trans h3) h2

end Cutoff

/-! ### Section 4: the volume potential of a bounded density is `C¹` -/

section VolumePotential

/-- Helmholtz volume potential `x ↦ ∫_X f(y) G_k(x - y) dy`. -/
def volumePotential (k : ℝ) (X : Set R3) (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y in X, f y • helmholtzGreen3D k (x - y)

/-- Candidate gradient `x ↦ ∫_X f(y) ∇G_k(x - y) dy`. -/
def volumePotentialGrad (k : ℝ) (X : Set R3) (f : R3 → ℂ) (x : R3) : R3 →L[ℝ] ℂ :=
  ∫ y in X, f y • greenFDeriv1 k (x - y)

/-- Potential of the cut-off kernel. -/
def cutPotential (k ε : ℝ) (X : Set R3) (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ y in X, f y • cutGreen k ε (x - y)

/-- Its gradient. -/
def cutPotentialGrad (k ε : ℝ) (X : Set R3) (f : R3 → ℂ) (x : R3) : R3 →L[ℝ] ℂ :=
  ∫ y in X, f y • fderiv ℝ (cutGreen k ε) (x - y)

variable {k : ℝ} {X : Set R3} {R : ℝ} {f : R3 → ℂ} {M : ℝ}

theorem isFiniteMeasure_restrict_of_subset_closedBall (hXsub : X ⊆ closedBall (0 : R3) R) :
    IsFiniteMeasure ((volume : Measure R3).restrict X) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top⟩

theorem integrable_of_bound (hXsub : X ⊆ closedBall (0 : R3) R)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) :
    Integrable f (volume.restrict X) := by
  have := isFiniteMeasure_restrict_of_subset_closedBall hXsub
  exact Integrable.of_bound hfm M hfb

theorem hasFDerivAt_cutPotential (hXsub : X ⊆ closedBall (0 : R3) R)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε ≤ 1)
    (x : R3) :
    HasFDerivAt (cutPotential k ε X f) (cutPotentialGrad k ε X f x) x := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_smoothTransition
  set B : ℝ := (|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ + (4 * Real.pi * ε)⁻¹ * (|k| + ε⁻¹)
  have hfi := integrable_of_bound hXsub hfm hfb
  have hK : ContDiff ℝ 1 (cutGreen k ε) := contDiff_cutGreen hε
  have hKc : Continuous (cutGreen k ε) := hK.continuous
  have hK'c : Continuous (fderiv ℝ (cutGreen k ε)) := hK.continuous_fderiv one_ne_zero
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable
      (fun y => f y • cutGreen k ε (x' - y)) (volume.restrict X) :=
    Eventually.of_forall fun x' =>
      hfm.smul (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun y => f y • cutGreen k ε (x - y)) (volume.restrict X) := by
    refine (hfi.norm.const_mul (4 * Real.pi * ε)⁻¹).mono' hF_meas.self_of_nhds ?_
    filter_upwards with y
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_cutGreen_le_const hε _) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable
      (fun y => f y • fderiv ℝ (cutGreen k ε) (x - y)) (volume.restrict X) :=
    hfm.smul (hK'c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂(volume.restrict X), ∀ x' ∈ ball x 1,
      ‖f y • fderiv ℝ (cutGreen k ε) (x' - y)‖ ≤ B * ‖f y‖ := by
    filter_upwards with y x' _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_fderiv_cutGreen_le hε hε2 hD0 hD _) (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂(volume.restrict X), ∀ x' ∈ ball x 1,
      HasFDerivAt (fun x'' => f y • cutGreen k ε (x'' - y))
        (f y • fderiv ℝ (cutGreen k ε) (x' - y)) x' := by
    filter_upwards with y x' _
    have h1 := ((hK.differentiable one_ne_zero) (x' - y)).hasFDerivAt.comp x'
      ((hasFDerivAt_id x').sub_const y)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (f y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos) hF_meas hF_int
    hF'_meas hbound (hfi.norm.const_mul B) hdiff

theorem continuous_cutPotentialGrad (hXsub : X ⊆ closedBall (0 : R3) R)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε ≤ 1) :
    Continuous (cutPotentialGrad k ε X f) := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_smoothTransition
  have hfi := integrable_of_bound hXsub hfm hfb
  have hK : ContDiff ℝ 1 (cutGreen k ε) := contDiff_cutGreen hε
  have hK'c : Continuous (fderiv ℝ (cutGreen k ε)) := hK.continuous_fderiv one_ne_zero
  refine continuous_of_dominated
    (bound := fun y => ((|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ + (4 * Real.pi * ε)⁻¹ * (|k| + ε⁻¹)) *
      ‖f y‖)
    (fun x => hfm.smul (hK'c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => ?_) (hfi.norm.const_mul _)
    (Eventually.of_forall fun y =>
      (hK'c.comp (continuous_id.sub (continuous_const (y := y)))).const_smul (f y))
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_cutGreen_le hε hε2 hD0 hD _) (norm_nonneg _)

theorem integrable_green_smul (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) (x : R3) :
    Integrable (fun y => f y • helmholtzGreen3D k (x - y)) (volume.restrict X) := by
  have hρ : 0 < ‖x‖ + |R| + 1 := by positivity
  have hXρ := subset_ball_of_subset_closedBall hXsub x
  refine integrable_smul_kernel hX hM hρ.le hfm hfb (helmholtzGreen3D k) x
    ((measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    hρ (indicator_bound_of_subset hXρ fun y hy => ?_)
  have hyb := hXρ hy
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hyb
  exact norm_helmholtzGreen3D_le_inv_sq k hyb.le

theorem measurable_greenFDeriv1 (k : ℝ) : Measurable (greenFDeriv1 k) := by
  unfold greenFDeriv1 greenH1 greenScalar
  fun_prop

theorem integrable_greenFDeriv1_smul (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) (x : R3) :
    Integrable (fun y => f y • greenFDeriv1 k (x - y)) (volume.restrict X) := by
  have hρ : 0 < ‖x‖ + |R| + 1 := by positivity
  have hXρ := subset_ball_of_subset_closedBall hXsub x
  refine integrable_smul_kernel hX hM (by positivity : (0 : ℝ) ≤ |k| * (‖x‖ + |R| + 1) + 1) hfm hfb
    (greenFDeriv1 k) x
    ((measurable_greenFDeriv1 k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    hρ (indicator_bound_of_subset hXρ fun y hy => ?_)
  have hyb := hXρ hy
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hyb
  exact norm_greenFDeriv1_le_inv_sq k hyb.le

theorem integrable_cutGreen_smul (hXsub : X ⊆ closedBall (0 : R3) R)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (x : R3) :
    Integrable (fun y => f y • cutGreen k ε (x - y)) (volume.restrict X) := by
  have hfi := integrable_of_bound hXsub hfm hfb
  have hKc : Continuous (cutGreen k ε) := (contDiff_cutGreen hε).continuous
  refine (hfi.norm.const_mul (4 * Real.pi * ε)⁻¹).mono'
    (hfm.smul (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_cutGreen_le_const hε _) (norm_nonneg _)

theorem integrable_fderiv_cutGreen_smul (hXsub : X ⊆ closedBall (0 : R3) R)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε ≤ 1)
    (x : R3) :
    Integrable (fun y => f y • fderiv ℝ (cutGreen k ε) (x - y)) (volume.restrict X) := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_smoothTransition
  have hfi := integrable_of_bound hXsub hfm hfb
  have hK'c : Continuous (fderiv ℝ (cutGreen k ε)) :=
    (contDiff_cutGreen hε).continuous_fderiv one_ne_zero
  refine (hfi.norm.const_mul
    ((|k| + 1 + 2 * D) * (ε ^ 2)⁻¹ + (4 * Real.pi * ε)⁻¹ * (|k| + ε⁻¹))).mono'
    (hfm.smul (hK'c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_cutGreen_le hε hε2 hD0 hD _) (norm_nonneg _)

/-- `‖P_ε(x) - P(x)‖ ≤ 32 π M ε²`, uniformly in `x`. -/
theorem norm_cutPotential_sub_le (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (x : R3) :
    ‖cutPotential k ε X f x - volumePotential k X f x‖ ≤
      M * (2 * ε) * (4 * Real.pi * (2 * (2 * ε))) := by
  unfold cutPotential volumePotential
  rw [← integral_sub (integrable_cutGreen_smul hXsub hfm hfb hε x)
    (integrable_green_smul hX hXsub hM hfm hfb x)]
  refine (congrArg norm (integral_congr_ae (Eventually.of_forall fun y =>
    (smul_sub (f y) (cutGreen k ε (x - y)) (helmholtzGreen3D k (x - y))).symm))).trans_le ?_
  exact norm_setIntegral_smul_kernel_le hX hM (by positivity) hfb
    (fun z => cutGreen k ε z - helmholtzGreen3D k z) x (by positivity)
    (indicator_bound_of_closedBall (by positivity) (by positivity)
      (fun z => norm_cutGreen_sub_le hε z) x)

/-- `‖∇P_ε(x) - W(x)‖ ≤ 16 π M C ε`, uniformly in `x`. -/
theorem norm_cutPotentialGrad_sub_le (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε2 : 2 * ε ≤ 1)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ D) (x : R3) :
    ‖cutPotentialGrad k ε X f x - volumePotentialGrad k X f x‖ ≤
      M * (|k| + 1 + 2 * D) * (4 * Real.pi * (2 * (2 * ε))) := by
  unfold cutPotentialGrad volumePotentialGrad
  rw [← integral_sub (integrable_fderiv_cutGreen_smul hXsub hfm hfb hε hε2 x)
    (integrable_greenFDeriv1_smul hX hXsub hM hfm hfb x)]
  refine (congrArg norm (integral_congr_ae (Eventually.of_forall fun y =>
    (smul_sub (f y) (fderiv ℝ (cutGreen k ε) (x - y)) (greenFDeriv1 k (x - y))).symm))).trans_le ?_
  exact norm_setIntegral_smul_kernel_le hX hM (by positivity) hfb
    (fun z => fderiv ℝ (cutGreen k ε) z - greenFDeriv1 k z) x (by positivity)
    (indicator_bound_of_closedBall (by positivity) (by positivity)
      (fun z => norm_fderiv_cutGreen_sub_le hε hε2 hD0 hD z) x)

/-- The cut-off radii `ε_n = (2 (n + 1))⁻¹`. -/
def cutRadius (n : ℕ) : ℝ := (2 * ((n : ℝ) + 1))⁻¹

theorem cutRadius_pos (n : ℕ) : 0 < cutRadius n := by unfold cutRadius; positivity

theorem two_mul_cutRadius_le_one (n : ℕ) : 2 * cutRadius n ≤ 1 := by
  unfold cutRadius
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  exact inv_le_one_of_one_le₀ h1

theorem tendsto_cutRadius : Tendsto cutRadius atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos
  exact h.inv_tendsto_atTop

theorem tendstoUniformly_cutPotentialGrad (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 ≤ M)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) :
    TendstoUniformly (fun n => cutPotentialGrad k (cutRadius n) X f)
      (volumePotentialGrad k X f) atTop := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_smoothTransition
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hlim : Tendsto (fun n => M * (|k| + 1 + 2 * D) * (4 * Real.pi * (2 * (2 * cutRadius n))))
      atTop (𝓝 0) := by
    have h := tendsto_cutRadius.const_mul (M * (|k| + 1 + 2 * D) * (16 * Real.pi))
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn x
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_cutPotentialGrad_sub_le hX hXsub hM hfm hfb (cutRadius_pos n)
    (two_mul_cutRadius_le_one n) hD0 hD x) hn

theorem tendsto_cutPotential (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) (x : R3) :
    Tendsto (fun n => cutPotential k (cutRadius n) X f x) atTop
      (𝓝 (volumePotential k X f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _)
    (fun n => norm_cutPotential_sub_le hX hXsub hM hfm hfb (cutRadius_pos n) x) ?_
  have h := (tendsto_cutRadius.mul tendsto_cutRadius).const_mul (M * (32 * Real.pi))
  rw [mul_zero, mul_zero] at h
  exact h.congr fun n => by ring

/-- **The Helmholtz volume potential of a bounded density is differentiable**, with gradient
`∫_X f(y) ∇G_k(x - y) dy`. -/
theorem hasFDerivAt_volumePotential (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) (x : R3) :
    HasFDerivAt (volumePotential k X f) (volumePotentialGrad k X f x) x :=
  hasFDerivAt_of_tendstoUniformly (tendstoUniformly_cutPotentialGrad hX hXsub hM hfm hfb)
    (fun n x => hasFDerivAt_cutPotential hXsub hfm hfb (cutRadius_pos n)
      (two_mul_cutRadius_le_one n) x)
    (fun x => tendsto_cutPotential hX hXsub hM hfm hfb x) x

theorem continuous_volumePotentialGrad (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 ≤ M)
    (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) :
    Continuous (volumePotentialGrad k X f) :=
  (tendstoUniformly_cutPotentialGrad hX hXsub hM hfm hfb).continuous
    (Frequently.of_forall fun n => continuous_cutPotentialGrad (k := k) hXsub hfm hfb
      (cutRadius_pos n) (two_mul_cutRadius_le_one n))

/-- **`C¹` regularity of the Helmholtz volume potential of a bounded density** on all of `ℝ³`. -/
theorem contDiff_volumePotential (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (hfm : AEStronglyMeasurable f (volume.restrict X))
    (hfb : ∀ᵐ y ∂(volume.restrict X), ‖f y‖ ≤ M) :
    ContDiff ℝ 1 (volumePotential k X f) := by
  have h := hasFDerivAt_volumePotential (k := k) hX hXsub hM hfm hfb
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (volumePotential k X f) = volumePotentialGrad k X f from
    funext fun x => (h x).fderiv]
  exact continuous_volumePotentialGrad hX hXsub hM hfm hfb

end VolumePotential

/-! ### Section 5: from the distributional equation to the gradient weak form -/

section WeakForm

/-- **Distributional ⇒ gradient weak form.** A `C¹` function that solves
`Δu + (k² + q) u = 0` against every Schwartz test function, with `q` essentially bounded,
solves it in the gradient weak form `IsWeakHelmholtzOn` on every set. -/
theorem isWeakHelmholtzOn_of_distributional (S : Set R3) {k : ℝ} {q U : R3 → ℂ}
    (hU : ContDiff ℝ 1 U) (hqm : AEStronglyMeasurable q volume) {C : ℝ}
    (hqb : ∀ᵐ x ∂(volume : Measure R3), ‖q x‖ ≤ C)
    (hdist : ∀ φ : 𝓢(R3, ℂ), ∫ x, U x * (Δ φ x + ((k : ℂ) ^ 2 + q x) * φ x) = 0) :
    IsWeakHelmholtzOn S k q U := by
  intro ψ hψ hcs _
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hDψ : ∀ i, ContDiff ℝ 1 (fun y => fderiv ℝ ψ y (e i)) := fun i =>
    (hψ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDψcs : ∀ i, HasCompactSupport fun y => fderiv ℝ ψ y (e i) := fun i =>
    (hcs.fderiv ℝ).mono fun y hy h0 => hy (by simp [h0])
  have hD2c : ∀ i, Continuous fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) :=
    fun i => ((hDψ i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD2cs : ∀ i, HasCompactSupport fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) :=
    fun i => ((hDψcs i).fderiv ℝ).mono fun y hy h0 => hy (by simp [h0])
  have hDU : ∀ i, Continuous fun y => fderiv ℝ U y (e i) := fun i =>
    (hU.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hterm : ∀ i, ∫ y, fderiv ℝ U y (e i) * fderiv ℝ ψ y (e i) =
      -∫ y, fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) * U y := fun i => by
    rw [← integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hD2c i).mul hU.continuous).integrable_of_hasCompactSupport (hD2cs i).mul_right)
      (((hDψ i).continuous.mul (hDU i)).integrable_of_hasCompactSupport (hDψcs i).mul_right)
      (((hDψ i).continuous.mul hU.continuous).integrable_of_hasCompactSupport (hDψcs i).mul_right)
      (fun y _ => ((hDψ i).differentiable one_ne_zero) y)
      (fun y _ => (hU.differentiable one_ne_zero) y)]
    congr 1
    funext y
    ring
  let φ : 𝓢(R3, ℂ) := hcs.toSchwartzMap hψ
  have hφ : ∀ y, φ y = ψ y := fun y => rfl
  have hlap : ∀ y, Δ φ y = ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) := by
    intro y
    rw [SchwartzMap.laplacian_apply]
    have hfun : (φ : R3 → ℂ) = ψ := rfl
    rw [hfun, congr_fun (laplacian_eq_iteratedFDeriv_orthonormalBasis ψ e) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fderiv_fderiv_apply hψ2]
  have hint1 : Integrable (fun y => U y * Δ φ y) := by
    have hfun : (fun y => U y * Δ φ y) =
        fun y => ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) * U y := by
      funext y; rw [hlap y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hfun]
    exact integrable_finsetSum _ fun i _ =>
      ((hD2c i).mul hU.continuous).integrable_of_hasCompactSupport (hD2cs i).mul_right
  have hUψ : Integrable (fun y => U y * ψ y) :=
    (hU.continuous.mul hψ2.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hint2 : Integrable (fun y => U y * (((k : ℂ) ^ 2 + q y) * φ y)) := by
    have h := hUψ.bdd_mul (c := ‖(k : ℂ) ^ 2‖ + C) (aestronglyMeasurable_const.add hqm) (by
      filter_upwards [hqb] with y hy
      exact (norm_add_le _ _).trans (add_le_add le_rfl hy))
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [hφ, Pi.add_apply]
    ring
  have hsplit : (∫ y, U y * Δ φ y) + ∫ y, U y * (((k : ℂ) ^ 2 + q y) * φ y) = 0 := by
    rw [← integral_add hint1 hint2, ← hdist φ]
    congr 1
    funext y
    ring
  rw [integral_finsetSum (f := fun i y => fderiv ℝ U y (e i) * fderiv ℝ ψ y (e i)) _ fun i _ =>
    ((hDU i).mul (hDψ i).continuous).integrable_of_hasCompactSupport (hDψcs i).mul_left]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum
    (f := fun i y => fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) * U y) _ fun i _ =>
    ((hD2c i).mul hU.continuous).integrable_of_hasCompactSupport (hD2cs i).mul_right]
  have hL : (∫ y, ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z (e i)) y (e i) * U y) =
      ∫ y, U y * Δ φ y := by
    congr 1
    funext y
    rw [hlap y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hL, eq_neg_of_add_eq_zero_left hsplit, neg_neg]
  congr 1
  funext y
  rw [hφ]
  ring

end WeakForm

/-! ### Section 6: the physical total field -/

section Physical

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

theorem helmholtzVolumeRaw_eq_volumePotential (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    helmholtzVolumeRaw k η u =
      fun x => ((k ^ 2 : ℝ) : ℂ) * volumePotential k X (fun y => (η : L2R 3) y * u y) x := by
  funext x
  unfold helmholtzVolumeRaw volumePotential
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  ring

theorem coeFn_lInfToSupportedL2_ae (η : LInfR3 X) :
    (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volume]
      contrastExt X η := by
  rw [lInfToSupportedL2_coe]
  exact contrastExtL2_coeFn hX hR hXsub η

theorem ae_norm_lInfToSupportedL2_mul_le (η u : LInfR3 X) :
    ∀ᵐ y ∂(volume.restrict X),
      ‖((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y‖ ≤ ‖η‖ * ‖u‖ := by
  have h1 : ∀ᵐ y ∂(volume.restrict X),
      ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y = (η : R3 → ℂ) y := by
    filter_upwards [ae_restrict_of_ae (s := X) (coeFn_lInfToSupportedL2_ae hX hR hXsub η),
      ae_restrict_mem hX] with y hy hyX
    rw [hy, contrastExt, indicator_of_mem hyX]
  filter_upwards [h1, ae_norm_lInfR3_le_norm η, ae_norm_lInfR3_le_norm u] with y h hη hu
  rw [h, norm_mul]
  exact mul_le_mul hη hu (norm_nonneg _) (norm_nonneg _)

theorem contDiff_planeWaveFun (k : ℝ) (θ : R3) : ContDiff ℝ 1 (planeWaveFun k θ) := by
  unfold planeWaveFun
  have hin : ContDiff ℝ 1 (fun x : R3 => ((⟪x, θ⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
  exact Complex.contDiff_exp.comp (contDiff_const.mul hin)

/-- **The physical total field of a bounded contrast is `C¹` on all of `ℝ³`**, for every
`u ∈ L^∞(X)` (no Lippmann–Schwinger equation needed). -/
theorem contDiff_totalWavefield3D (k : ℝ) (θ : R3) (η u : LInfR3 X) :
    ContDiff ℝ 1 (totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u) := by
  have hfm : AEStronglyMeasurable
      (fun y => ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y)
      (volume.restrict X) :=
    (Lp.aestronglyMeasurable
      ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3)).restrict.mul
      (Lp.aestronglyMeasurable u)
  have hV := contDiff_volumePotential (k := k) hX hXsub (by positivity) hfm
    (ae_norm_lInfToSupportedL2_mul_le hX hR hXsub η u)
  have heq : totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u =
      fun x => planeWaveFun k θ x + ((k ^ 2 : ℝ) : ℂ) *
        volumePotential k X
          (fun y => ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y) x := by
    funext x
    unfold totalWavefield3D
    rw [helmholtzVolumeRaw_eq_volumePotential hX]
  rw [heq]
  exact (contDiff_planeWaveFun k θ).add (contDiff_const.mul hV)

/-- **The physical total field solves the gradient weak Helmholtz equation** on every set, for
every bounded contrast and every Lippmann–Schwinger solution. -/
theorem isWeakHelmholtzOn_totalWavefield3D (S : Set R3) {k : ℝ} {θ : R3} (hθ : ‖θ‖ = 1)
    (η : LInfR3 X) {u : LInfR3 X}
    (hls : ∀ᵐ x ∂(volume.restrict X),
      u x = totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u x) :
    IsWeakHelmholtzOn S k (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η x)
      (totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u) := by
  refine isWeakHelmholtzOn_of_distributional S (contDiff_totalWavefield3D hX hR hXsub k θ η u)
    (aestronglyMeasurable_contrastPotential hX k η) (ae_norm_contrastPotential_le hX k η)
    fun φ => ?_
  rw [← helmholtz_lippmannSchwinger_distributional_pde k hθ hR hXsub hls φ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lInfToSupportedL2_ae hX hR hXsub η] with x hx
  have hind : X.indicator
      (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) : R3 → ℂ) x =
      contrastExt X η x := by
    by_cases hxX : x ∈ X
    · rw [indicator_of_mem hxX, hx]
    · rw [indicator_of_notMem hxX, contrastExt, indicator_of_notMem hxX]
  rw [hind]
  push_cast
  ring

/-- The `L^∞(X)` restriction of the physical total field is the Lippmann–Schwinger solution. -/
theorem continuousToLInfR3_totalWavefield3D {k : ℝ} {θ : R3} (η : LInfR3 X) {u : LInfR3 X}
    (hls : ∀ᵐ x ∂(volume.restrict X),
      u x = totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u x)
    (hc : Continuous (totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u)) :
    continuousToLInfR3 hX hXsub hc = u := by
  refine Lp.ext ?_
  filter_upwards [continuousToLInfR3_coeFn hX hXsub hc, hls] with x h1 h2
  rw [h1, h2]

/-- **PHYSICAL BOX DUALITY.** For every bounded contrast `η ∈ L^∞(X)` (possibly discontinuous)
and every Lippmann–Schwinger solution `u` for incidence `θ`, the complex-angle far field of the
physical scattering problem equals `-1/(4π)` times the six-face flux of the physical total field.
No regularity is assumed. -/
theorem farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical {L : ℝ} (hRL : 2 * R < L)
    {k : ℝ} (hk : k ≠ 0) {θ : R3} (hθ : ‖θ‖ = 1) (η : LInfR3 X) {u : LInfR3 X}
    (hls : ∀ᵐ x ∂(volume.restrict X),
      u x = totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u x)
    (ξ : R3) {s : ℝ} (hs : 0 < s) :
    farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η) u
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        boxBoundaryFluxND (cgoFrame ξ) L
          (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s))))
          (totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u) := by
  have hU := contDiff_totalWavefield3D hX hR hXsub k θ η u
  have h := farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX hR hXsub hRL one_pos hk η
    ξ hs hU (isWeakHelmholtzOn_totalWavefield3D hX hR hXsub _ hθ η hls)
  rwa [continuousToLInfR3_totalWavefield3D hX hR hXsub η hls] at h

/-- **PHYSICAL CAUCHY-DATA UNIQUENESS.** Two bounded contrasts whose physical total fields (any
incidences `θ₁, θ₂`) have the same Dirichlet and normal-Neumann traces on the six faces of
`∂Q_L(cgoFrame ξ)` have the same complex-angle far field at `Ψ(φ₀, θ₀)`. -/
theorem farField_cgo_eq_of_matching_box_cauchy_data_3D_physical {L : ℝ} (hRL : 2 * R < L)
    {k : ℝ} (hk : k ≠ 0) {θ₁ θ₂ : R3} (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) {η₁ η₂ : LInfR3 X}
    {u₁ u₂ : LInfR3 X}
    (hls₁ : ∀ᵐ x ∂(volume.restrict X),
      u₁ x = totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁ x)
    (hls₂ : ∀ᵐ x ∂(volume.restrict X),
      u₂ x = totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂ x)
    (ξ : R3) {s : ℝ} (hs : 0 < s)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁
          (boxPoint (cgoFrame ξ) j (L / 2) y) =
        totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂
          (boxPoint (cgoFrame ξ) j (L / 2) y) ∧
      totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁
          (boxPoint (cgoFrame ξ) j (-L / 2) y) =
        totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂
          (boxPoint (cgoFrame ξ) j (-L / 2) y))
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁)
          (boxPoint (cgoFrame ξ) j (L / 2) y) =
        dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂)
          (boxPoint (cgoFrame ξ) j (L / 2) y) ∧
      dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁)
          (boxPoint (cgoFrame ξ) j (-L / 2) y) =
        dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂)
          (boxPoint (cgoFrame ξ) j (-L / 2) y)) :
    farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₁) u₁
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₂) u₂
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) := by
  have hU₁ := contDiff_totalWavefield3D hX hR hXsub k θ₁ η₁ u₁
  have hU₂ := contDiff_totalWavefield3D hX hR hXsub k θ₂ η₂ u₂
  have h := farField_cgo_eq_of_matching_box_cauchy_data_3D_weak hX hR hXsub hRL one_pos hk ξ hs
    hU₁ hU₂ (isWeakHelmholtzOn_totalWavefield3D hX hR hXsub _ hθ₁ η₁ hls₁)
    (isWeakHelmholtzOn_totalWavefield3D hX hR hXsub _ hθ₂ η₂ hls₂) hD hN
  rwa [continuousToLInfR3_totalWavefield3D hX hR hXsub η₁ hls₁,
    continuousToLInfR3_totalWavefield3D hX hR hXsub η₂ hls₂] at h

/-- **PHYSICAL BOUNDARY STABILITY.** The far-field stability bound of
`norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak`, for the physical total fields of
two bounded contrasts, with no regularity hypothesis. -/
theorem norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical {L δD δN : ℝ}
    (hRL : 2 * R < L) {k : ℝ} (hk : k ≠ 0) {θ₁ θ₂ : R3} (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1)
    {η₁ η₂ : LInfR3 X} {u₁ u₂ : LInfR3 X}
    (hls₁ : ∀ᵐ x ∂(volume.restrict X),
      u₁ x = totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁ x)
    (hls₂ : ∀ᵐ x ∂(volume.restrict X),
      u₂ x = totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂ x)
    (ξ : R3) {s : ℝ} (hs : 0 < s)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁
          (boxPoint (cgoFrame ξ) j (L / 2) y) -
        totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂
          (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δD ∧
      ‖totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁
          (boxPoint (cgoFrame ξ) j (-L / 2) y) -
        totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂
          (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δD)
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv (cgoFrame ξ) j
          (fun x => totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁ x -
            totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂ x)
          (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δN ∧
      ‖dirDeriv (cgoFrame ξ) j
          (fun x => totalWavefield3D k θ₁ (lInfToSupportedL2 hX hR hXsub η₁) u₁ x -
            totalWavefield3D k θ₂ (lInfToSupportedL2 hX hR hXsub η₂) u₂ x)
          (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δN) :
    ‖farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₁) u₁
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) -
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₂) u₂
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s))‖ ≤
      3 * L ^ 2 / (2 * Real.pi) *
        (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
        Real.exp ((L / 2) * cgoBeta ξ s) := by
  have hU₁ := contDiff_totalWavefield3D hX hR hXsub k θ₁ η₁ u₁
  have hU₂ := contDiff_totalWavefield3D hX hR hXsub k θ₂ η₂ u₂
  have h := norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak hX hR hXsub hRL one_pos
    hk ξ hs hU₁ hU₂ (isWeakHelmholtzOn_totalWavefield3D hX hR hXsub _ hθ₁ η₁ hls₁)
    (isWeakHelmholtzOn_totalWavefield3D hX hR hXsub _ hθ₂ η₂ hls₂) hD hN
  rwa [continuousToLInfR3_totalWavefield3D hX hR hXsub η₁ hls₁,
    continuousToLInfR3_totalWavefield3D hX hR hXsub η₂ hls₂] at h

end Physical

end MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D
