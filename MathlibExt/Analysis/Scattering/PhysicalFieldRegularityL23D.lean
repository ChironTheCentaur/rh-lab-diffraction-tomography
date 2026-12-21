/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D

/-!
# Box duality for square-integrable contrasts

The rough-contrast box duality of `RoughContrastBoxDuality` / `RoughContrastStability` and its
physical form in `PhysicalFieldRegularity3D` need a `C¹` total field, which an essentially bounded
contrast produces. Main's contrast class is `SupportedL2 X hX` (`L²`); for such `η` the total field
`totalWavefield3D k θ η u` is only `H²_loc` inside `X` and need not be `C¹`. This file proves the
duality for EVERY `η ∈ SupportedL2 X hX` and EVERY `u ∈ L^∞(X)`, with no trace theory: the box
faces lie outside `X`, where the field is smooth.

Route.
1. Weak Helmholtz equation with a source, `Δu + k² u = -F` (`IsWeakHelmholtzSourceOn`), and its
   box Green identity `∫_Q (u (Δv + k² v) + F v) = flux(u, v)` for `C¹` `u` and bounded `F`
   (mollification, as in `box_weak_helmholtz_green_identity_ND`).
2. Bounded contrasts: the total field is `C¹` (`PhysicalFieldRegularity3D`) and solves the source
   equation with `F = k² 1_X η u` for ANY `u` (main's distributional PDEs), so the duality holds for
   every `u ∈ L^∞(X)`, not only Lippmann–Schwinger solutions.
3. `L²` contrasts: truncate `η_n = η 1{|η| ≤ n} ∈ L^∞`. Then `η_n u → η u` in `L¹(X)`; on the
   faces (distance `≥ L/2 - R` from `X`) the potentials and their gradients converge with uniform
   bounds, and the far fields converge by dominated convergence.

## Main results

* `box_weak_helmholtz_source_green_identity_ND`: box Green identity for weak solutions with source.
* `farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_bounded`: duality, bounded `η`, any `u`.
* `hasFDerivAt_volumePotential_exterior`, `continuousAt_volumePotentialGrad_exterior`,
  `tendsto_volumePotential_of_dist`: potentials of integrable densities off the scatterer.
* **`farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2`**: for every `η ∈ SupportedL2 X hX`,
  every `u ∈ L^∞(X)`, `A_∞^ℂ(η, u)(Ψ(φ₀, θ₀)) = -(4π)⁻¹ flux(v, totalWavefield3D k θ η u)`.
* `farField_cgo_eq_of_matching_box_cauchy_data_3D_L2`: Cauchy-data uniqueness for `L²` contrasts.
* `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2`: boundary stability for `L²`
  contrasts (same constant as `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak`).

## Honest scope

Three dimensions, `k ≠ 0`, unit incidence `θ`, `X ⊆ closedBall 0 R`, box side `L > 2R`. The
identities hold for any `u ∈ L^∞(X)`; they are statements about the PHYSICAL far field when `u`
is the Lippmann–Schwinger solution (which exists for passive `L²` contrasts by
`ForwardFieldExistencePassiveL23DND`, not imported here). No regularity of the field inside `X`
is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D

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
open MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D

/-! ### 1. Weak Helmholtz equation with a source term, and its box Green identity -/

section SourceBox

variable {d m : ℕ}

/-- Weak (gradient-form) Helmholtz equation with source, `Δu + k² u = -F` on `S`:
`∫ ∇u · ∇ψ = ∫ (k² u + F) ψ` for every smooth compactly supported `ψ` with `tsupport ψ ⊆ S`. -/
def IsWeakHelmholtzSourceOn (S : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (F u : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ S →
    ∫ y, ∑ i, fderiv ℝ u y (EuclideanSpace.basisFun (Fin d) ℝ i) *
        fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin d) ℝ i) =
      ∫ y, ((k : ℂ) ^ 2 * u y + F y) * ψ y

/-- **Weak source equation ⇒ pointwise equation for the mollification:**
`Δ(ρ ⋆ u)(x) = -(ρ ⋆ (k² u + F))(x)`. -/
theorem laplacian_mollify_of_weakSource (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {F u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ 1 u) (hweak : IsWeakHelmholtzSourceOn S k F u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : Metric.closedBall x φ.rOut ⊆ S) :
    laplacian (mollify φ u) x = -mollify φ (fun y => (k : ℂ) ^ 2 * u y + F y) x := by
  rw [laplacian_mollify_eq φ hu x, mollify_apply_eq_integral,
    hweak _ (contDiff_mollifyTest φ x) (hasCompactSupport_mollifyTest φ x)
      ((tsupport_mollifyTest_subset φ x).trans hx)]

/-- **Box Green identity with a source.** For `u ∈ C¹` solving `Δu + k² u = -F` weakly on a
`δ`-neighbourhood of the box, `F` essentially bounded, and `v ∈ C²`:
`∫_{Q_L} (u (Δv + k² v) + F v) = boxBoundaryFluxND b L u v`. -/
theorem box_weak_helmholtz_source_green_identity_ND
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) (k : ℝ) {F u v : Rd (m + 1) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v)
    (hF : AEStronglyMeasurable F volume) (hFM : ∀ᵐ x ∂volume, ‖F x‖ ≤ M)
    (hweak : IsWeakHelmholtzSourceOn (Metric.thickening δ (boxSetND b L)) k F u) :
    ∫ x in boxSetND b L, (u x * (laplacian v x + (k : ℂ) ^ 2 * v x) + F x * v x) =
      boxBoundaryFluxND b L u v := by
  set φ : ℕ → ContDiffBump (0 : Rd (m + 1)) := bumpSeq hδ with hφdef
  set g : Rd (m + 1) → ℂ := fun y => (k : ℂ) ^ 2 * u y + F y with hgdef
  set K : Set (Rd (m + 1)) := Metric.cthickening δ (closedBoxND b L) with hKdef
  have hK : IsCompact K := (isCompact_closedBoxND b L).cthickening
  have hball : ∀ n, ∀ x ∈ closedBoxND b L, Metric.closedBall x (φ n).rOut ⊆ K := fun n x hx =>
    (Metric.closedBall_subset_closedBall (bumpSeq_rOut_lt hδ n).le).trans
      (Metric.closedBall_subset_cthickening hx δ)
  have hballS : ∀ n, ∀ x ∈ boxSetND b L,
      Metric.closedBall x (φ n).rOut ⊆ Metric.thickening δ (boxSetND b L) := fun n x hx y hy =>
    Metric.mem_thickening_iff.mpr ⟨x, hx, lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
      (bumpSeq_rOut_lt hδ n)⟩
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨Md, hMd⟩ := hK.exists_bound_of_continuousOn hDu.continuousOn
  have hgbd : ∀ {C : Set (Rd (m + 1))} {Mc : ℝ}, (∀ y ∈ C, ‖u y‖ ≤ Mc) →
      ∀ᵐ y ∂volume, y ∈ C → ‖g y‖ ≤ k ^ 2 * Mc + M := by
    intro C Mc hMc
    filter_upwards [hFM] with y hy hyC
    have hk2 : ‖(k : ℂ) ^ 2‖ = k ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hgdef]
    dsimp only
    refine (norm_add_le _ _).trans (add_le_add ?_ hy)
    rw [norm_mul, hk2]
    exact mul_le_mul_of_nonneg_left (hMc y hyC) (sq_nonneg k)
  have hgK := hgbd hMu
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_const.mul hu.continuous.aestronglyMeasurable).add hF
  have hg_loc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro C hC
    obtain ⟨Mc, hMc⟩ := hC.exists_bound_of_continuousOn hu.continuous.continuousOn
    refine Measure.integrableOn_of_bounded (M := k ^ 2 * Mc + M) hC.measure_lt_top.ne
      hg_meas ?_
    rw [ae_restrict_iff' hC.measurableSet]
    exact hgbd hMc
  have hun : ∀ n, ContDiff ℝ 2 (mollify (φ n) u) := fun n =>
    contDiff_mollify (φ n) hu.continuous.locallyIntegrable
  have hgn : ∀ n, ContDiff ℝ 2 (mollify (φ n) g) := fun n => contDiff_mollify (φ n) hg_loc
  have hid : ∀ n, ∫ x in boxSetND b L,
      (mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x) =
      boxBoundaryFluxND b L (mollify (φ n) u) v := by
    intro n
    rw [← box_greens_second_identity_ND b hL (hun n) hv]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
    rw [laplacian_mollify_of_weakSource (φ n) hu hweak (hballS n x hx)]
    ring
  have hΔv : Continuous (laplacian v) := by
    rw [show laplacian v = fun x => ∑ j, dirDeriv2 b j v x from
      funext (laplacian_eq_sum_dirDeriv2 b v)]
    exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b j hv
  obtain ⟨V2, hV2⟩ := (isCompact_closedBoxND b L).exists_bound_of_continuousOn hΔv.continuousOn
  obtain ⟨V0, hV0⟩ :=
    (isCompact_closedBoxND b L).exists_bound_of_continuousOn hv.continuous.continuousOn
  have hlimL : Tendsto (fun n => ∫ x in boxSetND b L,
      (mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x)) atTop
      (𝓝 (∫ x in boxSetND b L, (u x * laplacian v x + g x * v x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Mu * V2 + (k ^ 2 * Mu + M) * V0)
      (fun n => (((hun n).continuous.mul hΔv).add
        ((hgn n).continuous.mul hv.continuous)).aestronglyMeasurable)
      (integrableOn_const ((measure_mono (boxSetND_subset_closedBoxND b L)).trans_lt
        (isCompact_closedBoxND b L).measure_lt_top).ne) (fun n => ?_) ?_
    · rw [ae_restrict_iff' (measurableSet_boxSetND b L)]
      refine Eventually.of_forall fun x hx => ?_
      have hxc := boxSetND_subset_closedBoxND b L hx
      have h1 : ‖mollify (φ n) u x‖ ≤ Mu :=
        norm_mollify_le _ (Eventually.of_forall fun y hy => hMu y (hball n x hxc hy))
      have h2 : ‖mollify (φ n) g x‖ ≤ k ^ 2 * Mu + M :=
        norm_mollify_le _ (hgK.mono fun y hy hyb => hy (hball n x hxc hyb))
      calc ‖mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x‖
          ≤ ‖mollify (φ n) u x‖ * ‖laplacian v x‖ + ‖mollify (φ n) g x‖ * ‖v x‖ := by
            rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
        _ ≤ Mu * V2 + (k ^ 2 * Mu + M) * V0 :=
            add_le_add (mul_le_mul h1 (hV2 x hxc) (norm_nonneg _) ((norm_nonneg _).trans h1))
              (mul_le_mul h2 (hV0 x hxc) (norm_nonneg _) ((norm_nonneg _).trans h2))
    · have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
        (tendsto_bumpSeq_rOut hδ) (Eventually.of_forall (bumpSeq_rOut_le hδ)) hg_loc
      refine ae_restrict_of_ae ?_
      filter_upwards [hae] with x hx
      exact ((tendsto_mollify_bumpSeq hδ hu.continuous x).mul_const _).add (hx.mul_const _)
  have hlimR : Tendsto (fun n => boxBoundaryFluxND b L (mollify (φ n) u) v) atTop
      (𝓝 (boxBoundaryFluxND b L u v)) := by
    unfold boxBoundaryFluxND
    refine tendsto_finsetSum _ fun j _ => ?_
    have hDvj : Continuous (dirDeriv b j v) := continuous_dirDeriv b j hv
    obtain ⟨V1, hV1⟩ :=
      (isCompact_closedBoxND b L).exists_bound_of_continuousOn hDvj.continuousOn
    have hDuj : Continuous fun y => dirDeriv b j u y := hDu.clm_apply continuous_const
    have hp : ∀ {t : ℝ}, t ∈ Set.Icc (-L / 2) (L / 2) → ∀ n, ∀ y ∈ boxCube m L,
        ‖mollify (φ n) u (boxPoint b j t y)‖ ≤ Mu ∧
          ‖dirDeriv b j (mollify (φ n) u) (boxPoint b j t y)‖ ≤ Md ∧
          ‖v (boxPoint b j t y)‖ ≤ V0 ∧ ‖dirDeriv b j v (boxPoint b j t y)‖ ≤ V1 := by
      intro t ht n y hy
      have hpc := boxPoint_mem_closedBoxND b ht j hy
      refine ⟨norm_mollify_le _ (Eventually.of_forall fun z hz => hMu z (hball n _ hpc hz)), ?_,
        hV0 _ hpc, hV1 _ hpc⟩
      rw [dirDeriv_mollify (φ n) hu b j]
      refine norm_mollify_le _ (Eventually.of_forall fun z hz => ?_)
      calc ‖dirDeriv b j u z‖ ≤ ‖fderiv ℝ u z‖ * ‖b j‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u z‖ := by rw [b.orthonormal.1 j, mul_one]
        _ ≤ Md := hMd z (hball n _ hpc hz)
    have htop : L / 2 ∈ Set.Icc (-L / 2) (L / 2) := ⟨by linarith, le_rfl⟩
    have hbot : -L / 2 ∈ Set.Icc (-L / 2) (L / 2) := ⟨le_rfl, by linarith⟩
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (Mu * V1 + Md * V0) + (Mu * V1 + Md * V0))
      (fun n => (continuous_boxFaceWronskian b L (hun n) hv j).aestronglyMeasurable)
      (integrableOn_const (by rw [volume_boxCube m hL.le]; exact ENNReal.ofReal_ne_top))
      (fun n => ?_) (Eventually.of_forall fun y => ?_)
    · rw [ae_restrict_iff' (measurableSet_boxCube m L)]
      refine Eventually.of_forall fun y hy => ?_
      obtain ⟨a1, a2, a3, a4⟩ := hp htop n y hy
      obtain ⟨b1, b2, b3, b4⟩ := hp hbot n y hy
      unfold boxFaceWronskian
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
        first
        | exact mul_le_mul a1 a4 (norm_nonneg _) ((norm_nonneg _).trans a1)
        | exact mul_le_mul a2 a3 (norm_nonneg _) ((norm_nonneg _).trans a2)
        | exact mul_le_mul b1 b4 (norm_nonneg _) ((norm_nonneg _).trans b1)
        | exact mul_le_mul b2 b3 (norm_nonneg _) ((norm_nonneg _).trans b2)
    · unfold boxFaceWronskian
      simp only [dirDeriv_mollify _ hu b j]
      exact (((tendsto_mollify_bumpSeq hδ hu.continuous _).mul_const _).sub
          ((tendsto_mollify_bumpSeq hδ hDuj _).mul_const _)).sub
        (((tendsto_mollify_bumpSeq hδ hu.continuous _).mul_const _).sub
          ((tendsto_mollify_bumpSeq hδ hDuj _).mul_const _))
  have hseq : (fun n => ∫ x in boxSetND b L,
      (mollify (φ n) u x * laplacian v x + mollify (φ n) g x * v x)) =
        fun n => boxBoundaryFluxND b L (mollify (φ n) u) v := funext hid
  rw [hseq] at hlimL
  rw [← tendsto_nhds_unique hlimL hlimR]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  rw [hgdef]
  ring

/-- With `F = q u`, the source form is the `q`-form of `RoughContrastBoxDuality`. -/
theorem isWeakHelmholtzSourceOn_iff {S : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {q u : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsWeakHelmholtzSourceOn S k (fun y => q y * u y) u ↔ IsWeakHelmholtzOn S k q u := by
  unfold IsWeakHelmholtzSourceOn IsWeakHelmholtzOn
  have h : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℂ,
      (fun y => ((k : ℂ) ^ 2 * u y + q y * u y) * ψ y) =
        fun y => ((k : ℂ) ^ 2 + q y) * u y * ψ y := fun ψ => funext fun y => by ring
  simp only [h]

end SourceBox

/-! ### 2. Distributional source equation ⇒ weak source equation; the bounded case -/

section Bounded

/-- **Distributional ⇒ gradient weak form, with source.** A `C¹` field `U` with
`∫ U (Δφ + k² φ) = -∫ F φ` for every compactly supported Schwartz `φ`, `F` essentially
bounded, solves `IsWeakHelmholtzSourceOn` on every set. -/
theorem isWeakHelmholtzSourceOn_of_distributional (S : Set R3) {k : ℝ} {F U : R3 → ℂ}
    (hU : ContDiff ℝ 1 U) (hFm : AEStronglyMeasurable F volume) {C : ℝ}
    (hFb : ∀ᵐ x ∂(volume : Measure R3), ‖F x‖ ≤ C)
    (hdist : ∀ φ : 𝓢(R3, ℂ), HasCompactSupport (φ : R3 → ℂ) →
      ∫ x, U x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ x, F x * φ x) :
    IsWeakHelmholtzSourceOn S k F U := by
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
  have hint2 : Integrable (fun y => U y * ((k : ℂ) ^ 2 * φ y)) :=
    (hUψ.const_mul ((k : ℂ) ^ 2)).congr (Eventually.of_forall fun y => by
      simp only [hφ]; ring)
  have hFψ : Integrable (fun y => F y * φ y) :=
    (hψ2.continuous.integrable_of_hasCompactSupport hcs).bdd_mul (c := C) hFm hFb
  have hd := hdist φ hcs
  have e1 : ∫ y, U y * (Δ φ y + (k : ℂ) ^ 2 * φ y) =
      (∫ y, U y * Δ φ y) + ∫ y, U y * ((k : ℂ) ^ 2 * φ y) := by
    rw [← integral_add hint1 hint2]
    congr 1
    funext y
    ring
  have e2 : ∫ y, ((k : ℂ) ^ 2 * U y + F y) * ψ y =
      (∫ y, U y * ((k : ℂ) ^ 2 * φ y)) + ∫ y, F y * φ y := by
    rw [← integral_add hint2 hFψ]
    congr 1
    funext y
    simp only [hφ]
    ring
  have hsplit : (∫ y, U y * Δ φ y) = -∫ y, ((k : ℂ) ^ 2 * U y + F y) * ψ y := by
    linear_combination hd - e1 + e2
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
  rw [hL, hsplit, neg_neg]

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- The scattering source `k² 1_X η u` of the volume potential. -/
def contrastSource (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * X.indicator (fun y => (η : L2R 3) y * u y) x

theorem aestronglyMeasurable_contrastSource (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (contrastSource hX k η u) volume :=
  aestronglyMeasurable_const.mul ((aestronglyMeasurable_indicator_iff hX).mpr
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)))

theorem ae_norm_contrastSource_le (k : ℝ) (η u : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3),
      ‖contrastSource hX k (lInfToSupportedL2 hX hR hXsub η) u x‖ ≤ k ^ 2 * (‖η‖ * ‖u‖) := by
  have h := (ae_restrict_iff' hX).mp (ae_norm_lInfToSupportedL2_mul_le hX hR hXsub η u)
  filter_upwards [h] with x hx
  unfold contrastSource
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  by_cases hxX : x ∈ X
  · rw [indicator_of_mem hxX]; exact hx hxX
  · rw [indicator_of_notMem hxX, norm_zero]; positivity

theorem integral_contrastSource_mul (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X)
    (φ : R3 → ℂ) :
    ∫ x, contrastSource hX k η u x * φ x =
      (k : ℂ) ^ 2 * ∫ y in X, ((η : L2R 3) y * u y) * φ y := by
  have h : (fun x => contrastSource hX k η u x * φ x) =
      fun x => X.indicator (fun y => (k : ℂ) ^ 2 * (((η : L2R 3) y * u y) * φ y)) x := by
    funext x
    unfold contrastSource
    by_cases hxX : x ∈ X
    · rw [indicator_of_mem hxX, indicator_of_mem hxX]; push_cast; ring
    · rw [indicator_of_notMem hxX, indicator_of_notMem hxX]; ring
  rw [h, integral_indicator hX, integral_const_mul]

/-- **Distributional source equation for any `L^∞` pair:** for a bounded contrast `η` and ANY
`u ∈ L^∞(X)` (no Lippmann–Schwinger equation), the total field satisfies
`(Δ + k²) U = -k² 1_X η u` against compactly supported Schwartz tests. -/
theorem distributional_totalWavefield3D_source {k : ℝ} {θ : R3} (hθ : ‖θ‖ = 1)
    (η u : LInfR3 X) (φ : 𝓢(R3, ℂ)) (hφ : HasCompactSupport (φ : R3 → ℂ)) :
    ∫ x, totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u x *
        (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -∫ x, contrastSource hX k (lInfToSupportedL2 hX hR hXsub η) u x * φ x := by
  have hU := contDiff_totalWavefield3D hX hR hXsub k θ η u
  have hΔφ : Continuous fun x => Δ φ x + (k : ℂ) ^ 2 * φ x :=
    ((Δ φ).continuous).add (continuous_const.mul φ.continuous)
  have hcs : HasCompactSupport fun x => Δ φ x + (k : ℂ) ^ 2 * φ x := by
    refine HasCompactSupport.add ?_ (hφ.mul_left)
    have h2 : HasCompactSupport (iteratedFDeriv ℝ 2 (φ : R3 → ℂ)) := hφ.iteratedFDeriv 2
    refine h2.mono' ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have h0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    rw [SchwartzMap.laplacian_apply, laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [h0]
  have hpw : Integrable fun x => planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) :=
    ((contDiff_planeWaveFun k θ).continuous.mul hΔφ).integrable_of_hasCompactSupport
      hcs.mul_left
  have hvol : Integrable fun x =>
      helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x *
        (Δ φ x + (k : ℂ) ^ 2 * φ x) := by
    have hc : Continuous (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) := by
      have h := hU.continuous
      have heq : helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u =
          fun x => totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u x -
            planeWaveFun k θ x := by
        funext x; unfold totalWavefield3D; ring
      rw [heq]
      exact h.sub (contDiff_planeWaveFun k θ).continuous
    exact (hc.mul hΔφ).integrable_of_hasCompactSupport hcs.mul_left
  have hsplit : (fun x => totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u x *
      (Δ φ x + (k : ℂ) ^ 2 * φ x)) = fun x =>
        planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
          helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x *
            (Δ φ x + (k : ℂ) ^ 2 * φ x) := by
    funext x; unfold totalWavefield3D; ring
  rw [hsplit, integral_add hpw hvol, helmholtz_planeWaveFun_distributional k hθ φ, zero_add,
    helmholtz_volumeRaw_distributional k hR hXsub _ u φ, integral_contrastSource_mul]
  ring

/-- **BOX DUALITY FOR A BOUNDED CONTRAST AND ANY `u ∈ L^∞(X)`.** The complex-angle far field
`A_∞^ℂ(η, u)` equals `-1/(4π)` times the six-face flux of `totalWavefield3D k θ η u`, for every
`u ∈ L^∞(X)`: the identity is Green's formula for the volume potential, so no Lippmann–Schwinger
equation is needed. -/
theorem farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_bounded {L : ℝ} (hRL : 2 * R < L)
    {k : ℝ} (hk : k ≠ 0) {θ : R3} (hθ : ‖θ‖ = 1) (η u : LInfR3 X) (ξ : R3) {s : ℝ}
    (hs : 0 < s) :
    farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η) u
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        boxBoundaryFluxND (cgoFrame ξ) L
          (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s))))
          (totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub η) u) := by
  have hL : 0 < L := by linarith
  let b : OrthonormalBasis (Fin 3) ℝ R3 := cgoFrame ξ
  let v : R3 → ℂ := cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s)))
  have hv : ContDiff ℝ 2 v := contDiff_cgoPlaneWaveND _
  set ηL : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η with hηL
  set U : R3 → ℂ := totalWavefield3D k θ ηL u with hUdef
  have hU : ContDiff ℝ 1 U := contDiff_totalWavefield3D hX hR hXsub k θ η u
  have hweak : IsWeakHelmholtzSourceOn (Metric.thickening 1 (boxSetND b L)) k
      (contrastSource hX k ηL u) U :=
    isWeakHelmholtzSourceOn_of_distributional _ hU (aestronglyMeasurable_contrastSource hX k ηL u)
      (ae_norm_contrastSource_le hX hR hXsub k η u)
      fun φ hφ => distributional_totalWavefield3D_source hX hR hXsub hθ η u φ hφ
  have hale0 := box_weak_helmholtz_source_green_identity_ND b hL one_pos k hU hv
    (aestronglyMeasurable_contrastSource hX k ηL u) (ae_norm_contrastSource_le hX hR hXsub k η u)
    hweak
  have hale : (∫ x in boxSetND b L, contrastSource hX k ηL u x * v x) =
      boxBoundaryFluxND b L U v := by
    rw [← hale0]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
    have hfree := helmholtz_cgoPlaneWaveND_neg_cgoVec1_3D ξ k s x
    dsimp only [v] at hfree ⊢
    rw [hfree]
    ring
  rw [boxBoundaryFluxND_antisymm b L U v] at hale
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  have hscale := scale_sphereComplexMap_cgoAngles ξ hk hs
  have hphase : ∀ y : R3,
      -Complex.I * (k : ℂ) *
          evalR (sphereComplexMap b (cgoPhi ξ s) (cgoTheta k s)) y =
        -Complex.I * evalR (cgoVec1 ξ k s) y := fun y => by
    rw [← hscale, evalR_smulRealCVec]
    ring
  have hbox_eq_X : (∫ x in boxSetND b L, contrastSource hX k ηL u x * v x) =
      ((k ^ 2 : ℝ) : ℂ) *
        ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) *
          evalR (sphereComplexMap b (cgoPhi ξ s) (cgoTheta k s)) y) *
          ((ηL : L2R 3) y * u y) := by
    have hpt : (fun x => contrastSource hX k ηL u x * v x) = fun x =>
        X.indicator (fun y => ((k ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (k : ℂ) *
          evalR (sphereComplexMap b (cgoPhi ξ s) (cgoTheta k s)) y) *
          ((ηL : L2R 3) y * u y))) x := by
      funext x
      unfold contrastSource
      dsimp only [v]
      rw [cgoPlaneWaveND_neg, evalRND_toComplexVec3ND]
      by_cases hx : x ∈ X
      · rw [indicator_of_mem hx, indicator_of_mem hx, hphase x]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]; ring
    rw [hpt, setIntegral_indicator hX, inter_eq_right.mpr hXbox, integral_const_mul]
  unfold farFieldComplexExt3D
  have hconst : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * ((k ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hconst, mul_assoc, ← hbox_eq_X, hale]
  ring

end Bounded

/-! ### 3. Volume potentials of integrable densities away from the scatterer -/

section Exterior

variable {k : ℝ} {X : Set R3} {R : ℝ} {f g : R3 → ℂ}

theorem continuousOn_greenFDeriv1_ne (k : ℝ) :
    ContinuousOn (greenFDeriv1 k) {z : R3 | z ≠ 0} := fun _ hz =>
  (hasFDerivAt_greenFDeriv1 k hz).continuousAt.continuousWithinAt

theorem sub_le_norm_sub_of_mem (hXsub : X ⊆ closedBall (0 : R3) R) (x : R3) {y : R3}
    (hy : y ∈ X) : ‖x‖ - R ≤ ‖x - y‖ := by
  have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hy
  have h := norm_sub_norm_le x y
  linarith

theorem aestronglyMeasurable_smul_green (hf : AEStronglyMeasurable f (volume.restrict X))
    (x : R3) : AEStronglyMeasurable (fun y => f y • helmholtzGreen3D k (x - y))
      (volume.restrict X) :=
  hf.smul ((measurable_helmholtzGreen3D k).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable

theorem aestronglyMeasurable_smul_greenFDeriv1 (hX : MeasurableSet X)
    (hf : AEStronglyMeasurable f (volume.restrict X)) {x : R3} {c : ℝ} (hc : 0 < c)
    (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    AEStronglyMeasurable (fun y => f y • greenFDeriv1 k (x - y)) (volume.restrict X) := by
  have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
    have hle := hxc y hy
    dsimp only at h0
    rw [h0, norm_zero] at hle
    linarith
  exact hf.smul (((continuousOn_greenFDeriv1_ne k).comp
    (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)

theorem integrable_smul_green_of_dist (hX : MeasurableSet X)
    (hf : Integrable f (volume.restrict X)) {x : R3} {c : ℝ} (hc : 0 < c)
    (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    Integrable (fun y => f y • helmholtzGreen3D k (x - y)) (volume.restrict X) := by
  refine (hf.norm.const_mul (4 * Real.pi * c)⁻¹).mono'
    (aestronglyMeasurable_smul_green hf.aestronglyMeasurable x) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  rw [norm_smul, helmholtzGreen3D_eq_greenScalar, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_greenScalar_le k hc (hxc y hy)) (norm_nonneg _)

theorem integrable_smul_greenFDeriv1_of_dist (hX : MeasurableSet X)
    (hf : Integrable f (volume.restrict X)) {x : R3} {c : ℝ} (hc : 0 < c)
    (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    Integrable (fun y => f y • greenFDeriv1 k (x - y)) (volume.restrict X) := by
  refine (hf.norm.const_mul ((4 * Real.pi * c)⁻¹ * (|k| + c⁻¹))).mono'
    (aestronglyMeasurable_smul_greenFDeriv1 hX hf.aestronglyMeasurable hc hxc) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hc (hxc y hy)) (norm_nonneg _)

/-- `|V_k f(x)| ≤ (4πc)⁻¹ ‖f‖_{L¹(X)}` at distance `≥ c` from `X`. -/
theorem norm_volumePotential_le_of_dist (hX : MeasurableSet X)
    (hf : Integrable f (volume.restrict X)) {x : R3} {c : ℝ} (hc : 0 < c)
    (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    ‖volumePotential k X f x‖ ≤ (4 * Real.pi * c)⁻¹ * ∫ y in X, ‖f y‖ := by
  unfold volumePotential
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  rw [norm_smul, helmholtzGreen3D_eq_greenScalar, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_greenScalar_le k hc (hxc y hy)) (norm_nonneg _)

/-- `‖∇V_k f(x)‖ ≤ (4πc)⁻¹ (|k| + c⁻¹) ‖f‖_{L¹(X)}` at distance `≥ c` from `X`. -/
theorem norm_volumePotentialGrad_le_of_dist (hX : MeasurableSet X)
    (hf : Integrable f (volume.restrict X)) {x : R3} {c : ℝ} (hc : 0 < c)
    (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    ‖volumePotentialGrad k X f x‖ ≤
      (4 * Real.pi * c)⁻¹ * (|k| + c⁻¹) * ∫ y in X, ‖f y‖ := by
  unfold volumePotentialGrad
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hc (hxc y hy)) (norm_nonneg _)

theorem volumePotential_sub_of_dist (hX : MeasurableSet X)
    (hf : Integrable f (volume.restrict X)) (hg : Integrable g (volume.restrict X)) {x : R3}
    {c : ℝ} (hc : 0 < c) (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    volumePotential k X f x - volumePotential k X g x =
      volumePotential k X (fun y => f y - g y) x := by
  unfold volumePotential
  rw [← integral_sub (integrable_smul_green_of_dist hX hf hc hxc)
    (integrable_smul_green_of_dist hX hg hc hxc)]
  congr 1
  funext y
  exact (sub_smul _ _ _).symm

theorem volumePotentialGrad_sub_of_dist (hX : MeasurableSet X)
    (hf : Integrable f (volume.restrict X)) (hg : Integrable g (volume.restrict X)) {x : R3}
    {c : ℝ} (hc : 0 < c) (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    volumePotentialGrad k X f x - volumePotentialGrad k X g x =
      volumePotentialGrad k X (fun y => f y - g y) x := by
  unfold volumePotentialGrad
  rw [← integral_sub (integrable_smul_greenFDeriv1_of_dist hX hf hc hxc)
    (integrable_smul_greenFDeriv1_of_dist hX hg hc hxc)]
  congr 1
  funext y
  exact (sub_smul _ _ _).symm

/-- **`L¹` convergence of densities ⇒ convergence of potential and gradient away from `X`.** -/
theorem tendsto_volumePotential_of_dist (hX : MeasurableSet X) {fn : ℕ → R3 → ℂ}
    (hfn : ∀ n, Integrable (fn n) (volume.restrict X)) (hf : Integrable f (volume.restrict X))
    (hconv : Tendsto (fun n => ∫ y in X, ‖fn n y - f y‖) atTop (𝓝 0)) {x : R3} {c : ℝ}
    (hc : 0 < c) (hxc : ∀ y ∈ X, c ≤ ‖x - y‖) :
    Tendsto (fun n => volumePotential k X (fn n) x) atTop (𝓝 (volumePotential k X f x)) ∧
      Tendsto (fun n => volumePotentialGrad k X (fn n) x) atTop
        (𝓝 (volumePotentialGrad k X f x)) := by
  have hd : ∀ n, Integrable (fun y => fn n y - f y) (volume.restrict X) := fun n =>
    (hfn n).sub hf
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by have h := hconv.const_mul (4 * Real.pi * c)⁻¹; rwa [mul_zero] at h)
    rw [volumePotential_sub_of_dist hX (hfn n) hf hc hxc]
    exact norm_volumePotential_le_of_dist hX (hd n) hc hxc
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by
        have h := hconv.const_mul ((4 * Real.pi * c)⁻¹ * (|k| + c⁻¹)); rwa [mul_zero] at h)
    rw [volumePotentialGrad_sub_of_dist hX (hfn n) hf hc hxc]
    exact norm_volumePotentialGrad_le_of_dist hX (hd n) hc hxc

/-- **The volume potential of an integrable density is differentiable off the scatterer**, with
gradient `∫_X f(y) ∇G_k(x - y) dy`. -/
theorem hasFDerivAt_volumePotential_exterior (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hf : Integrable f (volume.restrict X)) {x : R3}
    (hx : R < ‖x‖) :
    HasFDerivAt (volumePotential k X f) (volumePotentialGrad k X f x) x := by
  set δ : ℝ := (‖x‖ - R) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hdist : ∀ x' ∈ ball x δ, ∀ y ∈ X, δ ≤ ‖x' - y‖ := by
    intro x' hx' y hy
    have h1 := sub_le_norm_sub_of_mem hXsub x' hy
    have hx'x : ‖x' - x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hx'
    have h2 : ‖x‖ - ‖x' - x‖ ≤ ‖x'‖ := by
      have := norm_sub_norm_le x (x - x')
      rw [sub_sub_cancel] at this
      rw [norm_sub_rev] at hx'x
      linarith [norm_sub_rev x' x]
    rw [hδdef] at hx'x ⊢
    linarith
  have hbound : ∀ᵐ y ∂(volume.restrict X), ∀ x' ∈ ball x δ,
      ‖f y • greenFDeriv1 k (x' - y)‖ ≤ ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹)) * ‖f y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hδ (hdist x' hx' y hy))
      (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂(volume.restrict X), ∀ x' ∈ ball x δ,
      HasFDerivAt (fun x'' => f y • helmholtzGreen3D k (x'' - y))
        (f y • greenFDeriv1 k (x' - y)) x' := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    have hne : x' - y ≠ 0 := by
      intro h0
      have hle := hdist x' hx' y hy
      rw [h0, norm_zero] at hle
      linarith
    have hG := (hasFDerivAt_helmholtzGreen3D k hne).comp x' ((hasFDerivAt_id x').sub_const y)
    rw [ContinuousLinearMap.comp_id] at hG
    exact hG.const_smul (f y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x hδ)
    (Eventually.of_forall fun x' => aestronglyMeasurable_smul_green hf.aestronglyMeasurable x')
    (integrable_smul_green_of_dist hX hf hδ (hdist x (mem_ball_self hδ)))
    (aestronglyMeasurable_smul_greenFDeriv1 hX hf.aestronglyMeasurable hδ
      (hdist x (mem_ball_self hδ)))
    hbound (hf.norm.const_mul _) hdiff

theorem exterior_ball_dist (hXsub : X ⊆ closedBall (0 : R3) R) (x : R3) :
    ∀ x' ∈ ball x ((‖x‖ - R) / 2), ∀ y ∈ X, (‖x‖ - R) / 2 ≤ ‖x' - y‖ := by
  intro x' hx' y hy
  have h1 := sub_le_norm_sub_of_mem hXsub x' hy
  have hx'x : ‖x' - x‖ < (‖x‖ - R) / 2 := by simpa [mem_ball, dist_eq_norm] using hx'
  have h2 : ‖x‖ - ‖x' - x‖ ≤ ‖x'‖ := by
    have := norm_sub_norm_le x (x - x')
    rw [sub_sub_cancel] at this
    rw [norm_sub_rev] at hx'x
    linarith [norm_sub_rev x' x]
  linarith

/-- **The gradient potential of an integrable density is continuous off the scatterer.** -/
theorem continuousAt_volumePotentialGrad_exterior (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hf : Integrable f (volume.restrict X)) {x : R3}
    (hx : R < ‖x‖) : ContinuousAt (volumePotentialGrad k X f) x := by
  set δ : ℝ := (‖x‖ - R) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hdist := exterior_ball_dist hXsub x
  unfold volumePotentialGrad
  refine continuousAt_of_dominated (bound := fun y => ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹)) * ‖f y‖)
    (eventually_of_mem (ball_mem_nhds x hδ) fun x' hx' =>
      aestronglyMeasurable_smul_greenFDeriv1 hX hf.aestronglyMeasurable hδ (hdist x' hx'))
    (eventually_of_mem (ball_mem_nhds x hδ) fun x' hx' => ?_) (hf.norm.const_mul _) ?_
  · filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hδ (hdist x' hx' y hy))
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hX] with y hy
    have hne : x - y ≠ 0 := by
      intro h0
      have hle := hdist x (mem_ball_self hδ) y hy
      rw [h0, norm_zero] at hle
      linarith
    exact (ContinuousAt.comp (g := greenFDeriv1 k) (f := fun x' : R3 => x' - y)
      (hasFDerivAt_greenFDeriv1 k hne).continuousAt
      (continuous_sub_right y).continuousAt).const_smul (f y)

end Exterior

/-! ### 4. Truncation of an `L²` contrast -/

section Truncation

variable {X : Set R3} {hX : MeasurableSet X}

/-- Truncation `η · 1{|η| ≤ n}` of a square-integrable contrast. -/
def truncContrast (η : SupportedL2 X hX) (n : ℕ) : R3 → ℂ :=
  {y | ‖(η : L2R 3) y‖ ≤ n}.indicator ((η : L2R 3) : R3 → ℂ)

theorem stronglyMeasurable_truncContrast (η : SupportedL2 X hX) (n : ℕ) :
    StronglyMeasurable (truncContrast η n) :=
  (Lp.stronglyMeasurable (η : L2R 3)).indicator
    (measurableSet_le (Lp.stronglyMeasurable (η : L2R 3)).measurable.norm measurable_const)

theorem norm_truncContrast_le_nat (η : SupportedL2 X hX) (n : ℕ) (y : R3) :
    ‖truncContrast η n y‖ ≤ n := by
  unfold truncContrast
  by_cases hy : y ∈ {y | ‖(η : L2R 3) y‖ ≤ n}
  · rw [indicator_of_mem hy]; exact hy
  · rw [indicator_of_notMem hy, norm_zero]; positivity

theorem norm_truncContrast_le (η : SupportedL2 X hX) (n : ℕ) (y : R3) :
    ‖truncContrast η n y‖ ≤ ‖(η : L2R 3) y‖ := by
  unfold truncContrast
  by_cases hy : y ∈ {y | ‖(η : L2R 3) y‖ ≤ n}
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, norm_zero]; positivity

theorem tendsto_truncContrast (η : SupportedL2 X hX) (y : R3) :
    Tendsto (fun n => truncContrast η n y) atTop (𝓝 ((η : L2R 3) y)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖(η : L2R 3) y‖
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  exact (indicator_of_mem (s := {y | ‖(η : L2R 3) y‖ ≤ n})
    (hN.trans (Nat.cast_le.2 hn)) _).symm

/-- The truncation as an element of `L^∞(X)`. -/
def truncLInf (η : SupportedL2 X hX) (n : ℕ) : LInfR3 X :=
  (memLp_top_of_bound (stronglyMeasurable_truncContrast η n).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall (norm_truncContrast_le_nat η n))).toLp _

variable (hX) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)

theorem ae_coe_truncLInf (η : SupportedL2 X hX) (n : ℕ) :
    ∀ᵐ y ∂(volume.restrict X),
      ((lInfToSupportedL2 hX hR hXsub (truncLInf η n) : SupportedL2 X hX) : L2R 3) y =
        truncContrast η n y := by
  filter_upwards [ae_restrict_of_ae (s := X)
      (coeFn_lInfToSupportedL2_ae hX hR hXsub (truncLInf η n)),
    MemLp.coeFn_toLp (memLp_top_of_bound
      (stronglyMeasurable_truncContrast η n).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall (norm_truncContrast_le_nat η n))),
    ae_restrict_mem hX] with y h1 h2 hyX
  rw [h1, contrastExt, indicator_of_mem hyX]
  exact h2

end Truncation

/-! ### 5. The `L²` box duality -/

section L2

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

theorem volumePotential_congr_ae {k : ℝ} {f g : R3 → ℂ} (h : f =ᵐ[volume.restrict X] g) :
    volumePotential k X f = volumePotential k X g := by
  funext x
  unfold volumePotential
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-- Plane wave plus `k²` times the volume potential of a density. -/
def totalOf (k : ℝ) (θ : R3) (X : Set R3) (f : R3 → ℂ) (x : R3) : ℂ :=
  planeWaveFun k θ x + ((k ^ 2 : ℝ) : ℂ) * volumePotential k X f x

theorem totalWavefield3D_eq_totalOf (k : ℝ) (θ : R3) (η : SupportedL2 X hX) (u : LInfR3 X) :
    totalWavefield3D k θ η u = totalOf k θ X (fun y => (η : L2R 3) y * u y) := by
  funext x
  unfold totalWavefield3D totalOf
  rw [helmholtzVolumeRaw_eq_volumePotential hX]

theorem totalWavefield3D_truncLInf_eq (k : ℝ) (θ : R3) (η : SupportedL2 X hX) (u : LInfR3 X)
    (n : ℕ) :
    totalWavefield3D k θ (lInfToSupportedL2 hX hR hXsub (truncLInf η n)) u =
      totalOf k θ X (fun y => truncContrast η n y * u y) := by
  rw [totalWavefield3D_eq_totalOf hX]
  unfold totalOf
  rw [volumePotential_congr_ae (k := k) (g := fun y => truncContrast η n y * u y)
    ((ae_coe_truncLInf hX hR hXsub η n).mono fun y hy => by simp only [hy])]

include hX hXsub in
theorem hasFDerivAt_totalOf_exterior {k : ℝ} (θ : R3) {f : R3 → ℂ}
    (hf : Integrable f (volume.restrict X)) {x : R3} (hx : R < ‖x‖) :
    HasFDerivAt (totalOf k θ X f)
      (fderiv ℝ (planeWaveFun k θ) x + ((k ^ 2 : ℝ) : ℂ) • volumePotentialGrad k X f x) x :=
  ((contDiff_planeWaveFun k θ).differentiable one_ne_zero x).hasFDerivAt.add
    ((hasFDerivAt_volumePotential_exterior hX hXsub hf hx).const_mul _)

include hX hXsub in
theorem dirDeriv_totalOf_exterior {k : ℝ} (θ : R3) {f : R3 → ℂ}
    (hf : Integrable f (volume.restrict X)) (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {x : R3} (hx : R < ‖x‖) :
    dirDeriv b j (totalOf k θ X f) x =
      fderiv ℝ (planeWaveFun k θ) x (b j) +
        ((k ^ 2 : ℝ) : ℂ) * volumePotentialGrad k X f x (b j) := by
  unfold dirDeriv
  rw [(hasFDerivAt_totalOf_exterior hX hXsub θ hf hx).fderiv]
  rfl

include hXsub in
theorem integrable_eta_mul (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun y => (η : L2R 3) y * u y) (volume.restrict X) :=
  (integrable_eta_mul_u_X ((lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne)
    η u).1

include hXsub in
theorem integrable_trunc_mul (η : SupportedL2 X hX) (u : LInfR3 X) (n : ℕ) :
    Integrable (fun y => truncContrast η n y * u y) (volume.restrict X) :=
  (integrable_eta_mul hX hXsub η u).norm.mono'
    ((stronglyMeasurable_truncContrast η n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun y => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_truncContrast_le η n y) (norm_nonneg _))

include hXsub in
theorem integral_norm_trunc_mul_le (η : SupportedL2 X hX) (u : LInfR3 X) (n : ℕ) :
    ∫ y in X, ‖truncContrast η n y * u y‖ ≤ ∫ y in X, ‖(η : L2R 3) y * u y‖ := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    (integrable_eta_mul hX hXsub η u).norm (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_truncContrast_le η n y) (norm_nonneg _)

include hXsub in
/-- **`η_n u → η u` in `L¹(X)`.** -/
theorem tendsto_integral_norm_trunc_mul_sub (η : SupportedL2 X hX) (u : LInfR3 X) :
    Tendsto (fun n => ∫ y in X, ‖truncContrast η n y * u y - (η : L2R 3) y * u y‖) atTop
      (𝓝 0) := by
  have hf := integrable_eta_mul hX hXsub η u
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict X)
    (F := fun n y => ‖truncContrast η n y * u y - (η : L2R 3) y * u y‖)
    (f := fun _ => (0 : ℝ)) (fun y => 2 * ‖(η : L2R 3) y * u y‖)
    (fun n => ((integrable_trunc_mul hX hXsub η u n).sub hf).norm.aestronglyMeasurable)
    (hf.norm.const_mul 2) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · simpa using h
  · rw [Real.norm_eq_abs, abs_norm]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖truncContrast η n y * u y‖ ≤ ‖(η : L2R 3) y * u y‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_truncContrast_le η n y) (norm_nonneg _)
    linarith
  · have h1 := (((tendsto_truncContrast η y).mul_const (u y)).sub_const
      ((η : L2R 3) y * u y)).norm
    simpa using h1

/-- **Far fields of the truncations converge.** -/
theorem tendsto_farFieldComplexExt3D_truncLInf (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X)
    (z : ComplexVec3) :
    Tendsto (fun n => farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub (truncLInf η n)) u z)
      atTop (𝓝 (farFieldComplexExt3D k η u z)) := by
  unfold farFieldComplexExt3D
  refine Tendsto.const_mul _ ?_
  have heq : ∀ n, (∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
      (((lInfToSupportedL2 hX hR hXsub (truncLInf η n) : SupportedL2 X hX) : L2R 3) y * u y)) =
      ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * (truncContrast η n y * u y) :=
    fun n => integral_congr_ae ((ae_coe_truncLInf hX hR hXsub η n).mono fun y hy => by
      simp only [hy])
  simp_rw [heq]
  have hec : Continuous fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y) := by
    unfold evalR
    fun_prop
  obtain ⟨Me, hMe⟩ :=
    (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hec.continuousOn
  have hf := integrable_eta_mul hX hXsub η u
  refine tendsto_integral_of_dominated_convergence (fun y => Me * ‖(η : L2R 3) y * u y‖)
    (fun n => hec.aestronglyMeasurable.mul
      (integrable_trunc_mul hX hXsub η u n).aestronglyMeasurable)
    (hf.norm.const_mul Me) (fun n => ?_)
    (Eventually.of_forall fun y => tendsto_const_nhds.mul
      ((tendsto_truncContrast η y).mul_const _))
  filter_upwards [ae_restrict_mem hX] with y hy
  have h1 : ‖truncContrast η n y * u y‖ ≤ ‖(η : L2R 3) y * u y‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_truncContrast_le η n y) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul (hMe y (hXsub hy)) h1 (norm_nonneg _) ((norm_nonneg _).trans (hMe y (hXsub hy)))

theorem continuous_boxFaceWronskian_of_contDiff_one
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) {u v : R3 → ℂ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (j : Fin 3) : Continuous (boxFaceWronskian b L u v j) := by
  unfold boxFaceWronskian
  exact (((hu.continuous.comp (continuous_boxPoint b j (L / 2))).mul
      ((continuous_dirDeriv_of_contDiff_one b j hv).comp (continuous_boxPoint b j (L / 2)))).sub
    (((continuous_dirDeriv_of_contDiff_one b j hu).comp (continuous_boxPoint b j (L / 2))).mul
      (hv.continuous.comp (continuous_boxPoint b j (L / 2))))).sub
    (((hu.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
      ((continuous_dirDeriv_of_contDiff_one b j hv).comp
        (continuous_boxPoint b j (-L / 2)))).sub
    (((continuous_dirDeriv_of_contDiff_one b j hu).comp
        (continuous_boxPoint b j (-L / 2))).mul
      (hv.continuous.comp (continuous_boxPoint b j (-L / 2)))))

/-- Face points of `∂Q_L(b)` have norm `≥ L/2`. -/
theorem half_le_norm_boxPoint (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) {t L : ℝ}
    (ht : |t| = L / 2) (y : Fin 2 → ℝ) : L / 2 ≤ ‖boxPoint b j t y‖ := by
  have h := abs_real_inner_le_norm (b j) (boxPoint b j t y)
  rw [boxPoint_inner_same, b.orthonormal.1 j, one_mul, ht] at h
  exact h

include hX hR hXsub in
/-- **Fluxes of the truncated fields converge.** Only face values enter the flux, and the faces lie
at distance `≥ L/2 - R` from the scatterer, where `L¹` convergence of densities controls the
potential and its gradient uniformly. -/
theorem tendsto_boxBoundaryFluxND_totalOf {L : ℝ} (hRL : 2 * R < L) {k : ℝ} (θ : R3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    {fn : ℕ → R3 → ℂ} {f : R3 → ℂ} (hfn : ∀ n, Integrable (fn n) (volume.restrict X))
    (hf : Integrable f (volume.restrict X))
    (hdom : ∀ n, ∫ y in X, ‖fn n y‖ ≤ ∫ y in X, ‖f y‖)
    (hconv : Tendsto (fun n => ∫ y in X, ‖fn n y - f y‖) atTop (𝓝 0))
    (hUn : ∀ n, ContDiff ℝ 1 (totalOf k θ X (fn n))) :
    Tendsto (fun n => boxBoundaryFluxND b L v (totalOf k θ X (fn n))) atTop
      (𝓝 (boxBoundaryFluxND b L v (totalOf k θ X f))) := by
  have hL : 0 < L := by linarith [hR]
  set c : ℝ := L / 2 - R with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set K : ℂ := ((k ^ 2 : ℝ) : ℂ) with hKdef
  set Lf : ℝ := ∫ y in X, ‖f y‖ with hLf
  have hLf0 : 0 ≤ Lf := integral_nonneg fun y => norm_nonneg _
  have hface : ∀ (j : Fin 3) {t : ℝ}, |t| = L / 2 → ∀ y : Fin 2 → ℝ,
      R < ‖boxPoint b j t y‖ ∧ ∀ y' ∈ X, c ≤ ‖boxPoint b j t y - y'‖ := by
    intro j t ht y
    have h := half_le_norm_boxPoint b j ht y
    refine ⟨by linarith, fun y' hy' => ?_⟩
    have := sub_le_norm_sub_of_mem hXsub (boxPoint b j t y) hy'
    rw [hcdef]; linarith
  have hDpw : Continuous (fderiv ℝ (planeWaveFun k θ)) :=
    (contDiff_planeWaveFun k θ).continuous_fderiv one_ne_zero
  obtain ⟨P1, hP1⟩ := (isCompact_closedBoxND b L).exists_bound_of_continuousOn hDpw.continuousOn
  obtain ⟨V0, hV0⟩ :=
    (isCompact_closedBoxND b L).exists_bound_of_continuousOn hv.continuous.continuousOn
  set B0 : ℝ := 1 + ‖K‖ * ((4 * Real.pi * c)⁻¹ * Lf) with hB0
  set B1 : ℝ := P1 + ‖K‖ * ((4 * Real.pi * c)⁻¹ * (|k| + c⁻¹) * Lf) with hB1
  have hbnd : ∀ (j : Fin 3) {t : ℝ}, |t| = L / 2 → ∀ y ∈ boxCube 2 L, ∀ {g : R3 → ℂ},
      Integrable g (volume.restrict X) → ∫ y in X, ‖g y‖ ≤ Lf →
      ‖totalOf k θ X g (boxPoint b j t y)‖ ≤ B0 ∧
        ‖dirDeriv b j (totalOf k θ X g) (boxPoint b j t y)‖ ≤ B1 := by
    intro j t ht y hy g hg hgL
    obtain ⟨hR', hxc⟩ := hface j ht y
    have htI : t ∈ Set.Icc (-L / 2) (L / 2) := by
      rcases abs_eq (by linarith : 0 ≤ L / 2) |>.mp ht with h | h <;> rw [h] <;>
        constructor <;> linarith
    have hpc := boxPoint_mem_closedBoxND b htI j hy
    have hV := norm_volumePotential_le_of_dist (k := k) hX hg hc hxc
    have hG := norm_volumePotentialGrad_le_of_dist (k := k) hX hg hc hxc
    have hc1 : 0 ≤ (4 * Real.pi * c)⁻¹ := by positivity
    have hc2 : 0 ≤ (4 * Real.pi * c)⁻¹ * (|k| + c⁻¹) := by positivity
    constructor
    · unfold totalOf
      refine (norm_add_le _ _).trans ?_
      rw [norm_planeWaveFun, norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hV.trans (mul_le_mul_of_nonneg_left hgL hc1)) (norm_nonneg _))
    · rw [dirDeriv_totalOf_exterior hX hXsub θ hg b j hR']
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖fderiv ℝ (planeWaveFun k θ) (boxPoint b j t y) (b j)‖
            ≤ ‖fderiv ℝ (planeWaveFun k θ) (boxPoint b j t y)‖ * ‖b j‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ P1 := by rw [b.orthonormal.1 j, mul_one]; exact hP1 _ hpc
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖volumePotentialGrad k X g (boxPoint b j t y) (b j)‖
            ≤ ‖volumePotentialGrad k X g (boxPoint b j t y)‖ * ‖b j‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (4 * Real.pi * c)⁻¹ * (|k| + c⁻¹) * Lf := by
              rw [b.orthonormal.1 j, mul_one]
              exact hG.trans (mul_le_mul_of_nonneg_left hgL hc2)
  have hlim : ∀ (j : Fin 3) {t : ℝ}, |t| = L / 2 → ∀ y : Fin 2 → ℝ,
      Tendsto (fun n => totalOf k θ X (fn n) (boxPoint b j t y)) atTop
        (𝓝 (totalOf k θ X f (boxPoint b j t y))) ∧
      Tendsto (fun n => dirDeriv b j (totalOf k θ X (fn n)) (boxPoint b j t y)) atTop
        (𝓝 (dirDeriv b j (totalOf k θ X f) (boxPoint b j t y))) := by
    intro j t ht y
    obtain ⟨hR', hxc⟩ := hface j ht y
    obtain ⟨h1, h2⟩ := tendsto_volumePotential_of_dist (k := k) hX hfn hf hconv hc hxc
    constructor
    · unfold totalOf
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    · simp only [dirDeriv_totalOf_exterior hX hXsub θ (hfn _) b j hR',
        dirDeriv_totalOf_exterior hX hXsub θ hf b j hR']
      have h3 : Tendsto (fun n => volumePotentialGrad k X (fn n) (boxPoint b j t y) (b j)) atTop
          (𝓝 (volumePotentialGrad k X f (boxPoint b j t y) (b j))) :=
        ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.tendsto _).comp h2
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul h3)
  have htop : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hbot : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, htop]
  unfold boxBoundaryFluxND
  refine tendsto_finsetSum _ fun j _ => ?_
  have hDvj : Continuous (dirDeriv b j v) := continuous_dirDeriv b j hv
  obtain ⟨V1, hV1⟩ :=
    (isCompact_closedBoxND b L).exists_bound_of_continuousOn hDvj.continuousOn
  have hvb : ∀ {t : ℝ}, |t| = L / 2 → ∀ y ∈ boxCube 2 L,
      ‖v (boxPoint b j t y)‖ ≤ V0 ∧ ‖dirDeriv b j v (boxPoint b j t y)‖ ≤ V1 := by
    intro t ht y hy
    have htI : t ∈ Set.Icc (-L / 2) (L / 2) := by
      rcases abs_eq (by linarith : 0 ≤ L / 2) |>.mp ht with h | h <;> rw [h] <;>
        constructor <;> linarith
    have hpc := boxPoint_mem_closedBoxND b htI j hy
    exact ⟨hV0 _ hpc, hV1 _ hpc⟩
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (V0 * B1 + V1 * B0) + (V0 * B1 + V1 * B0))
    (fun n => (continuous_boxFaceWronskian_of_contDiff_one b L (hv.of_le (by norm_num)) (hUn n)
      j).aestronglyMeasurable)
    (integrableOn_const (by rw [volume_boxCube 2 hL.le]; exact ENNReal.ofReal_ne_top))
    (fun n => ?_) ?_
  · rw [ae_restrict_iff' (measurableSet_boxCube 2 L)]
    refine Eventually.of_forall fun y hy => ?_
    obtain ⟨a1, a2⟩ := hbnd j htop y hy (hfn n) ((hdom n).trans le_rfl)
    obtain ⟨b1, b2⟩ := hbnd j hbot y hy (hfn n) ((hdom n).trans le_rfl)
    obtain ⟨c1, c2⟩ := hvb htop y hy
    obtain ⟨d1, d2⟩ := hvb hbot y hy
    unfold boxFaceWronskian
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
      first
      | exact mul_le_mul c1 a2 (norm_nonneg _) ((norm_nonneg _).trans c1)
      | exact mul_le_mul c2 a1 (norm_nonneg _) ((norm_nonneg _).trans c2)
      | exact mul_le_mul d1 b2 (norm_nonneg _) ((norm_nonneg _).trans d1)
      | exact mul_le_mul d2 b1 (norm_nonneg _) ((norm_nonneg _).trans d2)
  · refine Eventually.of_forall fun y => ?_
    obtain ⟨a1, a2⟩ := hlim j htop y
    obtain ⟨b1, b2⟩ := hlim j hbot y
    unfold boxFaceWronskian
    exact ((tendsto_const_nhds.mul a2).sub (tendsto_const_nhds.mul a1)).sub
      ((tendsto_const_nhds.mul b2).sub (tendsto_const_nhds.mul b1))

include hR hXsub in
/-- **BOX DUALITY FOR SQUARE-INTEGRABLE CONTRASTS (main's contrast class).** For EVERY
`η ∈ SupportedL2 X hX` and EVERY `u ∈ L^∞(X)`, the complex-angle far field `A_∞^ℂ(η, u)` equals
`-1/(4π)` times the six-face flux of `totalWavefield3D k θ η u`. The total field of an `L²`
contrast is only `H²_loc` (not `C¹`) inside `X`; the identity holds because the box faces stay
outside `X`. With `u` the Lippmann–Schwinger solution this is the physical far field. -/
theorem farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 {L : ℝ} (hRL : 2 * R < L)
    {k : ℝ} (hk : k ≠ 0) {θ : R3} (hθ : ‖θ‖ = 1) (η : SupportedL2 X hX) (u : LInfR3 X)
    (ξ : R3) {s : ℝ} (hs : 0 < s) :
    farFieldComplexExt3D k η u (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        boxBoundaryFluxND (cgoFrame ξ) L
          (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s))))
          (totalWavefield3D k θ η u) := by
  have hb : ∀ n, farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub (truncLInf η n)) u
      (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        boxBoundaryFluxND (cgoFrame ξ) L
          (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s))))
          (totalOf k θ X (fun y => truncContrast η n y * u y)) := fun n => by
    rw [← totalWavefield3D_truncLInf_eq hX hR hXsub]
    exact farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_bounded hX hR hXsub hRL hk hθ _ u
      ξ hs
  have hflux := tendsto_boxBoundaryFluxND_totalOf hX hR hXsub hRL (k := k) θ (cgoFrame ξ)
    (contDiff_cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s))))
    (integrable_trunc_mul hX hXsub η u)
    (integrable_eta_mul hX hXsub η u) (integral_norm_trunc_mul_le hX hXsub η u)
    (tendsto_integral_norm_trunc_mul_sub hX hXsub η u) fun n => by
      rw [← totalWavefield3D_truncLInf_eq hX hR hXsub]
      exact contDiff_totalWavefield3D hX hR hXsub k θ _ u
  rw [totalWavefield3D_eq_totalOf hX]
  exact tendsto_nhds_unique (tendsto_farFieldComplexExt3D_truncLInf hX hR hXsub k η u _)
    ((hflux.const_mul _).congr fun n => (hb n).symm)

include hR hXsub in
/-- **CAUCHY-DATA UNIQUENESS FOR SQUARE-INTEGRABLE CONTRASTS.** Two contrasts
`η₁, η₂ ∈ SupportedL2 X hX` (any `u₁, u₂ ∈ L^∞(X)`, any incidences) whose total fields have the
same Dirichlet and normal-Neumann traces on the six faces of `∂Q_L(cgoFrame ξ)` have the same
complex-angle far field at `Ψ(φ₀, θ₀)`. -/
theorem farField_cgo_eq_of_matching_box_cauchy_data_3D_L2 {L : ℝ} (hRL : 2 * R < L)
    {k : ℝ} (hk : k ≠ 0) {θ₁ θ₂ : R3} (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (ξ : R3) {s : ℝ} (hs : 0 < s)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      totalWavefield3D k θ₁ η₁ u₁ (boxPoint (cgoFrame ξ) j (L / 2) y) =
        totalWavefield3D k θ₂ η₂ u₂ (boxPoint (cgoFrame ξ) j (L / 2) y) ∧
      totalWavefield3D k θ₁ η₁ u₁ (boxPoint (cgoFrame ξ) j (-L / 2) y) =
        totalWavefield3D k θ₂ η₂ u₂ (boxPoint (cgoFrame ξ) j (-L / 2) y))
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₁ η₁ u₁)
          (boxPoint (cgoFrame ξ) j (L / 2) y) =
        dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₂ η₂ u₂)
          (boxPoint (cgoFrame ξ) j (L / 2) y) ∧
      dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₁ η₁ u₁)
          (boxPoint (cgoFrame ξ) j (-L / 2) y) =
        dirDeriv (cgoFrame ξ) j (totalWavefield3D k θ₂ η₂ u₂)
          (boxPoint (cgoFrame ξ) j (-L / 2) y)) :
    farFieldComplexExt3D k η₁ u₁ (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      farFieldComplexExt3D k η₂ u₂
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) := by
  rw [farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 hX hR hXsub hRL hk hθ₁ η₁ u₁ ξ hs,
    farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 hX hR hXsub hRL hk hθ₂ η₂ u₂ ξ hs]
  congr 1
  exact boxBoundaryFluxND_eq_of_matching_cauchy_data (cgoFrame ξ) L
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) hD hN

/-- Face regularity of a field on `∂Q_L(b)`: values and normal derivatives are continuous along
each face, and the field is differentiable at every face point. -/
def FaceRegular (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (w : R3 → ℂ) : Prop :=
  ∀ (j : Fin 3) {t : ℝ}, |t| = L / 2 →
    Continuous (fun y => w (boxPoint b j t y)) ∧
      Continuous (fun y => dirDeriv b j w (boxPoint b j t y)) ∧
        ∀ y, DifferentiableAt ℝ w (boxPoint b j t y)

theorem continuous_boxFaceWronskian_of_faceRegular (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) {u w : R3 → ℂ} (hu : ContDiff ℝ 1 u) (hw : FaceRegular b L w) (j : Fin 3) :
    Continuous (boxFaceWronskian b L u w j) := by
  have htop : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hbot : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, htop]
  obtain ⟨a1, a2, -⟩ := hw j htop
  obtain ⟨b1, b2, -⟩ := hw j hbot
  unfold boxFaceWronskian
  exact (((hu.continuous.comp (continuous_boxPoint b j (L / 2))).mul a2).sub
    (((continuous_dirDeriv_of_contDiff_one b j hu).comp (continuous_boxPoint b j (L / 2))).mul
      a1)).sub
    (((hu.continuous.comp (continuous_boxPoint b j (-L / 2))).mul b2).sub
    (((continuous_dirDeriv_of_contDiff_one b j hu).comp
        (continuous_boxPoint b j (-L / 2))).mul b1))

/-- **Box flux is additive in a face-regular second slot.** -/
theorem boxBoundaryFluxND_sub_right_of_faceRegular (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) {u v₁ v₂ : R3 → ℂ} (hu : ContDiff ℝ 1 u) (hv₁ : FaceRegular b L v₁)
    (hv₂ : FaceRegular b L v₂) :
    boxBoundaryFluxND b L u v₁ - boxBoundaryFluxND b L u v₂ =
      boxBoundaryFluxND b L u (fun x => v₁ x - v₂ x) := by
  unfold boxBoundaryFluxND
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint : ∀ {v : R3 → ℂ}, FaceRegular b L v →
      IntegrableOn (boxFaceWronskian b L u v j) (boxCube 2 L) volume := fun {v} hv => by
    have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hc := continuous_boxFaceWronskian_of_faceRegular b hL hu hv j
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  rw [← integral_sub (hint hv₁) (hint hv₂)]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have htop : |L / 2| = L / 2 := abs_of_pos (by linarith)
  have hbot : |-L / 2| = L / 2 := by rw [neg_div, abs_neg, htop]
  have hdd : ∀ {t : ℝ}, |t| = L / 2 →
      dirDeriv b j (fun z => v₁ z - v₂ z) (boxPoint b j t y) =
        dirDeriv b j v₁ (boxPoint b j t y) - dirDeriv b j v₂ (boxPoint b j t y) := by
    intro t ht
    unfold dirDeriv
    rw [fderiv_fun_sub ((hv₁ j ht).2.2 y) ((hv₂ j ht).2.2 y)]
    rfl
  unfold boxFaceWronskian
  rw [hdd htop, hdd hbot]
  ring

include hX hXsub in
/-- **The total field of an integrable density is face-regular** on every box `Q_L` with
`2R < L`: the faces stay outside the scatterer. -/
theorem faceRegular_totalOf {L : ℝ} (hRL : 2 * R < L) (k : ℝ) (θ : R3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {f : R3 → ℂ} (hf : Integrable f (volume.restrict X)) :
    FaceRegular b L (totalOf k θ X f) := by
  intro j t ht
  have hR' : ∀ y, R < ‖boxPoint b j t y‖ := fun y => by
    have := half_le_norm_boxPoint b j ht y
    linarith
  have hDpw : Continuous (fderiv ℝ (planeWaveFun k θ)) :=
    (contDiff_planeWaveFun k θ).continuous_fderiv one_ne_zero
  refine ⟨continuous_iff_continuousAt.2 fun y =>
      (hasFDerivAt_totalOf_exterior hX hXsub θ hf (hR' y)).continuousAt.comp
        (continuous_boxPoint b j t).continuousAt, ?_,
    fun y => (hasFDerivAt_totalOf_exterior hX hXsub θ hf (hR' y)).differentiableAt⟩
  have heq : (fun y => dirDeriv b j (totalOf k θ X f) (boxPoint b j t y)) = fun y =>
      fderiv ℝ (planeWaveFun k θ) (boxPoint b j t y) (b j) +
        ((k ^ 2 : ℝ) : ℂ) * volumePotentialGrad k X f (boxPoint b j t y) (b j) :=
    funext fun y => dirDeriv_totalOf_exterior hX hXsub θ hf b j (hR' y)
  rw [heq]
  refine ((hDpw.comp (continuous_boxPoint b j t)).clm_apply continuous_const).add
    (continuous_const.mul (continuous_iff_continuousAt.2 fun y => ?_))
  exact ((continuousAt_volumePotentialGrad_exterior hX hXsub hf (hR' y)).comp
    (continuous_boxPoint b j t).continuousAt).clm_apply continuousAt_const

include hR hXsub in
/-- **BOUNDARY STABILITY FOR SQUARE-INTEGRABLE CONTRASTS.** The far-field stability bound of
`norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak`, for the total fields of two
contrasts `η₁, η₂ ∈ SupportedL2 X hX` (any `u₁, u₂ ∈ L^∞(X)`), with no regularity hypothesis. -/
theorem norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_L2 {L δD δN : ℝ}
    (hRL : 2 * R < L) {k : ℝ} (hk : k ≠ 0) {θ₁ θ₂ : R3} (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (ξ : R3) {s : ℝ} (hs : 0 < s)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖totalWavefield3D k θ₁ η₁ u₁ (boxPoint (cgoFrame ξ) j (L / 2) y) -
        totalWavefield3D k θ₂ η₂ u₂ (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δD ∧
      ‖totalWavefield3D k θ₁ η₁ u₁ (boxPoint (cgoFrame ξ) j (-L / 2) y) -
        totalWavefield3D k θ₂ η₂ u₂ (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δD)
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv (cgoFrame ξ) j
          (fun x => totalWavefield3D k θ₁ η₁ u₁ x - totalWavefield3D k θ₂ η₂ u₂ x)
          (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δN ∧
      ‖dirDeriv (cgoFrame ξ) j
          (fun x => totalWavefield3D k θ₁ η₁ u₁ x - totalWavefield3D k θ₂ η₂ u₂ x)
          (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δN) :
    ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) -
      farFieldComplexExt3D k η₂ u₂
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s))‖ ≤
      3 * L ^ 2 / (2 * Real.pi) *
        (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
        Real.exp ((L / 2) * cgoBeta ξ s) := by
  have hL : 0 < L := by linarith
  let b := cgoFrame ξ
  let v : R3 → ℂ := cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s)))
  set U₁ := totalWavefield3D k θ₁ η₁ u₁ with hU₁
  set U₂ := totalWavefield3D k θ₂ η₂ u₂ with hU₂
  have hreg₁ : FaceRegular b L U₁ := by
    rw [hU₁, totalWavefield3D_eq_totalOf hX]
    exact faceRegular_totalOf hX hXsub hRL k θ₁ b (integrable_eta_mul hX hXsub η₁ u₁)
  have hreg₂ : FaceRegular b L U₂ := by
    rw [hU₂, totalWavefield3D_eq_totalOf hX]
    exact faceRegular_totalOf hX hXsub hRL k θ₂ b (integrable_eta_mul hX hXsub η₂ u₂)
  rw [farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 hX hR hXsub hRL hk hθ₁ η₁ u₁ ξ hs,
    farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_L2 hX hR hXsub hRL hk hθ₂ η₂ u₂ ξ hs]
  have hsub : -((4 * Real.pi : ℝ) : ℂ)⁻¹ * boxBoundaryFluxND b L v U₁ -
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ * boxBoundaryFluxND b L v U₂ =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ * boxBoundaryFluxND b L v (fun x => U₁ x - U₂ x) := by
    rw [← mul_sub, boxBoundaryFluxND_sub_right_of_faceRegular b hL
      ((contDiff_cgoPlaneWaveND _).of_le (by norm_num)) hreg₁ hreg₂]
  rw [hsub, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  let W₀ : ℝ := Real.exp ((L / 2) * cgoBeta ξ s)
  let W₁ : ℝ := (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * Real.exp ((L / 2) * cgoBeta ξ s)
  have hW₀ : 0 ≤ W₀ := (Real.exp_pos _).le
  have hW₁ : 0 ≤ W₁ := by
    have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
    have hb : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
    have he : 0 ≤ Real.exp ((L / 2) * cgoBeta ξ s) := (Real.exp_pos _).le
    dsimp only [W₁]
    positivity
  have hcoord : ∀ (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ), y ∈ boxCube 2 L → |t| ≤ L / 2 →
      |⟪b 2, boxPoint b j t y⟫| ≤ L / 2 := by
    intro j y t hy ht
    refine Fin.succAboveCases j ?_ ?_ (2 : Fin 3)
    · rw [boxPoint_inner_same]; exact ht
    · intro k'
      rw [boxPoint_inner_succAbove]
      have hk' := hy k' (Set.mem_univ k')
      exact abs_le.mpr ⟨by linarith [hk'.1], hk'.2⟩
  have hv₀ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖v (boxPoint b j (L / 2) y)‖ ≤ W₀ ∧ ‖v (boxPoint b j (-L / 2) y)‖ ≤ W₀ := fun j y hy =>
    ⟨norm_negCgoTestWave3D_le_of_abs_inner ξ k s
        (hcoord j y (L / 2) hy (by rw [abs_of_pos (by linarith : 0 < L / 2)])),
      norm_negCgoTestWave3D_le_of_abs_inner ξ k s
        (hcoord j y (-L / 2) hy (by rw [neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]))⟩
  have hv₁ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv b j v (boxPoint b j (L / 2) y)‖ ≤ W₁ ∧
      ‖dirDeriv b j v (boxPoint b j (-L / 2) y)‖ ≤ W₁ := fun j y hy => by
    have hstep : ∀ t : ℝ, |t| ≤ L / 2 → ‖dirDeriv b j v (boxPoint b j t y)‖ ≤ W₁ := fun t ht => by
      dsimp only [v]
      rw [dirDeriv_cgoPlaneWaveND, norm_mul, norm_mul, Complex.norm_I, one_mul,
        evalRND_negCVecND, norm_neg, evalRND_toComplexVec3ND]
      exact mul_le_mul (norm_evalR_cgoVec1_frame_le ξ k s j)
        (norm_negCgoTestWave3D_le_of_abs_inner ξ k s (hcoord j y t hy ht)) (norm_nonneg _) (by
          have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
          have hb : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
          positivity)
    exact ⟨hstep (L / 2) (by rw [abs_of_pos (by linarith : 0 < L / 2)]),
      hstep (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)])⟩
  have hflux := norm_boxBoundaryFluxND_le b hL hW₀ hW₁ hv₀ hv₁ hD hN
  calc (4 * Real.pi)⁻¹ * ‖boxBoundaryFluxND b L v (fun x => U₁ x - U₂ x)‖
      ≤ (4 * Real.pi)⁻¹ * (2 * ((2 + 1 : ℕ) : ℝ) * L ^ 2 * (W₀ * δN + W₁ * δD)) :=
        mul_le_mul_of_nonneg_left hflux (by positivity)
    _ = 3 * L ^ 2 / (2 * Real.pi) *
          (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
          Real.exp ((L / 2) * cgoBeta ξ s) := by
        dsimp only [W₀, W₁]
        push_cast
        field_simp [Real.pi_pos.ne']
        ring

end L2

end MathlibExt.Analysis.Scattering.PhysicalFieldRegularityL23D
