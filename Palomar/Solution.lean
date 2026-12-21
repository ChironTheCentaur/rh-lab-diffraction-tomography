/-
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import DiffractionTomography

/-!
# Solution: Quantitative 3D Inverse Scattering and Linearized Calderón Stability

Proves all four statements in `Palomar.Challenge` by delegating to the verified library modules
under `MathlibExt.Analysis.Scattering`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped RealInnerProductSpace FourierTransform Topology ENNReal

namespace DiffractionTomographyChallenge

/-- Standard Euclidean Laplacian `∑ j : Fin 3, ∂_j (∂_j u)` on `ℝ³`. -/
noncomputable def laplacian3D (u : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ j : Fin 3,
    fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ j)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ j)

/-- Explicit linearized 3D Calderón stability constant `C_lin(L, α, S_H)`. -/
noncomputable def caldLinLogConst (L α S_H : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi / 3) * L ^ 3 *
      (Nat.factorial (Nat.ceil (α + 3 / 2)) : ℝ) * (2 : ℝ) ^ (Nat.ceil (α + 3 / 2)) *
      (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) +
    S_H * (2 * Real.pi * L) ^ α

/-- Axis-aligned open 3D box `∏ j, (lo j, hi j)`. -/
def openBox3D (lo hi : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin 3, lo j < x j ∧ x j < hi j}

/-- Minimum side length of an axis-aligned 3D box. -/
def boxMinSide3D (lo hi : Fin 3 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => hi j - lo j)

/-- Exact `ℓ^∞` face-offset distance between two axis-aligned 3D boxes. -/
def boxDist3D (lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => max |lo₁ j - lo₂ j| |hi₁ j - hi₂ j|)

/-- Translated and rotated positive octant `x₀ + U({x | ∀ j, 0 < x j})`. -/
def shiftedOctant3D (x₀ : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin 3, 0 < (U.symm (x - x₀)) j}

/-- Translated and rotated corner cube `x₀ + U({x | ∀ j, 0 < x j < δ})`. -/
def shiftedCornerCube3D (x₀ : EuclideanSpace ℝ (Fin 3))
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ j : Fin 3, 0 < (U.symm (x - x₀)) j ∧ (U.symm (x - x₀)) j < δ}

/-- Standard 3D Helmholtz far-field scattering amplitude
`(k² / (4π)) ∫_{B_R} exp(-i k ⟨y, ω⟩) η(y) u(y) dy`. -/
noncomputable def farFieldIntegral3D (k R : ℝ)
    (η : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (u : Lp ℂ ∞ ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)))
    (ω : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * (η y * u y)

section Helpers

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
open MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D

private lemma contDiff_cgoExpNeg3D (ζ : ComplexVec 3) :
    ContDiff ℝ 2 (fun y : R3 => Complex.exp (-Complex.I * evalRND ζ y)) := by
  have hre : ContDiff ℝ 2 (fun y : R3 => (⟪ζ.re, y⟫ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (innerSL ℝ ζ.re).contDiff
  have him : ContDiff ℝ 2 (fun y : R3 => (⟪ζ.im, y⟫ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (innerSL ℝ ζ.im).contDiff
  exact Complex.contDiff_exp.comp (contDiff_const.mul (hre.add (contDiff_const.mul him)))

private lemma laplacian3D_cgoExpNeg_eq_zero {ζ : ComplexVec 3} (hnull : cdotND ζ ζ = 0)
    (x : R3) :
    laplacian3D (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x = 0 := by
  have h := divCondOpND_one_cgoExpNeg_eq_zero (EuclideanSpace.basisFun (Fin 3) ℝ) hnull x
  simpa only [laplacian3D, MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.divCondOpND,
    dirDeriv, one_mul] using h

private lemma closedBall_subset_boxSetND_three (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L : ℝ} (hL : 0 < L) :
    Metric.closedBall (0 : R3) L ⊆ boxSetND b (3 * L) := by
  intro x hx j
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have habs : |⟪b j, x⟫| ≤ L := by
    have hcs := abs_real_inner_le_norm (b j) x
    rw [b.orthonormal.1 j, one_mul] at hcs
    exact hcs.trans hx
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

private lemma boxSetND_subset_closedBall (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L' : ℝ} (hL' : 0 < L') :
    boxSetND b L' ⊆ Metric.closedBall (0 : R3) L' := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ L' ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪b j, x⟫ ^ 2 := by
      have h := b.sum_inner_mul_inner x x
      rw [real_inner_self_eq_norm_sq] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm x (b j), sq]
    rw [hnorm]
    have hterm : ∀ j : Fin 3, ⟪b j, x⟫ ^ 2 ≤ (L' / 2) ^ 2 := fun j => by
      have hj := hx j
      nlinarith [hj.1, hj.2]
    calc ∑ j : Fin 3, ⟪b j, x⟫ ^ 2
        ≤ ∑ _j : Fin 3, (L' / 2) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * (L' / 2) ^ 2 := by simp
      _ ≤ L' ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]

private lemma integral_norm_sq_eq_norm_toLp_sq {f : R3 → ℂ} (hf : MemLp f 2 (volume : Measure R3)) :
    (∫ x : R3, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  have hinner : @inner ℂ _ _ (hf.toLp f) (hf.toLp f) =
      ∫ x : R3, @inner ℂ _ _ ((hf.toLp f : R3 → ℂ) x) ((hf.toLp f : R3 → ℂ) x) :=
    L2.inner_def (hf.toLp f) (hf.toLp f)
  have hre : ‖hf.toLp f‖ ^ 2 =
      (∫ x : R3, @inner ℂ _ _ ((hf.toLp f : R3 → ℂ) x) ((hf.toLp f : R3 → ℂ) x)).re := by
    have hs := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at hs
    exact hs
  rw [hre]
  have hae : (fun x : R3 => @inner ℂ _ _ ((hf.toLp f : R3 → ℂ) x) ((hf.toLp f : R3 → ℂ) x)) =ᵐ[volume]
      fun x : R3 => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
  rw [integral_congr_ae hae]
  have hof : (∫ x : R3, ((‖f x‖ ^ 2 : ℝ) : ℂ)) = ((∫ x : R3, ‖f x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hof, Complex.ofReal_re]

private lemma sum_norm_sq_evalRND3D (e : OrthonormalBasis (Fin 3) ℝ R3) (ζ : ComplexVec 3) :
    ∑ j : Fin 3, ‖evalRND ζ (e j)‖ ^ 2 = ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2 := by
  have hre : ∑ j : Fin 3, ⟪ζ.re, e j⟫ ^ 2 = ‖ζ.re‖ ^ 2 := by
    have h := e.sum_inner_mul_inner ζ.re ζ.re
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (e j) ζ.re, sq]
  have him : ∑ j : Fin 3, ⟪ζ.im, e j⟫ ^ 2 = ‖ζ.im‖ ^ 2 := by
    have h := e.sum_inner_mul_inner ζ.im ζ.im
    rw [real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (e j) ζ.im, sq]
  have hterm : ∀ j : Fin 3, ‖evalRND ζ (e j)‖ ^ 2 = ⟪ζ.re, e j⟫ ^ 2 + ⟪ζ.im, e j⟫ ^ 2 := fun j => by
    unfold evalRND
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  simp_rw [hterm, Finset.sum_add_distrib, hre, him]

end Helpers

theorem linearized_calderon_3d_opt_log_stability
    {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : MeasurableSet X)
    {R L α S_H δ_op : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hRL : R < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ0 : 0 < δ_op)
    (hδ1 : δ_op ≤ Real.exp (-1))
    (δγ : Lp ℂ ∞ ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict X))
    (hop : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 3) → ℂ,
      ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
      (∀ x, laplacian3D u₁ x = 0) → (∀ x, laplacian3D u₂ x = 0) →
      ‖∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) L,
          X.indicator (δγ : EuclideanSpace ℝ (Fin 3) → ℂ) x *
            ∑ j : Fin 3,
              fderiv ℝ u₁ x (EuclideanSpace.basisFun (Fin 3) ℝ j) *
              fderiv ℝ u₂ x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ≤
        δ_op *
          Real.sqrt (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) L,
            ∑ j : Fin 3, ‖fderiv ℝ u₁ x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2) *
          Real.sqrt (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) L,
            ∑ j : Fin 3, ‖fderiv ℝ u₂ x (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2))
    (hsob_int : Integrable (fun ζ : EuclideanSpace ℝ (Fin 3) =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (X.indicator (δγ : EuclideanSpace ℝ (Fin 3) → ℂ)) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : EuclideanSpace ℝ (Fin 3),
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (X.indicator (δγ : EuclideanSpace ℝ (Fin 3) → ℂ)) ζ‖ ^ 2 ≤ S_H ^ 2) :
    (∫ x : EuclideanSpace ℝ (Fin 3),
        ‖X.indicator (δγ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2) ≤
      (caldLinLogConst (3 * L) α S_H * (Real.log δ_op⁻¹) ^ (-α)) ^ 2 := by
  open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
    MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
    MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
    MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
    MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
    MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D in
  have hL : 0 < L := lt_trans hR hRL
  have h3L : 0 < 3 * L := by linarith
  have hRL3 : 2 * R < 3 * L := by linarith
  have hbound := linearized_calderon_3d_opt_log_stability_from_gradNorm
    hX hR hXsub hRL3 hα hSH hδ0 hδ1 δγ (fun ξ => by
      dsimp only
      let b := cgoFrameND (by norm_num : 3 ≤ 3) ξ
      let b₀ := EuclideanSpace.basisFun (Fin 3) ℝ
      let ζ₁ := caldVec1ND (by norm_num : 3 ≤ 3) ξ
      let ζ₂ := caldVec2ND (by norm_num : 3 ≤ 3) ξ
      let u₁ : R3 → ℂ := fun y => Complex.exp (-Complex.I * evalRND ζ₁ y)
      let u₂ : R3 → ℂ := fun y => Complex.exp (-Complex.I * evalRND ζ₂ y)
      have hnull := caldVec_null_ND (by norm_num : 3 ≤ 3) ξ
      have hop_u := hop u₁ u₂ (contDiff_cgoExpNeg3D ζ₁) (contDiff_cgoExpNeg3D ζ₂)
        (laplacian3D_cgoExpNeg_eq_zero hnull.1) (laplacian3D_cgoExpNeg_eq_zero hnull.2)
      have hdot_eq : ∀ x : R3,
          (∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x) =
            ∑ j : Fin 3, fderiv ℝ u₁ x (b₀ j) * fderiv ℝ u₂ x (b₀ j) := fun x => by
        have hside : ∀ (e : OrthonormalBasis (Fin 3) ℝ R3),
            (∑ j : Fin 3, dirDeriv e j u₁ x * dirDeriv e j u₂ x) =
              -(cdotND ζ₁ ζ₂) * (u₁ x * u₂ x) := fun e => by
          have ht : ∀ j : Fin 3,
              dirDeriv e j u₁ x * dirDeriv e j u₂ x =
                -(evalRND ζ₁ (e j) * evalRND ζ₂ (e j)) * (u₁ x * u₂ x) := fun j => by
            rw [dirDeriv_cgoExpNeg e j ζ₁ x, dirDeriv_cgoExpNeg e j ζ₂ x]
            calc ((-Complex.I * evalRND ζ₁ (e j)) * u₁ x) *
                    ((-Complex.I * evalRND ζ₂ (e j)) * u₂ x)
                = (Complex.I ^ 2) * (evalRND ζ₁ (e j) * evalRND ζ₂ (e j)) * (u₁ x * u₂ x) := by
                    ring
              _ = -(evalRND ζ₁ (e j) * evalRND ζ₂ (e j)) * (u₁ x * u₂ x) := by
                    rw [Complex.I_sq]; ring
          simp_rw [ht, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_evalRND_mul_eq_cdotND e ζ₁ ζ₂]
        rw [hside b]
        simpa only [dirDeriv] using (hside b₀).symm
      have hnorm_eq : ∀ (ζ : ComplexVec 3) (x : R3),
          (∑ j : Fin 3, ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2) =
            ∑ j : Fin 3,
              ‖fderiv ℝ (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x (b₀ j)‖ ^ 2 :=
        fun ζ x => by
          have hside : ∀ (e : OrthonormalBasis (Fin 3) ℝ R3),
              (∑ j : Fin 3, ‖dirDeriv e j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2) =
                (‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (2 * ⟪ζ.im, x⟫) := fun e => by
            have ht : ∀ j : Fin 3,
                ‖dirDeriv e j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2 =
                  ‖evalRND ζ (e j)‖ ^ 2 * Real.exp (2 * ⟪ζ.im, x⟫) := fun j => by
              rw [dirDeriv_cgoExpNeg e j ζ x, norm_mul, norm_mul, norm_neg, Complex.norm_I,
                one_mul, mul_pow, Complex.norm_exp]
              have hre : (-Complex.I * evalRND ζ x).re = ⟪ζ.im, x⟫ := by
                unfold evalRND; simp [mul_add, mul_left_comm Complex.I]
              rw [hre, ← Real.exp_nat_mul, Nat.cast_ofNat]
            simp_rw [ht, ← Finset.sum_mul, sum_norm_sq_evalRND3D e ζ]
          rw [hside b]
          simpa only [dirDeriv] using (hside b₀).symm
      have hsub : Metric.closedBall (0 : R3) L ⊆ boxSetND b (3 * L) :=
        closedBall_subset_boxSetND_three b hL
      have hLHS :
          (∫ x in boxSetND b (3 * L),
              contrastExt X δγ x * ∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x) =
            ∫ x in Metric.closedBall (0 : R3) L,
              X.indicator (δγ : R3 → ℂ) x *
                ∑ j : Fin 3, fderiv ℝ u₁ x (b₀ j) * fderiv ℝ u₂ x (b₀ j) := by
        simp_rw [hdot_eq, contrastExt]
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_boxSetND b (3 * L)).nullMeasurableSet
          hsub (Eventually.of_forall fun x hx => ?_)
        have hxnot : x ∉ X := fun hxX => by
          have h1 : x ∈ Metric.closedBall (0 : R3) R := hXsub hxX
          have h2 : x ∈ Metric.closedBall (0 : R3) L :=
            Metric.closedBall_subset_closedBall hRL.le h1
          exact hx.2 h2
        simp [hxnot]
      have hint_grad : ∀ (ζ : ComplexVec 3),
          IntegrableOn (fun x : R3 =>
            ∑ j : Fin 3, ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2)
            (boxSetND b (3 * L)) volume := fun ζ => by
        have hEq : (fun x : R3 =>
            ∑ j : Fin 3, ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2) =
            fun x : R3 => (‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (2 * ⟪ζ.im, x⟫) := by
          ext x
          have ht : ∀ j : Fin 3,
              ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2 =
                ‖evalRND ζ (b j)‖ ^ 2 * Real.exp (2 * ⟪ζ.im, x⟫) := fun j => by
            rw [dirDeriv_cgoExpNeg b j ζ x, norm_mul, norm_mul, norm_neg, Complex.norm_I,
              one_mul, mul_pow, Complex.norm_exp]
            have hre : (-Complex.I * evalRND ζ x).re = ⟪ζ.im, x⟫ := by
              unfold evalRND; simp [mul_add, mul_left_comm Complex.I]
            rw [hre, ← Real.exp_nat_mul, Nat.cast_ofNat]
          simp_rw [ht, ← Finset.sum_mul, sum_norm_sq_evalRND3D b ζ]
        rw [hEq]
        have hcont : Continuous (fun x : R3 =>
            (‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (2 * ⟪ζ.im, x⟫)) :=
          continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : R3) (3 * L))).mono_set (boxSetND_subset_closedBall b h3L)
      have hg1 :
          (∫ x in Metric.closedBall (0 : R3) L, ∑ j : Fin 3, ‖fderiv ℝ u₁ x (b₀ j)‖ ^ 2) ≤
            ∫ x in boxSetND b (3 * L), ∑ j : Fin 3, ‖dirDeriv b j u₁ x‖ ^ 2 := by
        have h1 : (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ u₁ x (b₀ j)‖ ^ 2) =
            fun x : R3 => ∑ j : Fin 3, ‖dirDeriv b j u₁ x‖ ^ 2 :=
          funext fun x => (hnorm_eq ζ₁ x).symm
        rw [h1]
        exact setIntegral_mono_set (hint_grad ζ₁)
          (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Eventually.of_forall hsub)
      have hg2 :
          (∫ x in Metric.closedBall (0 : R3) L, ∑ j : Fin 3, ‖fderiv ℝ u₂ x (b₀ j)‖ ^ 2) ≤
            ∫ x in boxSetND b (3 * L), ∑ j : Fin 3, ‖dirDeriv b j u₂ x‖ ^ 2 := by
        have h2 : (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ u₂ x (b₀ j)‖ ^ 2) =
            fun x : R3 => ∑ j : Fin 3, ‖dirDeriv b j u₂ x‖ ^ 2 :=
          funext fun x => (hnorm_eq ζ₂ x).symm
        rw [h2]
        exact setIntegral_mono_set (hint_grad ζ₂)
          (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Eventually.of_forall hsub)
      change ‖∫ x in boxSetND b (3 * L),
          contrastExt X δγ x * ∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x‖ ≤
        δ_op * Real.sqrt (∫ x in boxSetND b (3 * L), ∑ j : Fin 3, ‖dirDeriv b j u₁ x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b (3 * L), ∑ j : Fin 3, ‖dirDeriv b j u₂ x‖ ^ 2)
      rw [hLHS]
      calc _ ≤ _ := hop_u
        _ ≤ δ_op * Real.sqrt (∫ x in boxSetND b (3 * L), ∑ j : Fin 3, ‖dirDeriv b j u₁ x‖ ^ 2) *
              Real.sqrt (∫ x in boxSetND b (3 * L), ∑ j : Fin 3, ‖dirDeriv b j u₂ x‖ ^ 2) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.sqrt_le_sqrt hg1) (Real.sqrt_le_sqrt hg2)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ0.le)
    hsob_int hsob_le
  have hmem := memLp_two_contrastExt hX hR hXsub δγ
  change (∫ x : R3, ‖contrastExt X δγ x‖ ^ 2) ≤ _
  rw [integral_norm_sq_eq_norm_toLp_sq hmem]
  have hconst_eq :
      MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability.caldLinLogConst (3 * L) α S_H =
        caldLinLogConst (3 * L) α S_H := rfl
  rw [hconst_eq] at hbound
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

theorem radial_calderon_3d_vs_2d_sharp_separation :
    (¬ Summable (fun n : ℕ => (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2)) ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) atTop atTop ∧
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) ∧
    Real.sqrt (8 / Real.pi) < Real.pi ^ 2 / 6 ∧
    (∀ ℓ : ℕ, 1 < (2 * (ℓ : ℝ) + 3) / (2 * (ℓ : ℝ) + 1) ∧
      (2 * (ℓ : ℝ) + 3) / (2 * (ℓ : ℝ) + 1) ≤ 3) ∧
    Tendsto (fun ℓ : ℕ => (2 * (ℓ : ℝ) + 3) / (2 * (ℓ : ℝ) + 1)) atTop (𝓝 1) ∧
    (∀ a b : ℝ,
      ((32 - Real.sqrt 964) / 120) * (a ^ 2 + b ^ 2) ≤
        ∫ r in (0 : ℝ)..1, r ^ 2 * (a + b * r) ^ 2) ∧
    (∀ a b : ℝ,
      (a ^ 2 + b ^ 2) / 128 ≤
        ∫ r in (0 : ℝ)..1, r ^ 2 * (a + b * r) ^ 2) := by
  open MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability in
  exact ⟨radialHS3D_not_summable,
    tendsto_radialHS3D_atTop,
    radialHS2D_hasSum_zeta_two,
    sqrt_eight_div_pi_lt_zeta_two,
    dipoleHhalfRatio_sharp_bounds.2.1,
    dipoleHhalfRatio_sharp_bounds.2.2.2,
    radial_K1_gram_matrix_lower_bound.2.2.1,
    radial_K1_gram_matrix_lower_bound.2.2.2⟩

theorem multiscale_richardson_cgo_beats_single_scale :
    let μ : ℕ → ℝ → ℝ → ℝ := fun m α γ =>
      ((m : ℝ) * α / (α + (m : ℝ) + 1 / 2)) * (1 / (1 + γ)) ^ 2
    (μ 2 6 (1 / 10) = 2400 / 2057 ∧ 1 < μ 2 6 (1 / 10)) ∧
    (∀ m₁ m₂ : ℕ, m₁ < m₂ → ∀ α γ : ℝ, 0 < α → 0 ≤ γ → μ m₁ α γ < μ m₂ α γ) ∧
    (∀ α γ : ℝ, 1 ≤ α → 0 ≤ γ → (2 / 7 : ℝ) * α * (1 / (1 + γ)) ^ 2 ≤ μ ⌈α⌉₊ α γ) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, 0 ≤ γ →
      (2 / 3 : ℝ) * (m : ℝ) * (1 / (1 + γ)) ^ 2 < μ m (2 * (m : ℝ) + 4) γ ∧
      (1 / 9 : ℝ) * (2 * (m : ℝ) + 4) * (1 / (1 + γ)) ^ 2 ≤ μ m (2 * (m : ℝ) + 4) γ) := by
  open MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D in
  exact ⟨multiScaleRateExponent_two_six_tenth,
    fun _ _ hm _ _ hα hγ => multiScaleRateExponent_strictMono_m hm hα hγ,
    fun _ _ hα hγ => multiScaleRateExponent_ceil_ge hα hγ,
    fun _ hm _ hγ => multiScaleRateExponent_two_m_add_four_ge hm hγ⟩

theorem single_farField_cuboid_uniqueness_3D
    {lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ} (hlt1 : ∀ j : Fin 3, lo₁ j < hi₁ j)
    (hlt2 : ∀ j : Fin 3, lo₂ j < hi₂ j)
    {k R h_min c₀ L_lip M₁ M₂ : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : openBox3D lo₁ hi₁ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hD2R : openBox3D lo₂ hi₂ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hside1 : h_min ≤ boxMinSide3D lo₁ hi₁) (hside2 : h_min ≤ boxMinSide3D lo₂ hi₂)
    (η₁ η₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (u₁ u₂ : Lp ℂ ∞ ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ openBox3D lo₁ hi₁, (η₁ : EuclideanSpace ℝ (Fin 3) → ℂ) x = 0)
    (hsupp2 : ∀ x ∉ openBox3D lo₂ hi₂, (η₂ : EuclideanSpace ℝ (Fin 3) → ℂ) x = 0)
    (hbd1 : ∀ x ∈ openBox3D lo₁ hi₁,
      ‖(k : ℂ) ^ 2 * (η₁ : EuclideanSpace ℝ (Fin 3) → ℂ) x *
        (u₁ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ openBox3D lo₂ hi₂,
      ‖(k : ℂ) ^ 2 * (η₂ : EuclideanSpace ℝ (Fin 3) → ℂ) x *
        (u₂ : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : EuclideanSpace ℝ (Fin 3))
      (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      openBox3D lo₁ hi₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₁ hi₁)) ⊆
        openBox3D lo₁ hi₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₁ hi₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : EuclideanSpace ℝ (Fin 3) → ℂ) x *
            (u₁ : EuclideanSpace ℝ (Fin 3) → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : EuclideanSpace ℝ (Fin 3))
      (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
      openBox3D lo₂ hi₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₂ hi₂)) ⊆
        openBox3D lo₂ hi₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube3D x₀ U (min (boxDist3D lo₁ hi₁ lo₂ hi₂) (boxMinSide3D lo₂ hi₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : EuclideanSpace ℝ (Fin 3) → ℂ) x *
            (u₂ : EuclideanSpace ℝ (Fin 3) → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (heq : ∀ ω : EuclideanSpace ℝ (Fin 3), ‖ω‖ = 1 →
      farFieldIntegral3D k R η₁ u₁ ω = farFieldIntegral3D k R η₂ u₂ ω) :
    lo₁ = lo₂ ∧ hi₁ = hi₂ := by
  open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
    MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
    MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D
    MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D in
  let D₁ : Cuboid3D := ⟨lo₁, hi₁, hlt1⟩
  let D₂ : Cuboid3D := ⟨lo₂, hi₂, hlt2⟩
  have hmem : ∀ (D : Cuboid3D) (η : L2R 3),
      cuboidSet D ⊆ Metric.closedBall (0 : R3) R →
      (∀ x ∉ cuboidSet D, (η : R3 → ℂ) x = 0) →
      η ∈ SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall := by
    intro D η hsub hsupp
    rw [mem_supportedL2_iff]
    apply Lp.ext
    have h1 := ((Lp.memLp η).indicator
      (s := Metric.closedBall (0 : R3) R) measurableSet_closedBall.nullMeasurableSet).coeFn_toLp
    filter_upwards [h1] with x hx
    change ((Lp.memLp η).indicator
      (s := Metric.closedBall (0 : R3) R) measurableSet_closedBall.nullMeasurableSet).toLp
      ((Metric.closedBall (0 : R3) R).indicator η) x = η x
    rw [hx]
    by_cases hxR : x ∈ Metric.closedBall (0 : R3) R
    · exact Set.indicator_of_mem hxR _
    · rw [Set.indicator_of_notMem hxR]
      exact (hsupp x (fun hxD => hxR (hsub hxD))).symm
  let η₁' : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall :=
    ⟨η₁, hmem D₁ η₁ hD1R hsupp1⟩
  let η₂' : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall :=
    ⟨η₂, hmem D₂ η₂ hD2R hsupp2⟩
  have hD : D₁ = D₂ :=
    single_farField_cuboid_uniqueness_3D_perCorner hk hR hh hc₀ hLl hM₁ hM₂
      hD1R hD2R hside1 hside2 η₁' η₂' u₁ u₂ hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2 heq
  exact ⟨congrArg Cuboid3D.lo hD, congrArg Cuboid3D.hi hD⟩

end DiffractionTomographyChallenge
