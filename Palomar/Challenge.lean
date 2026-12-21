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

public import Mathlib

/-!
# Challenge: Quantitative 3D Inverse Scattering and Linearized Calderón Stability

Self-contained Mathlib-only definitions and four headline challenge theorems from
`rh-lab-diffraction-tomography`:
1. `DiffractionTomographyChallenge.linearized_calderon_3d_opt_log_stability`:
   optimal `-α` logarithmic `L²` stability for the 3D linearized Calderón problem directly from
   the bilinear harmonic `L²(B_L)` gradient-norm operator bound.
2. `DiffractionTomographyChallenge.radial_calderon_3d_vs_2d_sharp_separation`:
   3D radial Hilbert–Schmidt divergence (`∑ (2n+1)/n² = ∞`) vs. 2D convergence (`π²/6`),
   sharp 3D dipole `H^{1/2}` bounds `(2ℓ+3)/(2ℓ+1) ∈ (1, 3]`, and sharp `K = 1` 3D radial
   Gram lower bound `(32 - √964)/120 ≥ 1/128`.
3. `DiffractionTomographyChallenge.multiscale_richardson_cgo_beats_single_scale`:
   multi-scale dyadic Richardson CGO logarithmic stability exponent beating the single-scale
   ceiling `1` (`μ(2, 6, 1/10) = 2400/2057 > 1`) with linear-in-regularity scaling.
4. `DiffractionTomographyChallenge.single_farField_cuboid_uniqueness_3D`:
   per-corner single-far-field uniqueness for axis-aligned 3D cuboids (proved via the explicit
   `1/8` single-logarithmic stability theorem).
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

/-- **Theorem 1: Linearized 3D Calderón optimal `-α` logarithmic stability.**
If a bounded compactly supported conductivity perturbation `δγ` on `X ⊆ B_R` (`R < L`) has
`H^α` Sobolev norm `≤ S_H` and its linearized Alessandrini quadratic form on `B_L` has
harmonic `L²(B_L)` gradient-norm operator bound `≤ δ_op ≤ e⁻¹`, then
`‖1_X δγ‖_{L²(ℝ³)}² ≤ (C_lin(3L, α, S_H) (log δ_op⁻¹)^{-α})²`. -/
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
  sorry

/-- **Theorem 2: Sharp 3D vs. 2D radial linearized Calderón constants.**
Proves 3D radial Hilbert–Schmidt divergence vs. 2D `π²/6` convergence, sharp 3D dipole
`H^{1/2}` ratio bounds `(2ℓ+3)/(2ℓ+1) ∈ (1, 3]` with limit `1`, and the exact `K = 1`
3D radial Gram matrix lower bound `(32 - √964)/120 ≥ 1/128`. -/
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
  sorry

/-- **Theorem 3: Multi-scale dyadic Richardson CGO stability exponent beats the single-scale
ceiling.**
Establishes the explicit witness `μ(2, 6, 1/10) = 2400/2057 > 1`, strict monotonicity in
Richardson order `m`, and linear-in-regularity lower bounds at `m = ⌈α⌉₊` and `α = 2m + 4`. -/
theorem multiscale_richardson_cgo_beats_single_scale :
    let μ : ℕ → ℝ → ℝ → ℝ := fun m α γ =>
      ((m : ℝ) * α / (α + (m : ℝ) + 1 / 2)) * (1 / (1 + γ)) ^ 2
    (μ 2 6 (1 / 10) = 2400 / 2057 ∧ 1 < μ 2 6 (1 / 10)) ∧
    (∀ m₁ m₂ : ℕ, m₁ < m₂ → ∀ α γ : ℝ, 0 < α → 0 ≤ γ → μ m₁ α γ < μ m₂ α γ) ∧
    (∀ α γ : ℝ, 1 ≤ α → 0 ≤ γ → (2 / 7 : ℝ) * α * (1 / (1 + γ)) ^ 2 ≤ μ ⌈α⌉₊ α γ) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, 0 ≤ γ →
      (2 / 3 : ℝ) * (m : ℝ) * (1 / (1 + γ)) ^ 2 < μ m (2 * (m : ℝ) + 4) γ ∧
      (1 / 9 : ℝ) * (2 * (m : ℝ) + 4) * (1 / (1 + γ)) ^ 2 ≤ μ m (2 * (m : ℝ) + 4) γ) := by
  sorry

/-- **Theorem 4: Per-corner single-far-field uniqueness for axis-aligned 3D cuboids.**
Two axis-aligned open 3D cuboids inside `B_R` with nonzero per-corner Lipschitz-continuous
scattering sources cannot produce identical far-field amplitudes on `S²`. -/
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
  sorry

end DiffractionTomographyChallenge
