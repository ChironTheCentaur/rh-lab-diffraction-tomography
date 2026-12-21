/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

/-!
# Explicit single-far-field shape stability in 3D (AH22)

Proves explicit closed-form shape stability and uniqueness from a single incident wave for
distinct 3D cuboids (and 2D rectangle corner isolation), with no Lambert `W` function:

1. **`AnisoCornerCGO3D`:**
   - Anisotropic-decay 3D corner orthonormal frame `anisoCornerBasis3D ε` (`0 < ε ≤ 1`) with
     unit decay direction `anisoMu ε = (1 / √(1 + 2 ε²)) • (1, ε, ε)` and orthogonal oscillation
     direction `anisoNu = (0, 1 / √2, -1 / √2)`.
   - Exact octant Laplace integral `1 / (β₀ (β₁² + α²))`, `ε`-uniform lower bound `2 / (3 τ³)`
     for `|k| ≤ τ`, linear moment `27 / (ε³ τ⁴)`, exterior tail `27 / (δ ε³ τ⁴)`, and
     whole-second-obstacle bound `3456 * M₂ * vol / (d⁴ τ⁴)` whenever `z₀ ≥ d` and `z₁, z₂ ≥ -2 R`.
2. **`CuboidIsolation3D`:**
   - `Cuboid3D` and metric `cuboidDist D₁ D₂` (symmetry, nonnegativity, `= 0 ↔ D₁ = D₂`).
   - Exact extreme-corner isolation (`cuboid_isolation_3D`) for EVERY pair `D₁ ≠ D₂` inside
     `closedBall 0 R`, producing a sign-flip/permutation isometry `U` and vertex `x₀` such that
     `D₁ ⊆ shiftedOctant3D x₀ U`, `shiftedCornerCube x₀ U (min d h_min) ⊆ D₁`, and every
     `x ∈ D₂` satisfies `(U⁻¹(x - x₀))₀ ≥ d` and `(U⁻¹(x - x₀))₁,₂ ≥ -2 R`.
   - 2D rectangle analog (`Rect2D`, `rectDist`, `rect_isolation_2D`).
3. **`SingleFarFieldShapeStability3D`:**
   - Explicit two-cuboid corner-difference CGO lower bound `c₀ / (3 τ³)`.
   - Explicit closed-form **boundary-Cauchy single-log stability**
     `cuboidDist D₁ D₂ ≤ ((L + 1) * K_tau) ^ (1 / 4) / (log (C_b / B_∂)) ^ (1 / 4)`.
   - Explicit closed-form **single-far-field stability**
     `cuboidDist D₁ D₂ ≤ (K_exp * K_tau ^ 4) ^ (1 / 16) / (log (C_min / ε_ff)) ^ (1 / 16)`
     (plus double-log corollary) via `norm_farFieldComplexExt3D_sub_sphereComplexMap_le`.
   - **Single-far-field uniqueness corollary:** equal far fields on `S²` imply `D₁ = D₂`.
4. **Capstone:** `explicit_single_far_field_shape_stability_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence (L2R SupportedL2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D (ComplexVec3 evalR)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D (e3 laplacian_eq_sum_fderiv_apply)
open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

/-! ## Section 1: Anisotropic-decay 3D corner CGO wave and Laplace estimates -/

section AnisoCornerCGO3D

/-- Normalization factor `1 / √(1 + 2 ε²)` for the anisotropic corner decay direction. -/
def anisoC (ε : ℝ) : ℝ := 1 / Real.sqrt (1 + 2 * ε ^ 2)

theorem anisoC_pos (ε : ℝ) : 0 < anisoC ε := by unfold anisoC; positivity

theorem anisoC_le_one (ε : ℝ) : anisoC ε ≤ 1 := by
  unfold anisoC
  rw [div_le_one (by positivity)]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ε])

theorem one_div_sqrt3_le_anisoC {ε : ℝ} (hε1 : |ε| ≤ 1) : 1 / Real.sqrt 3 ≤ anisoC ε := by
  unfold anisoC
  refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
  have : ε ^ 2 ≤ 1 := by have h := abs_le.mp hε1; nlinarith
  linarith

/-- Anisotropic unit decay direction `c_ε (1, ε, ε)` favoring coordinate `0`. -/
def anisoMu (ε : ℝ) : R3 := anisoC ε • WithLp.toLp 2 ![1, ε, ε]

/-- Unit oscillation direction `(0, 1/√2, -1/√2)` orthogonal to `anisoMu ε` for all `ε`. -/
def anisoNu : R3 := WithLp.toLp 2 ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

/-- Third unit vector completing `(anisoNu, anisoMu ε)` to an orthonormal basis of `ℝ³`. -/
def anisoPerp (ε : ℝ) : R3 :=
  (1 / Real.sqrt (2 * (1 + 2 * ε ^ 2))) • WithLp.toLp 2 ![-2 * ε, 1, 1]

theorem norm_anisoMu (ε : ℝ) : ‖anisoMu ε‖ = 1 := by
  have hsq : ‖anisoMu ε‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [anisoMu, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, anisoC, one_div, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * ε ^ 2)]
    field_simp [show (1 + 2 * ε ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  nlinarith [norm_nonneg (anisoMu ε)]

theorem norm_anisoNu : ‖anisoNu‖ = 1 := by
  have hsq : ‖anisoNu‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [anisoNu, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_sq, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg anisoNu]

theorem norm_anisoPerp (ε : ℝ) : ‖anisoPerp ε‖ = 1 := by
  have hsq : ‖anisoPerp ε‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [anisoPerp, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_div, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + 2 * ε ^ 2))]
    field_simp [show (1 + 2 * ε ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  nlinarith [norm_nonneg (anisoPerp ε)]

theorem inner_anisoMu_anisoNu (ε : ℝ) : ⟪anisoMu ε, anisoNu⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin 3, anisoNu i * (anisoMu ε) i = 0
  rw [Fin.sum_univ_three]
  simp [anisoMu, anisoNu]

theorem anisoCornerBasis3D_orthonormal (ε : ℝ) :
    Orthonormal ℝ (![anisoNu, anisoMu ε, anisoPerp ε] : Fin 3 → R3) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
  · change ⟪anisoNu, anisoNu⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_anisoNu, one_pow]
  · change ⟪anisoNu, anisoMu ε⟫ = 0
    rw [real_inner_comm]; exact inner_anisoMu_anisoNu ε
  · change ⟪anisoNu, anisoPerp ε⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, (anisoPerp ε) m * anisoNu m = 0
    rw [Fin.sum_univ_three]; simp [anisoPerp, anisoNu]
  · change ⟪anisoMu ε, anisoNu⟫ = 0
    exact inner_anisoMu_anisoNu ε
  · change ⟪anisoMu ε, anisoMu ε⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_anisoMu, one_pow]
  · change ⟪anisoMu ε, anisoPerp ε⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, (anisoPerp ε) m * (anisoMu ε) m = 0
    rw [Fin.sum_univ_three]; simp [anisoPerp, anisoMu]; ring
  · change ⟪anisoPerp ε, anisoNu⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, anisoNu m * (anisoPerp ε) m = 0
    rw [Fin.sum_univ_three]; simp [anisoPerp, anisoNu]
  · change ⟪anisoPerp ε, anisoMu ε⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, (anisoMu ε) m * (anisoPerp ε) m = 0
    rw [Fin.sum_univ_three]; simp [anisoPerp, anisoMu]; ring
  · change ⟪anisoPerp ε, anisoPerp ε⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_anisoPerp, one_pow]

/-- Explicit orthonormal basis `(anisoNu, anisoMu ε, anisoPerp ε)` of `ℝ³`. -/
def anisoCornerBasis3D (ε : ℝ) : OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.mk (anisoCornerBasis3D_orthonormal ε)
    (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
      exact ((anisoCornerBasis3D_orthonormal ε).linearIndependent.span_eq_top_of_card_eq_finrank
        hcard).ge)

/-- Anisotropic complex wavevector `ζ_ε(k, τ) = √(τ² + k²) · anisoNu + i τ · anisoMu ε`. -/
def anisoCornerCgoVec (ε k τ : ℝ) : ComplexVec 3 where
  re := Real.sqrt (τ ^ 2 + k ^ 2) • anisoNu
  im := τ • anisoMu ε

/-- Anisotropic corner CGO plane wave `exp(i ζ_ε(k, τ) · x)`. -/
def anisoCornerCgoWave (ε k τ : ℝ) : R3 → ℂ :=
  cgoPlaneWaveND (anisoCornerCgoVec ε k τ)

/-- Shifted and orthogonally rotated anisotropic corner CGO wave. -/
def shiftedAnisoCornerCgoWave (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (ε k τ : ℝ) (x : R3) : ℂ :=
  anisoCornerCgoWave ε k τ (U.symm (x - x₀))

theorem cdotND_anisoCornerCgoVec_self (ε k τ : ℝ) :
    cdotND (anisoCornerCgoVec ε k τ) (anisoCornerCgoVec ε k τ) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  have hre : ‖(anisoCornerCgoVec ε k τ).re‖ ^ 2 = τ ^ 2 + k ^ 2 := by
    change ‖Real.sqrt (τ ^ 2 + k ^ 2) • anisoNu‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, norm_anisoNu, mul_one, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
  have him : ‖(anisoCornerCgoVec ε k τ).im‖ ^ 2 = τ ^ 2 := by
    change ‖τ • anisoMu ε‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, norm_anisoMu, mul_one, sq_abs]
  have horth : ⟪(anisoCornerCgoVec ε k τ).re, (anisoCornerCgoVec ε k τ).im⟫ = 0 := by
    change ⟪Real.sqrt (τ ^ 2 + k ^ 2) • anisoNu, τ • anisoMu ε⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (anisoMu ε) anisoNu,
      inner_anisoMu_anisoNu]; ring
  rw [hre, him, horth]; push_cast; ring

theorem contDiff_anisoCornerCgoWave (ε k τ : ℝ) : ContDiff ℝ 2 (anisoCornerCgoWave ε k τ) := by
  have : anisoCornerCgoWave ε k τ =
      fun x => Complex.exp (Complex.I * evalRCLMND (anisoCornerCgoVec ε k τ) x) :=
    funext fun x => by simp [anisoCornerCgoWave, cgoPlaneWaveND]
  rw [this]
  exact Complex.contDiff_exp.comp (contDiff_const.mul (evalRCLMND _).contDiff)

theorem norm_anisoCornerCgoWave (ε k τ : ℝ) (x : R3) :
    ‖anisoCornerCgoWave ε k τ x‖ = Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
  unfold anisoCornerCgoWave cgoPlaneWaveND evalRND anisoCornerCgoVec
  rw [Complex.norm_exp]; congr 1
  have hre : (Complex.I * ((⟪Real.sqrt (τ ^ 2 + k ^ 2) • anisoNu, x⟫ : ℂ) +
      Complex.I * (⟪τ • anisoMu ε, x⟫ : ℂ))).re = -⟪τ • anisoMu ε, x⟫ := by
    simp [mul_add, mul_left_comm Complex.I]
  rw [hre, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
  change -(τ * ∑ i : Fin 3, x i * (anisoMu ε) i) = _
  rw [Fin.sum_univ_three]
  simp [anisoMu]; ring

private theorem anisoCornerCgoWave_eq_prod (ε k τ : ℝ) (x : R3) :
    anisoCornerCgoWave ε k τ x =
      ∏ j : Fin 3, Complex.exp
        ((![-((τ * anisoC ε : ℝ) : ℂ),
            -((τ * anisoC ε * ε : ℝ) : ℂ) +
              Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 : ℝ) : ℂ),
            -((τ * anisoC ε * ε : ℝ) : ℂ) -
              Complex.I * ((Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 : ℝ) : ℂ)] j) * (x j : ℂ)) := by
  unfold anisoCornerCgoWave cgoPlaneWaveND evalRND anisoCornerCgoVec
  rw [Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, real_inner_smul_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change Complex.I *
      (((Real.sqrt (τ ^ 2 + k ^ 2) * ∑ i : Fin 3, x i * anisoNu i : ℝ) : ℂ) +
        Complex.I * ((τ * ∑ i : Fin 3, x i * (anisoMu ε) i : ℝ) : ℂ)) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp [anisoMu, anisoNu]; ring_nf; simp only [Complex.I_sq]; ring

private def posOctPi' : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Ioi (0 : ℝ)

private theorem integrableOn_octant3D_prod' {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ j : Fin 3, IntegrableOn (f j) (Ioi 0) volume) :
    IntegrableOn (fun x : R3 => ∏ j : Fin 3, f j (x j)) octant3D volume := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage measurableSet_octant3D
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹' octant3D = posOctPi' := by
    ext c; simp [octant3D, posOctPi']
  rw [hpre] at hmp
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mp ?_
  change Integrable (fun c : Fin 3 → ℝ => ∏ j : Fin 3, f j (c j))
    ((volume : Measure (Fin 3 → ℝ)).restrict posOctPi')
  rw [show (volume : Measure (Fin 3 → ℝ)).restrict posOctPi' =
      Measure.pi fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioi 0) from
    Measure.restrict_pi_pi (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioi 0)]
  exact Integrable.fintype_prod hf

private theorem integrableOn_octant3D_norm_aniso {ε : ℝ} (hε : 0 < ε) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    IntegrableOn (fun x : R3 => ‖anisoCornerCgoWave ε k τ x‖) octant3D volume := by
  obtain ⟨β₀, hβ0⟩ : ∃ x : ℝ, x = τ * anisoC ε := ⟨_, rfl⟩
  obtain ⟨β₁, hβ1⟩ : ∃ x : ℝ, x = τ * anisoC ε * ε := ⟨_, rfl⟩
  have hβ0p : 0 < β₀ := by rw [hβ0]; exact mul_pos hτ (anisoC_pos ε)
  have hβ1p : 0 < β₁ := by rw [hβ1]; exact mul_pos (mul_pos hτ (anisoC_pos ε)) hε
  let b : Fin 3 → ℝ := ![β₀, β₁, β₁]
  have hfun : (fun x : R3 => ‖anisoCornerCgoWave ε k τ x‖) =
      fun x : R3 => ∏ j : Fin 3, Real.exp (-b j * x j) := by
    ext x; rw [norm_anisoCornerCgoWave, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp [b, hβ0, hβ1]; ring
  rw [hfun]
  refine integrableOn_octant3D_prod' (f := fun j t => Real.exp (-b j * t)) fun j => ?_
  have hbj : 0 < b j := by fin_cases j <;> simpa [b]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

/-- **Exact anisotropic 3D octant Laplace integral:**
`∫_{octant3D} anisoCornerCgoWave ε k τ = 1 / (β₀ (β₁² + α²))` for `ε > 0`, `τ > 0`. -/
theorem integral_octant3D_anisoCornerCgoWave {ε : ℝ} (hε : 0 < ε) (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in octant3D, anisoCornerCgoWave ε k τ x =
      ((1 / ((τ * anisoC ε) * ((τ * anisoC ε * ε) ^ 2 + (τ ^ 2 + k ^ 2) / 2)) : ℝ) : ℂ) := by
  obtain ⟨β₀, hβ0⟩ : ∃ x : ℝ, x = τ * anisoC ε := ⟨_, rfl⟩
  obtain ⟨β₁, hβ1⟩ : ∃ x : ℝ, x = τ * anisoC ε * ε := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 := ⟨_, rfl⟩
  have hβ0p : 0 < β₀ := by rw [hβ0]; exact mul_pos hτ (anisoC_pos ε)
  have hβ1p : 0 < β₁ := by rw [hβ1]; exact mul_pos (mul_pos hτ (anisoC_pos ε)) hε
  let a : Fin 3 → ℂ := ![-(β₀ : ℂ), -(β₁ : ℂ) + Complex.I * (α : ℂ),
    -(β₁ : ℂ) - Complex.I * (α : ℂ)]
  have hint_eq : ∫ x in octant3D, anisoCornerCgoWave ε k τ x =
      ∫ x in octant3D, ∏ j : Fin 3, Complex.exp (a j * (x j : ℂ)) :=
    setIntegral_congr_fun measurableSet_octant3D fun x _ => by
      rw [anisoCornerCgoWave_eq_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2; fin_cases j <;> simp [a, hβ0, hβ1, hα]
  rw [hint_eq, integral_octant3D_prod (fun j t => Complex.exp (a j * (t : ℂ))),
    Fin.prod_univ_three]
  have h0 : ∫ t : ℝ in Ioi 0, Complex.exp (a 0 * (t : ℂ)) = 1 / (β₀ : ℂ) := by
    simpa [a] using integral_Ioi_cexp_neg_mul (a := (β₀ : ℂ)) (by simpa using hβ0p)
  have h1 : ∫ t : ℝ in Ioi 0, Complex.exp (a 1 * (t : ℂ)) =
      1 / ((β₁ : ℂ) - Complex.I * (α : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β₁ : ℂ) - Complex.I * (α : ℂ)) (by simpa using hβ1p)
    simpa [a, sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h2 : ∫ t : ℝ in Ioi 0, Complex.exp (a 2 * (t : ℂ)) =
      1 / ((β₁ : ℂ) + Complex.I * (α : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β₁ : ℂ) + Complex.I * (α : ℂ)) (by simpa using hβ1p)
    simpa [a, sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  rw [h0, h1, h2]
  have hαsq : α ^ 2 = (τ ^ 2 + k ^ 2) / 2 := by
    rw [hα, div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod : ((β₁ : ℂ) - Complex.I * (α : ℂ)) * ((β₁ : ℂ) + Complex.I * (α : ℂ)) =
      ((β₁ ^ 2 + α ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [mul_assoc, one_div_mul_one_div, hprod, one_div_mul_one_div, hαsq, hβ0, hβ1]
  push_cast; rfl

/-- **`ε`-uniform lower bound** `2 / (3 τ³) ≤ ‖∫_{octant3D} anisoCornerCgoWave ε k τ‖`
for all `0 < ε ≤ 1` and `|k| ≤ τ`. -/
theorem norm_integral_octant3D_anisoCornerCgoWave_ge {ε k τ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hτ : 0 < τ) (hkτ : |k| ≤ τ) :
    2 / (3 * τ ^ 3) ≤ ‖∫ x in octant3D, anisoCornerCgoWave ε k τ x‖ := by
  rw [integral_octant3D_anisoCornerCgoWave hε k hτ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by have := anisoC_pos ε; positivity)]
  have hβ0_le : τ * anisoC ε ≤ τ := by
    nlinarith [anisoC_le_one ε]
  have hβ1_sq : (τ * anisoC ε * ε) ^ 2 ≤ τ ^ 2 / 3 := by
    have hc_sq : anisoC ε ^ 2 = 1 / (1 + 2 * ε ^ 2) := by
      unfold anisoC; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have heq : (τ * anisoC ε * ε) ^ 2 = τ ^ 2 * (ε ^ 2 / (1 + 2 * ε ^ 2)) := by
      rw [show (τ * anisoC ε * ε) ^ 2 = τ ^ 2 * anisoC ε ^ 2 * ε ^ 2 by ring, hc_sq]; ring
    rw [heq]
    have hfrac : ε ^ 2 / (1 + 2 * ε ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [sq_nonneg τ]
  have hksq : k ^ 2 ≤ τ ^ 2 := by have h := abs_le.mp hkτ; nlinarith
  have hden_le : (τ * anisoC ε) * ((τ * anisoC ε * ε) ^ 2 + (τ ^ 2 + k ^ 2) / 2) ≤
      (3 / 2 : ℝ) * τ ^ 3 := by
    have h1 : (τ * anisoC ε * ε) ^ 2 + (τ ^ 2 + k ^ 2) / 2 ≤ (3 / 2 : ℝ) * τ ^ 2 := by nlinarith
    have h2 : 0 ≤ (τ * anisoC ε * ε) ^ 2 + (τ ^ 2 + k ^ 2) / 2 := by positivity
    nlinarith
  have hpos_den : 0 < (τ * anisoC ε) * ((τ * anisoC ε * ε) ^ 2 + (τ ^ 2 + k ^ 2) / 2) := by
    have := anisoC_pos ε; positivity
  rw [div_le_div_iff₀ (by positivity) hpos_den]
  nlinarith

private theorem integrableOn_octant3D_norm_linear_aniso {ε : ℝ} (hε : 0 < ε) (k : ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    IntegrableOn (fun x : R3 => ‖x‖ * ‖anisoCornerCgoWave ε k τ x‖) octant3D volume := by
  obtain ⟨β₀, hβ0⟩ : ∃ x : ℝ, x = τ * anisoC ε := ⟨_, rfl⟩
  obtain ⟨β₁, hβ1⟩ : ∃ x : ℝ, x = τ * anisoC ε * ε := ⟨_, rfl⟩
  have hβ0p : 0 < β₀ := by rw [hβ0]; exact mul_pos hτ (anisoC_pos ε)
  have hβ1p : 0 < β₁ := by rw [hβ1]; exact mul_pos (mul_pos hτ (anisoC_pos ε)) hε
  let b : Fin 3 → ℝ := ![β₀, β₁, β₁]
  let ffac : Fin 3 → Fin 3 → ℝ → ℝ := fun i j t =>
    if j = i then t * Real.exp (-b j * t) else Real.exp (-b j * t)
  let term : Fin 3 → R3 → ℝ := fun i x => ∏ j : Fin 3, ffac i j (x j)
  have hterm_eq : ∀ (i : Fin 3) (x : R3), term i x = x i * ‖anisoCornerCgoWave ε k τ x‖ := by
    intro i x; rw [norm_anisoCornerCgoWave]
    have hexp : ∀ r s t : ℝ, Real.exp r * Real.exp s * Real.exp t =
        Real.exp (r + s + t) := fun r s t => by rw [← Real.exp_add, ← Real.exp_add]
    fin_cases i <;>
      simp only [term, ffac, b, Fin.prod_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · calc x 0 * Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)
          = x 0 * (Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)) := by ring
        _ = x 0 * Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
            rw [hexp, hβ0, hβ1]; congr 2; ring
    · calc Real.exp (-β₀ * x 0) * (x 1 * Real.exp (-β₁ * x 1)) * Real.exp (-β₁ * x 2)
          = x 1 * (Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)) := by ring
        _ = x 1 * Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
            rw [hexp, hβ0, hβ1]; congr 2; ring
    · calc Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * (x 2 * Real.exp (-β₁ * x 2))
          = x 2 * (Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)) := by ring
        _ = x 2 * Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
            rw [hexp, hβ0, hβ1]; congr 2; ring
  have hterm_int : ∀ i : Fin 3, IntegrableOn (term i) octant3D volume := fun i =>
    integrableOn_octant3D_prod' (f := ffac i) fun j => by
      have hbj : 0 < b j := by fin_cases j <;> simpa [b]
      dsimp only [ffac]; split_ifs
      · exact integrableOn_Ioi_mul_exp_neg_mul hbj
      · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hsum_int : IntegrableOn (fun x : R3 => ∑ i : Fin 3, term i x) octant3D volume :=
    integrable_finsetSum _ fun i _ => hterm_int i
  refine hsum_int.mono'
    (continuous_norm.mul (contDiff_anisoCornerCgoWave ε k τ).continuous.norm).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_octant3D] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
  have hnorm_le : ‖x‖ ≤ x 0 + x 1 + x 2 := by
    have h0 := (hx 0).le; have h1 := (hx 1).le; have h2 := (hx 2).le
    have hsq : ‖x‖ ^ 2 ≤ (x 0 + x 1 + x 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith
    nlinarith [norm_nonneg x]
  rw [Fin.sum_univ_three, hterm_eq 0 x, hterm_eq 1 x, hterm_eq 2 x]
  nlinarith [norm_nonneg (anisoCornerCgoWave ε k τ x)]

/-- Linear-moment bound `∫_{octant3D} ‖x‖ · ‖anisoCornerCgoWave ε k τ‖ ≤ 27 / (ε³ τ⁴)`. -/
theorem integral_octant3D_norm_linear_aniso {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in octant3D, ‖x‖ * ‖anisoCornerCgoWave ε k τ x‖ ≤ 27 / (ε ^ 3 * τ ^ 4) := by
  obtain ⟨β₀, hβ0⟩ : ∃ x : ℝ, x = τ * anisoC ε := ⟨_, rfl⟩
  obtain ⟨β₁, hβ1⟩ : ∃ x : ℝ, x = τ * anisoC ε * ε := ⟨_, rfl⟩
  have hβ0p : 0 < β₀ := by rw [hβ0]; exact mul_pos hτ (anisoC_pos ε)
  have hβ1p : 0 < β₁ := by rw [hβ1]; exact mul_pos (mul_pos hτ (anisoC_pos ε)) hε
  let b : Fin 3 → ℝ := ![β₀, β₁, β₁]
  let ffac : Fin 3 → Fin 3 → ℝ → ℝ := fun i j t =>
    if j = i then t * Real.exp (-b j * t) else Real.exp (-b j * t)
  let term : Fin 3 → R3 → ℝ := fun i x => ∏ j : Fin 3, ffac i j (x j)
  have hterm_eq : ∀ (i : Fin 3) (x : R3), term i x = x i * ‖anisoCornerCgoWave ε k τ x‖ := by
    intro i x; rw [norm_anisoCornerCgoWave]
    have hexp : ∀ r s t : ℝ, Real.exp r * Real.exp s * Real.exp t =
        Real.exp (r + s + t) := fun r s t => by rw [← Real.exp_add, ← Real.exp_add]
    fin_cases i <;>
      simp only [term, ffac, b, Fin.prod_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, one_ne_zero, zero_ne_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · calc x 0 * Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)
          = x 0 * (Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)) := by ring
        _ = x 0 * Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
            rw [hexp, hβ0, hβ1]; congr 2; ring
    · calc Real.exp (-β₀ * x 0) * (x 1 * Real.exp (-β₁ * x 1)) * Real.exp (-β₁ * x 2)
          = x 1 * (Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)) := by ring
        _ = x 1 * Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
            rw [hexp, hβ0, hβ1]; congr 2; ring
    · calc Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * (x 2 * Real.exp (-β₁ * x 2))
          = x 2 * (Real.exp (-β₀ * x 0) * Real.exp (-β₁ * x 1) * Real.exp (-β₁ * x 2)) := by ring
        _ = x 2 * Real.exp (-(τ * anisoC ε) * (x 0 + ε * x 1 + ε * x 2)) := by
            rw [hexp, hβ0, hβ1]; congr 2; ring
  have hterm_int : ∀ i : Fin 3, IntegrableOn (term i) octant3D volume := fun i =>
    integrableOn_octant3D_prod' (f := ffac i) fun j => by
      have hbj : 0 < b j := by fin_cases j <;> simpa [b]
      dsimp only [ffac]; split_ifs
      · exact integrableOn_Ioi_mul_exp_neg_mul hbj
      · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hsum_int : IntegrableOn (fun x : R3 => ∑ i : Fin 3, term i x) octant3D volume :=
    integrable_finsetSum _ fun i _ => hterm_int i
  have hle : ∀ x ∈ octant3D, ‖x‖ * ‖anisoCornerCgoWave ε k τ x‖ ≤ ∑ i : Fin 3, term i x := by
    intro x hx
    have h0 := (hx 0).le; have h1 := (hx 1).le; have h2 := (hx 2).le
    have hnorm_le : ‖x‖ ≤ x 0 + x 1 + x 2 := by
      have hsq : ‖x‖ ^ 2 ≤ (x 0 + x 1 + x 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg x]
    rw [Fin.sum_univ_three, hterm_eq 0 x, hterm_eq 1 x, hterm_eq 2 x]
    nlinarith [norm_nonneg (anisoCornerCgoWave ε k τ x)]
  have hβ1_le : β₁ ≤ β₀ := by rw [hβ1, hβ0]; nlinarith
  have htv0 : ∫ x in octant3D, term 0 x ≤ 1 / (β₀ * β₁ ^ 3) := by
    dsimp only [term]; rw [integral_octant3D_prod_real]
    simp only [ffac, b, Fin.prod_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      integral_Ioi_mul_exp_neg_mul hβ0p, integral_Ioi_exp_neg_mul hβ1p]
    rw [show 1 / β₀ ^ 2 * (1 / β₁) * (1 / β₁) = 1 / (β₀ ^ 2 * β₁ ^ 2) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hβ0p (pow_pos hβ1p 2)])
  have htv1 : ∫ x in octant3D, term 1 x = 1 / (β₀ * β₁ ^ 3) := by
    dsimp only [term]; rw [integral_octant3D_prod_real]
    simp only [ffac, b, Fin.prod_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      integral_Ioi_mul_exp_neg_mul hβ1p, integral_Ioi_exp_neg_mul hβ0p,
      integral_Ioi_exp_neg_mul hβ1p]
    field_simp [hβ0p.ne', hβ1p.ne']
  have htv2 : ∫ x in octant3D, term 2 x = 1 / (β₀ * β₁ ^ 3) := by
    dsimp only [term]; rw [integral_octant3D_prod_real]
    simp only [ffac, b, Fin.prod_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      integral_Ioi_mul_exp_neg_mul hβ1p, integral_Ioi_exp_neg_mul hβ0p,
      integral_Ioi_exp_neg_mul hβ1p]
    field_simp [hβ0p.ne', hβ1p.ne']
  have hc_ge : 1 / Real.sqrt 3 ≤ anisoC ε := one_div_sqrt3_le_anisoC (by rwa [abs_of_pos hε])
  have hden_ge : ε ^ 3 * τ ^ 4 / 9 ≤ β₀ * β₁ ^ 3 := by
    rw [hβ0, hβ1, show (τ * anisoC ε) * (τ * anisoC ε * ε) ^ 3 =
        anisoC ε ^ 4 * (ε ^ 3 * τ ^ 4) by ring]
    have hc4 : 1 / 9 ≤ anisoC ε ^ 4 := by
      have h1 : (1 / Real.sqrt 3) ^ 4 ≤ anisoC ε ^ 4 := pow_le_pow_left₀ (by positivity) hc_ge 4
      have h2 : (1 / Real.sqrt 3) ^ 4 = 1 / 9 := by
        rw [div_pow, one_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      linarith
    nlinarith [mul_nonneg (pow_nonneg hε.le 3) (pow_nonneg hτ.le 4)]
  calc ∫ x in octant3D, ‖x‖ * ‖anisoCornerCgoWave ε k τ x‖
      ≤ ∫ x in octant3D, ∑ i : Fin 3, term i x :=
        setIntegral_mono_on (integrableOn_octant3D_norm_linear_aniso hε k hτ)
          hsum_int measurableSet_octant3D hle
    _ = ∑ i : Fin 3, ∫ x in octant3D, term i x := integral_finsetSum _ fun i _ => hterm_int i
    _ ≤ 3 / (β₀ * β₁ ^ 3) := by
        rw [Fin.sum_univ_three,
          show 3 / (β₀ * β₁ ^ 3) = 1 / (β₀ * β₁ ^ 3) + 1 / (β₀ * β₁ ^ 3) + 1 / (β₀ * β₁ ^ 3) by
            ring]
        linarith
    _ ≤ 3 / (ε ^ 3 * τ ^ 4 / 9) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    _ = 27 / (ε ^ 3 * τ ^ 4) := by field_simp [hε.ne', hτ.ne']; ring

/-- Exterior corner-cube tail bound `∫_{octant3D \ cornerCube δ} ‖w‖ ≤ 27 / (δ ε³ τ⁴)`. -/
theorem integral_octant3D_diff_cornerCube_norm_aniso_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∫ x in octant3D \ cornerCube δ, ‖anisoCornerCgoWave ε k τ x‖ ≤
      27 / (δ * ε ^ 3 * τ ^ 4) := by
  have hmeas_diff : MeasurableSet (octant3D \ cornerCube δ) :=
    measurableSet_octant3D.diff (measurableSet_cornerCube δ)
  have hsub : octant3D \ cornerCube δ ⊆ octant3D := Set.sdiff_subset
  have hlin_int : IntegrableOn (fun x : R3 => (1 / δ) * (‖x‖ * ‖anisoCornerCgoWave ε k τ x‖))
      (octant3D \ cornerCube δ) volume :=
    ((integrableOn_octant3D_norm_linear_aniso hε k hτ).mono_set hsub).const_mul (1 / δ)
  have hw_int := (integrableOn_octant3D_norm_aniso hε k hτ).mono_set hsub
  have hpt : ∀ x ∈ octant3D \ cornerCube δ,
      ‖anisoCornerCgoWave ε k τ x‖ ≤ (1 / δ) * (‖x‖ * ‖anisoCornerCgoWave ε k τ x‖) := by
    intro x hx
    have hnot : ¬ ∀ j : Fin 3, 0 < x j ∧ x j < δ := hx.2
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hnorm : δ ≤ ‖x‖ :=
      calc δ ≤ x j := hj (hx.1 j)
        _ ≤ |x j| := le_abs_self _
        _ = ‖x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have h1 : 1 ≤ (1 / δ) * ‖x‖ := by rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
    nlinarith [norm_nonneg (anisoCornerCgoWave ε k τ x)]
  calc ∫ x in octant3D \ cornerCube δ, ‖anisoCornerCgoWave ε k τ x‖
      ≤ ∫ x in octant3D \ cornerCube δ, (1 / δ) * (‖x‖ * ‖anisoCornerCgoWave ε k τ x‖) :=
        setIntegral_mono_on hw_int hlin_int hmeas_diff hpt
    _ = (1 / δ) * ∫ x in octant3D \ cornerCube δ, ‖x‖ * ‖anisoCornerCgoWave ε k τ x‖ :=
        integral_const_mul _ _
    _ ≤ (1 / δ) * ∫ x in octant3D, ‖x‖ * ‖anisoCornerCgoWave ε k τ x‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_octant3D_norm_linear_aniso hε k hτ)
            (ae_of_all _ fun x => mul_nonneg (norm_nonneg x) (norm_nonneg _))
            (Eventually.of_forall hsub)) (by positivity)
    _ ≤ (1 / δ) * (27 / (ε ^ 3 * τ ^ 4)) :=
        mul_le_mul_of_nonneg_left (integral_octant3D_norm_linear_aniso hε hε1 k hτ) (by positivity)
    _ = 27 / (δ * ε ^ 3 * τ ^ 4) := by ring

/-- Pointwise exponential decay on a separated half-slab `{z | d ≤ z₀, -2 R ≤ z₁, -2 R ≤ z₂}`:
for `ε = min 1 (d / (8 R))`, `‖anisoCornerCgoWave ε k τ z‖ ≤ 3456 / (d⁴ τ⁴)`. -/
theorem norm_anisoCornerCgoWave_le_on_sep {R d k τ : ℝ} (hR : 0 < R) (hd : 0 < d) (hτ : 0 < τ)
    {z : R3} (hz0 : d ≤ z 0) (hz1 : -2 * R ≤ z 1) (hz2 : -2 * R ≤ z 2) :
    ‖anisoCornerCgoWave (min 1 (d / (8 * R))) k τ z‖ ≤ 3456 / (d ^ 4 * τ ^ 4) := by
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = min 1 (d / (8 * R)) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hεdef]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hεR : ε ≤ d / (8 * R) := by rw [hεdef]; exact min_le_right _ _
  have hcomb : d / 2 ≤ z 0 + ε * z 1 + ε * z 2 := by
    have h1 : -2 * R * ε ≤ ε * z 1 := by nlinarith
    have h2 : -2 * R * ε ≤ ε * z 2 := by nlinarith
    have h3 : 4 * R * ε ≤ d / 2 := by
      have := mul_le_mul_of_nonneg_left hεR (by positivity : 0 ≤ 4 * R)
      have heq : 4 * R * (d / (8 * R)) = d / 2 := by field_simp [hR.ne']; ring
      linarith
    linarith
  have hc_ge : 1 / Real.sqrt 3 ≤ anisoC ε := one_div_sqrt3_le_anisoC (by rwa [abs_of_pos hε_pos])
  have hy_ge : d * τ / (2 * Real.sqrt 3) ≤ τ * anisoC ε * (z 0 + ε * z 1 + ε * z 2) := by
    have h1 : d / (2 * Real.sqrt 3) ≤ anisoC ε * (z 0 + ε * z 1 + ε * z 2) := by
      calc d / (2 * Real.sqrt 3) = (1 / Real.sqrt 3) * (d / 2) := by ring
        _ ≤ anisoC ε * (z 0 + ε * z 1 + ε * z 2) :=
            mul_le_mul hc_ge hcomb (by positivity) (anisoC_pos ε).le
    rw [show d * τ / (2 * Real.sqrt 3) = τ * (d / (2 * Real.sqrt 3)) by ring,
      show τ * anisoC ε * (z 0 + ε * z 1 + ε * z 2) =
        τ * (anisoC ε * (z 0 + ε * z 1 + ε * z 2)) by ring]
    exact mul_le_mul_of_nonneg_left h1 hτ.le
  rw [← hεdef, norm_anisoCornerCgoWave]
  have hy_pos : 0 < d * τ / (2 * Real.sqrt 3) := by positivity
  have hpow : (d * τ / (2 * Real.sqrt 3)) ^ 4 / 24 ≤ Real.exp (d * τ / (2 * Real.sqrt 3)) := by
    have h := Real.pow_div_factorial_le_exp (d * τ / (2 * Real.sqrt 3)) hy_pos.le 4
    norm_num [Nat.factorial] at h; exact h
  have h2s3 : (2 * Real.sqrt 3) ^ 4 = 144 := by
    rw [mul_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  calc Real.exp (-(τ * anisoC ε) * (z 0 + ε * z 1 + ε * z 2))
      ≤ Real.exp (-(d * τ / (2 * Real.sqrt 3))) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp (d * τ / (2 * Real.sqrt 3)) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / ((d * τ / (2 * Real.sqrt 3)) ^ 4 / 24) :=
        one_div_le_one_div_of_le (by positivity) hpow
    _ = 3456 / (d ^ 4 * τ ^ 4) := by
        rw [div_pow, h2s3]; field_simp [hd.ne', hτ.ne']; norm_num

end AnisoCornerCGO3D

/-! ## Section 2: Extreme-corner isolation for 3D cuboids and 2D rectangles -/

section CuboidIsolation3D

/-- Axis-aligned open 3D cuboid `∏ j, (lo j, hi j)`. -/
structure Cuboid3D where
  /-- Lower coordinate bounds. -/
  lo : Fin 3 → ℝ
  /-- Upper coordinate bounds. -/
  hi : Fin 3 → ℝ
  /-- Strict positivity of every side length. -/
  lt : ∀ j : Fin 3, lo j < hi j

/-- Open set occupied by a `Cuboid3D`. -/
def cuboidSet (D : Cuboid3D) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, D.lo j < x j ∧ x j < D.hi j}

theorem measurableSet_cuboidSet (D : Cuboid3D) : MeasurableSet (cuboidSet D) := by
  have heq : cuboidSet D = ⋂ j : Fin 3, {x : R3 | D.lo j < x j} ∩ {x : R3 | x j < D.hi j} := by
    ext x; simp [cuboidSet]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  exact (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).measurableSet.inter
    (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const).measurableSet

/-- Minimum side length of a `Cuboid3D`. -/
def cuboidMinSide (D : Cuboid3D) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => D.hi j - D.lo j)

theorem cuboidMinSide_pos (D : Cuboid3D) : 0 < cuboidMinSide D := by
  unfold cuboidMinSide
  exact (Finset.lt_inf'_iff _).mpr fun j _ => sub_pos.mpr (D.lt j)

/-- Exact `ℓ^∞` face-offset metric between two 3D cuboids. -/
def cuboidDist (D₁ D₂ : Cuboid3D) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => max |D₁.lo j - D₂.lo j| |D₁.hi j - D₂.hi j|)

theorem cuboidDist_nonneg (D₁ D₂ : Cuboid3D) : 0 ≤ cuboidDist D₁ D₂ := by
  unfold cuboidDist
  exact le_trans (le_trans (abs_nonneg _) (le_max_left _ _))
    (Finset.le_sup' (f := fun j => max |D₁.lo j - D₂.lo j| |D₁.hi j - D₂.hi j|)
      (Finset.mem_univ 0))

theorem cuboidDist_symm (D₁ D₂ : Cuboid3D) : cuboidDist D₁ D₂ = cuboidDist D₂ D₁ := by
  unfold cuboidDist
  refine Finset.sup'_congr _ rfl fun j _ => ?_
  rw [abs_sub_comm (D₁.lo j), abs_sub_comm (D₁.hi j)]

theorem cuboidDist_eq_zero_iff (D₁ D₂ : Cuboid3D) : cuboidDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  constructor
  · intro h0
    have hlo : D₁.lo = D₂.lo := funext fun j => by
      have hj : max |D₁.lo j - D₂.lo j| |D₁.hi j - D₂.hi j| ≤ 0 := by
        rw [← h0]; unfold cuboidDist
        exact Finset.le_sup' (f := fun i => max |D₁.lo i - D₂.lo i| |D₁.hi i - D₂.hi i|)
          (Finset.mem_univ j)
      have := abs_nonpos_iff.mp (le_trans (le_max_left _ _) hj); linarith
    have hhi : D₁.hi = D₂.hi := funext fun j => by
      have hj : max |D₁.lo j - D₂.lo j| |D₁.hi j - D₂.hi j| ≤ 0 := by
        rw [← h0]; unfold cuboidDist
        exact Finset.le_sup' (f := fun i => max |D₁.lo i - D₂.lo i| |D₁.hi i - D₂.hi i|)
          (Finset.mem_univ j)
      have := abs_nonpos_iff.mp (le_trans (le_max_right _ _) hj); linarith
    cases D₁; cases D₂; congr
  · rintro rfl
    refine le_antisymm ?_ (cuboidDist_nonneg D₁ D₁)
    unfold cuboidDist
    exact (Finset.sup'_le_iff _ _).mpr fun j _ => by simp

/-- Signed coordinate-permutation linear isometry `(U y) i = s (σ⁻¹ i) * y (σ⁻¹ i)`. -/
def permSignIso (σ : Equiv.Perm (Fin 3)) (s : ℝ) (hs : s = 1 ∨ s = -1) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun y := WithLp.toLp 2 (fun i => s * y (σ.symm i))
  invFun x := WithLp.toLp 2 (fun k => s * x (σ k))
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv y := by ext k; rcases hs with rfl | rfl <;> simp
  right_inv x := by ext i; rcases hs with rfl | rfl <;> simp
  norm_map' y := by
    have hsq : ‖(WithLp.toLp 2 (fun i => s * y (σ.symm i)) : R3)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hss : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      calc ∑ i : Fin 3, ‖s * y (σ.symm i)‖ ^ 2
          = ∑ i : Fin 3, ‖y (σ.symm i)‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
              rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, hss, one_mul]
        _ = ∑ k : Fin 3, ‖y k‖ ^ 2 := Equiv.sum_comp σ.symm (fun k => ‖y k‖ ^ 2)
    change ‖(WithLp.toLp 2 (fun i => s * y (σ.symm i)) : R3)‖ = ‖y‖
    have hrt := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hrt

theorem permSignIso_symm_apply (σ : Equiv.Perm (Fin 3)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (x : R3) (k : Fin 3) : (permSignIso σ s hs).symm x k = s * x (σ k) := rfl

private theorem cuboid_mem_closedBall_coord {D : Cuboid3D} {R : ℝ}
    (hsub : cuboidSet D ⊆ Metric.closedBall (0 : R3) R) (j : Fin 3) :
    |D.lo j| ≤ R ∧ |D.hi j| ≤ R := by
  have hmid : ∀ t : ℝ, D.lo j < t → t < D.hi j → |t| ≤ R := fun t ht0 ht1 => by
    let p : R3 := WithLp.toLp 2 (fun i => if i = j then t else (D.lo i + D.hi i) / 2)
    have hp : p ∈ cuboidSet D := fun i => by
      by_cases hij : i = j
      · subst hij; simpa [p] using ⟨ht0, ht1⟩
      · simp only [p, hij, ↓reduceIte]; constructor <;> linarith [D.lt i]
    have hb : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hp
    calc |t| = ‖p j‖ := by simp [p, Real.norm_eq_abs]
      _ ≤ ‖p‖ := PiLp.norm_apply_le p j
      _ ≤ R := hb
  constructor
  · have htend : Tendsto (fun n : ℕ => |D.lo j + (D.hi j - D.lo j) / (n + 2 : ℕ)|) atTop
        (𝓝 |D.lo j|) := by
      have h0 : Tendsto (fun n : ℕ => (D.hi j - D.lo j) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa using (tendsto_const_nhds.add h0).abs
    exact le_of_tendsto htend (Eventually.of_forall fun n => hmid _
      (by have : 0 < (D.hi j - D.lo j) / ((n + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr (D.lt j))
            (by positivity); linarith)
      (by have : (D.hi j - D.lo j) / ((n + 2 : ℕ) : ℝ) < D.hi j - D.lo j :=
            div_lt_self (sub_pos.mpr (D.lt j)) (by exact_mod_cast (by omega : 1 < n + 2))
          linarith))
  · have htend : Tendsto (fun n : ℕ => |D.hi j - (D.hi j - D.lo j) / (n + 2 : ℕ)|) atTop
        (𝓝 |D.hi j|) := by
      have h0 : Tendsto (fun n : ℕ => (D.hi j - D.lo j) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa using (tendsto_const_nhds.sub h0).abs
    exact le_of_tendsto htend (Eventually.of_forall fun n => hmid _
      (by have : (D.hi j - D.lo j) / ((n + 2 : ℕ) : ℝ) < D.hi j - D.lo j :=
            div_lt_self (sub_pos.mpr (D.lt j)) (by exact_mod_cast (by omega : 1 < n + 2)); linarith)
      (by have : 0 < (D.hi j - D.lo j) / ((n + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr (D.lt j))
            (by positivity); linarith))

/-- **Exact 3D cuboid extreme-corner isolation:** for any two distinct cuboids
`D₁ ≠ D₂` inside `closedBall 0 R`, after possibly swapping `(D₁, D₂)` there exist a vertex
`x₀` (`‖x₀‖ ≤ √3 R`) and a signed permutation isometry `U : R3 ≃ₗᵢ[ℝ] R3` isolating an
open corner cube of side `min (cuboidDist D₁ D₂) (cuboidMinSide E₁)` inside `E₁` and pushing
all of `E₂` into `{z | d ≤ z₀, -2 R ≤ z₁, -2 R ≤ z₂}`. -/
theorem cuboid_isolation_3D {D₁ D₂ : Cuboid3D} {R : ℝ} (hR : 0 < R)
    (h1 : cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R)
    (h2 : cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R)
    (_hd : 0 < cuboidDist D₁ D₂) :
    ∃ (E₁ E₂ : Cuboid3D) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧
      ‖x₀‖ ≤ Real.sqrt 3 * R ∧
      cuboidSet E₁ ⊆ shiftedOctant3D x₀ U ∧
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide E₁)) ⊆ cuboidSet E₁ ∧
      (∀ x ∈ cuboidSet E₂,
        cuboidDist D₁ D₂ ≤ (U.symm (x - x₀)) 0 ∧
        -2 * R ≤ (U.symm (x - x₀)) 1 ∧
        -2 * R ≤ (U.symm (x - x₀)) 2) := by
  obtain ⟨j₀, _, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin 3 => max |D₁.lo j - D₂.lo j| |D₁.hi j - D₂.hi j|)
  have hd_eq : cuboidDist D₁ D₂ = max |D₁.lo j₀ - D₂.lo j₀| |D₁.hi j₀ - D₂.hi j₀| := hj0
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j₀
  have hσ0 : σ 0 = j₀ := Equiv.swap_apply_left 0 j₀
  have hhelper_norm : ∀ (v : Fin 3 → ℝ), (∀ j, |v j| ≤ R) →
      ‖(WithLp.toLp 2 v : R3)‖ ≤ Real.sqrt 3 * R := fun v hv => by
    have hsq : ‖(WithLp.toLp 2 v : R3)‖ ^ 2 ≤ (Real.sqrt 3 * R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2
      have h0 : v 0 ^ 2 ≤ R ^ 2 := by
        have := abs_le.mp hv0; nlinarith
      have h1 : v 1 ^ 2 ≤ R ^ 2 := by
        have := abs_le.mp hv1; nlinarith
      have h2 : v 2 ^ 2 ≤ R ^ 2 := by
        have := abs_le.mp hv2; nlinarith
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hlo_case : ∀ (E₁ E₂ : Cuboid3D),
      ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) →
      cuboidSet E₁ ⊆ Metric.closedBall (0 : R3) R →
      cuboidSet E₂ ⊆ Metric.closedBall (0 : R3) R →
      E₂.lo j₀ - E₁.lo j₀ = cuboidDist D₁ D₂ →
      ∃ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        ‖x₀‖ ≤ Real.sqrt 3 * R ∧
        cuboidSet E₁ ⊆ shiftedOctant3D x₀ U ∧
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide E₁)) ⊆ cuboidSet E₁ ∧
        (∀ x ∈ cuboidSet E₂,
          cuboidDist D₁ D₂ ≤ (U.symm (x - x₀)) 0 ∧
          -2 * R ≤ (U.symm (x - x₀)) 1 ∧ -2 * R ≤ (U.symm (x - x₀)) 2) := by
    intro E₁ E₂ _ hE1 hE2 hgap
    refine ⟨WithLp.toLp 2 E₁.lo, permSignIso σ 1 (Or.inl rfl),
      hhelper_norm E₁.lo (fun j => (cuboid_mem_closedBall_coord hE1 j).1), ?_, ?_, ?_⟩
    · intro x hx k; simp [permSignIso_symm_apply]; linarith [(hx (σ k)).1]
    · intro x hx j
      have hmin : min (cuboidDist D₁ D₂) (cuboidMinSide E₁) ≤ E₁.hi j - E₁.lo j :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
      have hk := hx (σ.symm j)
      change 0 < (permSignIso σ 1 (Or.inl rfl)).symm (x - WithLp.toLp 2 E₁.lo) (σ.symm j) ∧
        (permSignIso σ 1 (Or.inl rfl)).symm (x - WithLp.toLp 2 E₁.lo) (σ.symm j) <
          min (cuboidDist D₁ D₂) (cuboidMinSide E₁) at hk
      rw [permSignIso_symm_apply] at hk
      simp only [one_mul, Equiv.apply_symm_apply, PiLp.sub_apply] at hk
      constructor <;> linarith [hk.1, hk.2]
    · intro x hx
      refine ⟨?_, ?_, ?_⟩
      · simp [permSignIso_symm_apply, hσ0]; linarith [(hx j₀).1, hgap]
      · simp [permSignIso_symm_apply]
        linarith [(abs_le.mp (cuboid_mem_closedBall_coord hE1 (σ 1)).1).2,
          (abs_le.mp (cuboid_mem_closedBall_coord hE2 (σ 1)).1).1, (hx (σ 1)).1]
      · simp [permSignIso_symm_apply]
        linarith [(abs_le.mp (cuboid_mem_closedBall_coord hE1 (σ 2)).1).2,
          (abs_le.mp (cuboid_mem_closedBall_coord hE2 (σ 2)).1).1, (hx (σ 2)).1]
  have hhi_case : ∀ (E₁ E₂ : Cuboid3D),
      ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) →
      cuboidSet E₁ ⊆ Metric.closedBall (0 : R3) R →
      cuboidSet E₂ ⊆ Metric.closedBall (0 : R3) R →
      E₁.hi j₀ - E₂.hi j₀ = cuboidDist D₁ D₂ →
      ∃ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        ‖x₀‖ ≤ Real.sqrt 3 * R ∧
        cuboidSet E₁ ⊆ shiftedOctant3D x₀ U ∧
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide E₁)) ⊆ cuboidSet E₁ ∧
        (∀ x ∈ cuboidSet E₂,
          cuboidDist D₁ D₂ ≤ (U.symm (x - x₀)) 0 ∧
          -2 * R ≤ (U.symm (x - x₀)) 1 ∧ -2 * R ≤ (U.symm (x - x₀)) 2) := by
    intro E₁ E₂ _ hE1 hE2 hgap
    refine ⟨WithLp.toLp 2 E₁.hi, permSignIso σ (-1) (Or.inr rfl),
      hhelper_norm E₁.hi (fun j => (cuboid_mem_closedBall_coord hE1 j).2), ?_, ?_, ?_⟩
    · intro x hx k; simp [permSignIso_symm_apply]; linarith [(hx (σ k)).2]
    · intro x hx j
      have hmin : min (cuboidDist D₁ D₂) (cuboidMinSide E₁) ≤ E₁.hi j - E₁.lo j :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
      have hk := hx (σ.symm j)
      change 0 < (permSignIso σ (-1) (Or.inr rfl)).symm (x - WithLp.toLp 2 E₁.hi) (σ.symm j) ∧
        (permSignIso σ (-1) (Or.inr rfl)).symm (x - WithLp.toLp 2 E₁.hi) (σ.symm j) <
          min (cuboidDist D₁ D₂) (cuboidMinSide E₁) at hk
      rw [permSignIso_symm_apply] at hk
      simp only [neg_one_mul, Equiv.apply_symm_apply, PiLp.sub_apply] at hk
      constructor <;> linarith [hk.1, hk.2]
    · intro x hx
      refine ⟨?_, ?_, ?_⟩
      · simp [permSignIso_symm_apply, hσ0]; linarith [(hx j₀).2, hgap]
      · simp [permSignIso_symm_apply]
        linarith [(abs_le.mp (cuboid_mem_closedBall_coord hE1 (σ 1)).2).1,
          (abs_le.mp (cuboid_mem_closedBall_coord hE2 (σ 1)).2).2, (hx (σ 1)).2]
      · simp [permSignIso_symm_apply]
        linarith [(abs_le.mp (cuboid_mem_closedBall_coord hE1 (σ 2)).2).1,
          (abs_le.mp (cuboid_mem_closedBall_coord hE2 (σ 2)).2).2, (hx (σ 2)).2]
  rcases le_max_iff.mp hd_eq.le with hlo | hhi
  · have heq : |D₁.lo j₀ - D₂.lo j₀| = cuboidDist D₁ D₂ :=
      le_antisymm (hd_eq.symm ▸ le_max_left _ _) hlo
    rcases le_or_gt (D₁.lo j₀) (D₂.lo j₀) with hle | hlt
    · obtain ⟨x₀, U, hr⟩ := hlo_case D₁ D₂ (Or.inl ⟨rfl, rfl⟩) h1 h2
        (by rw [← heq, abs_of_nonpos (by linarith)]; ring)
      exact ⟨D₁, D₂, x₀, U, Or.inl ⟨rfl, rfl⟩, hr⟩
    · obtain ⟨x₀, U, hr⟩ := hlo_case D₂ D₁ (Or.inr ⟨rfl, rfl⟩) h2 h1
        (by rw [← heq, abs_of_pos (by linarith)])
      exact ⟨D₂, D₁, x₀, U, Or.inr ⟨rfl, rfl⟩, hr⟩
  · have heq : |D₁.hi j₀ - D₂.hi j₀| = cuboidDist D₁ D₂ :=
      le_antisymm (hd_eq.symm ▸ le_max_right _ _) hhi
    rcases le_or_gt (D₂.hi j₀) (D₁.hi j₀) with hle | hlt
    · obtain ⟨x₀, U, hr⟩ := hhi_case D₁ D₂ (Or.inl ⟨rfl, rfl⟩) h1 h2
        (by rw [← heq, abs_of_nonneg (by linarith)])
      exact ⟨D₁, D₂, x₀, U, Or.inl ⟨rfl, rfl⟩, hr⟩
    · obtain ⟨x₀, U, hr⟩ := hhi_case D₂ D₁ (Or.inr ⟨rfl, rfl⟩) h2 h1
        (by rw [← heq, abs_of_neg (by linarith)]; ring)
      exact ⟨D₂, D₁, x₀, U, Or.inr ⟨rfl, rfl⟩, hr⟩

/-- Axis-aligned open 2D rectangle `∏ j, (lo j, hi j)`. -/
structure Rect2D where
  /-- Lower coordinate bounds. -/
  lo : Fin 2 → ℝ
  /-- Upper coordinate bounds. -/
  hi : Fin 2 → ℝ
  /-- Strict positivity of every side length. -/
  lt : ∀ j : Fin 2, lo j < hi j

/-- Open set occupied by a `Rect2D`. -/
def rectSet (D : Rect2D) : Set R2 :=
  {x : R2 | ∀ j : Fin 2, D.lo j < x j ∧ x j < D.hi j}

/-- Exact `ℓ^∞` face-offset metric between two 2D rectangles. -/
def rectDist (D₁ D₂ : Rect2D) : ℝ :=
  max (max |D₁.lo 0 - D₂.lo 0| |D₁.hi 0 - D₂.hi 0|)
      (max |D₁.lo 1 - D₂.lo 1| |D₁.hi 1 - D₂.hi 1|)

theorem rectDist_eq_zero_iff (D₁ D₂ : Rect2D) : rectDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  constructor
  · intro h0
    have h0' : max |D₁.lo 0 - D₂.lo 0| |D₁.hi 0 - D₂.hi 0| ≤ 0 :=
      le_trans (le_max_left _ _) h0.le
    have h1' : max |D₁.lo 1 - D₂.lo 1| |D₁.hi 1 - D₂.hi 1| ≤ 0 :=
      le_trans (le_max_right _ _) h0.le
    have hlo : D₁.lo = D₂.lo := funext fun j => by
      fin_cases j
      · change D₁.lo 0 = D₂.lo 0; linarith [abs_nonpos_iff.mp (le_trans (le_max_left _ _) h0')]
      · change D₁.lo 1 = D₂.lo 1; linarith [abs_nonpos_iff.mp (le_trans (le_max_left _ _) h1')]
    have hhi : D₁.hi = D₂.hi := funext fun j => by
      fin_cases j
      · change D₁.hi 0 = D₂.hi 0; linarith [abs_nonpos_iff.mp (le_trans (le_max_right _ _) h0')]
      · change D₁.hi 1 = D₂.hi 1; linarith [abs_nonpos_iff.mp (le_trans (le_max_right _ _) h1')]
    cases D₁; cases D₂; congr
  · rintro rfl; simp [rectDist]

/-- **2D rectangle extreme-corner isolation:** whenever `rectDist D₁ D₂ > 0`, there exists a
strictly separated face witness (up to swap) with an isolated corner point lying outside the
other rectangle at distance `≥ rectDist D₁ D₂`. -/
theorem rect_isolation_2D {D₁ D₂ : Rect2D} (_hd : 0 < rectDist D₁ D₂) :
    ∃ (E₁ E₂ : Rect2D) (j : Fin 2),
      ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧
      (rectDist D₁ D₂ ≤ E₂.lo j - E₁.lo j ∨ rectDist D₁ D₂ ≤ E₁.hi j - E₂.hi j) := by
  have hm : rectDist D₁ D₂ = |D₁.lo 0 - D₂.lo 0| ∨ rectDist D₁ D₂ = |D₁.hi 0 - D₂.hi 0| ∨
      rectDist D₁ D₂ = |D₁.lo 1 - D₂.lo 1| ∨ rectDist D₁ D₂ = |D₁.hi 1 - D₂.hi 1| := by
    unfold rectDist
    rcases max_choice (max |D₁.lo 0 - D₂.lo 0| |D₁.hi 0 - D₂.hi 0|)
        (max |D₁.lo 1 - D₂.lo 1| |D₁.hi 1 - D₂.hi 1|) with h | h
    · rw [h]; rcases max_choice |D₁.lo 0 - D₂.lo 0| |D₁.hi 0 - D₂.hi 0| with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rw [h]; rcases max_choice |D₁.lo 1 - D₂.lo 1| |D₁.hi 1 - D₂.hi 1| with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
  rcases hm with h | h | h | h
  · rcases le_or_gt (D₁.lo 0) (D₂.lo 0) with hle | hlt
    · exact ⟨D₁, D₂, 0, Or.inl ⟨rfl, rfl⟩,
        Or.inl (by rw [h, abs_of_nonpos (by linarith)]; linarith)⟩
    · exact ⟨D₂, D₁, 0, Or.inr ⟨rfl, rfl⟩, Or.inl (by rw [h, abs_of_pos (by linarith)])⟩
  · rcases le_or_gt (D₂.hi 0) (D₁.hi 0) with hle | hlt
    · exact ⟨D₁, D₂, 0, Or.inl ⟨rfl, rfl⟩, Or.inr (by rw [h, abs_of_nonneg (by linarith)])⟩
    · exact ⟨D₂, D₁, 0, Or.inr ⟨rfl, rfl⟩, Or.inr (by rw [h, abs_of_neg (by linarith)]; linarith)⟩
  · rcases le_or_gt (D₁.lo 1) (D₂.lo 1) with hle | hlt
    · exact ⟨D₁, D₂, 1, Or.inl ⟨rfl, rfl⟩,
        Or.inl (by rw [h, abs_of_nonpos (by linarith)]; linarith)⟩
    · exact ⟨D₂, D₁, 1, Or.inr ⟨rfl, rfl⟩, Or.inl (by rw [h, abs_of_pos (by linarith)])⟩
  · rcases le_or_gt (D₂.hi 1) (D₁.hi 1) with hle | hlt
    · exact ⟨D₁, D₂, 1, Or.inl ⟨rfl, rfl⟩, Or.inr (by rw [h, abs_of_nonneg (by linarith)])⟩
    · exact ⟨D₂, D₁, 1, Or.inr ⟨rfl, rfl⟩, Or.inr (by rw [h, abs_of_neg (by linarith)]; linarith)⟩

end CuboidIsolation3D

/-! ## Section 3: Explicit single-far-field shape stability and uniqueness (3D) -/

section SingleFarFieldShapeStability3D

/-- Explicit `O(d⁻⁴)` CGO threshold separating two distinct cuboids inside `closedBall 0 R`. -/
def twoCuboidTau0 (k R d h_min c₀ L_lip M₁ M₂ : ℝ) : ℝ :=
  let ε := min 1 (d / (8 * R))
  let δ := min d h_min
  max (max |k| 1)
    (3 * (27 * (L_lip + (M₁ + c₀) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4) / c₀)

/-- Uniform explicit coefficient `K_tau ≥ 1` with `twoCuboidTau0 ≤ K_tau / d⁴` for `d ≤ 2 R`. -/
def twoCuboidKTau (k R h_min c₀ L_lip M₁ M₂ : ℝ) : ℝ :=
  max (max |k| 1 * (2 * R) ^ 4)
    (3 * (27 * (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 +
      3456 * M₂ * (8 * R ^ 3)) / c₀)

theorem twoCuboidTau0_ge_one (k R d h_min c₀ L_lip M₁ M₂ : ℝ) :
    1 ≤ twoCuboidTau0 k R d h_min c₀ L_lip M₁ M₂ :=
  le_trans (le_max_right |k| 1) (le_max_left _ _)

theorem twoCuboidTau0_le_KTau_div {k R d h_min c₀ L_lip M₁ M₂ : ℝ}
    (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ 2 * R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂) :
    twoCuboidTau0 k R d h_min c₀ L_lip M₁ M₂ ≤
      twoCuboidKTau k R h_min c₀ L_lip M₁ M₂ / d ^ 4 := by
  unfold twoCuboidTau0 twoCuboidKTau
  dsimp only
  refine max_le ?_ ?_
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdR 4) (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    have hε_ge : d / (8 * R) ≤ min 1 (d / (8 * R)) :=
      le_min (by rw [div_le_one (by positivity)]; linarith) le_rfl
    have hε_inv : 1 / (min 1 (d / (8 * R))) ^ 3 ≤ (8 * R) ^ 3 / d ^ 3 := by
      have h1 : (d / (8 * R)) ^ 3 ≤ (min 1 (d / (8 * R))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hε_ge 3
      refine (one_div_le_one_div_of_le (by positivity) h1).trans_eq ?_
      rw [div_pow, one_div_div]
    have hδ_inv : 1 / min d h_min ≤ (1 + 2 * R / h_min) / d := by
      rcases le_total d h_min with hle | hle
      · rw [min_eq_left hle]
        exact div_le_div_of_nonneg_right (by linarith [div_nonneg (by linarith : 0 ≤ 2 * R) hh.le])
          hd.le
      · rw [min_eq_right hle, div_le_div_iff₀ hh hd]
        have : (1 + 2 * R / h_min) * h_min = h_min + 2 * R := by field_simp [hh.ne']
        nlinarith
    have hterm1 : (L_lip + (M₁ + c₀) / min d h_min) / min 1 (d / (8 * R)) ^ 3 ≤
        (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 / d ^ 4 := by
      have hA : L_lip + (M₁ + c₀) / min d h_min ≤
          (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) / d := by
        have hLbd : L_lip ≤ L_lip * (2 * R) / d := by
          rw [le_div_iff₀ hd]; exact mul_le_mul_of_nonneg_left hdR hLl
        have hMbd : (M₁ + c₀) / min d h_min ≤ (M₁ + c₀) * (1 + 2 * R / h_min) / d := by
          rw [div_eq_mul_one_div]
          calc (M₁ + c₀) * (1 / min d h_min)
              ≤ (M₁ + c₀) * ((1 + 2 * R / h_min) / d) :=
                mul_le_mul_of_nonneg_left hδ_inv (by positivity)
            _ = (M₁ + c₀) * (1 + 2 * R / h_min) / d := by ring
        have hcomb : L_lip * (2 * R) / d + (M₁ + c₀) * (1 + 2 * R / h_min) / d =
            (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) / d := by ring
        linarith
      calc (L_lip + (M₁ + c₀) / min d h_min) / min 1 (d / (8 * R)) ^ 3
          = (L_lip + (M₁ + c₀) / min d h_min) * (1 / min 1 (d / (8 * R)) ^ 3) := by ring
        _ ≤ ((L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) / d) * ((8 * R) ^ 3 / d ^ 3) :=
            mul_le_mul hA hε_inv (by positivity) (by positivity)
        _ = (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 / d ^ 4 := by ring
    have hrhs_eq : 3 * (27 * (L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 +
          3456 * M₂ * (8 * R ^ 3)) / c₀ / d ^ 4 =
        3 * (27 * ((L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 / d ^ 4) +
          3456 * M₂ * (8 * R ^ 3) / d ^ 4) / c₀ := by ring
    rw [hrhs_eq]
    have hmul : 27 * (L_lip + (M₁ + c₀) / min d h_min) / min 1 (d / (8 * R)) ^ 3 ≤
        27 * ((L_lip * (2 * R) + (M₁ + c₀) * (1 + 2 * R / h_min)) * (8 * R) ^ 3 / d ^ 4) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 27)
    exact div_le_div_of_nonneg_right (by linarith) hc₀.le

private theorem cuboidSet_volume_le {D : Cuboid3D} {R : ℝ} (hR : 0 < R)
    (hsub : cuboidSet D ⊆ Metric.closedBall (0 : R3) R) :
    volume.real (cuboidSet D) ≤ 8 * R ^ 3 := by
  let big : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Icc (-R) R
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hsub' : cuboidSet D ⊆ (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big := fun x hx => by
    refine ⟨x.ofLp, fun j _ => ?_, rfl⟩
    have hb : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
    exact abs_le.mp (calc |x j| = ‖x j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x j
      _ ≤ R := hb)
  have hvol_big : volume big = ENNReal.ofReal (8 * R ^ 3) := by
    rw [show big = Set.univ.pi fun _ : Fin 3 => Set.Icc (-R) R from rfl, volume_pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_three, sub_neg_eq_add]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1; ring
  have hmeas_im : MeasurableSet ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big) := by
    have : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' big := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hx; exact ⟨x.ofLp, hx, rfl⟩
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  have hpre_im : (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ⁻¹'
      ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big) = big := by
    ext c; simp
  have hle : volume (cuboidSet D) ≤ ENNReal.ofReal (8 * R ^ 3) := by
    calc volume (cuboidSet D)
        ≤ volume ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) '' big) := measure_mono hsub'
      _ = volume big := by rw [← hmp.measure_preimage hmeas_im.nullMeasurableSet, hpre_im]
      _ = ENNReal.ofReal (8 * R ^ 3) := hvol_big
  rw [Measure.real]
  calc (volume (cuboidSet D)).toReal
      ≤ (ENNReal.ofReal (8 * R ^ 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 8 * R ^ 3 := ENNReal.toReal_ofReal (by positivity)

/-- **Two-cuboid anisotropic corner-difference CGO lower bound:**
`c₀ / (3 τ³) ≤ ‖∫_{D₁} f₁ w - ∫_{D₂} f₂ w‖` for every `τ ≥ twoCuboidTau0`. -/
theorem norm_integral_twoCuboid_diff_ge {E₁ E₂ : Cuboid3D} {R d k τ c₀ L_lip M₁ M₂ : ℝ}
    {q₀ : ℂ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3} {f₁ f₂ : R3 → ℂ}
    (hR : 0 < R) (hd : 0 < d) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (_hE1R : cuboidSet E₁ ⊆ Metric.closedBall (0 : R3) R)
    (hE2R : cuboidSet E₂ ⊆ Metric.closedBall (0 : R3) R)
    (hE1O : cuboidSet E₁ ⊆ shiftedOctant3D x₀ U)
    (hE1C : shiftedCornerCube x₀ U (min d (cuboidMinSide E₁)) ⊆ cuboidSet E₁)
    (hE2S : ∀ x ∈ cuboidSet E₂,
      d ≤ (U.symm (x - x₀)) 0 ∧ -2 * R ≤ (U.symm (x - x₀)) 1 ∧ -2 * R ≤ (U.symm (x - x₀)) 2)
    (hm1 : AEStronglyMeasurable f₁ volume) (hm2 : AEStronglyMeasurable f₂ volume)
    (hlip : ∀ x ∈ shiftedCornerCube x₀ U (min d (cuboidMinSide E₁)),
      ‖f₁ x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hb1 : ∀ x ∈ cuboidSet E₁, ‖f₁ x‖ ≤ M₁) (hb2 : ∀ x ∈ cuboidSet E₂, ‖f₂ x‖ ≤ M₂)
    (hτ : twoCuboidTau0 k R d (cuboidMinSide E₁) c₀ L_lip M₁ M₂ ≤ τ) :
    let ε := min 1 (d / (8 * R))
    c₀ / (3 * τ ^ 3) ≤
      ‖(∫ x in cuboidSet E₁, f₁ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x) -
        (∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x)‖ := by
  intro ε
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hδ_pos : 0 < min d (cuboidMinSide E₁) := lt_min hd (cuboidMinSide_pos E₁)
  set δ : ℝ := min d (cuboidMinSide E₁)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_trans (twoCuboidTau0_ge_one ..) hτ)
  have hkτ : |k| ≤ τ := le_trans (le_trans (le_max_left |k| 1) (le_max_left _ _)) hτ
  have hτ_dom :
      3 * (27 * (L_lip + (M₁ + c₀) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4) / c₀ ≤ τ :=
    le_trans (le_max_right _ _) hτ
  let e : R3 → R3 := fun y => x₀ + U y
  have hmp_aff : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume x₀).comp U.measurePreserving
  have hhe : MeasurableEmbedding e :=
    (MeasurableEquiv.addLeft x₀).measurableEmbedding.comp U.toHomeomorph.measurableEmbedding
  set w : R3 → ℂ := anisoCornerCgoWave ε k τ
  set g₁ : R3 → ℂ := (octant3D).indicator (fun y => (cuboidSet E₁).indicator f₁ (e y))
  have hI1 : ∫ x in cuboidSet E₁, f₁ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x =
      ∫ y in octant3D, g₁ y * w y := by
    have hso : MeasurableSet (shiftedOctant3D x₀ U) :=
      measurableSet_octant3D.preimage
        (U.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
    have h2 : ∫ x in cuboidSet E₁, f₁ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x =
        ∫ x in shiftedOctant3D x₀ U,
          (cuboidSet E₁).indicator f₁ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x := by
      have ha : ∫ x in cuboidSet E₁, f₁ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x =
          ∫ x in cuboidSet E₁,
            (cuboidSet E₁).indicator f₁ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x :=
        setIntegral_congr_fun (measurableSet_cuboidSet E₁) fun x hx => by
          rw [Set.indicator_of_mem hx]
      rw [ha]
      exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hso.nullMeasurableSet hE1O
        (ae_of_all _ fun x hx => by rw [Set.indicator_of_notMem hx.2, zero_mul])).symm
    have hmp_rest : MeasurePreserving e (volume.restrict octant3D)
        (volume.restrict (shiftedOctant3D x₀ U)) := by
      have := hmp_aff.restrict_preimage hso
      rwa [show e ⁻¹' shiftedOctant3D x₀ U = octant3D by ext y; simp [e, shiftedOctant3D]] at this
    rw [h2, ← hmp_rest.integral_comp hhe]
    refine setIntegral_congr_fun measurableSet_octant3D fun y hy => ?_
    simp [g₁, w, e, shiftedAnisoCornerCgoWave, Set.indicator_of_mem hy]
  have hmeas_g1 : AEStronglyMeasurable g₁ volume :=
    ((hm1.indicator (measurableSet_cuboidSet E₁)).comp_quasiMeasurePreserving
      hmp_aff.quasiMeasurePreserving).indicator measurableSet_octant3D
  have hnw_int := integrableOn_octant3D_norm_aniso hε_pos k hτ_pos
  have hw_int : IntegrableOn w octant3D volume :=
    (integrable_norm_iff (contDiff_anisoCornerCgoWave ε k τ).continuous.aestronglyMeasurable).mp
      hnw_int
  have hq0w_int := hw_int.const_mul q₀
  have hg1_bd : ∀ y ∈ octant3D, ‖g₁ y‖ ≤ M₁ := fun y hy => by
    simp only [g₁, Set.indicator_of_mem hy]
    by_cases hmem : e y ∈ cuboidSet E₁
    · rw [Set.indicator_of_mem hmem]; exact hb1 (e y) hmem
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hM₁
  have hg1w_int : IntegrableOn (fun y => g₁ y * w y) octant3D volume := by
    refine (hnw_int.const_mul M₁).mono'
      (hmeas_g1.restrict.mul
        (contDiff_anisoCornerCgoWave ε k τ).continuous.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_octant3D] with y hy
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg1_bd y hy) (norm_nonneg _)
  have hdiff_int : IntegrableOn (fun y => (g₁ y - q₀) * w y) octant3D volume := by
    have : (fun y => (g₁ y - q₀) * w y) = fun y => g₁ y * w y - q₀ * w y := by ext y; ring
    rw [this]; exact hg1w_int.sub hq0w_int
  have hsplit : ∫ y in octant3D, g₁ y * w y =
      (q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y := by
    calc ∫ y in octant3D, g₁ y * w y
        = ∫ y in octant3D, (q₀ * w y + (g₁ y - q₀) * w y) :=
          setIntegral_congr_fun measurableSet_octant3D fun y _ => by ring
      _ = (∫ y in octant3D, q₀ * w y) + ∫ y in octant3D, (g₁ y - q₀) * w y :=
          integral_add hq0w_int hdiff_int
      _ = (q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y := by
          rw [integral_const_mul]
  have hdn : IntegrableOn (fun y => ‖(g₁ y - q₀) * w y‖) octant3D volume := hdiff_int.norm
  have herr_split : ∫ y in octant3D, ‖(g₁ y - q₀) * w y‖ =
      (∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖) +
        ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖ := by
    have hu := setIntegral_union (μ := volume) (f := fun y => ‖(g₁ y - q₀) * w y‖)
      disjoint_sdiff_self_right (measurableSet_octant3D.diff (measurableSet_cornerCube δ))
      (hdn.mono_set (cornerCube_subset_octant3D δ)) (hdn.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_cancel (cornerCube_subset_octant3D δ)] at hu
  have hlin_int := integrableOn_octant3D_norm_linear_aniso hε_pos k hτ_pos
  have hcube_err : ∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖ ≤ 27 * L_lip / (ε ^ 3 * τ ^ 4) :=
    calc ∫ y in cornerCube δ, ‖(g₁ y - q₀) * w y‖
        ≤ ∫ y in cornerCube δ, L_lip * (‖y‖ * ‖w y‖) := by
          refine setIntegral_mono_on (hdn.mono_set (cornerCube_subset_octant3D δ))
            ((hlin_int.mono_set (cornerCube_subset_octant3D δ)).const_mul L_lip)
            (measurableSet_cornerCube δ) fun y hy => ?_
          have he_c : e y ∈ shiftedCornerCube x₀ U δ := by simp [e, shiftedCornerCube, hy]
          have hg_eq : g₁ y = f₁ (e y) := by
            simp [g₁, Set.indicator_of_mem (cornerCube_subset_octant3D δ hy),
              Set.indicator_of_mem (hE1C he_c)]
          rw [hg_eq, norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (by simpa [e, U.norm_map] using hlip (e y) he_c) (norm_nonneg _)
      _ = L_lip * ∫ y in cornerCube δ, ‖y‖ * ‖w y‖ := integral_const_mul _ _
      _ ≤ L_lip * ∫ y in octant3D, ‖y‖ * ‖w y‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hlin_int
              (ae_of_all _ fun y => mul_nonneg (norm_nonneg y) (norm_nonneg _))
              (Eventually.of_forall (cornerCube_subset_octant3D δ))) hLl
      _ ≤ L_lip * (27 / (ε ^ 3 * τ ^ 4)) :=
          mul_le_mul_of_nonneg_left (integral_octant3D_norm_linear_aniso hε_pos hε1 k hτ_pos) hLl
      _ = 27 * L_lip / (ε ^ 3 * τ ^ 4) := by ring
  have htail_err :
      ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖ ≤
        27 * (M₁ + ‖q₀‖) / (δ * ε ^ 3 * τ ^ 4) :=
    calc ∫ y in octant3D \ cornerCube δ, ‖(g₁ y - q₀) * w y‖
        ≤ ∫ y in octant3D \ cornerCube δ, (M₁ + ‖q₀‖) * ‖w y‖ := by
          refine setIntegral_mono_on (hdn.mono_set Set.sdiff_subset)
            ((hnw_int.mono_set Set.sdiff_subset).const_mul (M₁ + ‖q₀‖))
            (measurableSet_octant3D.diff (measurableSet_cornerCube δ)) fun y hy => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          linarith [norm_sub_le (g₁ y) q₀, hg1_bd y hy.1]
      _ = (M₁ + ‖q₀‖) * ∫ y in octant3D \ cornerCube δ, ‖w y‖ := integral_const_mul _ _
      _ ≤ (M₁ + ‖q₀‖) * (27 / (δ * ε ^ 3 * τ ^ 4)) :=
          mul_le_mul_of_nonneg_left
            (integral_octant3D_diff_cornerCube_norm_aniso_le hε_pos hε1 k hτ_pos hδ_pos)
            (by positivity)
      _ = 27 * (M₁ + ‖q₀‖) / (δ * ε ^ 3 * τ ^ 4) := by ring
  have hI2_le : ‖∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖ ≤
      3456 * M₂ * (8 * R ^ 3) / (d ^ 4 * τ ^ 4) := by
    have hfin2 : volume (cuboidSet E₂) ≠ ⊤ := by
      have hv := cuboidSet_volume_le hR hE2R
      by_contra htop
      exact absurd htop (by
        have hbig : cuboidSet E₂ ⊆ Metric.closedBall (0 : R3) R := hE2R
        exact (lt_of_le_of_lt (measure_mono hbig) measure_closedBall_lt_top).ne)
    have hpt : ∀ x ∈ cuboidSet E₂,
        ‖f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖ ≤ M₂ * (3456 / (d ^ 4 * τ ^ 4)) := by
      intro x hx; rw [norm_mul]
      obtain ⟨hz0, hz1, hz2⟩ := hE2S x hx
      exact mul_le_mul (hb2 x hx)
        (norm_anisoCornerCgoWave_le_on_sep hR hd hτ_pos hz0 hz1 hz2) (norm_nonneg _) hM₂
    calc ‖∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖
        ≤ ∫ x in cuboidSet E₂, ‖f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x in cuboidSet E₂, M₂ * (3456 / (d ^ 4 * τ ^ 4)) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := hfin2))
            (measurableSet_cuboidSet E₂) hpt
          have hwcont : Continuous (shiftedAnisoCornerCgoWave x₀ U ε k τ) :=
            (contDiff_anisoCornerCgoWave ε k τ).continuous.comp
              (U.symm.continuous.comp (continuous_id.sub continuous_const))
          exact (integrableOn_const (hs := hfin2) (C := M₂ * (3456 / (d ^ 4 * τ ^ 4)))).mono'
            (hm2.restrict.mul hwcont.aestronglyMeasurable.restrict).norm
            (by filter_upwards [ae_restrict_mem (measurableSet_cuboidSet E₂)] with x hx
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x hx)
      _ = volume.real (cuboidSet E₂) * (M₂ * (3456 / (d ^ 4 * τ ^ 4))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (8 * R ^ 3) * (M₂ * (3456 / (d ^ 4 * τ ^ 4))) :=
          mul_le_mul_of_nonneg_right (cuboidSet_volume_le hR hE2R) (by positivity)
      _ = 3456 * M₂ * (8 * R ^ 3) / (d ^ 4 * τ ^ 4) := by ring
  have hq_pos : 0 < ‖q₀‖ := lt_of_lt_of_le hc₀ hq₀
  have hratio : (27 * (L_lip + (M₁ + ‖q₀‖) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4) / ‖q₀‖ ≤
      (27 * (L_lip + (M₁ + c₀) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4) / c₀ := by
    rw [div_le_div_iff₀ hq_pos hc₀]
    set A0 : ℝ := 27 * (L_lip + M₁ / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4
    have hA0 : 0 ≤ A0 := by positivity
    have hL1 : 27 * (L_lip + (M₁ + ‖q₀‖) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4 =
        A0 + (27 / (δ * ε ^ 3)) * ‖q₀‖ := by dsimp [A0]; ring
    have hL2 : 27 * (L_lip + (M₁ + c₀) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4 =
        A0 + (27 / (δ * ε ^ 3)) * c₀ := by dsimp [A0]; ring
    rw [hL1, hL2]; nlinarith
  have herr_tot :
      ‖∫ y in octant3D, (g₁ y - q₀) * w y‖ +
        ‖∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖ ≤
        ‖q₀‖ / (3 * τ ^ 3) := by
    have hdom' : 3 * (27 * (L_lip + (M₁ + ‖q₀‖) / δ) / ε ^ 3 +
        3456 * M₂ * (8 * R ^ 3) / d ^ 4) ≤ τ * ‖q₀‖ :=
      (div_le_iff₀ hq_pos).mp <|
        calc _ = 3 * ((27 * (L_lip + (M₁ + ‖q₀‖) / δ) / ε ^ 3 +
                    3456 * M₂ * (8 * R ^ 3) / d ^ 4) / ‖q₀‖) := by ring
          _ ≤ 3 * ((27 * (L_lip + (M₁ + c₀) / δ) / ε ^ 3 +
                    3456 * M₂ * (8 * R ^ 3) / d ^ 4) / c₀) :=
              mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = 3 * (27 * (L_lip + (M₁ + c₀) / δ) / ε ^ 3 +
                    3456 * M₂ * (8 * R ^ 3) / d ^ 4) / c₀ := by ring
          _ ≤ τ := hτ_dom
    have hsum_err :
        (27 * (L_lip + (M₁ + ‖q₀‖) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4) / τ ^ 4 ≤
          ‖q₀‖ / (3 * τ ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hτ_pos 3]
    have h1 := norm_integral_le_integral_norm (fun y => (g₁ y - q₀) * w y)
      (μ := volume.restrict octant3D)
    have hcombine : 27 * L_lip / (ε ^ 3 * τ ^ 4) + 27 * (M₁ + ‖q₀‖) / (δ * ε ^ 3 * τ ^ 4) +
        3456 * M₂ * (8 * R ^ 3) / (d ^ 4 * τ ^ 4) =
        (27 * (L_lip + (M₁ + ‖q₀‖) / δ) / ε ^ 3 + 3456 * M₂ * (8 * R ^ 3) / d ^ 4) / τ ^ 4 := by
      field_simp [hδ_pos.ne', hε_pos.ne', hd.ne', hτ_pos.ne']
    linarith
  have hmain_ge : 2 * ‖q₀‖ / (3 * τ ^ 3) ≤ ‖q₀ * ∫ y in octant3D, w y‖ := by
    rw [norm_mul]
    calc 2 * ‖q₀‖ / (3 * τ ^ 3) = ‖q₀‖ * (2 / (3 * τ ^ 3)) := by ring
      _ ≤ ‖q₀‖ * ‖∫ y in octant3D, w y‖ :=
          mul_le_mul_of_nonneg_left
            (norm_integral_octant3D_anisoCornerCgoWave_ge hε_pos hε1 hτ_pos hkτ) (norm_nonneg q₀)
  have hrev1 := norm_sub_norm_le (q₀ * ∫ y in octant3D, w y)
    (-(∫ y in octant3D, (g₁ y - q₀) * w y) +
      ∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x)
  have htri : ‖-(∫ y in octant3D, (g₁ y - q₀) * w y) +
        ∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖ ≤
      ‖∫ y in octant3D, (g₁ y - q₀) * w y‖ +
        ‖∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x‖ := by
    simpa [norm_neg] using norm_add_le (-(∫ y in octant3D, (g₁ y - q₀) * w y))
      (∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x)
  rw [show (q₀ * ∫ y in octant3D, w y) -
      (-(∫ y in octant3D, (g₁ y - q₀) * w y) +
        ∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x) =
      ((q₀ * ∫ y in octant3D, w y) + ∫ y in octant3D, (g₁ y - q₀) * w y) -
        ∫ x in cuboidSet E₂, f₂ x * shiftedAnisoCornerCgoWave x₀ U ε k τ x by ring] at hrev1
  rw [hI1, hsplit]
  have hq_lo : c₀ / (3 * τ ^ 3) ≤ ‖q₀‖ / (3 * τ ^ 3) :=
    div_le_div_of_nonneg_right hq₀ (by positivity)
  have hhalf : 2 * ‖q₀‖ / (3 * τ ^ 3) - ‖q₀‖ / (3 * τ ^ 3) = ‖q₀‖ / (3 * τ ^ 3) := by ring
  linarith

/-- Exact complex-sphere evaluation of `farFieldComplexExt3D` at the anisotropic corner CGO wave.
-/
theorem farFieldComplexExt3D_at_anisoCornerCgo {k τ ε : ℝ} (hk : 0 < k)
    (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    farFieldComplexExt3D k η u
      (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0
        (-(Real.pi / 2 : ℂ) - Complex.I * (Real.arsinh (τ / k) : ℂ))) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀) *
        ∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedAnisoCornerCgoWave x₀ U ε k τ y := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.arsinh (τ / k) := ⟨_, rfl⟩
  let θ : ℂ := -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ)
  have hsπ : Complex.sin (-(Real.pi / 2 : ℂ)) = -1 := by
    rw [Complex.sin_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hcπ : Complex.cos (-(Real.pi / 2 : ℂ)) = 0 := by
    rw [Complex.cos_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hsin : Complex.sin θ = ((-(Real.sqrt (τ ^ 2 + k ^ 2) / k) : ℝ) : ℂ) := by
    have h1 : Complex.sin θ = -Complex.cos (-(Complex.I * (t : ℂ))) := by
      dsimp only [θ]; rw [sub_eq_add_neg, Complex.sin_add, hsπ, hcπ]; ring
    rw [h1, Complex.cos_neg, mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh, htdef]
    have hcosh : Real.cosh (Real.arsinh (τ / k)) = Real.sqrt (τ ^ 2 + k ^ 2) / k := by
      have hsq : Real.cosh (Real.arsinh (τ / k)) ^ 2 = (τ ^ 2 + k ^ 2) / k ^ 2 := by
        have := Real.cosh_sq_sub_sinh_sq (Real.arsinh (τ / k))
        rw [Real.sinh_arsinh] at this
        have : Real.cosh (Real.arsinh (τ / k)) ^ 2 = 1 + (τ / k) ^ 2 := by linarith
        rw [this]; field_simp [hk.ne']; ring
      have hrhs_sq : (Real.sqrt (τ ^ 2 + k ^ 2) / k) ^ 2 = (τ ^ 2 + k ^ 2) / k ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
      nlinarith [Real.cosh_pos (Real.arsinh (τ / k)),
        show 0 < Real.sqrt (τ ^ 2 + k ^ 2) / k by positivity]
    rw [hcosh]; push_cast; ring
  have hcos : Complex.cos θ = -Complex.I * ((τ / k : ℝ) : ℂ) := by
    have h1 : Complex.cos θ = Complex.sin (-(Complex.I * (t : ℂ))) := by
      dsimp only [θ]; rw [sub_eq_add_neg, Complex.cos_add, hsπ, hcπ]; ring
    rw [h1, Complex.sin_neg, mul_comm Complex.I, Complex.sin_mul_I, ← Complex.ofReal_sinh, htdef,
      Real.sinh_arsinh]; ring
  have hkz : ∀ y : R3,
      -Complex.I * (k : ℂ) * evalR (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ) y =
        Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) y := by
    intro y
    unfold evalR sphereComplexMap complexVecOfCoords evalRND mapComplexVec3D anisoCornerCgoVec
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, Complex.zero_re, Complex.zero_im,
      hsin, hcos]
    have hb0 : ((anisoCornerBasis3D ε).map U) 0 = U anisoNu := by simp [anisoCornerBasis3D]
    have hb1 : ((anisoCornerBasis3D ε).map U) 1 = U (anisoMu ε) := by simp [anisoCornerBasis3D]
    rw [hb0, hb1]
    have hcre : (-Complex.I * ((τ / k : ℝ) : ℂ)).re = 0 := by simp
    have hcim : (-Complex.I * ((τ / k : ℝ) : ℂ)).im = -(τ / k) := by simp
    simp only [Complex.ofReal_re, Complex.ofReal_im, hcre, hcim, zero_smul, add_zero, zero_add]
    rw [show U (Real.sqrt (τ ^ 2 + k ^ 2) • anisoNu) =
        Real.sqrt (τ ^ 2 + k ^ 2) • U anisoNu from U.map_smul _ _,
      show U (τ • anisoMu ε) = τ • U (anisoMu ε) from U.map_smul _ _,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    push_cast; field_simp [hkc]; ring
  rw [← htdef]
  unfold farFieldComplexExt3D
  rw [show ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (k : ℂ) ^ 2 by push_cast; ring, mul_assoc, mul_assoc]
  refine congrArg (((1 / (4 * Real.pi) : ℝ) : ℂ) * ·) ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hX fun y _ => ?_
  have hshift : shiftedAnisoCornerCgoWave x₀ U ε k τ y =
      Complex.exp (-Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀) *
        Complex.exp (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) y) := by
    unfold shiftedAnisoCornerCgoWave anisoCornerCgoWave cgoPlaneWaveND evalRND mapComplexVec3D
    rw [← Complex.exp_add]; congr 1
    have h1 : ⟪(anisoCornerCgoVec ε k τ).re, U.symm (y - x₀)⟫ =
        ⟪U (anisoCornerCgoVec ε k τ).re, y⟫ - ⟪U (anisoCornerCgoVec ε k τ).re, x₀⟫ := by
      rw [← U.inner_map_map, U.apply_symm_apply, inner_sub_right]
    have h2 : ⟪(anisoCornerCgoVec ε k τ).im, U.symm (y - x₀)⟫ =
        ⟪U (anisoCornerCgoVec ε k τ).im, y⟫ - ⟪U (anisoCornerCgoVec ε k τ).im, x₀⟫ := by
      rw [← U.inner_map_map, U.apply_symm_apply, inner_sub_right]
    rw [h1, h2]; push_cast; ring
  rw [hkz y, hshift]
  have hcancel :
      Complex.exp (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀) *
        Complex.exp
          (-Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀) = 1 := by
    rw [← Complex.exp_add]
    rw [show Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀ +
        -Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀ = 0 by ring,
      Complex.exp_zero]
  linear_combination
    -(k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y *
      Complex.exp (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) y) * hcancel

/-- Elementary exponential-polynomial absorption `τ^6 ≤ 720 * exp τ` for `τ ≥ 0`. -/
theorem pow_six_le_720_mul_exp {τ : ℝ} (hτ : 0 ≤ τ) : τ ^ 6 ≤ 720 * Real.exp τ := by
  have h := Real.pow_div_factorial_le_exp τ hτ 6
  norm_num [Nat.factorial] at h
  linarith

/-- Explicit data constant in the single-far-field cuboid stability estimate. -/
def shapeStabCMin (c₀ C_PW_sum : ℝ) : ℝ :=
  c₀ ^ 2 / (103680 * Real.pi ^ 2 * C_PW_sum)

/-- Explicit exponent constant in the single-far-field cuboid stability estimate. -/
def shapeStabKExp (k R : ℝ) : ℝ :=
  1 + 2 * Real.sqrt 3 * R + 3 * k * R * (1 + 2 / k) ^ 4

private theorem restrict_cuboid_indicator_integral {k R ε τ : ℝ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3}
    (D : Cuboid3D) (η : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u : LInfR3 (Metric.closedBall (0 : R3) R))
    (hsub : cuboidSet D ⊆ Metric.closedBall (0 : R3) R)
    (hs : ∀ x ∉ cuboidSet D, (η : L2R 3) x = 0) :
    ∫ y in Metric.closedBall (0 : R3) R,
        ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedAnisoCornerCgoWave x₀ U ε k τ y =
      ∫ y in cuboidSet D,
        ((k : ℂ) ^ 2 * (η : L2R 3) y *
          (Metric.closedBall (0 : R3) R).indicator (u : R3 → ℂ) y) *
          shiftedAnisoCornerCgoWave x₀ U ε k τ y := by
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_closedBall.nullMeasurableSet
    hsub (ae_of_all _ fun y hy => by simp [hs y hy.2])]
  exact setIntegral_congr_fun (measurableSet_cuboidSet D) fun y hy => by
    rw [Set.indicator_of_mem (hsub hy)]

private theorem cuboid_stability_algebraic_invert
    {d k R c₀ C_PW C_min K_exp K_tau ε_ff τ : ℝ}
    (_hk : 0 < k) (hR : 0 < R) (hc₀ : 0 < c₀) (hCPW_pos : 0 < C_PW) (hCmin_pos : 0 < C_min)
    (hKexp_pos : 0 < K_exp) (hKtau_pos : 0 < K_tau) (hε0 : 0 < ε_ff)
    (hlog_pos : 0 < Real.log (C_min / ε_ff)) (hd_pos : 0 < d) (hτ_ge_one : 1 ≤ τ)
    (hCmin : C_min = shapeStabCMin c₀ C_PW) (hKexp : K_exp = shapeStabKExp k R)
    (hτdef : τ = K_tau / d ^ 4)
    (hcomb : c₀ / (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ≤
      ε_ff ^ (1 / 2 : ℝ) * (C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)) ^ (1 / 2 : ℝ)) :
    d ≤ (K_exp * K_tau ^ 4) ^ (1 / 16 : ℝ) / (Real.log (C_min / ε_ff)) ^ (1 / 16 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  set M_PW : ℝ := C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)
  have hMPW_pos : 0 < M_PW := mul_pos hCPW_pos (Real.exp_pos _)
  have hsq := pow_le_pow_left₀ (div_nonneg hc₀.le (by positivity)) hcomb 2
  have hrhs_sq : (ε_ff ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ)) ^ 2 = ε_ff * M_PW := by
    rw [mul_pow, ← Real.rpow_natCast (ε_ff ^ _), ← Real.rpow_natCast (M_PW ^ _),
      ← Real.rpow_mul hε0.le, ← Real.rpow_mul hMPW_pos.le]
    norm_num
  rw [hrhs_sq] at hsq
  have habs := pow_six_le_720_mul_exp hτ_pos.le
  have hτ_le_τ4 : τ ≤ τ ^ 4 := by
    have h3 : 1 ≤ τ ^ 3 := one_le_pow₀ hτ_ge_one
    simpa [pow_succ'] using mul_le_mul_of_nonneg_left h3 hτ_pos.le
  have hden_le : τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
      Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4) ≤ 720 * Real.exp (K_exp * τ ^ 4) := by
    calc τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
            Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)
        ≤ (720 * Real.exp τ) * Real.exp (2 * Real.sqrt 3 * R * τ) *
            Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = 720 * Real.exp
            (τ + 2 * Real.sqrt 3 * R * τ + 3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ 720 * Real.exp (K_exp * τ ^ 4) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have h2 : 2 * Real.sqrt 3 * R * τ ≤ 2 * Real.sqrt 3 * R * τ ^ 4 :=
            mul_le_mul_of_nonneg_left hτ_le_τ4 (by positivity)
          rw [hKexp, shapeStabKExp]
          have hdist : (1 + 2 * Real.sqrt 3 * R + 3 * k * R * (1 + 2 / k) ^ 4) * τ ^ 4 =
              τ ^ 4 + 2 * Real.sqrt 3 * R * τ ^ 4 + 3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4 :=
            by ring
          linarith only [hτ_le_τ4, h2, hdist]
  have hexp_bd : C_min / ε_ff ≤ Real.exp (K_exp * τ ^ 4) := by
    have hsq' : c₀ ^ 2 ≤ ε_ff * (144 * Real.pi ^ 2 * C_PW) *
        (τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)) := by
      have hden_pos : 0 < (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ^ 2 :=
        sq_pos_of_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hτ_pos 3))
          (Real.exp_pos _))
      rw [div_pow, div_le_iff₀ hden_pos] at hsq
      refine hsq.trans_eq ?_
      dsimp only [M_PW]
      rw [show (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ^ 2 =
          144 * Real.pi ^ 2 * τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) by
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
        have he : ((2 : ℕ) : ℝ) * (Real.sqrt 3 * R * τ) = 2 * Real.sqrt 3 * R * τ := by
          push_cast; ring
        rw [he]; ring]
      ring
    have hfac_nn : 0 ≤ ε_ff * (144 * Real.pi ^ 2 * C_PW) :=
      mul_nonneg hε0.le (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) hCPW_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hden_le hfac_nn
    have hsq'' : c₀ ^ 2 ≤
        ε_ff * (103680 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 4) := by
      have hscale : ε_ff * (144 * Real.pi ^ 2 * C_PW) * (720 * Real.exp (K_exp * τ ^ 4)) =
          ε_ff * (103680 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 4) := by ring
      linarith only [hsq', hmul, hscale]
    have hdiv_pos : 0 < 103680 * Real.pi ^ 2 * C_PW * ε_ff :=
      mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hCPW_pos) hε0
    rw [hCmin, shapeStabCMin, div_div, div_le_iff₀ hdiv_pos]
    have hcomm : Real.exp (K_exp * τ ^ 4) * (103680 * Real.pi ^ 2 * C_PW * ε_ff) =
        ε_ff * (103680 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 4) := by ring
    linarith only [hsq'', hcomm]
  have hlog_le : Real.log (C_min / ε_ff) ≤ K_exp * K_tau ^ 4 / d ^ 16 := by
    have h1 : Real.log (C_min / ε_ff) ≤ K_exp * τ ^ 4 := by
      calc Real.log (C_min / ε_ff)
          ≤ Real.log (Real.exp (K_exp * τ ^ 4)) :=
            Real.log_le_log (div_pos hCmin_pos hε0) hexp_bd
        _ = K_exp * τ ^ 4 := Real.log_exp _
    rw [hτdef, div_pow, show (d ^ 4) ^ 4 = d ^ 16 by ring] at h1
    have hmul_eq : K_exp * (K_tau ^ 4 / d ^ 16) = K_exp * K_tau ^ 4 / d ^ 16 := by ring
    linarith only [h1, hmul_eq]
  have hd16 : d ^ 16 ≤ K_exp * K_tau ^ 4 / Real.log (C_min / ε_ff) := by
    rw [le_div_iff₀ hlog_pos]
    have h2 := (le_div_iff₀ (pow_pos hd_pos 16)).mp hlog_le
    have hcomm : d ^ 16 * Real.log (C_min / ε_ff) = Real.log (C_min / ε_ff) * d ^ 16 := by ring
    linarith only [h2, hcomm]
  have hnum_nn : 0 ≤ K_exp * K_tau ^ 4 := mul_nonneg hKexp_pos.le (pow_nonneg hKtau_pos.le 4)
  have hrp := Real.rpow_le_rpow (pow_nonneg hd_pos.le 16) hd16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [← Real.rpow_natCast d 16, ← Real.rpow_mul hd_pos.le,
    show ((16 : ℕ) : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one,
    Real.div_rpow hnum_nn hlog_pos.le] at hrp
  exact hrp

private theorem farField_cgo_diff_upper_bound
    {k R ε τ ε_ff : ℝ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3}
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hk : 0 < k) (hR : 0 < R) (hτ_ge_one : 1 ≤ τ) (hε0 : 0 < ε_ff)
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hx0 : ‖x₀‖ ≤ Real.sqrt 3 * R)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff) :
    (1 / (4 * Real.pi)) * Real.exp (-(Real.sqrt 3 * R * τ)) *
      ‖(∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
            shiftedAnisoCornerCgoWave x₀ U ε k τ y) -
        (∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
            shiftedAnisoCornerCgoWave x₀ U ε k τ y)‖ ≤
      ε_ff ^ (1 / 2 : ℝ) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)) ^ (1 / 2 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  obtain ⟨t, htdef⟩ : ∃ x : ℝ, x = Real.arsinh (τ / k) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [htdef]; exact Real.arsinh_pos_iff.mpr (div_pos hτ_pos hk)
  obtain ⟨s, hsdef⟩ : ∃ x : ℝ, x = 2 * t := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hsdef]; linarith
  obtain ⟨θ, hθdef⟩ : ∃ z : ℂ, z = -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ) := ⟨_, rfl⟩
  have hθ_im : |θ.im| = t := by
    have : θ.im = -t := by rw [hθdef]; simp
    rw [this, abs_neg, abs_of_pos ht_pos]
  have hcont := norm_farFieldComplexExt3D_sub_sphereComplexMap_le k hR Subset.rfl η₁ η₂ u₁ u₂
    ((anisoCornerBasis3D ε).map U) hs_pos hfar (φ := 0) (θ := θ)
    (by simp [hs_pos.le]) (by rw [hθ_im, hsdef]; linarith)
  have hq_exp : (1 - |θ.im| / s) * (1 - |(0 : ℂ).im| / s) = 1 / 2 := by
    rw [hθ_im, hsdef]; simp; field_simp [ht_pos.ne']; ring
  rw [hq_exp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcont
  have hexp_s : Real.exp (2 * s) ≤ (1 + 2 / k) ^ 4 * τ ^ 4 := by
    have h1 : Real.exp t ≤ (1 + 2 / k) * τ := by
      rw [htdef, Real.exp_arsinh]
      have hsq : Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + τ / k :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [div_nonneg hτ_pos.le hk.le]⟩
      have h2tk : 2 * τ / k = τ / k + τ / k := by ring
      have hle : τ / k + Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + 2 * τ / k := by linarith
      exact hle.trans (by
        have he : (1 + 2 / k) * τ = τ + 2 * τ / k := by ring
        rw [he]; linarith [hτ_ge_one])
    have h2 : Real.exp (2 * s) = Real.exp t ^ 4 := by
      rw [hsdef, show 2 * (2 * t) = (4 : ℕ) * t by push_cast; ring, Real.exp_nat_mul]
    rw [h2]; exact (pow_le_pow_left₀ (Real.exp_pos t).le h1 4).trans_eq (by rw [mul_pow])
  have hcont' : ‖farFieldComplexExt3D k η₁ u₁
        (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ) -
      farFieldComplexExt3D k η₂ u₂
        (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ)‖ ≤
      ε_ff ^ (1 / 2 : ℝ) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)) ^ (1 / 2 : ℝ) := by
    refine hcont.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε0.le _))
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [abs_of_pos hk]
    have hsum_eq : (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          ‖(η₁ : L2R 3)‖ * ‖u₁‖ +
        (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          ‖(η₂ : L2R 3)‖ * ‖u₂‖ =
        (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) := by ring
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCpos.le
    have hmul := mul_le_mul_of_nonneg_left hexp_s (by positivity : 0 ≤ 3 * k * R)
    linarith [hmul]
  have hev1 := farFieldComplexExt3D_at_anisoCornerCgo hk x₀ U η₁ u₁ (ε := ε) (τ := τ)
  have hev2 := farFieldComplexExt3D_at_anisoCornerCgo hk x₀ U η₂ u₂ (ε := ε) (τ := τ)
  rw [← htdef, ← hθdef] at hev1 hev2
  have hsub_ev : ‖farFieldComplexExt3D k η₁ u₁
        (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ) -
      farFieldComplexExt3D k η₂ u₂
        (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ)‖ =
      (1 / (4 * Real.pi)) *
        ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀)‖ *
        ‖(∫ y in Metric.closedBall (0 : R3) R,
            ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
              shiftedAnisoCornerCgoWave x₀ U ε k τ y) -
          (∫ y in Metric.closedBall (0 : R3) R,
            ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
              shiftedAnisoCornerCgoWave x₀ U ε k τ y)‖ := by
    rw [hev1, hev2, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hexp_x0 : Real.exp (-(Real.sqrt 3 * R * τ)) ≤
      ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀)‖ := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * evalRND (mapComplexVec3D U (anisoCornerCgoVec ε k τ)) x₀).re =
        -⟪U (τ • anisoMu ε), x₀⟫ := by
      unfold evalRND mapComplexVec3D anisoCornerCgoVec; simp [mul_add, mul_left_comm Complex.I]
    rw [hre]
    have hcs : |⟪U (τ • anisoMu ε), x₀⟫| ≤ Real.sqrt 3 * R * τ := by
      calc |⟪U (τ • anisoMu ε), x₀⟫|
          ≤ ‖U (τ • anisoMu ε)‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
        _ = τ * ‖x₀‖ := by rw [U.norm_map, norm_smul, Real.norm_of_nonneg hτ_pos.le,
            norm_anisoMu, mul_one]
        _ ≤ τ * (Real.sqrt 3 * R) := mul_le_mul_of_nonneg_left hx0 hτ_pos.le
        _ = Real.sqrt 3 * R * τ := by ring
    linarith [(abs_le.mp hcs).2]
  have h4pi : 0 ≤ 1 / (4 * Real.pi) :=
    div_nonneg zero_le_one (mul_pos (by norm_num) Real.pi_pos).le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_x0 h4pi)
    (norm_nonneg _)).trans (hsub_ev.symm.trans_le hcont')

private theorem twoCuboid_cgo_diff_lower_bound
    {D₁ D₂ E₁ E₂ : Cuboid3D} {k R d τ c₀ L_lip M₁ M₂ M_max : ℝ} {q₀ : ℂ}
    {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3}
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hR : 0 < R) (hd_pos : 0 < d) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hLl : 0 ≤ L_lip) (hMmax_nn : 0 ≤ M_max) (hMmax : M_max = max M₁ M₂)
    (hD1R : cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hsupp1 : ∀ x ∉ cuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ cuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ cuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ cuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
        ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
        ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hddef : d = cuboidDist D₁ D₂)
    (hsw : (E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁))
    (hE1O : cuboidSet E₁ ⊆ shiftedOctant3D x₀ U)
    (hE1C : shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide E₁)) ⊆ cuboidSet E₁)
    (hE2S : ∀ x ∈ cuboidSet E₂,
      cuboidDist D₁ D₂ ≤ (U.symm (x - x₀)) 0 ∧
      -2 * R ≤ (U.symm (x - x₀)) 1 ∧ -2 * R ≤ (U.symm (x - x₀)) 2)
    (hτ_ge1 : twoCuboidTau0 k R d (cuboidMinSide E₁) c₀ L_lip M_max M_max ≤ τ) :
    let ε := min 1 (d / (8 * R))
    c₀ / (3 * τ ^ 3) ≤
      ‖(∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
            shiftedAnisoCornerCgoWave x₀ U ε k τ y) -
        (∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
            shiftedAnisoCornerCgoWave x₀ U ε k τ y)‖ := by
  intro ε
  have hmeas_src : ∀ (η : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
      (u : LInfR3 (Metric.closedBall (0 : R3) R)),
      AEStronglyMeasurable (fun y : R3 => (k : ℂ) ^ 2 * (η : L2R 3) y *
        (Metric.closedBall (0 : R3) R).indicator (u : R3 → ℂ) y) volume :=
    fun η u => (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (η : L2R 3))).mul
      ((aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
        (Lp.aestronglyMeasurable u))
  have hbd1' : ∀ x ∈ cuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
      (Metric.closedBall (0 : R3) R).indicator (u₁ : R3 → ℂ) x‖ ≤ M_max := fun x hx => by
    rw [Set.indicator_of_mem (hD1R hx), hMmax]
    exact (hbd1 x hx).trans (le_max_left _ _)
  have hbd2' : ∀ x ∈ cuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
      (Metric.closedBall (0 : R3) R).indicator (u₂ : R3 → ℂ) x‖ ≤ M_max := fun x hx => by
    rw [Set.indicator_of_mem (hD2R hx), hMmax]
    exact (hbd2 x hx).trans (le_max_right _ _)
  have hI1 := restrict_cuboid_indicator_integral (k := k) (ε := ε) (τ := τ) (x₀ := x₀) (U := U)
    D₁ η₁ u₁ hD1R hsupp1
  have hI2 := restrict_cuboid_indicator_integral (k := k) (ε := ε) (τ := τ) (x₀ := x₀) (U := U)
    D₂ η₂ u₂ hD2R hsupp2
  rw [hI1, hI2]
  rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hE1O hE1C hτ_ge1
    rw [h2] at hE2S
    have hE1C' : shiftedCornerCube x₀ U (min d (cuboidMinSide D₁)) ⊆ cuboidSet D₁ :=
      hddef.symm ▸ hE1C
    have hE2S' : ∀ x ∈ cuboidSet D₂,
        d ≤ (U.symm (x - x₀)) 0 ∧ -2 * R ≤ (U.symm (x - x₀)) 1 ∧
        -2 * R ≤ (U.symm (x - x₀)) 2 := hddef.symm ▸ hE2S
    have hlip1' : ∀ x ∈ shiftedCornerCube x₀ U (min d (cuboidMinSide D₁)),
        ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
          (Metric.closedBall (0 : R3) R).indicator (u₁ : R3 → ℂ) x - q₀‖ ≤
        L_lip * ‖x - x₀‖ := fun x hx => by
      rw [Set.indicator_of_mem (hD1R (hE1C' hx))]
      exact (hddef.symm ▸ hlip1 x₀ U hE1C) x hx
    exact norm_integral_twoCuboid_diff_ge hR hd_pos hc₀ hq₀ hLl
      hMmax_nn hMmax_nn hD1R hD2R hE1O hE1C' hE2S' (hmeas_src η₁ u₁) (hmeas_src η₂ u₂)
      hlip1' hbd1' hbd2' hτ_ge1
  · rw [norm_sub_rev]
    rw [h1] at hE1O hE1C hτ_ge1
    rw [h2] at hE2S
    have hE1C' : shiftedCornerCube x₀ U (min d (cuboidMinSide D₂)) ⊆ cuboidSet D₂ :=
      hddef.symm ▸ hE1C
    have hE2S' : ∀ x ∈ cuboidSet D₁,
        d ≤ (U.symm (x - x₀)) 0 ∧ -2 * R ≤ (U.symm (x - x₀)) 1 ∧
        -2 * R ≤ (U.symm (x - x₀)) 2 := hddef.symm ▸ hE2S
    have hlip2' : ∀ x ∈ shiftedCornerCube x₀ U (min d (cuboidMinSide D₂)),
        ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
          (Metric.closedBall (0 : R3) R).indicator (u₂ : R3 → ℂ) x - q₀‖ ≤
        L_lip * ‖x - x₀‖ := fun x hx => by
      rw [Set.indicator_of_mem (hD2R (hE1C' hx))]
      exact (hddef.symm ▸ hlip2 x₀ U hE1C) x hx
    exact norm_integral_twoCuboid_diff_ge hR hd_pos hc₀ hq₀ hLl
      hMmax_nn hMmax_nn hD2R hD1R hE1O hE1C' hE2S' (hmeas_src η₂ u₂) (hmeas_src η₁ u₁)
      hlip2' hbd2' hbd1' hτ_ge1

/-- **Explicit closed-form single-far-field cuboid shape stability (3D, no Lambert `W`):**
for any two cuboids `D₁, D₂ ⊆ closedBall 0 R` with side lengths `≥ h_min` and corner contrast
bounds `(c₀, L_lip, M₁, M₂)`, if their single-incident-wave far fields differ by at most `ε_ff`
everywhere on `S²` (with `0 < ε_ff < shapeStabCMin`), then
`cuboidDist D₁ D₂ ≤ (K_exp * K_tau ^ 4) ^ (1 / 16) / (log (C_min / ε_ff)) ^ (1 / 16)`. -/
theorem explicit_single_farField_cuboid_stability_3D
    {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ} {q₀ : ℂ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hD1R : cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ cuboidMinSide D₁) (hside2 : h_min ≤ cuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ cuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ cuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ cuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ cuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
        ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
        ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff)
    (hε0 : 0 < ε_ff)
    (hε_lt : ε_ff < shapeStabCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))) :
    cuboidDist D₁ D₂ ≤
      (shapeStabKExp k R * twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 4) ^
        (1 / 16 : ℝ) / (Real.log (shapeStabCMin c₀
          ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) / ε_ff)) ^ (1 / 16 : ℝ) := by
  obtain ⟨d, hddef⟩ : ∃ x : ℝ, x = cuboidDist D₁ D₂ := ⟨_, rfl⟩
  obtain ⟨C_PW, hCPW⟩ : ∃ x : ℝ,
      x = (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) := ⟨_, rfl⟩
  obtain ⟨C_min, hCmin⟩ : ∃ x : ℝ, x = shapeStabCMin c₀ C_PW := ⟨_, rfl⟩
  obtain ⟨K_exp, hKexp⟩ : ∃ x : ℝ, x = shapeStabKExp k R := ⟨_, rfl⟩
  obtain ⟨M_max, hMmax⟩ : ∃ x : ℝ, x = max M₁ M₂ := ⟨_, rfl⟩
  have hMmax_nn : 0 ≤ M_max := hM₁.trans (by rw [hMmax]; exact le_max_left _ _)
  have hCPW_pos : 0 < C_PW := hCPW.symm ▸ hCpos
  have hCmin_pos : 0 < C_min := by
    rw [hCmin, shapeStabCMin]
    exact div_pos (sq_pos_of_pos hc₀)
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hCPW_pos)
  obtain ⟨K_tau, hKtau⟩ : ∃ x : ℝ, x = twoCuboidKTau k R h_min c₀ L_lip M_max M_max := ⟨_, rfl⟩
  have hlog_pos : 0 < Real.log (C_min / ε_ff) :=
    Real.log_pos ((one_lt_div hε0).mpr (by rw [hCmin, hCPW]; exact hε_lt))
  have hKtau_pos : 0 < K_tau := by
    rw [hKtau]; unfold twoCuboidKTau
    exact lt_of_lt_of_le (mul_pos (lt_max_of_lt_right zero_lt_one) (by positivity))
      (le_max_left _ _)
  have hKexp_pos : 0 < K_exp := by rw [hKexp]; unfold shapeStabKExp; positivity
  by_cases hd0 : d = 0
  · rw [← hddef, hd0, ← hMmax, ← hKexp, ← hKtau, ← hCPW, ← hCmin]
    exact div_nonneg (Real.rpow_nonneg (mul_nonneg hKexp_pos.le (pow_nonneg hKtau_pos.le 4)) _)
      (Real.rpow_nonneg hlog_pos.le _)
  have hd_pos : 0 < d := lt_of_le_of_ne (by rw [hddef]; exact cuboidDist_nonneg D₁ D₂) (Ne.symm hd0)
  have hdR : d ≤ 2 * R := by
    rw [hddef]; unfold cuboidDist
    refine (Finset.sup'_le_iff _ _).mpr fun j _ => max_le ?_ ?_
    · exact (abs_sub (D₁.lo j) (D₂.lo j)).trans (by
        linarith [(cuboid_mem_closedBall_coord hD1R j).1,
          (cuboid_mem_closedBall_coord hD2R j).1])
    · exact (abs_sub (D₁.hi j) (D₂.hi j)).trans (by
        linarith [(cuboid_mem_closedBall_coord hD1R j).2,
          (cuboid_mem_closedBall_coord hD2R j).2])
  obtain ⟨E₁, E₂, x₀, U, hsw, hx0, hE1O, hE1C, hE2S⟩ :=
    cuboid_isolation_3D hR hD1R hD2R (by rwa [← hddef])
  obtain ⟨τ, hτdef⟩ : ∃ x : ℝ, x = K_tau / d ^ 4 := ⟨_, rfl⟩
  have hE1_side : h_min ≤ cuboidMinSide E₁ := by
    rcases hsw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hτ_ge1 : twoCuboidTau0 k R d (cuboidMinSide E₁) c₀ L_lip M_max M_max ≤ τ := by
    rw [hτdef, hKtau]
    have hmono : twoCuboidTau0 k R d (cuboidMinSide E₁) c₀ L_lip M_max M_max ≤
        twoCuboidTau0 k R d h_min c₀ L_lip M_max M_max := by
      unfold twoCuboidTau0; dsimp only
      refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      have hmin_le : min d h_min ≤ min d (cuboidMinSide E₁) := min_le_min_left d hE1_side
      have hdiv : (M_max + c₀) / min d (cuboidMinSide E₁) ≤ (M_max + c₀) / min d h_min :=
        div_le_div_of_nonneg_left (add_nonneg hMmax_nn hc₀.le) (lt_min hd_pos hh) hmin_le
      have hε_pos : 0 < min 1 (d / (8 * R)) := lt_min one_pos (by positivity)
      have hnum : 27 * (L_lip + (M_max + c₀) / min d (cuboidMinSide E₁)) /
          min 1 (d / (8 * R)) ^ 3 ≤
          27 * (L_lip + (M_max + c₀) / min d h_min) / min 1 (d / (8 * R)) ^ 3 :=
        div_le_div_of_nonneg_right (by linarith only [hdiv]) (pow_nonneg hε_pos.le 3)
      exact div_le_div_of_nonneg_right (by linarith only [hnum]) hc₀.le
    exact hmono.trans (twoCuboidTau0_le_KTau_div hR hd_pos hdR hh hc₀ hLl hMmax_nn hMmax_nn)
  have hτ_ge_one : 1 ≤ τ := le_trans (twoCuboidTau0_ge_one ..) hτ_ge1
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  have hdiff_ge := twoCuboid_cgo_diff_lower_bound η₁ η₂ u₁ u₂ hR hd_pos hc₀ hq₀ hLl hMmax_nn
    hMmax hD1R hD2R hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2 hddef hsw hE1O hE1C hE2S hτ_ge1
  have hup := farField_cgo_diff_upper_bound (ε := min 1 (d / (8 * R))) (τ := τ) (x₀ := x₀) (U := U)
    η₁ η₂ u₁ u₂ hk hR hτ_ge_one hε0 hCpos hx0 hfar
  rw [← hCPW] at hup
  have hcomb : c₀ / (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ≤
      ε_ff ^ (1 / 2 : ℝ) * (C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 4 * τ ^ 4)) ^ (1 / 2 : ℝ) :=
    calc c₀ / (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ))
        = (1 / (4 * Real.pi)) * Real.exp (-(Real.sqrt 3 * R * τ)) * (c₀ / (3 * τ ^ 3)) := by
          rw [Real.exp_neg]
          field_simp [Real.pi_pos.ne', hτ_pos.ne', (Real.exp_pos _).ne']; ring
      _ ≤ (1 / (4 * Real.pi)) * Real.exp (-(Real.sqrt 3 * R * τ)) * _ :=
          mul_le_mul_of_nonneg_left hdiff_ge
            (mul_nonneg (div_nonneg zero_le_one (mul_pos (by norm_num) Real.pi_pos).le)
              (Real.exp_pos _).le)
      _ ≤ _ := hup
  rw [← hddef, ← hMmax, ← hKexp, ← hKtau, ← hCPW, ← hCmin]
  exact cuboid_stability_algebraic_invert hk hR hc₀ hCPW_pos hCmin_pos hKexp_pos hKtau_pos hε0
    hlog_pos hd_pos hτ_ge_one hCmin hKexp hτdef hcomb

/-- **Double-log corollary** of `explicit_single_farField_cuboid_stability_3D` (for
`ε_ff ≤ C_min * exp(-exp 1)`), using `log (log u) ≤ log u`. -/
theorem explicit_single_farField_cuboid_double_log_3D
    {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ} {q₀ : ℂ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ cuboidMinSide D₁) (hside2 : h_min ≤ cuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ cuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ cuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ cuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ cuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
        ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
        ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff)
    (hε0 : 0 < ε_ff)
    (hε_ee : ε_ff ≤ shapeStabCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) * Real.exp (-Real.exp 1)) :
    let C_min := shapeStabCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    cuboidDist D₁ D₂ ≤
      (shapeStabKExp k R * twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 4) ^
        (1 / 16 : ℝ) / (Real.log (Real.log (C_min / ε_ff))) ^ (1 / 16 : ℝ) := by
  intro C_min
  have hCmin_pos : 0 < C_min := by dsimp [C_min]; unfold shapeStabCMin; positivity
  have hε_lt : ε_ff < C_min := by
    have hlt1 : Real.exp (-Real.exp 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 1])
    nlinarith
  have h1 := explicit_single_farField_cuboid_stability_3D hk hR hh hc₀ hq₀ hLl hM₁ hM₂
    hD1R hD2R hside1 hside2 η₁ η₂ u₁ u₂ hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2 hfar hε0 hε_lt
  have he_le : Real.exp 1 ≤ Real.log (C_min / ε_ff) := by
    have hdiv : Real.exp (Real.exp 1) ≤ C_min / ε_ff := by
      rw [le_div_iff₀ hε0]
      have := mul_le_mul_of_nonneg_right hε_ee (Real.exp_pos (Real.exp 1)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
      linarith
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (C_min / ε_ff) := Real.log_le_log (Real.exp_pos _) hdiv
  have hll_pos : 0 < Real.log (Real.log (C_min / ε_ff)) :=
    lt_of_lt_of_le zero_lt_one
      (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he_le)
  have hlog_pos1 : 0 < Real.log (C_min / ε_ff) := lt_of_lt_of_le (Real.exp_pos 1) he_le
  have hll_le : Real.log (Real.log (C_min / ε_ff)) ≤ Real.log (C_min / ε_ff) :=
    (Real.log_le_sub_one_of_pos hlog_pos1).trans (by linarith)
  have hKtau_nn : 0 ≤ twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) := by
    unfold twoCuboidKTau
    exact le_trans (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity))
      (le_max_left _ _)
  have hKexp_nn : 0 ≤ shapeStabKExp k R := by unfold shapeStabKExp; positivity
  exact h1.trans (div_le_div_of_nonneg_left
    (Real.rpow_nonneg (mul_nonneg hKexp_nn (pow_nonneg hKtau_nn 4)) _)
    (Real.rpow_pos_of_pos hll_pos _)
    (Real.rpow_le_rpow hll_pos.le hll_le (by norm_num)))

/-- **Single-far-field cuboid uniqueness corollary:** two distinct cuboids inside `closedBall 0 R`
with nonzero corner contrast cannot produce identical far-field amplitudes on `S²`. -/
theorem single_farField_cuboid_uniqueness_3D
    {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ : ℝ} {q₀ : ℂ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ cuboidMinSide D₁) (hside2 : h_min ≤ cuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R))
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))
    (hsupp1 : ∀ x ∉ cuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ cuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ cuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ cuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
        ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
        ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (heq : ∀ ω : R3, ‖ω‖ = 1 →
      farFieldAmplitude3D k η₁ u₁ ω = farFieldAmplitude3D k η₂ u₂ ω) :
    D₁ = D₂ := by
  by_contra hne
  have hd_pos : 0 < cuboidDist D₁ D₂ :=
    lt_of_le_of_ne (cuboidDist_nonneg D₁ D₂)
      (Ne.symm (mt (cuboidDist_eq_zero_iff D₁ D₂).mp hne))
  obtain ⟨C_min, hCmin⟩ : ∃ x : ℝ, x = shapeStabCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ x : ℝ,
      x = shapeStabKExp k R * twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 4 :=
    ⟨_, rfl⟩
  have hCmin_pos : 0 < C_min := by rw [hCmin]; unfold shapeStabCMin; positivity
  have hM_pos : 0 < M := by
    rw [hMdef]; unfold shapeStabKExp twoCuboidKTau
    have hKtau_pos : 0 < twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) := by
      unfold twoCuboidKTau
      exact lt_of_lt_of_le (mul_pos (lt_max_of_lt_right zero_lt_one) (by positivity))
        (le_max_left _ _)
    unfold twoCuboidKTau at hKtau_pos
    exact mul_pos (by positivity) (pow_pos hKtau_pos 4)
  set ε : ℝ := C_min * Real.exp (-(2 * M / cuboidDist D₁ D₂ ^ 16))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < C_min := by
    have hpos_d : 0 < 2 * M / cuboidDist D₁ D₂ ^ 16 := by positivity
    have : Real.exp (-(2 * M / cuboidDist D₁ D₂ ^ 16)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hbd := explicit_single_farField_cuboid_stability_3D hk hR hh hc₀ hq₀ hLl hM₁ hM₂
    hD1R hD2R hside1 hside2 η₁ η₂ u₁ u₂ hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2
    (fun ω hω => by rw [heq ω hω, sub_self, norm_zero]; exact hε_pos.le) hε_pos (hCmin ▸ hε_lt)
  have hlog : Real.log (C_min / ε) = 2 * M / cuboidDist D₁ D₂ ^ 16 := by
    dsimp [ε]
    rw [show C_min / (C_min * Real.exp (-(2 * M / cuboidDist D₁ D₂ ^ 16))) =
        Real.exp (2 * M / cuboidDist D₁ D₂ ^ 16) by
      rw [Real.exp_neg]; field_simp [hCmin_pos.ne', (Real.exp_pos _).ne'], Real.log_exp]
  rw [← hCmin, ← hMdef, hlog] at hbd
  have hp := pow_le_pow_left₀ (cuboidDist_nonneg D₁ D₂) hbd 16
  rw [div_pow, ← Real.rpow_natCast (M ^ _), ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul (by positivity),
    show (1 / 16 : ℝ) * (16 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hp
  have hsimp : M / (2 * M / cuboidDist D₁ D₂ ^ 16) = cuboidDist D₁ D₂ ^ 16 / 2 := by
    field_simp [hM_pos.ne', hd_pos.ne']
  rw [hsimp] at hp
  linarith [pow_pos hd_pos 16]

/-- **Explicit boundary-Cauchy single-log shape stability (3D):**
if a corner difference source `f` vanishes outside `octant3D ∩ boxSetND e3 L` and `u_s` solves
`(Δ + k²) u_s = -f` on `boxSetND e3 L` with boundary `C¹` trace norm `≤ B_∂`, then inverting
`explicitCornerTraceLB` via `τ^5 ≤ 120 * exp τ` yields an explicit single-log bound on `δ`
whenever `δ ≤ min 1 (2 * R)` and `τ = K / δ`. -/
theorem explicit_boundary_cauchy_single_log_3D {k L δ c₀ L_lip M B_bdry K : ℝ} {q₀ : ℂ}
    {f u_s : R3 → ℂ} (hL : 0 < L) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hL_lip : 0 ≤ L_lip) (hM : 0 ≤ M) (hB0 : 0 < B_bdry) (hK : 0 < K)
    (hτ_le : cornerTau0 k δ c₀ L_lip M ≤ K / δ)
    (hu_s : ContDiff ℝ 2 u_s) (hmeas : AEStronglyMeasurable f volume)
    (hpde : ∀ x ∈ boxSetND e3 L, Δ u_s x + (k : ℂ) ^ 2 * u_s x = -f x)
    (hsupp_oct : ∀ x ∈ boxSetND e3 L, x ∉ octant3D → f x = 0)
    (hsupp_box : ∀ x ∈ octant3D, x ∉ boxSetND e3 L → f x = 0)
    (hlip : ∀ x ∈ cornerCube δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖)
    (hbdd : ∀ x ∈ octant3D, ‖f x‖ ≤ M)
    (htrace : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), |s| = L / 2 → y ∈ boxCube 2 L →
      ‖u_s (boxPoint e3 j s y)‖ + ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ ≤ B_bdry)
    (hB_lt : B_bdry < c₀ / (1440 * L ^ 2 * (2 + |k|))) :
    δ ≤ (1 + Real.sqrt 3 * L / 2) * K /
      Real.log (c₀ / (1440 * L ^ 2 * (2 + |k|) * B_bdry)) := by
  have hlb := corner_boundary_trace_lower_bound_3D hL hδ hc₀ hq₀ hL_lip hM hB0.le hu_s hmeas
    hpde hsupp_oct hsupp_box hlip hbdd htrace
  have hτ_pos : 0 < cornerTau0 k δ c₀ L_lip M :=
    lt_of_lt_of_le (by norm_num) (cornerTau0_ge_one k δ c₀ L_lip M)
  have hτ1 : 1 ≤ cornerTau0 k δ c₀ L_lip M := cornerTau0_ge_one k δ c₀ L_lip M
  set τ := cornerTau0 k δ c₀ L_lip M
  have hpoly : τ ^ 3 * (1 + τ + |k|) ≤ 120 * (2 + |k|) * Real.exp τ := by
    have h1 : τ ^ 3 * (1 + τ + |k|) ≤ (2 + |k|) * τ ^ 4 := by
      have : 1 + τ + |k| ≤ (2 + |k|) * τ := by nlinarith [abs_nonneg k]
      nlinarith [pow_nonneg hτ_pos.le 3]
    have h2 : τ ^ 4 ≤ τ ^ 5 := by nlinarith [pow_nonneg hτ_pos.le 4]
    have h3 : τ ^ 5 ≤ 120 * Real.exp τ := by linarith [pow_five_div_120_le_exp hτ_pos.le]
    nlinarith [abs_nonneg k]
  have hcb : c₀ ≤ (1440 * L ^ 2 * (2 + |k|) * B_bdry) *
      Real.exp ((1 + Real.sqrt 3 * L / 2) * τ) := by
    unfold explicitCornerTraceLB at hlb; dsimp only at hlb
    have hden_pos : 0 < 12 * L ^ 2 * τ ^ 3 * (1 + τ + |k|) *
        Real.exp (Real.sqrt 3 * L * τ / 2) := by positivity
    rw [div_le_iff₀ hden_pos] at hlb
    have hmul : 12 * L ^ 2 * (τ ^ 3 * (1 + τ + |k|)) * Real.exp (Real.sqrt 3 * L * τ / 2) ≤
        1440 * L ^ 2 * (2 + |k|) * Real.exp ((1 + Real.sqrt 3 * L / 2) * τ) := by
      calc 12 * L ^ 2 * (τ ^ 3 * (1 + τ + |k|)) * Real.exp (Real.sqrt 3 * L * τ / 2)
          ≤ 12 * L ^ 2 * (120 * (2 + |k|) * Real.exp τ) * Real.exp (Real.sqrt 3 * L * τ / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity))
              (Real.exp_pos _).le
        _ = 1440 * L ^ 2 * (2 + |k|) * (Real.exp τ * Real.exp (Real.sqrt 3 * L * τ / 2)) := by
            ring
        _ = 1440 * L ^ 2 * (2 + |k|) * Real.exp ((1 + Real.sqrt 3 * L / 2) * τ) := by
            rw [← Real.exp_add]; congr 2; ring
    have := mul_le_mul_of_nonneg_left hmul hB0.le
    linarith
  have hlog_pos : 0 < Real.log (c₀ / (1440 * L ^ 2 * (2 + |k|) * B_bdry)) := by
    refine Real.log_pos ((one_lt_div (by positivity)).mpr ?_)
    have := (lt_div_iff₀ (by positivity : 0 < 1440 * L ^ 2 * (2 + |k|))).mp hB_lt
    linarith
  have hlog_le : Real.log (c₀ / (1440 * L ^ 2 * (2 + |k|) * B_bdry)) ≤
      (1 + Real.sqrt 3 * L / 2) * (K / δ) := by
    have hdiv : c₀ / (1440 * L ^ 2 * (2 + |k|) * B_bdry) ≤
        Real.exp ((1 + Real.sqrt 3 * L / 2) * τ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc Real.log (c₀ / (1440 * L ^ 2 * (2 + |k|) * B_bdry))
        ≤ Real.log (Real.exp ((1 + Real.sqrt 3 * L / 2) * τ)) :=
          Real.log_le_log (by positivity) hdiv
      _ = (1 + Real.sqrt 3 * L / 2) * τ := Real.log_exp _
      _ ≤ (1 + Real.sqrt 3 * L / 2) * (K / δ) := mul_le_mul_of_nonneg_left hτ_le (by positivity)
  rw [le_div_iff₀ hlog_pos]
  have := mul_le_mul_of_nonneg_right hlog_le hδ.le
  have hsimp : (1 + Real.sqrt 3 * L / 2) * (K / δ) * δ = (1 + Real.sqrt 3 * L / 2) * K := by
    field_simp [hδ.ne']
  linarith

end SingleFarFieldShapeStability3D

/-! ## Section 4: AH22 Capstone -/

/-- **AH22 Capstone (`explicit_single_far_field_shape_stability_3D_capstone`):**
1. Exact anisotropic 3D octant Laplace integral and `ε`-uniform `2 / (3 τ³)` lower bound.
2. Exact extreme-corner isolation for every distinct pair of 3D cuboids (`cuboid_isolation_3D`)
   and 2D rectangles (`rect_isolation_2D`).
3. Explicit closed-form single-far-field cuboid shape stability (no Lambert `W`) and
   single-far-field uniqueness corollary (`D₁ = D₂`).
4. Explicit single-log boundary-Cauchy shape stability. -/
theorem explicit_single_far_field_shape_stability_3D_capstone :
    (∀ {ε k τ : ℝ}, 0 < ε → ε ≤ 1 → 0 < τ → |k| ≤ τ →
      2 / (3 * τ ^ 3) ≤ ‖∫ x in octant3D, anisoCornerCgoWave ε k τ x‖) ∧
    (∀ {D₁ D₂ : Cuboid3D} {R : ℝ}, 0 < R →
      cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R →
      cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R →
      0 < cuboidDist D₁ D₂ →
      ∃ (E₁ E₂ : Cuboid3D) (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧
        ‖x₀‖ ≤ Real.sqrt 3 * R ∧
        cuboidSet E₁ ⊆ shiftedOctant3D x₀ U ∧
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide E₁)) ⊆ cuboidSet E₁ ∧
        (∀ x ∈ cuboidSet E₂,
          cuboidDist D₁ D₂ ≤ (U.symm (x - x₀)) 0 ∧
          -2 * R ≤ (U.symm (x - x₀)) 1 ∧ -2 * R ≤ (U.symm (x - x₀)) 2)) ∧
    (∀ {D₁ D₂ : Rect2D}, 0 < rectDist D₁ D₂ →
      ∃ (E₁ E₂ : Rect2D) (j : Fin 2),
        ((E₁ = D₁ ∧ E₂ = D₂) ∨ (E₁ = D₂ ∧ E₂ = D₁)) ∧
        (rectDist D₁ D₂ ≤ E₂.lo j - E₁.lo j ∨ rectDist D₁ D₂ ≤ E₁.hi j - E₂.hi j)) ∧
    (∀ {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ} {q₀ : ℂ},
      0 < k → 0 < R → 0 < h_min → 0 < c₀ → c₀ ≤ ‖q₀‖ → 0 ≤ L_lip → 0 ≤ M₁ → 0 ≤ M₂ →
      cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R →
      cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R →
      h_min ≤ cuboidMinSide D₁ → h_min ≤ cuboidMinSide D₂ →
      ∀ (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
        (u₁ u₂ : LInfR3 (Metric.closedBall (0 : R3) R)),
      0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) →
      (∀ x ∉ cuboidSet D₁, (η₁ : L2R 3) x = 0) →
      (∀ x ∉ cuboidSet D₂, (η₂ : L2R 3) x = 0) →
      (∀ x ∈ cuboidSet D₁, ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x‖ ≤ M₁) →
      (∀ x ∈ cuboidSet D₂, ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x‖ ≤ M₂) →
      (∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖) →
      (∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖) →
      (∀ ω : R3, ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff) →
      0 < ε_ff →
      ε_ff < shapeStabCMin c₀
        ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) →
      cuboidDist D₁ D₂ ≤
        (shapeStabKExp k R * twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 4) ^
          (1 / 16 : ℝ) / (Real.log (shapeStabCMin c₀
            ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
              (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) / ε_ff)) ^ (1 / 16 : ℝ)) ∧
    (∀ {k L δ c₀ L_lip M B_bdry K : ℝ} {q₀ : ℂ} {f u_s : R3 → ℂ},
      0 < L → 0 < δ → 0 < c₀ → c₀ ≤ ‖q₀‖ → 0 ≤ L_lip → 0 ≤ M → 0 < B_bdry → 0 < K →
      cornerTau0 k δ c₀ L_lip M ≤ K / δ → ContDiff ℝ 2 u_s → AEStronglyMeasurable f volume →
      (∀ x ∈ boxSetND e3 L, Δ u_s x + (k : ℂ) ^ 2 * u_s x = -f x) →
      (∀ x ∈ boxSetND e3 L, x ∉ octant3D → f x = 0) →
      (∀ x ∈ octant3D, x ∉ boxSetND e3 L → f x = 0) →
      (∀ x ∈ cornerCube δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖) →
      (∀ x ∈ octant3D, ‖f x‖ ≤ M) →
      (∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), |s| = L / 2 → y ∈ boxCube 2 L →
        ‖u_s (boxPoint e3 j s y)‖ + ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ ≤ B_bdry) →
      B_bdry < c₀ / (1440 * L ^ 2 * (2 + |k|)) →
      δ ≤ (1 + Real.sqrt 3 * L / 2) * K /
        Real.log (c₀ / (1440 * L ^ 2 * (2 + |k|) * B_bdry))) :=
  ⟨fun hε hε1 hτ hkτ => norm_integral_octant3D_anisoCornerCgoWave_ge hε hε1 hτ hkτ,
   fun hR h1 h2 hd => cuboid_isolation_3D hR h1 h2 hd,
   fun hd => rect_isolation_2D hd,
   fun hk hR hh hc₀ hq₀ hLl hM₁ hM₂ hD1R hD2R hs1 hs2 η₁ η₂ u₁ u₂ hCp hu1 hu2 hb1 hb2 hl1 hl2
     hf hε0 hεlt =>
     explicit_single_farField_cuboid_stability_3D hk hR hh hc₀ hq₀ hLl hM₁ hM₂ hD1R hD2R hs1 hs2
       η₁ η₂ u₁ u₂ hCp hu1 hu2 hb1 hb2 hl1 hl2 hf hε0 hεlt,
   fun hL hδ hc₀ hq₀ hLl hM hB0 hK hτl hu hm hp ho hb hl hbd ht hBlt =>
     explicit_boundary_cauchy_single_log_3D hL hδ hc₀ hq₀ hLl hM hB0 hK hτl hu hm hp ho hb hl hbd
       ht hBlt⟩

end MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D
