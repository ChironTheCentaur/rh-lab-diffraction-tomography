/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D
public import MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
public import MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D

/-!
# Per-Corner Single-Far-Field Cuboid Stability (`1/8` Exponent) & Calderón Gradient Bridge (AH22b)

Strengthens `ExplicitSingleFarFieldShapeStability3D` (AH22) and
`LinearizedCalderon3DSharpStability` (AH20) with three publication-grade upgrades:

1. **Sharp 1-variable complex-sphere continuation (`φ = 0` fixed):**
   - `norm_farFieldComplexExt3D_sub_sphereComplexMap_zero_le` applies Hadamard's three-lines
     theorem in the single polar variable `θ` at fixed `φ = 0`, reducing the Paley–Wiener
     growth factor from `exp(3 k R exp(2 s))` (`O(τ⁴)`) to `exp(3 k R exp s)` (`O(τ²)`)
     and doubling the explicit single-logarithmic stability exponent from `1/16` to **`1/8`**.
2. **Per-corner contrast non-vanishing & physical Lippmann–Schwinger PDE instantiation:**
   - `explicit_single_farField_cuboid_stability_3D_perCorner` replaces the shared global `q₀`
     hypothesis of AH22 with an independent per-corner value `∃ q₀, c₀ ≤ ‖q₀‖ ∧ ...` restricted
     strictly to extreme corners (`cuboidSet Dⱼ ⊆ shiftedOctant3D x₀ U`), eliminating both the
     unphysical shared-phase restriction and interior nodal-zero obstructions.
   - `single_farField_cuboid_uniqueness_3D_perCorner`: per-corner uniqueness (`D₁ = D₂`).
   - `explicit_single_farField_cuboid_stability_3D_lippmannSchwinger`: direct instantiation on
     actual Lippmann–Schwinger PDE total fields `totalField k ... η₁ θ_inc` and
     `totalField k ... η₂ θ_inc`.
3. **Linearized 3D Calderón `L²(Q_L)` gradient-norm operator bridge:**
   - `integral_grad_caldCgo_sq_le` proves
     `∫_{Q_L} ∑_j ‖∂_j u_m‖² ≤ L³ (‖ξ‖² / 2) exp(L ‖ξ‖ / 2)` for both harmonic CGO modes
     `u₁, u₂` (`caldVec1ND`, `caldVec2ND`), and
     `linearized_calderon_3d_opt_log_stability_from_gradNorm` derives the optimal `-α`
     logarithmic stability bound directly from the bilinear gradient-norm operator bound
     `‖∫_{Q_L} δγ ∇u₁ · ∇u₂‖ ≤ δ_op * ‖∇u₁‖_{L²(Q_L)} * ‖∇u₂‖_{L²(Q_L)}`.
4. **Capstone:** `redteam_publication_upgrades_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D

open MeasureTheory FourierTransform Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence (L2R SupportedL2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (ComplexVec3 evalR cgoAlpha contrastExt memLp_two_contrastExt)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D
open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D
open MathlibExt.Analysis.Scattering.ExplicitSingleFarFieldShapeStability3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D (totalField)
open MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability

/-! ## Section 1: Sharp 1-variable complex-sphere continuation (`φ = 0`) -/

section SharpSphereContinuation

/-- **Sharp 1-variable continuation at fixed real azimuth `φ = 0`:**
reduces the strip growth from `3 exp(2 s)` to `3 exp s`, halving the exponent in `τ`. -/
theorem norm_farFieldComplexExt3D_sub_sphereComplexMap_zero_le (k : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {ε s : ℝ} (hs : 0 < s)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε)
    {θ : ℂ} (hθ : |θ.im| ≤ s) :
    ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap b 0 θ) -
        farFieldComplexExt3D k η₂ u₂ (sphereComplexMap b 0 θ)‖ ≤
      ε ^ (1 - |θ.im| / s) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) *
          Real.exp (|k| * R * (3 * Real.exp s))) ^ (|θ.im| / s) := by
  set C₁ : ℝ := (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
    ‖(η₁ : L2R 3)‖ * ‖u₁‖
  set C₂ : ℝ := (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
    ‖(η₂ : L2R 3)‖ * ‖u₂‖
  set f : ℂ → ℂ := fun t =>
    farFieldComplexExt3D k η₁ u₁ (sphereComplexMap b 0 t) -
      farFieldComplexExt3D k η₂ u₂ (sphereComplexMap b 0 t)
  have hf : Differentiable ℂ f :=
    (differentiable_farFieldComplexExt3D_comp k hR hXsub η₁ u₁ b _
      (differentiable_sphereCoords_snd 0)).sub
      (differentiable_farFieldComplexExt3D_comp k hR hXsub η₂ u₂ b _
        (differentiable_sphereCoords_snd 0))
  have hreal : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ ε := fun x => by
    change ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap b (0 : ℝ) (x : ℂ)) -
      farFieldComplexExt3D k η₂ u₂ (sphereComplexMap b (0 : ℝ) (x : ℂ))‖ ≤ ε
    rw [sphereComplexMap_ofReal, farFieldComplexExt3D_real, farFieldComplexExt3D_real]
    exact hfar _ (norm_sphereRealPoint b 0 x)
  have hstrip : ∀ t : ℂ, |t.im| ≤ s →
      ‖f t‖ ≤ (C₁ + C₂) * Real.exp (|k| * R * (3 * Real.exp s)) := by
    intro t ht
    have h1 := norm_farFieldComplexExt3D_le k hR hXsub η₁ u₁ (sphereComplexMap b 0 t)
    have h2 := norm_farFieldComplexExt3D_le k hR hXsub η₂ u₂ (sphereComplexMap b 0 t)
    have him : ‖(sphereComplexMap b 0 t).im‖ ≤ 3 * Real.exp s := by
      have h0 := norm_im_sphereComplexMap_le b 0 t
      simp only [Complex.zero_im, abs_zero, zero_add] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by norm_num))
    have hCnn : 0 ≤ C₁ + C₂ := by dsimp [C₁, C₂]; positivity
    calc ‖f t‖
        ≤ ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap b 0 t)‖ +
            ‖farFieldComplexExt3D k η₂ u₂ (sphereComplexMap b 0 t)‖ := norm_sub_le _ _
      _ ≤ C₁ * Real.exp (|k| * R * ‖(sphereComplexMap b 0 t).im‖) +
            C₂ * Real.exp (|k| * R * ‖(sphereComplexMap b 0 t).im‖) := add_le_add h1 h2
      _ = (C₁ + C₂) * Real.exp (|k| * R * ‖(sphereComplexMap b 0 t).im‖) := by ring
      _ ≤ (C₁ + C₂) * Real.exp (|k| * R * (3 * Real.exp s)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him (by positivity))) hCnn
  have hres := norm_le_of_real_line_of_strip hf hs hreal hstrip hθ
  have hCsum : C₁ + C₂ = (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
      (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) := by dsimp [C₁, C₂]; ring
  simpa only [f, hCsum] using hres

/-- Sharp explicit exponent constant `1 + 2 √3 R + 3 k R (1 + 2 / k)²` for the `1/8` single-log
cuboid shape stability rate. -/
def shapeStabKExpSharp (k R : ℝ) : ℝ :=
  1 + 2 * Real.sqrt 3 * R + 3 * k * R * (1 + 2 / k) ^ 2

private theorem farField_cgo_diff_upper_bound_sharp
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
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  obtain ⟨t, htdef⟩ : ∃ x : ℝ, x = Real.arsinh (τ / k) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [htdef]; exact Real.arsinh_pos_iff.mpr (div_pos hτ_pos hk)
  obtain ⟨s, hsdef⟩ : ∃ x : ℝ, x = 2 * t := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hsdef]; linarith
  obtain ⟨θ, hθdef⟩ : ∃ z : ℂ, z = -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ) := ⟨_, rfl⟩
  have hθ_im : |θ.im| = t := by
    have : θ.im = -t := by rw [hθdef]; simp
    rw [this, abs_neg, abs_of_pos ht_pos]
  have hcont := norm_farFieldComplexExt3D_sub_sphereComplexMap_zero_le k hR Subset.rfl η₁ η₂ u₁ u₂
    ((anisoCornerBasis3D ε).map U) hs_pos hfar (θ := θ) (by rw [hθ_im, hsdef]; linarith)
  have hratio : |θ.im| / s = 1 / 2 := by rw [hθ_im, hsdef]; field_simp [ht_pos.ne']
  rw [hratio, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcont
  have hexp_s : Real.exp s ≤ (1 + 2 / k) ^ 2 * τ ^ 2 := by
    have h1 : Real.exp t ≤ (1 + 2 / k) * τ := by
      rw [htdef, Real.exp_arsinh]
      have hsq : Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + τ / k :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [div_nonneg hτ_pos.le hk.le]⟩
      have h2tk : 2 * τ / k = τ / k + τ / k := by ring
      have hle : τ / k + Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + 2 * τ / k := by linarith
      exact hle.trans (by
        have he : (1 + 2 / k) * τ = τ + 2 * τ / k := by ring
        rw [he]; linarith [hτ_ge_one])
    have h2 : Real.exp s = Real.exp t ^ 2 := by
      rw [hsdef, show 2 * t = ((2 : ℕ) : ℝ) * t by push_cast; ring, Real.exp_nat_mul]
    rw [h2]; exact (pow_le_pow_left₀ (Real.exp_pos t).le h1 2).trans_eq (by rw [mul_pow])
  have hcont' : ‖farFieldComplexExt3D k η₁ u₁
        (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ) -
      farFieldComplexExt3D k η₂ u₂
        (sphereComplexMap ((anisoCornerBasis3D ε).map U) 0 θ)‖ ≤
      ε_ff ^ (1 / 2 : ℝ) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ) := by
    refine hcont.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε0.le _))
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [abs_of_pos hk]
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

private theorem cuboid_stability_algebraic_invert_sharp
    {d k R c₀ C_PW C_min K_exp K_tau ε_ff τ : ℝ}
    (_hk : 0 < k) (hR : 0 < R) (hc₀ : 0 < c₀) (hCPW_pos : 0 < C_PW) (hCmin_pos : 0 < C_min)
    (hKexp_pos : 0 < K_exp) (_hKtau_pos : 0 < K_tau) (hε0 : 0 < ε_ff)
    (hlog_pos : 0 < Real.log (C_min / ε_ff)) (hd_pos : 0 < d) (hτ_ge_one : 1 ≤ τ)
    (hCmin : C_min = shapeStabCMin c₀ C_PW) (hKexp : K_exp = shapeStabKExpSharp k R)
    (hτdef : τ = K_tau / d ^ 4)
    (hcomb : c₀ / (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ≤
      ε_ff ^ (1 / 2 : ℝ) * (C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ)) :
    d ≤ (K_exp * K_tau ^ 2) ^ (1 / 8 : ℝ) / (Real.log (C_min / ε_ff)) ^ (1 / 8 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge_one
  set M_PW : ℝ := C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)
  have hMPW_pos : 0 < M_PW := mul_pos hCPW_pos (Real.exp_pos _)
  have hsq := pow_le_pow_left₀ (div_nonneg hc₀.le (by positivity)) hcomb 2
  have hrhs_sq : (ε_ff ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ)) ^ 2 = ε_ff * M_PW := by
    rw [mul_pow, ← Real.rpow_natCast (ε_ff ^ _), ← Real.rpow_natCast (M_PW ^ _),
      ← Real.rpow_mul hε0.le, ← Real.rpow_mul hMPW_pos.le]
    norm_num
  rw [hrhs_sq] at hsq
  have habs := pow_six_le_720_mul_exp hτ_pos.le
  have hτ_le_τ2 : τ ≤ τ ^ 2 := by nlinarith
  have hden_le : τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
      Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2) ≤ 720 * Real.exp (K_exp * τ ^ 2) := by
    calc τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
            Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)
        ≤ (720 * Real.exp τ) * Real.exp (2 * Real.sqrt 3 * R * τ) *
            Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = 720 * Real.exp
            (τ + 2 * Real.sqrt 3 * R * τ + 3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ 720 * Real.exp (K_exp * τ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have h2 : 2 * Real.sqrt 3 * R * τ ≤ 2 * Real.sqrt 3 * R * τ ^ 2 :=
            mul_le_mul_of_nonneg_left hτ_le_τ2 (by positivity)
          rw [hKexp, shapeStabKExpSharp]
          have hdist : (1 + 2 * Real.sqrt 3 * R + 3 * k * R * (1 + 2 / k) ^ 2) * τ ^ 2 =
              τ ^ 2 + 2 * Real.sqrt 3 * R * τ ^ 2 + 3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2 := by ring
          linarith only [hτ_le_τ2, h2, hdist]
  have hexp_bd : C_min / ε_ff ≤ Real.exp (K_exp * τ ^ 2) := by
    have hsq' : c₀ ^ 2 ≤ ε_ff * (144 * Real.pi ^ 2 * C_PW) *
        (τ ^ 6 * Real.exp (2 * Real.sqrt 3 * R * τ) *
          Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) := by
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
        ε_ff * (103680 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 2) := by
      have hscale : ε_ff * (144 * Real.pi ^ 2 * C_PW) * (720 * Real.exp (K_exp * τ ^ 2)) =
          ε_ff * (103680 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 2) := by ring
      linarith only [hsq', hmul, hscale]
    have hdiv_pos : 0 < 103680 * Real.pi ^ 2 * C_PW * ε_ff :=
      mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hCPW_pos) hε0
    rw [hCmin, shapeStabCMin, div_div, div_le_iff₀ hdiv_pos]
    have hcomm : Real.exp (K_exp * τ ^ 2) * (103680 * Real.pi ^ 2 * C_PW * ε_ff) =
        ε_ff * (103680 * Real.pi ^ 2 * C_PW) * Real.exp (K_exp * τ ^ 2) := by ring
    linarith only [hsq'', hcomm]
  have hlog_le : Real.log (C_min / ε_ff) ≤ K_exp * K_tau ^ 2 / d ^ 8 := by
    have h1 : Real.log (C_min / ε_ff) ≤ K_exp * τ ^ 2 := by
      calc Real.log (C_min / ε_ff)
          ≤ Real.log (Real.exp (K_exp * τ ^ 2)) :=
            Real.log_le_log (div_pos hCmin_pos hε0) hexp_bd
        _ = K_exp * τ ^ 2 := Real.log_exp _
    rw [hτdef, div_pow, show (d ^ 4) ^ 2 = d ^ 8 by ring] at h1
    have hmul_eq : K_exp * (K_tau ^ 2 / d ^ 8) = K_exp * K_tau ^ 2 / d ^ 8 := by ring
    linarith only [h1, hmul_eq]
  have hd8 : d ^ 8 ≤ K_exp * K_tau ^ 2 / Real.log (C_min / ε_ff) := by
    rw [le_div_iff₀ hlog_pos]
    have h2 := (le_div_iff₀ (pow_pos hd_pos 8)).mp hlog_le
    have hcomm : d ^ 8 * Real.log (C_min / ε_ff) = Real.log (C_min / ε_ff) * d ^ 8 := by ring
    linarith only [h2, hcomm]
  have hnum_nn : 0 ≤ K_exp * K_tau ^ 2 := mul_nonneg hKexp_pos.le (sq_nonneg K_tau)
  have hrp := Real.rpow_le_rpow (pow_nonneg hd_pos.le 8) hd8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [← Real.rpow_natCast d 8, ← Real.rpow_mul hd_pos.le,
    show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one,
    Real.div_rpow hnum_nn hlog_pos.le] at hrp
  exact hrp

end SharpSphereContinuation

/-! ## Section 2: Per-corner single-far-field cuboid stability (`1/8` rate) & PDE instantiation -/

section PerCornerCuboidStability3D

private theorem restrict_cuboid_ind_integral {k R ε τ : ℝ} {x₀ : R3} {U : R3 ≃ₗᵢ[ℝ] R3}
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

private theorem cuboid_coord_abs_le {D : Cuboid3D} {R : ℝ}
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

/-- **Explicit per-corner single-far-field cuboid shape stability (3D, `1/8` single-log rate):**
strengthens AH22 by (i) allowing an independent complex corner value `q₀` (`‖q₀‖ ≥ c₀`) at each
extreme corner of `D₁` and `D₂` (matching physical incident plane-wave phases), (ii) restricting
the non-vanishing/Lipschitz hypotheses strictly to extreme corners (`cuboidSet Dⱼ ⊆ shiftedOctant3D
x₀ U`, immune to interior nodal zeros), and (iii) doubling the single-logarithmic stability
exponent from `1/16` to **`1/8`** with zero Lambert `W` functions. -/
theorem explicit_single_farField_cuboid_stability_3D_perCorner
    {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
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
      cuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      cuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff)
    (hε0 : 0 < ε_ff)
    (hε_lt : ε_ff < shapeStabCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖))) :
    cuboidDist D₁ D₂ ≤
      (shapeStabKExpSharp k R *
          twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2) ^ (1 / 8 : ℝ) /
        (Real.log (shapeStabCMin c₀
          ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) / ε_ff)) ^ (1 / 8 : ℝ) := by
  obtain ⟨d, hddef⟩ : ∃ x : ℝ, x = cuboidDist D₁ D₂ := ⟨_, rfl⟩
  obtain ⟨C_PW, hCPW⟩ : ∃ x : ℝ,
      x = (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖) := ⟨_, rfl⟩
  obtain ⟨C_min, hCmin⟩ : ∃ x : ℝ, x = shapeStabCMin c₀ C_PW := ⟨_, rfl⟩
  obtain ⟨K_exp, hKexp⟩ : ∃ x : ℝ, x = shapeStabKExpSharp k R := ⟨_, rfl⟩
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
  have hKexp_pos : 0 < K_exp := by rw [hKexp]; unfold shapeStabKExpSharp; positivity
  by_cases hd0 : d = 0
  · rw [← hddef, hd0, ← hMmax, ← hKexp, ← hKtau, ← hCPW, ← hCmin]
    exact div_nonneg (Real.rpow_nonneg (mul_nonneg hKexp_pos.le (sq_nonneg K_tau)) _)
      (Real.rpow_nonneg hlog_pos.le _)
  have hd_pos : 0 < d := lt_of_le_of_ne (by rw [hddef]; exact cuboidDist_nonneg D₁ D₂) (Ne.symm hd0)
  have hdR : d ≤ 2 * R := by
    rw [hddef]; unfold cuboidDist
    refine (Finset.sup'_le_iff _ _).mpr fun j _ => max_le ?_ ?_
    · exact (abs_sub (D₁.lo j) (D₂.lo j)).trans (by
        linarith [(cuboid_coord_abs_le hD1R j).1, (cuboid_coord_abs_le hD2R j).1])
    · exact (abs_sub (D₁.hi j) (D₂.hi j)).trans (by
        linarith [(cuboid_coord_abs_le hD1R j).2, (cuboid_coord_abs_le hD2R j).2])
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
  set ε : ℝ := min 1 (d / (8 * R))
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
  have hdiff_ge : c₀ / (3 * τ ^ 3) ≤
      ‖(∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₁ : L2R 3) y * (u₁ : R3 → ℂ) y) *
            shiftedAnisoCornerCgoWave x₀ U ε k τ y) -
        (∫ y in Metric.closedBall (0 : R3) R,
          ((k : ℂ) ^ 2 * (η₂ : L2R 3) y * (u₂ : R3 → ℂ) y) *
            shiftedAnisoCornerCgoWave x₀ U ε k τ y)‖ := by
    rw [restrict_cuboid_ind_integral D₁ η₁ u₁ hD1R hsupp1,
      restrict_cuboid_ind_integral D₂ η₂ u₂ hD2R hsupp2]
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hE1O hE1C hτ_ge1; rw [h2] at hE2S
      obtain ⟨q₀, hq₀, hlip_loc⟩ := hlip1 x₀ U hE1O hE1C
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
        exact (hddef.symm ▸ hlip_loc) x hx
      exact norm_integral_twoCuboid_diff_ge hR hd_pos hc₀ hq₀ hLl hMmax_nn hMmax_nn
        hD1R hD2R hE1O hE1C' hE2S' (hmeas_src η₁ u₁) (hmeas_src η₂ u₂) hlip1' hbd1' hbd2' hτ_ge1
    · rw [norm_sub_rev]
      rw [h1] at hE1O hE1C hτ_ge1; rw [h2] at hE2S
      obtain ⟨q₀, hq₀, hlip_loc⟩ := hlip2 x₀ U hE1O hE1C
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
        exact (hddef.symm ▸ hlip_loc) x hx
      exact norm_integral_twoCuboid_diff_ge hR hd_pos hc₀ hq₀ hLl hMmax_nn hMmax_nn
        hD2R hD1R hE1O hE1C' hE2S' (hmeas_src η₂ u₂) (hmeas_src η₁ u₁) hlip2' hbd2' hbd1' hτ_ge1
  have hup := farField_cgo_diff_upper_bound_sharp (ε := ε) (τ := τ) (x₀ := x₀) (U := U)
    η₁ η₂ u₁ u₂ hk hR hτ_ge_one hε0 hCpos hx0 hfar
  rw [← hCPW] at hup
  have hcomb : c₀ / (12 * Real.pi * τ ^ 3 * Real.exp (Real.sqrt 3 * R * τ)) ≤
      ε_ff ^ (1 / 2 : ℝ) * (C_PW * Real.exp (3 * k * R * (1 + 2 / k) ^ 2 * τ ^ 2)) ^ (1 / 2 : ℝ) :=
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
  exact cuboid_stability_algebraic_invert_sharp hk hR hc₀ hCPW_pos hCmin_pos hKexp_pos hKtau_pos
    hε0 hlog_pos hd_pos hτ_ge_one hCmin hKexp hτdef hcomb

/-- **Per-corner single-far-field cuboid uniqueness corollary:** distinct axis-aligned 3D cuboids
with nonzero per-corner contrast cannot share identical far-field amplitudes on `S²`. -/
theorem single_farField_cuboid_uniqueness_3D_perCorner
    {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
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
      cuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      cuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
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
      x = shapeStabKExpSharp k R *
        twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2 := ⟨_, rfl⟩
  have hCmin_pos : 0 < C_min := by rw [hCmin]; unfold shapeStabCMin; positivity
  have hM_pos : 0 < M := by
    rw [hMdef]; unfold shapeStabKExpSharp
    have hKtau_pos : 0 < twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) := by
      unfold twoCuboidKTau
      exact lt_of_lt_of_le (mul_pos (lt_max_of_lt_right zero_lt_one) (by positivity))
        (le_max_left _ _)
    exact mul_pos (by positivity) (sq_pos_of_pos hKtau_pos)
  set ε : ℝ := C_min * Real.exp (-(2 * M / cuboidDist D₁ D₂ ^ 8))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < C_min := by
    have hpos_d : 0 < 2 * M / cuboidDist D₁ D₂ ^ 8 := by positivity
    have : Real.exp (-(2 * M / cuboidDist D₁ D₂ ^ 8)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hbd := explicit_single_farField_cuboid_stability_3D_perCorner hk hR hh hc₀ hLl hM₁ hM₂
    hD1R hD2R hside1 hside2 η₁ η₂ u₁ u₂ hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2
    (fun ω hω => by rw [heq ω hω, sub_self, norm_zero]; exact hε_pos.le) hε_pos (hCmin ▸ hε_lt)
  have hlog : Real.log (C_min / ε) = 2 * M / cuboidDist D₁ D₂ ^ 8 := by
    dsimp [ε]
    rw [show C_min / (C_min * Real.exp (-(2 * M / cuboidDist D₁ D₂ ^ 8))) =
        Real.exp (2 * M / cuboidDist D₁ D₂ ^ 8) by
      rw [Real.exp_neg]; field_simp [hCmin_pos.ne', (Real.exp_pos _).ne'], Real.log_exp]
  rw [← hCmin, ← hMdef, hlog] at hbd
  have hp := pow_le_pow_left₀ (cuboidDist_nonneg D₁ D₂) hbd 8
  rw [div_pow, ← Real.rpow_natCast (M ^ _), ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul (by positivity),
    show (1 / 8 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hp
  have hsimp : M / (2 * M / cuboidDist D₁ D₂ ^ 8) = cuboidDist D₁ D₂ ^ 8 / 2 := by
    field_simp [hM_pos.ne', hd_pos.ne']
  rw [hsimp] at hp
  linarith [pow_pos hd_pos 8]

/-- **Physical Lippmann–Schwinger PDE instantiation:** applies
`explicit_single_farField_cuboid_stability_3D_perCorner` directly to the physical total fields
`u₁ = totalField k ... η₁ θ_inc` and `u₂ = totalField k ... η₂ θ_inc` generated by a single
incident plane wave in direction `θ_inc`. -/
theorem explicit_single_farField_cuboid_stability_3D_lippmannSchwinger
    {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ} (θ_inc : R3)
    (hk : 0 < k) (hR : 0 < R) (hh : 0 < h_min) (hc₀ : 0 < c₀)
    (hLl : 0 ≤ L_lip) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hD1R : cuboidSet D₁ ⊆ Metric.closedBall (0 : R3) R)
    (hD2R : cuboidSet D₂ ⊆ Metric.closedBall (0 : R3) R)
    (hside1 : h_min ≤ cuboidMinSide D₁) (hside2 : h_min ≤ cuboidMinSide D₂)
    (η₁ η₂ : SupportedL2 (Metric.closedBall (0 : R3) R) measurableSet_closedBall)
    (hCpos : 0 < (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc‖ +
          ‖(η₂ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc‖))
    (hsupp1 : ∀ x ∉ cuboidSet D₁, (η₁ : L2R 3) x = 0)
    (hsupp2 : ∀ x ∉ cuboidSet D₂, (η₂ : L2R 3) x = 0)
    (hbd1 : ∀ x ∈ cuboidSet D₁,
      ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
        (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc : R3 → ℂ) x‖ ≤ M₁)
    (hbd2 : ∀ x ∈ cuboidSet D₂,
      ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
        (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc : R3 → ℂ) x‖ ≤ M₂)
    (hlip1 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      cuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
          ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x *
            (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc : R3 → ℂ) x - q₀‖ ≤
            L_lip * ‖x - x₀‖)
    (hlip2 : ∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      cuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
      shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
      ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
        ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
          ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x *
            (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc : R3 → ℂ) x - q₀‖ ≤
            L_lip * ‖x - x₀‖)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc) ω -
        farFieldAmplitude3D k η₂ (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc) ω‖ ≤
        ε_ff)
    (hε0 : 0 < ε_ff)
    (hε_lt : ε_ff < shapeStabCMin c₀
      ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        (‖(η₁ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc‖ +
          ‖(η₂ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc‖))) :
    cuboidDist D₁ D₂ ≤
      (shapeStabKExpSharp k R *
          twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2) ^ (1 / 8 : ℝ) /
        (Real.log (shapeStabCMin c₀
          ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            (‖(η₁ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc‖ +
              ‖(η₂ : L2R 3)‖ * ‖totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc‖)) /
          ε_ff)) ^ (1 / 8 : ℝ) :=
  explicit_single_farField_cuboid_stability_3D_perCorner hk hR hh hc₀ hLl hM₁ hM₂ hD1R hD2R
    hside1 hside2 η₁ η₂
    (totalField k measurableSet_closedBall hR Subset.rfl η₁ θ_inc)
    (totalField k measurableSet_closedBall hR Subset.rfl η₂ θ_inc)
    hCpos hsupp1 hsupp2 hbd1 hbd2 hlip1 hlip2 hfar hε0 hε_lt

end PerCornerCuboidStability3D

/-! ## Section 3: Linearized 3D Calderón `L²(Q_L)` gradient-norm operator bridge -/

section CalderonGradientNormBridge3D

private theorem volume_boxSetND_real {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {L : ℝ} (hL : 0 < L) :
    volume.real (boxSetND b L) = L ^ d := by
  have hmp : MeasurePreserving (boxCoordEquiv b) volume volume :=
    b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin d))
  have hvol : volume (boxSetND b L) = ENNReal.ofReal (L ^ d) := by
    rw [← hmp.measure_preimage (measurableSet_boxSetND b L).nullMeasurableSet,
      preimage_boxCoordEquiv_boxSetND, volume_boxCube d hL.le]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg hL.le d)]

private theorem sum_norm_sq_evalRND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (ζ : ComplexVec d) :
    ∑ j : Fin d, ‖evalRND ζ (b j)‖ ^ 2 = ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2 := by
  have hpt : ∀ j : Fin d, ‖evalRND ζ (b j)‖ ^ 2 = ⟪ζ.re, b j⟫ ^ 2 + ⟪ζ.im, b j⟫ ^ 2 := fun j => by
    unfold evalRND
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hparseval : ∀ u : Rd d, ∑ j : Fin d, ⟪u, b j⟫ ^ 2 = ‖u‖ ^ 2 := fun u => by
    have h := b.sum_inner_mul_inner u u
    rw [real_inner_self_eq_norm_sq] at h
    calc ∑ j : Fin d, ⟪u, b j⟫ ^ 2
        = ∑ j : Fin d, ⟪u, b j⟫ * ⟪b j, u⟫ :=
          Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (b j) u, sq]
      _ = ‖u‖ ^ 2 := h
  simp_rw [hpt, Finset.sum_add_distrib, hparseval]

private theorem caldVec_norm_sq_sum (ξ : R3) :
    (‖(caldVec1ND (by norm_num : 3 ≤ 3) ξ).re‖ ^ 2 +
        ‖(caldVec1ND (by norm_num : 3 ≤ 3) ξ).im‖ ^ 2 = ‖ξ‖ ^ 2 / 2) ∧
    (‖(caldVec2ND (by norm_num : 3 ≤ 3) ξ).re‖ ^ 2 +
        ‖(caldVec2ND (by norm_num : 3 ≤ 3) ξ).im‖ ^ 2 = ‖ξ‖ ^ 2 / 2) := by
  have hβ : cgoBetaND ξ 0 ^ 2 = ‖ξ‖ ^ 2 / 4 := by
    unfold cgoBetaND; rw [Real.sq_sqrt (by positivity)]; ring
  have hα : cgoAlpha 0 0 = 0 := by unfold cgoAlpha; simp
  have hn2 : ‖cgoFrameND (by norm_num : 3 ≤ 3) ξ (idx2 (by norm_num : 3 ≤ 3))‖ = 1 :=
    (cgoFrameND (by norm_num : 3 ≤ 3) ξ).orthonormal.1 _
  constructor
  · unfold caldVec1ND cgoVec1ND
    simp only [hα, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, hn2, mul_one, mul_pow,
      sq_abs, hβ]
    ring
  · unfold caldVec2ND negCVecND cgoVec2ND
    simp only [hα, zero_smul, add_zero, norm_neg, norm_smul, Real.norm_eq_abs, hn2, mul_one,
      mul_pow, sq_abs, hβ]
    ring

/-- **Exact `L²(Q_L)` gradient-energy bound for both 3D harmonic Calderón CGO modes:**
`∫_{Q_L} ∑_j ‖∂_j u_m‖² ≤ L³ (‖ξ‖² / 2) exp(L ‖ξ‖ / 2)` for `m = 1, 2`. -/
theorem integral_grad_caldCgo_sq_le (ξ : R3) {L : ℝ} (hL : 0 < L) :
    let b := cgoFrameND (by norm_num : 3 ≤ 3) ξ
    let ζ₁ := caldVec1ND (by norm_num : 3 ≤ 3) ξ
    let ζ₂ := caldVec2ND (by norm_num : 3 ≤ 3) ξ
    (∫ x in boxSetND b L, ∑ j : Fin 3,
        ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ₁ y)) x‖ ^ 2 ≤
      L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) ∧
    (∫ x in boxSetND b L, ∑ j : Fin 3,
        ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ₂ y)) x‖ ^ 2 ≤
      L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) := by
  intro b ζ₁ ζ₂
  have hgen : ∀ (ζ : ComplexVec 3),
      ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2 = ‖ξ‖ ^ 2 / 2 →
      (∀ x ∈ boxSetND b L, ⟪ζ.im, x⟫ ≤ L * ‖ξ‖ / 4) →
      ∫ x in boxSetND b L, ∑ j : Fin 3,
          ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2 ≤
        L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) := by
    intro ζ hns him
    have hsum_eq : ∀ x : R3,
        ∑ j : Fin 3, ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2 =
          (‖ξ‖ ^ 2 / 2) * Real.exp (2 * ⟪ζ.im, x⟫) := by
      intro x
      have hterm : ∀ j : Fin 3,
          ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2 =
            ‖evalRND ζ (b j)‖ ^ 2 * Real.exp (2 * ⟪ζ.im, x⟫) := fun j => by
        rw [dirDeriv_cgoExpNeg b j ζ x, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          mul_pow, Complex.norm_exp]
        have hre : (-Complex.I * evalRND ζ x).re = ⟪ζ.im, x⟫ := by
          unfold evalRND; simp [mul_add, mul_left_comm Complex.I]
        rw [hre, ← Real.exp_nat_mul, Nat.cast_ofNat]
      simp_rw [hterm, ← Finset.sum_mul, sum_norm_sq_evalRND b ζ, hns]
    have hpt : ∀ x ∈ boxSetND b L,
        ∑ j : Fin 3, ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2 ≤
          (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) := by
      intro x hx
      rw [hsum_eq x]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [him x hx])) (by positivity)
    have hcont : Continuous (fun x : R3 => ∑ j : Fin 3,
        ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2) := by
      simp_rw [hsum_eq]
      exact continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
    have hfin : volume (boxSetND b L) ≠ ⊤ := by
      have hmp : MeasurePreserving (boxCoordEquiv b) volume volume :=
        b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3))
      rw [← hmp.measure_preimage (measurableSet_boxSetND b L).nullMeasurableSet,
        preimage_boxCoordEquiv_boxSetND, volume_boxCube 3 hL.le]
      exact ENNReal.ofReal_ne_top
    have hint_lhs : IntegrableOn (fun x : R3 => ∑ j : Fin 3,
        ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2)
        (boxSetND b L) volume := by
      have hsub : boxSetND b L ⊆
          boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
        intro x hx
        refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
        rw [boxCoordEquiv_apply]
        have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
          ext j; rw [b.repr_apply_apply]
        rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
      have hK : IsCompact
          (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).image
          (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))
      exact (hcont.continuousOn.integrableOn_compact hK).mono_set hsub
    calc ∫ x in boxSetND b L, ∑ j : Fin 3,
            ‖dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x‖ ^ 2
        ≤ ∫ _x in boxSetND b L, (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) :=
          setIntegral_mono_on hint_lhs (integrableOn_const (hs := hfin))
            (measurableSet_boxSetND b L) hpt
      _ = volume.real (boxSetND b L) * ((‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) := by
          rw [volume_boxSetND_real b hL]; ring
  have hβ0 : cgoBetaND ξ 0 = ‖ξ‖ / 2 := by
    unfold cgoBetaND
    rw [zero_pow two_ne_zero, zero_add,
      show ‖ξ‖ ^ 2 / 4 = (‖ξ‖ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hns := caldVec_norm_sq_sum ξ
  constructor
  · refine hgen ζ₁ hns.1 fun x hx => ?_
    have hcoord := hx (idx2 (by norm_num : 3 ≤ 3))
    change ⟪cgoBetaND ξ 0 • b (idx2 (by norm_num : 3 ≤ 3)), x⟫ ≤ L * ‖ξ‖ / 4
    rw [real_inner_smul_left, hβ0]
    nlinarith [hcoord.2, norm_nonneg ξ]
  · refine hgen ζ₂ hns.2 fun x hx => ?_
    have hcoord := hx (idx2 (by norm_num : 3 ≤ 3))
    change ⟪-(cgoBetaND ξ 0 • b (idx2 (by norm_num : 3 ≤ 3))), x⟫ ≤ L * ‖ξ‖ / 4
    rw [inner_neg_left, real_inner_smul_left, hβ0]
    nlinarith [hcoord.1, norm_nonneg ξ]

/-- **Sharp linearized 3D Calderón `-α` log-stability from genuine `L²(Q_L)` gradient norms:**
closes the operator-norm hypothesis gap in AH20 by deriving
`linearized_calderon_3d_opt_log_stability` directly from
`‖∫_{Q_L} δγ ∇u₁ · ∇u₂‖ ≤ δ_op * ‖∇u₁‖_{L²(Q_L)} * ‖∇u₂‖_{L²(Q_L)}`. -/
theorem linearized_calderon_3d_opt_log_stability_from_gradNorm
    {X : Set R3} (hX : MeasurableSet X) {R L α S_H δ_op : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ0 : 0 < δ_op)
    (hδ1 : δ_op ≤ Real.exp (-1)) (δγ : LInfR3 X)
    (hop : ∀ ξ : R3,
      let b := cgoFrameND (by norm_num : 3 ≤ 3) ξ
      let u₁ : R3 → ℂ := fun y => Complex.exp (-Complex.I * evalRND (caldVec1ND (by norm_num) ξ) y)
      let u₂ : R3 → ℂ := fun y => Complex.exp (-Complex.I * evalRND (caldVec2ND (by norm_num) ξ) y)
      ‖∫ x in boxSetND b L, contrastExt X δγ x *
          ∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x‖ ≤
        δ_op * Real.sqrt (∫ x in boxSetND b L, ∑ j : Fin 3, ‖dirDeriv b j u₁ x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND b L, ∑ j : Fin 3, ‖dirDeriv b j u₂ x‖ ^ 2))
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub δγ).toLp (contrastExt X δγ)‖ ≤
      caldLinLogConst L α S_H * (Real.log δ_op⁻¹) ^ (-α) := by
  have hL : 0 < L := by linarith
  refine linearized_calderon_3d_opt_log_stability hX hR hXsub hRL hα hSH hδ0 hδ1 δγ ?_
    hsob_int hsob_le
  intro ξ
  have hg := integral_grad_caldCgo_sq_le ξ hL
  have hBnn : 0 ≤ L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) := by positivity
  have hs1 : Real.sqrt (∫ x in boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L,
      ∑ j : Fin 3, ‖dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
        (fun y => Complex.exp (-Complex.I * evalRND (caldVec1ND (by norm_num) ξ) y)) x‖ ^ 2) ≤
      Real.sqrt (L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) :=
    Real.sqrt_le_sqrt hg.1
  have hs2 : Real.sqrt (∫ x in boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L,
      ∑ j : Fin 3, ‖dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
        (fun y => Complex.exp (-Complex.I * evalRND (caldVec2ND (by norm_num) ξ) y)) x‖ ^ 2) ≤
      Real.sqrt (L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) :=
    Real.sqrt_le_sqrt hg.2
  have hprod : Real.sqrt (L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) *
      Real.sqrt (L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) =
      L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) := Real.mul_self_sqrt hBnn
  calc _ ≤ _ := hop ξ
    _ ≤ δ_op * Real.sqrt (L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) *
          Real.sqrt (L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ0.le
    _ = δ_op * L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2) := by
        rw [mul_assoc, hprod]; ring

end CalderonGradientNormBridge3D

/-! ## Section 4: Capstone -/

/-- **AH22b Capstone (`redteam_publication_upgrades_3D_capstone`):**
1. Per-corner explicit single-logarithmic (`1/8` exponent) single-far-field cuboid shape stability
   (immune to distinct corner phases and interior nodal zeros, zero Lambert `W`).
2. Per-corner single-far-field cuboid uniqueness (`D₁ = D₂`).
3. Direct physical Lippmann–Schwinger PDE instantiation with `totalField`.
4. Linearized 3D Calderón optimal `-α` log-stability directly from `L²(Q_L)` gradient norms. -/
theorem redteam_publication_upgrades_3D_capstone :
    (∀ {D₁ D₂ : Cuboid3D} {k R h_min c₀ L_lip M₁ M₂ ε_ff : ℝ},
      0 < k → 0 < R → 0 < h_min → 0 < c₀ → 0 ≤ L_lip → 0 ≤ M₁ → 0 ≤ M₂ →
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
        cuboidSet D₁ ⊆ shiftedOctant3D x₀ U →
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)) ⊆ cuboidSet D₁ →
        ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
          ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₁)),
            ‖(k : ℂ) ^ 2 * (η₁ : L2R 3) x * (u₁ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖) →
      (∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
        cuboidSet D₂ ⊆ shiftedOctant3D x₀ U →
        shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)) ⊆ cuboidSet D₂ →
        ∃ q₀ : ℂ, c₀ ≤ ‖q₀‖ ∧
          ∀ x ∈ shiftedCornerCube x₀ U (min (cuboidDist D₁ D₂) (cuboidMinSide D₂)),
            ‖(k : ℂ) ^ 2 * (η₂ : L2R 3) x * (u₂ : R3 → ℂ) x - q₀‖ ≤ L_lip * ‖x - x₀‖) →
      (∀ ω : R3, ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε_ff) →
      0 < ε_ff →
      ε_ff < shapeStabCMin c₀
        ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) →
      cuboidDist D₁ D₂ ≤
        (shapeStabKExpSharp k R *
            twoCuboidKTau k R h_min c₀ L_lip (max M₁ M₂) (max M₁ M₂) ^ 2) ^ (1 / 8 : ℝ) /
          (Real.log (shapeStabCMin c₀
            ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
              (‖(η₁ : L2R 3)‖ * ‖u₁‖ + ‖(η₂ : L2R 3)‖ * ‖u₂‖)) / ε_ff)) ^ (1 / 8 : ℝ)) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {R L α S_H δ_op : ℝ}
      (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R), 2 * R < L → 0 < α → 0 ≤ S_H →
      0 < δ_op → δ_op ≤ Real.exp (-1) → ∀ (δγ : LInfR3 X),
      (∀ ξ : R3,
        let b := cgoFrameND (by norm_num : 3 ≤ 3) ξ
        let u₁ : R3 → ℂ := fun y =>
          Complex.exp (-Complex.I * evalRND (caldVec1ND (by norm_num) ξ) y)
        let u₂ : R3 → ℂ := fun y =>
          Complex.exp (-Complex.I * evalRND (caldVec2ND (by norm_num) ξ) y)
        ‖∫ x in boxSetND b L, contrastExt X δγ x *
            ∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x‖ ≤
          δ_op * Real.sqrt (∫ x in boxSetND b L, ∑ j : Fin 3, ‖dirDeriv b j u₁ x‖ ^ 2) *
            Real.sqrt (∫ x in boxSetND b L, ∑ j : Fin 3, ‖dirDeriv b j u₂ x‖ ^ 2)) →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ‖(memLp_two_contrastExt hX hR hXsub δγ).toLp (contrastExt X δγ)‖ ≤
        caldLinLogConst L α S_H * (Real.log δ_op⁻¹) ^ (-α)) :=
  ⟨fun hk hR hh hc₀ hLl hM₁ hM₂ hD1R hD2R hs1 hs2 η₁ η₂ u₁ u₂ hC hsu1 hsu2 hbd1 hbd2 hlip1 hlip2
      hfar hε0 hεlt =>
    explicit_single_farField_cuboid_stability_3D_perCorner hk hR hh hc₀ hLl hM₁ hM₂ hD1R hD2R
      hs1 hs2 η₁ η₂ u₁ u₂ hC hsu1 hsu2 hbd1 hbd2 hlip1 hlip2 hfar hε0 hεlt,
   fun {_} hX {_ _ _ _ _} hR hXsub hRL hα hSH hδ0 hδ1 δγ hop hsi hsl =>
    linearized_calderon_3d_opt_log_stability_from_gradNorm hX hR hXsub hRL hα hSH hδ0 hδ1 δγ hop
      hsi hsl⟩

end MathlibExt.Analysis.Scattering.SingleFarFieldCuboidPerCorner3D
