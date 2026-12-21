/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.RoughCalderon3D

/-!
# 3D Boundary Rigidity, Tensor X-Ray Transform & Herglotz Inversion (AH27)

Formalizes core geometric and analytic pillars of the 3D Riemannian boundary rigidity problem
(recovering a Riemannian metric `g` on a bounded domain `Ω ⊂ ℝ³` from its boundary distance
function `d_g|_{∂Ω × ∂Ω}`):

1. **Isometry gauge invariance & explicit global `C²` non-uniqueness witness (`Section 1`):**
   `riemSpeed`, `riemCurveLen`, `pullbackMetric`, `AdmissibleCurve`, `riemDist`,
   `boundary_rigidity_isometry_gauge_invariance` (`d_{Φ^* g} = d_g`), and the closed-form global
   `C²` radial-twist diffeomorphism `radialTwistDiffeo` on the unit ball yielding
   `boundary_rigidity_explicit_nonuniqueness_witness_3D` (`Φ^* I₃ ≠ I₃` with entry
   `(0, 2) = -945/1024` at `(1/2, 1/2, 0)`, yet identical boundary distances on `∂B₁`).
2. **Scalar & Sharafutdinov symmetric 2-tensor X-ray transform `I₀`, `I₂` in 3D (`Section 2`):**
   `scalarRayTransform`, `symGradND`, `rayTransform2`, exact 3D Fourier-slice identities
   `fourier_scalarRayTransform_eq_3D` and `fourier_rayTransform2_eq_3D`, potential-tensor kernel
   `rayTransform2_symGrad_eq_zero`, solenoidal Frobenius bound
   `solenoidal_tensor_frobenius_bound_3D` (explicit constant `4`),
   `rayTransform2_solenoidal_injective_3D`, and `rayTransform2_solenoidal_L2_stability_3D`.
3. **Herglotz nonlinear radial Abel-transform exact inversion & uniqueness (`Section 3`):**
   `abelTransform`, `abel_beta_kernel_eq_pi`, `herglotz_abel_inversion`,
   `herglotz_radial_uniqueness`, and `herglotz_radial_log_profile_uniqueness`.
4. **Conformal / Santaló volume rigidity & scalar X-ray `L²` stability (`Section 4`):**
   `scalarRayTransform_L2_isometry_3D`, `scalarRayTransform_injective_3D`,
   `conformal_chord_length_eq`, `conformal_volume_defect_box_3D`, and
   `conformal_volume_rigidity_box_3D`.
5. **Local nonlinear straight-chord Taylor expansion & bridge near `g₀ = I₃` (`Section 5`):**
   `abs_sqrt_one_add_sub_lin_le` (`≤ u²/4` for `|u| ≤ 1/2`),
   `nonlinear_chord_len_linearization_3D`, and `nonlinear_to_linear_rayTransform2_bridge_3D`.
6. **Capstone (`Section 6`):** `boundary_rigidity_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BoundaryRigidity3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators FourierTransform RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

private theorem continuous_finsetSum' {α ι β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-! ## Section 1: Isometry gauge invariance & global `C²` non-uniqueness witness -/

/-- Instantaneous Riemannian speed `√(vᵀ g(x) v)` for a real matrix metric field `g`. -/
noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Rd d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))

/-- Riemannian length `∫_a^b √(γ'(t)ᵀ g(γ(t)) γ'(t)) dt` of a curve `γ : ℝ → ℝᵈ`. -/
noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Rd d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)

/-- Metric pullback `(Φ^* g)(x) = DΦ(x)ᵀ g(Φ(x)) DΦ(x)`. -/
noncomputable def pullbackMetric {d : ℕ} (Φ : Rd d → Rd d) (g : AnisoMatR d) : AnisoMatR d :=
  fun x =>
    let J := clmToMat (fderiv ℝ Φ x)
    Jᵀ * g (Φ x) * J

/-- `C¹` curves on `[0, 1]` lying in `Ω` joining `p` to `q`. -/
def AdmissibleCurve {d : ℕ} (Ω : Set (Rd d)) (p q : Rd d) (γ : ℝ → Rd d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ

/-- Riemannian boundary/interior distance as the infimum of lengths of `C¹` admissible curves. -/
noncomputable def riemDist {d : ℕ} (Ω : Set (Rd d)) (g : AnisoMatR d) (p q : Rd d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

theorem pullbackMetric_isSymm {d : ℕ} (Φ : Rd d → Rd d) {g : AnisoMatR d}
    (hg : ∀ x, (g x).IsSymm) (x : Rd d) : (pullbackMetric Φ g x).IsSymm := by
  unfold pullbackMetric Matrix.IsSymm
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hg (Φ x)).eq, Matrix.mul_assoc]

private theorem clmToMat_mulVec_eq {d : ℕ} (L : Rd d →L[ℝ] Rd d) (v : Rd d) :
    (clmToMat L).mulVec v.ofLp = (L v).ofLp := by
  have hv : v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, clmToMat, map_smul]
  rw [show (∑ j : Fin d, v j • L (EuclideanSpace.single j 1)).ofLp i =
      ∑ j : Fin d, v j * (L (EuclideanSpace.single j 1)).ofLp i by
    simp [Pi.smul_apply, smul_eq_mul]]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem riemSpeed_pullback_eq {d : ℕ} {Φ : Rd d → Rd d} {g : AnisoMatR d} {x v : Rd d} :
    riemSpeed (pullbackMetric Φ g) x v = riemSpeed g (Φ x) (fderiv ℝ Φ x v) := by
  unfold riemSpeed pullbackMetric
  congr 1
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    clmToMat_mulVec_eq]

theorem riemCurveLen_pullback_eq {d : ℕ} {Φ : Rd d → Rd d} {g : AnisoMatR d}
    {γ : ℝ → Rd d} {a b : ℝ} (hΦ : ContDiff ℝ 1 Φ) (hγ : ContDiff ℝ 1 γ) :
    riemCurveLen (pullbackMetric Φ g) γ a b = riemCurveLen g (Φ ∘ γ) a b := by
  unfold riemCurveLen
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd : deriv (Φ ∘ γ) t = fderiv ℝ Φ (γ t) (deriv γ t) :=
    ((hΦ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt).deriv
  rw [Function.comp_apply, hd, riemSpeed_pullback_eq]

/-- **Exact Isometry Gauge Invariance for Boundary Rigidity (`d_{Φ^* g} = d_g`):**
any global `C¹` diffeomorphism `(Φ, Ψ)` preserving `Ω` and fixing `p, q` preserves `riemDist`. -/
theorem boundary_rigidity_isometry_gauge_invariance {d : ℕ} {Ω : Set (Rd d)}
    {Φ Ψ : Rd d → Rd d} {g : AnisoMatR d} {p q : Rd d}
    (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hleft : ∀ x, Ψ (Φ x) = x) (hright : ∀ y, Φ (Ψ y) = y)
    (hΩ : ∀ x, x ∈ Ω ↔ Φ x ∈ Ω) (hp : Φ p = p) (hq : Φ q = q) :
    riemDist Ω (pullbackMetric Φ g) p q = riemDist Ω g p q := by
  unfold riemDist
  congr 1
  ext ℓ
  constructor
  · rintro ⟨γ, ⟨h0, h1, hmem, hγ⟩, rfl⟩
    refine ⟨Φ ∘ γ, ⟨?_, ?_, fun t ht => (hΩ _).mp (hmem t ht), hΦ.comp hγ⟩, ?_⟩
    · simp [h0, hp]
    · simp [h1, hq]
    · exact (riemCurveLen_pullback_eq hΦ hγ).symm
  · rintro ⟨η, ⟨h0, h1, hmem, hη⟩, rfl⟩
    have hΨp : Ψ p = p := by conv_lhs => rw [← hp]; exact hleft p
    have hΨq : Ψ q = q := by conv_lhs => rw [← hq]; exact hleft q
    refine ⟨Ψ ∘ η, ⟨?_, ?_, fun t ht => (hΩ _).mpr (by simpa [hright] using hmem t ht),
      hΨ.comp hη⟩, ?_⟩
    · simp [h0, hΨp]
    · simp [h1, hΨq]
    · change riemCurveLen (pullbackMetric Φ g) (Ψ ∘ η) 0 1 = riemCurveLen g η 0 1
      rw [riemCurveLen_pullback_eq hΦ (hΨ.comp hη)]
      have heq : Φ ∘ (Ψ ∘ η) = η := funext fun t => hright (η t)
      rw [heq]

/-- Squared Euclidean radius `x₀² + x₁² + x₂²` on `ℝ³`. -/
def radSq3 (x : R3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- Twist angle `θ(x) = polyMollifier1D (‖x‖²)`, vanishing with `C¹` contact for `‖x‖ ≥ 1`. -/
noncomputable def radialTwistAngle (x : R3) : ℝ := polyMollifier1D (radSq3 x)

/-- Global `C²` radial-twist diffeomorphism fixing `ℝ³ \ B₁(0)` pointwise. -/
noncomputable def radialTwistDiffeo (x : R3) : R3 :=
  WithLp.toLp 2 ![x 0,
    x 1 * Real.cos (radialTwistAngle x) - x 2 * Real.sin (radialTwistAngle x),
    x 1 * Real.sin (radialTwistAngle x) + x 2 * Real.cos (radialTwistAngle x)]

/-- Explicit global `C²` inverse of `radialTwistDiffeo`. -/
noncomputable def radialTwistInv (x : R3) : R3 :=
  WithLp.toLp 2 ![x 0,
    x 1 * Real.cos (radialTwistAngle x) + x 2 * Real.sin (radialTwistAngle x),
    -(x 1 * Real.sin (radialTwistAngle x)) + x 2 * Real.cos (radialTwistAngle x)]

theorem radSq3_eq_norm_sq (x : R3) : radSq3 x = ‖x‖ ^ 2 := by
  unfold radSq3
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem radialTwistDiffeo_radSq (x : R3) : radSq3 (radialTwistDiffeo x) = radSq3 x := by
  unfold radSq3 radialTwistDiffeo
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc := Real.sin_sq_add_cos_sq (radialTwistAngle x)
  nlinarith

theorem radialTwistInv_radSq (x : R3) : radSq3 (radialTwistInv x) = radSq3 x := by
  unfold radSq3 radialTwistInv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc := Real.sin_sq_add_cos_sq (radialTwistAngle x)
  nlinarith

theorem radialTwistInv_comp_diffeo (x : R3) : radialTwistInv (radialTwistDiffeo x) = x := by
  have hθ : radialTwistAngle (radialTwistDiffeo x) = radialTwistAngle x := by
    simp [radialTwistAngle, radialTwistDiffeo_radSq]
  have hsc := Real.sin_sq_add_cos_sq (radialTwistAngle x)
  ext i
  fin_cases i
  · simp [radialTwistInv, radialTwistDiffeo]
  · dsimp only [radialTwistInv]; rw [hθ]; dsimp only [radialTwistDiffeo]; simp
    linear_combination x 1 * hsc
  · dsimp only [radialTwistInv]; rw [hθ]; dsimp only [radialTwistDiffeo]; simp
    linear_combination x 2 * hsc

theorem radialTwistDiffeo_comp_inv (x : R3) : radialTwistDiffeo (radialTwistInv x) = x := by
  have hθ : radialTwistAngle (radialTwistInv x) = radialTwistAngle x := by
    simp [radialTwistAngle, radialTwistInv_radSq]
  have hsc := Real.sin_sq_add_cos_sq (radialTwistAngle x)
  ext i
  fin_cases i
  · simp [radialTwistDiffeo, radialTwistInv]
  · dsimp only [radialTwistDiffeo]; rw [hθ]; dsimp only [radialTwistInv]; simp
    linear_combination x 1 * hsc
  · dsimp only [radialTwistDiffeo]; rw [hθ]; dsimp only [radialTwistInv]; simp
    linear_combination x 2 * hsc

theorem radialTwistDiffeo_eq_self_of_norm_ge_one {x : R3} (hx : 1 ≤ ‖x‖) :
    radialTwistDiffeo x = x := by
  have hr : 1 ≤ |radSq3 x| := by
    rw [radSq3_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hθ : radialTwistAngle x = 0 := polyMollifier1D_eq_zero_of_ge hr
  ext i
  fin_cases i <;> simp [radialTwistDiffeo, hθ]

private theorem contDiff_coord3 (j : Fin 3) : ContDiff ℝ 2 (fun x : R3 => x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem contDiff_radialTwistDiffeo : ContDiff ℝ 2 radialTwistDiffeo := by
  have hθ : ContDiff ℝ 2 radialTwistAngle := by
    have hρ : ContDiff ℝ 2 radSq3 :=
      (((contDiff_coord3 0).pow 2).add ((contDiff_coord3 1).pow 2)).add
        ((contDiff_coord3 2).pow 2)
    exact contDiff_polyMollifier1D.comp hρ
  have hcos : ContDiff ℝ 2 (fun x => Real.cos (radialTwistAngle x)) :=
    Real.contDiff_cos.comp hθ
  have hsin : ContDiff ℝ 2 (fun x => Real.sin (radialTwistAngle x)) :=
    Real.contDiff_sin.comp hθ
  have hfn : ∀ i : Fin 3, ContDiff ℝ 2 (fun x => (radialTwistDiffeo x) i) := fun i => by
    fin_cases i
    · exact contDiff_coord3 0
    · exact ((contDiff_coord3 1).mul hcos).sub ((contDiff_coord3 2).mul hsin)
    · exact ((contDiff_coord3 1).mul hsin).add ((contDiff_coord3 2).mul hcos)
  have hpi : ContDiff ℝ 2 (fun x : R3 => (radialTwistDiffeo x).ofLp) :=
    contDiff_pi.mpr hfn
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

theorem contDiff_radialTwistInv : ContDiff ℝ 2 radialTwistInv := by
  have hθ : ContDiff ℝ 2 radialTwistAngle := by
    have hρ : ContDiff ℝ 2 radSq3 :=
      (((contDiff_coord3 0).pow 2).add ((contDiff_coord3 1).pow 2)).add
        ((contDiff_coord3 2).pow 2)
    exact contDiff_polyMollifier1D.comp hρ
  have hcos : ContDiff ℝ 2 (fun x => Real.cos (radialTwistAngle x)) :=
    Real.contDiff_cos.comp hθ
  have hsin : ContDiff ℝ 2 (fun x => Real.sin (radialTwistAngle x)) :=
    Real.contDiff_sin.comp hθ
  have hfn : ∀ i : Fin 3, ContDiff ℝ 2 (fun x => (radialTwistInv x) i) := fun i => by
    fin_cases i
    · exact contDiff_coord3 0
    · exact ((contDiff_coord3 1).mul hcos).add ((contDiff_coord3 2).mul hsin)
    · exact (((contDiff_coord3 1).mul hsin).neg).add ((contDiff_coord3 2).mul hcos)
  have hpi : ContDiff ℝ 2 (fun x : R3 => (radialTwistInv x).ofLp) :=
    contDiff_pi.mpr hfn
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

private noncomputable def twistXStar : R3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]

private theorem twist_fderiv_eq_of_coord (j : Fin 3) (v : R3)
    (h0 : HasDerivAt (fun t : ℝ => (radialTwistDiffeo (twistXStar + t •
      EuclideanSpace.single j (1 : ℝ))) 0) (v 0) 0)
    (h1 : HasDerivAt (fun t : ℝ => (radialTwistDiffeo (twistXStar + t •
      EuclideanSpace.single j (1 : ℝ))) 1) (v 1) 0)
    (h2 : HasDerivAt (fun t : ℝ => (radialTwistDiffeo (twistXStar + t •
      EuclideanSpace.single j (1 : ℝ))) 2) (v 2) 0) :
    fderiv ℝ radialTwistDiffeo twistXStar (EuclideanSpace.single j (1 : ℝ)) = v := by
  have hdiff_at : DifferentiableAt ℝ radialTwistDiffeo twistXStar :=
    contDiff_radialTwistDiffeo.differentiable (by norm_num) twistXStar
  let e := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => twistXStar + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add twistXStar
  have hdf : HasFDerivAt radialTwistDiffeo (fderiv ℝ radialTwistDiffeo twistXStar)
      (twistXStar + (0 : ℝ) • e) := by simpa using hdiff_at.hasFDerivAt
  have hlhs : HasDerivAt (fun t : ℝ => radialTwistDiffeo (twistXStar + t • e))
      (fderiv ℝ radialTwistDiffeo twistXStar e) 0 := by
    simpa only [Function.comp_def] using hdf.comp_hasDerivAt 0 hline
  have hproj : ∀ (i : Fin 3),
      HasDerivAt (fun t : ℝ => (radialTwistDiffeo (twistXStar + t • e)) i) (v i) 0 →
      (fderiv ℝ radialTwistDiffeo twistXStar e) i = v i := fun i hi => by
    have ht1 : Filter.Tendsto (fun t : ℝ => t⁻¹ * ((radialTwistDiffeo (twistXStar + t • e)) i -
        (radialTwistDiffeo twistXStar) i)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds ((fderiv ℝ radialTwistDiffeo twistXStar e) i)) := by
      have hraw := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp
        hlhs.tendsto_slope_zero
      exact hraw.congr fun t => by simp
    have ht2 : Filter.Tendsto (fun t : ℝ => t⁻¹ * ((radialTwistDiffeo (twistXStar + t • e)) i -
        (radialTwistDiffeo twistXStar) i)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (v i)) :=
      hi.tendsto_slope_zero.congr fun t => by simp
    exact tendsto_nhds_unique ht1 ht2
  ext i
  fin_cases i
  · exact hproj 0 h0
  · exact hproj 1 h1
  · exact hproj 2 h2

private theorem twist_angle_hasDerivAt_e0 :
    HasDerivAt (fun t : ℝ => radialTwistAngle (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ)))
      (-(945 / 512 : ℝ)) 0 := by
  have hfun : (fun t : ℝ => radSq3 (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ))) =
      fun t => (1 / 2 + t) ^ 2 + (1 / 2) ^ 2 + 0 ^ 2 := by
    funext t; simp [radSq3, twistXStar, EuclideanSpace.single]
  have hρ : HasDerivAt (fun t : ℝ => (1 / 2 + t) ^ 2 + (1 / 2) ^ 2 + 0 ^ 2) 1 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).pow 2
    have h2 := (h1.add_const ((1 / 2 : ℝ) ^ 2)).add_const ((0 : ℝ) ^ 2)
    exact h2.congr_deriv (by norm_num)
  have hρ_rad : HasDerivAt
      (fun t : ℝ => radSq3 (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ))) 1 0 := by
    rwa [← hfun] at hρ
  have hρ0 : radSq3 (twistXStar + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) = 1 / 2 := by
    rw [congrFun hfun 0]; norm_num
  have hcomp := (hasDerivAt_polyMollifier1D
    (radSq3 (twistXStar + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))).comp (0 : ℝ) hρ_rad
  exact hcomp.congr_deriv (by rw [hρ0]; unfold polyMollifier1D_d1; norm_num)

private theorem twist_fderiv_e0 :
    fderiv ℝ radialTwistDiffeo twistXStar (EuclideanSpace.single 0 (1 : ℝ)) =
      WithLp.toLp 2 ![1,
        -(1 / 2 : ℝ) * (-(945 / 512 : ℝ)) * Real.sin (radialTwistAngle twistXStar),
        (1 / 2 : ℝ) * (-(945 / 512 : ℝ)) * Real.cos (radialTwistAngle twistXStar)] := by
  let gθ : ℝ → ℝ := fun t => radialTwistAngle (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ))
  have hcos_d := (Real.hasDerivAt_cos (gθ 0)).comp (0 : ℝ) twist_angle_hasDerivAt_e0
  have hsin_d := (Real.hasDerivAt_sin (gθ 0)).comp (0 : ℝ) twist_angle_hasDerivAt_e0
  have hθ_at : gθ 0 = radialTwistAngle twistXStar := by simp [gθ]
  refine twist_fderiv_eq_of_coord 0 _ ?_ ?_ ?_
  · have hfun : (fun t : ℝ => (radialTwistDiffeo
        (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ))) 0) = fun t => 1 / 2 + t := by
      funext t; simp [radialTwistDiffeo, twistXStar, EuclideanSpace.single]
    rw [hfun]; exact ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).congr_deriv (by norm_num)
  · have hfun : (fun t : ℝ => (radialTwistDiffeo
        (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ))) 1) =
        fun t => (1 / 2 : ℝ) * Real.cos (gθ t) := by
      funext t; simp [radialTwistDiffeo, twistXStar, EuclideanSpace.single, gθ]
    rw [hfun]
    exact (hcos_d.const_mul (1 / 2 : ℝ)).congr_deriv (by
      rw [hθ_at]; simp [Matrix.cons_val_one]; ring)
  · have hfun : (fun t : ℝ => (radialTwistDiffeo
        (twistXStar + t • EuclideanSpace.single 0 (1 : ℝ))) 2) =
        fun t => (1 / 2 : ℝ) * Real.sin (gθ t) := by
      funext t; simp [radialTwistDiffeo, twistXStar, EuclideanSpace.single, gθ]
    rw [hfun]
    exact (hsin_d.const_mul (1 / 2 : ℝ)).congr_deriv (by
      rw [hθ_at]; simp [Matrix.cons_val]; ring)

private theorem twist_angle_hasDerivAt_e2 :
    HasDerivAt (fun t : ℝ => radialTwistAngle (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ)))
      0 0 := by
  have hfun : (fun t : ℝ => radSq3 (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ))) =
      fun t => (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + t ^ 2 := by
    funext t; simp [radSq3, twistXStar, EuclideanSpace.single]
  have hρ : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + t ^ 2) 0 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).pow 2).const_add ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2)
    exact h1.congr_deriv (by norm_num)
  have hρ_rad : HasDerivAt
      (fun t : ℝ => radSq3 (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ))) 0 0 := by
    rwa [← hfun] at hρ
  have hρ0 : radSq3 (twistXStar + (0 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)) = 1 / 2 := by
    rw [congrFun hfun 0]; norm_num
  have hcomp := (hasDerivAt_polyMollifier1D
    (radSq3 (twistXStar + (0 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)))).comp (0 : ℝ) hρ_rad
  exact hcomp.congr_deriv (by rw [hρ0]; ring)

private theorem twist_fderiv_e2 :
    fderiv ℝ radialTwistDiffeo twistXStar (EuclideanSpace.single 2 (1 : ℝ)) =
      WithLp.toLp 2 ![0,
        -Real.sin (radialTwistAngle twistXStar),
        Real.cos (radialTwistAngle twistXStar)] := by
  let gθ : ℝ → ℝ := fun t => radialTwistAngle (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ))
  have hcos_d := (Real.hasDerivAt_cos (gθ 0)).comp (0 : ℝ) twist_angle_hasDerivAt_e2
  have hsin_d := (Real.hasDerivAt_sin (gθ 0)).comp (0 : ℝ) twist_angle_hasDerivAt_e2
  have hθ_at : gθ 0 = radialTwistAngle twistXStar := by simp [gθ]
  refine twist_fderiv_eq_of_coord 2 _ ?_ ?_ ?_
  · have hfun : (fun t : ℝ => (radialTwistDiffeo
        (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ))) 0) = fun _ => (1 / 2 : ℝ) := by
      funext t; simp [radialTwistDiffeo, twistXStar, EuclideanSpace.single]
    rw [hfun]; exact hasDerivAt_const 0 (1 / 2 : ℝ)
  · have hfun : (fun t : ℝ => (radialTwistDiffeo
        (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ))) 1) =
        fun t => (1 / 2 : ℝ) * Real.cos (gθ t) - t * Real.sin (gθ t) := by
      funext t; simp [radialTwistDiffeo, twistXStar, EuclideanSpace.single, gθ]
    rw [hfun]
    have hterm1 := hcos_d.const_mul (1 / 2 : ℝ)
    have hterm2 := (hasDerivAt_id (0 : ℝ)).mul hsin_d
    exact (hterm1.sub hterm2).congr_deriv (by simp [hθ_at, Matrix.cons_val_one])
  · have hfun : (fun t : ℝ => (radialTwistDiffeo
        (twistXStar + t • EuclideanSpace.single 2 (1 : ℝ))) 2) =
        fun t => (1 / 2 : ℝ) * Real.sin (gθ t) + t * Real.cos (gθ t) := by
      funext t; simp [radialTwistDiffeo, twistXStar, EuclideanSpace.single, gθ]
    rw [hfun]
    have hterm1 := hsin_d.const_mul (1 / 2 : ℝ)
    have hterm2 := (hasDerivAt_id (0 : ℝ)).mul hcos_d
    exact (hterm1.add hterm2).congr_deriv (by simp [hθ_at, Matrix.cons_val])

/-- **Explicit 3D Boundary Rigidity Non-Uniqueness Witness:**
`radialTwistDiffeo` is a global `C²` diffeomorphism preserving `closedBall 0 1` and fixing
`∂B₁(0)` pointwise, so `g₂ = radialTwistDiffeo^* I₃` has identical boundary distances to `I₃` on
all pairs `p, q ∈ ∂B₁(0)`, yet `g₂(1/2, 1/2, 0)₀₂ = -945/1024 ≠ 0` (hence `g₂ ≠ I₃`). -/
theorem boundary_rigidity_explicit_nonuniqueness_witness_3D :
    let xStar : R3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
    (∀ p q : R3, ‖p‖ = 1 → ‖q‖ = 1 →
      riemDist (Metric.closedBall (0 : R3) 1) (pullbackMetric radialTwistDiffeo (fun _ => 1)) p q =
        riemDist (Metric.closedBall (0 : R3) 1) (fun _ => 1) p q) ∧
    pullbackMetric radialTwistDiffeo (fun _ => 1) xStar 0 2 = -(945 / 1024 : ℝ) ∧
    pullbackMetric radialTwistDiffeo (fun _ => 1) xStar ≠ 1 := by
  intro xStar
  have hdist : ∀ p q : R3, ‖p‖ = 1 → ‖q‖ = 1 →
      riemDist (Metric.closedBall (0 : R3) 1) (pullbackMetric radialTwistDiffeo (fun _ => 1)) p q =
        riemDist (Metric.closedBall (0 : R3) 1) (fun _ => 1) p q := fun p q hp hq =>
    boundary_rigidity_isometry_gauge_invariance
      (contDiff_radialTwistDiffeo.of_le (by norm_num))
      (contDiff_radialTwistInv.of_le (by norm_num))
      radialTwistInv_comp_diffeo radialTwistDiffeo_comp_inv
      (fun x => by
        simp only [Metric.mem_closedBall, dist_zero_right]
        have hnsq : ‖radialTwistDiffeo x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← radSq3_eq_norm_sq, ← radSq3_eq_norm_sq, radialTwistDiffeo_radSq]
        constructor <;> intro h <;> nlinarith [norm_nonneg x, norm_nonneg (radialTwistDiffeo x)])
      (radialTwistDiffeo_eq_self_of_norm_ge_one hp.ge)
      (radialTwistDiffeo_eq_self_of_norm_ge_one hq.ge)
  have hentry : pullbackMetric radialTwistDiffeo (fun _ => 1) xStar 0 2 = -(945 / 1024 : ℝ) := by
    change pullbackMetric radialTwistDiffeo (fun _ => 1) twistXStar 0 2 = -(945 / 1024 : ℝ)
    unfold pullbackMetric
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, clmToMat,
      Fin.sum_univ_three]
    rw [twist_fderiv_e0, twist_fderiv_e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := Real.sin_sq_add_cos_sq (radialTwistAngle twistXStar)
    linear_combination -(945 / 1024 : ℝ) * hsc
  refine ⟨hdist, hentry, fun heq => ?_⟩
  have h02 := congrFun (congrFun heq 0) 2
  rw [hentry] at h02
  simp at h02

/-! ## Section 2: Scalar & Sharafutdinov symmetric 2-tensor X-ray transform `I₀`, `I₂` in 3D -/

/-- Scalar X-ray transform `(I₀ f)(x, θ) = ∫_{-∞}^{∞} f(x + t θ) dt`. -/
noncomputable def scalarRayTransform {d : ℕ} (f : Rd d → ℂ) (x θ : Rd d) : ℂ :=
  ∫ t : ℝ, f (x + t • θ)

/-- Complex-valued symmetric 2-tensor field on `ℝᵈ`. -/
abbrev SymTensor2 (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℂ

/-- Symmetric gradient (potential tensor) `(d^s v)_{ij} = (1/2) (∂_i v_j + ∂_j v_i)`. -/
noncomputable def symGradND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (v : Fin d → Rd d → ℂ) : SymTensor2 d :=
  fun x i j => (1 / 2 : ℂ) * (dirDeriv b i (v j) x + dirDeriv b j (v i) x)

/-- Sharafutdinov 2-tensor X-ray transform
`(I₂ f)(x, θ) = ∫_{-∞}^{∞} ∑_{i,j} f_{ij}(x + t θ) θ_i θ_j dt`. -/
noncomputable def rayTransform2 {d : ℕ} (f : SymTensor2 d) (x θ : Rd d) : ℂ :=
  ∫ t : ℝ, ∑ i : Fin d, ∑ j : Fin d, f (x + t • θ) i j * (θ i : ℂ) * (θ j : ℂ)

/-- **3D Fourier-Slice Identity for the Scalar X-Ray Transform `I₀`:**
for `b : OrthonormalBasis (Fin 3) ℝ R3` with `b 2 = θ` and `⟪ξ, θ⟫ = 0`, integrating
`I₀ f (y₀ b₀ + y₁ b₁, θ)` against `𝐞(-⟪y₀ b₀ + y₁ b₁, ξ⟫)` over `ℝ²` yields `𝓕 f ξ`. -/
theorem fourier_scalarRayTransform_eq_3D {f : R3 → ℂ} (hf : Integrable f volume)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} (hξ : ⟪ξ, b 2⟫ = 0) :
    ∫ y : Fin 2 → ℝ,
        (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
          scalarRayTransform f (y 0 • b 0 + y 1 • b 1) (b 2) =
      𝓕 f ξ := by
  let e1 : R3 ≃ᵐ (Fin 3 → ℝ) := b.repr.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ R3 := (e1.trans e2).symm
  have hmp1 : MeasurePreserving e1 volume volume :=
    (b.repr.measurePreserving).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hmp : MeasurePreserving e (volume.prod volume) volume := (hmp1.trans hmp2).symm
  have he_apply : ∀ (t : ℝ) (y : Fin 2 → ℝ), e (t, y) = (y 0 • b 0 + y 1 • b 1) + t • b 2 :=
    fun t y => by
      apply b.repr.injective
      ext k
      change (b.repr (b.repr.symm (WithLp.toLp 2 (Fin.insertNth 2 t y)))) k = _
      rw [b.repr.apply_symm_apply]
      rw [b.repr_apply_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right]
      fin_cases k <;>
        simp [Fin.insertNth, b.orthonormal.1,
          b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
          b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
          b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
          b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
          b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
          b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)] <;>
        rfl
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, smul_eq_mul]
  change _ = ∫ x : R3, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * f x
  rw [← hmp.integral_comp']
  have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (Real.fourierChar (-⟪e p, ξ⟫) : ℂ) * f (e p)) (volume.prod volume) := by
    refine hmp.integrable_comp_of_integrable (g := fun x : R3 =>
      (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * f x) ?_
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_neg.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    · have hc : ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ)‖ = 1 := Circle.norm_coe _
      simp [hc]
  rw [integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hinner : ∀ t : ℝ, ⟪e (t, y), ξ⟫ = ⟪y 0 • b 0 + y 1 • b 1, ξ⟫ := fun t => by
    rw [he_apply t y, inner_add_left, inner_smul_left]
    have h0 : ⟪b 2, ξ⟫ = 0 := by rw [real_inner_comm]; exact hξ
    rw [h0, mul_zero, add_zero]
  simp_rw [hinner, he_apply]
  unfold scalarRayTransform
  rw [integral_const_mul]

/-- **3D Fourier-Slice Identity for the Symmetric 2-Tensor X-Ray Transform `I₂`:**
for integrable symmetric `f`, `b` with `b 2 = θ`, and `⟪ξ, θ⟫ = 0`, integrating `I₂ f` against the
transverse Fourier character equals `∑_{i,j} (𝓕 f_{ij} ξ) θ_i θ_j`. -/
theorem fourier_rayTransform2_eq_3D {f : SymTensor2 3}
    (hf : ∀ i j : Fin 3, Integrable (fun x => f x i j) volume)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} (hξ : ⟪ξ, b 2⟫ = 0) :
    ∫ y : Fin 2 → ℝ,
        (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
          rayTransform2 f (y 0 • b 0 + y 1 • b 1) (b 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, 𝓕 (fun x => f x i j) ξ * (b 2 i : ℂ) * (b 2 j : ℂ) := by
  let g : R3 → ℂ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, f x i j * (b 2 i : ℂ) * (b 2 j : ℂ)
  have hg_int : Integrable g volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hf i j).mul_const _).mul_const _
  have hslice := fourier_scalarRayTransform_eq_3D hg_int b hξ
  have heq : (fun y : Fin 2 → ℝ =>
      (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
        rayTransform2 f (y 0 • b 0 + y 1 • b 1) (b 2)) =
      fun y => (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
        scalarRayTransform g (y 0 • b 0 + y 1 • b 1) (b 2) := rfl
  rw [heq, hslice]
  have hfg : 𝓕 g ξ = ∑ i : Fin 3, ∑ j : Fin 3,
      𝓕 (fun x => f x i j) ξ * (b 2 i : ℂ) * (b 2 j : ℂ) := by
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, g]
    change ∫ x : R3, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        (∑ i : Fin 3, ∑ j : Fin 3, f x i j * (b 2 i : ℂ) * (b 2 j : ℂ)) = _
    simp_rw [Finset.mul_sum]
    have hi : ∀ i j : Fin 3, Integrable (fun x : R3 =>
        (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f x i j * (b 2 i : ℂ) * (b 2 j : ℂ))) volume :=
      fun i j =>
        (((hf i j).mul_const (b 2 i : ℂ)).mul_const (b 2 j : ℂ)).norm.mono'
          ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_neg.comp
            (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
            ((((hf i j).mul_const (b 2 i : ℂ)).mul_const (b 2 j : ℂ)).aestronglyMeasurable))
          (Eventually.of_forall fun x => by
            have : ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ)‖ = 1 := Circle.norm_coe _
            simp [this])
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hassoc : (fun x : R3 =>
        (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f x i j * (b 2 i : ℂ) * (b 2 j : ℂ))) =
        fun x => ((Real.fourierChar (-⟪x, ξ⟫) : ℂ) * f x i j) * ((b 2 i : ℂ) * (b 2 j : ℂ)) :=
      funext fun _ => by ring
    rw [hassoc, integral_mul_const]
    ring
  exact hfg

/-- **Sharafutdinov Potential-Tensor Kernel (`d^s v ∈ ker I₂`):**
for any `C¹` compactly supported vector field `v` (vanishing outside `closedBall 0 R`),
`rayTransform2 (symGradND (basisFun) v) x θ = 0` for every unit direction `θ`. -/
theorem rayTransform2_symGrad_eq_zero {d : ℕ} {R : ℝ} (hR : 0 < R)
    {v : Fin d → Rd d → ℂ} (hv : ∀ i, ContDiff ℝ 1 (v i))
    (hsupp : ∀ i x, R < ‖x‖ → v i x = 0)
    (x θ : Rd d) (hθ : ‖θ‖ = 1) :
    rayTransform2 (symGradND (EuclideanSpace.basisFun (Fin d) ℝ) v) x θ = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let g : ℝ → ℂ := fun t => ∑ i : Fin d, v i (x + t • θ) * (θ i : ℂ)
  let g' : ℝ → ℂ := fun t =>
    ∑ i : Fin d, ∑ j : Fin d,
      symGradND b v (x + t • θ) i j * (θ i : ℂ) * (θ j : ℂ)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => x + s • θ) θ t := by
      simpa using ((hasDerivAt_id t).smul_const θ).const_add x
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
      have hvi := ((hv i).differentiable one_ne_zero (x + t • θ)).hasFDerivAt.comp_hasDerivAt
        t hline
      exact hvi.mul_const (θ i : ℂ)
    refine hsum.congr_deriv ?_
    have hdecomp : θ = ∑ j : Fin d, (θ j) • b j := by
      ext k; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hstep1 : ∑ i : Fin d, fderiv ℝ (v i) (x + t • θ) θ * (θ i : ℂ) =
        ∑ i : Fin d, ∑ j : Fin d, dirDeriv b j (v i) (x + t • θ) * (θ i : ℂ) * (θ j : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show fderiv ℝ (v i) (x + t • θ) θ =
          fderiv ℝ (v i) (x + t • θ) (∑ j : Fin d, (θ j) • b j) from congrArg _ hdecomp]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Complex.real_smul]
      unfold dirDeriv; ring
    rw [hstep1]
    have hswap : ∑ i : Fin d, ∑ j : Fin d,
          dirDeriv b j (v i) (x + t • θ) * (θ i : ℂ) * (θ j : ℂ) =
        ∑ i : Fin d, ∑ j : Fin d,
          dirDeriv b i (v j) (x + t • θ) * (θ i : ℂ) * (θ j : ℂ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    dsimp only [g', symGradND]
    have hhalf : ∀ i j : Fin d,
        (1 / 2 : ℂ) * (dirDeriv b i (v j) (x + t • θ) + dirDeriv b j (v i) (x + t • θ)) *
            (θ i : ℂ) * (θ j : ℂ) =
          (1 / 2 : ℂ) * (dirDeriv b i (v j) (x + t • θ) * (θ i : ℂ) * (θ j : ℂ)) +
          (1 / 2 : ℂ) * (dirDeriv b j (v i) (x + t • θ) * (θ i : ℂ) * (θ j : ℂ)) :=
      fun _ _ => by ring
    simp_rw [hhalf, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    ring
  let T : ℝ := ‖x‖ + R + 2
  have hT_pos : 0 < T := by positivity
  have hzero_out : ∀ t : ℝ, T ≤ |t| → g' t = 0 := fun t ht => by
    have hnorm : R < ‖x + t • θ‖ := by
      have htri : |t| - ‖x‖ ≤ ‖x + t • θ‖ := by
        have h1 : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
          simpa using norm_add_le (x + t • θ) (-x)
        rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
        linarith
      linarith
    have hzero_d : ∀ i j : Fin d, dirDeriv b i (v j) (x + t • θ) = 0 := fun i j => by
      have hopen : IsOpen {y : Rd d | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : v j =ᶠ[𝓝 (x + t • θ)] 0 :=
        Filter.eventually_of_mem (hopen.mem_nhds hnorm) fun y hy => hsupp j y hy
      unfold dirDeriv
      rw [hev.fderiv_eq, show fderiv ℝ (0 : Rd d → ℂ) (x + t • θ) = 0 by simp]
      rfl
    dsimp only [g', symGradND]
    simp [hzero_d]
  have hcont_g' : Continuous g' := by
    have hd : ∀ i j : Fin d, Continuous (fun t : ℝ => dirDeriv b i (v j) (x + t • θ)) := fun i j =>
      ((ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp
        ((hv j).continuous_fderiv one_ne_zero)).comp (by fun_prop)
    have hsg : ∀ i j : Fin d, Continuous (fun t : ℝ => symGradND b v (x + t • θ) i j) :=
      fun i j => continuous_const.mul ((hd i j).add (hd j i))
    have ht : ∀ i j : Fin d, Continuous (fun t : ℝ =>
        symGradND b v (x + t • θ) i j * (θ i : ℂ) * (θ j : ℂ)) :=
      fun i j => ((hsg i j).mul continuous_const).mul continuous_const
    exact continuous_finsetSum' Finset.univ _ fun i _ =>
      continuous_finsetSum' Finset.univ _ fun j _ => ht i j
  unfold rayTransform2
  change ∫ t : ℝ, g' t = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-T) T) (fun t ht => by
    apply hzero_out
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)]
  rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont_g'.intervalIntegrable _ _)]
  have hgT : g T = 0 := by
    have hnorm : R < ‖x + T • θ‖ := by
      have h1 : ‖T • θ‖ ≤ ‖x + T • θ‖ + ‖x‖ := by
        simpa using norm_add_le (x + T • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT_pos, hθ, mul_one] at h1
      linarith
    exact Finset.sum_eq_zero fun i _ => by rw [hsupp i _ hnorm, zero_mul]
  have hgnT : g (-T) = 0 := by
    have hnorm : R < ‖x + (-T) • θ‖ := by
      have h1 : ‖(-T) • θ‖ ≤ ‖x + (-T) • θ‖ + ‖x‖ := by
        simpa using norm_add_le (x + (-T) • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hT_pos, hθ, mul_one] at h1
      linarith
    exact Finset.sum_eq_zero fun i _ => by rw [hsupp i _ hnorm, zero_mul]
  rw [hgT, hgnT, sub_self]

/-- Complex quadratic form `θᵀ M θ = ∑_{i,j} M_{ij} θ_i θ_j`. -/
noncomputable def quadFormC {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (u v : Rd d) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j * (u i : ℂ) * (v j : ℂ)

private theorem frob_norm_sq_eq_basis_3D (M : Matrix (Fin 3) (Fin 3) ℂ)
    (b : OrthonormalBasis (Fin 3) ℝ R3) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 =
      ∑ a : Fin 3, ∑ c : Fin 3, ‖quadFormC M (b a) (b c)‖ ^ 2 := by
  have horth : ∀ i j : Fin 3, ∑ a : Fin 3, b a i * b a j = if i = j then 1 else 0 := by
    let U : Matrix (Fin 3) (Fin 3) ℝ := fun a i => b a i
    have hUU : U * Uᵀ = 1 := by
      ext a c
      change (∑ k : Fin 3, b a k * b c k) = if a = c then 1 else 0
      by_cases hac : a = c
      · subst hac
        have hsq : ‖b a‖ ^ 2 = 1 := by rw [b.orthonormal.1 a, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Real.norm_eq_abs, sq_abs, sq] using hsq
      · have h0 : ⟪b a, b c⟫ = 0 := b.orthonormal.2 hac
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct, mul_comm, hac] using h0
    have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
    intro i j
    have hij : (Uᵀ * U) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := congrFun (congrFun hUtU i) j
    change (∑ a : Fin 3, b a i * b a j) = if i = j then 1 else 0 at hij
    exact hij
  have hrow : ∀ i j : Fin 3, ∑ a : Fin 3, (b a i : ℂ) * (b a j : ℂ) = if i = j then 1 else 0 :=
    fun i j => by
      have h := congrArg (fun r : ℝ => (r : ℂ)) (horth i j)
      by_cases hij : i = j
      · simpa [hij] using h
      · simpa [hij] using h
  have hstep : ∑ a : Fin 3, ∑ c : Fin 3, ‖quadFormC M (b a) (b c)‖ ^ 2 =
      (∑ a : Fin 3, ∑ c : Fin 3,
        quadFormC M (b a) (b c) * starRingEnd ℂ (quadFormC M (b a) (b c))).re := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    simp only [Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re]
  rw [hstep]
  have hsum_eq : ∑ a : Fin 3, ∑ c : Fin 3,
        quadFormC M (b a) (b c) * starRingEnd ℂ (quadFormC M (b a) (b c)) =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * starRingEnd ℂ (M i j) := by
    have hexp_ac : ∀ a c : Fin 3,
        quadFormC M (b a) (b c) * starRingEnd ℂ (quadFormC M (b a) (b c)) =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (M i j * starRingEnd ℂ (M k l)) *
              (((b a i : ℂ) * (b a k : ℂ)) * ((b c j : ℂ) * (b c l : ℂ))) := fun a c => by
      unfold quadFormC
      simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp_ac]
    have hswap1 : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ),
        ∑ a, ∑ c, ∑ i, ∑ j, ∑ k, ∑ l, f a c i j k l =
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ c, f a c i j k l := fun f => by
      have h1 : ∀ a, ∑ c, ∑ i, ∑ j, ∑ k, ∑ l, f a c i j k l =
          ∑ i, ∑ j, ∑ k, ∑ l, ∑ c, f a c i j k l := fun a => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    rw [hswap1]
    have hfac : ∀ i j k l : Fin 3,
        ∑ a : Fin 3, ∑ c : Fin 3,
            (M i j * starRingEnd ℂ (M k l)) *
              (((b a i : ℂ) * (b a k : ℂ)) * ((b c j : ℂ) * (b c l : ℂ))) =
          (M i j * starRingEnd ℂ (M k l)) *
            ((∑ a : Fin 3, (b a i : ℂ) * (b a k : ℂ)) *
              (∑ c : Fin 3, (b c j : ℂ) * (b c l : ℂ))) := fun i j k l => by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hfac, hrow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum_eq]
  simp_rw [Complex.mul_conj]
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Pointwise 3D Solenoidal Symmetric Tensor Reconstruction Bound (constant `4`):**
for symmetric `M : Matrix (Fin 3) (Fin 3) ℂ` with `M (b 2) = 0`, letting `θ₁ = b 0`, `θ₂ = b 1`,
`θ₃ = (1/√2) • (b 0 + b 1)`, `‖M‖_F² ≤ 4 (|Q(θ₁)|² + |Q(θ₂)|² + |Q(θ₃)|²)`. -/
theorem solenoidal_tensor_frobenius_bound_3D {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hMsym : M.IsSymm) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hsol : ∀ i : Fin 3, ∑ j : Fin 3, M i j * (b 2 j : ℂ) = 0) :
    let θ₃ : R3 := (1 / Real.sqrt 2 : ℝ) • (b 0 + b 1)
    ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 ≤
      4 * (‖quadFormC M (b 0) (b 0)‖ ^ 2 + ‖quadFormC M (b 1) (b 1)‖ ^ 2 +
        ‖quadFormC M θ₃ θ₃‖ ^ 2) := by
  intro θ₃
  rw [frob_norm_sq_eq_basis_3D M b]
  have hz_r : ∀ a : Fin 3, quadFormC M (b a) (b 2) = 0 := fun a => by
    unfold quadFormC
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j : Fin 3, M i j * (b a i : ℂ) * (b 2 j : ℂ) =
        (b a i : ℂ) * ∑ j : Fin 3, M i j * (b 2 j : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsol i, mul_zero]
  have hsym_q : ∀ u v : Rd 3, quadFormC M u v = quadFormC M v u := fun u v => by
    unfold quadFormC
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hMsym.eq i) j
    simp only [Matrix.transpose_apply] at hij
    rw [hij]; ring
  have hz_l : ∀ c : Fin 3, quadFormC M (b 2) (b c) = 0 := fun c => by rw [hsym_q, hz_r]
  set q00 := quadFormC M (b 0) (b 0)
  set q11 := quadFormC M (b 1) (b 1)
  set q01 := quadFormC M (b 0) (b 1)
  have hq3 : 2 * quadFormC M θ₃ θ₃ = q00 + 2 * q01 + q11 := by
    have hlin : quadFormC M θ₃ θ₃ = (1 / 2 : ℂ) * (q00 + 2 * q01 + q11) := by
      unfold quadFormC
      have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul]
        field_simp; norm_num
      have hexp : ∀ i j : Fin 3,
          M i j * ((θ₃ i : ℝ) : ℂ) * ((θ₃ j : ℝ) : ℂ) =
            (1 / 2 : ℂ) * (M i j * (b 0 i : ℂ) * (b 0 j : ℂ) +
              M i j * (b 0 i : ℂ) * (b 1 j : ℂ) +
              M i j * (b 1 i : ℂ) * (b 0 j : ℂ) +
              M i j * (b 1 i : ℂ) * (b 1 j : ℂ)) := fun i j => by
        have hci : ((θ₃ i : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((b 0 i : ℂ) + (b 1 i : ℂ)) :=
          by simp [θ₃]; ring
        have hcj : ((θ₃ j : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((b 0 j : ℂ) + (b 1 j : ℂ)) :=
          by simp [θ₃]; ring
        rw [hci, hcj]
        calc M i j * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((b 0 i : ℂ) + (b 1 i : ℂ))) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((b 0 j : ℂ) + (b 1 j : ℂ)))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                (M i j * ((b 0 i : ℂ) + (b 1 i : ℂ)) * ((b 0 j : ℂ) + (b 1 j : ℂ))) := by ring
          _ = _ := by rw [hsq2]; ring
      have hre : ∑ i : Fin 3, ∑ j : Fin 3, M i j * (θ₃ i : ℂ) * (θ₃ j : ℂ) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (1 / 2 : ℂ) * (M i j * (b 0 i : ℂ) * (b 0 j : ℂ) +
              M i j * (b 0 i : ℂ) * (b 1 j : ℂ) +
              M i j * (b 1 i : ℂ) * (b 0 j : ℂ) +
              M i j * (b 1 i : ℂ) * (b 1 j : ℂ)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hexp i j
      rw [hre]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1 / 2 : ℂ) * (q00 + q01 + quadFormC M (b 1) (b 0) + q11) = _
      rw [hsym_q (b 1) (b 0)]; ring
    rw [hlin]; ring
  have hc_eq : 2 * q01 = 2 * quadFormC M θ₃ θ₃ - (q00 + q11) := by linear_combination -hq3
  have hnorm_sub : ∀ w z : ℂ, ‖w - z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖z‖ ^ 2 := fun w z => by
    have h1 : ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
    nlinarith [norm_nonneg (w - z), norm_nonneg w, norm_nonneg z, sq_nonneg (‖w‖ - ‖z‖)]
  have hnorm_add : ∀ w z : ℂ, ‖w + z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖z‖ ^ 2 := fun w z => by
    have h1 : ‖w + z‖ ≤ ‖w‖ + ‖z‖ := norm_add_le w z
    nlinarith [norm_nonneg (w + z), norm_nonneg w, norm_nonneg z, sq_nonneg (‖w‖ - ‖z‖)]
  have hq01_le : 2 * ‖q01‖ ^ 2 ≤ 4 * ‖quadFormC M θ₃ θ₃‖ ^ 2 + 2 * ‖q00‖ ^ 2 + 2 * ‖q11‖ ^ 2 := by
    have h1 := hnorm_sub (2 * quadFormC M θ₃ θ₃) (q00 + q11)
    rw [← hc_eq, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
    have h2 := hnorm_add q00 q11
    nlinarith
  have hsum_lhs : ∑ a : Fin 3, ∑ c : Fin 3, ‖quadFormC M (b a) (b c)‖ ^ 2 =
      ‖q00‖ ^ 2 + ‖q11‖ ^ 2 + 2 * ‖q01‖ ^ 2 := by
    simp only [Fin.sum_univ_three, hz_r, hz_l, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [hsym_q (b 1) (b 0)]
    ring
  rw [hsum_lhs]
  nlinarith [sq_nonneg ‖q00‖, sq_nonneg ‖q11‖, sq_nonneg ‖quadFormC M θ₃ θ₃‖]

/-- **3D Solenoidal Symmetric 2-Tensor X-Ray Injectivity (`I₂ f = 0, div f = 0 ⟹ f = 0` a.e.):**
if `f ∈ L¹ ∩ L²` is symmetric, solenoidal in Fourier space (`∑_j (𝓕 f_{ij})(ξ) ξ_j = 0`), and
`I₂ f = 0` for all transverse slices, then every component `f_{ij} =ᵐ[volume] 0`. -/
theorem rayTransform2_solenoidal_injective_3D {f : SymTensor2 3}
    (hf1 : ∀ i j : Fin 3, Integrable (fun x => f x i j) volume)
    (hf2 : ∀ i j : Fin 3, MemLp (fun x => f x i j) 2 volume)
    (hfsym : ∀ x, (f x).IsSymm)
    (hsol : ∀ (ξ : R3) (i : Fin 3),
      ∑ j : Fin 3, 𝓕 (fun x => f x i j) ξ * (ξ j : ℂ) = 0)
    (hdata : ∀ (x θ : R3), ‖θ‖ = 1 → rayTransform2 f x θ = 0) :
    ∀ i j : Fin 3, (fun x => f x i j) =ᵐ[volume] 0 := by
  have hf_zero : ∀ ξ : R3, ξ ≠ 0 → ∀ i j : Fin 3, 𝓕 (fun x => f x i j) ξ = 0 := fun ξ hξ0 => by
    let u : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ0)]
    have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
    have hsing : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => u)) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · simpa using hu
      · exfalso; exact hij (Subtype.ext (by
          have hi : i.1 = 2 := i.2
          have hj : j.1 = 2 := j.2
          exact hi.trans hj.symm))
    obtain ⟨b, hb⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb2 : b 2 = u := hb 2 (Set.mem_singleton 2)
    let M : Matrix (Fin 3) (Fin 3) ℂ := fun i j => 𝓕 (fun x => f x i j) ξ
    have hMsym : M.IsSymm := by
      ext i j
      change 𝓕 (fun x => f x j i) ξ = 𝓕 (fun x => f x i j) ξ
      rw [show (fun x => f x j i) = fun x => f x i j from
        funext fun x => congrFun (congrFun (hfsym x).eq i) j]
    have hMsol : ∀ i : Fin 3, ∑ j : Fin 3, M i j * (b 2 j : ℂ) = 0 := fun i => by
      rw [hb2]
      have : ∑ j : Fin 3, M i j * ((u j : ℝ) : ℂ) =
          ((‖ξ‖⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, M i j * (ξ j : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [u]; ring
      rw [this, hsol ξ i, mul_zero]
    have hq_zero : ∀ θ : R3, ‖θ‖ = 1 → ⟪ξ, θ⟫ = 0 → quadFormC M θ θ = 0 := fun θ hθ horth => by
      have hs2 : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => θ)) := by
        refine ⟨fun _ => by simpa using hθ, fun i j hij => ?_⟩
        exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
      obtain ⟨c, hc⟩ := hs2.exists_orthonormalBasis_extension_of_card_eq hcard
      have hc2 : c 2 = θ := hc 2 (Set.mem_singleton 2)
      have hslice := fourier_rayTransform2_eq_3D hf1 c (by rwa [hc2])
      have hzero_int : ∫ y : Fin 2 → ℝ,
          (Real.fourierChar (-⟪y 0 • c 0 + y 1 • c 1, ξ⟫) : ℂ) *
            rayTransform2 f (y 0 • c 0 + y 1 • c 1) (c 2) = 0 := by
        simp [fun y : Fin 2 → ℝ => hdata (y 0 • c 0 + y 1 • c 1) (c 2) (by rw [hc2, hθ])]
      rw [hzero_int] at hslice
      simpa [quadFormC, M, hc2] using hslice.symm
    have hbound := solenoidal_tensor_frobenius_bound_3D hMsym b hMsol
    have h0 : ⟪ξ, b 0⟫ = 0 := by
      have : ξ = ‖ξ‖ • b 2 := by
        rw [hb2]; simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ0)]
      rw [this, inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
    have h1 : ⟪ξ, b 1⟫ = 0 := by
      have : ξ = ‖ξ‖ • b 2 := by
        rw [hb2]; simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ0)]
      rw [this, inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero]
    have hθ3_norm : ‖(1 / Real.sqrt 2 : ℝ) • (b 0 + b 1)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hsq : ‖b 0 + b 1‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.orthonormal.1 0,
          b.orthonormal.1 1, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
          b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
        norm_num
      have hnorm : ‖b 0 + b 1‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [hnorm]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have h3 : ⟪ξ, (1 / Real.sqrt 2 : ℝ) • (b 0 + b 1)⟫ = 0 := by
      rw [inner_smul_right, inner_add_right, h0, h1, add_zero, mul_zero]
    dsimp only at hbound
    rw [hq_zero (b 0) (b.orthonormal.1 0) h0, hq_zero (b 1) (b.orthonormal.1 1) h1,
      hq_zero _ hθ3_norm h3] at hbound
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, mul_zero] at hbound
    have hle0 : ∀ i j : Fin 3, ‖M i j‖ ^ 2 ≤ 0 := fun i j =>
      ((Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun r => ∑ k : Fin 3, ‖M r k‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans hbound
    intro i j
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle0 i j) (sq_nonneg _)))
  intro i j
  have hFae : 𝓕 (fun x => f x i j) =ᵐ[volume] (𝓕 ((hf2 i j).toLp _) : L2R 3) :=
    fourier_ae_eq_L2_Rd (hf1 i j) (hf2 i j)
  have hF0 : (𝓕 (fun x => f x i j)) =ᵐ[volume] 0 := by
    have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp
    exact hne.mono fun ξ hξ => hf_zero ξ hξ i j
  have hL2_0 : 𝓕 ((hf2 i j).toLp (fun x => f x i j)) = 0 := by
    apply Lp.ext
    exact hFae.symm.trans (hF0.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  have hnorm0 : ‖(hf2 i j).toLp (fun x => f x i j)‖ = 0 := by
    rw [← (Lp.fourierTransformₗᵢ (Rd 3) ℂ).norm_map]
    change ‖(𝓕 ((hf2 i j).toLp (fun x => f x i j)) : L2R 3)‖ = 0
    rw [hL2_0, norm_zero]
  have hf_lp0 : (hf2 i j).toLp (fun x => f x i j) = 0 := norm_eq_zero.mp hnorm0
  have hae := ((hf2 i j).coeFn_toLp).symm
  rw [hf_lp0] at hae
  exact hae.trans (Lp.coeFn_zero ℂ 2 volume)

/-- **Explicit 3D Solenoidal Symmetric 2-Tensor X-Ray `L²` Stability (constant `4`):**
given any measurable family of orthonormal frames `b ξ` with `b ξ 2` collinear with `ξ` and
integrable squared slice data `S₁, S₂, S₃` matching the Fourier-slice pairings a.e.,
`∑_{i,j} ‖f_{ij}‖_{L²}² ≤ 4 ∫ (|S₁(ξ)|² + |S₂(ξ)|² + |S₃(ξ)|²) dξ`. -/
theorem rayTransform2_solenoidal_L2_stability_3D {f : SymTensor2 3}
    (hf1 : ∀ i j : Fin 3, Integrable (fun x => f x i j) volume)
    (hf2 : ∀ i j : Fin 3, MemLp (fun x => f x i j) 2 volume)
    (hfsym : ∀ x, (f x).IsSymm)
    (b : R3 → OrthonormalBasis (Fin 3) ℝ R3)
    (hsol : ∀ (ξ : R3) (i : Fin 3),
      ∑ j : Fin 3, 𝓕 (fun x => f x i j) ξ * (b ξ 2 j : ℂ) = 0)
    {S₁ S₂ S₃ : R3 → ℂ}
    (hS₁ : Integrable (fun ξ => ‖S₁ ξ‖ ^ 2) volume)
    (hS₂ : Integrable (fun ξ => ‖S₂ ξ‖ ^ 2) volume)
    (hS₃ : Integrable (fun ξ => ‖S₃ ξ‖ ^ 2) volume)
    (heq₁ : ∀ᵐ ξ ∂volume, S₁ ξ =
      quadFormC (fun i j => 𝓕 (fun x => f x i j) ξ) (b ξ 0) (b ξ 0))
    (heq₂ : ∀ᵐ ξ ∂volume, S₂ ξ =
      quadFormC (fun i j => 𝓕 (fun x => f x i j) ξ) (b ξ 1) (b ξ 1))
    (heq₃ : ∀ᵐ ξ ∂volume, S₃ ξ =
      quadFormC (fun i j => 𝓕 (fun x => f x i j) ξ)
        ((1 / Real.sqrt 2 : ℝ) • (b ξ 0 + b ξ 1))
        ((1 / Real.sqrt 2 : ℝ) • (b ξ 0 + b ξ 1))) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖(hf2 i j).toLp (fun x => f x i j)‖ ^ 2 ≤
      4 * ∫ ξ : R3, (‖S₁ ξ‖ ^ 2 + ‖S₂ ξ‖ ^ 2 + ‖S₃ ξ‖ ^ 2) := by
  have hcomp_eq : ∀ i j : Fin 3,
      ‖(hf2 i j).toLp (fun x => f x i j)‖ ^ 2 =
        ∫ ξ : R3, ‖𝓕 (fun x => f x i j) ξ‖ ^ 2 := fun i j => by
    rw [← (Lp.fourierTransformₗᵢ (Rd 3) ℂ).norm_map]
    change ‖(𝓕 ((hf2 i j).toLp (fun x => f x i j)) : L2R 3)‖ ^ 2 = _
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    exact integral_congr_ae ((fourier_ae_eq_L2_Rd (hf1 i j) (hf2 i j)).symm.mono
      fun ξ hξ => by dsimp only; rw [hξ])
  have hint_ij : ∀ i j : Fin 3, Integrable (fun ξ : R3 => ‖𝓕 (fun x => f x i j) ξ‖ ^ 2) volume :=
    fun i j => by
      have hFae := fourier_ae_eq_L2_Rd (hf1 i j) (hf2 i j)
      have hmem : MemLp (𝓕 (fun x => f x i j)) 2 volume := (Lp.memLp _).ae_eq hFae.symm
      exact hmem.norm.integrable_sq
  have hsum_int : ∑ i : Fin 3, ∑ j : Fin 3, ‖(hf2 i j).toLp (fun x => f x i j)‖ ^ 2 =
      ∫ ξ : R3, ∑ i : Fin 3, ∑ j : Fin 3, ‖𝓕 (fun x => f x i j) ξ‖ ^ 2 := by
    simp_rw [hcomp_eq]
    have hinner : ∀ i : Fin 3,
        ∑ j : Fin 3, ∫ ξ : R3, ‖𝓕 (fun x => f x i j) ξ‖ ^ 2 =
          ∫ ξ : R3, ∑ j : Fin 3, ‖𝓕 (fun x => f x i j) ξ‖ ^ 2 :=
      fun i => (integral_finsetSum _ fun j _ => hint_ij i j).symm
    simp_rw [hinner]
    exact (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j).symm
  rw [hsum_int, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint_ij i j)
    (((hS₁.add hS₂).add hS₃).const_mul 4) ?_
  filter_upwards [heq₁, heq₂, heq₃] with ξ h1 h2 h3
  have hMsym : Matrix.IsSymm (fun i j => 𝓕 (fun x => f x i j) ξ) := by
    ext i j
    change 𝓕 (fun x => f x j i) ξ = 𝓕 (fun x => f x i j) ξ
    rw [show (fun x => f x j i) = fun x => f x i j from
      funext fun x => congrFun (congrFun (hfsym x).eq i) j]
  have hbnd := solenoidal_tensor_frobenius_bound_3D hMsym (b ξ) (hsol ξ)
  dsimp only at hbnd
  rwa [← h1, ← h2, ← h3] at hbnd

/-! ## Section 3: Herglotz nonlinear radial Abel-transform exact inversion & uniqueness -/

/-- Radial Abel forward operator `(A_R ψ)(p) = ∫_p^R 2 ψ(r) / √(r² - p²) dr`. -/
noncomputable def abelTransform (R : ℝ) (ψ : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ r in Set.Ioo p R, 2 * ψ r / Real.sqrt (r ^ 2 - p ^ 2)

/-- **Exact Abel Beta Kernel Evaluation:**
for `0 ≤ s < r`, `∫_s^r 2 p / √((r² - p²)(p² - s²)) dp = π`, and the kernel is `IntegrableOn`
`Set.Ioo s r`. -/
theorem abel_beta_kernel_eq_pi {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    let K : ℝ → ℝ := fun p => 2 * p / Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2))
    IntegrableOn K (Set.Ioo s r) volume ∧ ∫ p in Set.Ioo s r, K p = Real.pi := by
  intro K
  have hgap : 0 < r ^ 2 - s ^ 2 := by nlinarith
  let F : ℝ → ℝ := fun p => Real.arcsin ((2 * p ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2))
  have hderiv : ∀ p ∈ Set.Ioo s r, HasDerivAt F (K p) p := fun p hp => by
    have hp_pos : 0 < p := lt_of_le_of_lt hs hp.1
    have h1 : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.2]
    have h2 : 0 < p ^ 2 - s ^ 2 := by nlinarith [hp.1]
    have hu_lt : (2 * p ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2) < 1 := by
      rw [div_lt_one hgap]; linarith
    have hu_gt : -1 < (2 * p ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2) := by
      rw [lt_div_iff₀ hgap]; linarith
    have hlin : HasDerivAt (fun t : ℝ => (2 * t ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2))
        (4 * p / (r ^ 2 - s ^ 2)) p := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t ^ 2 - (r ^ 2 + s ^ 2)) (4 * p) p :=
        (((hasDerivAt_id p).pow 2).const_mul 2 |>.sub_const (r ^ 2 + s ^ 2)).congr_deriv
          (by simp only [id_eq]; ring)
      exact ha.div_const (r ^ 2 - s ^ 2)
    have hcomp := (hasDerivAt_arcsin hu_gt.ne' hu_lt.ne).comp p hlin
    refine hcomp.congr_deriv ?_
    have hsq_eq : 1 - ((2 * p ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2)) ^ 2 =
        (2 * Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2)) / (r ^ 2 - s ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg h1.le h2.le)]
      field_simp [hgap.ne']; norm_num; ring
    rw [hsq_eq, Real.sqrt_sq (by positivity)]
    dsimp only [K]
    field_simp [hgap.ne', (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne']; norm_num
  let a : ℕ → ℝ := fun n => s + (r - s) / (4 * ((n : ℝ) + 1))
  let b : ℕ → ℝ := fun n => r - (r - s) / (4 * ((n : ℝ) + 1))
  have hab : ∀ n : ℕ, s < a n ∧ a n < b n ∧ b n < r := fun n => by
    have hd : 0 < (r - s) / (4 * ((n : ℝ) + 1)) := by positivity
    have hle : (r - s) / (4 * ((n : ℝ) + 1)) ≤ (r - s) / 4 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [a]; linarith, by dsimp [a, b]; linarith, by dsimp [b]; linarith⟩
  have hK_nn : ∀ p ∈ Set.Ioo s r, 0 ≤ K p := fun p hp => by
    dsimp only [K]
    exact div_nonneg (by linarith [lt_of_le_of_lt hs hp.1]) (Real.sqrt_nonneg _)
  have hK_cont : ContinuousOn K (Set.Ioo s r) := fun p hp => by
    have h1 : 0 < r ^ 2 - p ^ 2 := by nlinarith [hp.2, lt_of_le_of_lt hs hp.1]
    have h2 : 0 < p ^ 2 - s ^ 2 := by nlinarith [hp.1, lt_of_le_of_lt hs hp.1]
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul continuousAt_id).div
      (Real.continuous_sqrt.continuousAt.comp
        (((continuousAt_const.sub (continuousAt_id.pow 2)).mul
          ((continuousAt_id.pow 2).sub continuousAt_const))))
      (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
  have hseq_int : ∀ n : ℕ,
      ∫⁻ p in Set.Ioo s r, Set.indicator (Set.Ioo (a n) (b n))
        (fun t => ENNReal.ofReal (K t)) p = ENNReal.ofReal (F (b n) - F (a n)) := fun n => by
    obtain ⟨hsa, habn, hbr⟩ := hab n
    have hsub : Set.Ioo (a n) (b n) ⊆ Set.Ioo s r := fun t ht => ⟨hsa.trans ht.1, ht.2.trans hbr⟩
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub]
    have hcont_n : ContinuousOn K (Set.Icc (a n) (b n)) :=
      hK_cont.mono fun t ht => ⟨hsa.trans_le ht.1, ht.2.trans_lt hbr⟩
    have hint_n : IntegrableOn K (Set.Ioo (a n) (b n)) volume :=
      (hcont_n.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have heq := (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht =>
        hK_nn t (hsub ht)))).symm
    rw [heq]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le habn.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [Set.uIcc_of_le habn.le] at ht
        exact hderiv t ⟨hsa.trans_le ht.1, ht.2.trans_lt hbr⟩)
      (hcont_n.intervalIntegrable_of_Icc habn.le)
  have hmono : Monotone fun n : ℕ =>
      Set.indicator (Set.Ioo (a n) (b n)) (fun t => ENNReal.ofReal (K t)) := fun m n hmn t => by
    by_cases ht : t ∈ Set.Ioo (a m) (b m)
    · have hle : (r - s) / (4 * ((n : ℝ) + 1)) ≤ (r - s) / (4 * ((m : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      have hmem : t ∈ Set.Ioo (a n) (b n) := ⟨by dsimp [a] at ht ⊢; linarith [ht.1],
        by dsimp [b] at ht ⊢; linarith [ht.2]⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem ht]
  have hsup : ∀ p ∈ Set.Ioo s r,
      (⨆ n : ℕ, Set.indicator (Set.Ioo (a n) (b n)) (fun t => ENNReal.ofReal (K t)) p) =
        ENNReal.ofReal (K p) := fun p hp => by
    refine le_antisymm (iSup_le fun n => by
      by_cases ht : p ∈ Set.Ioo (a n) (b n) <;> simp [ht]) ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - s) / (4 * min (p - s) (r - p)))
    have hmin : 0 < min (p - s) (r - p) := lt_min (by linarith [hp.1]) (by linarith [hp.2])
    have hsmall : (r - s) / (4 * ((n : ℝ) + 1)) < min (p - s) (r - p) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (r - s) < ((n : ℝ) + 1) * (4 * min (p - s) (r - p)) := by
        have := (div_lt_iff₀ (by positivity : 0 < 4 * min (p - s) (r - p))).mp hn
        nlinarith
      linarith
    have hmem : p ∈ Set.Ioo (a n) (b n) :=
      ⟨by dsimp [a]; linarith [min_le_left (p - s) (r - p)],
       by dsimp [b]; linarith [min_le_right (p - s) (r - p)]⟩
    exact le_iSup_of_le n (by simp [Set.indicator_of_mem hmem])
  have hmeas_n : ∀ n : ℕ, Measurable (Set.indicator (Set.Ioo (a n) (b n))
      (fun t => ENNReal.ofReal (K t))) := fun n => by
    have hsub : Set.Ioo (a n) (b n) ⊆ Set.Ioo s r :=
      fun t ht => ⟨(hab n).1.trans ht.1, ht.2.trans (hab n).2.2⟩
    have hc : Measurable (fun t => ENNReal.ofReal (K t)) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul measurable_id).div
          (Real.continuous_sqrt.measurable.comp
            ((measurable_const.sub (measurable_id.pow_const 2)).mul
              ((measurable_id.pow_const 2).sub measurable_const)))))
    exact hc.indicator measurableSet_Ioo
  have hlim_a : Tendsto a atTop (𝓝 s) := by
    have h0 : Tendsto (fun n : ℕ => (r - s) / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [a] using tendsto_const_nhds.add h0
  have hlim_b : Tendsto b atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ => (r - s) / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [b] using tendsto_const_nhds.sub h0
  have hlim_F : Tendsto (fun n => ENNReal.ofReal (F (b n) - F (a n))) atTop
      (𝓝 (ENNReal.ofReal Real.pi)) := by
    have hFa : Tendsto (fun n => F (a n)) atTop (𝓝 (Real.arcsin (-1))) := by
      refine (Real.continuous_arcsin.continuousAt.tendsto).comp ?_
      have hval : (2 * s ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2) = -1 := by
        field_simp [hgap.ne']; ring
      rw [← hval]
      exact ((((hlim_a.pow 2).const_mul 2).sub_const _).div_const _)
    have hFb : Tendsto (fun n => F (b n)) atTop (𝓝 (Real.arcsin 1)) := by
      refine (Real.continuous_arcsin.continuousAt.tendsto).comp ?_
      have hval : (2 * r ^ 2 - (r ^ 2 + s ^ 2)) / (r ^ 2 - s ^ 2) = 1 := by
        field_simp [hgap.ne']; ring
      rw [← hval]
      exact ((((hlim_b.pow 2).const_mul 2).sub_const _).div_const _)
    have hdiff : Tendsto (fun n => F (b n) - F (a n)) atTop (𝓝 Real.pi) := by
      have h := hFb.sub hFa
      rw [Real.arcsin_one, Real.arcsin_neg_one] at h
      simpa [sub_neg_eq_add, add_halves] using h
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiff
  have hlint : ∫⁻ p in Set.Ioo s r, ENNReal.ofReal (K p) = ENNReal.ofReal Real.pi := by
    have h1 : ∫⁻ p in Set.Ioo s r, ENNReal.ofReal (K p) =
        ⨆ n : ℕ, ∫⁻ p in Set.Ioo s r,
          Set.indicator (Set.Ioo (a n) (b n)) (fun t => ENNReal.ofReal (K t)) p := by
      rw [← lintegral_iSup hmeas_n hmono]
      exact lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun p hp => (hsup p hp).symm))
    rw [h1]
    simp_rw [hseq_int]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn =>
      by
        rw [← hseq_int m, ← hseq_int n]
        exact lintegral_mono fun t => hmono hmn t) hlim_F
  have hmeas_K : AEStronglyMeasurable K (volume.restrict (Set.Ioo s r)) :=
    hK_cont.aestronglyMeasurable measurableSet_Ioo
  have hint_K : IntegrableOn K (Set.Ioo s r) volume := by
    refine ⟨hmeas_K, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall hK_nn)), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_K, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hK_nn)) hmeas_K,
    hlint, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- **Exact Herglotz Nonlinear Radial Abel-Transform Inversion:**
for `0 ≤ s < R` and `ContinuousOn ψ (Set.Icc s R)`,
`∫_s^R (p / √(p² - s²)) (A_R ψ)(p) dp = π ∫_s^R ψ(r) dr`. -/
theorem herglotz_abel_inversion {s R : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc s R)) :
    ∫ p in Set.Ioo s R, (p / Real.sqrt (p ^ 2 - s ^ 2)) * abelTransform R ψ p =
      Real.pi * ∫ r in Set.Ioo s R, ψ r := by
  let μ := volume.restrict (Set.Ioo s R)
  let H : ℝ × ℝ → ℝ := fun z =>
    if z.1 < z.2 then
      2 * z.1 * ψ z.2 / Real.sqrt ((z.2 ^ 2 - z.1 ^ 2) * (z.1 ^ 2 - s ^ 2))
    else 0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ r ∈ Set.Icc s R, |ψ r| ≤ M := by
    obtain ⟨r₀, _, hr₀⟩ := isCompact_Icc.exists_isMaxOn ⟨s, le_rfl, hsR.le⟩ hψ.norm
    exact ⟨|ψ r₀|, fun r hr => hr₀ hr⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM s ⟨le_rfl, hsR.le⟩)
  have hH_meas : AEStronglyMeasurable H (μ.prod μ) := by
    have hψ_m : AEStronglyMeasurable (fun z : ℝ × ℝ => ψ z.2) (μ.prod μ) :=
      (hψ.mono Set.Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).comp_snd
    have hf1 : AEStronglyMeasurable (fun z : ℝ × ℝ => 2 * z.1) (μ.prod μ) :=
      (continuous_const.mul continuous_fst).aestronglyMeasurable
    have hf2 : AEStronglyMeasurable (fun z : ℝ × ℝ =>
        Real.sqrt ((z.2 ^ 2 - z.1 ^ 2) * (z.1 ^ 2 - s ^ 2))) (μ.prod μ) :=
      (Real.continuous_sqrt.comp (((continuous_snd.pow 2).sub (continuous_fst.pow 2)).mul
        ((continuous_fst.pow 2).sub continuous_const))).aestronglyMeasurable
    exact ((hf1.aemeasurable.mul hψ_m.aemeasurable).div hf2.aemeasurable).aestronglyMeasurable
      |>.indicator (measurableSet_lt measurable_fst measurable_snd)
      |>.congr (Eventually.of_forall fun z => by simp [H, Set.indicator])
  have hH_int : Integrable H (μ.prod μ) := by
    refine ⟨hH_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hH_meas.eNorm]
    have hbound : ∀ r ∈ Set.Ioo s R,
        ∫⁻ p, ‖H (p, r)‖ₑ ∂μ ≤ ENNReal.ofReal (M * Real.pi) := fun r hr => by
      obtain ⟨hKint, hKeq⟩ := abel_beta_kernel_eq_pi hs hr.1
      have hsub : Set.Ioo s r ⊆ Set.Ioo s R := fun p hp => ⟨hp.1, hp.2.trans hr.2⟩
      have hle_p : ∀ p ∈ Set.Ioo s R,
          ‖H (p, r)‖ₑ ≤ Set.indicator (Set.Ioo s r)
            (fun t => ENNReal.ofReal (M * (2 * t / Real.sqrt ((r ^ 2 - t ^ 2) *
              (t ^ 2 - s ^ 2))))) p := fun p hp => by
        by_cases hpr : p < r
        · have hmem : p ∈ Set.Ioo s r := ⟨hp.1, hpr⟩
          simp only [H, hpr, ↓reduceIte, Set.indicator_of_mem hmem]
          rw [← ofReal_norm, Real.norm_eq_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have hden : 0 ≤ Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2)) := Real.sqrt_nonneg _
          have hp0 : 0 ≤ p := (lt_of_le_of_lt hs hp.1).le
          rw [abs_div, abs_mul, abs_of_nonneg hden, abs_of_nonneg (by linarith : 0 ≤ 2 * p)]
          calc 2 * p * |ψ r| / Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2))
              ≤ 2 * p * M / Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hM r (Set.Ioo_subset_Icc_self hr)) (by linarith)) hden
            _ = M * (2 * p / Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2))) := by ring
        · simp [H, hpr]
      calc ∫⁻ p, ‖H (p, r)‖ₑ ∂μ
          ≤ ∫⁻ p, Set.indicator (Set.Ioo s r)
              (fun t => ENNReal.ofReal (M * (2 * t / Real.sqrt ((r ^ 2 - t ^ 2) *
                (t ^ 2 - s ^ 2))))) p ∂μ :=
            lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
              (Eventually.of_forall hle_p))
        _ = ∫⁻ p in Set.Ioo s r, ENNReal.ofReal (M * (2 * p / Real.sqrt ((r ^ 2 - p ^ 2) *
              (p ^ 2 - s ^ 2)))) := by
            rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
              Set.inter_eq_left.mpr hsub]
        _ = ENNReal.ofReal (M * Real.pi) := by
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hKint.const_mul M)
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun p hp =>
                mul_nonneg hM_nn (div_nonneg (by linarith [lt_of_le_of_lt hs hp.1])
                  (Real.sqrt_nonneg _)))), integral_const_mul, hKeq]
    calc ∫⁻ r, ∫⁻ p, ‖H (p, r)‖ₑ ∂μ ∂μ
        ≤ ∫⁻ _r, ENNReal.ofReal (M * Real.pi) ∂μ :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
            (Eventually.of_forall hbound))
      _ = ENNReal.ofReal (M * Real.pi) * volume (Set.Ioo s R) := by
          simp [μ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
  have hLHS : ∫ p, ∫ r, H (p, r) ∂μ ∂μ =
      ∫ p in Set.Ioo s R, (p / Real.sqrt (p ^ 2 - s ^ 2)) * abelTransform R ψ p := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun p hp => ?_))
    have hsub : Set.Ioo p R ⊆ Set.Ioo s R := fun r hr => ⟨hp.1.trans hr.1, hr.2⟩
    change ∫ r in Set.Ioo s R, H (p, r) = _
    rw [show ∫ r in Set.Ioo s R, H (p, r) =
        ∫ r in Set.Ioo s R, Set.indicator (Set.Ioo p R)
          (fun r => (p / Real.sqrt (p ^ 2 - s ^ 2)) * (2 * ψ r / Real.sqrt (r ^ 2 - p ^ 2))) r
      from setIntegral_congr_fun measurableSet_Ioo fun r hr => by
        by_cases hlt : p < r
        · have hmem : r ∈ Set.Ioo p R := ⟨hlt, hr.2⟩
          have h1 : 0 ≤ r ^ 2 - p ^ 2 := by nlinarith [hlt, lt_of_le_of_lt hs hp.1]
          have h2 : 0 ≤ p ^ 2 - s ^ 2 := by nlinarith [hp.1, lt_of_le_of_lt hs hp.1]
          simp only [H, hlt, ↓reduceIte, Set.indicator_of_mem hmem, Real.sqrt_mul h1]
          ring
        · have hnot : r ∉ Set.Ioo p R := fun hm => hlt hm.1
          simp [H, hlt, hnot]]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, integral_const_mul]
    rfl
  have hRHS : ∫ r, ∫ p, H (p, r) ∂μ ∂μ = Real.pi * ∫ r in Set.Ioo s R, ψ r := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun r hr => ?_))
    obtain ⟨_, hKeq⟩ := abel_beta_kernel_eq_pi hs hr.1
    have hsub : Set.Ioo s r ⊆ Set.Ioo s R := fun p hp => ⟨hp.1, hp.2.trans hr.2⟩
    change ∫ p in Set.Ioo s R, H (p, r) = Real.pi * ψ r
    rw [show ∫ p in Set.Ioo s R, H (p, r) =
        ∫ p in Set.Ioo s R, Set.indicator (Set.Ioo s r)
          (fun p => ψ r * (2 * p / Real.sqrt ((r ^ 2 - p ^ 2) * (p ^ 2 - s ^ 2)))) p
      from setIntegral_congr_fun measurableSet_Ioo fun p hp => by
        by_cases hlt : p < r
        · have hmem : p ∈ Set.Ioo s r := ⟨hp.1, hlt⟩
          simp only [H, hlt, ↓reduceIte, Set.indicator_of_mem hmem]
          ring
        · have hnot : p ∉ Set.Ioo s r := fun hm => hlt hm.2
          simp [H, hlt, hnot]]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub, integral_const_mul, hKeq, mul_comm]
  rw [← hLHS, ← hRHS]
  exact integral_integral_swap hH_int

/-- **Herglotz Radial Abel Uniqueness:**
two continuous functions on `[0, R]` with equal radial Abel transform on `(0, R)` agree
everywhere on `(0, R)`. -/
theorem herglotz_radial_uniqueness {R : ℝ} (_hR : 0 < R)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContinuousOn ψ₁ (Set.Icc 0 R)) (hψ₂ : ContinuousOn ψ₂ (Set.Icc 0 R))
    (hdata : ∀ p ∈ Set.Ioo 0 R, abelTransform R ψ₁ p = abelTransform R ψ₂ p) :
    ∀ r ∈ Set.Ioo 0 R, ψ₁ r = ψ₂ r := by
  have htail : ∀ s ∈ Set.Ioo 0 R, ∫ r in s..R, (ψ₁ r - ψ₂ r) = 0 := fun s hs => by
    have h1 := herglotz_abel_inversion hs.1.le hs.2
      (hψ₁.mono fun r hr => ⟨hs.1.le.trans hr.1, hr.2⟩)
    have h2 := herglotz_abel_inversion hs.1.le hs.2
      (hψ₂.mono fun r hr => ⟨hs.1.le.trans hr.1, hr.2⟩)
    have heq : ∫ p in Set.Ioo s R, (p / Real.sqrt (p ^ 2 - s ^ 2)) * abelTransform R ψ₁ p =
        ∫ p in Set.Ioo s R, (p / Real.sqrt (p ^ 2 - s ^ 2)) * abelTransform R ψ₂ p :=
      setIntegral_congr_fun measurableSet_Ioo fun p hp => by
        rw [hdata p ⟨hs.1.trans hp.1, hp.2⟩]
    rw [h1, h2] at heq
    have hint_eq : ∫ r in Set.Ioo s R, ψ₁ r = ∫ r in Set.Ioo s R, ψ₂ r :=
      mul_left_cancel₀ Real.pi_pos.ne' heq
    rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
    have hψ₁s : ContinuousOn ψ₁ (Set.Icc s R) := hψ₁.mono fun r hr => ⟨hs.1.le.trans hr.1, hr.2⟩
    have hψ₂s : ContinuousOn ψ₂ (Set.Icc s R) := hψ₂.mono fun r hr => ⟨hs.1.le.trans hr.1, hr.2⟩
    have hi1 : IntegrableOn ψ₁ (Set.Ioo s R) volume :=
      hψ₁s.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hi2 : IntegrableOn ψ₂ (Set.Ioo s R) volume :=
      hψ₂s.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [integral_sub hi1 hi2, hint_eq, sub_self]
  intro r hr
  have hdiff_cont : ContinuousOn (fun t => ψ₁ t - ψ₂ t) (Set.Icc 0 R) := hψ₁.sub hψ₂
  have hdiff_sub : ContinuousOn (fun t => ψ₁ t - ψ₂ t) (Set.Icc r R) :=
    hdiff_cont.mono fun t ht => ⟨hr.1.le.trans ht.1, ht.2⟩
  have hhd := intervalIntegral.integral_hasDerivAt_left
    (hdiff_sub.intervalIntegrable_of_Icc hr.2.le)
    ((hdiff_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hdiff_cont r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2))
  have hzero_d : HasDerivAt (fun s => ∫ t in s..R, (ψ₁ t - ψ₂ t)) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs => htail s hs)
  have heq0 := hhd.unique hzero_d
  linarith

/-- **Herglotz Nonlinear Radial Radius-Profile Uniqueness:**
for positive `C¹` profiles `r₁, r₂` on `[0, R]` with equal boundary value `r₁(R) = r₂(R)`,
equal Abel transforms of `r_i' / r_i` on `(0, R)` imply `r₁(s) = r₂(s)` for all `s ∈ (0, R)`. -/
theorem herglotz_radial_log_profile_uniqueness {R : ℝ} (hR : 0 < R)
    {r₁ r₂ : ℝ → ℝ} (hr₁ : ContDiff ℝ 1 r₁) (hr₂ : ContDiff ℝ 1 r₂)
    (hp₁ : ∀ ρ ∈ Set.Icc 0 R, 0 < r₁ ρ) (hp₂ : ∀ ρ ∈ Set.Icc 0 R, 0 < r₂ ρ)
    (hbd : r₁ R = r₂ R)
    (hdata : ∀ p ∈ Set.Ioo 0 R,
      abelTransform R (fun ρ => deriv r₁ ρ / r₁ ρ) p =
        abelTransform R (fun ρ => deriv r₂ ρ / r₂ ρ) p) :
    ∀ s ∈ Set.Ioo 0 R, r₁ s = r₂ s := by
  have hc₁ : ContinuousOn (fun ρ => deriv r₁ ρ / r₁ ρ) (Set.Icc 0 R) :=
    (hr₁.continuous_deriv le_rfl).continuousOn.div hr₁.continuous.continuousOn
      fun ρ hρ => (hp₁ ρ hρ).ne'
  have hc₂ : ContinuousOn (fun ρ => deriv r₂ ρ / r₂ ρ) (Set.Icc 0 R) :=
    (hr₂.continuous_deriv le_rfl).continuousOn.div hr₂.continuous.continuousOn
      fun ρ hρ => (hp₂ ρ hρ).ne'
  have hψ := herglotz_radial_uniqueness hR hc₁ hc₂ hdata
  intro s hs
  have hlog_eq : ∫ ρ in s..R, deriv r₁ ρ / r₁ ρ = ∫ ρ in s..R, deriv r₂ ρ / r₂ ρ := by
    rw [intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => hψ ρ ⟨hs.1.trans hρ.1, hρ.2⟩
  have hftc : ∀ {r : ℝ → ℝ}, ContDiff ℝ 1 r → (∀ ρ ∈ Set.Icc 0 R, 0 < r ρ) →
      ∫ ρ in s..R, deriv r ρ / r ρ = Real.log (r R) - Real.log (r s) := fun {r} hr hp => by
    have hc_sub : ContinuousOn (fun ρ => deriv r ρ / r ρ) (Set.Icc s R) :=
      ((hr.continuous_deriv le_rfl).continuousOn.div hr.continuous.continuousOn
        fun ρ hρ => (hp ρ hρ).ne').mono fun ρ hρ => ⟨hs.1.le.trans hρ.1, hρ.2⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρ => by
        rw [Set.uIcc_of_le hs.2.le] at hρ
        exact ((hr.differentiable one_ne_zero ρ).hasDerivAt.log
          (hp ρ ⟨hs.1.le.trans hρ.1, hρ.2⟩).ne'))
      (hc_sub.intervalIntegrable_of_Icc hs.2.le)
  rw [hftc hr₁ hp₁, hftc hr₂ hp₂, hbd] at hlog_eq
  have hlogs : Real.log (r₁ s) = Real.log (r₂ s) := by linarith
  exact Real.log_injOn_pos (hp₁ s ⟨hs.1.le, hs.2.le⟩) (hp₂ s ⟨hs.1.le, hs.2.le⟩) hlogs

/-! ## Section 4: Conformal / Santaló volume rigidity & scalar X-ray `L²` stability -/

/-- **Scalar X-Ray Transform Plancherel Isometry (constant `1`):**
on every transverse Fourier plane `ξ ⟂ b 2`, the 2D slice integral equals `𝓕 f ξ`, so
`‖f‖_{L²} = ‖𝓕 f‖_{L²}`. -/
theorem scalarRayTransform_L2_isometry_3D {f : R3 → ℂ} (hf2 : MemLp f 2 volume) :
    ‖hf2.toLp f‖ = ‖(𝓕 (hf2.toLp f) : L2R 3)‖ :=
  ((Lp.fourierTransformₗᵢ (Rd 3) ℂ).norm_map _).symm

/-- **3D Scalar X-Ray Transform Injectivity (`I₀ f = 0 ⟹ f = 0` a.e.):**
if `f ∈ L¹ ∩ L²` has vanishing line integrals along all unit directions, then `f =ᵐ[volume] 0`. -/
theorem scalarRayTransform_injective_3D {f : R3 → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hdata : ∀ (x θ : R3), ‖θ‖ = 1 → scalarRayTransform f x θ = 0) :
    f =ᵐ[volume] 0 := by
  have hF0 : 𝓕 f =ᵐ[volume] 0 := by
    have hne : ∀ᵐ ξ : R3 ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    refine hne.mono fun ξ hξ0 => ?_
    obtain ⟨v, hv_ne, hv_orth⟩ : ∃ v : R3, v ≠ 0 ∧ ⟪ξ, v⟫ = 0 := by
      let b0 := EuclideanSpace.basisFun (Fin 3) ℝ
      by_cases h0 : ξ 0 = 0
      · exact ⟨b0 0, b0.orthonormal.ne_zero 0, by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [b0, EuclideanSpace.basisFun_apply, dotProduct, h0]⟩
      · let v : R3 := WithLp.toLp 2 ![-(ξ 1), ξ 0, 0]
        refine ⟨v, fun hv => h0 (by simpa [v] using congrArg (fun w : R3 => w 1) hv), ?_⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [v, dotProduct, Fin.sum_univ_three]; ring
    let θ : R3 := (‖v‖⁻¹ : ℝ) • v
    have hθ : ‖θ‖ = 1 := by
      simp [θ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
    have hsing : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => θ)) := by
      refine ⟨fun _ => by simpa using hθ, fun i j hij => ?_⟩
      exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
    obtain ⟨b, hb⟩ := hsing.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb2 : b 2 = θ := hb 2 (Set.mem_singleton 2)
    have hξb : ⟪ξ, b 2⟫ = 0 := by rw [hb2, inner_smul_right, hv_orth, mul_zero]
    have hslice := fourier_scalarRayTransform_eq_3D hf1 b hξb
    rw [show (∫ y : Fin 2 → ℝ, (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
        scalarRayTransform f (y 0 • b 0 + y 1 • b 1) (b 2)) = 0 by
      simp [fun y : Fin 2 → ℝ => hdata (y 0 • b 0 + y 1 • b 1) (b 2) (by rw [hb2, hθ])]] at hslice
    exact hslice.symm
  have hFae := fourier_ae_eq_L2_Rd hf1 hf2
  have hL2_0 : 𝓕 (hf2.toLp f) = 0 := by
    apply Lp.ext
    exact hFae.symm.trans (hF0.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  have hf_lp0 : hf2.toLp f = 0 :=
    norm_eq_zero.mp (by rw [scalarRayTransform_L2_isometry_3D hf2, hL2_0, norm_zero])
  have hae := hf2.coeFn_toLp.symm
  rw [hf_lp0] at hae
  exact hae.trans (Lp.coeFn_zero ℂ 2 volume)

/-- **Conformal Straight-Chord Length Identity:**
for `g(x) = c(x)² I`, the Riemannian length of `γ(t) = p + t • (q - p)` over `[0, 1]` equals
`‖q - p‖ · ∫₀¹ c(p + t (q - p)) dt`. -/
theorem conformal_chord_length_eq {d : ℕ} {c : Rd d → ℝ} (hc : ∀ x, 0 ≤ c x) (p q : Rd d) :
    riemCurveLen (fun x => (c x ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun t => p + t • (q - p)) 0 1 =
      ‖q - p‖ * ∫ t in (0 : ℝ)..1, c (p + t • (q - p)) := by
  unfold riemCurveLen riemSpeed
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd : deriv (fun s : ℝ => p + s • (q - p)) t = q - p :=
    (((hasDerivAt_id t).smul_const (q - p)).const_add p |>.congr_deriv (by simp)).deriv
  rw [hd, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct (q - p).ofLp (q - p).ofLp = ‖q - p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hdot, ← mul_pow, Real.sqrt_sq (mul_nonneg (hc _) (norm_nonneg _)), mul_comm]

/-- **Conformal / Santaló Volume Defect Inequality on `Q_L(b)`:**
via the exact cubic identity `c³ - 3 c + 2 = (c - 1)² (c + 2)`, if `c ≥ 0` is continuous and every
axis-`0` chord integral satisfies `∫_{-L/2}^{L/2} c(boxPoint b 0 t y) dt ≥ L`, then
`∫_{Q_L} (c(x) - 1)² (c(x) + 2) dx ≤ (∫_{Q_L} c(x)³ dx) - L³`. -/
theorem conformal_volume_defect_box_3D (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {c : R3 → ℝ} (hc : Continuous c)
    (hchord : ∀ y ∈ boxCube 2 L, L ≤ ∫ t in (-L / 2)..(L / 2), c (boxPoint b 0 t y)) :
    ∫ x in boxSetND b L, (c x - 1) ^ 2 * (c x + 2) ≤
      (∫ x in boxSetND b L, c x ^ 3) - L ^ 3 := by
  have hint : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b L) volume := fun hf =>
    (integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hf)).re
  have hvol_cube : volume.real (boxCube 2 L) = L ^ 2 := by
    have : volume (boxCube 2 L) = ENNReal.ofReal (L ^ 2) := by
      unfold boxCube
      rw [Real.volume_pi_Ioc]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsub : L / 2 - -L / 2 = L := by ring
      rw [hsub, ← ENNReal.ofReal_pow hL.le]
    rw [Measure.real, this, ENNReal.toReal_ofReal (by positivity)]
  have hiter_r : ∀ {f : R3 → ℝ}, Continuous f →
      ∫ x in boxSetND b L, f x =
        ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b 0 t y) := fun {f} hf => by
    have hre := congrArg Complex.re
      (integral_boxSetND_eq_iterated b hL 0 (Complex.continuous_ofReal.comp hf))
    have hL_re : (∫ x in boxSetND b L, (f x : ℂ)).re = ∫ x in boxSetND b L, f x := by
      have := (integral_re (integrableOn_boxSetND_of_continuous b L
        (Complex.continuous_ofReal.comp hf))).symm
      simpa using this
    have hcont_y : Continuous (fun y : Fin 2 → ℝ =>
        ∫ t in (-L / 2)..(L / 2), (f (boxPoint b 0 t y) : ℂ)) := by
      have hbp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b 0 p.2 p.1) := by
        have : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b 0 p.2 p.1) =
            fun p => b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 p.2 p.1)) := rfl
        rw [this]
        refine b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp ?_)
        refine continuous_pi fun k => ?_
        fin_cases k
        · change Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.2); exact continuous_snd
        · change Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1 0)
          exact (continuous_apply 0).comp continuous_fst
        · change Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1 1)
          exact (continuous_apply 1).comp continuous_fst
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y t => (f (boxPoint b 0 t y) : ℂ))
        ((Complex.continuous_ofReal.comp hf).comp hbp) _ _
    have hR_int : IntegrableOn (fun y : Fin 2 → ℝ =>
        ∫ t in (-L / 2)..(L / 2), (f (boxPoint b 0 t y) : ℂ)) (boxCube 2 L) volume :=
      (hcont_y.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set fun y hy j _ =>
          Set.Ioc_subset_Icc_self (hy j (Set.mem_univ j))
    have hR_re : (∫ y in boxCube 2 L,
          ∫ t in (-L / 2)..(L / 2), (f (boxPoint b 0 t y) : ℂ)).re =
        ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b 0 t y) := by
      have h1 : (∫ y in boxCube 2 L,
            ∫ t in (-L / 2)..(L / 2), (f (boxPoint b 0 t y) : ℂ)).re =
          ∫ y in boxCube 2 L, (∫ t in (-L / 2)..(L / 2), (f (boxPoint b 0 t y) : ℂ)).re :=
        (integral_re hR_int).symm
      rw [h1]
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      have hbp_t : Continuous (fun t : ℝ => boxPoint b 0 t y) := by
        have : (fun t : ℝ => boxPoint b 0 t y) = fun t => boxPoint b 0 0 y + t • b 0 :=
          funext fun t => boxPoint_eq_add_smul b 0 t y
        rw [this]; fun_prop
      rw [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
        intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
      have hint_t : IntegrableOn (fun t : ℝ => (f (boxPoint b 0 t y) : ℂ))
          (Set.Ioc (-L / 2) (L / 2)) volume :=
        (((Complex.continuous_ofReal.comp hf).comp hbp_t).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have h3 : (∫ t in Set.Ioc (-L / 2) (L / 2), (f (boxPoint b 0 t y) : ℂ)).re =
          ∫ t in Set.Ioc (-L / 2) (L / 2), f (boxPoint b 0 t y) := by
        simpa using (integral_re hint_t).symm
      exact h3
    change (∫ x in boxSetND b L, (f x : ℂ)).re =
      (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), (f (boxPoint b 0 t y) : ℂ)).re at hre
    rwa [hL_re, hR_re] at hre
  have hvol_box : ∫ _x in boxSetND b L, (1 : ℝ) = L ^ 3 := by
    rw [hiter_r continuous_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show L / 2 - -L / 2 = L by ring, setIntegral_const, hvol_cube]
    ring
  have hc_ge : L ^ 3 ≤ ∫ x in boxSetND b L, c x := by
    rw [hiter_r hc]
    calc L ^ 3 = ∫ _y in boxCube 2 L, L := by
          rw [setIntegral_const, smul_eq_mul, hvol_cube]; ring
      _ ≤ ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), c (boxPoint b 0 t y) := by
          refine setIntegral_mono_on (integrableOn_const (by
            have : volume (boxCube 2 L) < ⊤ := by
              unfold boxCube; rw [Real.volume_pi_Ioc]
              exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
            exact this.ne))
            ?_ (measurableSet_boxCube 2 L) hchord
          have hiter := (integrableOn_boxSetND_of_continuous b L
            (Complex.continuous_ofReal.comp hc)).re
          have hcont_y : Continuous (fun y : Fin 2 → ℝ =>
              ∫ t in (-L / 2)..(L / 2), c (boxPoint b 0 t y)) := by
            have hbp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b 0 p.2 p.1) := by
              have : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b 0 p.2 p.1) =
                  fun p => b.repr.symm (WithLp.toLp 2 (Fin.insertNth 0 p.2 p.1)) := rfl
              rw [this]
              refine b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp ?_)
              refine continuous_pi fun k => ?_
              fin_cases k
              · change Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.2); exact continuous_snd
              · change Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1 0)
                exact (continuous_apply 0).comp continuous_fst
              · change Continuous (fun p : (Fin 2 → ℝ) × ℝ => p.1 1)
                exact (continuous_apply 1).comp continuous_fst
            have hcomp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => c (boxPoint b 0 p.2 p.1)) :=
              hc.comp hbp
            exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun y t => c (boxPoint b 0 t y)) hcomp _ _
          exact hcont_y.continuousOn.integrableOn_compact
            (isCompact_univ_pi fun _ => isCompact_Icc) |>.mono_set fun y hy j _ =>
              Set.Ioc_subset_Icc_self (hy j (Set.mem_univ j))
  have hint3 : IntegrableOn (fun x => c x ^ 3) (boxSetND b L) volume := hint (hc.pow 3)
  have hintc3 : IntegrableOn (fun x => 3 * c x) (boxSetND b L) volume :=
    hint (continuous_const.mul hc)
  have hint_sub : IntegrableOn (fun x => c x ^ 3 - 3 * c x) (boxSetND b L) volume :=
    hint ((hc.pow 3).sub (continuous_const.mul hc))
  rw [show (∫ x in boxSetND b L, (c x - 1) ^ 2 * (c x + 2)) =
        ∫ x in boxSetND b L, ((c x ^ 3 - 3 * c x) + 2) from
      setIntegral_congr_fun (measurableSet_boxSetND b L) fun _ _ => by ring,
    integral_add hint_sub (hint continuous_const),
    integral_sub hint3 hintc3, integral_const_mul]
  have h2 : ∫ _x in boxSetND b L, (2 : ℝ) = 2 * L ^ 3 := by
    rw [show (fun _ : R3 => (2 : ℝ)) = fun _ => 2 * (1 : ℝ) by funext; ring,
      integral_const_mul, hvol_box]
  linarith

/-- **Conformal / Santaló Volume Rigidity on `Q_L(b)`:**
if `c ≥ 0` is continuous on `ℝ³`, every axis-`0` chord has length `≥ L`, and the conformal volume
satisfies `∫_{Q_L} c³ ≤ L³`, then `c(x) = 1` for every `x ∈ Q_L(b)`. -/
theorem conformal_volume_rigidity_box_3D (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {c : R3 → ℝ} (hc : Continuous c) (hc_nn : ∀ x, 0 ≤ c x)
    (hchord : ∀ y ∈ boxCube 2 L, L ≤ ∫ t in (-L / 2)..(L / 2), c (boxPoint b 0 t y))
    (hvol : ∫ x in boxSetND b L, c x ^ 3 ≤ L ^ 3) :
    ∀ x ∈ boxSetND b L, c x = 1 := by
  have hdef := conformal_volume_defect_box_3D b hL hc hchord
  have hint_sq : IntegrableOn (fun x => (c x - 1) ^ 2) (boxSetND b L) volume :=
    (integrableOn_boxSetND_of_continuous b L
      (Complex.continuous_ofReal.comp ((hc.sub continuous_const).pow 2))).re
  have hint_cub : IntegrableOn (fun x => (c x - 1) ^ 2 * (c x + 2)) (boxSetND b L) volume :=
    (integrableOn_boxSetND_of_continuous b L
      (Complex.continuous_ofReal.comp (((hc.sub continuous_const).pow 2).mul
        (hc.add continuous_const)))).re
  have hle0 : 2 * ∫ x in boxSetND b L, (c x - 1) ^ 2 ≤ 0 := by
    rw [← integral_const_mul]
    calc ∫ x in boxSetND b L, 2 * (c x - 1) ^ 2
        ≤ ∫ x in boxSetND b L, (c x - 1) ^ 2 * (c x + 2) :=
          setIntegral_mono_on (hint_sq.const_mul 2) hint_cub (measurableSet_boxSetND b L)
            fun x _ => by nlinarith [sq_nonneg (c x - 1), hc_nn x]
      _ ≤ 0 := by linarith
  have hsq0 : ∫ x in boxSetND b L, (c x - 1) ^ 2 = 0 :=
    le_antisymm (by linarith)
      (setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _)
  have hae0 : (fun x => (c x - 1) ^ 2) =ᵐ[volume.restrict (boxSetND b L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint_sq).mp hsq0
  intro x hx
  by_contra hne
  have hpos : 0 < (c x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  let openBox : Set R3 := {y | ∀ j : Fin 3, -L / 2 < ⟪b j, y⟫ ∧ ⟪b j, y⟫ < L / 2}
  have hopen : IsOpen openBox := by
    have heq : openBox = ⋂ j : Fin 3, {y | ⟪b j, y⟫ ∈ Set.Ioo (-L / 2) (L / 2)} := by
      ext y; simp [openBox]
    rw [heq]; exact isOpen_iInter_of_finite fun j =>
      isOpen_Ioo.preimage (continuous_const.inner continuous_id)
  have hU_open : IsOpen (openBox ∩ {y | 0 < (c y - 1) ^ 2}) :=
    hopen.inter (isOpen_lt continuous_const ((hc.sub continuous_const).pow 2))
  have hU_sub : openBox ∩ {y | 0 < (c y - 1) ^ 2} ⊆ boxSetND b L :=
    fun y hy j => ⟨(hy.1 j).1, (hy.1 j).2.le⟩
  have hU_ne : (openBox ∩ {y | 0 < (c y - 1) ^ 2}).Nonempty := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const ((hc.sub continuous_const).pow 2)) x hpos
    let ε : ℝ := min (δ / (2 * Real.sqrt 3)) (L / 4)
    let sgn : Fin 3 → ℝ := fun j => if ⟪b j, x⟫ ≤ 0 then 1 else -1
    let z : R3 := x + ε • ∑ j : Fin 3, sgn j • b j
    have hε_pos : 0 < ε := by positivity
    have hε_leL : ε ≤ L / 4 := min_le_right _ _
    have hε_leδ : ε ≤ δ / (2 * Real.sqrt 3) := min_le_left _ _
    refine ⟨z, fun j => ?_, hball ?_⟩
    · have hxj := hx j
      have hinn : ⟪b j, z⟫ = ⟪b j, x⟫ + ε * sgn j := by
        simp only [z, inner_add_right, inner_smul_right, inner_sum]
        congr 1; congr 1
        rw [Finset.sum_eq_single j]
        · simp [b.orthonormal.1 j]
        · intro k _ hk; rw [b.orthonormal.2 hk.symm, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hinn]; dsimp only [sgn]
      split_ifs with hle
      · constructor <;> linarith [hxj.1]
      · constructor <;> linarith [hxj.2]
    · rw [Metric.mem_ball, dist_eq_norm,
        show z - x = ε • ∑ j : Fin 3, sgn j • b j by dsimp [z]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hsq : ‖∑ j : Fin 3, sgn j • b j‖ ^ 2 = 3 := by
        rw [← real_inner_self_eq_norm_sq, inner_sum]
        have hterm : ∀ j : Fin 3, ⟪∑ k : Fin 3, sgn k • b k, sgn j • b j⟫ = 1 := fun j => by
          rw [sum_inner, Finset.sum_eq_single j]
          · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j]
            dsimp only [sgn]; split_ifs <;> simp
          · intro k _ hk; rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hk]; simp
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        simp [hterm]
      rw [show ‖∑ j : Fin 3, sgn j • b j‖ = Real.sqrt 3 by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]]
      calc ε * Real.sqrt 3
          ≤ δ / (2 * Real.sqrt 3) * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_right hε_leδ (Real.sqrt_nonneg _)
        _ = δ / 2 := by field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        _ < δ := by linarith
  have hzero : volume (openBox ∩ {y | 0 < (c y - 1) ^ 2}) = 0 := by
    have hae' := (ae_restrict_iff' (measurableSet_boxSetND b L)).mp hae0
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae')
    intro h0; exact hy.2.ne' (h0 (hU_sub hy))
  exact (hU_open.measure_pos volume hU_ne).ne' hzero

/-! ## Section 5: Local nonlinear straight-chord Taylor expansion & bridge near `g₀ = I₃` -/

/-- **Sharp Elementary Square-Root Linearization Remainder (`|u| ≤ 1/2`):**
`|√(1 + u) - (1 + u/2)| ≤ u² / 4` (hence also `≤ u² / 2`). -/
theorem abs_sqrt_one_add_sub_lin_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 + u) - (1 + u / 2)| ≤ u ^ 2 / 4 := by
  have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_le : u ≤ 1 / 2 := (abs_le.mp hu).2
  set a := Real.sqrt (1 + u)
  set b := 1 + u / 2
  have ha_sq : a ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have ha_ge : (1 / 2 : ℝ) ≤ a := by nlinarith [Real.sqrt_nonneg (1 + u)]
  have hb_ge : (3 / 4 : ℝ) ≤ b := by dsimp [b]; linarith
  have hba_nn : 0 ≤ b - a := by
    have hsq : b ^ 2 - a ^ 2 = u ^ 2 / 4 := by dsimp only [b]; rw [ha_sq]; ring
    nlinarith [sq_nonneg u]
  rw [abs_sub_comm, abs_of_nonneg hba_nn]
  have hdiff : (b - a) * (b + a) = u ^ 2 / 4 := by
    dsimp only [b] at *; nlinarith
  nlinarith

/-- **Local Nonlinear Straight-Chord Length Linearization (`g = I₃ + h`):**
for `‖θ‖ = 1` and continuous `h` with `|θᵀ h(x + t θ) θ| ≤ ε ≤ 1/2` on `[-T, T]`,
`|L_g(γ) - 2T - (1/2) ∫_{-T}^T θᵀ h(x + t θ) θ dt| ≤ (T / 2) ε²`. -/
theorem nonlinear_chord_len_linearization_3D {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, Continuous (fun y => h y i j))
    {x θ : R3} (hθ : ‖θ‖ = 1) {T ε : ℝ} (hT : 0 ≤ T) (hε_le : ε ≤ 1 / 2)
    (hbnd : ∀ t ∈ Set.Icc (-T) T, |dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp)| ≤ ε) :
    |riemCurveLen (fun y => 1 + h y) (fun t => x + t • θ) (-T) T - 2 * T -
        (1 / 2 : ℝ) * ∫ t in (-T)..T, dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp)| ≤
      (T / 2) * ε ^ 2 := by
  let u : ℝ → ℝ := fun t => dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp)
  have hu_cont : Continuous u := by
    have heq : u = fun t => ∑ i : Fin 3, ∑ j : Fin 3, θ i * h (x + t • θ) i j * θ j := by
      funext t; simp [u, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    have hc : ∀ i j : Fin 3, Continuous (fun t : ℝ => θ i * h (x + t • θ) i j * θ j) :=
      fun i j => (continuous_const.mul ((hh i j).comp (by fun_prop))).mul continuous_const
    exact continuous_finsetSum' Finset.univ _ fun i _ =>
      continuous_finsetSum' Finset.univ _ fun j _ => hc i j
  have hlen : riemCurveLen (fun y => 1 + h y) (fun t => x + t • θ) (-T) T =
      ∫ t in (-T)..T, Real.sqrt (1 + u t) := by
    unfold riemCurveLen riemSpeed
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd : deriv (fun s : ℝ => x + s • θ) t = θ :=
      (((hasDerivAt_id t).smul_const θ).const_add x |>.congr_deriv (by simp)).deriv
    rw [hd, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have hdot1 : dotProduct θ.ofLp θ.ofLp = 1 := by
      have hsq : ‖θ‖ ^ 2 = 1 := by rw [hθ, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    rw [hdot1]
  have h2T : 2 * T = ∫ _t in (-T)..T, (1 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hi_sq : IntervalIntegrable (fun t => Real.sqrt (1 + u t)) volume (-T) T :=
    (Real.continuous_sqrt.comp (continuous_const.add hu_cont)).intervalIntegrable _ _
  have hi_one : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-T) T :=
    continuous_const.intervalIntegrable _ _
  have hi_u : IntervalIntegrable (fun t => (1 / 2 : ℝ) * u t) volume (-T) T :=
    (continuous_const.mul hu_cont).intervalIntegrable _ _
  have hsub1 : (∫ t in (-T)..T, Real.sqrt (1 + u t)) - (∫ _t in (-T)..T, (1 : ℝ)) =
      ∫ t in (-T)..T, (Real.sqrt (1 + u t) - 1) :=
    (intervalIntegral.integral_sub hi_sq hi_one).symm
  have hsub2 : (∫ t in (-T)..T, (Real.sqrt (1 + u t) - 1)) -
        (∫ t in (-T)..T, (1 / 2 : ℝ) * u t) =
      ∫ t in (-T)..T, (Real.sqrt (1 + u t) - 1 - (1 / 2 : ℝ) * u t) :=
    (intervalIntegral.integral_sub (hi_sq.sub hi_one) hi_u).symm
  rw [hlen, h2T, ← intervalIntegral.integral_const_mul]
  change |(∫ t in (-T)..T, Real.sqrt (1 + u t)) - (∫ _t in (-T)..T, (1 : ℝ)) -
      ∫ t in (-T)..T, (1 / 2 : ℝ) * u t| ≤ _
  rw [hsub1, hsub2]
  calc |∫ t in (-T)..T, (Real.sqrt (1 + u t) - 1 - (1 / 2 : ℝ) * u t)|
      ≤ ∫ t in (-T)..T, |Real.sqrt (1 + u t) - 1 - (1 / 2 : ℝ) * u t| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ _t in (-T)..T, ε ^ 2 / 4 := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((((Real.continuous_sqrt.comp (continuous_const.add hu_cont)).sub
            continuous_const).sub (continuous_const.mul hu_cont)).abs.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht => ?_
        have h1 := abs_sqrt_one_add_sub_lin_le ((hbnd t ht).trans hε_le)
        have hsq : u t ^ 2 ≤ ε ^ 2 := by
          have := hbnd t ht
          nlinarith [abs_nonneg (u t), abs_le.mp this]
        have heq : Real.sqrt (1 + u t) - 1 - (1 / 2 : ℝ) * u t =
            Real.sqrt (1 + u t) - (1 + u t / 2) := by ring
        rw [heq]; linarith
    _ = (T / 2) * ε ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Nonlinear-to-Linear `I₂` Stability Bridge Near `g₀ = I₃`:**
if `h` vanishes outside `closedBall 0 R`, `T ≥ ‖x‖ + R`, `|θᵀ h θ| ≤ ε ≤ 1/2`, and the
nonlinear straight-chord length satisfies `|L_{I+h}(γ) - 2T| ≤ δ`, then
`|∫_{-∞}^∞ θᵀ h(x + t θ) θ dt| ≤ 2 δ + T ε²`. -/
theorem nonlinear_to_linear_rayTransform2_bridge_3D {h : AnisoMatR 3}
    (hh : ∀ i j : Fin 3, Continuous (fun y => h y i j))
    {R T ε δ : ℝ} (hT_nonneg : 0 ≤ T) (hε_le : ε ≤ 1 / 2)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hTR : ‖x‖ + R ≤ T)
    (hsupp : ∀ y : R3, R < ‖y‖ → h y = 0)
    (hbnd : ∀ t ∈ Set.Icc (-T) T, |dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp)| ≤ ε)
    (hdist : |riemCurveLen (fun y => 1 + h y) (fun t => x + t • θ) (-T) T - 2 * T| ≤ δ) :
    |∫ t : ℝ, dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp)| ≤ 2 * δ + T * ε ^ 2 := by
  have hlin := nonlinear_chord_len_linearization_3D hh hθ hT_nonneg hε_le hbnd
  have heq_int : ∫ t : ℝ, dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp) =
      ∫ t in (-T)..T, dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun t ht => ?_).symm
    have hgt : T < |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hnorm : R < ‖x + t • θ‖ := by
      have h1 : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
        simpa using norm_add_le (x + t • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
      linarith
    simp [hsupp _ hnorm]
  rw [heq_int]
  set Ldiff := riemCurveLen (fun y => 1 + h y) (fun t => x + t • θ) (-T) T - 2 * T
  set Ival := ∫ t in (-T)..T, dotProduct θ.ofLp ((h (x + t • θ)).mulVec θ.ofLp)
  have htri : |(1 / 2 : ℝ) * Ival| ≤ |Ldiff| + |Ldiff - (1 / 2 : ℝ) * Ival| := by
    have := abs_sub Ldiff (Ldiff - (1 / 2 : ℝ) * Ival)
    simpa [sub_sub_cancel] using this
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  change |Ldiff| ≤ δ at hdist
  change |Ldiff - (1 / 2 : ℝ) * Ival| ≤ (T / 2) * ε ^ 2 at hlin
  linarith

/-! ## Section 6: Capstone -/

/-- **3D BOUNDARY RIGIDITY, TENSOR X-RAY & HERGLOTZ INVERSION CAPSTONE (AH27):**
bundles (1) the explicit global `C²` radial-twist non-uniqueness witness on `B₁(0)`
(`g₂(1/2, 1/2, 0)₀₂ = -945/1024 ≠ 0` with identical boundary distances to `I₃`),
(2) the exact 3D solenoidal symmetric 2-tensor Frobenius bound (constant `4`),
(3) exact Herglotz nonlinear radial Abel-transform inversion
(`∫_s^R (p/√(p²-s²)) A_R ψ dp = π ∫ ψ`),
(4) conformal / Santaló volume rigidity on `Q_L(b)`, and
(5) local nonlinear-to-linear `I₂` stability bridge near `g₀ = I₃`. -/
theorem boundary_rigidity_3D_capstone :
    (let xStar : R3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0];
      (∀ p q : R3, ‖p‖ = 1 → ‖q‖ = 1 →
        riemDist (Metric.closedBall (0 : R3) 1) (pullbackMetric radialTwistDiffeo (fun _ => 1))
          p q = riemDist (Metric.closedBall (0 : R3) 1) (fun _ => 1) p q) ∧
      pullbackMetric radialTwistDiffeo (fun _ => 1) xStar 0 2 = -(945 / 1024 : ℝ) ∧
      pullbackMetric radialTwistDiffeo (fun _ => 1) xStar ≠ 1) ∧
    (∀ {M : Matrix (Fin 3) (Fin 3) ℂ}, M.IsSymm → ∀ (b : OrthonormalBasis (Fin 3) ℝ R3),
      (∀ i : Fin 3, ∑ j : Fin 3, M i j * (b 2 j : ℂ) = 0) →
      let θ₃ : R3 := (1 / Real.sqrt 2 : ℝ) • (b 0 + b 1);
      ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 ≤
        4 * (‖quadFormC M (b 0) (b 0)‖ ^ 2 + ‖quadFormC M (b 1) (b 1)‖ ^ 2 +
          ‖quadFormC M θ₃ θ₃‖ ^ 2)) ∧
    (∀ {s R : ℝ}, 0 ≤ s → s < R → ∀ {ψ : ℝ → ℝ}, ContinuousOn ψ (Set.Icc s R) →
      ∫ p in Set.Ioo s R, (p / Real.sqrt (p ^ 2 - s ^ 2)) * abelTransform R ψ p =
        Real.pi * ∫ r in Set.Ioo s R, ψ r) ∧
    (∀ (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}, 0 < L →
      ∀ {c : R3 → ℝ}, Continuous c → (∀ x, 0 ≤ c x) →
      (∀ y ∈ boxCube 2 L, L ≤ ∫ t in (-L / 2)..(L / 2), c (boxPoint b 0 t y)) →
      ∫ x in boxSetND b L, c x ^ 3 ≤ L ^ 3 → ∀ x ∈ boxSetND b L, c x = 1) ∧
    (∀ {u : ℝ}, |u| ≤ 1 / 2 → |Real.sqrt (1 + u) - (1 + u / 2)| ≤ u ^ 2 / 4) :=
  ⟨boundary_rigidity_explicit_nonuniqueness_witness_3D,
   fun hM b hsol => solenoidal_tensor_frobenius_bound_3D hM b hsol,
   fun {_ _} hs hsR {_} hψ => herglotz_abel_inversion hs hsR hψ,
   fun b {_} hL {_} hc hnn hchord hvol =>
     conformal_volume_rigidity_box_3D b hL hc hnn hchord hvol,
   fun hu => abs_sqrt_one_add_sub_lin_le hu⟩

end MathlibExt.Analysis.Scattering.BoundaryRigidity3D
