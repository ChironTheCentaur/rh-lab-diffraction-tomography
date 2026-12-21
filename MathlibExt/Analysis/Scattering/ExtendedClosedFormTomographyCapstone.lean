/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
public import MathlibExt.Analysis.Scattering.RefractiveIndexTomography
public import MathlibExt.Analysis.Scattering.ExplicitSampleComplexity
public import MathlibExt.Analysis.Scattering.ActiveResolventBounds3D
public import MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D
public import MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D

/-!
# Extended closed-form diffraction tomography capstone: Track AG + Track AH (AH7)

This module is pure assembly joining the Track AG true closure (`AG7`, PR `#901`) with all six
Track AH extensions into a single closed-form capstone with zero drift:

1. **Clause 1 (`AG7`, `#901`):** `physical_diffraction_tomography_true_closure.{u, v}` — all 83
   clauses preserved byte-exact via `type_of%`.
2. **Clause 2 (`AH1`, `#903`):** `calderon_eit_closed_form_capstone` — DC `d ≥ 3`
   Sylvester–Uhlmann, DC 2D Bukhgeim, and AC 2D elementary log-stability via the Liouville
   transform.
3. **Clause 3 (`AH2`, `#904`):** `refractive_index_tomography_closed_form_capstone` —
   wavelength-parameterized `Δu + k² n u = 0`, explicit Born error budget and `elemBornRadius3D`,
   optical/acoustic 3D+2D reductions, and Mandache sharpness.
4. **Clause 4 (`AH3`, `#906`):** `explicit_sample_complexity_closed_form_capstone` —
   zero-`Nat.find` 2D finite search, 3D cap sample/net budgets, and explicit `elemGridSize3D`.
5. **Clause 5 (`AH4`, `#907`):** `active_resolvent_bounds_closed_form_capstone` — explicit
   Neumann contrast-Lipschitz bound, near-passive and near-damped active balls, joint `(k', η)`
   box eliminating `∀ᶠ`, and zero-`∃ δ₀` active noisy stability thresholds.
6. **Clause 6 (`AH5`, `#908`):** `matched_space_mandache_3D_closed_form_capstone` — elementary
   `Cᵐ_c(X) ↪ H^α(ℝ³)` embedding, matched-space two-sided `log (1/δ)` brackets on
   `InSobolevClass3D`, no-Hölder theorems, explicit `gammaForEps`, and strict exponent bracket.
7. **Clause 7 (`AH6`, `#909`):** `high_frequency_increasing_stability_closed_form_capstone` —
   zero-visibility high-`k` Sobolev stability, vanishing limit `k → ∞`, automatic Ewald
   visibility, Schrödinger `q = k² η` and optimal-`k(δ)` Hölder collapse, hybrid `min` bound, and
   `Ḣ^s` interpolation.

No existing file is modified. All results depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExtendedClosedFormTomographyCapstone

universe u v

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyTrueClosure
  (physical_diffraction_tomography_true_closure)
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
  (calderon_eit_closed_form_capstone)
open MathlibExt.Analysis.Scattering.RefractiveIndexTomography
  (refractive_index_tomography_closed_form_capstone)
open MathlibExt.Analysis.Scattering.ExplicitSampleComplexity
  (explicit_sample_complexity_closed_form_capstone)
open MathlibExt.Analysis.Scattering.ActiveResolventBounds3D
  (active_resolvent_bounds_closed_form_capstone)
open MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D
  (matched_space_mandache_3D_closed_form_capstone)
open MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D
  (high_frequency_increasing_stability_closed_form_capstone)

/-- **EXTENDED CLOSED-FORM TOMOGRAPHY CAPSTONE (Track AG + Track AH).**
Same configuration and hypotheses as `physical_diffraction_tomography_true_closure`. Clause 1
preserves all 83 clauses of `AG7` byte-exact; clauses 2–7 fold in the capstones of `AH1`–`AH6`. -/
theorem extended_closed_form_tomography_capstone
    (ν : ℝ) (hν : 0 < ν) {k : ℝ} (hk : 0 < k) {X3 : Set R3} (hX3 : MeasurableSet X3)
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {M B α_s c δb : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) (hδb : 0 < δb)
    {k2 : ℝ} (hk2 : 0 < k2) :
    -- 1. Track AG7 true closure (all 83 clauses byte-exact, #901)
    type_of% (physical_diffraction_tomography_true_closure.{u, v}
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2) ∧
    -- 2. AH1: Calderón / Liouville EIT (#903)
    type_of% calderon_eit_closed_form_capstone ∧
    -- 3. AH2: Wavelength refractive-index, optical & acoustic tomography (#904)
    type_of% refractive_index_tomography_closed_form_capstone ∧
    -- 4. AH3: Explicit sample complexity & choice-free 2D/3D grids (#906)
    type_of% explicit_sample_complexity_closed_form_capstone ∧
    -- 5. AH4: Active resolvent bounds, joint box & zero-∃ δ₀ threshold (#907)
    type_of% active_resolvent_bounds_closed_form_capstone ∧
    -- 6. AH5: Matched-space H^α Mandache 3D & two-sided log(1/δ) brackets (#908)
    type_of% matched_space_mandache_3D_closed_form_capstone ∧
    -- 7. AH6: High-frequency increasing stability & Schrödinger Hölder collapse (#909)
    type_of% high_frequency_increasing_stability_closed_form_capstone :=
  ⟨physical_diffraction_tomography_true_closure.{u, v}
      ν hν hk hX3 hR3 hX3sub hRL3 hd hXd hRd hXdsub hRLd hM hB hαs hc hδb hk2,
    calderon_eit_closed_form_capstone,
    refractive_index_tomography_closed_form_capstone,
    explicit_sample_complexity_closed_form_capstone,
    active_resolvent_bounds_closed_form_capstone,
    matched_space_mandache_3D_closed_form_capstone,
    high_frequency_increasing_stability_closed_form_capstone⟩

end MathlibExt.Analysis.Scattering.ExtendedClosedFormTomographyCapstone
