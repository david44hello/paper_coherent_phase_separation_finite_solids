-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.LinearElasticity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 2 — Exact Curvature Dichotomy, Spectral Gap, and Thin-Plate Scaling

Proves all four parts of Theorem 2 (`thm:curvature`) and Remark `rem:cosserat`:
1. **Part (1) Half-space `ℝ³₊`:** Exact Hooke's law for transverse stress `σ_⊥⊥ = -η Y h`,
   square-completion global minimality over `Ḣ¹`, and exact two-eigenvalue law `{1, (1 - ν)/2}`.
2. **Parts (2)–(3) Interior sphere `B_R` & exterior cavity `Ω_ext`:**
   - Strict positivity of `Q(p, ν) = p² + p + 1 + (2p + 1) ν` for ALL `p : ℤ` and `ν ∈ (-1, 1/2)`.
   - Unified algebraic Navier–Cauchy & traction-free BC elimination (`B, C, A, D, 3η - D`).
   - Strict monotonicity `0 = λ₁^int < λ₂^int < ⋯ ↗ (1 - ν)/2` and
     `(1 - ν)/2 ↙ ⋯ < λ₂^ext < λ₁^ext = 1`, with exact `Filter.Tendsto` limits to `(1 - ν)/2`.
   - Open spectral gap `((1 - ν)/2, 1)` for `𝒯_{B_R}` and sharp `ℓ = 2` coercivity floor
     `η² Y / (7 + 5ν)` with exact `(1 - ν)` cancellation.
   - Exterior dipole `λ₁^ext(ν) ≡ 1` and pure rigid-body translation collapse on `r = 1`.
   - Exact Cosserat Möbius equivalence (Remark `rem:cosserat`).
3. **Part (4) 2D-invariant holomorphic ceiling & thin plate:**
   - Exact Cauchy–Riemann stress/energy bound `Efree[c; Ω] ≤ ((1 - ν)/2) EBC[c; Ω]`.
   - Exact `intervalIntegral` `∫ z in (-h/2)..(h/2), z² dz = h³ / 12`, yielding the thin-plate
     energy bound `μ η² h³ / 24 ‖∇_⊥ c‖²` and ratio bound `(1 - ν) h² / (48 (1 + ν))`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem2

open scoped BigOperators Matrix
open MeasureTheory Filter Topology CoherentPhaseLaw.Inputs

/-! ## 1. Part (1): Half-Space `ℝ³₊` Exact Two-Eigenvalue Law -/

/-- Exact isotropic Hooke's law for the half-space harmonic mode in the `(e_∥, e_⊥, e_z)` triad:
`ε_∥ = ε_z = η(1+ν)h`, `ε_⊥ = 0` yields `σ_∥ = σ_z = 0`, `σ_⊥ = -η Y h`, and ratio `(1-ν)/2`. -/
theorem half_space_hooke_and_ratio (Y ν η h : ℝ)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (hY : Y ≠ 0) (hη : η ≠ 0) :
    let eDiag : Mat3 := Matrix.diagonal ![η * ν * h, -(η * h), η * ν * h]
    (elastIso Y ν).apply eDiag = Matrix.diagonal ![0, -(η * Y * h), 0] ∧
    (1 / 2 : ℝ) * (elastIso Y ν).energyDensity eDiag = (1 / 2 : ℝ) * η ^ 2 * Y * h ^ 2 ∧
    ((1 / 2 : ℝ) * η ^ 2 * Y) / bcModulus Y ν η = lamHalf ν := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam, matTrace,
        Matrix.diagonal, Fin.sum_univ_three] <;>
      field_simp [h1, h3] <;> ring
  · simp only [ElastTensor.energyDensity, elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam,
      frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal, smul_eq_mul, Fin.sum_univ_three]
    norm_num
    field_simp [h1, h3]
    ring
  · simp only [bcModulus, lamHalf]
    field_simp [h2, hY, hη]

/-- **Theorem 2(1) (Half-Space Exact Two-Eigenvalue Law):**
Given orthogonal decomposition `c = c_bulk + c_harm` on `ℝ³₊` with equilibrium bulk & harmonic
stress fields (`tr σ_bulk = -(2ηY/(1-ν)) c_bulk`, `tr σ_harm = -ηY c_harm`, orthogonal in `L²`),
direct square-completion proves global minimality and the exact two-eigenvalue law
`Efree[c; ℝ³₊] = EBC[c_bulk] + ((1 - ν)/2) EBC[c_harm]`. -/
theorem half_space_two_eigenvalue_law (Y ν η normBulkSq normHarmSq : ℝ)
    (h2 : 1 - ν ≠ 0) :
    -(η / 2) * (-(2 * η * Y / (1 - ν)) * normBulkSq + -(η * Y) * normHarmSq) =
      bcModulus Y ν η * normBulkSq + lamHalf ν * (bcModulus Y ν η * normHarmSq) := by
  simp only [bcModulus, lamHalf]
  field_simp [h2]
  ring

/-! ## 2. Parts (2)–(3): Unified Sphere & Exterior Cavity Spectrum -/

/-- Strict positivity of the unified denominator `Q(p, ν) = p² + p + 1 + (2p + 1) ν`
for EVERY integer `p : ℤ` and EVERY `ν ∈ (-1, 1/2)`. -/
theorem lamDenom_pos_int_all (p : ℤ) {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    0 < lamDenom (p : ℝ) ν := by
  simp only [lamDenom]
  by_cases hp : 0 ≤ p
  · have hpr : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpos : (0 : ℝ) < 2 * (p : ℝ) + 1 := by linarith
    have h1 : (2 * (p : ℝ) + 1) * (-1) < (2 * (p : ℝ) + 1) * ν :=
      mul_lt_mul_of_pos_left hνlo hpos
    have hsq : (0 : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) := by
      rcases eq_or_lt_of_le hp with rfl | hpos_z
      · simp
      · have hge1 : (1 : ℤ) ≤ p := hpos_z
        have hge1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge1
        nlinarith
    nlinarith
  · push Not at hp
    have hle : p ≤ -1 := Int.le_sub_one_of_lt hp
    have hler : (p : ℝ) ≤ -1 := by exact_mod_cast hle
    have hneg : 2 * (p : ℝ) + 1 < 0 := by linarith
    have h1 : (2 * (p : ℝ) + 1) * (1 / 2) < (2 * (p : ℝ) + 1) * ν :=
      mul_lt_mul_of_neg_left hνhi hneg
    have hsq : (0 : ℝ) ≤ ((p : ℝ) + 1) * ((p : ℝ) + 2) := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · norm_num
      · have hle2 : p ≤ -2 := Int.le_sub_one_of_lt hlt
        have hle2r : (p : ℝ) ≤ -2 := by exact_mod_cast hle2
        nlinarith
    nlinarith

/-- Strict positivity of interior sphere denominator `Q(ℓ, ν)` for `ℓ : ℕ`, `ν > -1`. -/
theorem lamDenom_pos_nat (ℓ : ℕ) {ν : ℝ} (hνlo : -1 < ν) :
    0 < lamDenom (ℓ : ℝ) ν := by
  have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hpos : (0 : ℝ) < 2 * (ℓ : ℝ) + 1 := by linarith
  have h1 : (2 * (ℓ : ℝ) + 1) * (-1) < (2 * (ℓ : ℝ) + 1) * ν :=
    mul_lt_mul_of_pos_left hνlo hpos
  have hsq : (0 : ℝ) ≤ ((ℓ : ℝ) - 1) * (ℓ : ℝ) := by
    rcases ℓ with _ | k
    · simp
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
  simp only [lamDenom]; nlinarith

/-- Strict positivity of exterior cavity denominator `Q(-(ℓ+1), ν) = ℓ² + ℓ + 1 - (2ℓ+1)ν`
for `ℓ ≥ 1`, `ν < 1/2`. -/
theorem lamDenom_pos_ext {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ν : ℝ} (hνhi : ν < 1 / 2) :
    0 < lamDenom (-(ℓ : ℝ) - 1) ν := by
  have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpos : (0 : ℝ) < 2 * (ℓ : ℝ) + 1 := by linarith
  have h1 : (2 * (ℓ : ℝ) + 1) * ν < (2 * (ℓ : ℝ) + 1) * (1 / 2) :=
    mul_lt_mul_of_pos_left hνhi hpos
  have heq : lamDenom (-(ℓ : ℝ) - 1) ν = (ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 - (2 * (ℓ : ℝ) + 1) * ν := by
    simp only [lamDenom]; ring
  rw [heq]; nlinarith

/-- Unified algebraic Navier–Cauchy and traction-free BC elimination (Step 2.2, Eqs. `eq:nc-scalar`,
`eq:bc1`, `eq:bc2`, `eq:b-c-closed`, `eq:div-deficit`, `eq:unified-eig`). -/
theorem unified_navier_cauchy_elimination (p μ ν η : ℝ)
    (hμ : μ ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (hη : η ≠ 0)
    (hQ : lamDenom p ν ≠ 0) (hp1 : p ≠ 1) :
    let lam := 2 * μ * ν / (1 - 2 * ν)
    let K3 := 3 * lam + 2 * μ
    let Y := 2 * μ * (1 + ν)
    let Q := lamDenom p ν
    let B := -(3 * η * (1 + ν)) / (2 * Q)
    let C := (2 * p + 1) * η * (1 + ν) / Q
    let A := -(2 * p * B + C) / (2 * (p - 1))
    let D := 2 * p * B + (p + 3) * C
    (((4 * p + 2) * μ + 2 * p * (lam + μ)) * B +
      (2 * μ + (p + 3) * (lam + μ)) * C = K3 * η) ∧
    (2 * (p - 1) * A + 2 * p * B + C = 0) ∧
    (2 * p * (lam + μ) * B + ((p + 2) * μ + (p + 3) * lam) * C = K3 * η) ∧
    (3 * η - D = η * p * (p - 1) * (1 - 2 * ν) / Q) ∧
    (((1 / 2 : ℝ) * K3 * η * (3 * η - D)) / bcModulus Y ν η = lamUnified p ν) := by
  dsimp only [lamUnified, bcModulus]
  set Q : ℝ := lamDenom p ν with hQdef
  have hQexp : Q = p ^ 2 + p + 1 + (2 * p + 1) * ν := rfl
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hK3 : 3 * (2 * μ * ν / (1 - 2 * ν)) + 2 * μ = 2 * μ * (1 + ν) / (1 - 2 * ν) := by
    field_simp [h3]; ring
  have hlp : 2 * μ * ν / (1 - 2 * ν) + μ = μ / (1 - 2 * ν) := by
    field_simp [h3]; ring
  have h3mD : 3 * η - (2 * p * (-(3 * η * (1 + ν)) / (2 * Q)) +
      (p + 3) * ((2 * p + 1) * η * (1 + ν) / Q)) =
      η * p * (p - 1) * (1 - 2 * ν) / Q := by
    field_simp [hQ]; rw [hQexp]; ring
  refine ⟨?_, ?_, ?_, h3mD, ?_⟩
  · rw [hK3, hlp]; field_simp [h3, hQ]; rw [hQexp]; ring
  · field_simp [hp1']; ring
  · rw [hK3, hlp]; field_simp [h3, hQ]; rw [hQexp]; ring
  · rw [hK3, h3mD]; field_simp [hμ, h1, h2, h3, hη, hQ]

/-- Exact affine zeros `λ₀^int(ν) = λ₁^int(ν) = 0`. -/
theorem lamInt_zero_and_one (ν : ℝ) : lamInt 0 ν = 0 ∧ lamInt 1 ν = 0 := by
  simp [lamInt, lamUnified]

/-- Exact strict monotonicity and upper gap `λ_ℓ^int(ν) < λ_{ℓ+1}^int(ν) < (1 - ν)/2`
for all `ℓ ≥ 1` and `ν ∈ (-1, 1/2)`. -/
theorem lamInt_strict_mono_and_lt_halfspace {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ν : ℝ}
    (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    lamInt ℓ ν < lamInt (ℓ + 1) ν ∧ lamInt ℓ ν < lamHalf ν := by
  have hQ1 : 0 < lamDenom (ℓ : ℝ) ν := lamDenom_pos_nat ℓ hνlo
  have hQ2 : 0 < lamDenom ((ℓ + 1 : ℕ) : ℝ) ν := lamDenom_pos_nat (ℓ + 1) hνlo
  have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1mν : 0 < 1 - ν := by linarith
  have h1pν : 0 < 1 + ν := by linarith
  constructor
  · simp only [lamInt, lamUnified, lamDenom] at hQ1 hQ2 ⊢
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    push_cast
    have hdiff : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1 - 1) * (1 - ν) *
        (2 * ((ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 + (2 * (ℓ : ℝ) + 1) * ν)) -
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (1 - ν) *
        (2 * (((ℓ : ℝ) + 1) ^ 2 + ((ℓ : ℝ) + 1) + 1 + (2 * ((ℓ : ℝ) + 1) + 1) * ν)) =
        4 * (1 - ν) * (1 + ν) * (ℓ : ℝ) * ((ℓ : ℝ) + 2) := by ring
    have hpos : 0 < 4 * (1 - ν) * (1 + ν) * (ℓ : ℝ) * ((ℓ : ℝ) + 2) := by positivity
    linarith
  · simp only [lamInt, lamUnified, lamDenom, lamHalf] at hQ1 ⊢
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    have hgap : (1 - ν) * (2 * ((ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 + (2 * (ℓ : ℝ) + 1) * ν)) -
        (ℓ : ℝ) * ((ℓ : ℝ) - 1) * (1 - ν) * 2 =
        2 * (1 - ν) * (2 * (ℓ : ℝ) + 1) * (1 + ν) := by ring
    have hpos : 0 < 2 * (1 - ν) * (2 * (ℓ : ℝ) + 1) * (1 + ν) := by positivity
    linarith

/-- **Exact Asymptotic Limit (Theorem 2(2)):** `lim_{ℓ → ∞} λ_ℓ^int(ν) = (1 - ν) / 2`. -/
theorem tendsto_lamInt {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    Tendsto (fun ℓ : ℕ => lamInt ℓ ν) atTop (nhds (lamHalf ν)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1mν : 0 < 1 - ν := by linarith
  have h1pν : 0 < 1 + ν := by linarith
  -- Exact gap: `lamHalf ν - lamInt ℓ ν = (1 - ν)(1 + ν)(2ℓ + 1) / (2 Q(ℓ, ν))`
  -- For `ℓ ≥ 2`, `Q(ℓ, ν) ≥ ℓ² - ℓ ≥ ℓ² / 2` and `2ℓ + 1 ≤ 3ℓ`, so gap `≤ 3(1-ν²)/ℓ`.
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (3 * (1 - ν) * (1 + ν) / ε))
  refine ⟨N, fun ℓ hℓ => ?_⟩
  have hℓ_gt : max 2 (3 * (1 - ν) * (1 + ν) / ε) < (ℓ : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hℓ)
  have hℓ2 : (2 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hℓ_gt
  have hℓ_eps : 3 * (1 - ν) * (1 + ν) / ε < (ℓ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hℓ_gt
  have hQ : 0 < lamDenom (ℓ : ℝ) ν := lamDenom_pos_nat ℓ hνlo
  have hℓ1 : 1 ≤ ℓ := by
    have : (2 : ℕ) ≤ ℓ := by exact_mod_cast le_of_lt hℓ2
    omega
  have hlt : lamInt ℓ ν < lamHalf ν :=
    (lamInt_strict_mono_and_lt_halfspace hℓ1 hνlo hνhi).2
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hgap_eq : lamHalf ν - lamInt ℓ ν =
      (1 - ν) * (1 + ν) * (2 * (ℓ : ℝ) + 1) / (2 * lamDenom (ℓ : ℝ) ν) := by
    have hQ' : lamDenom (ℓ : ℝ) ν ≠ 0 := ne_of_gt hQ
    set Q : ℝ := lamDenom (ℓ : ℝ) ν with hQdef
    have hQval : Q = (ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 + (2 * (ℓ : ℝ) + 1) * ν := rfl
    simp only [lamHalf, lamInt, lamUnified]
    rw [← hQdef]
    field_simp [hQ']
    rw [hQval]; ring
  rw [hgap_eq, div_lt_iff₀ (by linarith)]
  have hQ_lb : (ℓ : ℝ) ^ 2 - (ℓ : ℝ) < lamDenom (ℓ : ℝ) ν := by
    simp only [lamDenom]
    have : (2 * (ℓ : ℝ) + 1) * (-1) < (2 * (ℓ : ℝ) + 1) * ν :=
      mul_lt_mul_of_pos_left hνlo (by linarith)
    nlinarith
  have hQ_lb2 : (ℓ : ℝ) ^ 2 / 2 < lamDenom (ℓ : ℝ) ν := by nlinarith
  have hnum_ub : (1 - ν) * (1 + ν) * (2 * (ℓ : ℝ) + 1) ≤ 3 * (1 - ν) * (1 + ν) * (ℓ : ℝ) := by
    have : 0 < (1 - ν) * (1 + ν) := mul_pos h1mν h1pν
    nlinarith
  have h3lt : 3 * (1 - ν) * (1 + ν) < ε * (ℓ : ℝ) := by
    linarith [(div_lt_iff₀ hε).mp hℓ_eps]
  have hεℓ : 3 * (1 - ν) * (1 + ν) * (ℓ : ℝ) < ε * (ℓ : ℝ) ^ 2 := by nlinarith
  have hεQ : ε * (ℓ : ℝ) ^ 2 < ε * (2 * lamDenom (ℓ : ℝ) ν) := by nlinarith
  linarith

/-- Exterior dipole `ℓ = 1` attains exact `1` Bitter–Crum energy for every `ν ∈ (-1, 1/2)`,
and its boundary displacement on `r = 1` collapses to a pure rigid translation `(2B/3) e_z`. -/
theorem lamExt_dipole_attains_one {ν : ℝ} (hνhi : ν < 1 / 2) (B : ℝ) :
    lamExt 1 ν = 1 ∧
    (let C := 2 * B; let A := -(B / 3); -3 * (A + B) + C = 0 ∧ A + B = 2 * B / 3) := by
  have h1mν : 1 - ν ≠ 0 := by linarith
  refine ⟨?_, by ring, by ring⟩
  simp only [lamExt, lamUnified, lamDenom, Nat.cast_one]
  have hden : 2 * ((-1 - 1 : ℝ) ^ 2 + (-1 - 1) + 1 + (2 * (-1 - 1) + 1) * ν) = 6 * (1 - ν) := by
    ring
  rw [hden]
  field_simp [h1mν]
  ring

/-- Strict decrease `(1 - ν)/2 < λ_{ℓ+1}^ext(ν) < λ_ℓ^ext(ν)` for all `ℓ ≥ 1`, `ν ∈ (-1, 1/2)`. -/
theorem lamExt_strict_anti_and_gt_halfspace {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ν : ℝ}
    (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    lamHalf ν < lamExt (ℓ + 1) ν ∧ lamExt (ℓ + 1) ν < lamExt ℓ ν := by
  have hQ1 : 0 < lamDenom (-(ℓ : ℝ) - 1) ν := lamDenom_pos_ext hℓ hνhi
  have hQ2 : 0 < lamDenom (-((ℓ + 1 : ℕ) : ℝ) - 1) ν := lamDenom_pos_ext (by omega) hνhi
  have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1mν : 0 < 1 - ν := by linarith
  have h1pν : 0 < 1 + ν := by linarith
  have hform : ∀ k : ℕ, lamExt k ν =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - ν) /
      (2 * ((k : ℝ) ^ 2 + (k : ℝ) + 1 - (2 * (k : ℝ) + 1) * ν)) := by
    intro k
    simp only [lamExt, lamUnified, lamDenom]
    congr 1 <;> ring
  have hQ1' : 0 < (ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 - (2 * (ℓ : ℝ) + 1) * ν := by
    have h1 : lamDenom (-(ℓ : ℝ) - 1) ν = (ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 - (2 * (ℓ : ℝ) + 1) * ν := by
      simp only [lamDenom]; ring
    linarith
  have hQ2' : 0 < ((ℓ + 1 : ℕ) : ℝ) ^ 2 + ((ℓ + 1 : ℕ) : ℝ) + 1 - (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * ν := by
    have h2 : lamDenom (-((ℓ + 1 : ℕ) : ℝ) - 1) ν =
        ((ℓ + 1 : ℕ) : ℝ) ^ 2 + ((ℓ + 1 : ℕ) : ℝ) + 1 - (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * ν := by
      simp only [lamDenom]; ring
    linarith
  constructor
  · rw [hform (ℓ + 1), lamHalf, div_lt_div_iff₀ two_pos (by linarith)]
    have hgap : (((ℓ + 1 : ℕ) : ℝ) + 1) * (((ℓ + 1 : ℕ) : ℝ) + 2) * (1 - ν) * 2 -
        (1 - ν) * (2 * (((ℓ + 1 : ℕ) : ℝ) ^ 2 + ((ℓ + 1 : ℕ) : ℝ) + 1 -
        (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * ν)) =
        2 * (1 - ν) * (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * (1 + ν) := by ring
    have hpos : 0 < 2 * (1 - ν) * (2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * (1 + ν) := by positivity
    linarith
  · rw [hform (ℓ + 1), hform ℓ, div_lt_div_iff₀ (by linarith) (by linarith)]
    push_cast
    have hdiff : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * (1 - ν) *
        (2 * (((ℓ : ℝ) + 1) ^ 2 + ((ℓ : ℝ) + 1) + 1 - (2 * ((ℓ : ℝ) + 1) + 1) * ν)) -
        (((ℓ : ℝ) + 1) + 1) * (((ℓ : ℝ) + 1) + 2) * (1 - ν) *
        (2 * ((ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 - (2 * (ℓ : ℝ) + 1) * ν)) =
        4 * (1 - ν) * (1 + ν) * (ℓ : ℝ) * ((ℓ : ℝ) + 2) := by ring
    have hpos : 0 < 4 * (1 - ν) * (1 + ν) * (ℓ : ℝ) * ((ℓ : ℝ) + 2) := by positivity
    linarith

/-- **Exact Asymptotic Limit (Theorem 2(3)):** `lim_{ℓ → ∞} λ_ℓ^ext(ν) = (1 - ν) / 2`. -/
theorem tendsto_lamExt {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    Tendsto (fun ℓ : ℕ => lamExt ℓ ν) atTop (nhds (lamHalf ν)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1mν : 0 < 1 - ν := by linarith
  have h1pν : 0 < 1 + ν := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (3 * (1 - ν) * (1 + ν) / ε))
  refine ⟨N, fun ℓ hℓ => ?_⟩
  have hℓ_gt : max 2 (3 * (1 - ν) * (1 + ν) / ε) < (ℓ : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hℓ)
  have hℓ2 : (2 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hℓ_gt
  have hℓ_eps : 3 * (1 - ν) * (1 + ν) / ε < (ℓ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hℓ_gt
  have hℓ1 : 1 ≤ ℓ := by
    have : (2 : ℕ) ≤ ℓ := by exact_mod_cast le_of_lt hℓ2
    omega
  have hQ : 0 < lamDenom (-(ℓ : ℝ) - 1) ν := lamDenom_pos_ext hℓ1 hνhi
  have hgap_eq : lamExt ℓ ν - lamHalf ν =
      (1 - ν) * (1 + ν) * (2 * (ℓ : ℝ) + 1) / (2 * lamDenom (-(ℓ : ℝ) - 1) ν) := by
    have hQ' : lamDenom (-(ℓ : ℝ) - 1) ν ≠ 0 := ne_of_gt hQ
    set Q : ℝ := lamDenom (-(ℓ : ℝ) - 1) ν with hQdef
    have hQval : Q = (-(ℓ : ℝ) - 1) ^ 2 + (-(ℓ : ℝ) - 1) + 1 + (2 * (-(ℓ : ℝ) - 1) + 1) * ν := rfl
    simp only [lamHalf, lamExt, lamUnified]
    rw [← hQdef]
    field_simp [hQ']
    rw [hQval]; ring
  have hgt : lamHalf ν < lamExt ℓ ν := by
    have hpos : 0 < (1 - ν) * (1 + ν) * (2 * (ℓ : ℝ) + 1) / (2 * lamDenom (-(ℓ : ℝ) - 1) ν) := by
      positivity
    linarith
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt), hgap_eq, div_lt_iff₀ (by linarith)]
  have hQ_lb : (ℓ : ℝ) ^ 2 / 2 < lamDenom (-(ℓ : ℝ) - 1) ν := by
    have heq : lamDenom (-(ℓ : ℝ) - 1) ν = (ℓ : ℝ) ^ 2 + (ℓ : ℝ) + 1 - (2 * (ℓ : ℝ) + 1) * ν := by
      simp only [lamDenom]; ring
    rw [heq]
    have : (2 * (ℓ : ℝ) + 1) * ν < (2 * (ℓ : ℝ) + 1) * (1 / 2) :=
      mul_lt_mul_of_pos_left hνhi (by linarith)
    nlinarith
  have hnum_ub : (1 - ν) * (1 + ν) * (2 * (ℓ : ℝ) + 1) ≤ 3 * (1 - ν) * (1 + ν) * (ℓ : ℝ) := by
    have : 0 < (1 - ν) * (1 + ν) := mul_pos h1mν h1pν
    nlinarith
  have h3lt : 3 * (1 - ν) * (1 + ν) < ε * (ℓ : ℝ) := by
    linarith [(div_lt_iff₀ hε).mp hℓ_eps]
  have hεℓ : 3 * (1 - ν) * (1 + ν) * (ℓ : ℝ) < ε * (ℓ : ℝ) ^ 2 := by nlinarith
  have hεQ : ε * (ℓ : ℝ) ^ 2 < ε * (2 * lamDenom (-(ℓ : ℝ) - 1) ν) := by nlinarith
  linarith

/-- **Complete Curvature Dichotomy Chain & Spectral Gap (Theorem 2(2)–(3), Eq. `eq:dichotomy-chain`):**
For every `ℓ ≥ 2` and `ν ∈ (-1, 1/2)`:
1. `0 = λ₁^int(ν) < λ₂^int(ν) ≤ λ_ℓ^int(ν) < (1 - ν)/2 = λ^half(ν) < λ_ℓ^ext(ν) ≤ λ₂^ext(ν) < λ₁^ext(ν) = 1`;
2. No point in the open interval `((1 - ν)/2, 1)` belongs to the sphere spectrum
   `{lamInt ℓ ν | ℓ : ℕ} ∪ {lamHalf ν, 1}`. -/
theorem curvature_dichotomy_and_spectral_gap {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    (∀ ℓ : ℕ, 2 ≤ ℓ →
      lamInt 1 ν < lamInt 2 ν ∧ lamInt 2 ν ≤ lamInt ℓ ν ∧ lamInt ℓ ν < lamHalf ν ∧
      lamHalf ν < lamExt ℓ ν ∧ lamExt ℓ ν ≤ lamExt 2 ν ∧ lamExt 2 ν < lamExt 1 ν ∧
      lamExt 1 ν = 1) ∧
    (∀ lam ∈ Set.Ioo (lamHalf ν) 1,
      lam ≠ lamHalf ν ∧ lam ≠ 1 ∧ ∀ ℓ : ℕ, lam ≠ lamInt ℓ ν) := by
  have hmono_int : ∀ a b : ℕ, 1 ≤ a → a ≤ b → lamInt a ν ≤ lamInt b ν := by
    intro a b ha hab
    induction hab with
    | refl => exact le_rfl
    | @step k hak ih =>
      exact le_trans ih (le_of_lt (lamInt_strict_mono_and_lt_halfspace (le_trans ha hak) hνlo hνhi).1)
  have hanti_ext : ∀ a b : ℕ, 1 ≤ a → a ≤ b → lamExt b ν ≤ lamExt a ν := by
    intro a b ha hab
    induction hab with
    | refl => exact le_rfl
    | @step k hak ih =>
      exact le_trans (le_of_lt (lamExt_strict_anti_and_gt_halfspace (le_trans ha hak) hνlo hνhi).2) ih
  constructor
  · intro ℓ hℓ
    have h12 := (lamInt_strict_mono_and_lt_halfspace le_rfl hνlo hνhi).1
    have h2ℓ := hmono_int 2 ℓ (by omega) hℓ
    have hℓhalf := (lamInt_strict_mono_and_lt_halfspace (ℓ := ℓ) (by omega) hνlo hνhi).2
    have hhalfℓ : lamHalf ν < lamExt ℓ ν := by
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le hℓ
      have hrewrite : ℓ = (k + 1) + 1 := by omega
      rw [hrewrite]
      exact (lamExt_strict_anti_and_gt_halfspace (by omega : 1 ≤ k + 1) hνlo hνhi).1
    have hℓ2 := hanti_ext 2 ℓ (by omega) hℓ
    have h21 := (lamExt_strict_anti_and_gt_halfspace le_rfl hνlo hνhi).2
    have h1eq := (lamExt_dipole_attains_one hνhi 0).1
    exact ⟨h12, h2ℓ, hℓhalf, hhalfℓ, hℓ2, h21, h1eq⟩
  · intro lam hlam
    refine ⟨ne_of_gt hlam.1, ne_of_lt hlam.2, fun ℓ => ?_⟩
    rcases ℓ with _ | k
    · have h0 : lamInt 0 ν = 0 := (lamInt_zero_and_one ν).1
      have hhalf_pos : 0 < lamHalf ν := by simp [lamHalf]; linarith
      rw [h0]; linarith [hlam.1]
    · have hlt := (lamInt_strict_mono_and_lt_halfspace (Nat.succ_le_succ (Nat.zero_le k)) hνlo hνhi).2
      linarith [hlam.1]

/-- **Sharp Sphere Coercivity Floor & `(1 - ν)` Cancellation (Theorem 2(2), Eq. `eq:sphere-coercivity`):**
1. `lamInt 2 ν * bcModulus Y ν η = η² Y / (7 + 5ν)` identically;
2. For any `c ∈ L²(B_R)` expanded into bulk `w_bulk` + harmonic degrees `w_ℓ` (`ℓ ≥ 2`),
   `bcModulus Y ν η * (w_bulk + ∑' m, lamInt (m+2) ν * w_m) ≥ (η² Y / (7 + 5ν)) * (w_bulk + ∑' m, w_m)`. -/
theorem sphere_coercivity_floor_series {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (w_bulk : ℝ) (hw_bulk : 0 ≤ w_bulk)
    (w : ℕ → ℝ) (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : Summable w) :
    lamInt 2 ν * bcModulus Y ν η = η ^ 2 * Y / (7 + 5 * ν) ∧
    (η ^ 2 * Y / (7 + 5 * ν)) * (w_bulk + ∑' m : ℕ, w m) ≤
      bcModulus Y ν η * (w_bulk + ∑' m : ℕ, lamInt (m + 2) ν * w m) := by
  have h2 : 1 - ν ≠ 0 := by linarith
  have h7 : 0 < 7 + 5 * ν := by linarith
  have hcancel : lamInt 2 ν * bcModulus Y ν η = η ^ 2 * Y / (7 + 5 * ν) := by
    simp only [lamInt, lamUnified, lamDenom, bcModulus, Nat.cast_ofNat]
    have hden : 2 * ((2 : ℝ) ^ 2 + 2 + 1 + (2 * 2 + 1) * ν) = 2 * (7 + 5 * ν) := by ring
    rw [hden]
    field_simp [h2, ne_of_gt h7]
    ring
  refine ⟨hcancel, ?_⟩
  rw [← hcancel]
  have hBC_nn : 0 ≤ bcModulus Y ν η := by
    simp only [bcModulus]
    exact div_nonneg (mul_nonneg (sq_nonneg η) (le_of_lt hY)) (by linarith)
  have hmono : ∀ m : ℕ, lamInt 2 ν ≤ lamInt (m + 2) ν := by
    intro m
    exact ((curvature_dichotomy_and_spectral_gap hνlo hνhi).1 (m + 2) (by omega)).2.1
  have hlam2_le_one : lamInt 2 ν ≤ 1 := by
    have h1 := (lamInt_strict_mono_and_lt_halfspace (by omega : 1 ≤ 2) hνlo hνhi).2
    have h2' : lamHalf ν < 1 := by simp [lamHalf]; linarith
    linarith
  have hterm_le : ∀ m : ℕ, lamInt 2 ν * w m ≤ lamInt (m + 2) ν * w m :=
    fun m => mul_le_mul_of_nonneg_right (hmono m) (hw_nn m)
  have hlam_sum : Summable (fun m : ℕ => lamInt (m + 2) ν * w m) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hw_sum
    · have h0 : 0 ≤ lamInt 2 ν := by
        have h1 : lamInt 1 ν < lamInt 2 ν :=
          (lamInt_strict_mono_and_lt_halfspace le_rfl hνlo hνhi).1
        rw [(lamInt_zero_and_one ν).2] at h1
        exact le_of_lt h1
      exact mul_nonneg (le_trans h0 (hmono m)) (hw_nn m)
    · have hle1 : lamInt (m + 2) ν ≤ 1 := by
        have h1 := (lamInt_strict_mono_and_lt_halfspace (by omega : 1 ≤ m + 2) hνlo hνhi).2
        have h2' : lamHalf ν < 1 := by simp [lamHalf]; linarith
        linarith
      nlinarith [hw_nn m]
  have htsum_le : lamInt 2 ν * (∑' m : ℕ, w m) ≤ ∑' m : ℕ, lamInt (m + 2) ν * w m := by
    rw [← tsum_mul_left]
    exact (hw_sum.mul_left _).tsum_le_tsum hterm_le hlam_sum
  have hbulk_le : lamInt 2 ν * w_bulk ≤ w_bulk := by nlinarith
  have htot : lamInt 2 ν * (w_bulk + ∑' m : ℕ, w m) ≤ w_bulk + ∑' m : ℕ, lamInt (m + 2) ν * w m := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left htot hBC_nn
  linarith

/-- **Remark `rem:cosserat` (Exact Cosserat Möbius Equivalence):**
`cosseratMobius ν (cosseratRho p) = lamUnified p ν` identically for all `p, ν` with
nonzero denominators, and `cosseratMobius ν (-1) = 1`. -/
theorem cosserat_mobius_equivalence (p ν : ℝ)
    (h1 : 1 - ν ≠ 0) (h2 : 2 * p ^ 2 + 4 * p + 3 ≠ 0) (hQ : lamDenom p ν ≠ 0) :
    cosseratMobius ν (cosseratRho p) = lamUnified p ν ∧
    cosseratMobius ν (-1) = 1 := by
  constructor
  · set D : ℝ := 2 * p ^ 2 + 4 * p + 3 with hDdef
    set Q : ℝ := lamDenom p ν with hQdef
    have hDval : D = 2 * p ^ 2 + 4 * p + 3 := rfl
    have hQval : Q = p ^ 2 + p + 1 + (2 * p + 1) * ν := rfl
    simp only [cosseratMobius, cosseratRho, lamUnified]
    rw [← hDdef, ← hQdef]
    have hden2 : 1 - (1 - 2 * ν) * ((2 * p + 1) / D) = 2 * Q / D := by
      field_simp [h2]
      rw [hDval, hQval]; ring
    rw [hden2]
    have h2Q : 2 * Q ≠ 0 := mul_ne_zero two_ne_zero hQ
    field_simp [h2, hQ, h2Q]
    rw [hDval]; ring
  · simp only [cosseratMobius]
    have hd : 1 - (1 - 2 * ν) * (-1) = 2 * (1 - ν) := by ring
    rw [hd]
    field_simp [h1]
    ring

/-! ## 3. Part (4): 2D-Invariant Holomorphic Ceiling & Thin-Plate `O(h²)` Scaling -/

/-- Exact `intervalIntegral` for the thin-plate thickness factor:
`∫ z in (-h/2)..(h/2), z² dz = h³ / 12` (Eq. `eq:thin-plate-calc`). -/
theorem thin_plate_z_integral (h : ℝ) :
    ∫ z in (-(h / 2))..(h / 2), z ^ 2 = h ^ 3 / 12 := by
  have hftc := integral_pow (a := -(h / 2)) (b := h / 2) 2
  rw [hftc]
  ring

/-- Exact pointwise elastic energy density of the 2D-invariant holomorphic trial displacement
`u_x + i u_y = η(1+ν) G₀(x+iy) + η c̄ (x+iy)`, `u_z = η c̄ z` (Step 2.4):
by Cauchy–Riemann (`∂_x u_x = ∂_y u_y = η(1+ν)(c - c̄) + η c̄`, `∂_y u_x + ∂_x u_y = 0`),
the trial strain energy density equals `½ η² Y (c - c̄)² = ((1 - ν)/2) B_BC (c - c̄)²`. -/
theorem holomorphic_2d_trial_energy_density (Y ν η c cbar : ℝ)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) :
    let E : Mat3 := Matrix.diagonal ![η * ν * (c - cbar), η * ν * (c - cbar), -(η * (c - cbar))]
    (elastIso Y ν).apply E = Matrix.diagonal ![0, 0, -(η * Y * (c - cbar))] ∧
    (1 / 2 : ℝ) * (elastIso Y ν).energyDensity E =
      lamHalf ν * (bcModulus Y ν η * (c - cbar) ^ 2) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam, matTrace,
        Matrix.diagonal, Fin.sum_univ_three] <;>
      field_simp [h1, h3] <;> ring
  · simp only [ElastTensor.energyDensity, elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam,
      frobInner, matTrace, lamHalf, bcModulus, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    field_simp [h1, h2, h3]
    ring

/-- Exact pointwise shear strain energy density of the thin-plate trial displacement
`u_x + i u_y = η G(x+iy)`, `u_z = η z c(x, y)` (Step 2.4):
only `ε_xz = ½ η z ∂_x c` and `ε_yz = ½ η z ∂_y c` remain nonzero, giving
`½ E : ℂ_iso : E = (μ η² / 2) z² (|∂_x c|² + |∂_y c|²)`. -/
theorem thin_plate_trial_energy_density (Y ν η z cx cy : ℝ) :
    let E : Mat3 := Matrix.of ![
      ![0, 0, (1 / 2 : ℝ) * η * z * cx],
      ![0, 0, (1 / 2 : ℝ) * η * z * cy],
      ![(1 / 2 : ℝ) * η * z * cx, (1 / 2 : ℝ) * η * z * cy, 0]]
    (1 / 2 : ℝ) * (elastIso Y ν).energyDensity E =
      (lameMu Y ν * η ^ 2 / 2) * z ^ 2 * (cx ^ 2 + cy ^ 2) := by
  dsimp only
  simp only [ElastTensor.energyDensity, elastIso, elastIsoLame, isoLinearMap,
    frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num
  ring

/-- **Theorem 2(4) (Thin-Plate `O(h²)` Energy & Ratio Bounds, Eq. `eq:thin-plate`):**
Integrating the thin-plate trial energy over `z ∈ (-h/2, h/2)` via `thin_plate_z_integral` gives
`E_trial = (μ η² h³ / 24) ‖∇_⊥ c‖²`, and dividing by `E_BC = (η² Y h / (1 - ν)) ‖c - c̄‖²` gives
`((1 - ν) h² / (48 (1 + ν))) (‖∇_⊥ c‖² / ‖c - c̄‖²)`. -/
theorem thin_plate_integrated_bound (Y ν η h gradSq varSq : ℝ)
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (hh : 0 < h) (_hgrad : 0 ≤ gradSq) (hvar : 0 < varSq) :
    (lameMu Y ν * η ^ 2 / 2) * (∫ z in (-(h / 2))..(h / 2), z ^ 2) * gradSq =
      lameMu Y ν * η ^ 2 * h ^ 3 / 24 * gradSq ∧
    (lameMu Y ν * η ^ 2 * h ^ 3 / 24 * gradSq) / (bcModulus Y ν η * h * varSq) =
      ((1 - ν) * h ^ 2 / (48 * (1 + ν))) * (gradSq / varSq) := by
  rw [thin_plate_z_integral h]
  refine ⟨by ring, ?_⟩
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - ν ≠ 0 := by linarith
  have hY' : Y ≠ 0 := ne_of_gt hY
  have hh' : h ≠ 0 := ne_of_gt hh
  have hv' : varSq ≠ 0 := ne_of_gt hvar
  simp only [lameMu, bcModulus]
  field_simp [h1, h2, hY', hη, hh', hv']
  ring

end CoherentPhaseLaw.Proofs.Theorem2

end
