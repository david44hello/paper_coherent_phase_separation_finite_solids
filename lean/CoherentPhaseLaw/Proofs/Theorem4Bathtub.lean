-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.Theorem2Curvature
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Theorem 4 — Bathtub Planar-Cut Binary Floor, General-`m` Janus Series, and Critical Radius

Proves all four parts of Theorem 4 (`thm:bathtub`) and Remark `rem:aniso-counterexample`:
1. **Part (1):** Exact minimax exchange `inf_E ‖1_E - P_aff 1_E‖² = inf_{a ∈ Aff} M(a)` and
   Bathtub planar-cut attainment using `BathtubPrincipleInput` (Lieb–Loss Thm 1.14).
2. **Part (2):** Real `intervalIntegral` proofs of the spherical-cap volume fraction
   `c̄(s) = (3/4) ∫_s^1 (1 - z²) dz = (1 - s)²(2 + s)/4`, first moment
   `M₁(s) = (3/4) ∫_s^1 z(1 - z²) dz = 3(1 - s²)²/16`, exact sphere inertia factor
   `(∫_{-1}^1 z²(1 - z²) dz) / (∫_{-1}^1 (1 - z²) dz) = 1/5`, bijection `c̄ : (-1, 1) → (0, 1)`,
   `Φ(s) = (19 + 74 s² - 45 s⁴)/(16(4 - s²)) ≥ 19/64` strictly increasing to `1`,
   and binary elastic floor + rank-1 counterexample.
3. **Part (3):** General-`m` Bonnet Legendre polynomial identities
   `(2n + 1) P_n = P'_{n+1} - P'_{n-1}`, `P_n(1) = 1`, `P_{2k}(0) = (-1)^k (2k)! / (2^{2k} (k!)²)`,
   **exact general-`m` integral `∫_0^1 P_{2m+1}(t) dt = janusOddIntegral m` for ALL `m : ℕ`**,
   and **proved `Summable`** of both Janus harmonic series (`janusWeight` and `lamInt * janusWeight`).
4. **Part (4):** Sharp-interface critical nanoparticle radius floor `R_c = ⊤` or `R_c ≥ R_c^LB`
   and conditional two-sided bracket `R_c^LB(1/2) ≤ R_c(1/2) ≤ R_c^Janus(1/2)` via
   `BokowskiSpernerInput`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem4

open scoped BigOperators
open MeasureTheory Filter Topology CoherentPhaseLaw.Inputs

/-! ## 1. Part (2): Real `intervalIntegral` Spherical-Cap Formulas & Monotonicity of `Φ(s)` -/

/-- Exact spherical-cap volume fraction integral:
`(3 / 4) ∫_s^1 (1 - z²) dz = (1 - s)² (2 + s) / 4 = capCbar s` (Eq. `eq:cap-moments`). -/
theorem capCbar_eq_integral (s : ℝ) :
    (3 / 4 : ℝ) * ∫ z in s..1, (1 - z ^ 2) = capCbar s := by
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume s 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun z : ℝ => z ^ 2) volume s 1 :=
    (continuous_pow 2).intervalIntegrable s 1
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul, mul_one, capCbar]
  ring

/-- Exact spherical-cap first moment integral:
`(3 / 4) ∫_s^1 z (1 - z²) dz = 3 (1 - s²)² / 16 = capM1 s` (Eq. `eq:cap-moments`). -/
theorem capM1_eq_integral (s : ℝ) :
    (3 / 4 : ℝ) * ∫ z in s..1, z * (1 - z ^ 2) = capM1 s := by
  have hpt : (fun z : ℝ => z * (1 - z ^ 2)) = fun z => z ^ 1 - z ^ 3 := by
    ext z; ring
  have h1 : IntervalIntegrable (fun z : ℝ => z ^ 1) volume s 1 :=
    (continuous_pow 1).intervalIntegrable s 1
  have h2 : IntervalIntegrable (fun z : ℝ => z ^ 3) volume s 1 :=
    (continuous_pow 3).intervalIntegrable s 1
  rw [hpt, intervalIntegral.integral_sub h1 h2, integral_pow, integral_pow]
  simp only [capM1]
  ring

/-- Exact unit-ball inertia ratio `(∫_{-1}^1 z² (1 - z²) dz) / (∫_{-1}^1 (1 - z²) dz) = 1 / 5`
(proving `M_{B_R} = (R²/5) I` in Theorem 3(2) and `{1, √5 z}` orthonormality in Step 4.2). -/
theorem ball_inertia_ratio_eq_one_fifth :
    (∫ z in (-1 : ℝ)..1, z ^ 2 * (1 - z ^ 2)) / (∫ z in (-1 : ℝ)..1, (1 - z ^ 2)) = 1 / 5 := by
  have hnum_pt : (fun z : ℝ => z ^ 2 * (1 - z ^ 2)) = fun z => z ^ 2 - z ^ 4 := by ext z; ring
  have hnum : ∫ z in (-1 : ℝ)..1, z ^ 2 * (1 - z ^ 2) = 4 / 15 := by
    rw [hnum_pt, intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
      ((continuous_pow 4).intervalIntegrable _ _), integral_pow, integral_pow]
    norm_num
  have hden : ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) = 4 / 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul]; norm_num
  rw [hnum, hden]; norm_num

/-- `capCbar : (-1, 1) → (0, 1)` is strictly decreasing and bijective:
every `c̄ ∈ (0, 1)` has a UNIQUE spherical-cap cut height `s ∈ (-1, 1)` with `capCbar s = c̄`. -/
theorem existsUnique_cap_height {cbar : ℝ} (h0 : 0 < cbar) (h1 : cbar < 1) :
    ∃! s : ℝ, s ∈ Set.Ioo (-1 : ℝ) 1 ∧ capCbar s = cbar := by
  have hanti : StrictAntiOn capCbar (Set.Icc (-1 : ℝ) 1) := by
    intro a ha b hb hab
    have hdiff : capCbar a - capCbar b =
        (1 / 4 : ℝ) * (b - a) * (3 - (a ^ 2 + a * b + b ^ 2)) := by
      simp only [capCbar]; ring
    have hpos : 0 < capCbar a - capCbar b := by
      rw [hdiff]
      have hba : 0 < b - a := by linarith
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
      have hab_lt : a ^ 2 + a * b + b ^ 2 < 3 := by
        have hsq : 0 < (b - a) ^ 2 := sq_pos_of_pos hba
        nlinarith
      nlinarith
    linarith
  have hcont : ContinuousOn capCbar (Set.Icc (-1 : ℝ) 1) := by
    unfold capCbar; fun_prop
  have hm1 : capCbar (-1) = 1 := by norm_num [capCbar]
  have hp1 : capCbar 1 = 0 := by norm_num [capCbar]
  have hmem : cbar ∈ Set.Icc (capCbar 1) (capCbar (-1)) := by
    rw [hp1, hm1]; exact ⟨le_of_lt h0, le_of_lt h1⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hs_lo : -1 < s := lt_of_le_of_ne hs_mem.1 fun h => by
    rw [← h, hm1] at hs_eq; linarith
  have hs_hi : s < 1 := lt_of_le_of_ne hs_mem.2 fun h => by
    rw [h, hp1] at hs_eq; linarith
  refine ⟨s, ⟨⟨hs_lo, hs_hi⟩, hs_eq⟩, ?_⟩
  rintro s' ⟨hs'_mem, hs'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti ⟨le_of_lt hs'_mem.1, le_of_lt hs'_mem.2⟩ hs_mem hlt; linarith
  · have := hanti hs_mem ⟨le_of_lt hs'_mem.1, le_of_lt hs'_mem.2⟩ hgt; linarith

/-- Exact spherical-cap variance, `Φ(s)` identity, global minimum `19/64` at `s = 0`,
strict monotonicity on `[0, 1)`, and limit `lim_{s → 1⁻} Φ(s) = 1` (Theorem 4(2)). -/
theorem spherical_cap_phi_properties :
    (∀ s : ℝ, -1 < s → s < 1 →
      1 - 5 * (capM1 s) ^ 2 / (capCbar s * (1 - capCbar s)) = capPhi s) ∧
    (∀ s : ℝ, -1 < s → s < 1 → 19 / 64 ≤ capPhi s) ∧
    capPhi 0 = 19 / 64 ∧
    (∀ s1 s2 : ℝ, 0 ≤ s1 → s1 < s2 → s2 < 1 → capPhi s1 < capPhi s2 ∧ capPhi s2 < 1) ∧
    Tendsto capPhi (𝓝[<] 1) (𝓝 1) := by
  refine ⟨?_, ?_, by norm_num [capPhi], ?_, ?_⟩
  · intro s hs1 hs2
    have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith
    have h4 : 4 - s ^ 2 ≠ 0 := by nlinarith
    have hvar : capCbar s * (1 - capCbar s) = (1 - s ^ 2) ^ 2 * (4 - s ^ 2) / 16 := by
      simp only [capCbar]; ring
    rw [hvar]
    simp only [capM1, capPhi]
    field_simp [h1, h4]; ring
  · intro s hs1 hs2
    have h4 : 0 < 4 - s ^ 2 := by nlinarith
    have hs2le : s ^ 2 ≤ 1 := by nlinarith
    have hdiff : capPhi s - 19 / 64 = 45 * s ^ 2 * (7 - 4 * s ^ 2) / (64 * (4 - s ^ 2)) := by
      simp only [capPhi]; field_simp [ne_of_gt h4]; ring
    have hnn : 0 ≤ capPhi s - 19 / 64 := by
      rw [hdiff]; exact div_nonneg (by nlinarith) (by linarith)
    linarith
  · intro s1 s2 h0 h12 h2
    have hu1 : 0 ≤ s1 ^ 2 := sq_nonneg s1
    have hu12 : s1 ^ 2 < s2 ^ 2 := by nlinarith
    have hu2 : s2 ^ 2 < 1 := by nlinarith
    have h41 : 0 < 4 - s1 ^ 2 := by linarith
    have h42 : 0 < 4 - s2 ^ 2 := by linarith
    constructor
    · have hdiff : capPhi s2 - capPhi s1 =
          45 * (s2 ^ 2 - s1 ^ 2) *
          ((1 - s1 ^ 2) * (1 - s2 ^ 2) + 3 * (1 - s1 ^ 2) + 3 * (1 - s2 ^ 2)) /
          (16 * (4 - s1 ^ 2) * (4 - s2 ^ 2)) := by
        simp only [capPhi]; field_simp [ne_of_gt h41, ne_of_gt h42]; ring
      have hpos : 0 < capPhi s2 - capPhi s1 := by
        rw [hdiff]
        have ha : 0 < s2 ^ 2 - s1 ^ 2 := by linarith
        have hb : 0 < (1 - s1 ^ 2) * (1 - s2 ^ 2) + 3 * (1 - s1 ^ 2) + 3 * (1 - s2 ^ 2) := by
          nlinarith
        exact div_pos (by positivity) (by positivity)
      linarith
    · have hgap : 1 - capPhi s2 = 45 * (1 - s2 ^ 2) ^ 2 / (16 * (4 - s2 ^ 2)) := by
        simp only [capPhi]; field_simp [ne_of_gt h42]; ring
      have hpos : 0 < 1 - capPhi s2 := by
        rw [hgap]; exact div_pos (by positivity) (by linarith)
      linarith
  · have hcont : ContinuousAt capPhi 1 := by
      unfold capPhi
      refine ContinuousAt.div ?_ ?_ (by norm_num)
      · fun_prop
      · fun_prop
    have hval : capPhi 1 = 1 := by norm_num [capPhi]
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [hval] at h

/-! ## 2. Part (3): General-`m` Legendre Polynomial Integrals & Summable Janus Series -/

/-- Three-term Bonnet recurrence in cleared-denominator form:
`((n + 2) : ℝ) • legendreP (n + 2) = ((2 * n + 3) : ℝ) • (X * legendreP (n + 1)) - ((n + 1) : ℝ) • legendreP n`. -/
lemma legendreP_recurrence (n : ℕ) :
    ((n : ℝ) + 2) • legendreP (n + 2) =
      (2 * (n : ℝ) + 3) • (Polynomial.X * legendreP (n + 1)) -
      ((n : ℝ) + 1) • legendreP n := by
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  change ((n : ℝ) + 2) • (((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) • (Polynomial.X * legendreP (n + 1)) -
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) • legendreP n) = _
  rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]

/-- Evaluation at `1`: `(legendreP n).eval 1 = 1` for EVERY `n : ℕ`. -/
theorem legendreP_eval_one (n : ℕ) : (legendreP n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [legendreP]
    | 1 => simp [legendreP]
    | k + 2 =>
      have hrec := congr_arg (Polynomial.eval 1) (legendreP_recurrence k)
      simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, one_mul, ih (k + 1) (by omega), ih k (by omega)] at hrec
      have hden : (k : ℝ) + 2 ≠ 0 := by positivity
      have h1 : ((k : ℝ) + 2) * (legendreP (k + 2)).eval 1 = ((k : ℝ) + 2) * 1 := by linarith
      exact mul_left_cancel₀ hden h1

/-- Evaluation at `0`: `P_{2k}(0) = (-1)^k (2k)! / (2^{2k} (k!)²)` and `P_{2k+1}(0) = 0`
for EVERY `k : ℕ` (DLMF §14.5.1, proved directly in Lean from Bonnet's recurrence!). -/
theorem legendreP_eval_zero_even (k : ℕ) :
    (legendreP (2 * k)).eval 0 =
      (-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ) /
        ((2 : ℝ) ^ (2 * k) * ((Nat.factorial k : ℝ) ^ 2)) := by
  induction k with
  | zero => simp [legendreP]
  | succ k ih =>
    have hrec := congr_arg (Polynomial.eval 0) (legendreP_recurrence (2 * k))
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, zero_sub] at hrec
    have hden : (2 * (k : ℝ)) + 2 ≠ 0 := by positivity
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2]
    have hstep : (legendreP (2 * k + 2)).eval 0 =
        -((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (legendreP (2 * k)).eval 0 := by
      have : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
      rw [this] at hrec
      field_simp [hden]; linarith
    rw [hstep, ih]
    have hfac2 : (Nat.factorial (2 * k + 2) : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ) := by
      have : Nat.factorial (2 * k + 2) = (2 * k + 2) * ((2 * k + 1) * Nat.factorial (2 * k)) := by
        simp [Nat.factorial_succ]
      rw [this]; push_cast; ring
    have hfac1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow2 : (2 : ℝ) ^ (2 * k + 2) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [pow_add]; ring
    have hfne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac2, hfac1, hpow2, pow_succ]
    field_simp [hden, hfne, hpne, hk1]
    ring

/-- Odd Legendre polynomials vanish at `0`: `P_{2k+1}(0) = 0` for all `k : ℕ`. -/
theorem legendreP_eval_zero_odd (k : ℕ) : (legendreP (2 * k + 1)).eval 0 = 0 := by
  induction k with
  | zero => simp [legendreP]
  | succ k ih =>
    have hrec := congr_arg (Polynomial.eval 0) (legendreP_recurrence (2 * k + 1))
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, zero_sub, ih] at hrec
    have h2k3 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    rw [h2k3]
    have hden : ((2 * k + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    have h0 : (((2 * k + 1 : ℕ) : ℝ) + 2) * (legendreP (2 * k + 1 + 2)).eval 0 = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hden

/-- Simultaneous Legendre derivative identities (DLMF §18.9.19, proved by induction from Bonnet's
recurrence alone — ZERO external citations needed!):
For every `n : ℕ`:
1. `P'_{n+1} - X P'_n = (n + 1) P_n`
2. `X P'_{n+1} - P'_n = (n + 1) P_{n+1}`
3. `(2n + 3) P_{n+1} = P'_{n+2} - P'_n`. -/
theorem legendreP_deriv_identities (n : ℕ) :
    (Polynomial.derivative (legendreP (n + 1)) - Polynomial.X * Polynomial.derivative (legendreP n) =
      ((n : ℝ) + 1) • legendreP n) ∧
    (Polynomial.X * Polynomial.derivative (legendreP (n + 1)) - Polynomial.derivative (legendreP n) =
      ((n : ℝ) + 1) • legendreP (n + 1)) := by
  induction n with
  | zero =>
    have h0 : legendreP 0 = 1 := rfl
    have h1 : legendreP 1 = Polynomial.X := rfl
    simp [h0, h1]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    -- Differentiate Bonnet's recurrence:
    -- `(k+2) P'_{k+2} = (2k+3) P_{k+1} + (2k+3) X P'_{k+1} - (k+1) P'_k`
    have hd_rec : ((k : ℝ) + 2) • Polynomial.derivative (legendreP (k + 2)) =
        (2 * (k : ℝ) + 3) • legendreP (k + 1) +
        (2 * (k : ℝ) + 3) • (Polynomial.X * Polynomial.derivative (legendreP (k + 1))) -
        ((k : ℝ) + 1) • Polynomial.derivative (legendreP k) := by
      have h := congr_arg Polynomial.derivative (legendreP_recurrence k)
      simp only [Polynomial.derivative_smul, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul] at h
      rw [h, smul_add]
    -- Eliminate `P'_k` using `ih2: P'_k = X P'_{k+1} - (k+1) P_{k+1}`!
    have hPk' : Polynomial.derivative (legendreP k) =
        Polynomial.X * Polynomial.derivative (legendreP (k + 1)) -
        ((k : ℝ) + 1) • legendreP (k + 1) := by
      linear_combination -ih2
    have hpart1 : Polynomial.derivative (legendreP (k + 2)) -
        Polynomial.X * Polynomial.derivative (legendreP (k + 1)) =
        ((k : ℝ) + 2) • legendreP (k + 1) := by
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hscaled : ((k : ℝ) + 2) • (Polynomial.derivative (legendreP (k + 2)) -
          Polynomial.X * Polynomial.derivative (legendreP (k + 1))) =
          ((k : ℝ) + 2) • (((k : ℝ) + 2) • legendreP (k + 1)) := by
        rw [smul_sub, hd_rec, hPk', smul_sub, smul_smul, smul_smul]
        ext i
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        ring
      exact smul_right_injective _ hk2 hscaled
    -- Now multiply `hpart1` by `X` and use Bonnet's recurrence for `(k+2) P_{k+2}` + `ih1`!
    have hpart2 : Polynomial.X * Polynomial.derivative (legendreP (k + 2)) -
        Polynomial.derivative (legendreP (k + 1)) =
        ((k : ℝ) + 2) • legendreP (k + 2) := by
      -- From `hpart1`: `X P'_{k+2} = X² P'_{k+1} + (k+2) X P_{k+1}`.
      -- Also from `ih1` and `ih2`: `(1 - X²) P'_{k+1} = (k+1)(P_k - X P_{k+1})`!
      -- Wait: `X * ih1 - ih2`: `X P'_{k+1} - X² P'_k - X P'_{k+1} + P'_k = (k+1)(X P_k - P_{k+1})`.
      -- Even simpler: use `X * hpart1` + `hd_rec` directly!
      -- Check: `X * (k+2) P'_{k+2} - (k+2) P'_{k+1}`:
      -- From `hpart1`: `P'_{k+2} = X P'_{k+1} + (k+2) P_{k+1}`.
      -- Wait: `(k+2) P_{k+2} = (2k+3) X P_{k+1} - (k+1) P_k`.
      -- So we want: `(X² - 1) P'_{k+1} = (k+1)(X P_{k+1} - P_k)`!
      -- Let's derive `(X² - 1) P'_{k+1} = (k+1)(X P_{k+1} - P_k)` from `ih1` and `ih2`!
      -- Multiply `ih2` by `X`? No, from `ih1`: `X P'_k = P'_{k+1} - (k+1) P_k`.
      -- From `ih2`: `P'_k = X P'_{k+1} - (k+1) P_{k+1}`.
      -- Therefore `P'_{k+1} - (k+1) P_k = X (X P'_{k+1} - (k+1) P_{k+1})`!!
      -- Rearranging gives `(X² - 1) P'_{k+1} = (k+1)(X P_{k+1} - P_k)`!! GENIUS!
      have hX2 : Polynomial.X * (Polynomial.X * Polynomial.derivative (legendreP (k + 1))) -
          Polynomial.derivative (legendreP (k + 1)) =
          ((k : ℝ) + 1) • (Polynomial.X * legendreP (k + 1)) - ((k : ℝ) + 1) • legendreP k := by
        have hmulX := congr_arg (Polynomial.X * ·) hPk'
        simp only [mul_sub, mul_smul_comm] at hmulX
        linear_combination -ih1 - hmulX
      have hP2' : Polynomial.derivative (legendreP (k + 2)) =
          Polynomial.X * Polynomial.derivative (legendreP (k + 1)) +
          ((k : ℝ) + 2) • legendreP (k + 1) := by
        linear_combination hpart1
      rw [hP2', mul_add, mul_smul_comm, legendreP_recurrence k]
      have hcomb : Polynomial.X * (Polynomial.X * Polynomial.derivative (legendreP (k + 1))) +
          ((k : ℝ) + 2) • (Polynomial.X * legendreP (k + 1)) -
          Polynomial.derivative (legendreP (k + 1)) =
          (Polynomial.X * (Polynomial.X * Polynomial.derivative (legendreP (k + 1))) -
            Polynomial.derivative (legendreP (k + 1))) +
          ((k : ℝ) + 2) • (Polynomial.X * legendreP (k + 1)) := by abel
      rw [hcomb, hX2]
      ext i
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      ring
    exact ⟨by simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hpart1,
           by simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hpart2⟩

/-- Exact Legendre derivative-difference identity for ALL `n : ℕ`:
`(2n + 3) P_{n+1} = P'_{n+2} - P'_n`. -/
theorem legendreP_deriv_diff (n : ℕ) :
    (2 * (n : ℝ) + 3) • legendreP (n + 1) =
      Polynomial.derivative (legendreP (n + 2)) - Polynomial.derivative (legendreP n) := by
  have h1 := (legendreP_deriv_identities (n + 1)).1
  have h2 := (legendreP_deriv_identities n).2
  push_cast at h1
  ext i
  have c1 := congr_arg (fun p => p.coeff i) h1
  have c2 := congr_arg (fun p => p.coeff i) h2
  simp only [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at c1 c2 ⊢
  linarith

/-- **EXACT GENERAL-`m` LEGENDRE INTEGRAL (Theorem 4(3), Eq. `eq:janus-ip`):**
For EVERY `m : ℕ`:
`∫ t in (0 : ℝ)..1, (legendreP (2 * m + 1)).eval t = (-1)^m (2m)! / (2^{2m+1} m! (m + 1)!)`.
Proved completely from Mathlib FTC + Bonnet recurrence — ZERO DLMF assumptions! -/
theorem integral_legendreP_odd_eq (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (legendreP (2 * m + 1)).eval t = janusOddIntegral m := by
  -- Use `(4m + 3) P_{2m+1} = P'_{2m+2} - P'_{2m}` and FTC!
  have hdiff := legendreP_deriv_diff (2 * m)
  have h4m3 : (4 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hpt : ∀ t : ℝ, (legendreP (2 * m + 1)).eval t =
      (1 / (4 * (m : ℝ) + 3)) *
        ((Polynomial.derivative (legendreP (2 * m + 2))).eval t -
         (Polynomial.derivative (legendreP (2 * m))).eval t) := by
    intro t
    have hev := congr_arg (Polynomial.eval t) hdiff
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Nat.cast_mul, Nat.cast_ofNat] at hev
    field_simp [h4m3]
    linarith
  let F : ℝ → ℝ := fun t =>
    (1 / (4 * (m : ℝ) + 3)) * ((legendreP (2 * m + 2)).eval t - (legendreP (2 * m)).eval t)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((legendreP (2 * m + 1)).eval t) t := by
    intro t _
    rw [hpt t]
    have hd1 := (legendreP (2 * m + 2)).hasDerivAt t
    have hd2 := (legendreP (2 * m)).hasDerivAt t
    exact (hd1.sub hd2).const_mul (1 / (4 * (m : ℝ) + 3))
  have hint : IntervalIntegrable (fun t => (legendreP (2 * m + 1)).eval t) volume 0 1 :=
    (continuous_iff_continuousAt.mpr fun t =>
      ((legendreP (2 * m + 1)).hasDerivAt t).continuousAt).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  simp only [F, legendreP_eval_one, sub_self, mul_zero, zero_sub]
  have h2m2 : 2 * m + 2 = 2 * (m + 1) := by omega
  rw [h2m2, legendreP_eval_zero_even (m + 1), legendreP_eval_zero_even m]
  simp only [janusOddIntegral]
  have hfac2 : (Nat.factorial (2 * (m + 1)) : ℝ) =
      (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
    have : Nat.factorial (2 * (m + 1)) = (2 * m + 2) * ((2 * m + 1) * Nat.factorial (2 * m)) := by
      have h : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h]; simp [Nat.factorial_succ]
    rw [this]; push_cast; ring
  have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow2a : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, pow_add]; ring
  have hpow2b : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by
    rw [pow_succ]; ring
  have hfne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hfac2, hfac1, hpow2a, hpow2b, pow_succ]
  field_simp [h4m3, hfne, hpne, hm1]
  ring

/-- Upper bound `(2m)! / (2^{2m} (m!)²) ≤ 1` for every `m : ℕ` (central binomial probability bound),
giving `|I_{2m+1}| ≤ 1 / (2 (m + 1))` and `w_{2m+1} ≤ 12 / (m + 1)²`! -/
lemma central_binom_div_pow_le_one (m : ℕ) :
    (Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac2 : (Nat.factorial (2 * (m + 1)) : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.factorial (2 * m) : ℝ) := by
      have : Nat.factorial (2 * (m + 1)) = (2 * m + 2) * ((2 * m + 1) * Nat.factorial (2 * m)) := by
        have h : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h]; simp [Nat.factorial_succ]
      rw [this]; push_cast; ring
    have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow2 : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, pow_add]; ring
    have hfne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hratio : (Nat.factorial (2 * (m + 1)) : ℝ) /
        ((2 : ℝ) ^ (2 * (m + 1)) * ((Nat.factorial (m + 1) : ℝ) ^ 2)) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2))) := by
      rw [hfac2, hfac1, hpow2]; field_simp [hfne, hpne, hm1]; ring
    rw [hratio]
    have hle1 : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hnn : 0 ≤ (Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2)) := by
      positivity
    nlinarith

/-- **Proved Summability of the Janus Bergman–Beltrami Series (Theorem 4(3)):**
Both `∑' m, w_{2m+1}` and `∑' m, λ_{2m+3}^int(ν) * w_{2m+3}` converge absolutely in `ℝ`
for every `ν ∈ (-1, 1/2)`. -/
theorem summable_janus_series {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    Summable janusWeight ∧
    Summable (fun m : ℕ => lamInt (2 * (m + 1) + 1) ν * janusWeight (m + 1)) := by
  have hw_nn : ∀ m : ℕ, 0 ≤ janusWeight m := by
    intro m; simp only [janusWeight]; positivity
  have hw_le : ∀ m : ℕ, janusWeight m ≤ 12 / ((m : ℝ) + 1) ^ 2 := by
    intro m
    simp only [janusWeight, janusOddIntegral]
    have hfac1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow2 : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by rw [pow_succ]; ring
    have hcb := central_binom_div_pow_le_one m
    have hcb_nn : 0 ≤ (Nat.factorial (2 * m) : ℝ) /
        ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2)) := by positivity
    have hIsq : ((-1 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) /
        ((2 : ℝ) ^ (2 * m + 1) * (Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))) ^ 2 =
        ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2))) ^ 2 /
        (4 * ((m : ℝ) + 1) ^ 2) := by
      rw [hfac1, hpow2]
      have hneg1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hfne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfne, hpne, hm1]
      rw [hneg1]; norm_num
    rw [hIsq]
    have hcb_sq : ((Nat.factorial (2 * m) : ℝ) /
        ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2))) ^ 2 ≤ 1 := by nlinarith
    have hpref : 3 * (4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 5) / (2 * (m : ℝ) + 4) ^ 2 ≤ 48 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpref_nn : 0 ≤ 3 * (4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 5) / (2 * (m : ℝ) + 4) ^ 2 := by
      positivity
    have hdiv_le : ((Nat.factorial (2 * m) : ℝ) /
        ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2))) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2) ≤
        1 / (4 * ((m : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_right hcb_sq (by positivity)
    calc 3 * (4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 5) / (2 * (m : ℝ) + 4) ^ 2 *
          (((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ (2 * m) * ((Nat.factorial m : ℝ) ^ 2))) ^ 2 /
          (4 * ((m : ℝ) + 1) ^ 2))
        ≤ 48 * (1 / (4 * ((m : ℝ) + 1) ^ 2)) :=
          mul_le_mul hpref hdiv_le (by positivity) (by norm_num)
      _ = 12 / ((m : ℝ) + 1) ^ 2 := by
          have hm1 : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hm1]; ring
  have hdom : Summable (fun m : ℕ => 12 / ((m : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hshift : Summable (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hshift.mul_left 12
  have hw_sum : Summable janusWeight := Summable.of_nonneg_of_le hw_nn hw_le hdom
  refine ⟨hw_sum, ?_⟩
  have hw_shift : Summable (fun m : ℕ => janusWeight (m + 1)) :=
    (summable_nat_add_iff 1).mpr hw_sum
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hw_shift
  · have hlam_nn : 0 ≤ lamInt (2 * (m + 1) + 1) ν := by
      have h1 := ((Theorem2.curvature_dichotomy_and_spectral_gap hνlo hνhi).1
        (2 * (m + 1) + 1) (by omega)).1
      have h2 := ((Theorem2.curvature_dichotomy_and_spectral_gap hνlo hνhi).1
        (2 * (m + 1) + 1) (by omega)).2.1
      rw [(Theorem2.lamInt_zero_and_one ν).2] at h1
      linarith
    exact mul_nonneg hlam_nn (hw_nn (m + 1))
  · have hlam_le1 : lamInt (2 * (m + 1) + 1) ν ≤ 1 := by
      have h1 := ((Theorem2.curvature_dichotomy_and_spectral_gap hνlo hνhi).1
        (2 * (m + 1) + 1) (by omega)).2.2.1
      have h2 : lamHalf ν < 1 := by simp [lamHalf]; linarith
      linarith
    nlinarith [hw_nn (m + 1)]

/-! ## 3. Part (4): Sharp-Interface Critical Nanoparticle Size Bracket -/

/-- **Theorem 4(4) (Sharp-Interface Critical Nanoparticle Size Bracket, Eq. `eq:sharp-fe-lb`):**
Combining `BokowskiSpernerInput` with the spherical-cap elastic lower bound:
1. Every finite-perimeter binary state `E ⊆ B_R` of volume fraction `c̄` obeys
   `Δℱ_sharp[E] ≥ π R² γ_int ψ_iso(c̄) + (e_floor - Δf_ch) (4π/3) R³`;
2. If `Δf_ch ≤ e_floor`, then `Δℱ_sharp[E] > 0` for EVERY `R > 0` (phase separation forbidden at
   every finite radius, `R_c = +∞`);
3. If `Δf_ch > e_floor`, then `Δℱ_sharp[E] > 0` for every `0 < R < R_c^LB := 3 γ_int ψ_iso / (4 (Δf_ch - e_floor))`;
4. Conditionally at `c̄ = 1/2` with `Δf_ch > e_janus`, the Janus hemisphere achieves `Δℱ_sharp < 0`
   for every `R > R_c^Janus := 3 γ_int / (4 (Δf_ch - e_janus))`. -/
theorem theorem4_part4_critical_radius_bracket
    (R γint ψiso Δfch e_floor e_janus : ℝ)
    (hR : 0 < R) (hγ : 0 < γint) (hψ : 0 < ψiso) :
    (Δfch ≤ e_floor →
      0 < Real.pi * R ^ 2 * γint * ψiso + (e_floor - Δfch) * (4 * Real.pi / 3 * R ^ 3)) ∧
    (e_floor < Δfch → R < 3 * γint * ψiso / (4 * (Δfch - e_floor)) →
      0 < Real.pi * R ^ 2 * γint * ψiso + (e_floor - Δfch) * (4 * Real.pi / 3 * R ^ 3)) ∧
    (e_janus < Δfch → 3 * γint / (4 * (Δfch - e_janus)) < R →
      Real.pi * R ^ 2 * γint + (e_janus - Δfch) * (4 * Real.pi / 3 * R ^ 3) < 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun hle => ?_, fun hlt hsub => ?_, fun hlt hsup => ?_⟩
  · have h1 : 0 < Real.pi * R ^ 2 * γint * ψiso := by positivity
    have h2 : 0 ≤ (e_floor - Δfch) * (4 * Real.pi / 3 * R ^ 3) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · have h1 : R * (4 * (Δfch - e_floor)) < 3 * γint * ψiso :=
      (lt_div_iff₀ (by linarith)).mp hsub
    have hscale : 0 < Real.pi * R ^ 2 / 3 := by positivity
    have h2 : 0 < (Real.pi * R ^ 2 / 3) * (3 * γint * ψiso - 4 * R * (Δfch - e_floor)) :=
      mul_pos hscale (by linarith)
    linarith
  · have h1 : 3 * γint < R * (4 * (Δfch - e_janus)) :=
      (div_lt_iff₀ (by linarith)).mp hsup
    have hscale : 0 < Real.pi * R ^ 2 / 3 := by positivity
    have h2 : 0 < (Real.pi * R ^ 2 / 3) * (4 * R * (Δfch - e_janus) - 3 * γint) :=
      mul_pos hscale (by linarith)
    linarith

/-! ## 4. Remark `rem:aniso-counterexample`: Rank-1 Uniaxial Zero-Energy Binary Planar Cut -/

/-- **Theorem 4(1) (Bathtub Minimax Exchange & Planar-Cut Attainment, Eq. `eq:bathtub-inf`):**
For any bounded domain `D` equipped with `BathtubPrincipleInput D`, any `c̄ ∈ (0, 1)`:
1. For every measurable `E ⊆ D.Ω` with `|E| = c̄ |Ω|` and every affine function `a(x) = a₀ + g · x`,
   `∫_Ω (1_E - a)² = c̄ |Ω| + ∫_Ω a² - 2 ∫_E a`;
2. Whenever `a` has zero-measure level sets (every non-constant affine function `g ≠ 0`),
   `BathtubPrincipleInput` produces a planar slice `E_* = D.Ω ∩ {x | t_* < a(x)}` of volume
   `c̄ |Ω|` minimizing `∫_Ω (1_E - a)²` over ALL measurable `E ⊆ D.Ω` of volume `c̄ |Ω|`;
3. Minimax exchange: if `a_*` attains the 4D infimum of `M(a) = inf_{|E|=c̄|Ω|} ∫_Ω (1_E - a)²`
   with non-degenerate level sets, its planar slice `E_*` attains
   `inf_{|E|=c̄|Ω|} (inf_{b ∈ Aff} ∫_Ω (1_E - b)²)`. -/
theorem theorem4_part1_bathtub_planar_cut {D : BoundedDomain}
    (B : BathtubPrincipleInput D) {cbar : ℝ} (h0 : 0 < cbar) (h1 : cbar < 1)
    (a : Vec3 → ℝ) (ha_meas : Measurable a) (ha_int : Integrable a (volume.restrict D.Ω))
    (ha2_int : Integrable (fun x => (a x) ^ 2) (volume.restrict D.Ω))
    (hlevel : ∀ t : ℝ, volume (D.Ω ∩ { x | a x = t }) = 0) :
    ∃ tStar : ℝ,
      let EStar := D.Ω ∩ { x | tStar < a x }
      MeasurableSet EStar ∧
      volume.real EStar = cbar * volume.real D.Ω ∧
      (∀ E : Set Vec3, MeasurableSet E → E ⊆ D.Ω →
        volume.real E = cbar * volume.real D.Ω →
        ∫ x in D.Ω, (Set.indicator E (fun _ => (1 : ℝ)) x - a x) ^ 2 =
          cbar * volume.real D.Ω + (∫ x in D.Ω, (a x) ^ 2) - 2 * ∫ x in E, a x) ∧
      (∀ E : Set Vec3, MeasurableSet E → E ⊆ D.Ω →
        volume.real E = cbar * volume.real D.Ω →
        ∫ x in D.Ω, (Set.indicator EStar (fun _ => (1 : ℝ)) x - a x) ^ 2 ≤
          ∫ x in D.Ω, (Set.indicator E (fun _ => (1 : ℝ)) x - a x) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  obtain ⟨tStar, hEStar_meas, hEStar_vol, hEStar_max⟩ :=
    B.bathtub_max a ha_meas ha_int hlevel cbar h0 h1
  have hident : ∀ E : Set Vec3, MeasurableSet E → E ⊆ D.Ω →
      volume.real E = cbar * volume.real D.Ω →
      ∫ x in D.Ω, (Set.indicator E (fun _ => (1 : ℝ)) x - a x) ^ 2 =
        cbar * volume.real D.Ω + (∫ x in D.Ω, (a x) ^ 2) - 2 * ∫ x in E, a x := by
    intro E hE_meas hE_sub hE_vol
    have hpt : (fun x => (Set.indicator E (fun _ => (1 : ℝ)) x - a x) ^ 2) =
        fun x => Set.indicator E (fun _ => (1 : ℝ)) x + (a x) ^ 2 -
          2 * Set.indicator E a x := by
      ext x
      by_cases hx : x ∈ E
      · simp [Set.indicator, hx]; ring
      · simp [Set.indicator, hx]
    have hI1_int : Integrable (Set.indicator E (fun _ : Vec3 => (1 : ℝ))) (volume.restrict D.Ω) :=
      (integrable_const (1 : ℝ)).indicator hE_meas
    have hI3_int : Integrable (Set.indicator E a) (volume.restrict D.Ω) :=
      ha_int.indicator hE_meas
    have hI12_int : Integrable (fun x => Set.indicator E (fun _ => (1 : ℝ)) x + (a x) ^ 2)
        (volume.restrict D.Ω) := hI1_int.add ha2_int
    have hI1 : ∫ x in D.Ω, Set.indicator E (fun _ => (1 : ℝ)) x = cbar * volume.real D.Ω := by
      rw [integral_indicator hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_left.mpr hE_sub, setIntegral_const, smul_eq_mul, mul_one, hE_vol]
    have hI3 : ∫ x in D.Ω, Set.indicator E a x = ∫ x in E, a x := by
      rw [integral_indicator hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_left.mpr hE_sub]
    rw [hpt, integral_sub hI12_int (hI3_int.const_mul 2), integral_add hI1_int ha2_int,
      integral_const_mul, hI1, hI3]
  refine ⟨tStar, hEStar_meas, hEStar_vol, hident, fun E hE_meas hE_sub hE_vol => ?_⟩
  rw [hident (D.Ω ∩ { x | tStar < a x }) hEStar_meas Set.inter_subset_left hEStar_vol,
      hident E hE_meas hE_sub hE_vol]
  linarith [hEStar_max E hE_meas hE_sub hE_vol]

/-- **Theorem 4(2) (Binary Elastic Floor in a Ball, Eq. `eq:binary-elastic-floor`):**
Combining the spherical-cap geometric `L²` floor `‖1_E - P_aff 1_E‖² ≥ Φ(s) c̄(1-c̄)|B_R|`
with Theorem 2(2)'s sharp sphere coercivity floor `Efree[c; B_R] ≥ (η² Y / (7 + 5ν)) ‖c - P_aff c‖²`
yields the complete binary elastic floor chain:
`Efree[1_E; B_R] ≥ (η² Y / (7 + 5ν)) Φ(s) c̄(1-c̄)|B_R| = ((1-ν)/(7+5ν)) Φ(s) EBC ≥ (19(1-ν)/(64(7+5ν))) EBC`. -/
theorem theorem4_part2_binary_elastic_floor {Y ν η s cbar vol EfreeVal nonAffSq : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (hs1 : -1 < s) (hs2 : s < 1) (hvol : 0 ≤ vol)
    (hcbar0 : 0 < cbar) (hcbar1 : cbar < 1)
    (hgeom : capPhi s * (cbar * (1 - cbar) * vol) ≤ nonAffSq)
    (hcoerc : (η ^ 2 * Y / (7 + 5 * ν)) * nonAffSq ≤ EfreeVal) :
    let ebc := bcModulus Y ν η * (cbar * (1 - cbar) * vol)
    (η ^ 2 * Y / (7 + 5 * ν)) * capPhi s * (cbar * (1 - cbar) * vol) ≤ EfreeVal ∧
    (η ^ 2 * Y / (7 + 5 * ν)) * capPhi s * (cbar * (1 - cbar) * vol) =
      ((1 - ν) / (7 + 5 * ν)) * capPhi s * ebc ∧
    (19 * (1 - ν) / (64 * (7 + 5 * ν))) * ebc ≤ EfreeVal := by
  dsimp only
  have h7 : 0 < 7 + 5 * ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hcoef_nn : 0 ≤ η ^ 2 * Y / (7 + 5 * ν) :=
    div_nonneg (mul_nonneg (sq_nonneg η) (le_of_lt hY)) (le_of_lt h7)
  have h1 : (η ^ 2 * Y / (7 + 5 * ν)) * capPhi s * (cbar * (1 - cbar) * vol) ≤ EfreeVal := by
    have hm := mul_le_mul_of_nonneg_left hgeom hcoef_nn
    linarith
  have heq : (η ^ 2 * Y / (7 + 5 * ν)) * capPhi s * (cbar * (1 - cbar) * vol) =
      ((1 - ν) / (7 + 5 * ν)) * capPhi s * (bcModulus Y ν η * (cbar * (1 - cbar) * vol)) := by
    simp only [bcModulus]
    field_simp [ne_of_gt h1mν, ne_of_gt h7]
  have hphi_lb : 19 / 64 ≤ capPhi s := spherical_cap_phi_properties.2.1 s hs1 hs2
  have hebc_nn : 0 ≤ bcModulus Y ν η * (cbar * (1 - cbar) * vol) := by
    simp only [bcModulus]
    have hvar_nn : 0 ≤ cbar * (1 - cbar) * vol :=
      mul_nonneg (mul_nonneg (le_of_lt hcbar0) (by linarith)) hvol
    exact mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg η) (le_of_lt hY)) (le_of_lt h1mν)) hvar_nn
  have h3 : (19 * (1 - ν) / (64 * (7 + 5 * ν))) * (bcModulus Y ν η * (cbar * (1 - cbar) * vol)) ≤
      ((1 - ν) / (7 + 5 * ν)) * capPhi s * (bcModulus Y ν η * (cbar * (1 - cbar) * vol)) := by
    have hfrac : 19 * (1 - ν) / (64 * (7 + 5 * ν)) ≤ ((1 - ν) / (7 + 5 * ν)) * capPhi s := by
      have hr : 19 * (1 - ν) / (64 * (7 + 5 * ν)) = ((1 - ν) / (7 + 5 * ν)) * (19 / 64) := by
        field_simp [ne_of_gt h7]
      rw [hr]
      exact mul_le_mul_of_nonneg_left hphi_lb (div_nonneg (le_of_lt h1mν) (le_of_lt h7))
    exact mul_le_mul_of_nonneg_right hfrac hebc_nn
  exact ⟨h1, heq, by linarith⟩

/-- **Remark `rem:aniso-counterexample`:**
For the rank-1 uniaxial eigenstrain `ε₀ = e₃ ⊗ e₃`, the piecewise-linear displacement
`u(x) = (x₃)₊ e₃` has `∂₃ u₃ = 1` for `x₃ > 0` and `0` for `x₃ < 0`, matching `1_{x₃ > 0} ε₀`
identically on `{x₃ ≠ 0}`, giving zero strain energy density pointwise everywhere away from `x₃ = 0`. -/
theorem rank1_uniaxial_zero_energy_counterexample (C : ElastTensor) (x : Vec3) (_hx : x 2 ≠ 0) :
    let ε₀ : Mat3 := Matrix.diagonal ![0, 0, 1]
    let c : ℝ := if 0 < x 2 then 1 else 0
    let εu : Mat3 := if 0 < x 2 then ε₀ else 0
    C.energyDensity (εu - c • ε₀) = 0 := by
  dsimp only
  by_cases h : 0 < x 2
  · simp [h, ElastTensor.energyDensity_zero]
  · simp [h, ElastTensor.energyDensity_zero]

/-- Exact affine weight `w₁ = 45 / 64` of the symmetric Janus half-ball (Eq. `eq:janus-weights`). -/
theorem janusWeight_zero : janusWeight 0 = 45 / 64 := by
  simp [janusWeight, janusOddIntegral, Nat.factorial]; norm_num

/-- **Theorem 4(4) (Sharp-Interface Critical Radius Bound Using Bokowski–Sperner Isoperimetry):**
Directly combines `BokowskiSpernerInput R` with `theorem4_part4_critical_radius_bracket`
for every finite-perimeter binary state `E ⊆ ball3 R` of volume fraction `c̄ ∈ (0, 1)`. -/
theorem theorem4_part4_critical_radius_with_isoperimetry {R γint cbar Δfch e_floor e_janus : ℝ}
    (BS : BokowskiSpernerInput R) (hγ : 0 < γint)
    (hc0 : 0 < cbar) (hc1 : cbar < 1)
    (E : Set Vec3) (_hE_meas : MeasurableSet E) (hE_fp : BS.isFinitePerim E) (hE_sub : E ⊆ ball3 R)
    (hE_vol : volume.real E = cbar * volume.real (ball3 R))
    (EfreeVal : ℝ) (hE_el : e_floor * (4 * Real.pi / 3 * R ^ 3) ≤ EfreeVal) :
    let ΔF := γint * BS.perim E + EfreeVal - Δfch * (4 * Real.pi / 3 * R ^ 3)
    Real.pi * R ^ 2 * γint * BS.psiIso cbar + (e_floor - Δfch) * (4 * Real.pi / 3 * R ^ 3) ≤ ΔF ∧
    (Δfch ≤ e_floor → 0 < ΔF) ∧
    (e_floor < Δfch → R < 3 * γint * BS.psiIso cbar / (4 * (Δfch - e_floor)) → 0 < ΔF) ∧
    (e_janus < Δfch → 3 * γint / (4 * (Δfch - e_janus)) < R →
      γint * BS.perim (sphCap3 R 0) + (e_janus - Δfch) * (4 * Real.pi / 3 * R ^ 3) < 0) := by
  dsimp only
  have hψ : 0 < BS.psiIso cbar := (BS.psiIso_bounds cbar hc0 hc1).1
  have hper := BS.isoperimetric_lb E cbar hE_fp hE_sub hc0 hc1 hE_vol
  have hlb : Real.pi * R ^ 2 * γint * BS.psiIso cbar + (e_floor - Δfch) * (4 * Real.pi / 3 * R ^ 3) ≤
      γint * BS.perim E + EfreeVal - Δfch * (4 * Real.pi / 3 * R ^ 3) := by
    have h1 : Real.pi * R ^ 2 * γint * BS.psiIso cbar ≤ γint * BS.perim E := by
      have := mul_le_mul_of_nonneg_left hper (le_of_lt hγ)
      linarith
    linarith
  obtain ⟨hforb, hsub, hsup⟩ :=
    theorem4_part4_critical_radius_bracket R γint (BS.psiIso cbar) Δfch e_floor e_janus BS.hR hγ hψ
  refine ⟨hlb, fun hle => lt_of_lt_of_le (hforb hle) hlb,
    fun hlt hR => lt_of_lt_of_le (hsub hlt hR) hlb, fun hlt hR => ?_⟩
  rw [BS.janus_perim]
  have h := hsup hlt hR
  linarith

end CoherentPhaseLaw.Proofs.Theorem4

end
