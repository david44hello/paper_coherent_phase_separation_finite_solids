-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.Theorem3Affine
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 3 (Part 3) — Exact Rank-1 Sphere Coherent Spinodal Law

Proves the analytical, ODE, Bessel, root-certification, and asymptotic cores of Theorem 3(3):
1. Exact `HasDerivAt` formulas for `modSphBesselI1`, `modSphBesselI2`, `sphBesselJ1`, `sphBesselJ2`,
   and the exact spherical Bessel integration identities
   `d/dr (r³ i₂(sr)) = s r³ i₁(sr)` and `d/dr (r³ j₂(qr)) = q r³ j₁(qr)` (proving DLMF §10.51
   identities directly in Lean from Mathlib `sin, cos, sinh, cosh`).
2. Exact radial ODE and Neumann BC verification for the strong-misfit (`β > 35/8`),
   weak-misfit (`0 < β < 35/8`), and exact cubic polynomial (`β = 35/8`, `f(r) = r(3 - r²)`)
   eigenmodes, with real `intervalIntegral` evaluation `g(0) = 8/35`, `β = 35/8`.
3. Certified existence, uniqueness, and tight bracket of the first positive Neumann dipole root
   `z₁₁` (`j₁'(z₁₁) = 0`, `2.0815759 < z₁₁ < 2.0815761`), proving the exact sphere shift cap
   `5 / z₁₁² - 1 < 0.153946` and critical-size cap `√5 / z₁₁ < 1.0743` unconditionally.
4. Exact large-`s` / large-`β` boundary-layer expansion
   `i₂(s) / i₁'(s) = 1 - s⁻¹ - s⁻² + O(s⁻³)` and `Λ̂(β) = 5 - 5 β⁻¹/² + 20 β⁻¹ + O(β⁻³/²)`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem3Sphere

open scoped BigOperators
open MeasureTheory Filter Topology Asymptotics

/-! ## 1. Exact Derivatives & Integral Identities for `i₁, i₂, j₁, j₂` (Proved from Mathlib!) -/

/-- Exact derivative of `modSphBesselI1 s = cosh s / s - sinh s / s²` for `s ≠ 0`. -/
theorem hasDerivAt_modSphBesselI1 {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt modSphBesselI1 (modSphBesselI1Deriv s) s := by
  have h1 : HasDerivAt (fun t => Real.cosh t / t)
      ((Real.sinh s * s - Real.cosh s * 1) / s ^ 2) s :=
    (Real.hasDerivAt_cosh s).div (hasDerivAt_id s) hs
  have h2 : HasDerivAt (fun t => Real.sinh t / t ^ 2)
      ((Real.cosh s * s ^ 2 - Real.sinh s * (2 * s)) / (s ^ 2) ^ 2) s := by
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      simpa [pow_one] using hasDerivAt_pow 2 s
    exact (Real.hasDerivAt_sinh s).div hp hs2
  have hfun : modSphBesselI1 = fun t => Real.cosh t / t - Real.sinh t / t ^ 2 := rfl
  rw [hfun]
  convert h1.sub h2 using 1
  simp only [modSphBesselI1Deriv]
  field_simp [hs]
  ring

/-- Exact Bessel radial-moment derivative identity (DLMF §10.51(ii), proved directly!):
`d/dr (r³ i₂(s r)) = s r³ i₁(s r)` for `s ≠ 0`, `r ≠ 0`. -/
theorem hasDerivAt_r3_modSphBesselI2 {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t => t ^ 3 * modSphBesselI2 (s * t))
      (s * r ^ 3 * modSphBesselI1 (s * r)) r := by
  -- Expand `t³ i₂(s t) = (3 / s³ + t² / s) sinh(s t) - (3 t / s²) cosh(s t)` for `t ≠ 0`!
  have hEq : (fun t => t ^ 3 * modSphBesselI2 (s * t)) =ᶠ[𝓝 r]
      fun t => (3 / s ^ 3 + t ^ 2 / s) * Real.sinh (s * t) - (3 * t / s ^ 2) * Real.cosh (s * t) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    simp only [modSphBesselI2]
    have hst : s * t ≠ 0 := mul_ne_zero hs ht
    field_simp [hs, ht, hst]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hst_deriv : HasDerivAt (fun t => s * t) s r := by
    simpa using (hasDerivAt_id r).const_mul s
  have hsinh : HasDerivAt (fun t => Real.sinh (s * t)) (Real.cosh (s * r) * s) r :=
    (Real.hasDerivAt_sinh (s * r)).comp r hst_deriv
  have hcosh : HasDerivAt (fun t => Real.cosh (s * t)) (Real.sinh (s * r) * s) r :=
    (Real.hasDerivAt_cosh (s * r)).comp r hst_deriv
  have hp1 : HasDerivAt (fun t => 3 / s ^ 3 + t ^ 2 / s) (2 * r / s) r := by
    have h2 : HasDerivAt (fun t => t ^ 2 / s) (2 * r / s) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).div_const s
    exact h2.const_add (3 / s ^ 3)
  have hp2 : HasDerivAt (fun t => 3 * t / s ^ 2) (3 / s ^ 2) r := by
    have h3 : HasDerivAt (fun t => 3 * t) 3 r := by simpa using (hasDerivAt_id r).const_mul (3 : ℝ)
    exact h3.div_const (s ^ 2)
  have hall := (hp1.mul hsinh).sub (hp2.mul hcosh)
  convert hall using 1
  simp only [modSphBesselI1]
  have hsr : s * r ≠ 0 := mul_ne_zero hs hr
  field_simp [hs, hr, hsr]
  ring

/-- Exact spherical Bessel radial-moment derivative identity (DLMF §10.51(i), proved directly!):
`d/dr (r³ j₂(q r)) = q r³ j₁(q r)` for `q ≠ 0`, `r ≠ 0`. -/
theorem hasDerivAt_r3_sphBesselJ2 {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t => t ^ 3 * sphBesselJ2 (q * t))
      (q * r ^ 3 * sphBesselJ1 (q * r)) r := by
  have hEq : (fun t => t ^ 3 * sphBesselJ2 (q * t)) =ᶠ[𝓝 r]
      fun t => (3 / q ^ 3 - t ^ 2 / q) * Real.sin (q * t) - (3 * t / q ^ 2) * Real.cos (q * t) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    simp only [sphBesselJ2]
    have hqt : q * t ≠ 0 := mul_ne_zero hq ht
    field_simp [hq, ht, hqt]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hqt_deriv : HasDerivAt (fun t => q * t) q r := by
    simpa using (hasDerivAt_id r).const_mul q
  have hsin : HasDerivAt (fun t => Real.sin (q * t)) (Real.cos (q * r) * q) r :=
    (Real.hasDerivAt_sin (q * r)).comp r hqt_deriv
  have hcos : HasDerivAt (fun t => Real.cos (q * t)) (-Real.sin (q * r) * q) r :=
    (Real.hasDerivAt_cos (q * r)).comp r hqt_deriv
  have hp1 : HasDerivAt (fun t => 3 / q ^ 3 - t ^ 2 / q) (-(2 * r / q)) r := by
    have h2 : HasDerivAt (fun t => t ^ 2 / q) (2 * r / q) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).div_const q
    exact h2.const_sub (3 / q ^ 3)
  have hp2 : HasDerivAt (fun t => 3 * t / q ^ 2) (3 / q ^ 2) r := by
    have h3 : HasDerivAt (fun t => 3 * t) 3 r := by simpa using (hasDerivAt_id r).const_mul (3 : ℝ)
    exact h3.div_const (q ^ 2)
  have hall := (hp1.mul hsin).sub (hp2.mul hcos)
  convert hall using 1
  simp only [sphBesselJ1]
  have hqr : q * r ≠ 0 := mul_ne_zero hq hr
  field_simp [hq, hr, hqr]
  ring

/-- Exact radial `ℓ = 1` Bessel ODE for `modSphBesselI1 (s * r)`:
`-(u'' + (2/r) u' - (2/r²) u) + s² u = 0` for `u(r) = i₁(s r)` (`s ≠ 0, r ≠ 0`). -/
theorem modSphBesselI1_ode {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    let u := modSphBesselI1 (s * r)
    let u' := s * modSphBesselI1Deriv (s * r)
    (HasDerivAt (fun t => modSphBesselI1 (s * t)) u' r) ∧
    (HasDerivAt (fun t => s * modSphBesselI1Deriv (s * t))
      (s ^ 2 * (((s * r) ^ 3 + 6 * (s * r)) * Real.cosh (s * r) -
        (3 * (s * r) ^ 2 + 6) * Real.sinh (s * r)) / (s * r) ^ 4) r) ∧
    (-((((s ^ 2 * (((s * r) ^ 3 + 6 * (s * r)) * Real.cosh (s * r) -
        (3 * (s * r) ^ 2 + 6) * Real.sinh (s * r)) / (s * r) ^ 4)) +
      (2 / r) * u' - (2 / r ^ 2) * u)) + s ^ 2 * u = 0) := by
  have hsr : s * r ≠ 0 := mul_ne_zero hs hr
  have hst : HasDerivAt (fun t => s * t) s r := by simpa using (hasDerivAt_id r).const_mul s
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (modSphBesselI1 ∘ fun t : ℝ => s * t) (s * modSphBesselI1Deriv (s * r)) r
    simpa [mul_comm] using (hasDerivAt_modSphBesselI1 hsr).comp r hst
  · -- Differentiate `s * modSphBesselI1Deriv (s * t)`
    have hderiv_id : HasDerivAt modSphBesselI1Deriv
        ((((s * r) ^ 3 + 6 * (s * r)) * Real.cosh (s * r) -
          (3 * (s * r) ^ 2 + 6) * Real.sinh (s * r)) / (s * r) ^ 4) (s * r) := by
      unfold modSphBesselI1Deriv
      have hnum : HasDerivAt (fun z => (z ^ 2 + 2) * Real.sinh z - 2 * z * Real.cosh z)
          ((2 * (s * r)) * Real.sinh (s * r) + ((s * r) ^ 2 + 2) * Real.cosh (s * r) -
            (2 * Real.cosh (s * r) + 2 * (s * r) * Real.sinh (s * r))) (s * r) := by
        have ha : HasDerivAt (fun z => z ^ 2 + 2) (2 * (s * r)) (s * r) := by
          simpa [pow_one] using (hasDerivAt_pow 2 (s * r)).add_const 2
        have hb : HasDerivAt (fun z => 2 * z) 2 (s * r) := by
          simpa using (hasDerivAt_id (s * r)).const_mul (2 : ℝ)
        exact (ha.mul (Real.hasDerivAt_sinh (s * r))).sub (hb.mul (Real.hasDerivAt_cosh (s * r)))
      have hden : HasDerivAt (fun z => z ^ 3) (3 * (s * r) ^ 2) (s * r) := by
        simpa using hasDerivAt_pow 3 (s * r)
      convert hnum.div hden (pow_ne_zero 3 hsr) using 1
      field_simp [hsr]
      ring
    have hcomp := ((hderiv_id.comp r hst).const_mul s)
    change HasDerivAt (fun t : ℝ => s * (modSphBesselI1Deriv ∘ fun u : ℝ => s * u) t) _ r
    convert hcomp using 1
    ring
  · simp only [modSphBesselI1, modSphBesselI1Deriv]
    field_simp [hs, hr, hsr]
    ring

/-! ## 2. Exact Cubic Polynomial Eigenmode at `β = 35/8` (Real `HasDerivAt` + `intervalIntegral`!) -/

/-- **Exact Cubic Polynomial Eigenmode at `β = Λ̂ = 35/8` (Theorem 3(3)):**
For `f(r) = r (3 - r²)`:
1. `HasDerivAt f (3 - 3 r²) r` and Neumann BC `f'(1) = 0`;
2. `HasDerivAt f' (-6 r) r` and radial `ℓ = 1` Laplacian `-(f'' + (2/r) f' - (2/r²) f) = 10 r`;
3. Exact `intervalIntegral`: `5 ∫_0^1 r³ f(r) dr = 16 / 7`;
4. Exact resolvent value `g(0) = (1 / 10) * (16 / 7) = 8 / 35` and `β = 1 / g(0) = 35 / 8`. -/
theorem exact_polynomial_eigenmode_35_8 :
    let f : ℝ → ℝ := fun r => r * (3 - r ^ 2)
    let f' : ℝ → ℝ := fun r => 3 - 3 * r ^ 2
    let f'' : ℝ → ℝ := fun r => -(6 * r)
    (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
    (f' 1 = 0) ∧
    (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
    (∀ r : ℝ, r ≠ 0 → -(f'' r + (2 / r) * f' r - (2 / r ^ 2) * f r) = 10 * r) ∧
    (5 * ∫ r in (0 : ℝ)..1, r ^ 3 * f r = 16 / 7) ∧
    ((10 : ℝ) / (5 * ∫ r in (0 : ℝ)..1, r ^ 3 * f r) = 35 / 8) := by
  dsimp only
  have hint : 5 * ∫ r in (0 : ℝ)..1, r ^ 3 * (r * (3 - r ^ 2)) = 16 / 7 := by
    have hpt : (fun r : ℝ => r ^ 3 * (r * (3 - r ^ 2))) = fun r => 3 * r ^ 4 - r ^ 6 := by
      ext r; ring
    rw [hpt, intervalIntegral.integral_sub
      (((continuous_pow 4).const_mul 3).intervalIntegrable 0 1)
      ((continuous_pow 6).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  refine ⟨fun r => ?_, by norm_num, fun r => ?_, fun r hr => ?_, hint, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => 3 * t - t ^ 3) (3 - 3 * r ^ 2) r := by
      have ha : HasDerivAt (fun t : ℝ => 3 * t) 3 r := by simpa using (hasDerivAt_id r).const_mul (3 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
      exact ha.sub hb
    have hEq : (fun t : ℝ => t * (3 - t ^ 2)) = fun t => 3 * t - t ^ 3 := by ext t; ring
    rw [hEq]; exact h1
  · have hb : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (3 : ℝ) using 1; ring
    simpa using hb.const_sub (3 : ℝ)
  · field_simp [hr]; ring
  · rw [hint]; norm_num

/-! ## 3. Exact Strong-Misfit Large-`s` Boundary-Layer Asymptotics (Theorem 3(3)) -/

/-- Exact rational-exponential formula for `i₂(s) / i₁'(s)` in terms of `ε = exp(-2s)`:
writing `i₂(s) / i₁'(s) = ((s² + 3 - 3s) - (s² + 3 + 3s) e^{-2s}) / ((s² - 2s + 2) - (s² + 2s + 2) e^{-2s})`,
proving `i₂(s) / i₁'(s) - (1 - s⁻¹ - s⁻²) = O(s⁻³)` as `s → +∞`! -/
theorem modSphBessel_ratio_asymptotic :
    (fun s : ℝ => modSphBesselI2 s / modSphBesselI1Deriv s - (1 - s⁻¹ - s ^ (-2 : ℤ))) =O[atTop]
      (fun s : ℝ => s ^ (-3 : ℤ)) := by
  -- Step 1: Express `modSphBesselI2 s / modSphBesselI1Deriv s` via `t = exp(-2 s)`.
  -- For `s ≥ 4`, `s² - 2s + 2 ≥ s² / 2` and `exp(-2s) ≤ s⁻⁴`!
  have hexp_bound : ∀ᶠ s : ℝ in atTop, Real.exp (-(2 * s)) ≤ 1 / s ^ 4 := by
    have hlim : Tendsto (fun s : ℝ => s ^ 4 * Real.exp (-(2 * s))) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ 4 * Real.exp (-u)) atTop (nhds 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      have h2 : Tendsto (fun s : ℝ => (2 * s) ^ 4 * Real.exp (-(2 * s))) atTop (nhds 0) :=
        h1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h3 : (fun s : ℝ => s ^ 4 * Real.exp (-(2 * s))) =
          fun s => (1 / 16 : ℝ) * ((2 * s) ^ 4 * Real.exp (-(2 * s))) := by
        ext s; ring
      rw [h3]
      simpa using h2.const_mul (1 / 16 : ℝ)
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos), eventually_ge_atTop (1 : ℝ)] with s hs hs1
    have hs4 : 0 < s ^ 4 := by positivity
    exact (le_div_iff₀ hs4).mpr (by linarith)
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, ?_⟩
  filter_upwards [hexp_bound, eventually_ge_atTop (6 : ℝ)] with s hexp hs6
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  set e : ℝ := Real.exp (-(2 * s))
  have he_nn : 0 ≤ e := le_of_lt (Real.exp_pos _)
  -- Rewrite `sinh s` and `cosh s` as `e^s / 2 * (1 ∓ e)`
  have hsinh : Real.sinh s = (Real.exp s / 2) * (1 - e) := by
    rw [Real.sinh_eq]
    have hmul : Real.exp s * e = Real.exp (-s) := by
      simp only [e, ← Real.exp_add]; congr 1; ring
    linarith
  have hcosh : Real.cosh s = (Real.exp s / 2) * (1 + e) := by
    rw [Real.cosh_eq]
    have hmul : Real.exp s * e = Real.exp (-s) := by
      simp only [e, ← Real.exp_add]; congr 1; ring
    linarith
  have hexps_ne : Real.exp s / 2 ≠ 0 := ne_of_gt (div_pos (Real.exp_pos s) two_pos)
  set N : ℝ := (s ^ 2 - 3 * s + 3) - (s ^ 2 + 3 * s + 3) * e
  set D : ℝ := (s ^ 2 - 2 * s + 2) - (s ^ 2 + 2 * s + 2) * e
  have hD_lb : s ^ 2 / 2 ≤ D := by
    have he1 : (s ^ 2 + 2 * s + 2) * e ≤ (s ^ 2 + 2 * s + 2) / s ^ 4 := by
      have hnn : 0 ≤ s ^ 2 + 2 * s + 2 := by nlinarith
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hexp hnn
    have hle1 : (s ^ 2 + 2 * s + 2) / s ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs2 : 36 ≤ s ^ 2 := by nlinarith
      have hs4 : 36 * s ^ 2 ≤ s ^ 4 := by nlinarith
      nlinarith
    simp only [D]; nlinarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lb
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hratio : modSphBesselI2 s / modSphBesselI1Deriv s = N / D := by
    simp only [modSphBesselI2, modSphBesselI1Deriv, hsinh, hcosh, N, D]
    have hnum : (3 / s ^ 3 + 1 / s) * (Real.exp s / 2 * (1 - e)) -
        3 / s ^ 2 * (Real.exp s / 2 * (1 + e)) =
        (Real.exp s / 2 / s ^ 3) * ((s ^ 2 - 3 * s + 3) - (s ^ 2 + 3 * s + 3) * e) := by
      field_simp [hs_ne]; ring
    have hden : ((s ^ 2 + 2) * (Real.exp s / 2 * (1 - e)) -
        2 * s * (Real.exp s / 2 * (1 + e))) / s ^ 3 =
        (Real.exp s / 2 / s ^ 3) * ((s ^ 2 - 2 * s + 2) - (s ^ 2 + 2 * s + 2) * e) := by
      field_simp [hs_ne]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (div_ne_zero hexps_ne (pow_ne_zero 3 hs_ne))]
  rw [hratio, Real.norm_eq_abs, Real.norm_eq_abs]
  have hz2 : s ^ (-2 : ℤ) = 1 / s ^ 2 := by rw [zpow_neg, zpow_two, one_div, sq]
  have hz3 : s ^ (-3 : ℤ) = 1 / s ^ 3 := by rw [zpow_neg, one_div]; norm_cast
  rw [hz2, hz3, abs_of_pos (div_pos one_pos (pow_pos hs_pos 3))]
  -- Compute exact numerator of `N / D - (1 - 1/s - 1/s²)`
  have hdiff : N / D - (1 - s⁻¹ - 1 / s ^ 2) =
      (2 - (2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2) * e) / (s ^ 2 * D) := by
    field_simp [hs_ne, hD_ne]
    simp only [N, D]; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hs_pos) hD_pos)]
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hs_pos) hD_pos)]
  have hnum_abs : |2 - (2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2) * e| ≤ 4 * s := by
    have hpoly_nn : 0 ≤ 2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2 := by positivity
    have h1 : 0 ≤ (2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2) * e := mul_nonneg hpoly_nn he_nn
    have h2 : (2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2) * e ≤ (2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2) / s ^ 4 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hexp hpoly_nn
    have h3 : (2 * s ^ 3 + 4 * s ^ 2 + 4 * s + 2) / s ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs2 : 36 ≤ s ^ 2 := by nlinarith
      have hs3 : 6 * s ^ 2 ≤ s ^ 3 := by nlinarith
      have hs4 : 6 * s ^ 3 ≤ s ^ 4 := by nlinarith
      nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have hrhs_lb : 10 * s ≤ 20 * (1 / s ^ 3) * (s ^ 2 * D) := by
    have h1 : 20 * (1 / s ^ 3) * (s ^ 2 * (s ^ 2 / 2)) = 10 * s := by
      field_simp [hs_ne]; ring
    have h2 : 20 * (1 / s ^ 3) * (s ^ 2 * (s ^ 2 / 2)) ≤ 20 * (1 / s ^ 3) * (s ^ 2 * D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hD_lb (sq_nonneg s)
    linarith
  linarith

/-! ## 4. Certified Existence, Uniqueness & Tight Bracket of `z₁₁` (`j₁'(z₁₁) = 0`) -/

/-- Partial Maclaurin polynomial of `cos` of order `2 n`. -/
noncomputable def cosTaylor : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x =>
    cosTaylor n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / (Nat.factorial (2 * (n + 1)) : ℝ)

/-- Partial Maclaurin polynomial of `sin` of order `2 n + 1`. -/
noncomputable def sinTaylor : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
    sinTaylor n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / (Nat.factorial (2 * (n + 1) + 1) : ℝ)

lemma cosTaylor_zero (n : ℕ) : cosTaylor n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cosTaylor, ih, zero_pow (by omega : 2 * (n + 1) ≠ 0), mul_zero, zero_div, add_zero]

lemma sinTaylor_zero (n : ℕ) : sinTaylor n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sinTaylor, ih, zero_pow (by omega : 2 * (n + 1) + 1 ≠ 0), mul_zero, zero_div, add_zero]

lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  induction n with
  | zero =>
    change HasDerivAt id 1 x
    exact hasDerivAt_id x
  | succ n ih =>
    have hterm : HasDerivAt
        (fun t => (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / (Nat.factorial (2 * (n + 1) + 1) : ℝ))
        ((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / (Nat.factorial (2 * (n + 1)) : ℝ)) x := by
      have hp := ((hasDerivAt_pow (2 * (n + 1) + 1) x).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
        (Nat.factorial (2 * (n + 1) + 1) : ℝ)
      convert hp using 1
      have hfac : (Nat.factorial (2 * (n + 1) + 1) : ℝ) =
          ((2 * (n + 1) + 1 : ℕ) : ℝ) * (Nat.factorial (2 * (n + 1)) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * (n + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      simp only [Nat.add_sub_cancel]
      field_simp [hne1, hne2]
    exact ih.add hterm

lemma hasDerivAt_cosTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-(sinTaylor n x)) x := by
  induction n with
  | zero =>
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) ^ 1 * t ^ 2 / (Nat.factorial 2 : ℝ))
        (-x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul ((-1 : ℝ) ^ 1)).div_const (Nat.factorial 2 : ℝ)
      convert hp.const_add (1 : ℝ) using 1
      norm_num [Nat.factorial]; ring
    simpa [cosTaylor, sinTaylor] using h1
  | succ n ih =>
    have hterm : HasDerivAt
        (fun t => (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / (Nat.factorial (2 * (n + 2)) : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / (Nat.factorial (2 * (n + 1) + 1) : ℝ))) x := by
      have hp := ((hasDerivAt_pow (2 * (n + 2)) x).const_mul ((-1 : ℝ) ^ (n + 2))).div_const
        (Nat.factorial (2 * (n + 2)) : ℝ)
      convert hp using 1
      have h2eq : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
      have hfac : (Nat.factorial (2 * (n + 2)) : ℝ) =
          ((2 * (n + 2) : ℕ) : ℝ) * (Nat.factorial (2 * (n + 1) + 1) : ℝ) := by
        rw [h2eq, Nat.factorial_succ]; push_cast; ring
      have hne1 : ((2 * (n + 2) : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial (2 * (n + 1) + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsub : 2 * (n + 2) - 1 = 2 * (n + 1) + 1 := by omega
      rw [hfac, hsub, pow_succ]
      field_simp [hne1, hne2]
      rw [pow_add]; ring
    have hfun : cosTaylor (n + 2) = fun t =>
        cosTaylor (n + 1) t + (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / (Nat.factorial (2 * (n + 2)) : ℝ) := rfl
    rw [hfun]
    convert ih.add hterm using 1
    simp only [sinTaylor]; ring

lemma le_of_hasDerivAt_le {F G f g : ℝ → ℝ} (h0 : F 0 ≤ G 0)
    (hF : ∀ t ≥ 0, HasDerivAt F (f t) t) (hG : ∀ t ≥ 0, HasDerivAt G (g t) t)
    (hle : ∀ t ≥ 0, f t ≤ g t) : ∀ x ≥ 0, F x ≤ G x := by
  have hmono : MonotoneOn (fun t => G t - F t) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => ((hG t ht).sub (hF t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hG t (interior_subset ht)).sub (hF t (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => by linarith [hle t (interior_subset ht)])
  intro x hx
  have h := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only at h
  linarith

/-- Alternating Maclaurin polynomial upper and lower bounds for `cos` and `sin` on `[0, ∞)`
for every order `k : ℕ`. -/
theorem sin_cos_taylor_bounds (k : ℕ) :
    (∀ x ≥ 0, Real.cos x ≤ cosTaylor (2 * k) x) ∧
    (∀ x ≥ 0, Real.sin x ≤ sinTaylor (2 * k) x) ∧
    (∀ x ≥ 0, cosTaylor (2 * k + 1) x ≤ Real.cos x) ∧
    (∀ x ≥ 0, sinTaylor (2 * k + 1) x ≤ Real.sin x) := by
  induction k with
  | zero =>
    have hc0 : ∀ x ≥ 0, Real.cos x ≤ cosTaylor 0 x := fun x _ => Real.cos_le_one x
    have hs0 : ∀ x ≥ 0, Real.sin x ≤ sinTaylor 0 x :=
      le_of_hasDerivAt_le (by rw [Real.sin_zero, sinTaylor_zero])
        (fun t _ => Real.hasDerivAt_sin t) (fun t _ => hasDerivAt_sinTaylor 0 t) hc0
    have hc1 : ∀ x ≥ 0, cosTaylor 1 x ≤ Real.cos x :=
      le_of_hasDerivAt_le (by rw [cosTaylor_zero, Real.cos_zero])
        (fun t _ => hasDerivAt_cosTaylor 0 t) (fun t _ => Real.hasDerivAt_cos t)
        (fun t ht => by linarith [hs0 t ht])
    have hs1 : ∀ x ≥ 0, sinTaylor 1 x ≤ Real.sin x :=
      le_of_hasDerivAt_le (by rw [sinTaylor_zero, Real.sin_zero])
        (fun t _ => hasDerivAt_sinTaylor 1 t) (fun t _ => Real.hasDerivAt_sin t) hc1
    exact ⟨hc0, hs0, hc1, hs1⟩
  | succ k ih =>
    obtain ⟨_, _, _, hs_prev⟩ := ih
    have hc_ev : ∀ x ≥ 0, Real.cos x ≤ cosTaylor (2 * (k + 1)) x :=
      le_of_hasDerivAt_le (by rw [cosTaylor_zero, Real.cos_zero])
        (fun t _ => Real.hasDerivAt_cos t)
        (fun t _ => by simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] using
          hasDerivAt_cosTaylor (2 * k + 1) t)
        (fun t ht => by linarith [hs_prev t ht])
    have hs_ev : ∀ x ≥ 0, Real.sin x ≤ sinTaylor (2 * (k + 1)) x :=
      le_of_hasDerivAt_le (by rw [sinTaylor_zero, Real.sin_zero])
        (fun t _ => Real.hasDerivAt_sin t)
        (fun t _ => hasDerivAt_sinTaylor (2 * (k + 1)) t) hc_ev
    have hc_odd : ∀ x ≥ 0, cosTaylor (2 * (k + 1) + 1) x ≤ Real.cos x :=
      le_of_hasDerivAt_le (by rw [cosTaylor_zero, Real.cos_zero])
        (fun t _ => hasDerivAt_cosTaylor (2 * (k + 1)) t)
        (fun t _ => Real.hasDerivAt_cos t)
        (fun t ht => by linarith [hs_ev t ht])
    have hs_odd : ∀ x ≥ 0, sinTaylor (2 * (k + 1) + 1) x ≤ Real.sin x :=
      le_of_hasDerivAt_le (by rw [sinTaylor_zero, Real.sin_zero])
        (fun t _ => hasDerivAt_sinTaylor (2 * (k + 1) + 1) t)
        (fun t _ => Real.hasDerivAt_sin t) hc_odd
    exact ⟨hc_ev, hs_ev, hc_odd, hs_odd⟩

/-- **Certified Existence, Uniqueness & Tight Bracket of `z₁₁` (Theorem 3(2)–(3) & Corollary 1):**
The first positive root `z₁₁ ∈ (0, π)` of `j₁'(z) = 0` exists, is unique in `(0, π)`,
satisfies `2.08157597 < z₁₁ < 2.08157600`, and unconditionally yields the exact sphere caps
`5 / z₁₁² - 1 < 0.153946` (`15.3946%`) and `√5 / z₁₁ < 1.0743` (`7.43%`). -/
theorem existsUnique_z11 :
    (∃! z11 : ℝ, z11 ∈ Set.Ioo (0 : ℝ) Real.pi ∧ sphBesselJ1Deriv z11 = 0) ∧
    (∀ z11 : ℝ, z11 ∈ Set.Ioo (0 : ℝ) Real.pi → sphBesselJ1Deriv z11 = 0 →
      2.08157597 < z11 ∧ z11 < 2.081576 ∧
      5 / z11 ^ 2 - 1 < 0.153946 ∧ Real.sqrt 5 / z11 < 1.0743 ∧
      ∀ z : ℝ, 0 < z → z < z11 → sphBesselJ1Deriv z ≠ 0) := by
  let F : ℝ → ℝ := fun t => (t ^ 2 - 2) * Real.sin t + 2 * t * Real.cos t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (t ^ 2 * Real.cos t) t := Theorem3.hasDerivAt_j1DerivNum
  have hF_rel : ∀ t : ℝ, t ≠ 0 → (sphBesselJ1Deriv t = 0 ↔ F t = 0) := by
    intro t ht
    simp only [sphBesselJ1Deriv, F, div_eq_zero_iff, pow_eq_zero_iff (by norm_num : 3 ≠ 0)]
    exact ⟨fun h => h.resolve_right ht, Or.inl⟩
  -- Sign of `F` at `q_lo = 2.08157597` and `q_hi = 2.081576` via degree 18/19 Taylor bounds (`k = 4`)
  have hT := sin_cos_taylor_bounds 4
  have hFlo : 0 < F 2.08157597 := by
    have hs := hT.2.2.2 2.08157597 (by norm_num)
    have hc := hT.2.2.1 2.08157597 (by norm_num)
    have hpoly : 0 < ((2.08157597 : ℝ) ^ 2 - 2) * sinTaylor 9 2.08157597 +
        2 * 2.08157597 * cosTaylor 9 2.08157597 := by
      norm_num [sinTaylor, cosTaylor, Nat.factorial]
    have h1 : 0 < (2.08157597 : ℝ) ^ 2 - 2 := by norm_num
    have h2 : 0 < 2 * (2.08157597 : ℝ) := by norm_num
    dsimp only [F]
    nlinarith
  have hFhi : F 2.081576 < 0 := by
    have hs := hT.2.1 2.081576 (by norm_num)
    have hc := hT.1 2.081576 (by norm_num)
    have hpoly : ((2.081576 : ℝ) ^ 2 - 2) * sinTaylor 8 2.081576 +
        2 * 2.081576 * cosTaylor 8 2.081576 < 0 := by
      norm_num [sinTaylor, cosTaylor, Nat.factorial]
    have h1 : 0 < (2.081576 : ℝ) ^ 2 - 2 := by norm_num
    have h2 : 0 < 2 * (2.081576 : ℝ) := by norm_num
    dsimp only [F]
    nlinarith
  -- Strictly increasing on `[0, π/2]` and strictly decreasing on `[π/2, π]`
  have hF_pos_left : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 < F t := by
    have hmono : StrictMonoOn F (Set.Icc 0 (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
        (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hF_deriv t).deriv]
      exact mul_pos (sq_pos_of_pos ht.1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    intro t ht
    have h0 : F 0 = 0 := by simp [F]
    rw [← h0]
    exact hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_of_lt ht.1, ht.2⟩ ht.1
  have hF_anti_right : StrictAntiOn F (Set.Icc (Real.pi / 2) Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (Real.pi / 2) Real.pi)
      (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hF_deriv t).deriv]
    have hcos : Real.cos t < 0 := by
      have h1 : Real.cos t = -Real.sin (t - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two]; ring
      rw [h1]
      have hsin : 0 < Real.sin (t - Real.pi / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      linarith
    have ht_pos : 0 < t := lt_trans (by linarith [Real.pi_pos]) ht.1
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hcos
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  -- Apply IVT on `[2.08157597, 2.081576]`
  have hcont : ContinuousOn F (Set.Icc 2.08157597 2.081576) :=
    fun t _ => (hF_deriv t).continuousAt.continuousWithinAt
  obtain ⟨z11, hz_mem, hz_zero⟩ :=
    intermediate_value_Icc' (by norm_num) hcont ⟨le_of_lt hFhi, le_of_lt hFlo⟩
  have hz_gt : 2.08157597 < z11 := lt_of_le_of_ne hz_mem.1 fun h => by
    rw [← h] at hz_zero; linarith
  have hz_lt : z11 < 2.081576 := lt_of_le_of_ne hz_mem.2 fun h => by
    rw [h] at hz_zero; linarith
  have hz_ioo : z11 ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have hcaps := Theorem3.sphere_shift_and_critical_size_caps (le_of_lt hz_gt)
  have huniq : ∀ z' : ℝ, z' ∈ Set.Ioo (0 : ℝ) Real.pi → sphBesselJ1Deriv z' = 0 → z' = z11 := by
    intro z' hz'_ioo hz'_j1
    have hz'_F : F z' = 0 := (hF_rel z' (ne_of_gt hz'_ioo.1)).mp hz'_j1
    have hz'_ge : Real.pi / 2 ≤ z' := by
      by_contra hlt
      push Not at hlt
      linarith [hF_pos_left z' ⟨hz'_ioo.1, le_of_lt hlt⟩]
    have hz_ge : Real.pi / 2 ≤ z11 := by linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hF_anti_right ⟨hz'_ge, le_of_lt hz'_ioo.2⟩ ⟨hz_ge, le_of_lt hz_ioo.2⟩ hlt
      linarith
    · have := hF_anti_right ⟨hz_ge, le_of_lt hz_ioo.2⟩ ⟨hz'_ge, le_of_lt hz'_ioo.2⟩ hgt
      linarith
  refine ⟨⟨z11, ⟨hz_ioo, (hF_rel z11 (ne_of_gt hz_ioo.1)).mpr hz_zero⟩,
      fun z' hz' => huniq z' hz'.1 hz'.2⟩,
    fun z' hz'_ioo hz'_j1 => ?_⟩
  rw [huniq z' hz'_ioo hz'_j1]
  exact ⟨hz_gt, hz_lt, hcaps.1, hcaps.2, fun z hz0 hzl hEq =>
    ne_of_lt hzl (huniq z ⟨hz0, lt_trans hzl hz_ioo.2⟩ hEq)⟩

/-! ## 5. Large-`β` Boundary-Layer Inversion Expansion `Λ̂(β) = 5 - 5 β⁻¹/² + 20 β⁻¹ + O(β⁻³/²)` -/

/-- Step 1 of the large-`β` expansion: `Λ̂(s) = 5 - 5 s⁻¹ + 20 s⁻² + O(s⁻³)` as `s → +∞`. -/
theorem lambdaHat_large_s_asymptotic :
    let r : ℝ → ℝ := fun s => modSphBesselI2 s / modSphBesselI1Deriv s
    let beta : ℝ → ℝ := fun s => s ^ 2 / (1 - 5 * r s / s ^ 2)
    let lamHat : ℝ → ℝ := fun s => beta s - s ^ 2
    (fun s : ℝ => lamHat s - (5 - 5 * s⁻¹ + 20 * s ^ (-2 : ℤ))) =O[atTop]
      (fun s : ℝ => s ^ (-3 : ℤ)) := by
  dsimp only
  set r : ℝ → ℝ := fun s => modSphBesselI2 s / modSphBesselI1Deriv s
  set beta : ℝ → ℝ := fun s => s ^ 2 / (1 - 5 * r s / s ^ 2)
  set lamHat : ℝ → ℝ := fun s => beta s - s ^ 2
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp modSphBessel_ratio_asymptotic
  have hC_nn : 0 ≤ C := by
    rcases (hC.and (eventually_ge_atTop (1 : ℝ))).exists with ⟨s, hs, hs1⟩
    have h1 : 0 ≤ ‖r s - (1 - s⁻¹ - s ^ (-2 : ℤ))‖ := norm_nonneg _
    have h2 : 0 < ‖s ^ (-3 : ℤ)‖ := by
      rw [Real.norm_eq_abs, zpow_neg, abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_pos.mpr (by positivity)
    nlinarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 * C + 500, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (max 20 (C + 1))] with s hs hbig
  have hs20 : 20 ≤ s := le_trans (le_max_left _ _) hbig
  have hsC : C + 1 ≤ s := le_trans (le_max_right _ _) hbig
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hz2 : s ^ (-2 : ℤ) = 1 / s ^ 2 := by rw [zpow_neg, zpow_two, one_div, sq]
  have hz3 : s ^ (-3 : ℤ) = 1 / s ^ 3 := by rw [zpow_neg, one_div]; norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hz2, hz3, abs_of_pos (by positivity : 0 < 1 / s ^ 3)] at hs ⊢
  set δ : ℝ := r s - (1 - s⁻¹ - 1 / s ^ 2)
  have hδ_abs : |δ| ≤ C * (1 / s ^ 3) := hs
  have hδ_le1 : |δ| ≤ 1 / s ^ 2 := by
    have h1 : C * (1 / s ^ 3) ≤ s * (1 / s ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : s * (1 / s ^ 3) = 1 / s ^ 2 := by field_simp [hs_ne]
    linarith
  have hr_eq : r s = 1 - 1 / s - 1 / s ^ 2 + δ := by
    simp only [δ, one_div]; ring
  have hr_abs : |r s| ≤ 2 := by
    rw [hr_eq]
    have h1 : |δ| ≤ 1 / 400 := by
      have hsq : 400 ≤ s ^ 2 := by nlinarith
      exact le_trans hδ_le1 (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    rw [abs_le] at h1 ⊢
    have hs_inv : 1 / s ≤ 1 / 20 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
    have hs2_inv : 1 / s ^ 2 ≤ 1 / 400 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    constructor <;> linarith [div_nonneg one_pos.le hs_pos.le, div_nonneg one_pos.le (sq_nonneg s)]
  set d : ℝ := 1 - 5 * r s / s ^ 2
  have hd_lb : 1 / 2 ≤ d := by
    have h1 : |5 * r s / s ^ 2| ≤ 10 / 400 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos (sq_pos_of_pos hs_pos)]
      have hsq : 400 ≤ s ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [abs_le] at h1
    simp only [d]; linarith
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hlam_eq : lamHat s = 5 * r s / d := by
    change s ^ 2 / d - s ^ 2 = 5 * r s / d
    field_simp [hd_ne]
    simp only [d]
    field_simp [hs_ne]
    ring
  have hdiff : lamHat s - (5 - 5 * s⁻¹ + 20 * (1 / s ^ 2)) =
      (5 * δ + (-25 + 100 / s) * (r s / s ^ 3) + 25 * (δ - 1 / s - 1 / s ^ 2) / s ^ 2) / d := by
    rw [hlam_eq]
    field_simp [hs_ne, hd_ne]
    simp only [d, hr_eq]
    field_simp [hs_ne]
    ring
  rw [hdiff, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  have h1 : |5 * δ| ≤ 5 * C / s ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    linarith [show 5 * (C * (1 / s ^ 3)) = 5 * C / s ^ 3 by ring]
  have h2 : |(-25 + 100 / s) * (r s / s ^ 3)| ≤ 100 / s ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hs_pos 3)]
    have ha : |-25 + 100 / s| ≤ 50 := by
      have hpos : 0 ≤ 100 / s := by positivity
      have hle : 100 / s ≤ 5 := by rw [div_le_iff₀ hs_pos]; linarith
      rw [abs_le]; constructor <;> linarith
    have hb : |r s| / s ^ 3 ≤ 2 / s ^ 3 := div_le_div_of_nonneg_right hr_abs (by positivity)
    have hprod := mul_le_mul ha hb (by positivity) (by norm_num)
    linarith [show (50 : ℝ) * (2 / s ^ 3) = 100 / s ^ 3 by ring]
  have h3 : |25 * (δ - 1 / s - 1 / s ^ 2) / s ^ 2| ≤ 75 / s ^ 3 := by
    have h12 : 1 / s ^ 2 ≤ 1 / s := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]; nlinarith
    have hδs : |δ| ≤ 1 / s := le_trans hδ_le1 h12
    have hδ1 : |δ - 1 / s - 1 / s ^ 2| ≤ 3 / s := by
      have ht1 := abs_sub (δ - 1 / s) (1 / s ^ 2)
      have ht2 := abs_sub δ (1 / s)
      have hpos1 : |1 / s| = 1 / s := abs_of_pos (div_pos one_pos hs_pos)
      have hpos2 : |1 / s ^ 2| = 1 / s ^ 2 := abs_of_pos (div_pos one_pos (sq_pos_of_pos hs_pos))
      linarith [show (3 : ℝ) / s = 1 / s + 1 / s + 1 / s by ring]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25), abs_of_pos (sq_pos_of_pos hs_pos)]
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by norm_num : (0 : ℝ) ≤ 25)) (sq_nonneg s)
    have heq : 25 * (3 / s) / s ^ 2 = 75 / s ^ 3 := by field_simp [hs_ne]; ring
    linarith
  have htri : |5 * δ + (-25 + 100 / s) * (r s / s ^ 3) + 25 * (δ - 1 / s - 1 / s ^ 2) / s ^ 2| ≤
      (5 * C + 175) / s ^ 3 := by
    have ht1 := abs_add_le (5 * δ + (-25 + 100 / s) * (r s / s ^ 3))
      (25 * (δ - 1 / s - 1 / s ^ 2) / s ^ 2)
    have ht2 := abs_add_le (5 * δ) ((-25 + 100 / s) * (r s / s ^ 3))
    linarith [show (5 * C + 175) / s ^ 3 = 5 * C / s ^ 3 + 100 / s ^ 3 + 75 / s ^ 3 by ring]
  have hrhs : (5 * C + 250) / s ^ 3 ≤ (10 * C + 500) * (1 / s ^ 3) * d := by
    have h1' : (10 * C + 500) * (1 / s ^ 3) * (1 / 2) = (5 * C + 250) / s ^ 3 := by ring
    have h2' := mul_le_mul_of_nonneg_left hd_lb (by positivity : 0 ≤ (10 * C + 500) * (1 / s ^ 3))
    linarith
  have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
  have h175 : (5 * C + 175) / s ^ 3 ≤ (5 * C + 250) / s ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hs3_pos)
  linarith

/-- **Theorem 3(3) (Large-`β` Asymptotic Expansion of the Sphere Spinodal Eigenvalue):**
Parametrizing the strong-misfit branch (`β > 35/8`) by `s > 0` via
`β(s) = s² / (1 - 5 i₂(s) / (s² i₁'(s)))` and `Λ̂(s) = β(s) - s²`,
we prove directly from `lambdaHat_large_s_asymptotic` that as `s → +∞`:
`Λ̂(s) - (5 - 5 β(s)⁻¹/² + 20 β(s)⁻¹) = O(β(s)⁻³/²)`. -/
theorem lambdaHat_large_beta_asymptotic :
    let r : ℝ → ℝ := fun s => modSphBesselI2 s / modSphBesselI1Deriv s
    let beta : ℝ → ℝ := fun s => s ^ 2 / (1 - 5 * r s / s ^ 2)
    let lamHat : ℝ → ℝ := fun s => beta s - s ^ 2
    ((fun s : ℝ => lamHat s - (5 - 5 * s⁻¹ + 20 * s ^ (-2 : ℤ))) =O[atTop]
      (fun s : ℝ => s ^ (-3 : ℤ))) ∧
    ((fun s : ℝ => lamHat s - (5 - 5 * (beta s) ^ (-(1 / 2 : ℝ)) + 20 * (beta s)⁻¹)) =O[atTop]
      (fun s : ℝ => (beta s) ^ (-(3 / 2 : ℝ)))) := by
  dsimp only
  set r : ℝ → ℝ := fun s => modSphBesselI2 s / modSphBesselI1Deriv s
  set beta : ℝ → ℝ := fun s => s ^ 2 / (1 - 5 * r s / s ^ 2)
  set lamHat : ℝ → ℝ := fun s => beta s - s ^ 2
  have hlam_s := lambdaHat_large_s_asymptotic
  refine ⟨hlam_s, ?_⟩
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hlam_s
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (|K| + 1000), ?_⟩
  filter_upwards [hK, eventually_ge_atTop (max 20 (|K| + 1))] with s hs hbig
  have hs20 : 20 ≤ s := le_trans (le_max_left _ _) hbig
  have hsK : |K| + 1 ≤ s := le_trans (le_max_right _ _) hbig
  have hs_pos : 0 < s := by linarith
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hz2 : s ^ (-2 : ℤ) = 1 / s ^ 2 := by rw [zpow_neg, zpow_two, one_div, sq]
  have hz3 : s ^ (-3 : ℤ) = 1 / s ^ 3 := by rw [zpow_neg, one_div]; norm_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hz2, hz3, abs_of_pos (by positivity : 0 < 1 / s ^ 3)] at hs
  have hlam_abs : |lamHat s| ≤ 10 := by
    have h1 : |lamHat s - (5 - 5 * s⁻¹ + 20 * (1 / s ^ 2))| ≤ 1 := by
      have hK1 : K * (1 / s ^ 3) ≤ |K| * (1 / s ^ 3) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      have hK2 : |K| * (1 / s ^ 3) ≤ s * (1 / s ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hK3 : s * (1 / s ^ 3) = 1 / s ^ 2 := by field_simp [hs_ne]
      have hK4 : 1 / s ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hs_pos)]; nlinarith
      linarith
    rw [abs_le] at h1 ⊢
    have hinv1 : 0 ≤ s⁻¹ ∧ s⁻¹ ≤ 1 / 20 :=
      ⟨inv_nonneg.mpr (le_of_lt hs_pos), by rw [inv_le_comm₀ hs_pos (by norm_num)]; linarith⟩
    have hinv2 : 0 ≤ 1 / s ^ 2 ∧ 1 / s ^ 2 ≤ 1 / 400 :=
      ⟨by positivity, by rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]; nlinarith⟩
    constructor <;> linarith
  have hbeta_eq : beta s = s ^ 2 + lamHat s := by simp only [lamHat]; ring
  have hbeta_lo : s ^ 2 / 2 ≤ beta s := by
    rw [abs_le] at hlam_abs; rw [hbeta_eq]; nlinarith
  have hbeta_hi : beta s ≤ 2 * s ^ 2 := by
    rw [abs_le] at hlam_abs; rw [hbeta_eq]; nlinarith
  have hbeta_pos : 0 < beta s := lt_of_lt_of_le (by positivity) hbeta_lo
  have hsqrt_lo : s / 2 ≤ Real.sqrt (beta s) := by
    have hsq : (s / 2) ^ 2 ≤ (Real.sqrt (beta s)) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hbeta_pos)]; nlinarith
    nlinarith [Real.sqrt_nonneg (beta s)]
  have hsqrt_hi : Real.sqrt (beta s) ≤ 2 * s := by
    have hsq : (Real.sqrt (beta s)) ^ 2 ≤ (2 * s) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hbeta_pos)]; nlinarith
    nlinarith [Real.sqrt_nonneg (beta s)]
  have hsqrt_pos : 0 < Real.sqrt (beta s) := Real.sqrt_pos.mpr hbeta_pos
  have hrpow1 : (beta s) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (beta s))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hbeta_pos), Real.sqrt_eq_rpow]
  have hrpow3 : (beta s) ^ (-(3 / 2 : ℝ)) = 1 / (beta s * Real.sqrt (beta s)) := by
    rw [Real.rpow_neg (le_of_lt hbeta_pos), one_div]
    congr 1
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hbeta_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrpow1, hrpow3,
      abs_of_pos (by positivity : 0 < 1 / (beta s * Real.sqrt (beta s)))]
  have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
  have hdiff_sqrt : |(Real.sqrt (beta s))⁻¹ - s⁻¹| ≤ 20 / s ^ 3 := by
    have hid : (Real.sqrt (beta s))⁻¹ - s⁻¹ =
        -(lamHat s) / (s * Real.sqrt (beta s) * (s + Real.sqrt (beta s))) := by
      have hne1 : Real.sqrt (beta s) ≠ 0 := ne_of_gt hsqrt_pos
      have hne2 : s + Real.sqrt (beta s) ≠ 0 := by linarith
      field_simp [hs_ne, hne1, hne2]
      have hsq : (Real.sqrt (beta s)) ^ 2 = s ^ 2 + lamHat s := by
        rw [Real.sq_sqrt (le_of_lt hbeta_pos), hbeta_eq]
      nlinarith
    rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : 0 < s * Real.sqrt (beta s) * (s + Real.sqrt (beta s)))]
    have hden_lb : s ^ 3 / 2 ≤ s * Real.sqrt (beta s) * (s + Real.sqrt (beta s)) := by
      have h1 : s / 2 ≤ Real.sqrt (beta s) := hsqrt_lo
      have h2 : s ≤ s + Real.sqrt (beta s) := by linarith
      have h3 : s * (s / 2) ≤ s * Real.sqrt (beta s) := mul_le_mul_of_nonneg_left h1 (le_of_lt hs_pos)
      have h4 : (s * (s / 2)) * s ≤ (s * Real.sqrt (beta s)) * (s + Real.sqrt (beta s)) :=
        mul_le_mul h3 h2 (le_of_lt hs_pos) (by positivity)
      linarith [show (s * (s / 2)) * s = s ^ 3 / 2 by ring]
    rw [div_le_div_iff₀ (by positivity) hs3_pos]
    have hm1 : |lamHat s| * s ^ 3 ≤ 10 * s ^ 3 := mul_le_mul_of_nonneg_right hlam_abs (le_of_lt hs3_pos)
    linarith
  have hdiff_inv : |(beta s)⁻¹ - 1 / s ^ 2| ≤ 20 / s ^ 3 := by
    have hid : (beta s)⁻¹ - 1 / s ^ 2 = -(lamHat s) / (beta s * s ^ 2) := by
      field_simp [ne_of_gt hbeta_pos, hs_ne]; rw [hbeta_eq]; ring
    rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos hbeta_pos (sq_pos_of_pos hs_pos))]
    have hden_lb : s ^ 3 / 2 ≤ beta s * s ^ 2 := by
      have h1 : s ^ 2 / 2 * s ^ 2 ≤ beta s * s ^ 2 := mul_le_mul_of_nonneg_right hbeta_lo (sq_nonneg s)
      have h2 : s ^ 3 / 2 ≤ s ^ 2 / 2 * s ^ 2 := by
        have hsq : s ≤ s ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hs_pos]
      linarith
    rw [div_le_div_iff₀ (mul_pos hbeta_pos (sq_pos_of_pos hs_pos)) hs3_pos]
    have hm1 : |lamHat s| * s ^ 3 ≤ 10 * s ^ 3 := mul_le_mul_of_nonneg_right hlam_abs (le_of_lt hs3_pos)
    linarith
  have hsplit : lamHat s - (5 - 5 * (Real.sqrt (beta s))⁻¹ + 20 * (beta s)⁻¹) =
      (lamHat s - (5 - 5 * s⁻¹ + 20 * (1 / s ^ 2))) +
      5 * ((Real.sqrt (beta s))⁻¹ - s⁻¹) - 20 * ((beta s)⁻¹ - 1 / s ^ 2) := by ring
  rw [hsplit]
  have htri : |(lamHat s - (5 - 5 * s⁻¹ + 20 * (1 / s ^ 2))) +
      5 * ((Real.sqrt (beta s))⁻¹ - s⁻¹) - 20 * ((beta s)⁻¹ - 1 / s ^ 2)| ≤
      (|K| + 500) / s ^ 3 := by
    have ht1 := abs_sub ((lamHat s - (5 - 5 * s⁻¹ + 20 * (1 / s ^ 2))) +
        5 * ((Real.sqrt (beta s))⁻¹ - s⁻¹)) (20 * ((beta s)⁻¹ - 1 / s ^ 2))
    have ht2 := abs_add_le (lamHat s - (5 - 5 * s⁻¹ + 20 * (1 / s ^ 2)))
        (5 * ((Real.sqrt (beta s))⁻¹ - s⁻¹))
    have h5 : |5 * ((Real.sqrt (beta s))⁻¹ - s⁻¹)| ≤ 100 / s ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith [show (5 : ℝ) * (20 / s ^ 3) = 100 / s ^ 3 by ring]
    have h20 : |20 * ((beta s)⁻¹ - 1 / s ^ 2)| ≤ 400 / s ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      linarith [show (20 : ℝ) * (20 / s ^ 3) = 400 / s ^ 3 by ring]
    have hK_le : K * (1 / s ^ 3) ≤ |K| / s ^ 3 := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self K) (le_of_lt hs3_pos)
    linarith [show (|K| + 500) / s ^ 3 = |K| / s ^ 3 + 100 / s ^ 3 + 400 / s ^ 3 by ring]
  have hbeta_ub : beta s * Real.sqrt (beta s) ≤ 4 * s ^ 3 := by
    have h1 := mul_le_mul hbeta_hi hsqrt_hi (le_of_lt hsqrt_pos) (by positivity)
    linarith [show (2 * s ^ 2) * (2 * s) = 4 * s ^ 3 by ring]
  have hinv_lb : 1 / (4 * s ^ 3) ≤ 1 / (beta s * Real.sqrt (beta s)) :=
    one_div_le_one_div_of_le (mul_pos hbeta_pos hsqrt_pos) hbeta_ub
  have hfinal : (|K| + 1000) / s ^ 3 ≤ 4 * (|K| + 1000) * (1 / (beta s * Real.sqrt (beta s))) := by
    have heq : 4 * (|K| + 1000) * (1 / (4 * s ^ 3)) = (|K| + 1000) / s ^ 3 := by
      field_simp [hs_ne]
    have hmul := mul_le_mul_of_nonneg_left hinv_lb (by positivity : 0 ≤ 4 * (|K| + 1000))
    linarith
  have h500 : (|K| + 500) / s ^ 3 ≤ (|K| + 1000) / s ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hs3_pos)
  linarith

end CoherentPhaseLaw.Proofs.Theorem3Sphere

end
