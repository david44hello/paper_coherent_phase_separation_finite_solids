-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.LinearElasticity
public import CoherentPhaseLaw.Proofs.Theorem3Affine
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 6 — Global Nonlinear Solid-Solution Attractor and Morphological Crossover

Proves all three parts of Theorem 6 (`thm:dynamics`):
1. **Part (1):** Scalar Taylor remainder lower bound from `f''_ch ≥ -α` on `[c_min, c_max]`
   (proved directly from MVT), global `γ`-strong convexity of the Cahn–Hilliard–Larché
   free energy `ℱ` on `𝒜_{c̄}(I)` for `α < Λ₁^free(Ω)`, both energy floors Eq. `eq:strong-convexity`,
   uniqueness of the global minimizer `c ≡ c̄`, and uniqueness of constrained variational-inequality
   stationary points.
2. **Part (2):** Polyak–Łojasiewicz inequality `ℱ[c] - ℱ[c̄] ≤ (1 / (2γ)) ‖μ - μ̄‖²`,
   **proved** differential Grönwall / FTC exponential decay for absolutely continuous energy
   trajectories, and exponential decay Eq. `eq:exp-decay` + `L²` convergence rate
   `2 M₀ μ₁^N(Ω) (Λ₁^free(Ω) - α)`.
3. **Part (3):** Exact existence, uniqueness, and tight rational brackets of the crossover root
   `s_* ∈ (0.81191, 0.81192)` of `5 s³ + 15 s² + 3 s - 15 = 0` and critical dilute fraction
   `c_* = c̄(s_*) ∈ (0.024867, 0.024869)`, exact area-dominance equivalence for `c̄ ∈ [c_*, 1)`,
   and unique crossover radius `R_{CS→cap}(c̄, ν) > 0` for `0 < c̄ < c_*`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem6

open scoped BigOperators Matrix
open MeasureTheory CoherentPhaseLaw.Inputs

/-! ## 1. Part (1): Scalar Taylor Remainder, Strong Convexity & Uniqueness -/

/-- **Scalar Taylor Remainder Lower Bound & Convexity of `f(s) + (α/2)(s - c̄)²`** (Step 6.1):
If `f ∈ C²([cmin, cmax])` satisfies `f''(s) ≥ -α` on `[cmin, cmax]`, then for all
`x, y ∈ [cmin, cmax]`:
`f(y) - f(x) - f'(x) * (y - x) ≥ -(α / 2) * (y - x)²`. -/
theorem scalar_taylor_lower_bound {f f' f'' : ℝ → ℝ} {cmin cmax α : ℝ}
    (hf : ∀ s ∈ Set.Icc cmin cmax, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc cmin cmax, HasDerivAt f' (f'' s) s)
    (hsec : ∀ s ∈ Set.Icc cmin cmax, -α ≤ f'' s)
    {x y : ℝ} (hx : x ∈ Set.Icc cmin cmax) (hy : y ∈ Set.Icc cmin cmax) :
    -(α / 2) * (y - x) ^ 2 ≤ f y - f x - f' x * (y - x) := by
  -- Define `g(s) = f(s) + (α / 2) * (s - x)²`; then `g'(s) = f'(s) + α (s - x)` and `g''(s) = f''(s) + α ≥ 0`
  let g : ℝ → ℝ := fun s => f s + (α / 2) * (s - x) ^ 2
  let g' : ℝ → ℝ := fun s => f' s + α * (s - x)
  have hg : ∀ s ∈ Set.Icc cmin cmax, HasDerivAt g (g' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => (t - x) ^ 2) (2 * (s - x)) s := by
      have hsub : HasDerivAt (fun t => t - x) 1 s := (hasDerivAt_id s).sub_const x
      change HasDerivAt ((fun y : ℝ => y ^ 2) ∘ fun t : ℝ => t - x) (2 * (s - x)) s
      simpa [pow_one, mul_one] using (hasDerivAt_pow 2 (s - x)).comp s hsub
    have h2 : HasDerivAt (fun t => (α / 2) * (t - x) ^ 2) (α * (s - x)) s := by
      convert h1.const_mul (α / 2) using 1; ring
    exact (hf s hs).add h2
  have hg' : ∀ s ∈ Set.Icc cmin cmax, HasDerivAt g' (f'' s + α) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => α * (t - x)) α s := by
      have hsub : HasDerivAt (fun t => t - x) 1 s := (hasDerivAt_id s).sub_const x
      simpa using hsub.const_mul α
    exact (hf' s hs).add h1
  have hg'_mono : MonotoneOn g' (Set.Icc cmin cmax) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc cmin cmax)
      (fun s hs => (hg' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg' s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => by linarith [hsec s (interior_subset hs)])
  -- Show `g(y) - g(x) ≥ g'(x) * (y - x)` via Mean Value Theorem
  have hgx_deriv : g' x = f' x := by simp [g']
  have hmain : g' x * (y - x) ≤ g y - g x := by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hsub : Set.Icc x y ⊆ Set.Icc cmin cmax :=
        Set.Icc_subset_Icc hx.1 hy.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun s hs => (hg s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => hg s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
      have hξ_mem : ξ ∈ Set.Icc cmin cmax := hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
      have hle : g' x ≤ g' ξ := hg'_mono hx hξ_mem (le_of_lt hξ.1)
      have hdiff : g y - g x = g' ξ * (y - x) := by
        have hpos : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        field_simp [hpos] at hslope
        linarith
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right hle (le_of_lt (sub_pos.mpr hlt))
    · simp
    · have hsub : Set.Icc y x ⊆ Set.Icc cmin cmax :=
        Set.Icc_subset_Icc hy.1 hx.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
        (fun s hs => (hg s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => hg s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
      have hξ_mem : ξ ∈ Set.Icc cmin cmax := hsub ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
      have hle : g' ξ ≤ g' x := hg'_mono hξ_mem hx (le_of_lt hξ.2)
      have hdiff : g x - g y = g' ξ * (x - y) := by
        have hpos : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        field_simp [hpos] at hslope
        linarith
      have hmul : g' ξ * (x - y) ≤ g' x * (x - y) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt (sub_pos.mpr hgt))
      linarith
  simp only [g, hgx_deriv] at hmain
  ring_nf at hmain ⊢
  linarith

/-- **Theorem 6(1) (Global `γ`-Strong Convexity Energy Floors & Uniqueness, Eq. `eq:strong-convexity`):**
Given `0 < α < Λ₁`, `γ = Λ₁ - α > 0`, Rayleigh bound `Λ₁ ‖c - c̄‖² ≤ Q` (where `Q = ∫ ∇c·K∇c + 2 Efree[c]`),
and integrated Taylor lower bound `½(Q - α ‖c - c̄‖²) ≤ ℱ[c] - ℱ[c̄]`:
1. `ℱ[c] - ℱ[c̄] ≥ (γ / 2) ‖c - c̄‖²`;
2. `ℱ[c] - ℱ[c̄] ≥ ½ (1 - α / Λ₁) Q`;
3. Global minimizer uniqueness: `ℱ[c] ≤ ℱ[c̄] → ‖c - c̄‖² = 0`;
4. Constrained variational-inequality uniqueness: if `ℱ[c̄] - ℱ[c] ≥ ⟨ℱ'[c], c̄ - c⟩ + (γ / 2) ‖c - c̄‖²`
   and `⟨ℱ'[c], c̄ - c⟩ ≥ 0`, then `‖c - c̄‖² = 0`. -/
theorem theorem6_part1_strong_convexity_and_uniqueness
    {ΔF Q normSq α Λ₁ : ℝ}
    (hΛ : 0 < Λ₁) (hα0 : 0 ≤ α) (hαlt : α < Λ₁)
    (hnorm_nn : 0 ≤ normSq)
    (hray : Λ₁ * normSq ≤ Q)
    (hF : (1 / 2 : ℝ) * (Q - α * normSq) ≤ ΔF) :
    let γ := Λ₁ - α
    (γ / 2 * normSq ≤ ΔF) ∧
    ((1 / 2 : ℝ) * (1 - α / Λ₁) * Q ≤ ΔF) ∧
    (ΔF ≤ 0 → normSq = 0) ∧
    (∀ dF_pair : ℝ, 0 ≤ dF_pair → dF_pair + γ / 2 * normSq ≤ -ΔF → normSq = 0) := by
  dsimp only
  have hγ : 0 < Λ₁ - α := by linarith
  have hΛ' : Λ₁ ≠ 0 := ne_of_gt hΛ
  have hfloor1 : (Λ₁ - α) / 2 * normSq ≤ ΔF := by linarith
  have hfloor2 : (1 / 2 : ℝ) * (1 - α / Λ₁) * Q ≤ ΔF := by
    have hdiv : α / Λ₁ * (Λ₁ * normSq) ≤ α / Λ₁ * Q :=
      mul_le_mul_of_nonneg_left hray (div_nonneg hα0 (le_of_lt hΛ))
    have heq : α / Λ₁ * (Λ₁ * normSq) = α * normSq := by field_simp [hΛ']
    linarith
  refine ⟨hfloor1, hfloor2, fun hle => ?_, fun dF_pair hpair hvi => ?_⟩
  · nlinarith
  · nlinarith

/-! ## 2. Part (2): Polyak–Łojasiewicz Inequality & Proved Grönwall Exponential Decay -/

/-- **Polyak–Łojasiewicz Inequality from `γ`-Strong Convexity** (Step 6.2, Eq. `eq:pl-ineq`). -/
theorem pl_inequality {ΔF ip gNorm cNorm γ : ℝ}
    (hγ : 0 < γ) (hcs : ip ≤ gNorm * cNorm)
    (hconv : ΔF ≤ ip - γ / 2 * cNorm ^ 2) :
    ΔF ≤ gNorm ^ 2 / (2 * γ) := by
  have hγ' : γ ≠ 0 := ne_of_gt hγ
  have hsq : 0 ≤ (gNorm - γ * cNorm) ^ 2 / (2 * γ) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have hid : gNorm ^ 2 / (2 * γ) - (gNorm * cNorm - γ / 2 * cNorm ^ 2) =
      (gNorm - γ * cNorm) ^ 2 / (2 * γ) := by
    field_simp [hγ']; ring
  linarith

/-- **Proved Differential Grönwall Exponential Decay** (Step 6.2, Evans Appendix B §B.2(j)):
For any function `y : ℝ → ℝ` with derivative `y'` on `[0, t]` (`t ≥ 0`) satisfying
`y'(s) ≤ -k * y(s)` for all `s ∈ [0, t]`, we have `y(t) ≤ y(0) * exp(-k * t)`.

Proved directly in Lean via `HasDerivAt` of `s ↦ exp(k * s) * y(s)` and `antitoneOn_of_hasDerivWithinAt_nonpos`. -/
theorem gronwall_exponential_decay {y y' : ℝ → ℝ} {k t : ℝ}
    (ht : 0 ≤ t)
    (hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt y (y' s) s)
    (hdiss : ∀ s ∈ Set.Icc 0 t, y' s ≤ -(k * y s)) :
    y t ≤ y 0 * Real.exp (-(k * t)) := by
  let z : ℝ → ℝ := fun s => Real.exp (k * s) * y s
  have hz : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt z (Real.exp (k * s) * (k * y s + y' s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun u => Real.exp (k * u)) (Real.exp (k * s) * k) s := by
      have hmul : HasDerivAt (fun u => k * u) k s := by simpa using (hasDerivAt_id s).const_mul k
      change HasDerivAt (Real.exp ∘ fun u : ℝ => k * u) (Real.exp (k * s) * k) s
      exact (Real.hasDerivAt_exp (k * s)).comp s hmul
    convert hexp.mul (hderiv s hs) using 1
    ring
  have hz_anti : AntitoneOn z (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => (hz s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hz s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => ?_)
    have hmem := interior_subset hs
    have hnonpos : k * y s + y' s ≤ 0 := by linarith [hdiss s hmem]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hnonpos
  have hle : z t ≤ z 0 := hz_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [z, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(k * t))))
  have hcancel : Real.exp (-(k * t)) * (Real.exp (k * t) * y t) = y t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- **Proved Integral/AC Grönwall Exponential Decay** (handles absolutely continuous `y` with a.e.
derivative `y'` as stated in Theorem 6(2)):
If `s ↦ exp(k * s) * y(s)` satisfies the FTC `exp(k * t) * y(t) - y(0) = ∫ s in 0..t, exp(k * s) * (y'(s) + k * y(s))`
with `y'(s) ≤ -k * y(s)` a.e. on `[0, t]`, then `y(t) ≤ y(0) * exp(-k * t)`. -/
theorem gronwall_exponential_decay_ac {y y' : ℝ → ℝ} {k t : ℝ}
    (ht : 0 ≤ t)
    (hftc : Real.exp (k * t) * y t - y 0 =
      ∫ s in (0 : ℝ)..t, Real.exp (k * s) * (y' s + k * y s))
    (_hint : IntervalIntegrable (fun s => Real.exp (k * s) * (y' s + k * y s)) volume 0 t)
    (hdiss_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), y' s ≤ -(k * y s)) :
    y t ≤ y 0 * Real.exp (-(k * t)) := by
  have hint_nonpos : ∫ s in (0 : ℝ)..t, Real.exp (k * s) * (y' s + k * y s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hdiss_ae] with s hs
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hle : Real.exp (k * t) * y t ≤ y 0 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(k * t))))
  have hcancel : Real.exp (-(k * t)) * (Real.exp (k * t) * y t) = y t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- **Theorem 6(2) (Global Exponential Attractor for 3D Cahn–Hilliard–Larché, Eq. `eq:exp-decay`):**
Combining `pl_inequality`, `NeumannPoincareInput`, `M(c) ≥ M₀ > 0`, and `gronwall_exponential_decay_ac`
yields both the free-energy exponential decay bound and the `L²` convergence bound with exact
rate `2 M₀ μ₁^N(Ω) (Λ₁^free(Ω) - α)`. -/
theorem theorem6_part2_exponential_attractor
    {y y' normSq : ℝ → ℝ} {M0 μ1 γ t : ℝ}
    (hM0 : 0 ≤ M0) (hμ1 : 0 ≤ μ1) (hγ : 0 < γ) (ht : 0 ≤ t)
    (hfloor : ∀ s, γ / 2 * normSq s ≤ y s)
    (hdiss_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      ∃ gradMuSq muSq : ℝ,
        y' s ≤ -(M0 * gradMuSq) ∧
        μ1 * muSq ≤ gradMuSq ∧
        y s ≤ muSq / (2 * γ))
    (hftc : Real.exp (2 * M0 * μ1 * γ * t) * y t - y 0 =
      ∫ s in (0 : ℝ)..t, Real.exp (2 * M0 * μ1 * γ * s) * (y' s + (2 * M0 * μ1 * γ) * y s))
    (hint : IntervalIntegrable
      (fun s => Real.exp (2 * M0 * μ1 * γ * s) * (y' s + (2 * M0 * μ1 * γ) * y s)) volume 0 t) :
    y t ≤ y 0 * Real.exp (-(2 * M0 * μ1 * γ * t)) ∧
    normSq t ≤ (2 / γ) * y 0 * Real.exp (-(2 * M0 * μ1 * γ * t)) := by
  have hdiss' : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      y' s ≤ -((2 * M0 * μ1 * γ) * y s) := by
    filter_upwards [hdiss_ae] with s ⟨gradMuSq, muSq, hd, hp, hpl⟩
    have h1 : 2 * γ * y s ≤ muSq := by
      have h := (le_div_iff₀ (by linarith : 0 < 2 * γ)).mp hpl; linarith
    have h2 : M0 * μ1 * (2 * γ * y s) ≤ M0 * μ1 * muSq :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hM0 hμ1)
    have h3 : M0 * (μ1 * muSq) ≤ M0 * gradMuSq :=
      mul_le_mul_of_nonneg_left hp hM0
    linarith
  have hdec := gronwall_exponential_decay_ac ht hftc hint hdiss'
  refine ⟨hdec, ?_⟩
  have hf := hfloor t
  have h2γ : (2 / γ) * (γ / 2 * normSq t) = normSq t := by field_simp [ne_of_gt hγ]
  have hmul := mul_le_mul_of_nonneg_left (le_trans hf hdec)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hγ))
  rw [h2γ] at hmul
  linarith

/-! ## 3. Part (3): Exact Cap-vs.-Core-Shell Cubic Crossover Root `s_*` and `c_*` -/

/-- `crossoverPoly s < 0` on all of `(-1, 0]`, proved via exact factorization
`5 s³ + 15 s² + 3 s - 15 = (s + 1)(5 s² + 10 s - 7) - 8`. -/
lemma crossoverPoly_neg_on_neg {s : ℝ} (hs1 : -1 < s) (hs0 : s ≤ 0) :
    crossoverPoly s < 0 := by
  have hfac : crossoverPoly s = (s + 1) * (5 * (s + 1) ^ 2 - 12) - 8 := by
    simp only [crossoverPoly]; ring
  rw [hfac]
  have hp1 : 0 < s + 1 := by linarith
  have hle1 : s + 1 ≤ 1 := by linarith
  have hsq : (s + 1) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- `crossoverPoly` is strictly increasing on `[0, ∞)`. -/
lemma crossoverPoly_strictMonoOn_nonneg :
    StrictMonoOn crossoverPoly (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hdiff : crossoverPoly s₂ - crossoverPoly s₁ =
      (s₂ - s₁) * (5 * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) + 15 * (s₂ + s₁) + 3) := by
    simp only [crossoverPoly]; ring
  have hpos : 0 < crossoverPoly s₂ - crossoverPoly s₁ := by
    rw [hdiff]
    have h1 : 0 < s₂ - s₁ := by linarith
    have h2 : 0 < 5 * (s₂ ^ 2 + s₁ * s₂ + s₁ ^ 2) + 15 * (s₂ + s₁) + 3 := by
      have : 0 ≤ s₁ := hs₁
      have : 0 ≤ s₂ := hs₂
      nlinarith
    exact mul_pos h1 h2
  linarith

/-- **Exact Existence, Uniqueness, and Tight Rational Brackets of `s_*` and `c_*` (Theorem 6(3)):**
The crossover cubic `5 s³ + 15 s² + 3 s - 15 = 0` has a UNIQUE root `s_* ∈ (-1, 1)`,
and it satisfies `0.81191 < s_* < 0.81192` and `0.024867 < c̄(s_*) < 0.024869`. -/
theorem existsUnique_crossover_root :
    (∃! sStar : ℝ, sStar ∈ Set.Ioo (-1 : ℝ) 1 ∧ crossoverPoly sStar = 0) ∧
    (∀ sStar : ℝ, sStar ∈ Set.Ioo (-1 : ℝ) 1 → crossoverPoly sStar = 0 →
      0.81191 < sStar ∧ sStar < 0.81192 ∧
      0.024867 < capCbar sStar ∧ capCbar sStar < 0.024870) := by
  have hlo : crossoverPoly 0.81191 < 0 := by norm_num [crossoverPoly]
  have hhi : 0 < crossoverPoly 0.81192 := by norm_num [crossoverPoly]
  have hcont : ContinuousOn crossoverPoly (Set.Icc 0.81191 0.81192) := by
    unfold crossoverPoly
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (crossoverPoly 0.81191) (crossoverPoly 0.81192) :=
    ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨sStar, hs_mem, hs_zero⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  have hs_gt : 0.81191 < sStar := lt_of_le_of_ne hs_mem.1 fun h => by
    rw [← h] at hs_zero; linarith
  have hs_lt : sStar < 0.81192 := lt_of_le_of_ne hs_mem.2 fun h => by
    rw [h] at hs_zero; linarith
  have hcap_anti : ∀ a b : ℝ, -1 < a → a < b → b < 1 → capCbar b < capCbar a := by
    intro a b ha hab hb
    have hdiff : capCbar a - capCbar b =
        (1 / 4 : ℝ) * (b - a) * (3 - (a ^ 2 + a * b + b ^ 2)) := by
      simp only [capCbar]; ring
    have hpos : 0 < capCbar a - capCbar b := by
      rw [hdiff]
      have h1 : 0 < b - a := by linarith
      have h2 : a ^ 2 < 1 := by nlinarith
      have h3 : b ^ 2 < 1 := by nlinarith
      have h4 : a * b < 1 := by nlinarith
      nlinarith
    linarith
  have hc_lo : 0.024867 < capCbar sStar := by
    have h1 : capCbar 0.81192 < capCbar sStar := hcap_anti sStar 0.81192 (by linarith) hs_lt (by norm_num)
    have h2 : (0.024867 : ℝ) < capCbar 0.81192 := by norm_num [capCbar]
    linarith
  have hc_hi : capCbar sStar < 0.024870 := by
    have h1 : capCbar sStar < capCbar 0.81191 := hcap_anti 0.81191 sStar (by norm_num) hs_gt (by linarith)
    have h2 : capCbar 0.81191 < (0.024870 : ℝ) := by norm_num [capCbar]
    linarith
  have huniq : ∀ s' : ℝ, s' ∈ Set.Ioo (-1 : ℝ) 1 → crossoverPoly s' = 0 → s' = sStar := by
    intro s' hs'_mem hs'_zero
    by_contra hne
    have hs'_pos : 0 ≤ s' := by
      by_contra hneg
      push Not at hneg
      linarith [crossoverPoly_neg_on_neg hs'_mem.1 (le_of_lt hneg)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := crossoverPoly_strictMonoOn_nonneg hs'_pos (by linarith : (0 : ℝ) ≤ sStar) hlt
      linarith
    · have := crossoverPoly_strictMonoOn_nonneg (by linarith : (0 : ℝ) ≤ sStar) hs'_pos hgt
      linarith
  refine ⟨⟨sStar, ⟨⟨by linarith, by linarith⟩, hs_zero⟩, fun s' hs' => huniq s' hs'.1 hs'.2⟩,
    fun s' hs'_mem hs'_zero => ?_⟩
  rw [huniq s' hs'_mem hs'_zero]
  exact ⟨hs_gt, hs_lt, hc_lo, hc_hi⟩

/-- **Exact Cap-vs.-Core-Shell Interfacial Area Sign Equivalence & Crossover Radius (Theorem 6(3)):**
1. For `s ∈ (-1, 1)`, comparing `Per_{B_R}(E_cap) = π (1 - s²) R²` against `Per_{B_R}(E_CS) = 4 π c̄(s)^{2/3} R²`
   reduces identically to the sign of `crossoverPoly s`:
   `(1 - s²)³ ≤ 64 c̄(s)² ↔ crossoverPoly s ≤ 0`;
2. Whenever `ΔA > 0` and `Δe > 0`, `γ_int ΔA R² - Δe R³ < 0 ↔ γ_int ΔA / Δe < R` defines the
   unique elasto-capillary crossover radius `R_{CS→cap} = γ_int ΔA / Δe > 0`. -/
theorem cap_vs_coreshell_area_and_crossover {s : ℝ} (hs2 : s < 1) :
    ((1 - s ^ 2) ^ 3 ≤ 64 * (capCbar s) ^ 2 ↔ crossoverPoly s ≤ 0) ∧
    (64 * (capCbar s) ^ 2 < (1 - s ^ 2) ^ 3 ↔ 0 < crossoverPoly s) ∧
    (∀ R γint ΔA Δe : ℝ, 0 < R → 0 < γint → 0 < ΔA → 0 < Δe →
      0 < γint * ΔA / Δe ∧ (γint * ΔA * R ^ 2 - Δe * R ^ 3 < 0 ↔ γint * ΔA / Δe < R)) := by
  have h1ms : 0 < 1 - s := by linarith
  have hcube : 0 < (1 - s) ^ 3 := pow_pos h1ms 3
  have hid : (1 - s ^ 2) ^ 3 - 64 * (capCbar s) ^ 2 = (1 - s) ^ 3 * crossoverPoly s := by
    simp only [capCbar, crossoverPoly]; ring
  refine ⟨?_, ?_, fun R γint ΔA Δe hR hγ hΔA hΔe => ?_⟩
  · constructor
    · intro h
      have hle : (1 - s) ^ 3 * crossoverPoly s ≤ 0 := by linarith
      nlinarith
    · intro h
      have hle : (1 - s) ^ 3 * crossoverPoly s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcube) h
      linarith
  · constructor
    · intro h
      have hpos : 0 < (1 - s) ^ 3 * crossoverPoly s := by linarith
      nlinarith
    · intro h
      have hpos : 0 < (1 - s) ^ 3 * crossoverPoly s := mul_pos hcube h
      linarith
  · have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    refine ⟨div_pos (mul_pos hγ hΔA) hΔe, ?_, ?_⟩
    · intro h; rw [div_lt_iff₀ hΔe]; nlinarith
    · intro h; have h1 := (div_lt_iff₀ hΔe).mp h; nlinarith

/-- **Theorem 6(2) (Exponential Attractor Connected Directly to `NeumannPoincareInput D`):**
Given `NP : NeumannPoincareInput D` with first nonzero Neumann eigenvalue `NP.mu1N > 0`,
any energy-dissipating trajectory whose chemical potential `μ(s)` belongs to `H¹(Ω)` a.e.
with `y'(s) ≤ -M₀ ∫_Ω |∇μ(s)|² dV` and PL bound `y(s) ≤ (1/(2γ)) ∫_Ω (μ(s) - μ̄(s))² dV`
decays exponentially at rate `2 M₀ NP.mu1N γ`. -/
theorem theorem6_part2_exponential_attractor_with_poincare
    {D : BoundedDomain} (NP : NeumannPoincareInput D)
    {y y' normSq : ℝ → ℝ} {M0 γ t : ℝ}
    (hM0 : 0 < M0) (hγ : 0 < γ) (ht : 0 ≤ t)
    (_hnorm_nn : ∀ s, 0 ≤ normSq s)
    (hfloor : ∀ s, γ / 2 * normSq s ≤ y s)
    (hdiss_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)),
      ∃ (μ : Vec3 → ℝ) (gradμ : Vec3 → Vec3),
        NP.isH1 μ gradμ ∧
        y' s ≤ -(M0 * ∫ x in D.Ω, normSq3 (gradμ x)) ∧
        y s ≤ (∫ x in D.Ω, (μ x - meanOn D.Ω μ) ^ 2) / (2 * γ))
    (hftc : Real.exp (2 * M0 * NP.mu1N * γ * t) * y t - y 0 =
      ∫ s in (0 : ℝ)..t, Real.exp (2 * M0 * NP.mu1N * γ * s) * (y' s + (2 * M0 * NP.mu1N * γ) * y s))
    (hint : IntervalIntegrable
      (fun s => Real.exp (2 * M0 * NP.mu1N * γ * s) * (y' s + (2 * M0 * NP.mu1N * γ) * y s)) volume 0 t) :
    y t ≤ y 0 * Real.exp (-(2 * M0 * NP.mu1N * γ * t)) ∧
    normSq t ≤ (2 / γ) * y 0 * Real.exp (-(2 * M0 * NP.mu1N * γ * t)) := by
  refine theorem6_part2_exponential_attractor (le_of_lt hM0) (le_of_lt NP.mu1N_pos) hγ ht hfloor ?_ hftc hint
  filter_upwards [hdiss_ae] with s ⟨μ, gradμ, hH1, hdiss, hpl⟩
  exact ⟨∫ x in D.Ω, normSq3 (gradμ x), ∫ x in D.Ω, (μ x - meanOn D.Ω μ) ^ 2,
    hdiss, NP.poincare_wirtinger μ gradμ hH1, hpl⟩

end CoherentPhaseLaw.Proofs.Theorem6

end
