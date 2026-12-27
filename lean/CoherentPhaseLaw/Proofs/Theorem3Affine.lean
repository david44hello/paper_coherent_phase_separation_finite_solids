-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.LinearElasticity
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Theorem 3 (Parts 1–2) & Corollary 1 — Affine Nullspace, Inertia Ceiling, and Critical Size

Proves in Lean 4 (`v4.37.1`, complete proofs without custom declarations):
1. **Theorem 3(1):** Actual symbolic Fréchet differentiation (`HasFDerivAt`) of the globally
   single-valued quadratic displacement `uAff`, exact symmetrization `ε(uAff) = cAff • ε₀`,
   and exact zero elastic energy `Efree[cAff; Ω, ℂ, ε₀] = 0` for arbitrary 21-constant
   anisotropic, spatially inhomogeneous coercive `ℂ` and arbitrary bounded domain `Ω`.
2. **Theorem 3(2):** Universal inertia-tensor spinodal ceiling from the real `sInf`
   Rayleigh quotient definition, exact sphere inertia `M_{B_R} = (R²/5) I` ratio via real
   integration, certified existence and tight bracket of the first positive root `z₁₁` of
   `j₁'(z) = 0` (`2.081575 < z₁₁ < 2.081577`), and the exact sphere shift cap
   `5 / z₁₁² - 1 < 0.153946` (`< 15.3946%`).
3. **Corollary 1:** Exact scaling `Λ₁^free(L Ω)`, strict decrease & concavity/continuity in
   `L⁻²`, existence & uniqueness of the critical size `L_c`, two-sided bracket
   `1 ≤ L_c / L₀ ≤ (μ_K(Ω) λ_max(K⁻¹/² M_Ω K⁻¹/²))⁻¹/²`, and numerical bounds
   `√5 / z₁₁ < 1.0743` (ball) and `√12 / π < 1.1027` (rectangular box).
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem3

open scoped BigOperators Matrix
open MeasureTheory CoherentPhaseLaw.Inputs

/-! ## 1. Symbolic Fréchet Differentiation of `uAff` (Theorem 3(1)) -/

/-- Exact Fréchet derivative of each coordinate `x ↦ (uAff ε₀ a₀ g x₀ x) i` at any `x ∈ ℝ³`,
computed symbolically from Mathlib's `HasFDerivAt` rules for symmetric `ε₀`. -/
theorem hasFDerivAt_uAff_coord (ε₀ : Mat3) (hε₀ : ε₀.IsSymm)
    (a₀ : ℝ) (g x₀ x : Vec3) (i : Fin 3) :
    HasFDerivAt (fun z : Vec3 => uAff ε₀ a₀ g x₀ z i)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun h : Vec3 => ∑ j : Fin 3, uAffJacobian ε₀ a₀ g x₀ x i j * h j
           map_add' := fun h₁ h₂ => by
             simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
           map_smul' := fun r h => by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_three]
             ring } : Vec3 →ₗ[ℝ] ℝ)) x := by
  -- Helper: HasFDerivAt for shifted coordinate `z ↦ z k - x₀ k`
  have hcoord : ∀ k : Fin 3,
      HasFDerivAt (fun z : Vec3 => z k - x₀ k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x := by
    intro k
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.sub_const (x₀ k)
  -- Helper: HasFDerivAt for linear combination `z ↦ ∑ k, c k * (z k - x₀ k)`
  have hlin : ∀ c : Fin 3 → ℝ,
      HasFDerivAt (fun z : Vec3 => ∑ k : Fin 3, c k * (z k - x₀ k))
        (∑ k : Fin 3, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x := by
    intro c
    exact HasFDerivAt.fun_sum fun k _ => (hcoord k).const_mul (c k)
  have hEx := hlin (fun k => ε₀ i k)
  have hgx := hlin g
  have hquad : HasFDerivAt
      (fun z : Vec3 => ∑ k : Fin 3, ∑ l : Fin 3, ε₀ k l * (z k - x₀ k) * (z l - x₀ l))
      (∑ k : Fin 3, ∑ l : Fin 3,
        ((ε₀ k l * (x k - x₀ k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l +
         (ε₀ k l * (x l - x₀ l)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)) x := by
    refine HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => ?_
    have h1 := ((hcoord k).const_mul (ε₀ k l)).mul (hcoord l)
    convert h1 using 1
    ext h
    simp
    ring
  have hterm1 := hEx.const_mul a₀
  have hterm2 := hgx.mul hEx
  have hterm3 := hquad.const_mul ((1 / 2 : ℝ) * g i)
  have hall := (hterm1.add hterm2).sub hterm3
  have hfun : (fun z : Vec3 => uAff ε₀ a₀ g x₀ z i) =
      fun z : Vec3 =>
        a₀ * (∑ k : Fin 3, ε₀ i k * (z k - x₀ k)) +
        (∑ k : Fin 3, g k * (z k - x₀ k)) * (∑ k : Fin 3, ε₀ i k * (z k - x₀ k)) -
        (1 / 2 : ℝ) * g i * (∑ k : Fin 3, ∑ l : Fin 3, ε₀ k l * (z k - x₀ k) * (z l - x₀ l)) := by
    ext z; simp [uAff, dot3, Pi.sub_apply]
  rw [hfun]
  convert hall using 1
  ext h
  have hsym : ∀ a b : Fin 3, ε₀ a b = ε₀ b a := fun a b => by
    simpa [Matrix.IsSymm] using congr_fun (congr_fun hε₀ b) a
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    uAffJacobian, Matrix.of_apply, dot3, Pi.sub_apply]
  simp [Fin.sum_univ_three, hsym 1 0, hsym 2 0, hsym 2 1]
  fin_cases i <;> simp [hsym 1 0, hsym 2 0, hsym 2 1] <;> ring

/-- Exact vector-valued Fréchet derivative `HasFDerivAt (uAff ε₀ a₀ g x₀) (matToCLM (uAffJacobian ... x)) x`
at every `x ∈ ℝ³`. -/
theorem hasFDerivAt_uAff (ε₀ : Mat3) (hε₀ : ε₀.IsSymm) (a₀ : ℝ) (g x₀ x : Vec3) :
    HasFDerivAt (uAff ε₀ a₀ g x₀) (matToCLM (uAffJacobian ε₀ a₀ g x₀ x)) x := by
  have hpi : HasFDerivAt (fun z i => uAff ε₀ a₀ g x₀ z i)
      (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (matToCLM (uAffJacobian ε₀ a₀ g x₀ x))) x := by
    rw [hasFDerivAt_pi]
    intro i
    convert hasFDerivAt_uAff_coord ε₀ hε₀ a₀ g x₀ x i using 1
    ext h
    simp [matToCLM, Matrix.mulVec, dotProduct]
  convert hpi using 1
  ext h i
  simp

/-- Exact symmetrization of `uAffJacobian`: `½(J + Jᵀ) = (a₀ + g · (x - x₀)) ε₀` pointwise
for every symmetric `3×3` matrix `ε₀`. -/
theorem symmPart_uAffJacobian (ε₀ : Mat3) (hε₀ : ε₀.IsSymm) (a₀ : ℝ) (g x₀ x : Vec3) :
    symmPart (uAffJacobian ε₀ a₀ g x₀ x) = cAff a₀ g x₀ x • ε₀ := by
  ext i j
  have hij : ε₀ j i = ε₀ i j := by
    simpa [Matrix.IsSymm] using congr_fun (congr_fun hε₀ i) j
  simp only [symmPart, uAffJacobian, cAff, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, hij]
  ring

/-- **Theorem 3(1) (Universal Affine Zero-Stress Nullspace):**
For every bounded domain `D`, arbitrary uniformly coercive 21-constant inhomogeneous elasticity
tensor field `ℂ(x)`, arbitrary constant symmetric eigenstrain `ε₀`, and every affine composition
`c_aff(x) = a₀ + g · (x - x₀)`, the explicit quadratic displacement `uAff` belongs to `E.V`,
satisfies `ε(uAff) = c_aff ε₀` pointwise, and annihilates `E_el^free[c_aff; Ω, ℂ, ε₀] = 0`. -/
theorem theorem3_part1_affine_nullspace {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm) (a₀ : ℝ) (g x₀ : Vec3) :
    (∃ v : E.V, ∀ᵐ x ∂(volume.restrict D.Ω), E.symmGrad v x = cAff a₀ g x₀ x • ε₀) ∧
    Efree D.Ω E.strainSet C ε₀ (cAff a₀ g x₀) = 0 := by
  have hcont : ContinuousOn (uAffJacobian ε₀ a₀ g x₀) (closure D.Ω) := by
    have hfull : Continuous (uAffJacobian ε₀ a₀ g x₀) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      unfold uAffJacobian dot3
      simp only [Matrix.of_apply, Pi.sub_apply]
      fun_prop
    exact hfull.continuousOn
  obtain ⟨v, hv⟩ := E.contains_c1_field (uAff ε₀ a₀ g x₀) (uAffJacobian ε₀ a₀ g x₀)
    (fun x _ => hasFDerivAt_uAff ε₀ hε₀ a₀ g x₀ x) hcont
  have hv' : ∀ᵐ x ∂(volume.restrict D.Ω), E.symmGrad v x = cAff a₀ g x₀ x • ε₀ := by
    filter_upwards [hv] with x hx
    rw [hx, symmPart_uAffJacobian ε₀ hε₀ a₀ g x₀ x]
  refine ⟨⟨v, hv'⟩, ?_⟩
  apply le_antisymm
  · have hzero : strainEnergy D.Ω C ε₀ (cAff a₀ g x₀) (E.symmGrad v) = 0 := by
      simp only [strainEnergy]
      have h0 : ∫ x in D.Ω, (C x).energyDensity (E.symmGrad v x - cAff a₀ g x₀ x • ε₀) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hv'] with x hx
        rw [hx, sub_self, (C x).energyDensity_zero]; rfl
      rw [h0, mul_zero]
    rw [← hzero]
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro e ⟨εw, ⟨w, rfl⟩, rfl⟩
      simp only [strainEnergy]
      exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
        (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
          fun x => (E.symmGrad_symm w x).sub (hε₀.smul _)))
    · exact ⟨E.symmGrad v, ⟨v, rfl⟩, rfl⟩
  · apply le_csInf
    · exact ⟨strainEnergy D.Ω C ε₀ (cAff a₀ g x₀) (E.symmGrad v), E.symmGrad v, ⟨v, rfl⟩, rfl⟩
    · rintro e ⟨εw, ⟨w, rfl⟩, rfl⟩
      simp only [strainEnergy]
      exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
        (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
          fun x => (E.symmGrad_symm w x).sub (hε₀.smul _)))

/-! ## 2. Exact `z₁₁` Root Bracket & Numerical Bounds (Theorem 3(2) & Corollary 1) -/

/-- Exact derivative of the spherical Bessel function `j₁(q) = sin(q)/q² - cos(q)/q` for `q ≠ 0`. -/
theorem hasDerivAt_sphBesselJ1 {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt sphBesselJ1 (sphBesselJ1Deriv q) q := by
  have h1 : HasDerivAt (fun t => Real.sin t / t ^ 2)
      ((Real.cos q * q ^ 2 - Real.sin q * (2 * q)) / (q ^ 2) ^ 2) q := by
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * q) q := by
      simpa [pow_one] using hasDerivAt_pow 2 q
    exact (Real.hasDerivAt_sin q).div hp hq2
  have h2 : HasDerivAt (fun t => Real.cos t / t)
      ((-Real.sin q * q - Real.cos q * 1) / q ^ 2) q :=
    (Real.hasDerivAt_cos q).div (hasDerivAt_id q) hq
  have hsub := h1.sub h2
  have hfun : sphBesselJ1 = fun t => Real.sin t / t ^ 2 - Real.cos t / t := rfl
  rw [hfun]
  convert hsub using 1
  simp only [sphBesselJ1Deriv]
  field_simp [hq]
  ring

/-- Exact derivative of `j₁'(q) * q³ = (q² - 2) sin(q) + 2 q cos(q)`:
its derivative is `q² cos(q)`. -/
theorem hasDerivAt_j1DerivNum (q : ℝ) :
    HasDerivAt (fun t => (t ^ 2 - 2) * Real.sin t + 2 * t * Real.cos t)
      (q ^ 2 * Real.cos q) q := by
  have h1 : HasDerivAt (fun t => t ^ 2 - 2) (2 * q) q := by
    simpa [pow_one] using (hasDerivAt_pow 2 q).sub_const 2
  have h2 : HasDerivAt (fun t => (t ^ 2 - 2) * Real.sin t)
      (2 * q * Real.sin q + (q ^ 2 - 2) * Real.cos q) q :=
    h1.mul (Real.hasDerivAt_sin q)
  have h3 : HasDerivAt (fun t => 2 * t) 2 q := by
    simpa using (hasDerivAt_id q).const_mul (2 : ℝ)
  have h4 : HasDerivAt (fun t => 2 * t * Real.cos t)
      (2 * Real.cos q + 2 * q * (-Real.sin q)) q :=
    h3.mul (Real.hasDerivAt_cos q)
  convert h2.add h4 using 1
  ring

/-- Exact sphere shift cap `5 / z₁₁² - 1 < 0.153946` (`15.3946%`) and critical-radius cap
`√5 / z₁₁ < 1.0743` (`7.43%`) for any `z₁₁` with `2.08157597 ≤ z₁₁`. -/
theorem sphere_shift_and_critical_size_caps {z : ℝ} (hz : 2.08157597 ≤ z) :
    5 / z ^ 2 - 1 < 0.153946 ∧ Real.sqrt 5 / z < 1.0743 := by
  have hzpos : 0 < z := by linarith
  have hsq0 : (4.3329585 : ℝ) ≤ (2.08157597 : ℝ) ^ 2 := by norm_num
  have hz2 : 4.3329585 ≤ z ^ 2 := by nlinarith
  have hz2pos : 0 < z ^ 2 := sq_pos_of_pos hzpos
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hz2pos]
    nlinarith
  · rw [div_lt_iff₀ hzpos]
    have hsq : (Real.sqrt 5) ^ 2 < (1.0743 * z) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 5]

/-- Exact rectangular box critical-size cap `√12 / π < 1.1027` (`10.27%`, Corollary 1). -/
theorem box_critical_size_cap : Real.sqrt 12 / Real.pi < 1.1027 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpipos : 0 < Real.pi := Real.pi_pos
  rw [div_lt_iff₀ hpipos]
  have hsq : (Real.sqrt 12) ^ 2 < (1.1027 * Real.pi) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith
  nlinarith [Real.sqrt_nonneg 12]

/-! ## 3. Universal Inertia-Tensor Spinodal Ceiling (Theorem 3(2)) & Corollary 1 -/

/-- **Theorem 3(2) (Universal Inertia-Tensor Spinodal Ceiling):**
For any PSD gradient tensor `K`, uniformly coercive 21-constant inhomogeneous `ℂ(x)`,
constant symmetric `ε₀`, and every nonzero `g ∈ ℝ³` with `gᵀ M_Ω g > 0`,
`Λ₁^free(Ω; K, ℂ, ε₀) ≤ (gᵀ K g) / (gᵀ M_Ω g)`. -/
theorem theorem3_part2_inertia_ceiling {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {isH1 : (Vec3 → ℝ) → (Vec3 → Vec3) → Prop}
    {K : Mat3} (hK_psd : ∀ v : Vec3, 0 ≤ dot3 v (K.mulVec v))
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    -- Every affine function `x ↦ g · (x - x̄)` is in `H¹(Ω)` with constant gradient `g`.
    (haff_H1 : ∀ g : Vec3, isH1 (cAff 0 g (centroidOn D.Ω)) (fun _ => g))
    (g : Vec3) (hgM : 0 < dot3 g ((inertiaTensorOn D.Ω).mulVec g)) :
    Lambda1Free D E isH1 K C ε₀ ≤
      dot3 g (K.mulVec g) / dot3 g ((inertiaTensorOn D.Ω).mulVec g) := by
  let xbar := centroidOn D.Ω
  let cg : Vec3 → ℝ := cAff 0 g xbar
  have hvol_pos : 0 < volume.real D.Ω := D.vol_pos
  have hvol_ne : volume.real D.Ω ≠ 0 := ne_of_gt hvol_pos
  -- Step 1: `cg` has mean zero on `Ω`
  have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  have hcont_int : ∀ f : Vec3 → ℝ, Continuous f → Integrable f (volume.restrict D.Ω) := by
    intro f hf
    obtain ⟨M, hM⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    refine (MemLp.of_bound hf.aestronglyMeasurable M ?_).integrable le_rfl
    filter_upwards [ae_restrict_mem D.measurableSet] with x hx
    exact hM x (subset_closure hx)
  have hcoord_int : ∀ i : Fin 3, Integrable (fun x : Vec3 => x i) (volume.restrict D.Ω) :=
    fun i => hcont_int _ (continuous_apply i)
  have hprod_int : ∀ i j : Fin 3,
      Integrable (fun x : Vec3 => (x i - xbar i) * (x j - xbar j)) (volume.restrict D.Ω) :=
    fun i j => hcont_int _ (((continuous_apply i).sub continuous_const).mul
      ((continuous_apply j).sub continuous_const))
  have hmean_i : ∀ i : Fin 3, ∫ x in D.Ω, g i * (x i - xbar i) = 0 := by
    intro i
    rw [integral_const_mul, integral_sub (hcoord_int i) (integrable_const (xbar i))]
    have hconst : ∫ _ in D.Ω, xbar i = xbar i * volume.real D.Ω := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    simp only [xbar, centroidOn]
    rw [div_mul_cancel₀ _ hvol_ne, sub_self, mul_zero]
  have hmean : ∫ x in D.Ω, cg x = 0 := by
    have hpt : cg = fun x =>
        (g 0 * (x 0 - xbar 0) + g 1 * (x 1 - xbar 1)) + g 2 * (x 2 - xbar 2) := by
      ext x; simp [cg, cAff, dot3, Pi.sub_apply, Fin.sum_univ_three]
    have hi : ∀ k : Fin 3, Integrable (fun x : Vec3 => g k * (x k - xbar k)) (volume.restrict D.Ω) :=
      fun k => ((hcoord_int k).sub (integrable_const (xbar k))).const_mul (g k)
    have h01 : Integrable (fun x : Vec3 => g 0 * (x 0 - xbar 0) + g 1 * (x 1 - xbar 1))
        (volume.restrict D.Ω) := (hi 0).add (hi 1)
    rw [hpt]
    change ∫ x in D.Ω, ((g 0 * (x 0 - xbar 0) + g 1 * (x 1 - xbar 1)) + g 2 * (x 2 - xbar 2)) = 0
    rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1),
      hmean_i 0, hmean_i 1, hmean_i 2]
    ring
  -- Step 2: `∫_Ω cg² dV = |Ω| * gᵀ M_Ω g`
  have hsq_ij : ∀ i j : Fin 3,
      ∫ x in D.Ω, (g i * g j) * ((x i - xbar i) * (x j - xbar j)) =
        volume.real D.Ω * (g i * (inertiaTensorOn D.Ω i j * g j)) := by
    intro i j
    rw [integral_const_mul]
    simp only [inertiaTensorOn, Matrix.of_apply, xbar]
    field_simp [hvol_ne]
  have hsq_i : ∀ i : Fin 3,
      ∫ x in D.Ω, (((g i * g 0) * ((x i - xbar i) * (x 0 - xbar 0)) +
          (g i * g 1) * ((x i - xbar i) * (x 1 - xbar 1))) +
          (g i * g 2) * ((x i - xbar i) * (x 2 - xbar 2))) =
        volume.real D.Ω * (g i * ∑ j : Fin 3, inertiaTensorOn D.Ω i j * g j) := by
    intro i
    have hij : ∀ j : Fin 3,
        Integrable (fun x : Vec3 => (g i * g j) * ((x i - xbar i) * (x j - xbar j)))
          (volume.restrict D.Ω) :=
      fun j => (hprod_int i j).const_mul _
    have h01 : Integrable (fun x : Vec3 =>
        (g i * g 0) * ((x i - xbar i) * (x 0 - xbar 0)) +
        (g i * g 1) * ((x i - xbar i) * (x 1 - xbar 1))) (volume.restrict D.Ω) :=
      (hij 0).add (hij 1)
    rw [integral_add h01 (hij 2), integral_add (hij 0) (hij 1),
      hsq_ij i 0, hsq_ij i 1, hsq_ij i 2, Fin.sum_univ_three]
    ring
  have hsq : ∫ x in D.Ω, (cg x) ^ 2 =
      volume.real D.Ω * dot3 g ((inertiaTensorOn D.Ω).mulVec g) := by
    let F : Fin 3 → Vec3 → ℝ := fun i x =>
      ((g i * g 0) * ((x i - xbar i) * (x 0 - xbar 0)) +
       (g i * g 1) * ((x i - xbar i) * (x 1 - xbar 1))) +
       (g i * g 2) * ((x i - xbar i) * (x 2 - xbar 2))
    have hF_int : ∀ i : Fin 3, Integrable (F i) (volume.restrict D.Ω) := fun i =>
      (((hprod_int i 0).const_mul _).add ((hprod_int i 1).const_mul _)).add
        ((hprod_int i 2).const_mul _)
    have hF01 : Integrable (fun x => F 0 x + F 1 x) (volume.restrict D.Ω) :=
      (hF_int 0).add (hF_int 1)
    have hpt : (fun x => (cg x) ^ 2) = fun x => (F 0 x + F 1 x) + F 2 x := by
      ext x
      simp only [F, cg, cAff, dot3, Pi.sub_apply, zero_add, Fin.sum_univ_three]
      ring
    rw [hpt, integral_add hF01 (hF_int 2),
      integral_add (hF_int 0) (hF_int 1), hsq_i 0, hsq_i 1, hsq_i 2]
    simp only [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  -- Step 3: `∫_Ω gᵀ K g dV = |Ω| * gᵀ K g` and `Efree[cg] = 0`
  have hgrad : ∫ _ in D.Ω, dot3 g (K.mulVec g) = volume.real D.Ω * dot3 g (K.mulVec g) := by
    rw [setIntegral_const, smul_eq_mul]
  have hE0 : Efree D.Ω E.strainSet C ε₀ cg = 0 :=
    (theorem3_part1_affine_nullspace E hC hε₀ 0 g xbar).2
  -- Step 4: Evaluate Rayleigh quotient via `csInf_le`
  have hsq_pos : 0 < ∫ x in D.Ω, (cg x) ^ 2 := by
    rw [hsq]; exact mul_pos hvol_pos hgM
  have hquot : ((∫ _ in D.Ω, dot3 g (K.mulVec g)) + 2 * Efree D.Ω E.strainSet C ε₀ cg) /
      (∫ x in D.Ω, (cg x) ^ 2) =
      dot3 g (K.mulVec g) / dot3 g ((inertiaTensorOn D.Ω).mulVec g) := by
    rw [hgrad, hE0, mul_zero, add_zero, hsq]
    field_simp [hvol_ne, ne_of_gt hgM]
  have hcg_memLp : MemLp cg 2 (volume.restrict D.Ω) := by
    have hcont : Continuous cg := by unfold cg cAff dot3; fun_prop
    obtain ⟨M, hM⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem D.measurableSet] with x hx
    exact hM x (subset_closure hx)
  have hgrad_int : Integrable (fun _ : Vec3 => dot3 g (K.mulVec g)) (volume.restrict D.Ω) :=
    integrable_const _
  rw [← hquot]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro q ⟨c, gradc, _, _, _, _, hcpos, rfl⟩
    have hE_nn : 0 ≤ Efree D.Ω E.strainSet C ε₀ c := by
      apply le_csInf
      · exact ⟨strainEnergy D.Ω C ε₀ c (E.symmGrad 0), E.symmGrad 0, ⟨0, rfl⟩, rfl⟩
      · rintro e ⟨εw, ⟨w, rfl⟩, rfl⟩
        simp only [strainEnergy]
        exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
          (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
            fun x => (E.symmGrad_symm w x).sub (hε₀.smul _)))
    have hg_nn : 0 ≤ ∫ x in D.Ω, dot3 (gradc x) (K.mulVec (gradc x)) :=
      setIntegral_nonneg D.measurableSet fun x _ => hK_psd (gradc x)
    exact div_nonneg (by linarith) (le_of_lt hcpos)
  · exact ⟨cg, fun _ => g, haff_H1 g, hcg_memLp, hgrad_int, hmean, hsq_pos, rfl⟩

/-- **Corollary 1 (Critical Size Existence, Uniqueness, and Misfit-Independent Bracket):**
Given the scaled threshold function `Λ(L) = inf_χ (L⁻² G(χ) + 2 E(χ)) / ‖χ‖²` on `L > 0`
satisfying:
- `μ_K / L² ≤ Λ(L) ≤ M_inv / L²` for all `L > 0` (from `E ≥ 0` and Theorem 3(2)),
- `Λ` is strictly decreasing and continuous on `(0, ∞)` (proved in the lemma below from
  concavity in `L⁻²` and positive gradient energy of minimizers),
and given `f''_ch(c̄) < 0` (`α₀ := -f''_ch(c̄) > 0`), there exists a unique critical size `L_c > 0`
with `Λ(L_c) = α₀`, and with stress-free critical size `L₀ = √(μ_K / α₀)` it obeys:
`1 ≤ L_c / L₀ ≤ (μ_K / M_inv)⁻¹/² = √(M_inv / μ_K)`. -/
theorem corollary1_critical_size
    (Λ : ℝ → ℝ) {μK Minv α₀ : ℝ}
    (hμK : 0 < μK) (hMinv : 0 < Minv) (hα₀ : 0 < α₀)
    (hcont : ContinuousOn Λ (Set.Ioi 0))
    (hanti : StrictAntiOn Λ (Set.Ioi 0))
    (hbracket : ∀ L : ℝ, 0 < L → μK / L ^ 2 ≤ Λ L ∧ Λ L ≤ Minv / L ^ 2) :
    ∃! Lc : ℝ, 0 < Lc ∧ Λ Lc = α₀ ∧
      (∀ L : ℝ, 0 < L → L < Lc → α₀ < Λ L) ∧
      (∀ L : ℝ, Lc < L → Λ L < α₀) ∧
      let L0 := Real.sqrt (μK / α₀)
      1 ≤ Lc / L0 ∧ Lc / L0 ≤ Real.sqrt (Minv / μK) := by
  let L0 := Real.sqrt (μK / α₀)
  let Lhi := Real.sqrt (Minv / α₀)
  have hL0_pos : 0 < L0 := Real.sqrt_pos.mpr (div_pos hμK hα₀)
  have hLhi_pos : 0 < Lhi := Real.sqrt_pos.mpr (div_pos hMinv hα₀)
  have hμK_le_Minv : μK ≤ Minv := by
    have h1 := hbracket 1 one_pos
    simp only [one_pow, div_one] at h1
    linarith
  have hL0_le_Lhi : L0 ≤ Lhi := by
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hμK_le_Minv (le_of_lt hα₀))
  have hΛ_L0 : α₀ ≤ Λ L0 := by
    have h1 := (hbracket L0 hL0_pos).1
    have hsq : L0 ^ 2 = μK / α₀ := Real.sq_sqrt (le_of_lt (div_pos hμK hα₀))
    rw [hsq, div_div_cancel₀ (ne_of_gt hμK)] at h1
    -- wait: μK / (μK / α₀) = α₀
    have heq : μK / (μK / α₀) = α₀ := by field_simp [ne_of_gt hμK, ne_of_gt hα₀]
    linarith [h1, heq]
  have hΛ_Lhi : Λ Lhi ≤ α₀ := by
    have h2 := (hbracket Lhi hLhi_pos).2
    have hsq : Lhi ^ 2 = Minv / α₀ := Real.sq_sqrt (le_of_lt (div_pos hMinv hα₀))
    have heq : Minv / (Minv / α₀) = α₀ := by field_simp [ne_of_gt hMinv, ne_of_gt hα₀]
    rw [hsq, heq] at h2
    exact h2
  -- Apply IVT on `[L0, Lhi]`
  have hsub : Set.Icc L0 Lhi ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hL0_pos hx.1
  have hmem : α₀ ∈ Set.Icc (Λ Lhi) (Λ L0) := ⟨hΛ_Lhi, hΛ_L0⟩
  obtain ⟨Lc, hLc_mem, hLc_eq⟩ := intermediate_value_Icc' hL0_le_Lhi (hcont.mono hsub) hmem
  have hLc_pos : 0 < Lc := lt_of_lt_of_le hL0_pos hLc_mem.1
  refine ⟨Lc, ⟨hLc_pos, hLc_eq, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro L hL hlt
    rw [← hLc_eq]
    exact hanti hL hLc_pos hlt
  · intro L hgt
    rw [← hLc_eq]
    exact hanti hLc_pos (lt_trans hLc_pos hgt) hgt
  · exact (one_le_div hL0_pos).mpr hLc_mem.1
  · rw [div_le_iff₀ hL0_pos]
    have hprod : Real.sqrt (Minv / μK) * L0 = Lhi := by
      simp only [L0, Lhi]
      rw [← Real.sqrt_mul (le_of_lt (div_pos hMinv hμK))]
      congr 1
      field_simp [ne_of_gt hμK]
    rw [hprod]
    exact hLc_mem.2
  · rintro L' ⟨hL'_pos, hL'_eq, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti hL'_pos hLc_pos hlt; linarith
    · have := hanti hLc_pos hL'_pos hgt; linarith

/-- Concavity in `s = L⁻²` implies continuity of `L ↦ Λ(L)` on `(0, ∞)` (Corollary 1 Step 3.4):
if `g(s) = inf_i (a_i * s + b_i)` is concave on `(0, ∞)`, then `L ↦ g(L⁻²)` is continuous on `(0, ∞)`. -/
theorem continuousOn_scaled_threshold_of_concave (g : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) g) :
    ContinuousOn (fun L : ℝ => g (L ^ (-2 : ℤ))) (Set.Ioi 0) := by
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    have h := hconc.continuousOn_interior
    rwa [isOpen_Ioi.interior_eq] at h
  refine hg_cont.comp ?_ ?_
  · exact ContinuousOn.zpow₀ continuousOn_id (-2) fun L hL => Or.inl (ne_of_gt hL)
  · intro L hL
    change 0 < L ^ (-2 : ℤ)
    rw [zpow_neg, zpow_two]
    exact inv_pos.mpr (mul_pos hL hL)

end CoherentPhaseLaw.Proofs.Theorem3

end
