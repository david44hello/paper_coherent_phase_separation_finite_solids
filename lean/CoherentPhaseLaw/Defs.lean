-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Core Definitions and Classical Published-Input Interfaces
All mathematical definitions and typed classical PDE/functional-analysis interfaces
shared across the statements of Theorems 1 to 6 and Corollary 1 (version 1).
-/

@[expose] public section

namespace CoherentPhaseLaw

open scoped BigOperators Matrix
open MeasureTheory

/-! ## 1. 3D Vectors and 3x3 Matrices -/
abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
def dot3 (u v : Vec3) : ℝ := ∑ i : Fin 3, u i * v i
def normSq3 (v : Vec3) : ℝ := dot3 v v
def frobInner (A B : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
def frobNormSq (A : Mat3) : ℝ := frobInner A A
def matTrace (A : Mat3) : ℝ := ∑ i : Fin 3, A i i
noncomputable def symmPart (J : Mat3) : Mat3 := (1 / 2 : ℝ) • (J + Jᵀ)
noncomputable def devPart (E : Mat3) : Mat3 := E - (matTrace E / 3) • (1 : Mat3)
noncomputable def volPart (E : Mat3) : ℝ := matTrace E / 3
noncomputable def matToCLM (M : Mat3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)
def outer3 (u v : Vec3) : Mat3 := Matrix.of fun i j => u i * v j

/-! ## 2. Fourth-Order Elasticity Tensors and Constitutive Models -/
/-- Self-adjoint linear operator on `Mat3` preserving symmetric matrices, used through its restriction to symmetric strains. -/
structure ElastTensor where
  apply : Mat3 →ₗ[ℝ] Mat3
  symm : ∀ E₁ E₂ : Mat3, frobInner (apply E₁) E₂ = frobInner E₁ (apply E₂)
  maps_symm : ∀ E : Mat3, E.IsSymm → (apply E).IsSymm
def ElastTensor.energyDensity (C : ElastTensor) (E : Mat3) : ℝ :=
  frobInner E (C.apply E)
def ElastTensor.pairing (C : ElastTensor) (E₁ E₂ : Mat3) : ℝ :=
  frobInner E₁ (C.apply E₂)
def LoewnerLe (C₁ C₂ : ElastTensor) : Prop :=
  ∀ E : Mat3, E.IsSymm → C₁.energyDensity E ≤ C₂.energyDensity E
noncomputable def lameMu (Y ν : ℝ) : ℝ := Y / (2 * (1 + ν))
noncomputable def lameLam (Y ν : ℝ) : ℝ := Y * ν / ((1 + ν) * (1 - 2 * ν))
noncomputable def bulkModulus (Y ν : ℝ) : ℝ := Y / (3 * (1 - 2 * ν))
noncomputable def youngFromKMu (K μ : ℝ) : ℝ := 9 * K * μ / (3 * K + μ)
noncomputable def poissonFromKMu (K μ : ℝ) : ℝ := (3 * K - 2 * μ) / (2 * (3 * K + μ))
noncomputable def bcModulus (Y ν η : ℝ) : ℝ := η ^ 2 * Y / (1 - ν)
noncomputable def isoCompliance (Y ν : ℝ) (τ : Mat3) : Mat3 :=
  ((1 + ν) / Y) • τ - ((ν / Y) * matTrace τ) • (1 : Mat3)
noncomputable def isoLinearMap (lam mu : ℝ) : Mat3 →ₗ[ℝ] Mat3 where
  toFun E := (2 * mu) • E + (lam * matTrace E) • (1 : Mat3)
  map_add' E₁ E₂ := by
    ext i j
    change (2 * mu) * (E₁ i j + E₂ i j) + lam * (∑ k : Fin 3, (E₁ k k + E₂ k k)) * (1 : Mat3) i j =
      ((2 * mu) * E₁ i j + lam * (∑ k : Fin 3, E₁ k k) * (1 : Mat3) i j) +
      ((2 * mu) * E₂ i j + lam * (∑ k : Fin 3, E₂ k k) * (1 : Mat3) i j)
    rw [Finset.sum_add_distrib]; ring
  map_smul' r E := by
    ext i j
    change (2 * mu) * (r * E i j) + lam * (∑ k : Fin 3, r * E k k) * (1 : Mat3) i j =
      r * ((2 * mu) * E i j + lam * (∑ k : Fin 3, E k k) * (1 : Mat3) i j)
    rw [← Finset.mul_sum]; ring
noncomputable def elastIsoLame (lam mu : ℝ) : ElastTensor where
  apply := isoLinearMap lam mu
  symm E₁ E₂ := by
    simp only [isoLinearMap, LinearMap.coe_mk, AddHom.coe_mk, frobInner, matTrace,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three]
    norm_num
    ring
  maps_symm E hE := by
    ext i j
    simp only [isoLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hij : E j i = E i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE i) j
    rw [hij]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h; simp [h, h']
noncomputable def elastIso (Y ν : ℝ) : ElastTensor :=
  elastIsoLame (lameLam Y ν) (lameMu Y ν)
noncomputable def elastIsoKMu (K μ : ℝ) : ElastTensor :=
  elastIsoLame (K - (2 / 3 : ℝ) * μ) μ
noncomputable def cubicLinearMap (C11 C12 C44 : ℝ) : Mat3 →ₗ[ℝ] Mat3 where
  toFun E := Matrix.of fun i j =>
    if i = j then C11 * E i i + C12 * (matTrace E - E i i)
    else 2 * C44 * E i j
  map_add' E₁ E₂ := by
    ext i j
    change (if i = j then C11 * (E₁ i i + E₂ i i) + C12 * ((∑ k : Fin 3, (E₁ k k + E₂ k k)) - (E₁ i i + E₂ i i))
            else 2 * C44 * (E₁ i j + E₂ i j)) =
      (if i = j then C11 * E₁ i i + C12 * ((∑ k : Fin 3, E₁ k k) - E₁ i i) else 2 * C44 * E₁ i j) +
      (if i = j then C11 * E₂ i i + C12 * ((∑ k : Fin 3, E₂ k k) - E₂ i i) else 2 * C44 * E₂ i j)
    split_ifs
    · rw [Finset.sum_add_distrib]; ring
    · ring
  map_smul' r E := by
    ext i j
    change (if i = j then C11 * (r * E i i) + C12 * ((∑ k : Fin 3, r * E k k) - r * E i i)
            else 2 * C44 * (r * E i j)) =
      r * (if i = j then C11 * E i i + C12 * ((∑ k : Fin 3, E k k) - E i i) else 2 * C44 * E i j)
    split_ifs
    · rw [← Finset.mul_sum]; ring
    · ring
noncomputable def elastCubic (C11 C12 C44 : ℝ) : ElastTensor where
  apply := cubicLinearMap C11 C12 C44
  symm E₁ E₂ := by
    simp only [cubicLinearMap, LinearMap.coe_mk, AddHom.coe_mk, frobInner, matTrace,
      Matrix.of_apply, Fin.sum_univ_three]
    norm_num
    ring
  maps_symm E hE := by
    ext i j
    simp only [cubicLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply,
      Matrix.of_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      have hij : E j i = E i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE i) j
      simp [h, h', hij]
noncomputable def cahnY100 (C11 C12 : ℝ) : ℝ :=
  (C11 - C12) * (C11 + 2 * C12) / C11
noncomputable def cahnY111 (C11 C12 C44 : ℝ) : ℝ :=
  6 * C44 * (C11 + 2 * C12) / (C11 + 2 * C12 + 4 * C44)

/-! ## 4. Variational Coherent Elastic Energy, Bitter–Crum Energy, and Affine Displacement -/
noncomputable abbrev L2Dom (Ω : Set Vec3) := Lp ℝ 2 (volume.restrict Ω)
noncomputable def meanOn (Ω : Set Vec3) (c : Vec3 → ℝ) : ℝ :=
  (∫ x in Ω, c x) / volume.real Ω
noncomputable def centroidOn (Ω : Set Vec3) : Vec3 :=
  fun i => (∫ x in Ω, x i) / volume.real Ω
noncomputable def inertiaTensorOn (Ω : Set Vec3) : Mat3 :=
  let xbar := centroidOn Ω
  Matrix.of fun i j =>
    (∫ x in Ω, (x i - xbar i) * (x j - xbar j)) / volume.real Ω
noncomputable def strainEnergy (Ω : Set Vec3) (C : Vec3 → ElastTensor)
    (ε₀ : Mat3) (c : Vec3 → ℝ) (εv : Vec3 → Mat3) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, (C x).energyDensity (εv x - c x • ε₀)
noncomputable def Efree (Ω : Set Vec3) (V_strains : Set (Vec3 → Mat3))
    (C : Vec3 → ElastTensor) (ε₀ : Mat3) (c : Vec3 → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ εv ∈ V_strains, e = strainEnergy Ω C ε₀ c εv }
noncomputable def EBCBounded (Ω : Set Vec3) (Y ν η : ℝ) (c : Vec3 → ℝ) : ℝ :=
  bcModulus Y ν η * ∫ x in Ω, (c x - meanOn Ω c) ^ 2
noncomputable def EBCUnbounded (Ω : Set Vec3) (Y ν η : ℝ) (c : Vec3 → ℝ) : ℝ :=
  bcModulus Y ν η * ∫ x in Ω, (c x) ^ 2
def cAff (a₀ : ℝ) (g x₀ x : Vec3) : ℝ := a₀ + dot3 g (x - x₀)
noncomputable def uAff (ε₀ : Mat3) (a₀ : ℝ) (g x₀ x : Vec3) : Vec3 :=
  let y := x - x₀
  fun i =>
    a₀ * (∑ k : Fin 3, ε₀ i k * y k) +
    (dot3 g y) * (∑ k : Fin 3, ε₀ i k * y k) -
    (1 / 2 : ℝ) * g i * (∑ k : Fin 3, ∑ l : Fin 3, ε₀ k l * y k * y l)
def uAffJacobian (ε₀ : Mat3) (a₀ : ℝ) (g x₀ x : Vec3) : Mat3 :=
  let y := x - x₀
  Matrix.of fun i j =>
    a₀ * ε₀ i j + g j * (∑ k : Fin 3, ε₀ i k * y k) +
    (dot3 g y) * ε₀ i j - g i * (∑ k : Fin 3, ε₀ j k * y k)

/-! ## 5. Spectral Relaxation Eigenvalues and Cosserat Möbius Map -/
def lamDenom (p ν : ℝ) : ℝ := p ^ 2 + p + 1 + (2 * p + 1) * ν
noncomputable def lamUnified (p ν : ℝ) : ℝ :=
  p * (p - 1) * (1 - ν) / (2 * lamDenom p ν)
noncomputable def lamInt (ℓ : ℕ) (ν : ℝ) : ℝ := lamUnified (ℓ : ℝ) ν
noncomputable def lamExt (ℓ : ℕ) (ν : ℝ) : ℝ := lamUnified (-(ℓ : ℝ) - 1) ν
noncomputable def lamHalf (ν : ℝ) : ℝ := (1 - ν) / 2
noncomputable def cosseratRho (p : ℝ) : ℝ := (2 * p + 1) / (2 * p ^ 2 + 4 * p + 3)
noncomputable def cosseratMobius (ν ρ : ℝ) : ℝ :=
  ((1 - ν) / 2) * ((1 - 3 * ρ) / (1 - (1 - 2 * ν) * ρ))

/-! ## 6. Spherical and Modified Spherical Bessel Functions -/
noncomputable def sphBesselJ1 (q : ℝ) : ℝ :=
  Real.sin q / q ^ 2 - Real.cos q / q
noncomputable def sphBesselJ2 (q : ℝ) : ℝ :=
  (3 / q ^ 3 - 1 / q) * Real.sin q - (3 / q ^ 2) * Real.cos q
noncomputable def sphBesselJ1Deriv (q : ℝ) : ℝ :=
  ((q ^ 2 - 2) * Real.sin q + 2 * q * Real.cos q) / q ^ 3
noncomputable def modSphBesselI1 (s : ℝ) : ℝ :=
  Real.cosh s / s - Real.sinh s / s ^ 2
noncomputable def modSphBesselI2 (s : ℝ) : ℝ :=
  (3 / s ^ 3 + 1 / s) * Real.sinh s - (3 / s ^ 2) * Real.cosh s
noncomputable def modSphBesselI1Deriv (s : ℝ) : ℝ :=
  ((s ^ 2 + 2) * Real.sinh s - 2 * s * Real.cosh s) / s ^ 3
noncomputable def sphereResolventNeg (s : ℝ) : ℝ :=
  (1 / s ^ 2) * (1 - 5 * modSphBesselI2 s / (s ^ 2 * modSphBesselI1Deriv s))
noncomputable def sphereResolventPos (q : ℝ) : ℝ :=
  (1 / q ^ 2) * (5 * sphBesselJ2 q / (q ^ 2 * sphBesselJ1Deriv q) - 1)

/-! ## 7. Spherical-Cap Profiles, Legendre Polynomials, Janus Series, and Crossover Cubic -/
noncomputable def capCbar (s : ℝ) : ℝ := (1 - s) ^ 2 * (2 + s) / 4
noncomputable def capM1 (s : ℝ) : ℝ := 3 * (1 - s ^ 2) ^ 2 / 16
noncomputable def capPhi (s : ℝ) : ℝ :=
  (19 + 74 * s ^ 2 - 45 * s ^ 4) / (16 * (4 - s ^ 2))
noncomputable def legendreP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) • (Polynomial.X * legendreP (n + 1)) -
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) • legendreP n
noncomputable def janusOddIntegral (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) /
    ((2 : ℝ) ^ (2 * m + 1) * (Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))
noncomputable def janusWeight (m : ℕ) : ℝ :=
  3 * (4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 5) / (2 * (m : ℝ) + 4) ^ 2 *
    (janusOddIntegral m) ^ 2
def crossoverPoly (s : ℝ) : ℝ := 5 * s ^ 3 + 15 * s ^ 2 + 3 * s - 15

/-! ## 8. Classical Published-Input Interfaces (`Inputs`) -/

namespace Inputs
/-- A bounded open subset `Ω ⊂ ℝ³` of positive finite Lebesgue measure. -/
structure BoundedDomain where
  Ω : Set Vec3
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  vol_pos : 0 < volume.real Ω
  vol_ne_top : volume Ω ≠ ⊤
lemma BoundedDomain.measurableSet (D : BoundedDomain) : MeasurableSet D.Ω :=
  D.isOpen.measurableSet
/-- Abstract Hilbert-space interface for the displacement quotient `H¹(Ω; ℝ³)/ℛ` equipped with
Nitsche's (1981) / Oleinik–Shamaev–Yosifian's (1992) second Korn inequality, inclusion of `C¹` fields,
and Meyers–Serrin (1964) `C¹(Ω)`-density. -/
structure ElasticSobolevSetup (D : BoundedDomain) where
  V : Type*
  [instNormedAddCommGroup : NormedAddCommGroup V]
  [instInnerProductSpace : InnerProductSpace ℝ V]
  [instCompleteSpace : CompleteSpace V]
  symmGrad : V →ₗ[ℝ] (Vec3 → Mat3)
  symmGrad_symm : ∀ (v : V) (x : Vec3), (symmGrad v x).IsSymm
  symmGrad_aestronglyMeasurable : ∀ (v : V) (i j : Fin 3),
    AEStronglyMeasurable (fun x => symmGrad v x i j) (volume.restrict D.Ω)
  symmGrad_sq_integrable : ∀ v : V,
    Integrable (fun x => frobNormSq (symmGrad v x)) (volume.restrict D.Ω)
  symmGrad_bdd : ∃ M : ℝ, 0 < M ∧ ∀ v : V, ∫ x in D.Ω, frobNormSq (symmGrad v x) ≤ M * ‖v‖ ^ 2
  korn_second : ∃ cK : ℝ, 0 < cK ∧ ∀ v : V, cK * ‖v‖ ^ 2 ≤ ∫ x in D.Ω, frobNormSq (symmGrad v x)
  contains_c1_field : ∀ (u : Vec3 → Vec3) (J : Vec3 → Mat3),
    (∀ x ∈ D.Ω, HasFDerivAt u (matToCLM (J x)) x) →
    ContinuousOn J (closure D.Ω) →
    ∃ v : V, ∀ᵐ x ∂(volume.restrict D.Ω), symmGrad v x = symmPart (J x)
  dense_c1_fields : ∀ (v : V) (ε : ℝ), 0 < ε →
    ∃ (u : Vec3 → Vec3) (J : Vec3 → Mat3),
      (∀ x ∈ D.Ω, HasFDerivAt u (matToCLM (J x)) x) ∧
      ContinuousOn J D.Ω ∧
      (∀ i j : Fin 3, AEStronglyMeasurable (fun x => J x i j) (volume.restrict D.Ω)) ∧
      Integrable (fun x => frobNormSq (symmPart (J x))) (volume.restrict D.Ω) ∧
      ∫ x in D.Ω, frobNormSq (symmGrad v x - symmPart (J x)) < ε
attribute [instance] ElasticSobolevSetup.instNormedAddCommGroup
  ElasticSobolevSetup.instInnerProductSpace ElasticSobolevSetup.instCompleteSpace
def ElasticSobolevSetup.strainSet {D : BoundedDomain} (E : ElasticSobolevSetup D) :
    Set (Vec3 → Mat3) :=
  Set.range E.symmGrad
/-- Coordinate basis vector `e_i ∈ Vec3`. -/
def basis3 (i : Fin 3) : Vec3 := Pi.single i (1 : ℝ)
/-- Coordinate partial derivative `∂_i f(x) = Df(x)(e_i)` on `Vec3 = Fin 3 → ℝ`. -/
noncomputable def partialD (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (basis3 i)
/-- Scalar Laplacian `Δf(x) = ∑_i ∂_i ∂_i f(x)`. -/
noncomputable def lapl3 (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, partialD i (partialD i f) x
/-- Smooth (`C^∞`) compactly supported test functions `C_c^∞(D.Ω)`. -/
def IsCcInf (D : BoundedDomain) (φ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D.Ω
/-- 10-component Euclidean `H²`-jet space `(φ, ∇φ, ∇²φ)` with exact Hilbert Frobenius weights. -/
abbrev Jet10 := EuclideanSpace ℝ (Fin 10)
/-- The 10-component `H²`-jet of `φ`: `(φ, ∂₀φ, ∂₁φ, ∂₂φ, ∂₀₀φ, ∂₁₁φ, ∂₂₂φ, √2 ∂₀₁φ, √2 ∂₀₂φ, √2 ∂₁₂φ)`. -/
noncomputable def jet10Of (φ : Vec3 → ℝ) (x : Vec3) : Jet10 :=
  (WithLp.equiv 2 (Fin 10 → ℝ)).symm
    ![φ x,
      partialD 0 φ x, partialD 1 φ x, partialD 2 φ x,
      partialD 0 (partialD 0 φ) x, partialD 1 (partialD 1 φ) x, partialD 2 (partialD 2 φ) x,
      Real.sqrt 2 * partialD 0 (partialD 1 φ) x,
      Real.sqrt 2 * partialD 0 (partialD 2 φ) x,
      Real.sqrt 2 * partialD 1 (partialD 2 φ) x]
/-- Extract the symmetric `3×3` Hessian matrix from components `4..9` of a `Jet10` vector. -/
noncomputable def jet10ToHess (w : Jet10) : Mat3 :=
  let s := (Real.sqrt 2)⁻¹
  Matrix.of ![![w 4, s * w 7, s * w 8],
              ![s * w 7, w 5, s * w 9],
              ![s * w 8, s * w 9, w 6]]
/-- Extract the Laplacian trace `w 4 + w 5 + w 6` from a `Jet10` vector. -/
noncomputable def jet10ToLaplCLM : Jet10 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w 4 + w 5 + w 6
      map_add' := fun u v => by simp; ring
      map_smul' := fun r v => by simp; ring }
/-- The set of `H²`-jets of `C_c^∞(D.Ω)` test functions inside `L²(D.Ω; ℝ¹⁰)`. -/
def ccInfJetSet (D : BoundedDomain) : Set (Lp Jet10 2 (volume.restrict D.Ω)) :=
  { f | ∃ φ : Vec3 → ℝ, IsCcInf D φ ∧ (f : Vec3 → Jet10) =ᵐ[volume.restrict D.Ω] jet10Of φ }
/-- Concrete clamped Sobolev Hilbert space `H₀²(D.Ω)`: the closure of the `H²`-jets of
`C_c^∞(D.Ω)` inside `L²(D.Ω; ℝ¹⁰)`. -/
noncomputable abbrev H02Space (D : BoundedDomain) :=
  (Submodule.span ℝ (ccInfJetSet D)).topologicalClosure
/-- Pointwise symmetric Hessian matrix extracted from `ψ ∈ H₀²(D.Ω)`. -/
noncomputable def hessH02 (D : BoundedDomain) (ψ : H02Space D) (x : Vec3) : Mat3 :=
  jet10ToHess ((ψ.1 : Vec3 → Jet10) x)
/-- Continuous linear Laplacian `Δ : H₀²(D.Ω) →L[ℝ] L²(D.Ω)`. -/
noncomputable def laplH02 (D : BoundedDomain) : H02Space D →L[ℝ] L2Dom D.Ω :=
  (jet10ToLaplCLM.compLpL 2 (volume.restrict D.Ω)).comp (Submodule.subtypeL (H02Space D))
/-- The harmonic Bergman subspace `ℋ(D.Ω) = { h ∈ L²(D.Ω) : ∀ φ ∈ C_c^∞(D.Ω), ∫_Ω h Δφ = 0 }`. -/
def harmonicBergman (D : BoundedDomain) : Submodule ℝ (L2Dom D.Ω) where
  carrier := { h | ∀ φ : Vec3 → ℝ, IsCcInf D φ →
    ∫ x in D.Ω, (h : Vec3 → ℝ) x * lapl3 φ x = 0 }
  add_mem' := by
    rintro h₁ h₂ hh₁ hh₂ φ hφ
    have hcont : Continuous (lapl3 φ) := by
      have hc : ∀ i : Fin 3, Continuous (partialD i (partialD i φ)) := fun i =>
        let h1 : ContDiff ℝ (⊤ : ℕ∞) (partialD i φ) :=
          (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp
            (hφ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
        ((ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp
          (h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
      have hpt : lapl3 φ = fun x =>
          (partialD 0 (partialD 0 φ) x + partialD 1 (partialD 1 φ) x) +
            partialD 2 (partialD 2 φ) x := by
        ext x; simp [lapl3, Fin.sum_univ_three]
      rw [hpt]; exact ((hc 0).add (hc 1)).add (hc 2)
    have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    obtain ⟨M, hM⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    have hlap : MemLp (lapl3 φ) 2 (volume.restrict D.Ω) := by
      refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact hM x (subset_closure hx)
    have hi1 : Integrable (fun x => (h₁ : Vec3 → ℝ) x * lapl3 φ x) (volume.restrict D.Ω) :=
      (Lp.memLp h₁).integrable_mul hlap
    have hi2 : Integrable (fun x => (h₂ : Vec3 → ℝ) x * lapl3 φ x) (volume.restrict D.Ω) :=
      (Lp.memLp h₂).integrable_mul hlap
    have hae : (fun x => ((h₁ + h₂ : L2Dom D.Ω) : Vec3 → ℝ) x * lapl3 φ x) =ᵐ[volume.restrict D.Ω]
        fun x => (h₁ : Vec3 → ℝ) x * lapl3 φ x + (h₂ : Vec3 → ℝ) x * lapl3 φ x := by
      filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
      rw [hx, Pi.add_apply, add_mul]
    rw [integral_congr_ae hae, integral_add hi1 hi2, hh₁ φ hφ, hh₂ φ hφ, add_zero]
  zero_mem' := by
    intro φ _
    have hae : (fun x => ((0 : L2Dom D.Ω) : Vec3 → ℝ) x * lapl3 φ x) =ᵐ[volume.restrict D.Ω]
        fun _ => 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D.Ω)] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  smul_mem' := by
    rintro r h hh φ hφ
    have hae : (fun x => ((r • h : L2Dom D.Ω) : Vec3 → ℝ) x * lapl3 φ x) =ᵐ[volume.restrict D.Ω]
        fun x => r * ((h : Vec3 → ℝ) x * lapl3 φ x) := by
      filter_upwards [Lp.coeFn_smul r h] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul, hh φ hφ, mul_zero]
/-- The 4-dimensional subspace of affine compositions `x ↦ a₀ + g · x` inside `L²(D.Ω)`. -/
def affineSubspace (D : BoundedDomain) : Submodule ℝ (L2Dom D.Ω) where
  carrier := { f | ∃ (a₀ : ℝ) (g : Vec3),
    (f : Vec3 → ℝ) =ᵐ[volume.restrict D.Ω] cAff a₀ g 0 }
  add_mem' := by
    rintro f₁ f₂ ⟨a₁, g₁, h₁⟩ ⟨a₂, g₂, h₂⟩
    refine ⟨a₁ + a₂, g₁ + g₂, ?_⟩
    filter_upwards [Lp.coeFn_add f₁ f₂, h₁, h₂] with x hadd hf₁ hf₂
    simp only [hadd, Pi.add_apply, hf₁, hf₂, cAff, dot3, Pi.sub_apply, Pi.zero_apply, sub_zero,
      Fin.sum_univ_three]
    ring
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D.Ω)] with x hx
    simpa [cAff, dot3] using hx
  smul_mem' := by
    rintro r f ⟨a₀, g, hf⟩
    refine ⟨r * a₀, r • g, ?_⟩
    filter_upwards [Lp.coeFn_smul r f, hf] with x hsm hfx
    simp only [hsm, Pi.smul_apply, smul_eq_mul, hfx, cAff, dot3, Pi.sub_apply, Pi.zero_apply,
      sub_zero, Fin.sum_univ_three]
    ring

end Inputs

/-! ## 3. Canonical 3D Geometries -/
def ball3 (R : ℝ) : Set Vec3 := { x | normSq3 x < R ^ 2 }
def halfSpace3 : Set Vec3 := { x | 0 < x 2 }
def extBall3 (R : ℝ) : Set Vec3 := { x | R ^ 2 < normSq3 x }
def sphCap3 (R s : ℝ) : Set Vec3 := { x | x ∈ ball3 R ∧ s * R < x 2 }
noncomputable def coreShell3 (R cbar : ℝ) : Set Vec3 :=
  ball3 (cbar ^ ((1 : ℝ) / 3) * R)
def rectBox3 (a : Vec3) : Set Vec3 := { x | ∀ i : Fin 3, 0 < x i ∧ x i < a i }
def thinPlate3 (ω : Set (ℝ × ℝ)) (h : ℝ) : Set Vec3 :=
  { x | (x 0, x 1) ∈ ω ∧ -(h / 2) < x 2 ∧ x 2 < h / 2 }

namespace Inputs

/-- Interface supplying an admissible strain `u_w : E.V` with prescribed trace `f`, an exact
squared-norm balance `∫ |ε(u_w)|² + E_hess_ext = ‖f‖²` with `E_hess_ext ≥ 0`, and the
connected-complement zero-remainder rigidity implication into `H02Space D` (Goel v1 §3 Step 1.5, combining
Stein 1970 Plancherel `L²`-isometry with Adams–Fournier 2003 / Grisvard 1985 `H₀²` zero-extension).
Its Newtonian-potential realization and exterior integral are external. -/
structure NewtonianZeroExtInput (D : BoundedDomain) (E : ElasticSobolevSetup D) where
  newtonian_potential : ∀ (f : L2Dom D.Ω),
    ∃ (u_w : E.V) (E_hess_ext : ℝ),
      0 ≤ E_hess_ext ∧
      (∀ᵐ x ∂(volume.restrict D.Ω), matTrace (E.symmGrad u_w x) = (f : Vec3 → ℝ) x) ∧
      (∫ x in D.Ω, frobNormSq (E.symmGrad u_w x)) + E_hess_ext = ‖f‖ ^ 2 ∧
      (IsConnected (closure D.Ω)ᶜ → E_hess_ext = 0 →
        ∃ w : H02Space D, laplH02 D w = f)
/-- Weyl's (1940) / Evans's (2010) harmonic mean-value integral identity on `B_R`:
every `h ∈ harmonicBergman D` integrates against any radial `L²` function as `h̄ · ∫ c`. -/
structure WeylMeanValueInput (R : ℝ) (D : BoundedDomain) where
  eq_ball : D.Ω = ball3 R
  radial_mean_value : ∀ (c : L2Dom D.Ω) (g : ℝ → ℝ),
    (∀ᵐ x ∂(volume.restrict D.Ω), c x = g (normSq3 x)) →
    ∀ h ∈ harmonicBergman D,
      ∫ x in D.Ω, (c : Vec3 → ℝ) x * (h : Vec3 → ℝ) x =
        meanOn D.Ω (h : Vec3 → ℝ) * ∫ x in D.Ω, (c : Vec3 → ℝ) x
/-- Lieb & Loss (2001), Theorem 1.14 (Bathtub Principle) for measurable functions with null level sets. -/
structure BathtubPrincipleInput (D : BoundedDomain) where
  bathtub_max : ∀ (a : Vec3 → ℝ),
    Measurable a →
    Integrable a (volume.restrict D.Ω) →
    (∀ t : ℝ, volume (D.Ω ∩ { x | a x = t }) = 0) →
    ∀ cbar : ℝ, 0 < cbar → cbar < 1 →
    ∃ tStar : ℝ,
      let EStar := D.Ω ∩ { x | tStar < a x }
      MeasurableSet EStar ∧
      volume.real EStar = cbar * volume.real D.Ω ∧
      ∀ E : Set Vec3, MeasurableSet E → E ⊆ D.Ω →
        volume.real E = cbar * volume.real D.Ω →
        ∫ x in E, a x ≤ ∫ x in EStar, a x
/-- A supplied relative isoperimetric lower bound in `B_R` with hemisphere attainment at one half
(after Bokowski & Sperner 1979 / Ros 2005 / Maggi 2012), for a supplied perimeter functional and
finite-perimeter predicate on measurable sets. -/
structure BokowskiSpernerInput (R : ℝ) where
  hR : 0 < R
  perim : Set Vec3 → ℝ
  isFinitePerim : Set Vec3 → Prop
  isFinitePerim_measurable : ∀ E : Set Vec3, isFinitePerim E → MeasurableSet E
  psiIso : ℝ → ℝ
  psiIso_bounds : ∀ cbar : ℝ, 0 < cbar → cbar < 1 → 0 < psiIso cbar ∧ psiIso cbar ≤ 1
  psiIso_half : psiIso (1 / 2) = 1
  isoperimetric_lb : ∀ (E : Set Vec3) (cbar : ℝ),
    isFinitePerim E → E ⊆ ball3 R → 0 < cbar → cbar < 1 →
    volume.real E = cbar * volume.real (ball3 R) →
    Real.pi * R ^ 2 * psiIso cbar ≤ perim E
  janus_finitePerim : isFinitePerim (sphCap3 R 0)
  janus_perim : perim (sphCap3 R 0) = Real.pi * R ^ 2
  janus_vol : volume.real (sphCap3 R 0) = (1 / 2 : ℝ) * volume.real (ball3 R)
/-- Khachaturyan (1983), Ch. 7, §7.2 finite-domain upper bound with a supplied acoustic-kernel constant `Bmax`. -/
structure KhachaturyanFourierInput (D : BoundedDomain) (E : ElasticSobolevSetup D)
    (C : ElastTensor) (ε₀ : Mat3) (Bmax : ℝ) where
  hBmax : 0 ≤ Bmax
  upper_bound : ∀ f : Vec3 → ℝ, MemLp f 2 (volume.restrict D.Ω) →
    Efree D.Ω E.strainSet (fun _ => C) ε₀ f ≤ Bmax * ∫ x in D.Ω, (f x) ^ 2
/-- Evans (2010), Ch. 5, §5.8.1, Theorem 1 (Neumann Poincaré–Wirtinger inequality with supplied constant `mu1N`
and square-integrable `H¹` witness class). -/
structure NeumannPoincareInput (D : BoundedDomain) where
  mu1N : ℝ
  mu1N_pos : 0 < mu1N
  isH1 : (Vec3 → ℝ) → (Vec3 → Vec3) → Prop
  isH1_memLp : ∀ (μ : Vec3 → ℝ) (gradμ : Vec3 → Vec3), isH1 μ gradμ →
    MemLp μ 2 (volume.restrict D.Ω) ∧
    Integrable (fun x => normSq3 (gradμ x)) (volume.restrict D.Ω)
  poincare_wirtinger : ∀ (μ : Vec3 → ℝ) (gradμ : Vec3 → Vec3),
    isH1 μ gradμ →
    mu1N * ∫ x in D.Ω, (μ x - meanOn D.Ω μ) ^ 2 ≤ ∫ x in D.Ω, normSq3 (gradμ x)

end Inputs
def UniformlyCoerciveOn (Ω : Set Vec3) (C : Vec3 → ElastTensor) (c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ c₀ ≤ C₀ ∧
    (∀ E₁ E₂ : Mat3, AEStronglyMeasurable (fun x => (C x).pairing E₁ E₂) (volume.restrict Ω)) ∧
    ∀ᵐ x ∂(volume.restrict Ω), ∀ E : Mat3, E.IsSymm →
      c₀ * frobNormSq E ≤ (C x).energyDensity E ∧ (C x).energyDensity E ≤ C₀ * frobNormSq E
noncomputable def Lambda1Free (D : Inputs.BoundedDomain) (E : Inputs.ElasticSobolevSetup D)
    (isH1 : (Vec3 → ℝ) → (Vec3 → Vec3) → Prop)
    (K : Mat3) (C : Vec3 → ElastTensor) (ε₀ : Mat3) : ℝ :=
  sInf { q : ℝ | ∃ (c : Vec3 → ℝ) (gradc : Vec3 → Vec3),
    isH1 c gradc ∧
    MemLp c 2 (volume.restrict D.Ω) ∧
    Integrable (fun x => dot3 (gradc x) (K.mulVec (gradc x))) (volume.restrict D.Ω) ∧
    (∫ x in D.Ω, c x) = 0 ∧
    0 < ∫ x in D.Ω, (c x) ^ 2 ∧
    q = ((∫ x in D.Ω, dot3 (gradc x) (K.mulVec (gradc x))) +
          2 * Efree D.Ω E.strainSet C ε₀ c) /
        (∫ x in D.Ω, (c x) ^ 2) }

end CoherentPhaseLaw

end
