-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compared Statements for Theorem 1 (1)–(2) (Version 1)

Self-contained challenge file stating the three compared declarations of Theorem 1 (1)–(2)
(`theorem1_part1`, `theorem1_part2`, `theorem1_part2_bulk_ebc`) together with every
definition and typed interface they use, importing Mathlib only.
All 31 theorems mapped in `CLAIM_MAP.tsv` are proved in the `CoherentPhaseLaw` library.
-/

@[expose] public section

namespace CoherentPhaseLaw

open scoped BigOperators Matrix Topology
open Filter MeasureTheory

/-! ## 1. 3D Vectors and 3x3 Matrices -/
abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
def dot3 (u v : Vec3) : ℝ := ∑ i : Fin 3, u i * v i
def frobInner (A B : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
def frobNormSq (A : Mat3) : ℝ := frobInner A A
def matTrace (A : Mat3) : ℝ := ∑ i : Fin 3, A i i
noncomputable def symmPart (J : Mat3) : Mat3 := (1 / 2 : ℝ) • (J + Jᵀ)
noncomputable def matToCLM (M : Mat3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

/-! ## 2. Fourth-Order Elasticity Tensors and Isotropic Constitutive Model -/
/-- Self-adjoint linear operator on `Mat3` preserving symmetric matrices, used through its restriction to symmetric strains. -/
structure ElastTensor where
  apply : Mat3 →ₗ[ℝ] Mat3
  symm : ∀ E₁ E₂ : Mat3, frobInner (apply E₁) E₂ = frobInner E₁ (apply E₂)
  maps_symm : ∀ E : Mat3, E.IsSymm → (apply E).IsSymm
def ElastTensor.energyDensity (C : ElastTensor) (E : Mat3) : ℝ :=
  frobInner E (C.apply E)
def ElastTensor.pairing (C : ElastTensor) (E₁ E₂ : Mat3) : ℝ :=
  frobInner E₁ (C.apply E₂)
noncomputable def lameMu (Y ν : ℝ) : ℝ := Y / (2 * (1 + ν))
noncomputable def lameLam (Y ν : ℝ) : ℝ := Y * ν / ((1 + ν) * (1 - 2 * ν))
noncomputable def bcModulus (Y ν η : ℝ) : ℝ := η ^ 2 * Y / (1 - ν)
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

/-! ## 3. Variational Coherent Elastic Energy, Bitter–Crum Energy, and Affine Fields -/
noncomputable abbrev L2Dom (Ω : Set Vec3) := Lp ℝ 2 (volume.restrict Ω)
noncomputable def meanOn (Ω : Set Vec3) (c : Vec3 → ℝ) : ℝ :=
  (∫ x in Ω, c x) / volume.real Ω
noncomputable def strainEnergy (Ω : Set Vec3) (C : Vec3 → ElastTensor)
    (ε₀ : Mat3) (c : Vec3 → ℝ) (εv : Vec3 → Mat3) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ω, (C x).energyDensity (εv x - c x • ε₀)
noncomputable def Efree (Ω : Set Vec3) (V_strains : Set (Vec3 → Mat3))
    (C : Vec3 → ElastTensor) (ε₀ : Mat3) (c : Vec3 → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ εv ∈ V_strains, e = strainEnergy Ω C ε₀ c εv }
noncomputable def EBCBounded (Ω : Set Vec3) (Y ν η : ℝ) (c : Vec3 → ℝ) : ℝ :=
  bcModulus Y ν η * ∫ x in Ω, (c x - meanOn Ω c) ^ 2
def cAff (a₀ : ℝ) (g x₀ x : Vec3) : ℝ := a₀ + dot3 g (x - x₀)

/-! ## 4. Typed Sobolev Interfaces (`Inputs`) -/

namespace Inputs
/-- A bounded open subset `Ω ⊂ ℝ³` of positive finite Lebesgue measure. -/
structure BoundedDomain where
  Ω : Set Vec3
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  vol_pos : 0 < volume.real Ω
  vol_ne_top : volume Ω ≠ ⊤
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

open CoherentPhaseLaw.Inputs

/-! ## Theorem 1 (1)–(2): Beltrami Bulk Equilibrium and Exact Orthogonal Energy Splitting (`thm:splitting`) -/

/-- Theorem 1 (1), Beltrami stress and potential of the non-harmonic part.
Given a bounded open domain `D`, an `ElasticSobolevSetup D`, isotropic moduli `Y > 0` and `-1 < ν < 1/2`,
dilatational misfit `η`, and `c_bulk ∈ (harmonicBergman D)ᗮ`, there is a unique `ψ : H02Space D`
(the concrete `H²`-jet closure of `C_c^∞(D.Ω)`) with `laplH02 D ψ = c_bulk`, together with a weak
traction-free equilibrium element `u_bulk : E.V` whose symmetric gradient is
`(η(1+ν)/(1-ν)) • hessH02 D ψ` a.e. on `D.Ω`, whose isotropic stress equals the explicit Beltrami
tensor `-(η Y/(1-ν))((tr ∇²ψ)I - ∇²ψ)` a.e., and whose free elastic energy equals
`bcModulus Y ν η * ‖c_bulk‖ ^ 2`.
Only the symmetric gradient of `u_bulk` is specified; its explicit identification with
`(η(1+ν)/(1-ν)) ∇ψ` and membership in `H₀¹(Ω; ℝ³)` are external. -/
theorem theorem1_part1 {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergman D)ᗮ) :
    ∃! ψ : H02Space D, laplH02 D ψ = c_bulk ∧
      ∃ u_bulk : E.V,
        (∀ᵐ x ∂(volume.restrict D.Ω),
          E.symmGrad u_bulk x = (η * (1 + ν) / (1 - ν)) • hessH02 D ψ x) ∧
        (∀ᵐ x ∂(volume.restrict D.Ω),
          (elastIso Y ν).apply (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) =
            (-(η * Y / (1 - ν))) • (matTrace (hessH02 D ψ x) • (1 : Mat3) - hessH02 D ψ x)) ∧
        (∀ v : E.V,
          ∫ x in D.Ω, (elastIso Y ν).pairing
            (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x) = 0) ∧
        Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_bulk : Vec3 → ℝ) =
          bcModulus Y ν η * ‖c_bulk‖ ^ 2 := by
  sorry

/-- Theorem 1 (2), canonical three-way orthogonal decomposition and Pythagorean energy splitting.
Given `D`, `E`, homogeneous isotropic stiffness `elastIso Y ν` (`Y > 0`, `-1 < ν < 1/2`),
dilatational misfit `η • I`, and any `c : L2Dom D.Ω`, there is a unique orthogonal decomposition
`c = c_aff + c_harm_perp + c_bulk` with `c_aff ∈ affineSubspace D`,
`c_harm_perp ∈ harmonicBergman D ⊓ (affineSubspace D)ᗮ`, and `c_bulk ∈ (harmonicBergman D)ᗮ`,
and for homogeneous isotropic stiffness and dilatational misfit `η • I` the free elastic energy
splits with zero cross-terms:
`Efree[c] = bcModulus Y ν η * ‖c_bulk‖ ^ 2 + Efree[c_harm_perp]`. -/
theorem theorem1_part2 {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c : L2Dom D.Ω) :
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman D ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman D)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 ∧
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c : Vec3 → ℝ) =
        bcModulus Y ν η * ‖p.2.2‖ ^ 2 +
        Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (p.2.1 : Vec3 → ℝ) := by
  sorry

/-- Theorem 1 (2), zero mean for every bulk mode, and Bitter–Crum identity for homogeneous
isotropic stiffness and dilatational misfit `η • I`.
Given `D`, `E`, `Y > 0`, `-1 < ν < 1/2`, `η`, and `c_bulk ∈ (harmonicBergman D)ᗮ`,
the integral of `c_bulk` over `D.Ω` vanishes and, for `fun _ => elastIso Y ν` and `η • (1 : Mat3)`,
`Efree[c_bulk] = EBCBounded[c_bulk]`. -/
theorem theorem1_part2_bulk_ebc {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergman D)ᗮ) :
    (∫ x in D.Ω, (c_bulk : Vec3 → ℝ) x) = 0 ∧
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_bulk : Vec3 → ℝ) =
      EBCBounded D.Ω Y ν η (c_bulk : Vec3 → ℝ) := by
  sorry

end CoherentPhaseLaw
end
