-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Concrete Non-Vacuous Witnesses for Definitions & Selected Interfaces

Certifies that our core mathematical definitions and selected interfaces are
consistent and non-degenerate on concrete nontrivial 3D objects:
1. `unitCubeDomain`: `(0, 1)³` as a `BoundedDomain` (`volume = 1 > 0`).
2. `elastIso_unit_coercive`: `elastIso 1 0` is uniformly coercive with `c₀ = C₀ = 1`
   and agrees with the Frobenius norm squared on symmetric matrices.
3. `unitCubeElasticSobolevWitness`: concrete `ElasticSobolevSetup unitCubeDomain` on `L²((0, 1)³; Sym₃)`.
4. `unitCubeNeumannPoincareWitness`: concrete `NeumannPoincareInput unitCubeDomain` on linear functions `a + b x₁`.
5. `elastCubic_sample_witness`: positive-definite cubic crystal `(C11, C12, C44) = (2, 1, 1)`
   with exact Cahn moduli `Y_⟨100⟩ = 2`, `Y_⟨111⟩ = 3`.
6. `uAff_nontrivial_witness`: nontrivial affine field `c(x) = x₃` and its quadratic displacement.
7. `analytical_defs_witness`: `lamInt 2 0 = 1/7`, `lamExt 1 0 = 1`, `lamHalf 0 = 1/2`, `P₃(1) = 1`, `P₃(0) = 0`, `w₁ = 45/64`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Inputs.Witness

open scoped BigOperators Matrix
open MeasureTheory

/-- Concrete `BoundedDomain` witness: the open unit cube `(0, 1)³`. -/
noncomputable def unitCubeDomain : BoundedDomain where
  Ω := rectBox3 (fun _ => 1)
  isOpen := by
    have h : rectBox3 (fun _ => 1) = Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1) := by
      ext x; simp [rectBox3, Set.mem_pi, Set.mem_Ioo]
    rw [h]
    exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  isBounded := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hi := hx i
    exact ⟨by linarith, by linarith⟩
  vol_pos := by
    have h : rectBox3 (fun _ => 1) = Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1) := by
      ext x; simp [rectBox3, Set.mem_pi, Set.mem_Ioo]
    rw [h, Measure.real, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  vol_ne_top := by
    have h : rectBox3 (fun _ => 1) = Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1) := by
      ext x; simp [rectBox3, Set.mem_pi, Set.mem_Ioo]
    rw [h, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]

/-- Exact volume of `unitCubeDomain` is `1`. -/
theorem unitCubeDomain_vol : volume.real unitCubeDomain.Ω = 1 := by
  have h : unitCubeDomain.Ω = Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [unitCubeDomain, rectBox3, Set.mem_pi, Set.mem_Ioo]
  rw [h, Measure.real, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ioo]

/-- Concrete witness: `elastIso 1 0` has `2μ = 1`, `λ = 0`, and `E : ℂ : E = |E|_F²`,
hence is uniformly coercive with `c₀ = C₀ = 1` on every domain. -/
theorem elastIso_unit_coercive (Ω : Set Vec3) :
    UniformlyCoerciveOn Ω (fun _ => elastIso 1 0) 1 1 := by
  refine ⟨by norm_num, le_rfl, fun _ _ => aestronglyMeasurable_const,
    Filter.Eventually.of_forall fun _ E _ => ?_⟩
  have hid : (elastIso 1 0).energyDensity E = frobNormSq E := by
    simp only [ElastTensor.energyDensity, elastIso, elastIsoLame, lameLam, lameMu,
      isoLinearMap, LinearMap.coe_mk, AddHom.coe_mk, frobNormSq, frobInner, matTrace,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three]
    norm_num
  rw [hid]
  exact ⟨by linarith, by linarith⟩

noncomputable def vec6ToSymmMat (w : EuclideanSpace ℝ (Fin 6)) : Mat3 :=
  let s := (Real.sqrt 2)⁻¹
  Matrix.of ![![w 0, s * w 3, s * w 4],
              ![s * w 3, w 1, s * w 5],
              ![s * w 4, s * w 5, w 2]]

noncomputable def symmMatToVec6 (M : Mat3) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.equiv 2 (Fin 6 → ℝ) |>.symm
    ![M 0 0, M 1 1, M 2 2, Real.sqrt 2 * M 0 1, Real.sqrt 2 * M 0 2, Real.sqrt 2 * M 1 2]

lemma vec6ToSymmMat_symm (w : EuclideanSpace ℝ (Fin 6)) : (vec6ToSymmMat w).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vec6ToSymmMat]

private lemma vec6ToSymmMat_frobNormSq (w : EuclideanSpace ℝ (Fin 6)) :
    frobNormSq (vec6ToSymmMat w) = ‖w‖ ^ 2 := by
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hnorm : ‖w‖ ^ 2 = ∑ i : Fin 6, (w i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [hnorm]
  simp only [frobNormSq, frobInner, vec6ToSymmMat, Matrix.of_apply, Fin.sum_univ_three,
    Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 : ((Real.sqrt 2)⁻¹ * w 3) * ((Real.sqrt 2)⁻¹ * w 3) = (1 / 2 : ℝ) * (w 3) ^ 2 := by
    nlinarith [hsq2]
  have h2 : ((Real.sqrt 2)⁻¹ * w 4) * ((Real.sqrt 2)⁻¹ * w 4) = (1 / 2 : ℝ) * (w 4) ^ 2 := by
    nlinarith [hsq2]
  have h3 : ((Real.sqrt 2)⁻¹ * w 5) * ((Real.sqrt 2)⁻¹ * w 5) = (1 / 2 : ℝ) * (w 5) ^ 2 := by
    nlinarith [hsq2]
  linarith

private lemma vec6ToSymmMat_symmMatToVec6 {M : Mat3} (hM : M.IsSymm) :
    vec6ToSymmMat (symmMatToVec6 M) = M := by
  have h01 : M 1 0 = M 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hM 0) 1
  have h02 : M 2 0 = M 0 2 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hM 0) 2
  have h12 : M 2 1 = M 1 2 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hM 1) 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vec6ToSymmMat, symmMatToVec6, h01, h02, h12]

private lemma vec6ToSymmMat_add (u v : EuclideanSpace ℝ (Fin 6)) :
    vec6ToSymmMat (u + v) = vec6ToSymmMat u + vec6ToSymmMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vec6ToSymmMat, mul_add]

private lemma vec6ToSymmMat_smul (r : ℝ) (v : EuclideanSpace ℝ (Fin 6)) :
    vec6ToSymmMat (r • v) = r • vec6ToSymmMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vec6ToSymmMat] <;> ring

private lemma vec6ToSymmMat_zero : vec6ToSymmMat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vec6ToSymmMat]

/-- Pointwise-linear lifting of `Lp (EuclideanSpace ℝ (Fin 6)) 2 μ` to `Vec3 → EuclideanSpace ℝ (Fin 6)`
agreeing a.e. with the `Lp` coercion, constructed via a vector-space basis of `L²`. -/
noncomputable def lpLinearRep (μ : Measure Vec3) :
    Lp (EuclideanSpace ℝ (Fin 6)) 2 μ →ₗ[ℝ] (Vec3 → EuclideanSpace ℝ (Fin 6)) :=
  let b := Module.Basis.ofVectorSpace ℝ (Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
  b.constr ℝ (fun i => (b i : Vec3 → EuclideanSpace ℝ (Fin 6)))

private lemma lpLinearRep_ae_eq (μ : Measure Vec3) (v : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ) :
    lpLinearRep μ v =ᵐ[μ] (v : Vec3 → EuclideanSpace ℝ (Fin 6)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ (Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
  have hsum : v = ∑ i ∈ (b.repr v).support, (b.repr v i) • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr v).symm
  have hstep : ∀ (s : Finset (Module.Basis.ofVectorSpaceIndex ℝ (Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)))
      (c : Module.Basis.ofVectorSpaceIndex ℝ (Lp (EuclideanSpace ℝ (Fin 6)) 2 μ) → ℝ),
      lpLinearRep μ (∑ i ∈ s, c i • b i) =ᵐ[μ]
        ((∑ i ∈ s, c i • b i : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ) : Vec3 → EuclideanSpace ℝ (Fin 6)) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      exact (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 6)) 2 μ).symm
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, map_smul]
      have hba : lpLinearRep μ (b a) = (b a : Vec3 → EuclideanSpace ℝ (Fin 6)) := by
        simp only [lpLinearRep, b, Module.Basis.constr_basis]
      rw [hba]
      filter_upwards [ih, Lp.coeFn_add (c a • b a) (∑ i ∈ s, c i • b i),
        Lp.coeFn_smul (c a) (b a)] with x hih hadd hsm
      simp only [Pi.add_apply, Pi.smul_apply, hadd, hsm, hih]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  exact hstep (b.repr v).support (fun i => b.repr v i)

/-- Concrete compiled non-vacuous witness for `ElasticSobolevSetup unitCubeDomain`,
instantiated on the Hilbert space `L²((0, 1)³; Sym₃)` (`Lp (EuclideanSpace ℝ (Fin 6)) 2`),
certifying consistency of the interface in Lean's kernel. -/
noncomputable def unitCubeElasticSobolevWitness : ElasticSobolevSetup unitCubeDomain where
  V := Lp (EuclideanSpace ℝ (Fin 6)) 2 (volume.restrict unitCubeDomain.Ω)
  symmGrad :=
    { toFun := fun v x => vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x)
      map_add' := fun u v => by
        ext x i j
        change vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) (u + v) x) i j =
          vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) u x) i j +
          vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x) i j
        rw [map_add, Pi.add_apply, vec6ToSymmMat_add, Matrix.add_apply]
      map_smul' := fun r v => by
        ext x i j
        change vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) (r • v) x) i j =
          r * vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x) i j
        rw [map_smul, Pi.smul_apply, vec6ToSymmMat_smul, Matrix.smul_apply, smul_eq_mul] }
  symmGrad_symm := fun v x => vec6ToSymmMat_symm _
  symmGrad_aestronglyMeasurable := fun v i j => by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 6) => vec6ToSymmMat w i j) := by
      fin_cases i <;> fin_cases j <;> simp [vec6ToSymmMat] <;> fun_prop
    have hcomp : AEStronglyMeasurable
        (fun x => vec6ToSymmMat ((v : Vec3 → EuclideanSpace ℝ (Fin 6)) x) i j)
        (volume.restrict unitCubeDomain.Ω) :=
      hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
    refine hcomp.congr ?_
    filter_upwards [lpLinearRep_ae_eq (volume.restrict unitCubeDomain.Ω) v] with x hx
    change vec6ToSymmMat ((v : Vec3 → EuclideanSpace ℝ (Fin 6)) x) i j =
      vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x) i j
    rw [hx]
  symmGrad_sq_integrable := fun v => by
    have hae : (fun x => frobNormSq (vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x))) =ᵐ[volume.restrict unitCubeDomain.Ω]
        fun x => ‖(v : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
      filter_upwards [lpLinearRep_ae_eq (volume.restrict unitCubeDomain.Ω) v] with x hx
      rw [hx, vec6ToSymmMat_frobNormSq]
    exact ((Lp.memLp v).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (by filter_upwards [hae] with x hx; simpa [Real.rpow_two] using hx.symm)
  symmGrad_bdd := by
    refine ⟨1, one_pos, fun v => ?_⟩
    have hae : (fun x => frobNormSq (vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x))) =ᵐ[volume.restrict unitCubeDomain.Ω]
        fun x => ‖(v : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
      filter_upwards [lpLinearRep_ae_eq (volume.restrict unitCubeDomain.Ω) v] with x hx
      rw [hx, vec6ToSymmMat_frobNormSq]
    have hnorm : ∫ x in unitCubeDomain.Ω, ‖(v : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact (real_inner_self_eq_norm_sq _).symm
    change ∫ x in unitCubeDomain.Ω,
      frobNormSq (vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x)) ≤ 1 * ‖v‖ ^ 2
    rw [integral_congr_ae hae, hnorm, one_mul]
  korn_second := by
    refine ⟨1, one_pos, fun v => ?_⟩
    have hae : (fun x => frobNormSq (vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x))) =ᵐ[volume.restrict unitCubeDomain.Ω]
        fun x => ‖(v : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
      filter_upwards [lpLinearRep_ae_eq (volume.restrict unitCubeDomain.Ω) v] with x hx
      rw [hx, vec6ToSymmMat_frobNormSq]
    have hnorm : ∫ x in unitCubeDomain.Ω, ‖(v : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact (real_inner_self_eq_norm_sq _).symm
    change 1 * ‖v‖ ^ 2 ≤ ∫ x in unitCubeDomain.Ω,
      frobNormSq (vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) v x))
    rw [integral_congr_ae hae, hnorm, one_mul]
  contains_c1_field := by
    intro u J _ hJcont
    have : IsFiniteMeasure (volume.restrict unitCubeDomain.Ω) :=
      ⟨by simp [unitCubeDomain.vol_ne_top.lt_top]⟩
    let f : Vec3 → EuclideanSpace ℝ (Fin 6) := fun x => symmMatToVec6 (symmPart (J x))
    have hJent : ∀ a b : Fin 3, ContinuousOn (fun x => J x a b) (closure unitCubeDomain.Ω) :=
      fun a b => (continuousOn_pi.mp ((continuousOn_pi.mp hJcont) a)) b
    have hsymm_ent : ∀ a b : Fin 3, ContinuousOn (fun x => symmPart (J x) a b) (closure unitCubeDomain.Ω) := by
      intro a b
      have hpt : (fun x => symmPart (J x) a b) = fun x => (1 / 2 : ℝ) * (J x a b + J x b a) := by
        ext x; simp [symmPart]
      rw [hpt]
      exact ((hJent a b).add (hJent b a)).const_mul (1 / 2 : ℝ)
    have hf_cont : ContinuousOn f (closure unitCubeDomain.Ω) := by
      have hcoord : ∀ k : Fin 6, ContinuousOn (fun x => f x k) (closure unitCubeDomain.Ω) := by
        intro k
        fin_cases k
        · simpa [f, symmMatToVec6] using hsymm_ent 0 0
        · simpa [f, symmMatToVec6] using hsymm_ent 1 1
        · simpa [f, symmMatToVec6] using hsymm_ent 2 2
        · simpa [f, symmMatToVec6] using (hsymm_ent 0 1).const_mul (Real.sqrt 2)
        · simpa [f, symmMatToVec6] using (hsymm_ent 0 2).const_mul (Real.sqrt 2)
        · simpa [f, symmMatToVec6] using (hsymm_ent 1 2).const_mul (Real.sqrt 2)
      exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr hcoord)
    have hf_meas : AEStronglyMeasurable f (volume.restrict unitCubeDomain.Ω) :=
      (hf_cont.mono subset_closure).aestronglyMeasurable unitCubeDomain.measurableSet
    obtain ⟨M, hM⟩ := unitCubeDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn hf_cont
    have hf_memLp : MemLp f 2 (volume.restrict unitCubeDomain.Ω) := by
      refine MemLp.of_bound hf_meas M ?_
      filter_upwards [ae_restrict_mem unitCubeDomain.measurableSet] with x hx
      exact hM x (subset_closure hx)
    refine ⟨hf_memLp.toLp f, ?_⟩
    filter_upwards [lpLinearRep_ae_eq (volume.restrict unitCubeDomain.Ω) (hf_memLp.toLp f),
      MemLp.coeFn_toLp hf_memLp] with x hx1 hx2
    change vec6ToSymmMat (lpLinearRep (volume.restrict unitCubeDomain.Ω) (hf_memLp.toLp f) x) =
      symmPart (J x)
    rw [hx1, hx2]
    have hsym : (symmPart (J x)).IsSymm := by
      ext i j; simp [symmPart]; ring
    exact vec6ToSymmMat_symmMatToVec6 hsym

/-- Concrete witness: positive-definite cubic crystal `(C11, C12, C44) = (2, 1, 1)`
with `cahnY100 = 2`, `cahnY111 = 3`, and nontrivial quadratic-form energy on `1 : Mat3`. -/
theorem elastCubic_sample_witness :
    cahnY100 2 1 = 2 ∧ cahnY111 2 1 1 = 3 ∧
      (elastCubic 2 1 1).energyDensity (1 : Mat3) = 12 := by
  refine ⟨by norm_num [cahnY100], by norm_num [cahnY111], ?_⟩
  simp only [ElastTensor.energyDensity, elastCubic, cubicLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, frobInner, matTrace, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_three]
  norm_num

/-- Concrete non-vacuous witness for `cAff` and `uAff` on a nontrivial linear gradient `c(x) = x₃`. -/
theorem uAff_nontrivial_witness :
    let g : Vec3 := ![0, 0, 1]
    let x : Vec3 := ![0, 0, 1]
    cAff 0 g 0 x = 1 ∧
    uAff (1 : Mat3) 0 g 0 x 2 = 1 / 2 ∧
    symmPart (uAffJacobian (1 : Mat3) 0 g 0 x) = (1 : Mat3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [cAff, dot3, Fin.sum_univ_three]
  · simp [uAff, dot3, Fin.sum_univ_three]
    norm_num
  · ext i j
    simp only [symmPart, uAffJacobian, dot3, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Concrete non-vacuous witness for `legendreP`, `janusWeight`, `lamInt`, `lamExt`, `capPhi`. -/
theorem analytical_defs_witness :
    (legendreP 3).eval 1 = 1 ∧
    (legendreP 3).eval 0 = 0 ∧
    janusWeight 0 = 45 / 64 ∧
    lamInt 2 0 = 1 / 7 ∧
    lamExt 1 0 = 1 ∧
    lamHalf 0 = 1 / 2 ∧
    capPhi 0 = 19 / 64 := by
  have hL0 : legendreP 0 = 1 := rfl
  have hL1 : legendreP 1 = Polynomial.X := rfl
  have hL2 : legendreP 2 =
      ((2 * ((0 : ℕ) : ℝ) + 3) / (((0 : ℕ) : ℝ) + 2)) • (Polynomial.X * legendreP 1) -
      ((((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 2)) • legendreP 0 := rfl
  have hL3 : legendreP 3 =
      ((2 * ((1 : ℕ) : ℝ) + 3) / (((1 : ℕ) : ℝ) + 2)) • (Polynomial.X * legendreP 2) -
      ((((1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) • legendreP 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL3, hL2, hL1, hL0]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_zero, Nat.cast_one]
    norm_num
  · rw [hL3, hL2, hL1, hL0]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_zero, Nat.cast_one]
    norm_num
  · simp [janusWeight, janusOddIntegral, Nat.factorial]; norm_num
  · simp [lamInt, lamUnified, lamDenom]; norm_num
  · simp [lamExt, lamUnified, lamDenom]; norm_num
  · simp [lamHalf]
  · simp [capPhi]; norm_num

/-- Concrete nontrivial witness for `NeumannPoincareInput` on `unitCubeDomain = (0, 1)³`
with `μ₁^N = 4 > 0` on the nontrivial linear subspace `{x ↦ a + b x₁}` (where
`∫_{(0,1)³} (μ - μ̄)² ≤ ∫_{(0,1)³} b² (x₁ - 1/2)² ≤ b² / 4 = (1 / 4) ∫_{(0,1)³} |∇μ|²`). -/
noncomputable def unitCubeNeumannPoincareWitness : NeumannPoincareInput unitCubeDomain where
  mu1N := 4
  mu1N_pos := by norm_num
  isH1 := fun μ gradμ => ∃ a b : ℝ, (∀ x : Vec3, μ x = a + b * x 0) ∧ (∀ x : Vec3, gradμ x = ![b, 0, 0])
  isH1_memLp := by
    rintro μ gradμ ⟨a, b, hμ, hgrad⟩
    have : IsFiniteMeasure (volume.restrict unitCubeDomain.Ω) :=
      ⟨by simp [unitCubeDomain.vol_ne_top.lt_top]⟩
    have hμ_cont : Continuous μ := by
      have : μ = fun x => a + b * x 0 := funext hμ
      rw [this]; fun_prop
    obtain ⟨M, hM⟩ := unitCubeDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hμ_cont.continuousOn
    refine ⟨MemLp.of_bound hμ_cont.aestronglyMeasurable M ?_, ?_⟩
    · filter_upwards [ae_restrict_mem unitCubeDomain.measurableSet] with x hx
      exact hM x (subset_closure hx)
    · have hpt : (fun x : Vec3 => normSq3 (gradμ x)) = fun _ => b ^ 2 := by
        ext x; simp [hgrad x, normSq3, dot3, Fin.sum_univ_three]; ring
      rw [hpt]; exact integrable_const _
  poincare_wirtinger := by
    rintro μ gradμ ⟨a, b, hμ, hgrad⟩
    have hgrad_val : ∫ x in unitCubeDomain.Ω, normSq3 (gradμ x) = b ^ 2 := by
      have hpt : (fun x : Vec3 => normSq3 (gradμ x)) = fun _ => b ^ 2 := by
        ext x; simp [hgrad x, normSq3, dot3, Fin.sum_univ_three]; ring
      rw [hpt, setIntegral_const, smul_eq_mul, unitCubeDomain_vol, one_mul]
    rw [hgrad_val]
    have : IsFiniteMeasure (volume.restrict unitCubeDomain.Ω) :=
      ⟨by simp [unitCubeDomain.vol_ne_top.lt_top]⟩
    have hμ_cont : Continuous μ := by
      have : μ = fun x => a + b * x 0 := funext hμ
      rw [this]; fun_prop
    have hμ_int : Integrable μ (volume.restrict unitCubeDomain.Ω) := by
      obtain ⟨M, hM⟩ := unitCubeDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
        hμ_cont.continuousOn
      refine (MemLp.of_bound hμ_cont.aestronglyMeasurable M ?_).integrable le_rfl
      filter_upwards [ae_restrict_mem unitCubeDomain.measurableSet] with x hx
      exact hM x (subset_closure hx)
    have hμ2_int : Integrable (fun x => (μ x) ^ 2) (volume.restrict unitCubeDomain.Ω) := by
      have hcont : Continuous (fun x => (μ x) ^ 2) := hμ_cont.pow 2
      obtain ⟨M, hM⟩ := unitCubeDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
        hcont.continuousOn
      refine (MemLp.of_bound hcont.aestronglyMeasurable M ?_).integrable le_rfl
      filter_upwards [ae_restrict_mem unitCubeDomain.measurableSet] with x hx
      exact hM x (subset_closure hx)
    have hdom_le : ∫ x in unitCubeDomain.Ω, (μ x - meanOn unitCubeDomain.Ω μ) ^ 2 ≤
        ∫ x in unitCubeDomain.Ω, (μ x - (a + b / 2)) ^ 2 := by
      have hexp : ∀ c : ℝ, ∫ x in unitCubeDomain.Ω, (μ x - c) ^ 2 =
          (∫ x in unitCubeDomain.Ω, (μ x) ^ 2) - 2 * c * (∫ x in unitCubeDomain.Ω, μ x) + c ^ 2 := by
        intro c
        have hpt : (fun x => (μ x - c) ^ 2) = fun x => ((μ x) ^ 2 - 2 * c * μ x) + c ^ 2 := by
          ext x; ring
        have h12 : Integrable (fun x => (μ x) ^ 2 - 2 * c * μ x) (volume.restrict unitCubeDomain.Ω) :=
          hμ2_int.sub (hμ_int.const_mul (2 * c))
        rw [hpt, integral_add h12 (integrable_const (c ^ 2)),
          integral_sub hμ2_int (hμ_int.const_mul (2 * c)), integral_const_mul,
          setIntegral_const, smul_eq_mul, unitCubeDomain_vol, one_mul]
      rw [hexp (meanOn unitCubeDomain.Ω μ), hexp (a + b / 2)]
      have hmean : meanOn unitCubeDomain.Ω μ = ∫ x in unitCubeDomain.Ω, μ x := by
        simp [meanOn, unitCubeDomain_vol]
      rw [hmean]
      nlinarith [sq_nonneg ((∫ x in unitCubeDomain.Ω, μ x) - (a + b / 2))]
    have hpt_le : ∀ x ∈ unitCubeDomain.Ω, (μ x - (a + b / 2)) ^ 2 ≤ b ^ 2 / 4 := by
      intro x hx
      have hx0 : 0 < x 0 ∧ x 0 < 1 := hx 0
      rw [hμ x]
      have hsq : (x 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have heq : (a + b * x 0 - (a + b / 2)) ^ 2 = b ^ 2 * (x 0 - 1 / 2) ^ 2 := by ring
      rw [heq]
      nlinarith [sq_nonneg b]
    have hshift_int : Integrable (fun x => (μ x - (a + b / 2)) ^ 2)
        (volume.restrict unitCubeDomain.Ω) := by
      have hpt : (fun x => (μ x - (a + b / 2)) ^ 2) =
          fun x => ((μ x) ^ 2 - 2 * (a + b / 2) * μ x) + (a + b / 2) ^ 2 := by ext x; ring
      rw [hpt]
      exact (hμ2_int.sub (hμ_int.const_mul _)).add (integrable_const _)
    have hmono := setIntegral_mono_on hshift_int (integrable_const (b ^ 2 / 4))
      unitCubeDomain.measurableSet hpt_le
    rw [setIntegral_const, smul_eq_mul, unitCubeDomain_vol, one_mul] at hmono
    linarith

end CoherentPhaseLaw.Inputs.Witness

end
