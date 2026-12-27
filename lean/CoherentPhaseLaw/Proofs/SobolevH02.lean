-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CoherentPhaseLaw.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concrete Construction of `H₀²(Ω)` and Proofs of the Beltrami–Sobolev Identities

Constructs `H₀²(Ω)` as the closure of the 10-component `H²`-jet of `C_c^∞(Ω)` inside
`L²(Ω; ℝ¹⁰)` and proves all four PDE identities directly in Mathlib `v4.37.1`:
1. `hess_lapl_isometry`: `∫_Ω |∇²ψ|_F² = ‖Δψ‖_{L²(Ω)}²` via 3D Fubini + 1D compact-support FTC + Schwarz symmetry.
2. `poincare_H02`: `cP ‖ψ‖_{H²(Ω)}² ≤ ‖Δψ‖_{L²(Ω)}²` via iterated 1D Poincaré + `hess_lapl_isometry`.
3. `grad_in_H1`: `∀ ψ ∈ H₀²(Ω), ∃ u ∈ E.V, ε(u) = ∇²ψ` a.e. via `E.contains_c1_field`, `E.korn_second`, and completeness of `E.V`.
4. `ibp_testFun_beltrami`: `∀ φ ∈ C_c^∞(Ω), ∀ v ∈ E.V, ∫_Ω ((Δφ)I - ∇²φ) : ε(v) = 0` via 3D IBP + Schwarz symmetry + Meyers–Serrin `C¹`-density.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.SobolevH02

open scoped BigOperators Matrix Topology
open Filter MeasureTheory CoherentPhaseLaw.Inputs

/-! ## 0. Small Helpers for `Fin 3` Sums, `frobNormSq`, and Coordinate Insertion -/

lemma frobNormSq_nonneg' (M : Mat3) : 0 ≤ frobNormSq M := by
  unfold frobNormSq frobInner
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma continuous_fin3_sum {f : Fin 3 → Vec3 → ℝ} (hf : ∀ i : Fin 3, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin 3, f i x) := by
  have h : (fun x => ∑ i : Fin 3, f i x) = fun x => f 0 x + f 1 x + f 2 x := by
    ext x; simp [Fin.sum_univ_three]
  rw [h]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integrable_fin3_sum {μ : Measure Vec3} {f : Fin 3 → Vec3 → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    Integrable (fun x => ∑ i : Fin 3, f i x) μ := by
  have h : (fun x => ∑ i : Fin 3, f i x) = fun x => f 0 x + f 1 x + f 2 x := by
    ext x; simp [Fin.sum_univ_three]
  rw [h]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_fin3_sum {μ : Measure Vec3} {f : Fin 3 → Vec3 → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    ∫ x, (∑ i : Fin 3, f i x) ∂μ = ∑ i : Fin 3, ∫ x, f i x ∂μ := by
  have h : (fun x => ∑ i : Fin 3, f i x) = fun x => (f 0 x + f 1 x) + f 2 x := by
    ext x; simp [Fin.sum_univ_three]
  have h01 : Integrable (fun x => f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  rw [h, integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]
  simp [Fin.sum_univ_three]

/-- Insert scalar `t` at coordinate `i` into `y : Fin 2 → ℝ`. -/
def insert3 (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : Vec3 :=
  Fin.insertNth (α := fun _ : Fin 3 => ℝ) i t y

/-! ## 1. Gradient, Hessian, and Schwarz Symmetry -/

/-- Gradient `∇f(x) = (∂_0 f(x), ∂_1 f(x), ∂_2 f(x))`. -/
noncomputable def grad3 (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun i => partialD i f x

/-- Hessian matrix `(∇²f(x))_{ij} = ∂_i ∂_j f(x)`. -/
noncomputable def hess3 (f : Vec3 → ℝ) (x : Vec3) : Mat3 :=
  Matrix.of fun i j => partialD i (partialD j f) x

lemma matTrace_hess3 (f : Vec3 → ℝ) (x : Vec3) : matTrace (hess3 f x) = lapl3 f x := rfl

lemma _root_.CoherentPhaseLaw.Inputs.IsCcInf.zero (D : BoundedDomain) : IsCcInf D (0 : Vec3 → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩

lemma _root_.CoherentPhaseLaw.Inputs.IsCcInf.add {D : BoundedDomain} {φ ψ : Vec3 → ℝ}
    (hφ : IsCcInf D φ) (hψ : IsCcInf D ψ) : IsCcInf D (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩

lemma _root_.CoherentPhaseLaw.Inputs.IsCcInf.smul {D : BoundedDomain} (r : ℝ) {φ : Vec3 → ℝ}
    (hφ : IsCcInf D φ) : IsCcInf D (r • φ) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ : Vec3 => r) φ).trans hφ.2.2⟩

lemma contDiff_partialD {f : Vec3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (partialD i f) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (basis3 i)).contDiff.comp h1

lemma tsupport_partialD_subset (i : Fin 3) (f : Vec3 → ℝ) :
    tsupport (partialD i f) ⊆ tsupport f := by
  unfold partialD
  exact tsupport_fderiv_apply_subset ℝ (basis3 i)

lemma hasCompactSupport_partialD {f : Vec3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (partialD i f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialD_subset i f)

lemma _root_.CoherentPhaseLaw.Inputs.IsCcInf.partialD {D : BoundedDomain} {φ : Vec3 → ℝ} (hφ : IsCcInf D φ) (i : Fin 3) :
    IsCcInf D (partialD i φ) :=
  ⟨contDiff_partialD hφ.1 i, hasCompactSupport_partialD hφ.2.1 i, (tsupport_partialD_subset i φ).trans hφ.2.2⟩

lemma partialD_add {f g : Vec3 → ℝ} {x : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialD i (f + g) x = partialD i f x + partialD i g x := by
  unfold partialD
  have h : fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x := fderiv_add hf hg
  rw [h]
  rfl

lemma partialD_smul {f : Vec3 → ℝ} {x : Vec3} (r : ℝ) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    partialD i (r • f) x = r * partialD i f x := by
  unfold partialD
  have h : fderiv ℝ (r • f) x = r • fderiv ℝ f x := fderiv_const_smul hf r
  rw [h]
  rfl

lemma partialD_zero (i : Fin 3) (x : Vec3) : partialD i (0 : Vec3 → ℝ) x = 0 := by
  change fderiv ℝ (fun _ : Vec3 => (0 : ℝ)) x (basis3 i) = 0
  simp

lemma partialD_mul {f g : Vec3 → ℝ} {x : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialD i (fun y => f y * g y) x = partialD i f x * g x + f x * partialD i g x := by
  unfold partialD
  rw [fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x (basis3 i) + g x * fderiv ℝ f x (basis3 i) = _
  ring

/-- **Schwarz symmetry** of second partial derivatives for `C^∞` functions on `ℝ³`. -/
lemma partialD_comm {f : Vec3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin 3) (x : Vec3) :
    partialD i (partialD j f) x = partialD j (partialD i f) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hcomp : ∀ k : Fin 3, HasFDerivAt (partialD k f)
      ((ContinuousLinearMap.apply ℝ ℝ (basis3 k)).comp (fderiv ℝ (fderiv ℝ f) x)) x := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (basis3 k)).hasFDerivAt.comp x hf'.hasFDerivAt
  have h1 : partialD i (partialD j f) x =
      fderiv ℝ (fderiv ℝ f) x (basis3 i) (basis3 j) := by
    change fderiv ℝ (partialD j f) x (basis3 i) = _
    rw [(hcomp j).fderiv]
    rfl
  have h2 : partialD j (partialD i f) x =
      fderiv ℝ (fderiv ℝ f) x (basis3 j) (basis3 i) := by
    change fderiv ℝ (partialD i f) x (basis3 j) = _
    rw [(hcomp i).fderiv]
    rfl
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (basis3 i) (basis3 j)

lemma hess3_isSymm {f : Vec3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Vec3) : (hess3 f x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hess3, Matrix.of_apply]
  exact partialD_comm hf j i x

/-- For `C^∞` `φ`, the Fréchet derivative of `grad3 φ` is `matToCLM (hess3 φ x)`. -/
lemma hasFDerivAt_grad3 {φ : Vec3 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec3) :
    HasFDerivAt (grad3 φ) (matToCLM (hess3 φ x)) x := by
  have hpi : HasFDerivAt (grad3 φ) (ContinuousLinearMap.pi fun i => fderiv ℝ (partialD i φ) x) x :=
    hasFDerivAt_pi.mpr fun i => ((contDiff_partialD hφ i).differentiable (by simp) x).hasFDerivAt
  convert hpi using 1
  ext v i
  change ∑ j : Fin 3, hess3 φ x i j * v j = fderiv ℝ (partialD i φ) x v
  have hv : v = ∑ j : Fin 3, v j • basis3 j := by
    ext k
    simp [basis3, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum (fderiv ℝ (partialD i φ) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  exact partialD_comm hφ i j x

/-! ## 2. 1D Compact-Support FTC & Poincaré, and 3D Fubini Integration by Parts -/

/-- Auxiliary: `t ↦ insert3 i t y` has derivative `basis3 i`. -/
lemma hasDerivAt_insert3 (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => insert3 i s y) (basis3 i) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s : ℝ => insert3 i s y)
      (ContinuousLinearMap.pi fun k => ContinuousLinearMap.toSpanSingleton ℝ (basis3 i k)) t := by
    rw [hasFDerivAt_pi]
    intro k
    refine i.succAboveCases ?_ ?_ k
    · have h : (fun s : ℝ => insert3 i s y i) = id := funext fun s => by simp [insert3]
      rw [h]
      simpa [basis3] using (hasDerivAt_id t).hasFDerivAt
    · intro j
      have h : (fun s : ℝ => insert3 i s y (i.succAbove j)) = fun _ => y j :=
        funext fun s => by simp [insert3]
      rw [h]
      simpa [basis3] using (hasDerivAt_const t (y j)).hasFDerivAt
  convert hpi using 1
  ext s
  simp

lemma hasDerivAt_comp_insert3 {f : Vec3 → ℝ} (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f (insert3 i t y)) :
    HasDerivAt (fun s : ℝ => f (insert3 i s y)) (partialD i f (insert3 i t y)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insert3 i y t)

/-- 1D compact-support FTC: `∫ t : ℝ, deriv g t = 0`. -/
lemma integral_deriv_eq_zero_of_compactSupport {g : ℝ → ℝ}
    (hg_diff : ∀ t, DifferentiableAt ℝ g t)
    (hg'_cont : Continuous (deriv g))
    (hg_supp : HasCompactSupport g) :
    ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hg_supp.isBounded
  set R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  have hgt : ∀ t : ℝ, R ≤ |t| → t ∉ tsupport g := by
    intro t ht hmem
    have hle : |t| ≤ M := by
      have := hM hmem
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using this
    have : M < R := by simp only [R]; linarith [le_max_left M 0]
    linarith
  have hg_zero : ∀ t : ℝ, R ≤ |t| → g t = 0 :=
    fun t ht => image_eq_zero_of_notMem_tsupport (hgt t ht)
  have hg'_zero : ∀ t : ℝ, t ∉ Set.Ioc (-R) R → deriv g t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport g := by
      apply hgt
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt'
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : g =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    simpa [deriv_const] using hev.deriv_eq
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg'_zero,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hg_diff t) (hg'_cont.intervalIntegrable (-R) R)]
  rw [hg_zero R (by rw [abs_of_pos hR_pos]), hg_zero (-R) (by rw [abs_neg, abs_of_pos hR_pos]),
    sub_self]

/-- Elementary 1D interval Cauchy–Schwarz: `(∫_{a}^{b} f)² ≤ (b - a) * ∫_{a}^{b} f²`. -/
lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hquad : ∀ c : ℝ,
      0 ≤ c ^ 2 * (b - a) + 2 * c * (∫ s in a..b, f s) + ∫ s in a..b, (f s) ^ 2 := by
    intro c
    have hnn : 0 ≤ ∫ s in a..b, (c + f s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    have hpt : (fun s => (c + f s) ^ 2) = fun s => (c ^ 2 + (2 * c) * f s) + (f s) ^ 2 := by
      ext s; ring
    have hi1 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun s => (2 * c) * f s) volume a b :=
      (hf.const_mul (2 * c)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun s => (f s) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable a b
    rw [hpt, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  have hspec := hquad (-(∫ s in a..b, f s) / (b - a))
  have hsimp : (-(∫ s in a..b, f s) / (b - a)) ^ 2 * (b - a) +
      2 * (-(∫ s in a..b, f s) / (b - a)) * (∫ s in a..b, f s) =
      -((∫ s in a..b, f s) ^ 2 / (b - a)) := by
    field_simp [ne_of_gt hba]; ring
  rw [hsimp] at hspec
  have hdiv : (∫ s in a..b, f s) ^ 2 / (b - a) ≤ ∫ s in a..b, (f s) ^ 2 := by linarith
  simpa [mul_comm] using (div_le_iff₀ hba).mp hdiv

/-- 1D compact-support Poincaré inequality: if `g` vanishes for `|t| ≥ M`, then
`∫ g² ≤ (2M)² ∫ (g')²`. -/
lemma integral_sq_le_poincare_1d {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hg_diff : ∀ t, DifferentiableAt ℝ g t)
    (hg'_cont : Continuous (deriv g))
    (hg_supp : ∀ t : ℝ, M ≤ |t| → g t = 0) :
    ∫ t : ℝ, (g t) ^ 2 ≤ (2 * M) ^ 2 * ∫ t : ℝ, (deriv g t) ^ 2 := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_diff t).continuousAt
  have hg_zero_compl : ∀ t : ℝ, t ∉ Set.Ioc (-M) M → (g t) ^ 2 = 0 := by
    intro t ht
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have hge : M ≤ |t| := by
      rcases ht with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hg_supp t hge]
  have hpt_le : ∀ t ∈ Set.Ioc (-M) M,
      (g t) ^ 2 ≤ (2 * M) * ∫ s in (-M)..M, (deriv g s) ^ 2 := by
    intro t ht
    have hftc : g t = ∫ s in (-M)..t, deriv g s := by
      have h := intervalIntegral.integral_deriv_eq_sub (a := -M) (b := t)
        (fun s _ => hg_diff s) (hg'_cont.intervalIntegrable (-M) t)
      rw [hg_supp (-M) (by rw [abs_neg, abs_of_pos hM]), sub_zero] at h
      exact h.symm
    rw [hftc]
    have hcs := sq_intervalIntegral_le (le_of_lt ht.1) hg'_cont
    have h1 : t - -M ≤ 2 * M := by linarith [ht.2]
    have h2 : ∫ s in (-M)..t, (deriv g s) ^ 2 ≤ ∫ s in (-M)..M, (deriv g s) ^ 2 := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht.1),
        intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
      exact setIntegral_mono_set
        ((hg'_cont.pow 2).integrableOn_Ioc (μ := volume))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)
    have hnn1 : 0 ≤ ∫ s in (-M)..t, (deriv g s) ^ 2 :=
      intervalIntegral.integral_nonneg (le_of_lt ht.1) fun _ _ => sq_nonneg _
    nlinarith
  have h1 : ∫ t : ℝ, (g t) ^ 2 = ∫ t in Set.Ioc (-M) M, (g t) ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero_compl).symm
  rw [h1]
  have hmono := setIntegral_mono_on ((hg_cont.pow 2).integrableOn_Ioc (μ := volume))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt_le
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ M - -M)] at hmono
  have hvol : M - -M = 2 * M := by ring
  rw [hvol] at hmono
  have h2 : ∫ s in (-M)..M, (deriv g s) ^ 2 ≤ ∫ s : ℝ, (deriv g s) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
    have hderiv_zero : ∀ s : ℝ, M < |s| → deriv g s = 0 := by
      intro s hs
      have hopen : IsOpen { u : ℝ | M < |u| } := isOpen_lt continuous_const continuous_abs
      have hev : g =ᶠ[𝓝 s] 0 := by
        filter_upwards [hopen.mem_nhds hs] with u hu
        exact hg_supp u (le_of_lt hu)
      simpa [deriv_const] using hev.deriv_eq
    have hsupp_d : HasCompactSupport (fun s => (deriv g s) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
      intro s hs
      rw [Function.mem_support] at hs
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      have hgt : M < |s| := by
        rcases hnot with h1' | h2'
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hs (by simp [hderiv_zero s hgt])
    have hint_d : Integrable (fun s => (deriv g s) ^ 2) volume :=
      (hg'_cont.pow 2).integrable_of_hasCompactSupport hsupp_d
    exact setIntegral_le_integral hint_d (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have h2M_nn : 0 ≤ 2 * M := by linarith
  have hprod : (2 * M) * ((2 * M) * ∫ s in (-M)..M, (deriv g s) ^ 2) ≤
      (2 * M) ^ 2 * ∫ s : ℝ, (deriv g s) ^ 2 := by
    nlinarith
  exact le_trans hmono hprod

/-- Continuity of `t ↦ insert3 i t y`. -/
lemma continuous_insert3 (i : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => insert3 i t y) := by
  refine continuous_pi fun k => ?_
  refine i.succAboveCases ?_ ?_ k
  · have h : (fun t : ℝ => insert3 i t y i) = id := funext fun t => by simp [insert3]
    rw [h]; exact continuous_id
  · intro j
    have h : (fun t : ℝ => insert3 i t y (i.succAbove j)) = fun _ => y j :=
      funext fun t => by simp [insert3]
    rw [h]; exact continuous_const

/-- 3D Fubini along coordinate `i : Fin 3`. -/
lemma integral_vec3_eq_iterated (i : Fin 3) {f : Vec3 → ℝ} (hf : Integrable f volume) :
    ∫ x : Vec3, f x = ∫ y : (Fin 2 → ℝ), ∫ t : ℝ, f (insert3 i t y) := by
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have h1 : ∫ x : Vec3, f x = ∫ p : ℝ × (Fin 2 → ℝ), f (e p) :=
    (hem.integral_comp' (g := f)).symm
  have hf_comp : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hem.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hf_comp]
  rfl

/-- 3D compact-support divergence theorem: `∫_{ℝ³} ∂_i g = 0`. -/
lemma integral_partialD_eq_zero (i : Fin 3) {g : Vec3 → ℝ}
    (hg_diff : ∀ x, DifferentiableAt ℝ g x)
    (hg'_cont : Continuous (partialD i g))
    (hg_supp : HasCompactSupport g) :
    ∫ x : Vec3, partialD i g x = 0 := by
  have hint : Integrable (partialD i g) volume :=
    hg'_cont.integrable_of_hasCompactSupport (hasCompactSupport_partialD hg_supp i)
  rw [integral_vec3_eq_iterated i hint]
  have hinner : ∀ y : (Fin 2 → ℝ), ∫ t : ℝ, partialD i g (insert3 i t y) = 0 := by
    intro y
    let gy : ℝ → ℝ := fun t => g (insert3 i t y)
    have hgy_deriv : ∀ t : ℝ, deriv gy t = partialD i g (insert3 i t y) :=
      fun t => (hasDerivAt_comp_insert3 i y t (hg_diff (insert3 i t y))).deriv
    have hgy_diff : ∀ t : ℝ, DifferentiableAt ℝ gy t :=
      fun t => (hasDerivAt_comp_insert3 i y t (hg_diff (insert3 i t y))).differentiableAt
    have hgy'_cont : Continuous (deriv gy) := by
      have heq : deriv gy = fun t => partialD i g (insert3 i t y) := funext hgy_deriv
      rw [heq]
      exact hg'_cont.comp (continuous_insert3 i y)
    have hgy_supp : HasCompactSupport gy := by
      obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp hg_supp.isBounded
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(max M 0)) (b := max M 0)) ?_
      intro t ht
      rw [Function.mem_support] at ht
      have hmem : insert3 i t y ∈ tsupport g := subset_tsupport g ht
      have hnorm : ‖insert3 i t y‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
      have hti : |t| ≤ ‖insert3 i t y‖ := by
        simpa [insert3, Real.norm_eq_abs, Fin.insertNth_apply_same] using
          norm_le_pi_norm (insert3 i t y) i
      have hle : |t| ≤ max M 0 := le_trans (le_trans hti hnorm) (le_max_left M 0)
      exact abs_le.mp hle
    have := integral_deriv_eq_zero_of_compactSupport hgy_diff hgy'_cont hgy_supp
    simpa [hgy_deriv] using this
  simp [hinner]

/-- 3D compact-support integration by parts on `ℝ³`. -/
lemma integral_partialD_mul_eq_neg (i : Fin 3) {f h : Vec3 → ℝ}
    (hf_diff : ∀ x, DifferentiableAt ℝ f x)
    (hh_diff : ∀ x, DifferentiableAt ℝ h x)
    (hf'_cont : Continuous (partialD i f))
    (hh'_cont : Continuous (partialD i h))
    (hsupp : HasCompactSupport f ∨ HasCompactSupport h) :
    ∫ x : Vec3, partialD i f x * h x = - ∫ x : Vec3, f x * partialD i h x := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf_diff x).continuousAt
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh_diff x).continuousAt
  have hprod_supp : HasCompactSupport (fun x => f x * h x) := by
    rcases hsupp with hsf | hsh
    · exact hsf.mul_right
    · exact hsh.mul_left
  have hprod_deriv : partialD i (fun x => f x * h x) =
      fun x => partialD i f x * h x + f x * partialD i h x :=
    funext fun x => partialD_mul i (hf_diff x) (hh_diff x)
  have h1_supp : HasCompactSupport (fun x => partialD i f x * h x) := by
    rcases hsupp with hsf | hsh
    · exact (hasCompactSupport_partialD hsf i).mul_right
    · exact hsh.mul_left
  have h2_supp : HasCompactSupport (fun x => f x * partialD i h x) := by
    rcases hsupp with hsf | hsh
    · exact hsf.mul_right
    · exact (hasCompactSupport_partialD hsh i).mul_left
  have hi1 : Integrable (fun x => partialD i f x * h x) volume :=
    (hf'_cont.mul hh_cont).integrable_of_hasCompactSupport h1_supp
  have hi2 : Integrable (fun x => f x * partialD i h x) volume :=
    (hf_cont.mul hh'_cont).integrable_of_hasCompactSupport h2_supp
  have h0 := integral_partialD_eq_zero i (g := fun x => f x * h x)
    (fun x => (hf_diff x).mul (hh_diff x))
    (by rw [hprod_deriv]; exact (hf'_cont.mul hh_cont).add (hf_cont.mul hh'_cont))
    hprod_supp
  rw [hprod_deriv, integral_add hi1 hi2] at h0
  linarith

open Classical in
/-- Helper: extending `B * f` by zero outside `D.Ω` is globally continuous when `tsupport B ⊆ D.Ω`
and `f` is continuous on `D.Ω`. -/
private lemma continuous_ext_mul {D : BoundedDomain} {B f : Vec3 → ℝ}
    (hB : Continuous B) (hBsub : tsupport B ⊆ D.Ω) (hf : ContinuousOn f D.Ω) :
    Continuous (fun x => if x ∈ D.Ω then B x * f x else 0) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D.Ω
  · have h1 : ContinuousAt (fun y => B y * f y) x :=
      hB.continuousAt.mul (hf.continuousAt (D.isOpen.mem_nhds hx))
    have hev : (fun y => B y * f y) =ᶠ[𝓝 x] fun y => if y ∈ D.Ω then B y * f y else 0 := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      simp [hy]
    exact h1.congr hev
  · have hnot : x ∉ tsupport B := fun hmem => hx (hBsub hmem)
    have hev : (fun _ : Vec3 => (0 : ℝ)) =ᶠ[𝓝 x] fun y => if y ∈ D.Ω then B y * f y else 0 := by
      filter_upwards [(isClosed_tsupport B).isOpen_compl.mem_nhds hnot] with y hy
      have hBy : B y = 0 := image_eq_zero_of_notMem_tsupport hy
      by_cases hyΩ : y ∈ D.Ω <;> simp [hyΩ, hBy]
    exact continuousAt_const.congr hev

/-- 3D compact-support integration by parts against a function `u` that is only `C¹` on `D.Ω`
(using `tsupport A ⊆ D.Ω` to extend `A * u` by zero outside `D.Ω` cleanly). -/
lemma setIntegral_mul_partialD_eq_neg {D : BoundedDomain} (i : Fin 3)
    {A u : Vec3 → ℝ} {du : Vec3 → ℝ}
    (hA : IsCcInf D A)
    (hu : ∀ x ∈ D.Ω, HasFDerivAt u (fderiv ℝ u x) x ∧ fderiv ℝ u x (basis3 i) = du x)
    (hu_cont : ContinuousOn u D.Ω)
    (hdu_cont : ContinuousOn du D.Ω) :
    ∫ x in D.Ω, A x * du x = - ∫ x in D.Ω, partialD i A x * u x := by
  classical
  let g : Vec3 → ℝ := fun x => if x ∈ D.Ω then A x * u x else 0
  let dg1 : Vec3 → ℝ := fun x => if x ∈ D.Ω then partialD i A x * u x else 0
  let dg2 : Vec3 → ℝ := fun x => if x ∈ D.Ω then A x * du x else 0
  have hA_diff : ∀ x, DifferentiableAt ℝ A x := fun x => hA.1.differentiable (by simp) x
  have hA_cont : Continuous A := hA.1.continuous
  have hA'_cont : Continuous (partialD i A) := (contDiff_partialD hA.1 i).continuous
  have hg_ev_in : ∀ x ∈ D.Ω, g =ᶠ[𝓝 x] fun y => A y * u y := fun x hx => by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    simp [g, hy]
  have hg_ev_out : ∀ x ∉ D.Ω, g =ᶠ[𝓝 x] 0 := fun x hx => by
    have hnot : x ∉ tsupport A := fun hmem => hx (hA.2.2 hmem)
    filter_upwards [(isClosed_tsupport A).isOpen_compl.mem_nhds hnot] with y hy
    have hAy : A y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hyΩ : y ∈ D.Ω <;> simp [g, hyΩ, hAy]
  have hg_diff : ∀ x, DifferentiableAt ℝ g x := by
    intro x
    by_cases hx : x ∈ D.Ω
    · have hu_diff : DifferentiableAt ℝ u x := (hu x hx).1.differentiableAt
      exact ((hA_diff x).mul hu_diff).congr_of_eventuallyEq (hg_ev_in x hx)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hg_ev_out x hx)
  have hg_partialD : ∀ x, partialD i g x = dg1 x + dg2 x := by
    intro x
    by_cases hx : x ∈ D.Ω
    · have hu_diff : DifferentiableAt ℝ u x := (hu x hx).1.differentiableAt
      have hfd : fderiv ℝ g x = fderiv ℝ (fun y => A y * u y) x :=
        (hg_ev_in x hx).fderiv_eq
      change fderiv ℝ g x (basis3 i) = _
      rw [hfd]
      have hmul := partialD_mul i (hA_diff x) hu_diff
      change partialD i (fun y => A y * u y) x = _
      rw [hmul]
      simp only [dg1, dg2, hx, ite_true, partialD, (hu x hx).2]
    · have hfd : fderiv ℝ g x = 0 := by
        simpa [fderiv_const] using (hg_ev_out x hx).fderiv_eq
      change fderiv ℝ g x (basis3 i) = _
      rw [hfd]
      simp [dg1, dg2, hx]
  have hdg1_cont : Continuous dg1 := continuous_ext_mul hA'_cont ((tsupport_partialD_subset i A).trans hA.2.2) hu_cont
  have hdg2_cont : Continuous dg2 := continuous_ext_mul hA_cont hA.2.2 hdu_cont
  have hsupp_ext : ∀ {B f : Vec3 → ℝ}, HasCompactSupport B →
      HasCompactSupport (fun x => if x ∈ D.Ω then B x * f x else 0) := by
    intro B f hB
    refine hB.mono' fun x hx => ?_
    rw [Function.mem_support] at hx
    apply subset_tsupport B
    rw [Function.mem_support]
    by_cases hxΩ : x ∈ D.Ω
    · simp only [hxΩ, ite_true] at hx; exact left_ne_zero_of_mul hx
    · simp only [hxΩ, ite_false] at hx; exact absurd rfl hx
  have hg_supp : HasCompactSupport g := hsupp_ext hA.2.1
  have hdg1_int : Integrable dg1 volume :=
    hdg1_cont.integrable_of_hasCompactSupport (hsupp_ext (hasCompactSupport_partialD hA.2.1 i))
  have hdg2_int : Integrable dg2 volume := hdg2_cont.integrable_of_hasCompactSupport (hsupp_ext hA.2.1)
  have h0 := integral_partialD_eq_zero i hg_diff
    (by have : partialD i g = fun x => dg1 x + dg2 x := funext hg_partialD; rw [this]; exact hdg1_cont.add hdg2_cont)
    hg_supp
  have hsplit : ∫ x : Vec3, partialD i g x = (∫ x : Vec3, dg1 x) + (∫ x : Vec3, dg2 x) := by
    have : partialD i g = fun x => dg1 x + dg2 x := funext hg_partialD
    rw [this, integral_add hdg1_int hdg2_int]
  rw [hsplit] at h0
  have heq1 : ∫ x : Vec3, dg1 x = ∫ x in D.Ω, partialD i A x * u x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D.Ω) (fun x hx => by simp [dg1, hx])]
    exact setIntegral_congr_fun D.measurableSet fun x hx => by simp [dg1, hx]
  have heq2 : ∫ x : Vec3, dg2 x = ∫ x in D.Ω, A x * du x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D.Ω) (fun x hx => by simp [dg2, hx])]
    exact setIntegral_congr_fun D.measurableSet fun x hx => by simp [dg2, hx]
  rw [heq1, heq2] at h0
  linarith

/-! ## 3. The Three Core PDE Identities on `C_c^∞(D.Ω)` -/

/-- **Identity 1 (`hess_lapl_isometry` on `C_c^∞(D.Ω)`):**
For every `φ ∈ C_c^∞(D.Ω)`, `∫_Ω |∇²φ|_F² = ∫_Ω (Δφ)²`. -/
theorem hess_lapl_isometry_ccInf {D : BoundedDomain} {φ : Vec3 → ℝ} (hφ : IsCcInf D φ) :
    ∫ x in D.Ω, frobNormSq (hess3 φ x) = ∫ x in D.Ω, (lapl3 φ x) ^ 2 := by
  have hzero_frob : ∀ x ∉ D.Ω, frobNormSq (hess3 φ x) = 0 := by
    intro x hx
    have hnot : ∀ i j : Fin 3, x ∉ tsupport (partialD i (partialD j φ)) := fun i j hmem =>
      hx (((tsupport_partialD_subset i _).trans (tsupport_partialD_subset j _)).trans hφ.2.2 hmem)
    simp only [frobNormSq, frobInner, hess3, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [image_eq_zero_of_notMem_tsupport (hnot i j)]
  have hzero_lapl : ∀ x ∉ D.Ω, (lapl3 φ x) ^ 2 = 0 := by
    intro x hx
    have hnot : ∀ i : Fin 3, x ∉ tsupport (partialD i (partialD i φ)) := fun i hmem =>
      hx (((tsupport_partialD_subset i _).trans (tsupport_partialD_subset i _)).trans hφ.2.2 hmem)
    have h0 : lapl3 φ x = 0 := Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (hnot i)
    simp [h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_frob,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_lapl]
  have hint_ij : ∀ i j : Fin 3,
      Integrable (fun x => partialD i (partialD j φ) x * partialD i (partialD j φ) x) volume :=
    fun i j => (((hφ.partialD j).partialD i).1.continuous.mul
      ((hφ.partialD j).partialD i).1.continuous).integrable_of_hasCompactSupport
      ((hφ.partialD j).partialD i).2.1.mul_right
  have hint_ii_jj : ∀ i j : Fin 3,
      Integrable (fun x => partialD j (partialD j φ) x * partialD i (partialD i φ) x) volume :=
    fun i j => (((hφ.partialD j).partialD j).1.continuous.mul
      ((hφ.partialD i).partialD i).1.continuous).integrable_of_hasCompactSupport
      ((hφ.partialD j).partialD j).2.1.mul_right
  have hlhs : ∫ x : Vec3, frobNormSq (hess3 φ x) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec3, partialD i (partialD j φ) x * partialD i (partialD j φ) x := by
    unfold frobNormSq frobInner hess3
    simp only [Matrix.of_apply]
    rw [integral_fin3_sum fun i => integrable_fin3_sum fun j => hint_ij i j]
    exact Finset.sum_congr rfl fun i _ => integral_fin3_sum fun j => hint_ij i j
  have hrhs : ∫ x : Vec3, (lapl3 φ x) ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : Vec3, partialD j (partialD j φ) x * partialD i (partialD i φ) x := by
    have hpt : (fun x => (lapl3 φ x) ^ 2) =
        fun x => ∑ i : Fin 3, ∑ j : Fin 3, partialD j (partialD j φ) x * partialD i (partialD i φ) x := by
      ext x
      simp only [lapl3, Fin.sum_univ_three]
      ring
    rw [hpt, integral_fin3_sum fun i => integrable_fin3_sum fun j => hint_ii_jj i j]
    exact Finset.sum_congr rfl fun i _ => integral_fin3_sum fun j => hint_ii_jj i j
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hstep1 := integral_partialD_mul_eq_neg i
    (f := partialD j φ) (h := partialD i (partialD j φ))
    (fun x => (hφ.partialD j).1.differentiable (by simp) x)
    (fun x => ((hφ.partialD j).partialD i).1.differentiable (by simp) x)
    (((hφ.partialD j).partialD i).1.continuous)
    ((((hφ.partialD j).partialD i).partialD i).1.continuous)
    (Or.inl (hφ.partialD j).2.1)
  have hschwarz : ∀ x, partialD i (partialD i (partialD j φ)) x =
      partialD j (partialD i (partialD i φ)) x := by
    intro x
    have hinner : partialD i (partialD j φ) = partialD j (partialD i φ) :=
      funext fun y => partialD_comm hφ.1 i j y
    rw [hinner]
    exact partialD_comm (hφ.partialD i).1 i j x
  have hstep3 := integral_partialD_mul_eq_neg j
    (f := partialD j φ) (h := partialD i (partialD i φ))
    (fun x => (hφ.partialD j).1.differentiable (by simp) x)
    (fun x => ((hφ.partialD i).partialD i).1.differentiable (by simp) x)
    (((hφ.partialD j).partialD j).1.continuous)
    ((((hφ.partialD i).partialD i).partialD j).1.continuous)
    (Or.inl (hφ.partialD j).2.1)
  rw [hstep1, hstep3]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hschwarz x])

/-- **3D Poincaré inequality for any `f ∈ C_c^∞(D.Ω)`:**
if `∀ x ∈ D.Ω, ‖x‖ < M` (`M > 0`), then `∫_Ω f² ≤ (2M)² ∫_Ω (∂₀ f)²`. -/
lemma poincare_first_order_ccInf {D : BoundedDomain} {M : ℝ} (hM : 0 < M)
    (hsub : ∀ x ∈ D.Ω, ‖x‖ < M) {f : Vec3 → ℝ} (hf : IsCcInf D f) :
    ∫ x in D.Ω, (f x) ^ 2 ≤ (2 * M) ^ 2 * ∫ x in D.Ω, (partialD 0 f x) ^ 2 := by
  have hz1 : ∀ x ∉ D.Ω, (f x) ^ 2 = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun hmem => hx (hf.2.2 hmem))]
  have hz2 : ∀ x ∉ D.Ω, (partialD 0 f x) ^ 2 = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun hmem => hx ((tsupport_partialD_subset 0 f).trans hf.2.2 hmem))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  have hsupp_sq : ∀ {g : Vec3 → ℝ}, HasCompactSupport g → HasCompactSupport (fun x => (g x) ^ 2) := by
    intro g hg
    have heq : (fun x => (g x) ^ 2) = g * g := funext fun x => sq (g x)
    rw [heq]
    exact hg.mul_right
  have hi1 : Integrable (fun x => (f x) ^ 2) volume :=
    (hf.1.continuous.pow 2).integrable_of_hasCompactSupport (hsupp_sq hf.2.1)
  have hi2 : Integrable (fun x => (partialD 0 f x) ^ 2) volume :=
    ((hf.partialD 0).1.continuous.pow 2).integrable_of_hasCompactSupport (hsupp_sq (hf.partialD 0).2.1)
  rw [integral_vec3_eq_iterated 0 hi1, integral_vec3_eq_iterated 0 hi2, ← integral_const_mul]
  have hdom1 : Integrable (fun y : Fin 2 → ℝ => ∫ t : ℝ, (f (insert3 0 t y)) ^ 2) volume := by
    let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have hem : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have hcomp : Integrable (fun p : ℝ × (Fin 2 → ℝ) => (f (e p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hem.integrable_comp_emb e.measurableEmbedding).mpr hi1
    exact hcomp.integral_prod_right
  have hdom2 : Integrable (fun y : Fin 2 → ℝ => (2 * M) ^ 2 * ∫ t : ℝ, (partialD 0 f (insert3 0 t y)) ^ 2) volume := by
    let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have hem : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have hcomp : Integrable (fun p : ℝ × (Fin 2 → ℝ) => (partialD 0 f (e p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hem.integrable_comp_emb e.measurableEmbedding).mpr hi2
    exact hcomp.integral_prod_right.const_mul _
  refine integral_mono hdom1 hdom2 fun y => ?_
  let gy : ℝ → ℝ := fun t => f (insert3 0 t y)
  have hgy_deriv : ∀ t, deriv gy t = partialD 0 f (insert3 0 t y) :=
    fun t => (hasDerivAt_comp_insert3 0 y t (hf.1.differentiable (by simp) _)).deriv
  have hgy_diff : ∀ t, DifferentiableAt ℝ gy t :=
    fun t => (hasDerivAt_comp_insert3 0 y t (hf.1.differentiable (by simp) _)).differentiableAt
  have hgy'_cont : Continuous (deriv gy) := by
    have heq : deriv gy = fun t => partialD 0 f (insert3 0 t y) := funext hgy_deriv
    rw [heq]
    exact (hf.partialD 0).1.continuous.comp (continuous_insert3 0 y)
  have hgy_supp : ∀ t : ℝ, M ≤ |t| → gy t = 0 := by
    intro t ht
    refine image_eq_zero_of_notMem_tsupport (f := f) fun hmem => ?_
    have hxΩ : insert3 0 t y ∈ D.Ω := hf.2.2 hmem
    have hlt : ‖insert3 0 t y‖ < M := hsub _ hxΩ
    have hti : |t| ≤ ‖insert3 0 t y‖ := by
      simpa [insert3, Real.norm_eq_abs, Fin.insertNth_apply_same] using
        norm_le_pi_norm (insert3 0 t y) 0
    linarith
  have h1d := integral_sq_le_poincare_1d hM hgy_diff hgy'_cont hgy_supp
  have hrew : (fun t : ℝ => (deriv gy t) ^ 2) = fun t : ℝ => (partialD 0 f (insert3 0 t y)) ^ 2 :=
    funext fun t => by rw [hgy_deriv t]
  rw [hrew] at h1d
  exact h1d

/-- **Identity 2 (`poincare_H02` on `C_c^∞(D.Ω)`):**
On every bounded open `D.Ω`, there exists `cP > 0` such that for all `φ ∈ C_c^∞(D.Ω)`,
`cP * (∫_Ω φ² + ∫_Ω |∇φ|² + ∫_Ω |∇²φ|_F²) ≤ ∫_Ω (Δφ)²`. -/
theorem poincare_H02_ccInf (D : BoundedDomain) :
    ∃ cP : ℝ, 0 < cP ∧ ∀ φ : Vec3 → ℝ, IsCcInf D φ →
      cP * (∫ x in D.Ω, ((φ x) ^ 2 + normSq3 (grad3 φ x) + frobNormSq (hess3 φ x))) ≤
        ∫ x in D.Ω, (lapl3 φ x) ^ 2 := by
  obtain ⟨M₀, hM₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : Vec3) |>.mp D.isBounded
  set M : ℝ := max M₀ 0 + 1
  have hM : 0 < M := by positivity
  have hsub : ∀ x ∈ D.Ω, ‖x‖ < M := fun x hx => by
    have hle : ‖x‖ ≤ M₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ hx
    have : M₀ < M := by simp only [M]; linarith [le_max_left M₀ 0]
    linarith
  set K : ℝ := (2 * M) ^ 2
  have hK_nn : 0 ≤ K := sq_nonneg _
  set C : ℝ := K ^ 2 + K + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨1 / C, one_div_pos.mpr hC_pos, fun φ hφ => ?_⟩
  have hint_sq : ∀ {g : Vec3 → ℝ}, IsCcInf D g →
      Integrable (fun x => (g x) ^ 2) (volume.restrict D.Ω) := fun hg =>
    ((hg.1.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using hg.2.1.mul_right (f' := _))).integrableOn
  have hgrad_int : Integrable (fun x => normSq3 (grad3 φ x)) (volume.restrict D.Ω) := by
    unfold normSq3 dot3 grad3
    exact integrable_fin3_sum fun i => by simpa [sq] using hint_sq (hφ.partialD i)
  have hhess_int : Integrable (fun x => frobNormSq (hess3 φ x)) (volume.restrict D.Ω) := by
    unfold frobNormSq frobInner hess3
    simp only [Matrix.of_apply]
    exact integrable_fin3_sum fun i => integrable_fin3_sum fun j => by
      simpa [sq] using hint_sq ((hφ.partialD j).partialD i)
  have h0 : ∫ x in D.Ω, (φ x) ^ 2 ≤ K * ∫ x in D.Ω, normSq3 (grad3 φ x) := by
    have h1 := poincare_first_order_ccInf hM hsub hφ
    have h2 : ∫ x in D.Ω, (partialD 0 φ x) ^ 2 ≤ ∫ x in D.Ω, normSq3 (grad3 φ x) := by
      refine setIntegral_mono_on (hint_sq (hφ.partialD 0)) hgrad_int D.measurableSet fun x _ => ?_
      simp only [normSq3, dot3, grad3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (partialD 1 φ x), sq_nonneg (partialD 2 φ x)]
    nlinarith
  have h1 : ∫ x in D.Ω, normSq3 (grad3 φ x) ≤ K * ∫ x in D.Ω, frobNormSq (hess3 φ x) := by
    have hgrad_sum : ∫ x in D.Ω, normSq3 (grad3 φ x) =
        ∑ k : Fin 3, ∫ x in D.Ω, (partialD k φ x) ^ 2 := by
      unfold normSq3 dot3 grad3
      rw [integral_fin3_sum fun k => by simpa [sq] using hint_sq (hφ.partialD k)]
      exact Finset.sum_congr rfl fun k _ => by simp [sq]
    have hsum_le : ∑ k : Fin 3, ∫ x in D.Ω, (partialD k φ x) ^ 2 ≤
        K * ∑ k : Fin 3, ∫ x in D.Ω, (partialD 0 (partialD k φ) x) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => poincare_first_order_ccInf hM hsub (hφ.partialD k)
    have hhess_ge : ∑ k : Fin 3, ∫ x in D.Ω, (partialD 0 (partialD k φ) x) ^ 2 ≤
        ∫ x in D.Ω, frobNormSq (hess3 φ x) := by
      rw [← integral_fin3_sum fun k => hint_sq ((hφ.partialD k).partialD 0)]
      refine setIntegral_mono_on (integrable_fin3_sum fun k => hint_sq ((hφ.partialD k).partialD 0))
        hhess_int D.measurableSet fun x _ => ?_
      simp only [frobNormSq, frobInner, hess3, Matrix.of_apply, Fin.sum_univ_three]
      nlinarith [sq_nonneg (partialD 1 (partialD 0 φ) x), sq_nonneg (partialD 1 (partialD 1 φ) x),
        sq_nonneg (partialD 1 (partialD 2 φ) x), sq_nonneg (partialD 2 (partialD 0 φ) x),
        sq_nonneg (partialD 2 (partialD 1 φ) x), sq_nonneg (partialD 2 (partialD 2 φ) x)]
    rw [hgrad_sum]
    nlinarith
  have hiso := hess_lapl_isometry_ccInf hφ
  have h12_int : Integrable (fun x => (φ x) ^ 2 + normSq3 (grad3 φ x)) (volume.restrict D.Ω) :=
    (hint_sq hφ).add hgrad_int
  have hsplit : ∫ x in D.Ω, ((φ x) ^ 2 + normSq3 (grad3 φ x) + frobNormSq (hess3 φ x)) =
      (∫ x in D.Ω, (φ x) ^ 2) + (∫ x in D.Ω, normSq3 (grad3 φ x)) +
      (∫ x in D.Ω, frobNormSq (hess3 φ x)) := by
    rw [integral_add h12_int hhess_int, integral_add (hint_sq hφ) hgrad_int]
  rw [hsplit, ← hiso]
  have htot : (∫ x in D.Ω, (φ x) ^ 2) + (∫ x in D.Ω, normSq3 (grad3 φ x)) +
      (∫ x in D.Ω, frobNormSq (hess3 φ x)) ≤ C * ∫ x in D.Ω, frobNormSq (hess3 φ x) := by
    simp only [C]; nlinarith
  rw [one_div, inv_mul_le_iff₀ hC_pos]
  linarith

/-- **Identity 3 (`ibp_testFun_beltrami` on `C_c^∞(D.Ω)` against any `C¹(D.Ω)` displacement `(u, J)`):**
`∫_Ω ((Δφ)I - ∇²φ) : symmPart(J) = 0`. -/
theorem ibp_beltrami_ccInf_c1 {D : BoundedDomain} {φ : Vec3 → ℝ} (hφ : IsCcInf D φ)
    {u : Vec3 → Vec3} {J : Vec3 → Mat3}
    (hu : ∀ x ∈ D.Ω, HasFDerivAt u (matToCLM (J x)) x)
    (hJcont : ContinuousOn J D.Ω) :
    ∫ x in D.Ω, frobInner (matTrace (hess3 φ x) • (1 : Mat3) - hess3 φ x) (symmPart (J x)) = 0 := by
  classical
  let B : Fin 3 → Fin 3 → Vec3 → ℝ :=
    fun i j x => (matTrace (hess3 φ x) • (1 : Mat3) - hess3 φ x) i j
  have hB_ccInf : ∀ i j : Fin 3, IsCcInf D (B i j) := by
    intro i j
    have hpt : B i j = fun x =>
        (if i = j then lapl3 φ x else 0) - partialD i (partialD j φ) x := by
      ext x
      simp only [B, matTrace_hess3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have h1 : hess3 φ x i j = partialD i (partialD j φ) x := rfl
      rw [h1]
      split_ifs <;> simp
    rw [hpt]
    have hlapl : IsCcInf D (lapl3 φ) := by
      have h0 : lapl3 φ = partialD 0 (partialD 0 φ) + partialD 1 (partialD 1 φ) +
          partialD 2 (partialD 2 φ) := by
        ext x; simp [lapl3, Fin.sum_univ_three]
      rw [h0]
      exact (((hφ.partialD 0).partialD 0).add ((hφ.partialD 1).partialD 1)).add ((hφ.partialD 2).partialD 2)
    have hsub_cc : ∀ {f g : Vec3 → ℝ}, IsCcInf D f → IsCcInf D g → IsCcInf D (fun x => f x - g x) := by
      intro f g hf hg
      have heq : (fun x => f x - g x) = f + (-1 : ℝ) • g := by ext x; simp [sub_eq_add_neg]
      rw [heq]
      exact hf.add (hg.smul (-1))
    by_cases hij : i = j
    · subst hij
      simpa only [ite_true] using hsub_cc hlapl ((hφ.partialD i).partialD i)
    · simpa only [hij, ite_false, Pi.zero_apply] using hsub_cc (IsCcInf.zero D) ((hφ.partialD j).partialD i)
  have hB_symm : ∀ x i j, B i j x = B j i x := by
    intro x i j
    have hsym := hess3_isSymm hφ.1 x
    have hij : hess3 φ x j i = hess3 φ x i j := by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun hsym i) j
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hij]
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h; simp [h, h']
  have hpt_eq : (fun x => frobInner (matTrace (hess3 φ x) • (1 : Mat3) - hess3 φ x) (symmPart (J x))) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, B i j x * J x i j := by
    ext x
    simp only [frobInner, symmPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, Fin.sum_univ_three]
    have h01 := hB_symm x 0 1
    have h02 := hB_symm x 0 2
    have h12 := hB_symm x 1 2
    change B 0 0 x * (1 / 2 * (J x 0 0 + J x 0 0)) + B 0 1 x * (1 / 2 * (J x 0 1 + J x 1 0)) +
        B 0 2 x * (1 / 2 * (J x 0 2 + J x 2 0)) +
      (B 1 0 x * (1 / 2 * (J x 1 0 + J x 0 1)) + B 1 1 x * (1 / 2 * (J x 1 1 + J x 1 1)) +
        B 1 2 x * (1 / 2 * (J x 1 2 + J x 2 1))) +
      (B 2 0 x * (1 / 2 * (J x 2 0 + J x 0 2)) + B 2 1 x * (1 / 2 * (J x 2 1 + J x 1 2)) +
        B 2 2 x * (1 / 2 * (J x 2 2 + J x 2 2))) =
      B 0 0 x * J x 0 0 + B 0 1 x * J x 0 1 + B 0 2 x * J x 0 2 +
      (B 1 0 x * J x 1 0 + B 1 1 x * J x 1 1 + B 1 2 x * J x 1 2) +
      (B 2 0 x * J x 2 0 + B 2 1 x * J x 2 1 + B 2 2 x * J x 2 2)
    rw [← h01, ← h02, ← h12]
    ring
  have hu_comp : ∀ (i j : Fin 3) (x : Vec3), x ∈ D.Ω →
      HasFDerivAt (fun y => u y i) (fderiv ℝ (fun y => u y i) x) x ∧
      fderiv ℝ (fun y => u y i) x (basis3 j) = J x i j := by
    intro i j x hx
    have hfi : HasFDerivAt (fun y => u y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (matToCLM (J x))) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hu x hx)
    refine ⟨by rw [hfi.fderiv]; exact hfi, ?_⟩
    rw [hfi.fderiv]
    simp [basis3, matToCLM]
  have hu_cont : ∀ i : Fin 3, ContinuousOn (fun x => u x i) D.Ω := fun i =>
    fun x hx => ((hu_comp i 0 x hx).1.continuousAt).continuousWithinAt
  have hJent_cont : ∀ i j : Fin 3, ContinuousOn (fun x => J x i j) D.Ω :=
    fun i j => (continuousOn_pi.mp ((continuousOn_pi.mp hJcont) i)) j
  have hint_prod : ∀ {A f : Vec3 → ℝ}, IsCcInf D A → ContinuousOn f D.Ω →
      Integrable (fun x => A x * f x) (volume.restrict D.Ω) := by
    intro A f hA hf
    let extF : Vec3 → ℝ := fun x => if x ∈ D.Ω then A x * f x else 0
    have hcont : Continuous extF := continuous_ext_mul hA.1.continuous hA.2.2 hf
    have hsupp : HasCompactSupport extF := hA.2.1.mono' fun x hx => by
      rw [Function.mem_support] at hx
      apply subset_tsupport A
      rw [Function.mem_support]
      by_cases hxΩ : x ∈ D.Ω
      · simp only [extF, hxΩ, ite_true] at hx; exact left_ne_zero_of_mul hx
      · simp only [extF, hxΩ, ite_false] at hx; exact absurd rfl hx
    have hint_ext : Integrable extF (volume.restrict D.Ω) :=
      (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
    exact hint_ext.congr (by
      filter_upwards [ae_restrict_mem D.measurableSet] with x hx; simp [extF, hx])
  rw [hpt_eq, integral_fin3_sum fun i =>
      integrable_fin3_sum fun j => hint_prod (hB_ccInf i j) (hJent_cont i j)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_fin3_sum fun j => hint_prod (hB_ccInf i j) (hJent_cont i j)]
  have hibp_j : ∀ j : Fin 3,
      ∫ x in D.Ω, B i j x * J x i j = - ∫ x in D.Ω, partialD j (B i j) x * u x i :=
    fun j => setIntegral_mul_partialD_eq_neg j (hB_ccInf i j)
      (fun x hx => hu_comp i j x hx) (hu_cont i) (hJent_cont i j)
  simp_rw [hibp_j]
  rw [Finset.sum_neg_distrib, neg_eq_zero,
    ← integral_fin3_sum fun j => hint_prod ((hB_ccInf i j).partialD j) (hu_cont i)]
  have hdiv_zero : ∀ x : Vec3, ∑ j : Fin 3, partialD j (B i j) x * u x i = 0 := by
    intro x
    rw [← Finset.sum_mul]
    suffices h : ∑ j : Fin 3, partialD j (B i j) x = 0 by rw [h, zero_mul]
    have hterm : ∀ j : Fin 3, partialD j (B i j) x =
        (if i = j then ∑ k : Fin 3, partialD j (partialD k (partialD k φ)) x else 0) -
        partialD j (partialD i (partialD j φ)) x := by
      intro j
      have hpt : B i j = (if i = j then lapl3 φ else 0) + (-1 : ℝ) • partialD i (partialD j φ) := by
        ext y
        simp only [B, matTrace_hess3, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Pi.add_apply, Pi.smul_apply]
        have h1 : hess3 φ y i j = partialD i (partialD j φ) y := rfl
        rw [h1]
        split_ifs <;> simp [sub_eq_add_neg]
      have hdiff1 : DifferentiableAt ℝ (if i = j then lapl3 φ else 0) x := by
        split_ifs
        · have h0 : lapl3 φ = partialD 0 (partialD 0 φ) + partialD 1 (partialD 1 φ) +
              partialD 2 (partialD 2 φ) := by ext y; simp [lapl3, Fin.sum_univ_three]
          rw [h0]
          exact (((((hφ.partialD 0).partialD 0).1.add ((hφ.partialD 1).partialD 1).1).add
            ((hφ.partialD 2).partialD 2).1).differentiable (by simp) x)
        · exact differentiableAt_const 0
      have hdiff2 : DifferentiableAt ℝ ((-1 : ℝ) • partialD i (partialD j φ)) x :=
        (contDiff_const.smul ((hφ.partialD j).partialD i).1).differentiable (by simp) x
      rw [hpt, partialD_add j hdiff1 hdiff2,
        partialD_smul (-1) j (((hφ.partialD j).partialD i).1.differentiable (by simp) x)]
      have hlapl_d : partialD j (if i = j then lapl3 φ else 0) x =
          if i = j then ∑ k : Fin 3, partialD j (partialD k (partialD k φ)) x else 0 := by
        split_ifs
        · have h0 : lapl3 φ = partialD 0 (partialD 0 φ) + partialD 1 (partialD 1 φ) +
              partialD 2 (partialD 2 φ) := by ext y; simp [lapl3, Fin.sum_univ_three]
          have hd01 : DifferentiableAt ℝ (partialD 0 (partialD 0 φ) + partialD 1 (partialD 1 φ)) x :=
            (((hφ.partialD 0).partialD 0).1.add ((hφ.partialD 1).partialD 1).1).differentiable (by simp) x
          have hd2 : DifferentiableAt ℝ (partialD 2 (partialD 2 φ)) x :=
            ((hφ.partialD 2).partialD 2).1.differentiable (by simp) x
          rw [h0, partialD_add j hd01 hd2,
            partialD_add j
              (((hφ.partialD 0).partialD 0).1.differentiable (by simp) x)
              (((hφ.partialD 1).partialD 1).1.differentiable (by simp) x)]
          simp [Fin.sum_univ_three]
        · exact partialD_zero j x
      rw [hlapl_d]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hleft : ∑ j : Fin 3, (if i = j then ∑ k : Fin 3, partialD j (partialD k (partialD k φ)) x else 0) =
        ∑ k : Fin 3, partialD i (partialD k (partialD k φ)) x := by
      simp
    rw [hleft, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact partialD_comm (hφ.partialD k).1 i k x
  simp [hdiv_zero]

/-! ## 4. Concrete Hilbert Space `H₀²(Ω)` inside `L²(Ω; ℝ¹⁰)` and Internal `H02BeltramiSetup` -/

/-- Internal packaged interface of the proved `H₀²(Ω)` Beltrami–Sobolev identities,
instantiated concretely by `mkH02BeltramiSetup D E` (not exposed in any public theorem signature). -/
structure H02BeltramiSetup (D : BoundedDomain) (E : ElasticSobolevSetup D) where
  H02 : Type*
  [instNormedAddCommGroup : NormedAddCommGroup H02]
  [instInnerProductSpace : InnerProductSpace ℝ H02]
  [instCompleteSpace : CompleteSpace H02]
  TestFun : Submodule ℝ H02
  dense_testFun : Dense (TestFun : Set H02)
  hess : H02 →ₗ[ℝ] (Vec3 → Mat3)
  hess_symm : ∀ (ψ : H02) (x : Vec3), (hess ψ x).IsSymm
  hess_aestronglyMeasurable : ∀ (ψ : H02) (i j : Fin 3),
    AEStronglyMeasurable (fun x => hess ψ x i j) (volume.restrict D.Ω)
  hess_sq_integrable : ∀ ψ : H02,
    Integrable (fun x => frobNormSq (hess ψ x)) (volume.restrict D.Ω)
  laplL2 : H02 →L[ℝ] L2Dom D.Ω
  laplL2_ae : ∀ ψ : H02, (laplL2 ψ : Vec3 → ℝ) =ᵐ[volume.restrict D.Ω] (fun x => matTrace (hess ψ x))
  hess_lapl_isometry : ∀ ψ : H02,
    ∫ x in D.Ω, frobNormSq (hess ψ x) = ‖laplL2 ψ‖ ^ 2
  poincare_H02 : ∃ cP : ℝ, 0 < cP ∧ ∀ ψ : H02, cP * ‖ψ‖ ^ 2 ≤ ‖laplL2 ψ‖ ^ 2
  grad_in_H1 : ∀ ψ : H02, ∃ u : E.V, ∀ᵐ x ∂(volume.restrict D.Ω), E.symmGrad u x = hess ψ x
  ibp_testFun_beltrami : ∀ (φ : H02), φ ∈ TestFun → ∀ v : E.V,
    ∫ x in D.Ω, frobInner (matTrace (hess φ x) • (1 : Mat3) - hess φ x) (E.symmGrad v x) = 0

attribute [instance] H02BeltramiSetup.instNormedAddCommGroup
  H02BeltramiSetup.instInnerProductSpace H02BeltramiSetup.instCompleteSpace

def harmonicBergmanInternal {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) : Submodule ℝ (L2Dom D.Ω) where
  carrier := { h | ∀ φ : H.H02, φ ∈ H.TestFun → inner ℝ h (H.laplL2 φ) = 0 }
  add_mem' {h₁ h₂} hh₁ hh₂ φ hφ := by
    rw [inner_add_left, hh₁ φ hφ, hh₂ φ hφ, add_zero]
  zero_mem' φ _ := inner_zero_left _
  smul_mem' r {h} hh φ hφ := by
    rw [inner_smul_left, conj_trivial, hh φ hφ, mul_zero]

lemma jet10ToHess_symm (w : Jet10) : (jet10ToHess w).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jet10ToHess]

lemma jet10ToHess_add (u v : Jet10) : jet10ToHess (u + v) = jet10ToHess u + jet10ToHess v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jet10ToHess, mul_add]

lemma jet10ToHess_smul (r : ℝ) (v : Jet10) : jet10ToHess (r • v) = r • jet10ToHess v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jet10ToHess] <;> ring

lemma matTrace_jet10ToHess (w : Jet10) : matTrace (jet10ToHess w) = jet10ToLaplCLM w := by
  simp [matTrace, jet10ToHess, jet10ToLaplCLM, Fin.sum_univ_three]

lemma jet10ToHess_frobNormSq (w : Jet10) :
    frobNormSq (jet10ToHess w) =
      (w 4) ^ 2 + (w 5) ^ 2 + (w 6) ^ 2 + (w 7) ^ 2 + (w 8) ^ 2 + (w 9) ^ 2 := by
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [frobNormSq, frobInner, jet10ToHess, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h7 : ((Real.sqrt 2)⁻¹ * w 7) * ((Real.sqrt 2)⁻¹ * w 7) = (1 / 2 : ℝ) * (w 7) ^ 2 := by nlinarith
  have h8 : ((Real.sqrt 2)⁻¹ * w 8) * ((Real.sqrt 2)⁻¹ * w 8) = (1 / 2 : ℝ) * (w 8) ^ 2 := by nlinarith
  have h9 : ((Real.sqrt 2)⁻¹ * w 9) * ((Real.sqrt 2)⁻¹ * w 9) = (1 / 2 : ℝ) * (w 9) ^ 2 := by nlinarith
  linarith

lemma jet10ToHess_jet10Of {φ : Vec3 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec3) :
    jet10ToHess (jet10Of φ x) = hess3 φ x := by
  have h10 := partialD_comm hφ 1 0 x
  have h20 := partialD_comm hφ 2 0 x
  have h21 := partialD_comm hφ 2 1 x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jet10ToHess, jet10Of, hess3, h10, h20, h21]

lemma jet10Of_norm_sq {φ : Vec3 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec3) :
    ‖jet10Of φ x‖ ^ 2 = (φ x) ^ 2 + normSq3 (grad3 φ x) + frobNormSq (hess3 φ x) := by
  have hnorm : ‖jet10Of φ x‖ ^ 2 = ∑ k : Fin 10, (jet10Of φ x k) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [hnorm, ← jet10ToHess_jet10Of hφ x, jet10ToHess_frobNormSq]
  have hsum10 : ∀ f : Fin 10 → ℝ, ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    intro f
    have : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [this]
    simp [add_assoc]
  rw [hsum10]
  have hc0 : jet10Of φ x 0 = φ x := rfl
  have hc1 : jet10Of φ x 1 = partialD 0 φ x := rfl
  have hc2 : jet10Of φ x 2 = partialD 1 φ x := rfl
  have hc3 : jet10Of φ x 3 = partialD 2 φ x := rfl
  simp only [Fin.sum_univ_three, normSq3, dot3, grad3, hc0, hc1, hc2, hc3]
  ring

lemma jet10Of_memLp {D : BoundedDomain} {φ : Vec3 → ℝ} (hφ : IsCcInf D φ) :
    MemLp (jet10Of φ) 2 (volume.restrict D.Ω) := by
  have hcont : Continuous (jet10Of φ) := by
    have hcoord : ∀ k : Fin 10, Continuous (fun x => jet10Of φ x k) := by
      intro k
      fin_cases k
      · exact hφ.1.continuous
      · exact (hφ.partialD 0).1.continuous
      · exact (hφ.partialD 1).1.continuous
      · exact (hφ.partialD 2).1.continuous
      · exact ((hφ.partialD 0).partialD 0).1.continuous
      · exact ((hφ.partialD 1).partialD 1).1.continuous
      · exact ((hφ.partialD 2).partialD 2).1.continuous
      · exact continuous_const.mul ((hφ.partialD 1).partialD 0).1.continuous
      · exact continuous_const.mul ((hφ.partialD 2).partialD 0).1.continuous
      · exact continuous_const.mul ((hφ.partialD 2).partialD 1).1.continuous
    exact (EuclideanSpace.equiv (Fin 10) ℝ).symm.continuous.comp (continuous_pi hcoord)
  have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  obtain ⟨M, hM⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem D.measurableSet] with x hx
  exact hM x (subset_closure hx)

/-- Pointwise-linear `L²`-representative on `Lp Jet10 2 (volume.restrict D.Ω)`. -/
noncomputable def lpJet10Rep (D : BoundedDomain) :
    Lp Jet10 2 (volume.restrict D.Ω) →ₗ[ℝ] (Vec3 → Jet10) :=
  let b := Module.Basis.ofVectorSpace ℝ (Lp Jet10 2 (volume.restrict D.Ω))
  b.constr ℝ (fun i => (b i : Vec3 → Jet10))

lemma lpJet10Rep_ae_eq (D : BoundedDomain) (v : Lp Jet10 2 (volume.restrict D.Ω)) :
    lpJet10Rep D v =ᵐ[volume.restrict D.Ω] (v : Vec3 → Jet10) := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ (Lp Jet10 2 (volume.restrict D.Ω))
  have hsum : v = ∑ i ∈ (b.repr v).support, (b.repr v i) • b i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr v).symm
  have hstep : ∀ (s : Finset (Module.Basis.ofVectorSpaceIndex ℝ (Lp Jet10 2 (volume.restrict D.Ω))))
      (c : Module.Basis.ofVectorSpaceIndex ℝ (Lp Jet10 2 (volume.restrict D.Ω)) → ℝ),
      lpJet10Rep D (∑ i ∈ s, c i • b i) =ᵐ[volume.restrict D.Ω]
        ((∑ i ∈ s, c i • b i : Lp Jet10 2 (volume.restrict D.Ω)) : Vec3 → Jet10) := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      exact (Lp.coeFn_zero Jet10 2 (volume.restrict D.Ω)).symm
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_add, map_smul]
      have hba : lpJet10Rep D (b a) = (b a : Vec3 → Jet10) := by
        simp only [lpJet10Rep, b, Module.Basis.constr_basis]
      rw [hba]
      filter_upwards [ih, Lp.coeFn_add (c a • b a) (∑ i ∈ s, c i • b i),
        Lp.coeFn_smul (c a) (b a)] with x hih hadd hsm
      simp only [Pi.add_apply, Pi.smul_apply, hadd, hsm, hih]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  exact hstep (b.repr v).support (fun i => b.repr v i)

/-- The `C_c^∞(D.Ω)` jet submodule inside `L²(D.Ω; ℝ¹⁰)`. -/
noncomputable def ccInfJetSubmodule (D : BoundedDomain) :
    Submodule ℝ (Lp Jet10 2 (volume.restrict D.Ω)) where
  carrier := { f | ∃ (φ : Vec3 → ℝ) (hφ : IsCcInf D φ), f = (jet10Of_memLp hφ).toLp (jet10Of φ) }
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    refine ⟨φ + ψ, hφ.add hψ, ?_⟩
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_add ((jet10Of_memLp hφ).toLp _) ((jet10Of_memLp hψ).toLp _),
      MemLp.coeFn_toLp (jet10Of_memLp (hφ.add hψ)),
      MemLp.coeFn_toLp (jet10Of_memLp hφ),
      MemLp.coeFn_toLp (jet10Of_memLp hψ)] with x hadd h1 h2 h3
    rw [hadd, Pi.add_apply, h1, h2, h3]
    symm
    ext k
    have hd1 : ∀ i : Fin 3, partialD i (φ + ψ) = partialD i φ + partialD i ψ := fun i =>
      funext fun y => partialD_add i (hφ.1.differentiable (by simp) y) (hψ.1.differentiable (by simp) y)
    have hd2 : ∀ i j : Fin 3, partialD i (partialD j (φ + ψ)) x =
        partialD i (partialD j φ) x + partialD i (partialD j ψ) x := fun i j => by
      rw [hd1 j]
      exact partialD_add i ((hφ.partialD j).1.differentiable (by simp) x)
        ((hψ.partialD j).1.differentiable (by simp) x)
    fin_cases k
    · rfl
    · exact congr_fun (hd1 0) x
    · exact congr_fun (hd1 1) x
    · exact congr_fun (hd1 2) x
    · exact hd2 0 0
    · exact hd2 1 1
    · exact hd2 2 2
    · change Real.sqrt 2 * partialD 0 (partialD 1 (φ + ψ)) x =
        Real.sqrt 2 * partialD 0 (partialD 1 φ) x + Real.sqrt 2 * partialD 0 (partialD 1 ψ) x
      rw [hd2 0 1]; ring
    · change Real.sqrt 2 * partialD 0 (partialD 2 (φ + ψ)) x =
        Real.sqrt 2 * partialD 0 (partialD 2 φ) x + Real.sqrt 2 * partialD 0 (partialD 2 ψ) x
      rw [hd2 0 2]; ring
    · change Real.sqrt 2 * partialD 1 (partialD 2 (φ + ψ)) x =
        Real.sqrt 2 * partialD 1 (partialD 2 φ) x + Real.sqrt 2 * partialD 1 (partialD 2 ψ) x
      rw [hd2 1 2]; ring
  zero_mem' := by
    refine ⟨0, IsCcInf.zero D, ?_⟩
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_zero Jet10 2 (volume.restrict D.Ω),
      MemLp.coeFn_toLp (jet10Of_memLp (IsCcInf.zero D))] with x hz h1
    rw [hz, h1]
    ext k
    have hz1 : ∀ i : Fin 3, partialD i (0 : Vec3 → ℝ) = 0 := fun i => funext (partialD_zero i)
    fin_cases k <;> simp [jet10Of, hz1]
  smul_mem' := by
    rintro r _ ⟨φ, hφ, rfl⟩
    refine ⟨r • φ, hφ.smul r, ?_⟩
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_smul r ((jet10Of_memLp hφ).toLp _),
      MemLp.coeFn_toLp (jet10Of_memLp (hφ.smul r)),
      MemLp.coeFn_toLp (jet10Of_memLp hφ)] with x hsm h1 h2
    rw [hsm, Pi.smul_apply, h1, h2]
    symm
    ext k
    have hs1 : ∀ i : Fin 3, partialD i (r • φ) = r • partialD i φ := fun i =>
      funext fun y => partialD_smul r i (hφ.1.differentiable (by simp) y)
    have hs2 : ∀ i j : Fin 3, partialD i (partialD j (r • φ)) x =
        r * partialD i (partialD j φ) x := fun i j => by
      rw [hs1 j]
      exact partialD_smul r i ((hφ.partialD j).1.differentiable (by simp) x)
    fin_cases k
    · rfl
    · exact congr_fun (hs1 0) x
    · exact congr_fun (hs1 1) x
    · exact congr_fun (hs1 2) x
    · exact hs2 0 0
    · exact hs2 1 1
    · exact hs2 2 2
    · change Real.sqrt 2 * partialD 0 (partialD 1 (r • φ)) x =
        r * (Real.sqrt 2 * partialD 0 (partialD 1 φ) x)
      rw [hs2 0 1]; ring
    · change Real.sqrt 2 * partialD 0 (partialD 2 (r • φ)) x =
        r * (Real.sqrt 2 * partialD 0 (partialD 2 φ) x)
      rw [hs2 0 2]; ring
    · change Real.sqrt 2 * partialD 1 (partialD 2 (r • φ)) x =
        r * (Real.sqrt 2 * partialD 1 (partialD 2 φ) x)
      rw [hs2 1 2]; ring

lemma span_ccInfJetSet_eq (D : BoundedDomain) :
    Submodule.span ℝ (ccInfJetSet D) = ccInfJetSubmodule D := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro f ⟨φ, hφ, hf⟩
    exact ⟨φ, hφ, Lp.ext_iff.mpr (hf.trans (MemLp.coeFn_toLp (jet10Of_memLp hφ)).symm)⟩
  · rintro f ⟨φ, hφ, rfl⟩
    exact Submodule.subset_span ⟨φ, hφ, MemLp.coeFn_toLp (jet10Of_memLp hφ)⟩

/-- Continuous linear map projecting `Jet10` onto the 6 Hessian components `4..9`. -/
noncomputable def jet10ToHess6CLM : Jet10 →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![w 4, w 5, w 6, w 7, w 8, w 9]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun r v => by ext k; fin_cases k <;> simp }

lemma jet10ToHess6CLM_norm_sq (w : Jet10) :
    ‖jet10ToHess6CLM w‖ ^ 2 = frobNormSq (jet10ToHess w) := by
  have hnorm : ‖jet10ToHess6CLM w‖ ^ 2 = ∑ k : Fin 6, (jet10ToHess6CLM w k) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [hnorm, jet10ToHess_frobNormSq]
  have hsum6 : ∀ f : Fin 6 → ℝ, ∑ k : Fin 6, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    intro f
    have : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    rw [this]
    simp [add_assoc]
  rw [hsum6]
  rfl

noncomputable def hess6MapH02 (D : BoundedDomain) :
    H02Space D →L[ℝ] Lp (EuclideanSpace ℝ (Fin 6)) 2 (volume.restrict D.Ω) :=
  (jet10ToHess6CLM.compLpL 2 (volume.restrict D.Ω)).comp (Submodule.subtypeL (H02Space D))

noncomputable def hessLinH02 (D : BoundedDomain) : H02Space D →ₗ[ℝ] (Vec3 → Mat3) where
  toFun := fun ψ x => jet10ToHess (lpJet10Rep D ψ.1 x)
  map_add' := fun ψ₁ ψ₂ => by
    ext x i j
    change jet10ToHess (lpJet10Rep D (ψ₁.1 + ψ₂.1) x) i j =
      jet10ToHess (lpJet10Rep D ψ₁.1 x) i j + jet10ToHess (lpJet10Rep D ψ₂.1 x) i j
    rw [map_add, Pi.add_apply, jet10ToHess_add, Matrix.add_apply]
  map_smul' := fun r ψ => by
    ext x i j
    change jet10ToHess (lpJet10Rep D (r • ψ.1) x) i j =
      r * jet10ToHess (lpJet10Rep D ψ.1 x) i j
    rw [map_smul, Pi.smul_apply, jet10ToHess_smul, Matrix.smul_apply, smul_eq_mul]

noncomputable def testSubH02 (D : BoundedDomain) : Submodule ℝ (H02Space D) :=
  (ccInfJetSubmodule D).comap (H02Space D).subtype

lemma dense_testSubH02 (D : BoundedDomain) : Dense (testSubH02 D : Set (H02Space D)) := by
  rw [dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx' : x ∈ closure (ccInfJetSubmodule D : Set (Lp Jet10 2 (volume.restrict D.Ω))) := by
    rw [← span_ccInfJetSet_eq D]; exact hx
  rw [Metric.mem_closure_iff] at hx'
  obtain ⟨y, hy, hdist⟩ := hx' ε hε
  have hy' : y ∈ H02Space D := by
    refine Submodule.le_topologicalClosure _ ?_
    rw [span_ccInfJetSet_eq D]; exact hy
  exact ⟨⟨y, hy'⟩, hy, hdist⟩

lemma hessLinH02_norm (D : BoundedDomain) (ψ : H02Space D) :
    ∫ x in D.Ω, frobNormSq (hessLinH02 D ψ x) = ‖hess6MapH02 D ψ‖ ^ 2 := by
  have hae : (fun x => frobNormSq (hessLinH02 D ψ x)) =ᵐ[volume.restrict D.Ω]
      fun x => ‖(hess6MapH02 D ψ : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
    filter_upwards [lpJet10Rep_ae_eq D ψ.1,
      jet10ToHess6CLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) ψ.1] with x hx1 hx2
    change frobNormSq (jet10ToHess (lpJet10Rep D ψ.1 x)) = _
    rw [hx1]
    have hx2' : (hess6MapH02 D ψ : Vec3 → EuclideanSpace ℝ (Fin 6)) x =
        jet10ToHess6CLM ((ψ.1 : Vec3 → Jet10) x) := hx2
    rw [hx2', jet10ToHess6CLM_norm_sq]
  rw [integral_congr_ae hae, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)

lemma laplH02_ae_hessLin (D : BoundedDomain) (ψ : H02Space D) :
    (laplH02 D ψ : Vec3 → ℝ) =ᵐ[volume.restrict D.Ω] fun x => matTrace (hessLinH02 D ψ x) := by
  filter_upwards [lpJet10Rep_ae_eq D ψ.1,
    jet10ToLaplCLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) ψ.1] with x hx1 hx2
  change (jet10ToLaplCLM.compLpL 2 (volume.restrict D.Ω) ψ.1 : Vec3 → ℝ) x =
    matTrace (jet10ToHess (lpJet10Rep D ψ.1 x))
  rw [hx1, hx2, matTrace_jet10ToHess]

lemma hessLinH02_lapl_isometry (D : BoundedDomain) (ψ : H02Space D) :
    ∫ x in D.Ω, frobNormSq (hessLinH02 D ψ x) = ‖laplH02 D ψ‖ ^ 2 := by
  have hcont1 : Continuous (fun w : H02Space D => ‖hess6MapH02 D w‖ ^ 2) :=
    ((hess6MapH02 D).continuous.norm).pow 2
  have hcont2 : Continuous (fun w : H02Space D => ‖laplH02 D w‖ ^ 2) :=
    ((laplH02 D).continuous.norm).pow 2
  rw [hessLinH02_norm D ψ]
  refine closure_minimal (s := (testSubH02 D : Set (H02Space D))) ?_
    (isClosed_eq hcont1 hcont2) (dense_testSubH02 D ψ)
  rintro ψ₀ ⟨φ, hφ, hψ₀⟩
  change ψ₀.1 = (jet10Of_memLp hφ).toLp (jet10Of φ) at hψ₀
  rw [Set.mem_ofPred_eq, ← hessLinH02_norm D ψ₀]
  have hcoe_ψ₀ : (ψ₀.1 : Vec3 → Jet10) =ᵐ[volume.restrict D.Ω] jet10Of φ := by
    rw [hψ₀]; exact MemLp.coeFn_toLp (jet10Of_memLp hφ)
  have hae_h : (fun x => frobNormSq (hessLinH02 D ψ₀ x)) =ᵐ[volume.restrict D.Ω]
      fun x => frobNormSq (hess3 φ x) := by
    filter_upwards [lpJet10Rep_ae_eq D ψ₀.1, hcoe_ψ₀] with x hx1 hx2
    change frobNormSq (jet10ToHess (lpJet10Rep D ψ₀.1 x)) = _
    rw [hx1, hx2, jet10ToHess_jet10Of hφ.1 x]
  have hae_l : (fun x => ((laplH02 D ψ₀ : Vec3 → ℝ) x) ^ 2) =ᵐ[volume.restrict D.Ω]
      fun x => (lapl3 φ x) ^ 2 := by
    filter_upwards [laplH02_ae_hessLin D ψ₀, lpJet10Rep_ae_eq D ψ₀.1, hcoe_ψ₀] with x h1 h2 h3
    rw [h1]
    change (matTrace (jet10ToHess (lpJet10Rep D ψ₀.1 x))) ^ 2 = _
    rw [h2, h3, jet10ToHess_jet10Of hφ.1 x, matTrace_hess3]
  have hlnorm : ‖laplH02 D ψ₀‖ ^ 2 = ∫ x in D.Ω, ((laplH02 D ψ₀ : Vec3 → ℝ) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq])
  rw [integral_congr_ae hae_h, hlnorm, integral_congr_ae hae_l]
  exact hess_lapl_isometry_ccInf hφ

lemma poincare_H02_all (D : BoundedDomain) :
    ∃ cP : ℝ, 0 < cP ∧ ∀ ψ : H02Space D, cP * ‖ψ‖ ^ 2 ≤ ‖laplH02 D ψ‖ ^ 2 := by
  obtain ⟨cP, hcP, hpc⟩ := poincare_H02_ccInf D
  refine ⟨cP, hcP, fun ψ => ?_⟩
  have hcont1 : Continuous (fun w : H02Space D => cP * ‖w‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hcont2 : Continuous (fun w : H02Space D => ‖laplH02 D w‖ ^ 2) :=
    ((laplH02 D).continuous.norm).pow 2
  refine closure_minimal (s := (testSubH02 D : Set (H02Space D))) ?_
    (isClosed_le hcont1 hcont2) (dense_testSubH02 D ψ)
  rintro ψ₀ ⟨φ, hφ, hψ₀⟩
  change ψ₀.1 = (jet10Of_memLp hφ).toLp (jet10Of φ) at hψ₀
  rw [Set.mem_ofPred_eq]
  have hcoe_ψ₀ : (ψ₀.1 : Vec3 → Jet10) =ᵐ[volume.restrict D.Ω] jet10Of φ := by
    rw [hψ₀]; exact MemLp.coeFn_toLp (jet10Of_memLp hφ)
  have hnorm_ψ₀ : ‖ψ₀‖ ^ 2 = ∫ x in D.Ω, ((φ x) ^ 2 + normSq3 (grad3 φ x) + frobNormSq (hess3 φ x)) := by
    have h1 : ‖ψ₀‖ ^ 2 = ∫ x in D.Ω, ‖(ψ₀.1 : Vec3 → Jet10) x‖ ^ 2 := by
      change ‖ψ₀.1‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hcoe_ψ₀] with x hx
    rw [hx, jet10Of_norm_sq hφ.1 x]
  have hlnorm : ‖laplH02 D ψ₀‖ ^ 2 = ∫ x in D.Ω, (lapl3 φ x) ^ 2 := by
    have h1 : ‖laplH02 D ψ₀‖ ^ 2 = ∫ x in D.Ω, ((laplH02 D ψ₀ : Vec3 → ℝ) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq])
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [laplH02_ae_hessLin D ψ₀, lpJet10Rep_ae_eq D ψ₀.1, hcoe_ψ₀] with x h1' h2' h3'
    rw [h1']
    change (matTrace (jet10ToHess (lpJet10Rep D ψ₀.1 x))) ^ 2 = _
    rw [h2', h3', jet10ToHess_jet10Of hφ.1 x, matTrace_hess3]
  rw [hnorm_ψ₀, hlnorm]
  exact hpc φ hφ

/-- **Concrete Construction of `H02BeltramiSetup D E`** directly from Mathlib `v4.37.1`
and `E.dense_c1_fields` (ZERO unproved `H₀²` axioms!). -/
noncomputable def mkH02BeltramiSetup (D : BoundedDomain) (E : ElasticSobolevSetup D) :
    H02BeltramiSetup D E where
  H02 := H02Space D
  instCompleteSpace :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (ccInfJetSet D))).completeSpace_coe
  TestFun := testSubH02 D
  dense_testFun := dense_testSubH02 D
  hess := hessLinH02 D
  hess_symm := fun ψ x => jet10ToHess_symm _
  hess_aestronglyMeasurable := fun ψ i j => by
    have hcont : Continuous (fun w : Jet10 => jet10ToHess w i j) := by
      fin_cases i <;> fin_cases j <;> simp [jet10ToHess] <;> fun_prop
    exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ.1)).congr
      ((lpJet10Rep_ae_eq D ψ.1).mono fun x hx => by
        change jet10ToHess ((ψ.1 : Vec3 → Jet10) x) i j = jet10ToHess (lpJet10Rep D ψ.1 x) i j
        rw [hx])
  hess_sq_integrable := fun ψ => by
    have hae : (fun x => frobNormSq (hessLinH02 D ψ x)) =ᵐ[volume.restrict D.Ω]
        fun x => ‖(hess6MapH02 D ψ : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
      filter_upwards [lpJet10Rep_ae_eq D ψ.1,
        jet10ToHess6CLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) ψ.1] with x hx1 hx2
      change frobNormSq (jet10ToHess (lpJet10Rep D ψ.1 x)) = _
      rw [hx1]
      have hx2' : (hess6MapH02 D ψ : Vec3 → EuclideanSpace ℝ (Fin 6)) x =
          jet10ToHess6CLM ((ψ.1 : Vec3 → Jet10) x) := hx2
      rw [hx2', jet10ToHess6CLM_norm_sq]
    exact ((Lp.memLp (hess6MapH02 D ψ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (by filter_upwards [hae] with x hx; simpa [Real.rpow_two] using hx.symm)
  laplL2 := laplH02 D
  laplL2_ae := laplH02_ae_hessLin D
  hess_lapl_isometry := hessLinH02_lapl_isometry D
  poincare_H02 := poincare_H02_all D
  grad_in_H1 := by
    let hess6Map := hess6MapH02 D
    let hessLin := hessLinH02 D
    let testSub := testSubH02 D
    have hdense_test := dense_testSubH02 D
    have hhess_norm := hessLinH02_norm D
    intro ψ
    have htest_grad : ∀ ψ₀ : H02Space D, ψ₀ ∈ testSub →
        ∃ u : E.V, ∀ᵐ x ∂(volume.restrict D.Ω), E.symmGrad u x = hessLin ψ₀ x := by
      rintro ψ₀ ⟨φ, hφ, hψ₀⟩
      change ψ₀.1 = (jet10Of_memLp hφ).toLp (jet10Of φ) at hψ₀
      have hcoe_ψ₀ : (ψ₀.1 : Vec3 → Jet10) =ᵐ[volume.restrict D.Ω] jet10Of φ := by
        rw [hψ₀]; exact MemLp.coeFn_toLp (jet10Of_memLp hφ)
      have hcont : ContinuousOn (hess3 φ) (closure D.Ω) := by
        have hfull : Continuous (hess3 φ) :=
          continuous_pi fun i => continuous_pi fun j => ((hφ.partialD j).partialD i).1.continuous
        exact hfull.continuousOn
      obtain ⟨u, hu⟩ := E.contains_c1_field (grad3 φ) (hess3 φ)
        (fun x _ => hasFDerivAt_grad3 hφ.1 x) hcont
      refine ⟨u, ?_⟩
      filter_upwards [hu, lpJet10Rep_ae_eq D ψ₀.1, hcoe_ψ₀] with x hux hx1 hx2
      change E.symmGrad u x = jet10ToHess (lpJet10Rep D ψ₀.1 x)
      rw [hux, hx1, hx2, jet10ToHess_jet10Of hφ.1 x]
      ext i j
      have hsym := hess3_isSymm hφ.1 x
      have hij : hess3 φ x j i = hess3 φ x i j := by
        simpa [Matrix.IsSymm] using congr_fun (congr_fun hsym i) j
      simp [symmPart, hij]; ring
    have hmem_cl : ψ ∈ closure (testSub : Set (H02Space D)) := hdense_test ψ
    rw [Metric.mem_closure_iff] at hmem_cl
    have hex_seq : ∀ n : ℕ, ∃ w ∈ testSub, dist ψ w < 1 / ((n : ℝ) + 1) :=
      fun n => hmem_cl (1 / ((n : ℝ) + 1)) (by positivity)
    choose φSeq hφSeq_mem hφSeq_dist using hex_seq
    have hφSeq_lim : Tendsto φSeq atTop (nhds ψ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact lt_trans (hφSeq_dist n) (lt_of_le_of_lt hle hN)
    choose uSeq huSeq using fun n => htest_grad (φSeq n) (hφSeq_mem n)
    obtain ⟨cK, hcK, hkorn⟩ := E.korn_second
    obtain ⟨Mbdd, hMbdd, hbdd⟩ := E.symmGrad_bdd
    have hu_cauchy : CauchySeq uSeq := by
      have hhess_cauchy : CauchySeq (fun n => hess6Map (φSeq n)) :=
        ((hess6Map.continuous.tendsto ψ).comp hφSeq_lim).cauchySeq
      rw [Metric.cauchySeq_iff] at hhess_cauchy ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hhess_cauchy (Real.sqrt cK * ε) (mul_pos (Real.sqrt_pos.mpr hcK) hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist : ‖hess6Map (φSeq m - φSeq n)‖ < Real.sqrt cK * ε := by
        simpa [dist_eq_norm, map_sub] using hN m hm n hn
      have hae_diff : (fun x => frobNormSq (E.symmGrad (uSeq m - uSeq n) x)) =ᵐ[volume.restrict D.Ω]
          fun x => frobNormSq (hessLin (φSeq m - φSeq n) x) := by
        filter_upwards [huSeq m, huSeq n] with x hxm hxn
        simp only [map_sub, Pi.sub_apply, hxm, hxn]
      have hk := hkorn (uSeq m - uSeq n)
      rw [integral_congr_ae hae_diff, hhess_norm] at hk
      have hsq : cK * ‖uSeq m - uSeq n‖ ^ 2 < cK * ε ^ 2 := by
        have h1 : ‖hess6Map (φSeq m - φSeq n)‖ ^ 2 < (Real.sqrt cK * ε) ^ 2 := by
          nlinarith [norm_nonneg (hess6Map (φSeq m - φSeq n)), mul_pos (Real.sqrt_pos.mpr hcK) hε]
        have h2 : (Real.sqrt cK * ε) ^ 2 = cK * ε ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hcK)]
        linarith
      have hlt : ‖uSeq m - uSeq n‖ ^ 2 < ε ^ 2 := by nlinarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (uSeq m - uSeq n)]
    obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    refine ⟨u, ?_⟩
    have hdiff_int : Integrable (fun x => frobNormSq (E.symmGrad u x - hessLin ψ x))
        (volume.restrict D.Ω) := by
      have hmeas : AEStronglyMeasurable (fun x => frobNormSq (E.symmGrad u x - hessLin ψ x))
          (volume.restrict D.Ω) := by
        have hhe : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => hessLin ψ x i j) (volume.restrict D.Ω) := by
          intro i j
          have hcont : Continuous (fun w : Jet10 => jet10ToHess w i j) := by
            fin_cases i <;> fin_cases j <;> simp [jet10ToHess] <;> fun_prop
          exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ.1)).congr
            ((lpJet10Rep_ae_eq D ψ.1).mono fun x hx => by
              change jet10ToHess ((ψ.1 : Vec3 → Jet10) x) i j = jet10ToHess (lpJet10Rep D ψ.1 x) i j
              rw [hx])
        unfold frobNormSq frobInner
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
            ((E.symmGrad_aestronglyMeasurable u i j).sub (hhe i j)).mul
              ((E.symmGrad_aestronglyMeasurable u i j).sub (hhe i j))
      have hhess_int : Integrable (fun x => frobNormSq (hessLin ψ x)) (volume.restrict D.Ω) := by
        have hae : (fun x => frobNormSq (hessLin ψ x)) =ᵐ[volume.restrict D.Ω]
            fun x => ‖(hess6Map ψ : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
          filter_upwards [lpJet10Rep_ae_eq D ψ.1,
            jet10ToHess6CLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) ψ.1] with x hx1 hx2
          change frobNormSq (jet10ToHess (lpJet10Rep D ψ.1 x)) = _
          rw [hx1]
          have hx2' : (hess6Map ψ : Vec3 → EuclideanSpace ℝ (Fin 6)) x =
              jet10ToHess6CLM ((ψ.1 : Vec3 → Jet10) x) := hx2
          rw [hx2', jet10ToHess6CLM_norm_sq]
        exact ((Lp.memLp (hess6Map ψ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (by filter_upwards [hae] with x hx; simpa [Real.rpow_two] using hx.symm)
      refine (((E.symmGrad_sq_integrable u).const_mul 2).add (hhess_int.const_mul 2)).mono' hmeas
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (frobNormSq_nonneg' _)]
      have hnn : 0 ≤ frobNormSq (E.symmGrad u x + hessLin ψ x) := frobNormSq_nonneg' _
      have hexp : frobNormSq (E.symmGrad u x + hessLin ψ x) +
          frobNormSq (E.symmGrad u x - hessLin ψ x) =
          2 * frobNormSq (E.symmGrad u x) + 2 * frobNormSq (hessLin ψ x) := by
        simp only [frobNormSq, frobInner, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_three]
        ring
      dsimp only [Pi.add_apply]
      linarith
    have hdiff_zero : ∫ x in D.Ω, frobNormSq (E.symmGrad u x - hessLin ψ x) = 0 := by
      have hdiff_nn : 0 ≤ ∫ x in D.Ω, frobNormSq (E.symmGrad u x - hessLin ψ x) :=
        setIntegral_nonneg D.measurableSet fun x _ => frobNormSq_nonneg' _
      have hle_eps : ∀ ε : ℝ, 0 < ε → ∫ x in D.Ω, frobNormSq (E.symmGrad u x - hessLin ψ x) ≤ ε := by
        intro ε hε
        have h1_lim : Tendsto (fun n => ‖u - uSeq n‖) atTop (nhds 0) := by
          simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hu_lim
        have h2_lim : Tendsto (fun n => ‖hess6Map (φSeq n - ψ)‖) atTop (nhds 0) := by
          have := (hess6Map.continuous.tendsto ψ).comp hφSeq_lim
          simpa [dist_eq_norm, map_sub] using tendsto_iff_dist_tendsto_zero.mp this
        have hcomb : Tendsto (fun n => 2 * Mbdd * ‖u - uSeq n‖ ^ 2 + 2 * ‖hess6Map (φSeq n - ψ)‖ ^ 2)
            atTop (nhds 0) := by
          have := ((h1_lim.pow 2).const_mul (2 * Mbdd)).add ((h2_lim.pow 2).const_mul 2)
          simpa using this
        rw [Metric.tendsto_atTop] at hcomb
        obtain ⟨N, hN⟩ := hcomb ε hε
        have hN_lt : 2 * Mbdd * ‖u - uSeq N‖ ^ 2 + 2 * ‖hess6Map (φSeq N - ψ)‖ ^ 2 < ε := by
          have h0 := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
          exact h0
        have hae_le : ∀ᵐ x ∂(volume.restrict D.Ω),
            frobNormSq (E.symmGrad u x - hessLin ψ x) ≤
              2 * frobNormSq (E.symmGrad (u - uSeq N) x) +
              2 * frobNormSq (hessLin (φSeq N - ψ) x) := by
          filter_upwards [huSeq N] with x hxN
          have heq : E.symmGrad u x - hessLin ψ x =
              E.symmGrad (u - uSeq N) x + hessLin (φSeq N - ψ) x := by
            simp only [map_sub, Pi.sub_apply, hxN]; abel
          rw [heq]
          set A := E.symmGrad (u - uSeq N) x
          set B := hessLin (φSeq N - ψ) x
          have hnn : 0 ≤ frobNormSq (A - B) := frobNormSq_nonneg' _
          have hexp : frobNormSq (A + B) + frobNormSq (A - B) = 2 * frobNormSq A + 2 * frobNormSq B := by
            simp only [frobNormSq, frobInner, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_three]
            ring
          linarith
        have hhessN_int : Integrable (fun x => frobNormSq (hessLin (φSeq N - ψ) x))
            (volume.restrict D.Ω) := by
          have hae : (fun x => frobNormSq (hessLin (φSeq N - ψ) x)) =ᵐ[volume.restrict D.Ω]
              fun x => ‖(hess6Map (φSeq N - ψ) : Vec3 → EuclideanSpace ℝ (Fin 6)) x‖ ^ 2 := by
            filter_upwards [lpJet10Rep_ae_eq D (φSeq N - ψ).1,
              jet10ToHess6CLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) (φSeq N - ψ).1] with x hx1 hx2
            change frobNormSq (jet10ToHess (lpJet10Rep D (φSeq N - ψ).1 x)) = _
            rw [hx1]
            have hx2' : (hess6Map (φSeq N - ψ) : Vec3 → EuclideanSpace ℝ (Fin 6)) x =
                jet10ToHess6CLM (((φSeq N - ψ).1 : Vec3 → Jet10) x) := hx2
            rw [hx2', jet10ToHess6CLM_norm_sq]
          exact ((Lp.memLp (hess6Map (φSeq N - ψ))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
            (by filter_upwards [hae] with x hx; simpa [Real.rpow_two] using hx.symm)
        have hrhs_int : Integrable (fun x =>
            2 * frobNormSq (E.symmGrad (u - uSeq N) x) + 2 * frobNormSq (hessLin (φSeq N - ψ) x))
            (volume.restrict D.Ω) :=
          ((E.symmGrad_sq_integrable (u - uSeq N)).const_mul 2).add (hhessN_int.const_mul 2)
        have hmono := integral_mono_ae hdiff_int hrhs_int hae_le
        rw [integral_add ((E.symmGrad_sq_integrable (u - uSeq N)).const_mul 2) (hhessN_int.const_mul 2),
          integral_const_mul, integral_const_mul, hhess_norm] at hmono
        have hb := hbdd (u - uSeq N)
        linarith
      by_contra hne
      have hpos : 0 < ∫ x in D.Ω, frobNormSq (E.symmGrad u x - hessLin ψ x) :=
        lt_of_le_of_ne hdiff_nn (Ne.symm hne)
      linarith [hle_eps ((∫ x in D.Ω, frobNormSq (E.symmGrad u x - hessLin ψ x)) / 2) (by linarith)]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun x => frobNormSq_nonneg' _) hdiff_int).mp hdiff_zero
    filter_upwards [hae0] with x hx
    ext i j
    have hsum0 : ∑ a : Fin 3, ∑ b : Fin 3, (E.symmGrad u x a b - hessLin ψ x a b) ^ 2 = 0 := by
      simpa [frobNormSq, frobInner, sq] using hx
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp ha0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)
  ibp_testFun_beltrami := by
    let hessLin := hessLinH02 D
    rintro ψ₀ ⟨φ, hφ, hψ₀⟩ v
    change ψ₀.1 = (jet10Of_memLp hφ).toLp (jet10Of φ) at hψ₀
    have hcoe_ψ₀ : (ψ₀.1 : Vec3 → Jet10) =ᵐ[volume.restrict D.Ω] jet10Of φ := by
      rw [hψ₀]; exact MemLp.coeFn_toLp (jet10Of_memLp hφ)
    let B : Vec3 → Mat3 := fun x => matTrace (hess3 φ x) • (1 : Mat3) - hess3 φ x
    have hae_B : (fun x => frobInner (matTrace (hessLin ψ₀ x) • (1 : Mat3) - hessLin ψ₀ x) (E.symmGrad v x)) =ᵐ[volume.restrict D.Ω]
        fun x => frobInner (B x) (E.symmGrad v x) := by
      filter_upwards [lpJet10Rep_ae_eq D ψ₀.1, hcoe_ψ₀] with x hx1 hx2
      change frobInner (matTrace (jet10ToHess (lpJet10Rep D ψ₀.1 x)) • (1 : Mat3) -
        jet10ToHess (lpJet10Rep D ψ₀.1 x)) (E.symmGrad v x) = _
      rw [hx1, hx2, jet10ToHess_jet10Of hφ.1 x]
    rw [integral_congr_ae hae_B]
    have hB_cont : Continuous (fun x => frobNormSq (B x)) := by
      unfold B frobNormSq frobInner matTrace hess3
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      refine continuous_fin3_sum fun i => continuous_fin3_sum fun j => ?_
      have h1 : Continuous (fun x => (∑ k : Fin 3, partialD k (partialD k φ) x) * (1 : Mat3) i j -
          partialD i (partialD j φ) x) :=
        ((continuous_fin3_sum fun k => ((hφ.partialD k).partialD k).1.continuous).mul
          continuous_const).sub ((hφ.partialD j).partialD i).1.continuous
      exact h1.mul h1
    have hB_supp : HasCompactSupport (fun x => frobNormSq (B x)) := by
      refine hφ.2.1.of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      rw [Function.mem_support] at hx
      by_contra hnot
      have hzero : ∀ i j : Fin 3, partialD i (partialD j φ) x = 0 := fun i j =>
        image_eq_zero_of_notMem_tsupport (fun hm => hnot
          ((tsupport_partialD_subset i _).trans (tsupport_partialD_subset j _) hm))
      have hB0 : B x = 0 := by
        ext i j; simp [B, matTrace, hess3, hzero]
      exact hx (by simp [hB0, frobNormSq, frobInner])
    have hB_int : Integrable (fun x => frobNormSq (B x)) (volume.restrict D.Ω) :=
      (hB_cont.integrable_of_hasCompactSupport hB_supp).integrableOn
    set NB : ℝ := ∫ x in D.Ω, frobNormSq (B x)
    have hNB_nn : 0 ≤ NB := setIntegral_nonneg D.measurableSet fun _ _ => frobNormSq_nonneg' _
    have hval_zero : ∀ ε : ℝ, 0 < ε → |∫ x in D.Ω, frobInner (B x) (E.symmGrad v x)| ≤ ε := by
      intro ε hε
      set δ : ℝ := ε ^ 2 / (NB + 1)
      have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by linarith)
      obtain ⟨u, J, hu, hJcont, hJmeas, hJsq, hclose⟩ := E.dense_c1_fields v δ hδ
      have h0 := ibp_beltrami_ccInf_c1 hφ hu hJcont
      have hpair_int : ∀ (F : Vec3 → Mat3),
          (∀ i j, AEStronglyMeasurable (fun x => F x i j) (volume.restrict D.Ω)) →
          Integrable (fun x => frobNormSq (F x)) (volume.restrict D.Ω) →
          Integrable (fun x => frobInner (B x) (F x)) (volume.restrict D.Ω) := by
        intro F hFm hFsq
        have hBm : ∀ i j, AEStronglyMeasurable (fun x => B x i j) (volume.restrict D.Ω) := by
          intro i j
          have hc : Continuous (fun x => B x i j) := by
            unfold B matTrace hess3
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
            exact ((continuous_fin3_sum fun k => ((hφ.partialD k).partialD k).1.continuous).mul
              continuous_const).sub ((hφ.partialD j).partialD i).1.continuous
          exact hc.aestronglyMeasurable
        have hm : AEStronglyMeasurable (fun x => frobInner (B x) (F x)) (volume.restrict D.Ω) := by
          unfold frobInner
          exact Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
            Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun j _ => (hBm i j).mul (hFm i j)
        have hdom_pair : Integrable (fun x => (1 / 2 : ℝ) * (frobNormSq (B x) + frobNormSq (F x)))
            (volume.restrict D.Ω) := (hB_int.add hFsq).const_mul (1 / 2)
        refine hdom_pair.mono' hm (Filter.Eventually.of_forall fun x => ?_)
        have h1 : 0 ≤ frobNormSq (B x + F x) := frobNormSq_nonneg' _
        have h2 : 0 ≤ frobNormSq (B x - F x) := frobNormSq_nonneg' _
        have hexp1 : frobNormSq (B x + F x) = frobNormSq (B x) + 2 * frobInner (B x) (F x) + frobNormSq (F x) := by
          simp only [frobNormSq, frobInner, Matrix.add_apply, Fin.sum_univ_three]; ring
        have hexp2 : frobNormSq (B x - F x) = frobNormSq (B x) - 2 * frobInner (B x) (F x) + frobNormSq (F x) := by
          simp only [frobNormSq, frobInner, Matrix.sub_apply, Fin.sum_univ_three]; ring
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hsymmJ_m : ∀ i j, AEStronglyMeasurable (fun x => symmPart (J x) i j) (volume.restrict D.Ω) := by
        intro i j
        have heq : (fun x => symmPart (J x) i j) = fun x => (1 / 2 : ℝ) * (J x i j + J x j i) := by
          ext x; simp [symmPart]
        rw [heq]; exact ((hJmeas i j).add (hJmeas j i)).const_mul _
      have hi_v := hpair_int (E.symmGrad v) (E.symmGrad_aestronglyMeasurable v) (E.symmGrad_sq_integrable v)
      have hi_J := hpair_int (fun x => symmPart (J x)) hsymmJ_m hJsq
      have hdiff_eq : ∫ x in D.Ω, frobInner (B x) (E.symmGrad v x) =
          ∫ x in D.Ω, frobInner (B x) (E.symmGrad v x - symmPart (J x)) := by
        have hpt : (fun x => frobInner (B x) (E.symmGrad v x - symmPart (J x))) =
            fun x => frobInner (B x) (E.symmGrad v x) - frobInner (B x) (symmPart (J x)) := by
          ext x
          simp only [frobInner, Matrix.sub_apply, Fin.sum_univ_three]; ring
        rw [hpt, integral_sub hi_v hi_J, h0, sub_zero]
      rw [hdiff_eq]
      set I := ∫ x in D.Ω, frobInner (B x) (E.symmGrad v x - symmPart (J x))
      set ND := ∫ x in D.Ω, frobNormSq (E.symmGrad v x - symmPart (J x))
      have hND_int : Integrable (fun x => frobNormSq (E.symmGrad v x - symmPart (J x)))
          (volume.restrict D.Ω) := by
        have hm : AEStronglyMeasurable (fun x => frobNormSq (E.symmGrad v x - symmPart (J x)))
            (volume.restrict D.Ω) := by
          unfold frobNormSq frobInner
          refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
            Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun j _ => ?_
          have h1 := (E.symmGrad_aestronglyMeasurable v i j).sub (hsymmJ_m i j)
          exact h1.mul h1
        refine (((E.symmGrad_sq_integrable v).const_mul 2).add (hJsq.const_mul 2)).mono' hm
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (frobNormSq_nonneg' _)]
        have hnn : 0 ≤ frobNormSq (E.symmGrad v x + symmPart (J x)) := frobNormSq_nonneg' _
        have hexp : frobNormSq (E.symmGrad v x + symmPart (J x)) +
            frobNormSq (E.symmGrad v x - symmPart (J x)) =
            2 * frobNormSq (E.symmGrad v x) + 2 * frobNormSq (symmPart (J x)) := by
          simp only [frobNormSq, frobInner, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_three]
          ring
        dsimp only [Pi.add_apply]
        linarith
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * NB + 2 * t * I + ND := by
        intro t
        have hnn : 0 ≤ ∫ x in D.Ω, frobNormSq (t • B x + (E.symmGrad v x - symmPart (J x))) :=
          setIntegral_nonneg D.measurableSet fun _ _ => frobNormSq_nonneg' _
        have hpt : (fun x => frobNormSq (t • B x + (E.symmGrad v x - symmPart (J x)))) =
            fun x => (t ^ 2 * frobNormSq (B x) + (2 * t) * frobInner (B x) (E.symmGrad v x - symmPart (J x))) +
              frobNormSq (E.symmGrad v x - symmPart (J x)) := by
          ext x
          simp only [frobNormSq, frobInner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Fin.sum_univ_three]
          ring
        have hi_diff : Integrable (fun x => frobInner (B x) (E.symmGrad v x - symmPart (J x)))
            (volume.restrict D.Ω) := by
          have hpt2 : (fun x => frobInner (B x) (E.symmGrad v x - symmPart (J x))) =
              fun x => frobInner (B x) (E.symmGrad v x) - frobInner (B x) (symmPart (J x)) := by
            ext x; simp only [frobInner, Matrix.sub_apply, Fin.sum_univ_three]; ring
          rw [hpt2]; exact hi_v.sub hi_J
        have h12_q : Integrable (fun x =>
            t ^ 2 * frobNormSq (B x) + (2 * t) * frobInner (B x) (E.symmGrad v x - symmPart (J x)))
            (volume.restrict D.Ω) :=
          (hB_int.const_mul (t ^ 2)).add (hi_diff.const_mul (2 * t))
        rw [hpt, integral_add h12_q hND_int,
          integral_add (hB_int.const_mul (t ^ 2)) (hi_diff.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        linarith
      have hI_sq : I ^ 2 ≤ (NB + 1) * ND := by
        have hpos : 0 < NB + 1 := by linarith
        have hspec := hquad (-(I / (NB + 1)))
        have h1 : (-(I / (NB + 1))) ^ 2 * NB ≤ (-(I / (NB + 1))) ^ 2 * (NB + 1) := by
          nlinarith [sq_nonneg (I / (NB + 1))]
        have h2 : (-(I / (NB + 1))) ^ 2 * (NB + 1) + 2 * (-(I / (NB + 1))) * I =
            -(I ^ 2 / (NB + 1)) := by
          field_simp [ne_of_gt hpos]; ring
        have hdiv : I ^ 2 / (NB + 1) ≤ ND := by linarith
        simpa [mul_comm] using (div_le_iff₀ hpos).mp hdiv
      have hND_lt : ND < δ := hclose
      have hprod : (NB + 1) * ND < ε ^ 2 := by
        have hpos : 0 < NB + 1 := by linarith
        have hmul : (NB + 1) * δ = ε ^ 2 := by simp only [δ]; field_simp [ne_of_gt hpos]
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hne
    have hpos : 0 < |∫ x in D.Ω, frobInner (B x) (E.symmGrad v x)| := abs_pos.mpr hne
    linarith [hval_zero (|∫ x in D.Ω, frobInner (B x) (E.symmGrad v x)| / 2) (by linarith)]

lemma mkH02BeltramiSetup_hess_ae (D : BoundedDomain) (E : ElasticSobolevSetup D)
    (ψ : H02Space D) :
    (mkH02BeltramiSetup D E).hess ψ =ᵐ[volume.restrict D.Ω] hessH02 D ψ := by
  filter_upwards [lpJet10Rep_ae_eq D ψ.1] with x hx
  change jet10ToHess (lpJet10Rep D ψ.1 x) = jet10ToHess ((ψ.1 : Vec3 → Jet10) x)
  rw [hx]

lemma mkH02BeltramiSetup_harmonicBergman (D : BoundedDomain) (E : ElasticSobolevSetup D) :
    harmonicBergmanInternal (mkH02BeltramiSetup D E) = harmonicBergman D := by
  ext h
  constructor
  · intro hh φ hφ
    have hmem_span : (jet10Of_memLp hφ).toLp (jet10Of φ) ∈ Submodule.span ℝ (ccInfJetSet D) :=
      Submodule.subset_span ⟨φ, hφ, MemLp.coeFn_toLp (jet10Of_memLp hφ)⟩
    let ψ₀ : H02Space D := ⟨(jet10Of_memLp hφ).toLp (jet10Of φ), Submodule.le_topologicalClosure _ hmem_span⟩
    have hψ₀_mem : ψ₀ ∈ (mkH02BeltramiSetup D E).TestFun := ⟨φ, hφ, rfl⟩
    have h0 : inner ℝ h ((mkH02BeltramiSetup D E).laplL2 ψ₀) = 0 := hh ψ₀ hψ₀_mem
    rw [L2.inner_def] at h0
    have hae : (fun x => inner ℝ ((h : Vec3 → ℝ) x) (((mkH02BeltramiSetup D E).laplL2 ψ₀ : Vec3 → ℝ) x)) =ᵐ[volume.restrict D.Ω]
        fun x => (h : Vec3 → ℝ) x * lapl3 φ x := by
      filter_upwards [jet10ToLaplCLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) ψ₀.1,
        MemLp.coeFn_toLp (jet10Of_memLp hφ)] with x hx1 hx2
      have h1 : (((mkH02BeltramiSetup D E).laplL2 ψ₀ : Vec3 → ℝ) x) =
          jet10ToLaplCLM ((ψ₀.1 : Vec3 → Jet10) x) := hx1
      rw [h1]
      change inner ℝ ((h : Vec3 → ℝ) x) (jet10ToLaplCLM (((jet10Of_memLp hφ).toLp (jet10Of φ) : Vec3 → Jet10) x)) = _
      rw [hx2]
      have hlap : jet10ToLaplCLM (jet10Of φ x) = lapl3 φ x := by
        simp [jet10ToLaplCLM, jet10Of, lapl3, Fin.sum_univ_three]
      rw [hlap]
      simp [mul_comm]
    rw [← integral_congr_ae hae]
    exact h0
  · rintro hh ψ₀ ⟨φ, hφ, hψ₀⟩
    change ψ₀.1 = (jet10Of_memLp hφ).toLp (jet10Of φ) at hψ₀
    rw [L2.inner_def]
    have hae : (fun x => inner ℝ ((h : Vec3 → ℝ) x) (((mkH02BeltramiSetup D E).laplL2 ψ₀ : Vec3 → ℝ) x)) =ᵐ[volume.restrict D.Ω]
        fun x => (h : Vec3 → ℝ) x * lapl3 φ x := by
      have hcoe : (ψ₀.1 : Vec3 → Jet10) =ᵐ[volume.restrict D.Ω] jet10Of φ := by
        rw [hψ₀]; exact MemLp.coeFn_toLp (jet10Of_memLp hφ)
      filter_upwards [jet10ToLaplCLM.coeFn_compLpL (p := 2) (μ := volume.restrict D.Ω) ψ₀.1, hcoe] with x hx1 hx2
      have h1 : (((mkH02BeltramiSetup D E).laplL2 ψ₀ : Vec3 → ℝ) x) =
          jet10ToLaplCLM ((ψ₀.1 : Vec3 → Jet10) x) := hx1
      rw [h1, hx2]
      have hlap : jet10ToLaplCLM (jet10Of φ x) = lapl3 φ x := by
        simp [jet10ToLaplCLM, jet10Of, lapl3, Fin.sum_univ_three]
      rw [hlap]
      simp [mul_comm]
    rw [integral_congr_ae hae]
    exact hh φ hφ

end CoherentPhaseLaw.Proofs.SobolevH02
end