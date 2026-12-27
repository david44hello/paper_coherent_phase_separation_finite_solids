-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.LinearElasticity
public import CoherentPhaseLaw.Proofs.SobolevH02
public import CoherentPhaseLaw.Proofs.Theorem3Affine
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Theorem 1 — Exact 3D Finite-Domain Beltrami Splitting and Bitter–Crum Rigidity

Proves all four parts of Theorem 1 (`thm:splitting`) on any bounded connected Lipschitz domain
equipped with `ElasticSobolevSetup`, `H02BeltramiSetup`, `NewtonianZeroExtInput`, and
`WeylMeanValueInput`:
1. **Closed-range identity `Δ(H₀²(Ω)) = ℋ(Ω)ᗮ`** proved directly from `Submodule.orthogonal_orthogonal_eq_closure`,
   `poincare_H02`, and density of `C_c^∞(Ω)` in `H₀²(Ω)`.
2. **Part (1):** Exact `3×3` isotropic Hooke's law for Beltrami stress
   `σ_bulk = -(η Y / (1 - ν)) ((Δψ)I - ∇²ψ)`, weak traction-free equilibrium for ALL `ψ ∈ H₀²(Ω)`
   by `C_c^∞(Ω)` density + `L²` continuity, and exact `H₀²` representation of bulk modes.
3. **Part (2):** Exact three-way Pythagorean splitting with zero cross-terms,
   `Efree[c_bulk] = EBC[c_bulk]`, and radial core-shell rigidity `Efree[c(r); B_R] = EBC[c(r); B_R]`.
4. **Part (3):** Universal two-sided Bitter–Crum bracket
   `(η² Y / (1 - ν)) ‖c_bulk‖² ≤ Efree[c] ≤ (η² Y / (1 - ν)) ‖c - P_aff c‖²`.
5. **Part (4):** Exact iff Bitter–Crum rigidity when `ℝ³ \ \overline{Ω}` is connected:
   `Efree[c; Ω] = EBC[c; Ω] ↔ c - c̄ ∈ ℋ(Ω)ᗮ`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem1

open scoped BigOperators Matrix
open MeasureTheory CoherentPhaseLaw.Inputs CoherentPhaseLaw.Proofs CoherentPhaseLaw.Proofs.SobolevH02

/-! ## 1. Step 1.2: Closed-Range Identity `range Δ = ℋ(Ω)ᗮ` (Proved in Lean from Mathlib!) -/

/-- Injectivity of `Δ : H₀²(Ω) → L²(Ω)` from `poincare_H02`. -/
theorem laplL2_injective {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) : Function.Injective H.laplL2 := by
  obtain ⟨cP, hcP, hpoinc⟩ := H.poincare_H02
  intro ψ₁ ψ₂ hEq
  have h0 : H.laplL2 (ψ₁ - ψ₂) = 0 := by rw [map_sub, hEq, sub_self]
  have hle : cP * ‖ψ₁ - ψ₂‖ ^ 2 ≤ ‖H.laplL2 (ψ₁ - ψ₂)‖ ^ 2 := hpoinc (ψ₁ - ψ₂)
  rw [h0, norm_zero] at hle
  have hsq : ‖ψ₁ - ψ₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ₁ - ψ₂‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- The range `Δ(H₀²(Ω))` is a closed subspace of `L²(Ω)` (Step 1.2). -/
theorem isClosed_range_laplL2 {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) :
    IsClosed (LinearMap.range H.laplL2.toLinearMap : Set (L2Dom D.Ω)) := by
  obtain ⟨cP, hcP, hpoinc⟩ := H.poincare_H02
  rw [← isSeqClosed_iff_isClosed]
  intro ySeq y hySeq hLim
  choose ψSeq hψSeq using hySeq
  -- `{ψSeq}` is Cauchy because `cP ‖ψ_m - ψ_n‖² ≤ ‖y_m - y_n‖²`
  have hCauchy : CauchySeq ψSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hY_cauchy : CauchySeq ySeq := hLim.cauchySeq
    rw [Metric.cauchySeq_iff] at hY_cauchy
    obtain ⟨N, hN⟩ := hY_cauchy (Real.sqrt cP * ε) (mul_pos (Real.sqrt_pos.mpr hcP) hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : ‖ySeq m - ySeq n‖ < Real.sqrt cP * ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hle : cP * ‖ψSeq m - ψSeq n‖ ^ 2 ≤ ‖ySeq m - ySeq n‖ ^ 2 := by
      have h1 := hpoinc (ψSeq m - ψSeq n)
      have hψm : H.laplL2 (ψSeq m) = ySeq m := hψSeq m
      have hψn : H.laplL2 (ψSeq n) = ySeq n := hψSeq n
      rwa [map_sub, hψm, hψn] at h1
    have hsq : cP * ‖ψSeq m - ψSeq n‖ ^ 2 < cP * ε ^ 2 := by
      have h1 : ‖ySeq m - ySeq n‖ ^ 2 < (Real.sqrt cP * ε) ^ 2 := by
        nlinarith [norm_nonneg (ySeq m - ySeq n), mul_pos (Real.sqrt_pos.mpr hcP) hε]
      have h2 : (Real.sqrt cP * ε) ^ 2 = cP * ε ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hcP)]
      linarith
    have hlt : ‖ψSeq m - ψSeq n‖ ^ 2 < ε ^ 2 := by nlinarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (ψSeq m - ψSeq n)]
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hLaplLim : Filter.Tendsto (fun n => H.laplL2 (ψSeq n)) Filter.atTop (nhds (H.laplL2 ψ)) :=
    (H.laplL2.continuous.tendsto ψ).comp hψ
  have hEq : H.laplL2 ψ = y := by
    have hfun : (fun n => H.laplL2 (ψSeq n)) = ySeq := funext hψSeq
    have hLaplLim' : Filter.Tendsto ySeq Filter.atTop (nhds (H.laplL2 ψ)) := by
      rwa [hfun] at hLaplLim
    exact tendsto_nhds_unique hLaplLim' hLim
  exact ⟨ψ, hEq⟩

/-- The orthogonal complement of `Δ(H₀²(Ω))` is exactly the harmonic Bergman subspace `ℋ(Ω)`. -/
theorem orthogonal_range_laplL2_eq_harmonicBergman {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) :
    (LinearMap.range H.laplL2.toLinearMap)ᗮ = harmonicBergmanInternal H := by
  ext h
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hh φ _
    rw [real_inner_comm]
    exact hh φ
  · intro hh ψ
    -- `ψ ↦ ⟪H.laplL2 ψ, h⟫` is continuous and vanishes on dense `H.TestFun`
    have hcont : Continuous (fun w : H.H02 => inner ℝ (H.laplL2 w) h) :=
      (H.laplL2.continuous).inner continuous_const
    have hzero_on : (H.TestFun : Set H.H02) ⊆ {w : H.H02 | inner ℝ (H.laplL2 w) h = (0 : ℝ)} := by
      intro w hw
      rw [Set.mem_ofPred_eq, real_inner_comm]
      exact hh w hw
    exact closure_minimal hzero_on (isClosed_eq hcont continuous_const) (H.dense_testFun ψ)

/-- **Exact Closed-Range Representation `Δ(H₀²(Ω)) = ℋ(Ω)ᗮ`** (Theorem 1 Step 1.2):
Every `c_bulk ∈ ℋ(Ω)ᗮ` has a unique clamped Sobolev potential `ψ ∈ H₀²(Ω)` with `Δψ = c_bulk`. -/
theorem existsUnique_beltrami_potential {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) (c_bulk : L2Dom D.Ω)
    (hc : c_bulk ∈ (harmonicBergmanInternal H)ᗮ) :
    ∃! ψ : H.H02, H.laplL2 ψ = c_bulk := by
  have hrange : LinearMap.range H.laplL2.toLinearMap = (harmonicBergmanInternal H)ᗮ := by
    rw [← orthogonal_range_laplL2_eq_harmonicBergman H]
    have hcl := isClosed_range_laplL2 H
    have hcc : ((LinearMap.range H.laplL2.toLinearMap)ᗮ)ᗮ =
        (LinearMap.range H.laplL2.toLinearMap).topologicalClosure :=
      Submodule.orthogonal_orthogonal_eq_closure _
    rw [hcc]
    exact (hcl.submodule_topologicalClosure_eq).symm
  rw [← hrange] at hc
  obtain ⟨ψ, hψ⟩ := hc
  exact ⟨ψ, hψ, fun ψ' hψ' => laplL2_injective H (hψ'.trans hψ.symm)⟩

/-! ## 2. Step 1.3: Matrix Hooke's Law & Weak Equilibrium for All `ψ ∈ H₀²(Ω)` -/

/-- Exact 3×3 matrix Hooke's law identity for the Beltrami bulk stress (Eq. `eq:beltrami-hooke`):
for every symmetric Hessian matrix `Hmat`,
`ℂ_iso(Y, ν) : ((η(1+ν)/(1-ν)) Hmat - η (tr Hmat) I) = -(η Y / (1 - ν)) ((tr Hmat) I - Hmat)`. -/
theorem beltrami_hooke_matrix (Y ν η : ℝ)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (Hmat : Mat3) :
    (elastIso Y ν).apply
        ((η * (1 + ν) / (1 - ν)) • Hmat - (η * matTrace Hmat) • (1 : Mat3)) =
      (-(η * Y / (1 - ν))) • (matTrace Hmat • (1 : Mat3) - Hmat) := by
  ext i j
  simp only [elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam, LinearMap.coe_mk,
    AddHom.coe_mk, matTrace, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [h1, h2, h3] <;> ring

/-- Exact trace of the Beltrami bulk stress tensor:
`tr(-(η Y / (1 - ν)) ((tr Hmat) I - Hmat)) = -(2 η Y / (1 - ν)) (tr Hmat)`. -/
theorem beltrami_stress_trace_matrix (Y ν η : ℝ) (Hmat : Mat3) :
    matTrace ((-(η * Y / (1 - ν))) • (matTrace Hmat • (1 : Mat3) - Hmat)) =
      -(2 * η * Y / (1 - ν)) * matTrace Hmat := by
  simp only [matTrace, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_three]
  norm_num
  ring

/-- Pointwise Frobenius norm squared of `(tr Hmat) I - Hmat`:
`|(tr Hmat) I - Hmat|_F² = (tr Hmat)² + |Hmat|_F²`. -/
lemma frobNormSq_beltrami_tensor (Hmat : Mat3) :
    frobNormSq (matTrace Hmat • (1 : Mat3) - Hmat) = (matTrace Hmat) ^ 2 + frobNormSq Hmat := by
  simp only [frobNormSq, frobInner, matTrace, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num
  ring

/-- Pointwise Cauchy–Schwarz for Frobenius inner product: `|A : B| ≤ √|A|_F² * √|B|_F²`,
in squared form `(A : B)² ≤ |A|_F² * |B|_F²`. -/
lemma frobInner_sq_le (A B : Mat3) :
    (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * frobNormSq A + 2 * t * frobInner A B + frobNormSq B := by
    intro t
    have hnn : 0 ≤ frobNormSq (t • A + B) := frobNormSq_nonneg _
    have hexp : frobNormSq (t • A + B) =
        t ^ 2 * frobNormSq A + 2 * t * frobInner A B + frobNormSq B := by
      simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_smul_left,
        frobInner_smul_right, frobInner_comm B A]
      ring
    linarith
  by_cases hA : frobNormSq A = 0
  · have h0 : frobInner A B = 0 := by
      by_contra hne
      have hbad := hquad (-(frobNormSq B + 1) / (2 * frobInner A B))
      rw [hA, mul_zero, zero_add] at hbad
      have hsimp : 2 * (-(frobNormSq B + 1) / (2 * frobInner A B)) * frobInner A B +
          frobNormSq B = -1 := by
        field_simp [hne]; ring
      linarith
    rw [h0, hA]; simp
  · have hApos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm hA)
    have hbad := hquad (-(frobInner A B / frobNormSq A))
    have hsimp : (-(frobInner A B / frobNormSq A)) ^ 2 * frobNormSq A +
        2 * (-(frobInner A B / frobNormSq A)) * frobInner A B =
        -((frobInner A B) ^ 2 / frobNormSq A) := by
      field_simp [ne_of_gt hApos]; ring
    rw [hsimp] at hbad
    have hle : (frobInner A B) ^ 2 / frobNormSq A ≤ frobNormSq B := by linarith
    simpa [mul_comm] using (div_le_iff₀ hApos).mp hle

/-- Proved integrability of the Beltrami stress pairing `((Δψ)I - ∇²ψ) : ε(v)` from
`L²` measurability and integrability of `H.hess ψ` and `E.symmGrad v`. -/
lemma _root_.CoherentPhaseLaw.Proofs.SobolevH02.H02BeltramiSetup.beltrami_pairing_integrable {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) (ψ : H.H02) (v : E.V) :
    Integrable (fun x => frobInner (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) (E.symmGrad v x))
      (volume.restrict D.Ω) := by
  have htr_m : AEStronglyMeasurable (fun x => matTrace (H.hess ψ x)) (volume.restrict D.Ω) := by
    unfold matTrace
    exact Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
      H.hess_aestronglyMeasurable ψ i i
  have hmeas : AEStronglyMeasurable
      (fun x => frobInner (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) (E.symmGrad v x))
      (volume.restrict D.Ω) := by
    unfold frobInner
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun j _ => ?_
    have h1 : AEStronglyMeasurable
        (fun x => (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) i j) (volume.restrict D.Ω) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (htr_m.mul_const ((1 : Mat3) i j)).sub (H.hess_aestronglyMeasurable ψ i j)
    exact h1.mul (E.symmGrad_aestronglyMeasurable v i j)
  have hlapl_int : Integrable (fun x => (matTrace (H.hess ψ x)) ^ 2) (volume.restrict D.Ω) := by
    have hae : (fun x => (matTrace (H.hess ψ x)) ^ 2) =ᵐ[volume.restrict D.Ω]
        fun x => ((H.laplL2 ψ : Vec3 → ℝ) x) ^ 2 :=
      (H.laplL2_ae ψ).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
    exact ((Lp.memLp (H.laplL2 ψ)).integrable_sq).congr hae.symm
  have hdom : Integrable (fun x => (1 / 2 : ℝ) *
      (((matTrace (H.hess ψ x)) ^ 2 + frobNormSq (H.hess ψ x)) + frobNormSq (E.symmGrad v x)))
      (volume.restrict D.Ω) :=
    ((hlapl_int.add (H.hess_sq_integrable ψ)).add (E.symmGrad_sq_integrable v)).const_mul (1 / 2)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  set A : Mat3 := matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x
  set B : Mat3 := E.symmGrad v x
  have hA : frobNormSq A = (matTrace (H.hess ψ x)) ^ 2 + frobNormSq (H.hess ψ x) :=
    frobNormSq_beltrami_tensor (H.hess ψ x)
  have hpos1 : 0 ≤ frobNormSq (A + B) := frobNormSq_nonneg _
  have hpos2 : 0 ≤ frobNormSq (A - B) := frobNormSq_nonneg _
  have hexp1 : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_comm B A]; ring
  have hexp2 : frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
    simp only [frobNormSq, frobInner_sub_left, frobInner_sub_right, frobInner_comm B A]; ring
  rw [Real.norm_eq_abs, abs_le, ← hA]
  constructor <;> linarith

/-- **Weak Traction-Free Equilibrium for ALL `ψ ∈ H₀²(Ω)`** (Theorem 1 Step 1.3):
Extending `ibp_testFun_beltrami` from the dense subspace `C_c^∞(Ω)` to all of `H₀²(Ω)`
by `L²`-continuity (using `hess_lapl_isometry` and Cauchy–Schwarz, zero boundary regularity beyond
Lipschitz). -/
theorem beltrami_weak_equilibrium_all {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) (ψ : H.H02) (v : E.V) :
    ∫ x in D.Ω, frobInner (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) (E.symmGrad v x) = 0 := by
  let L : H.H02 →ₗ[ℝ] ℝ :=
    { toFun := fun w =>
        ∫ x in D.Ω, frobInner (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) (E.symmGrad v x)
      map_add' := fun w₁ w₂ => by
        have hpt : (fun x => frobInner (matTrace (H.hess (w₁ + w₂) x) • (1 : Mat3) - H.hess (w₁ + w₂) x)
            (E.symmGrad v x)) =
            fun x => frobInner (matTrace (H.hess w₁ x) • (1 : Mat3) - H.hess w₁ x) (E.symmGrad v x) +
              frobInner (matTrace (H.hess w₂ x) • (1 : Mat3) - H.hess w₂ x) (E.symmGrad v x) := by
          ext x
          have htr : matTrace (H.hess (w₁ + w₂) x) =
              matTrace (H.hess w₁ x) + matTrace (H.hess w₂ x) := by
            simp only [map_add, Pi.add_apply, matTrace, Matrix.add_apply, Finset.sum_add_distrib]
          have hsub : matTrace (H.hess (w₁ + w₂) x) • (1 : Mat3) - H.hess (w₁ + w₂) x =
              (matTrace (H.hess w₁ x) • (1 : Mat3) - H.hess w₁ x) +
              (matTrace (H.hess w₂ x) • (1 : Mat3) - H.hess w₂ x) := by
            rw [htr, add_smul]; simp only [map_add, Pi.add_apply]; abel
          rw [hsub, frobInner_add_left]
        rw [hpt, integral_add (H.beltrami_pairing_integrable w₁ v) (H.beltrami_pairing_integrable w₂ v)]
      map_smul' := fun r w => by
        have hpt : (fun x => frobInner (matTrace (H.hess (r • w) x) • (1 : Mat3) - H.hess (r • w) x)
            (E.symmGrad v x)) =
            fun x => r * frobInner (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) (E.symmGrad v x) := by
          ext x
          have htr : matTrace (H.hess (r • w) x) = r * matTrace (H.hess w x) := by
            simp only [map_smul, Pi.smul_apply, matTrace, Matrix.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]
          have hsub : matTrace (H.hess (r • w) x) • (1 : Mat3) - H.hess (r • w) x =
              r • (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) := by
            rw [htr, smul_sub, mul_smul]; simp only [map_smul, Pi.smul_apply]
          rw [hsub, frobInner_smul_left]
        rw [hpt, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  -- Bound `|L w| ≤ C_v * ‖w‖` using `hess_lapl_isometry` and AM-GM / Cauchy–Schwarz
  have hL_cont : Continuous L := by
    let Ev : ℝ := ∫ x in D.Ω, frobNormSq (E.symmGrad v x)
    have hEv_nn : 0 ≤ Ev :=
      setIntegral_nonneg D.measurableSet fun x _ => frobNormSq_nonneg _
    let Cbound : ℝ := Real.sqrt 2 * ‖H.laplL2‖ * Real.sqrt Ev
    refine (L.mkContinuous Cbound fun w => ?_).continuous
    -- For every `t > 0`, `|A : B| ≤ (t/2) |A|_F² + (1/(2t)) |B|_F²`
    have hcs : |L w| ≤ Real.sqrt (2 * ‖H.laplL2 w‖ ^ 2) * Real.sqrt Ev := by
      have hsq_int : ∫ x in D.Ω, frobNormSq (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) =
          2 * ‖H.laplL2 w‖ ^ 2 := by
        have hlapl_sq : ∫ x in D.Ω, (matTrace (H.hess w x)) ^ 2 = ‖H.laplL2 w‖ ^ 2 := by
          have hae : (fun x => (matTrace (H.hess w x)) ^ 2) =ᵐ[volume.restrict D.Ω]
              fun x => ((H.laplL2 w : Vec3 → ℝ) x) ^ 2 :=
            (H.laplL2_ae w).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
          rw [integral_congr_ae hae]
          have hnorm : ‖H.laplL2 w‖ ^ 2 = ∫ x in D.Ω, ((H.laplL2 w : Vec3 → ℝ) x) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            simp [sq]
          exact hnorm.symm
        have hlapl_int : Integrable (fun x => (matTrace (H.hess w x)) ^ 2) (volume.restrict D.Ω) := by
          have hae : (fun x => (matTrace (H.hess w x)) ^ 2) =ᵐ[volume.restrict D.Ω]
              fun x => ((H.laplL2 w : Vec3 → ℝ) x) ^ 2 :=
            (H.laplL2_ae w).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
          exact ((Lp.memLp (H.laplL2 w)).integrable_sq).congr hae.symm
        have hpt : (fun x => frobNormSq (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x)) =
            fun x => (matTrace (H.hess w x)) ^ 2 + frobNormSq (H.hess w x) := by
          ext x; exact frobNormSq_beltrami_tensor (H.hess w x)
        rw [hpt, integral_add hlapl_int (H.hess_sq_integrable w), hlapl_sq, H.hess_lapl_isometry w]
        ring
      have hquad_all : ∀ t : ℝ,
          0 ≤ t ^ 2 * (2 * ‖H.laplL2 w‖ ^ 2) + 2 * t * L w + Ev := by
        intro t
        have hnn : 0 ≤ ∫ x in D.Ω,
            frobNormSq (t • (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) + E.symmGrad v x) :=
          setIntegral_nonneg D.measurableSet fun x _ => frobNormSq_nonneg _
        have hpt : (fun x => frobNormSq (t • (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) +
            E.symmGrad v x)) =
            fun x => t ^ 2 * frobNormSq (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) +
              (2 * t) * frobInner (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) (E.symmGrad v x) +
              frobNormSq (E.symmGrad v x) := by
          ext x
          simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_smul_left,
            frobInner_smul_right, frobInner_comm (E.symmGrad v x)]
          ring
        have hA_int : Integrable
            (fun x => frobNormSq (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x))
            (volume.restrict D.Ω) := by
          have hae : (fun x => (matTrace (H.hess w x)) ^ 2) =ᵐ[volume.restrict D.Ω]
              fun x => ((H.laplL2 w : Vec3 → ℝ) x) ^ 2 :=
            (H.laplL2_ae w).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
          have h1 : Integrable (fun x => (matTrace (H.hess w x)) ^ 2) (volume.restrict D.Ω) :=
            ((Lp.memLp (H.laplL2 w)).integrable_sq).congr hae.symm
          have hptA : (fun x => frobNormSq (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x)) =
              fun x => (matTrace (H.hess w x)) ^ 2 + frobNormSq (H.hess w x) := by
            ext x; exact frobNormSq_beltrami_tensor (H.hess w x)
          rw [hptA]; exact h1.add (H.hess_sq_integrable w)
        have h12 : Integrable (fun x =>
            t ^ 2 * frobNormSq (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) +
            (2 * t) * frobInner (matTrace (H.hess w x) • (1 : Mat3) - H.hess w x) (E.symmGrad v x))
            (volume.restrict D.Ω) :=
          (hA_int.const_mul (t ^ 2)).add ((H.beltrami_pairing_integrable w v).const_mul (2 * t))
        rw [hpt, integral_add h12 (E.symmGrad_sq_integrable v),
          integral_add (hA_int.const_mul (t ^ 2))
            ((H.beltrami_pairing_integrable w v).const_mul (2 * t)),
          integral_const_mul, integral_const_mul, hsq_int] at hnn
        change 0 ≤ t ^ 2 * (2 * ‖H.laplL2 w‖ ^ 2) + (2 * t) * L w + Ev at hnn
        linarith
      have hLw_sq : (L w) ^ 2 ≤ (2 * ‖H.laplL2 w‖ ^ 2) * Ev := by
        by_cases hA0 : 2 * ‖H.laplL2 w‖ ^ 2 = 0
        · have hL0 : L w = 0 := by
            by_contra hne
            have hbad := hquad_all (-(Ev + 1) / (2 * L w))
            rw [hA0, mul_zero, zero_add] at hbad
            have hsimp : 2 * (-(Ev + 1) / (2 * L w)) * L w + Ev = -1 := by
              field_simp [hne]; ring
            linarith
          rw [hL0, hA0]; simp
        · have hApos : 0 < 2 * ‖H.laplL2 w‖ ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hA0)
          have hbad := hquad_all (-(L w / (2 * ‖H.laplL2 w‖ ^ 2)))
          have hsimp : (-(L w / (2 * ‖H.laplL2 w‖ ^ 2))) ^ 2 * (2 * ‖H.laplL2 w‖ ^ 2) +
              2 * (-(L w / (2 * ‖H.laplL2 w‖ ^ 2))) * L w =
              -((L w) ^ 2 / (2 * ‖H.laplL2 w‖ ^ 2)) := by
            field_simp [ne_of_gt hApos]; ring
          rw [hsimp] at hbad
          have hle : (L w) ^ 2 / (2 * ‖H.laplL2 w‖ ^ 2) ≤ Ev := by linarith
          simpa [mul_comm] using (div_le_iff₀ hApos).mp hle
      have hrhs_nn : 0 ≤ Real.sqrt (2 * ‖H.laplL2 w‖ ^ 2) * Real.sqrt Ev := by positivity
      have hrhs_sq : (Real.sqrt (2 * ‖H.laplL2 w‖ ^ 2) * Real.sqrt Ev) ^ 2 =
          (2 * ‖H.laplL2 w‖ ^ 2) * Ev := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hEv_nn]
      rw [abs_le]
      constructor <;> nlinarith
    rw [Real.norm_eq_abs]
    refine le_trans hcs ?_
    have h1 : Real.sqrt (2 * ‖H.laplL2 w‖ ^ 2) = Real.sqrt 2 * ‖H.laplL2 w‖ := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    rw [h1]
    have h2 : ‖H.laplL2 w‖ ≤ ‖H.laplL2‖ * ‖w‖ := H.laplL2.le_opNorm w
    have hsqrt_nn : 0 ≤ Real.sqrt 2 * Real.sqrt Ev := by positivity
    calc Real.sqrt 2 * ‖H.laplL2 w‖ * Real.sqrt Ev
        = (Real.sqrt 2 * Real.sqrt Ev) * ‖H.laplL2 w‖ := by ring
      _ ≤ (Real.sqrt 2 * Real.sqrt Ev) * (‖H.laplL2‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left h2 hsqrt_nn
      _ = Cbound * ‖w‖ := by simp only [Cbound]; ring
  have hzero_on : (H.TestFun : Set H.H02) ⊆ {w : H.H02 | L w = (0 : ℝ)} :=
    fun φ hφ => H.ibp_testFun_beltrami φ hφ v
  exact closure_minimal hzero_on (isClosed_eq hL_cont continuous_const) (H.dense_testFun ψ)

/-! ## 3. Theorem 1 Parts (1)–(4): Beltrami Splitting, Universal Bracket & Rigidity -/

/-- Uniform coercivity of homogeneous isotropic elasticity `elastIso Y ν` for `Y > 0`
and `ν ∈ (-1, 1/2)`. -/
theorem elastIso_uniformlyCoercive (Ω : Set Vec3) {Y ν : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    let c₀ := min (2 * lameMu Y ν) (3 * bulkModulus Y ν)
    let C₀ := max (2 * lameMu Y ν) (3 * bulkModulus Y ν)
    UniformlyCoerciveOn Ω (fun _ => elastIso Y ν) c₀ C₀ := by
  dsimp only
  have h1pν : 0 < 1 + ν := by linarith
  have h1m2ν : 0 < 1 - 2 * ν := by linarith
  have hmu : 0 < lameMu Y ν := div_pos hY (by linarith)
  have hK : 0 < bulkModulus Y ν := div_pos hY (by linarith)
  refine ⟨lt_min (by linarith) (by linarith), min_le_max,
    fun _ _ => aestronglyMeasurable_const, Filter.Eventually.of_forall fun _ E _ => ?_⟩
  -- Decompose `E : ℂ_iso : E = 2μ |E_dev|² + 3K |E_vol|²`, while `|E|² = |E_dev|² + |E_vol|²`
  have h1 : 1 + ν ≠ 0 := ne_of_gt h1pν
  have h3 : 1 - 2 * ν ≠ 0 := ne_of_gt h1m2ν
  have hdecomp : (elastIso Y ν).energyDensity E =
      (2 * lameMu Y ν) * frobNormSq (devPart E) +
      (3 * bulkModulus Y ν) * ((matTrace E) ^ 2 / 3) := by
    simp only [ElastTensor.energyDensity, elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam,
      bulkModulus, devPart, frobNormSq, frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    field_simp [h1, h3]
    ring
  have hnorm : frobNormSq E = frobNormSq (devPart E) + (matTrace E) ^ 2 / 3 := by
    simp only [devPart, frobNormSq, frobInner, matTrace, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
    norm_num
    ring
  have hd_nn : 0 ≤ frobNormSq (devPart E) := frobNormSq_nonneg _
  have hv_nn : 0 ≤ (matTrace E) ^ 2 / 3 := by positivity
  rw [hdecomp, hnorm]
  constructor
  · have hmin1 : min (2 * lameMu Y ν) (3 * bulkModulus Y ν) ≤ 2 * lameMu Y ν := min_le_left _ _
    have hmin2 : min (2 * lameMu Y ν) (3 * bulkModulus Y ν) ≤ 3 * bulkModulus Y ν := min_le_right _ _
    nlinarith
  · have hmax1 : 2 * lameMu Y ν ≤ max (2 * lameMu Y ν) (3 * bulkModulus Y ν) := le_max_left _ _
    have hmax2 : 3 * bulkModulus Y ν ≤ max (2 * lameMu Y ν) (3 * bulkModulus Y ν) := le_max_right _ _
    nlinarith

/-- **Theorem 1(1) (Exact `H₀²` Beltrami Representation of Bulk Modes):**
For any `c_bulk ∈ ℋ(Ω)ᗮ`, there is a unique `ψ ∈ H₀²(Ω)` with `Δψ = c_bulk`, and the explicit
displacement `u_bulk = η(1+ν)/(1-ν) ∇ψ ∈ E.V` satisfies the exact Beltrami stress formula,
weak traction-free equilibrium, and exact bulk energy `Efree[c_bulk] = (η² Y / (1 - ν)) ‖c_bulk‖²`. -/
theorem theorem1_part1_beltrami_bulk_aux {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergmanInternal H)ᗮ) :
    ∃! ψ : H.H02, H.laplL2 ψ = c_bulk ∧
      ∃ u_bulk : E.V,
        (∀ᵐ x ∂(volume.restrict D.Ω),
          E.symmGrad u_bulk x = (η * (1 + ν) / (1 - ν)) • H.hess ψ x) ∧
        (∀ᵐ x ∂(volume.restrict D.Ω),
          (elastIso Y ν).apply (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) =
            (-(η * Y / (1 - ν))) • (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x)) ∧
        (∀ v : E.V,
          ∫ x in D.Ω, (elastIso Y ν).pairing
            (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x) = 0) ∧
        Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_bulk : Vec3 → ℝ) =
          bcModulus Y ν η * ‖c_bulk‖ ^ 2 := by
  obtain ⟨ψ, hψ, hψ_uniq⟩ := existsUnique_beltrami_potential H c_bulk hc_bulk
  obtain ⟨uψ, huψ⟩ := H.grad_in_H1 ψ
  let u_bulk : E.V := (η * (1 + ν) / (1 - ν)) • uψ
  have hu_bulk_grad : ∀ᵐ x ∂(volume.restrict D.Ω),
      E.symmGrad u_bulk x = (η * (1 + ν) / (1 - ν)) • H.hess ψ x := by
    filter_upwards [huψ] with x hx
    simp only [u_bulk, map_smul, Pi.smul_apply, hx]
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - ν ≠ 0 := by linarith
  have h3 : 1 - 2 * ν ≠ 0 := by linarith
  have hC := elastIso_uniformlyCoercive D.Ω hY hνlo hνhi
  have hstress_ae : ∀ᵐ x ∂(volume.restrict D.Ω),
      (elastIso Y ν).apply (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) =
        (-(η * Y / (1 - ν))) • (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) := by
    have hae2 : ∀ᵐ x ∂(volume.restrict D.Ω), (c_bulk : Vec3 → ℝ) x = matTrace (H.hess ψ x) := by
      rw [← hψ]; exact H.laplL2_ae ψ
    filter_upwards [hu_bulk_grad, hae2] with x hx hcx
    rw [hx, hcx, smul_smul]
    simpa [mul_comm] using beltrami_hooke_matrix Y ν η h1 h2 h3 (H.hess ψ x)
  have hweq : ∀ v : E.V,
      ∫ x in D.Ω, (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x) = 0 := by
    intro v
    have hae : (fun x => (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x)) =ᵐ[volume.restrict D.Ω]
        fun x => (-(η * Y / (1 - ν))) *
          frobInner (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) (E.symmGrad v x) := by
      filter_upwards [hstress_ae] with x hx
      rw [(elastIso Y ν).pairing_symm, ElastTensor.pairing, hx, frobInner_smul_right, frobInner_comm]
    rw [integral_congr_ae hae, integral_const_mul, beltrami_weak_equilibrium_all H ψ v, mul_zero]
  have henergy : Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_bulk : Vec3 → ℝ) =
      bcModulus Y ν η * ‖c_bulk‖ ^ 2 := by
    rw [efree_eq_of_weak_equilibrium E hC (Matrix.isSymm_one.smul η) (Lp.memLp c_bulk) u_bulk hweq]
    unfold strainEnergy
    dsimp only
    change (1 / 2 : ℝ) * ∫ x in D.Ω,
      (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) = _
    rw [bilinear_stress_trace_identity E hC (Lp.memLp c_bulk) (Lp.memLp c_bulk) u_bulk u_bulk hweq]
    have hae_tr : (fun x => matTrace ((elastIso Y ν).apply
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))) * (c_bulk : Vec3 → ℝ) x) =ᵐ[volume.restrict D.Ω]
        fun x => (-(2 * η * Y / (1 - ν))) * ((c_bulk : Vec3 → ℝ) x) ^ 2 := by
      have hae2 : ∀ᵐ x ∂(volume.restrict D.Ω), (c_bulk : Vec3 → ℝ) x = matTrace (H.hess ψ x) := by
        rw [← hψ]; exact H.laplL2_ae ψ
      filter_upwards [hstress_ae, hae2] with x hx hcx
      rw [hx, beltrami_stress_trace_matrix, ← hcx]; ring
    rw [integral_congr_ae hae_tr, integral_const_mul]
    have hnorm : ∫ x in D.Ω, ((c_bulk : Vec3 → ℝ) x) ^ 2 = ‖c_bulk‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); simp [sq]
    rw [hnorm]
    simp only [bcModulus]
    field_simp [h2]
  refine ⟨ψ, ⟨hψ, u_bulk, hu_bulk_grad, hstress_ae, hweq, henergy⟩, fun ψ' hψ' => hψ_uniq ψ' hψ'.1⟩

/-- Every affine function is `L²` on a bounded domain `D`. -/
lemma cAff_memLp (D : BoundedDomain) (a₀ : ℝ) (g x₀ : Vec3) :
    MemLp (cAff a₀ g x₀) 2 (volume.restrict D.Ω) := by
  have hcont : Continuous (cAff a₀ g x₀) := by unfold cAff dot3; fun_prop
  obtain ⟨M, hM⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem D.measurableSet] with x hx
  exact hM x (subset_closure hx)

/-- Every affine function lies in the harmonic Bergman space `ℋ(Ω)` (proved directly from
`uAff` and compact-support Beltrami integration by parts). -/
theorem affineSubspace_le_harmonicBergman {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) : affineSubspace D ≤ harmonicBergmanInternal H := by
  rintro f ⟨a₀, g, hf⟩ φ hφ
  have hcont : ContinuousOn (uAffJacobian (1 : Mat3) a₀ g 0) (closure D.Ω) := by
    have hfull : Continuous (uAffJacobian (1 : Mat3) a₀ g 0) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      unfold uAffJacobian dot3; simp only [Matrix.of_apply, Pi.sub_apply]; fun_prop
    exact hfull.continuousOn
  obtain ⟨v, hv⟩ := E.contains_c1_field (uAff (1 : Mat3) a₀ g 0) (uAffJacobian (1 : Mat3) a₀ g 0)
    (fun x _ => Theorem3.hasFDerivAt_uAff (1 : Mat3) Matrix.isSymm_one a₀ g 0 x) hcont
  have hibp := H.ibp_testFun_beltrami φ hφ v
  have hae_ip : (fun x => frobInner (matTrace (H.hess φ x) • (1 : Mat3) - H.hess φ x) (E.symmGrad v x)) =ᵐ[volume.restrict D.Ω]
      fun x => 2 * ((f : Vec3 → ℝ) x * (H.laplL2 φ : Vec3 → ℝ) x) := by
    filter_upwards [hv, hf, H.laplL2_ae φ] with x hvx hfx hlap
    rw [hvx, Theorem3.symmPart_uAffJacobian (1 : Mat3) Matrix.isSymm_one a₀ g 0 x, ← hfx,
      frobInner_smul_right, frobInner_sub_left, frobInner_smul_left,
      frobInner_one_right, frobInner_one_right]
    have htr1 : matTrace (1 : Mat3) = 3 := by simp [matTrace]
    rw [htr1, hlap]; ring
  have h2int : ∫ x in D.Ω, (2 : ℝ) * ((f : Vec3 → ℝ) x * (H.laplL2 φ : Vec3 → ℝ) x) = 0 := by
    rw [← integral_congr_ae hae_ip]; exact hibp
  rw [integral_const_mul] at h2int
  rw [L2.inner_def]
  have hcomm : ∫ x in D.Ω, inner ℝ ((f : Vec3 → ℝ) x) ((H.laplL2 φ : Vec3 → ℝ) x) =
      ∫ x in D.Ω, (f : Vec3 → ℝ) x * (H.laplL2 φ : Vec3 → ℝ) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
  rw [hcomm]; linarith

/-- `affineSubspace D` is finite-dimensional (spanned by `ℝ × Vec3`), hence closed in `L²(Ω)`. -/
theorem finiteDimensional_affineSubspace (D : BoundedDomain) :
    FiniteDimensional ℝ (affineSubspace D) := by
  let Φ : (ℝ × Vec3) →ₗ[ℝ] L2Dom D.Ω :=
    { toFun := fun p => (cAff_memLp D p.1 p.2 0).toLp (cAff p.1 p.2 0)
      map_add' := fun p q => by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_add ((cAff_memLp D p.1 p.2 0).toLp (cAff p.1 p.2 0))
            ((cAff_memLp D q.1 q.2 0).toLp (cAff q.1 q.2 0)),
          MemLp.coeFn_toLp (cAff_memLp D (p + q).1 (p + q).2 0),
          MemLp.coeFn_toLp (cAff_memLp D p.1 p.2 0),
          MemLp.coeFn_toLp (cAff_memLp D q.1 q.2 0)] with x hadd h1 h2 h3
        rw [h1, hadd, Pi.add_apply, h2, h3]
        simp only [Prod.fst_add, Prod.snd_add, cAff, dot3, Pi.add_apply, Pi.sub_apply,
          Pi.zero_apply, sub_zero, Fin.sum_univ_three]
        ring
      map_smul' := fun r p => by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_smul r ((cAff_memLp D p.1 p.2 0).toLp (cAff p.1 p.2 0)),
          MemLp.coeFn_toLp (cAff_memLp D (r • p).1 (r • p).2 0),
          MemLp.coeFn_toLp (cAff_memLp D p.1 p.2 0)] with x hsm h1 h2
        rw [RingHom.id_apply, h1, hsm, Pi.smul_apply, smul_eq_mul, h2]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cAff, dot3, Pi.smul_apply,
          Pi.sub_apply, Pi.zero_apply, sub_zero, Fin.sum_univ_three]
        ring }
  have hrange : LinearMap.range Φ = affineSubspace D := by
    ext f
    constructor
    · rintro ⟨⟨a₀, g⟩, rfl⟩
      exact ⟨a₀, g, MemLp.coeFn_toLp (cAff_memLp D a₀ g 0)⟩
    · rintro ⟨a₀, g, hf⟩
      refine ⟨⟨a₀, g⟩, Lp.ext_iff.mpr ?_⟩
      exact (MemLp.coeFn_toLp (cAff_memLp D a₀ g 0)).trans hf.symm
  rw [← hrange]
  infer_instance

/-- **Canonical Three-Way Orthogonal Decomposition** (`L²(Ω) = Aff(Ω) ⊕⊥ (ℋ(Ω) ∩ Aff(Ω)ᗮ) ⊕⊥ ℋ(Ω)ᗮ`):
Every `c ∈ L²(Ω)` has a unique orthogonal decomposition `c = c_aff + c_harm_perp + c_bulk`. -/
theorem existsUnique_three_way_decomposition_aux {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) (c : L2Dom D.Ω) :
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergmanInternal H ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergmanInternal H)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 := by
  have : FiniteDimensional ℝ (affineSubspace D) := finiteDimensional_affineSubspace D
  have hcl_aff : IsClosed (affineSubspace D : Set (L2Dom D.Ω)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hcl_harm : IsClosed (harmonicBergmanInternal H : Set (L2Dom D.Ω)) := by
    rw [← orthogonal_range_laplL2_eq_harmonicBergman H]
    exact Submodule.isClosed_orthogonal _
  have : CompleteSpace (affineSubspace D) := hcl_aff.completeSpace_coe
  have : CompleteSpace (harmonicBergmanInternal H) := hcl_harm.completeSpace_coe
  obtain ⟨c_harm, hc_harm, c_bulk, hc_bulk, hsplit1⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := harmonicBergmanInternal H) c
  obtain ⟨c_aff, hc_aff, c_hp, hc_hp_orth, hsplit2⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := affineSubspace D) c_harm
  have hc_hp_harm : c_hp ∈ harmonicBergmanInternal H := by
    have heq : c_hp = c_harm - c_aff := eq_sub_of_add_eq' hsplit2.symm
    rw [heq]
    exact (harmonicBergmanInternal H).sub_mem hc_harm (affineSubspace_le_harmonicBergman H hc_aff)
  refine ⟨(c_aff, c_hp, c_bulk),
    ⟨hc_aff, ⟨hc_hp_harm, hc_hp_orth⟩, hc_bulk, by rw [hsplit1, hsplit2]⟩, ?_⟩
  rintro ⟨a', hp', b'⟩ ⟨ha', ⟨hhp', hhp'_orth⟩, hb', hsum'⟩
  have hdiff_b : c_aff + c_hp - (a' + hp') = b' - c_bulk := by
    rw [sub_eq_sub_iff_add_eq_add]
    have h1 : c_aff + c_hp + c_bulk = a' + hp' + b' := by rw [← hsplit2, ← hsplit1, hsum']
    rw [h1, add_comm (a' + hp') b']
  have hmem_H : b' - c_bulk ∈ harmonicBergmanInternal H := by
    rw [← hdiff_b]
    exact (harmonicBergmanInternal H).sub_mem
      ((harmonicBergmanInternal H).add_mem (affineSubspace_le_harmonicBergman H hc_aff) hc_hp_harm)
      ((harmonicBergmanInternal H).add_mem (affineSubspace_le_harmonicBergman H ha') hhp')
  have hmem_Ho : b' - c_bulk ∈ (harmonicBergmanInternal H)ᗮ :=
    (harmonicBergmanInternal H)ᗮ.sub_mem hb' hc_bulk
  have hb_eq : b' = c_bulk := by
    have h0 : inner ℝ (b' - c_bulk) (b' - c_bulk) = 0 :=
      (Submodule.mem_orthogonal _ _).mp hmem_Ho _ hmem_H
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hdiff_a : c_aff - a' = hp' - c_hp := by
    rw [sub_eq_sub_iff_add_eq_add]
    have h1 : c_aff + c_hp = a' + hp' := by
      have h2 : c_aff + c_hp + c_bulk = a' + hp' + c_bulk := by
        rw [← hsplit2, ← hsplit1, hsum', hb_eq]
      exact add_right_cancel h2
    rw [h1, add_comm a' hp']
  have hmem_A : hp' - c_hp ∈ affineSubspace D := by
    rw [← hdiff_a]; exact (affineSubspace D).sub_mem hc_aff ha'
  have hmem_Ao : hp' - c_hp ∈ (affineSubspace D)ᗮ :=
    (affineSubspace D)ᗮ.sub_mem hhp'_orth hc_hp_orth
  have hhp_eq : hp' = c_hp := by
    have h0 : inner ℝ (hp' - c_hp) (hp' - c_hp) = 0 :=
      (Submodule.mem_orthogonal _ _).mp hmem_Ao _ hmem_A
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have ha_eq : a' = c_aff := by
    rw [hhp_eq, sub_self] at hdiff_a
    exact (sub_eq_zero.mp hdiff_a).symm
  simp [ha_eq, hhp_eq, hb_eq]

/-- **Theorem 1(2) (Exact Three-Way Pythagorean Splitting):**
For any `c = c_aff + c_harm_perp + c_bulk` with `c_aff` affine, `c_harm_perp ∈ ℋ(Ω)`,
and `c_bulk ∈ ℋ(Ω)ᗮ`, the traction-free elastic energy splits with zero cross-terms:
`Efree[c] = (η² Y / (1 - ν)) ‖c_bulk‖² + Efree[c_harm_perp]`. -/
theorem theorem1_part2_pythagorean_splitting {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (a₀ : ℝ) (g x₀ : Vec3)
    (c_harm : L2Dom D.Ω) (hc_harm : c_harm ∈ harmonicBergmanInternal H)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergmanInternal H)ᗮ)
    (c : Vec3 → ℝ)
    (hc_decomp : c =ᵐ[volume.restrict D.Ω]
      fun x => cAff a₀ g x₀ x + (c_harm : Vec3 → ℝ) x + (c_bulk : Vec3 → ℝ) x) :
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) c =
      bcModulus Y ν η * ‖c_bulk‖ ^ 2 +
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_harm : Vec3 → ℝ) := by
  have hC := elastIso_uniformlyCoercive D.Ω hY hνlo hνhi
  have h1sym : (η • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul η
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - ν ≠ 0 := by linarith
  have h3 : 1 - 2 * ν ≠ 0 := by linarith
  -- Obtain equilibrium displacements for each piece
  obtain ⟨⟨u_aff, hu_aff⟩, _⟩ :=
    Theorem3.theorem3_part1_affine_nullspace E hC h1sym a₀ g x₀
  obtain ⟨u_harm, hu_harm, _⟩ :=
    existsUnique_tractionFree_equilibrium E hC h1sym (Lp.memLp c_harm)
  obtain ⟨ψ, ⟨hψ, u_bulk, hu_bulk_grad, hstress_bulk, hu_bulk_eq, hE_bulk⟩, _⟩ :=
    theorem1_part1_beltrami_bulk_aux H hY hνlo hνhi c_bulk hc_bulk
  -- `c_aff` is MemLp 2 on bounded `D.Ω`
  have hc_aff_memLp : MemLp (cAff a₀ g x₀) 2 (volume.restrict D.Ω) := cAff_memLp D a₀ g x₀
  have hc_memLp : MemLp c 2 (volume.restrict D.Ω) :=
    ((hc_aff_memLp.add (Lp.memLp c_harm)).add (Lp.memLp c_bulk)).ae_eq hc_decomp.symm
  -- Total equilibrium displacement is `u_tot = u_aff + u_harm + u_bulk`!
  let u_tot : E.V := u_aff + u_harm + u_bulk
  have hstrain_ae : ∀ᵐ x ∂(volume.restrict D.Ω),
      E.symmGrad u_tot x - c x • (η • (1 : Mat3)) =
        (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) +
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) := by
    filter_upwards [hu_aff, hc_decomp] with x hx hcx
    simp only [u_tot, map_add, Pi.add_apply, hx, hcx, add_smul]
    abel
  have hu_tot_eq : ∀ v : E.V,
      ∫ x in D.Ω, (elastIso Y ν).pairing
        (E.symmGrad u_tot x - c x • (η • (1 : Mat3))) (E.symmGrad v x) = 0 := by
    intro v
    have hae : (fun x => (elastIso Y ν).pairing
        (E.symmGrad u_tot x - c x • (η • (1 : Mat3))) (E.symmGrad v x)) =ᵐ[volume.restrict D.Ω]
        fun x => (elastIso Y ν).pairing
          (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x) +
          (elastIso Y ν).pairing
          (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x) := by
      filter_upwards [hstrain_ae] with x hx
      rw [hx, (elastIso Y ν).pairing_add_left]
    have hi_harm : Integrable (fun x => (elastIso Y ν).pairing
        (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x))
        (volume.restrict D.Ω) := by
      have heq : (fun x => (elastIso Y ν).pairing
          (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x)) =
          fun x => (elastIso Y ν).pairing (E.symmGrad u_harm x) (E.symmGrad v x) -
            (elastIso Y ν).pairing (E.symmGrad v x) ((c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) := by
        ext x; rw [(elastIso Y ν).pairing_sub_left, (elastIso Y ν).pairing_symm ((c_harm : Vec3 → ℝ) x • _)]
      rw [heq]
      exact (E.pairing_integrable _ _ _ hC u_harm v).sub
        (E.eigen_pairing_integrable _ _ _ hC _ h1sym _ (Lp.memLp c_harm) v)
    have hi_bulk : Integrable (fun x => (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x))
        (volume.restrict D.Ω) := by
      have heq : (fun x => (elastIso Y ν).pairing
          (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) (E.symmGrad v x)) =
          fun x => (elastIso Y ν).pairing (E.symmGrad u_bulk x) (E.symmGrad v x) -
            (elastIso Y ν).pairing (E.symmGrad v x) ((c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) := by
        ext x; rw [(elastIso Y ν).pairing_sub_left, (elastIso Y ν).pairing_symm ((c_bulk : Vec3 → ℝ) x • _)]
      rw [heq]
      exact (E.pairing_integrable _ _ _ hC u_bulk v).sub
        (E.eigen_pairing_integrable _ _ _ hC _ h1sym _ (Lp.memLp c_bulk) v)
    rw [integral_congr_ae hae, integral_add hi_harm hi_bulk, hu_harm v, hu_bulk_eq v, add_zero]
  -- Evaluate total energy via `u_tot` and expand cross-term = 0!
  rw [efree_eq_of_weak_equilibrium E hC h1sym hc_memLp u_tot hu_tot_eq]
  rw [efree_eq_of_weak_equilibrium E hC h1sym (Lp.memLp c_harm) u_harm hu_harm]
  rw [← hE_bulk, efree_eq_of_weak_equilibrium E hC h1sym (Lp.memLp c_bulk) u_bulk hu_bulk_eq]
  -- Cross term `½ ∫ (σ_bulk : (ε(u_harm) - η c_harm I)) = -(η/2) ∫ tr(σ_bulk) c_harm = B_BC ⟪c_bulk, c_harm⟫ = 0`!
  have hcross : (1 / 2 : ℝ) * ∫ x in D.Ω,
      (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))
        (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) = 0 := by
    rw [bilinear_stress_trace_identity E hC (Lp.memLp c_bulk) (Lp.memLp c_harm) u_bulk u_harm hu_bulk_eq]
    have hae_tr : (fun x => matTrace ((elastIso Y ν).apply
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))) * (c_harm : Vec3 → ℝ) x) =ᵐ[volume.restrict D.Ω]
        fun x => (-(2 * η * Y / (1 - ν))) * ((c_bulk : Vec3 → ℝ) x * (c_harm : Vec3 → ℝ) x) := by
      have hae2 : ∀ᵐ x ∂(volume.restrict D.Ω), (c_bulk : Vec3 → ℝ) x = matTrace (H.hess ψ x) := by
        rw [← hψ]; exact H.laplL2_ae ψ
      filter_upwards [hstress_bulk, hae2] with x hx hcx
      rw [hx, beltrami_stress_trace_matrix, ← hcx]; ring
    rw [integral_congr_ae hae_tr, integral_const_mul]
    have horth : ∫ x in D.Ω, (c_bulk : Vec3 → ℝ) x * (c_harm : Vec3 → ℝ) x = 0 := by
      have h0 : inner ℝ c_bulk c_harm = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hc_bulk c_harm hc_harm
      rw [L2.inner_def] at h0
      simpa [mul_comm] using h0
    rw [horth, mul_zero, mul_zero]
  -- Expand total strain energy via `hstrain_ae`
  have hint_E : ∀ (u : E.V) (f : Vec3 → ℝ), MemLp f 2 (volume.restrict D.Ω) →
      Integrable (fun x => (elastIso Y ν).energyDensity (E.symmGrad u x - f x • (η • (1 : Mat3))))
        (volume.restrict D.Ω) := by
    intro u f hf
    have heq : (fun x => (elastIso Y ν).energyDensity (E.symmGrad u x - f x • (η • (1 : Mat3)))) =
        fun x => (elastIso Y ν).energyDensity (E.symmGrad u x) -
          2 * (elastIso Y ν).pairing (E.symmGrad u x) (f x • (η • (1 : Mat3))) +
          (elastIso Y ν).energyDensity (f x • (η • (1 : Mat3))) := by
      ext x; exact (elastIso Y ν).energyDensity_sub _ _
    rw [heq]
    exact ((E.pairing_integrable _ _ _ hC u u).sub
      ((E.eigen_pairing_integrable _ _ _ hC _ h1sym f hf u).const_mul 2)).add
      (E.eigen_self_integrable _ _ _ hC _ h1sym f hf)
  have hint_cross : Integrable (fun x => (elastIso Y ν).pairing
      (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))
      (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))))
      (volume.restrict D.Ω) := by
    have hpol : (fun x => (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))
        (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3)))) =
        fun x => (1 / 2 : ℝ) * (
          (elastIso Y ν).energyDensity (E.symmGrad (u_bulk + u_harm) x -
            ((c_bulk : Vec3 → ℝ) x + (c_harm : Vec3 → ℝ) x) • (η • (1 : Mat3))) -
          (elastIso Y ν).energyDensity (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) -
          (elastIso Y ν).energyDensity (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3)))) := by
      ext x
      have hlin : E.symmGrad (u_bulk + u_harm) x -
          ((c_bulk : Vec3 → ℝ) x + (c_harm : Vec3 → ℝ) x) • (η • (1 : Mat3)) =
          (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) +
          (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) := by
        simp only [map_add, Pi.add_apply, add_smul]; abel
      rw [hlin, (elastIso Y ν).energyDensity_add]; ring
    rw [hpol]
    exact (((hint_E (u_bulk + u_harm) ((c_bulk : Vec3 → ℝ) + (c_harm : Vec3 → ℝ))
        ((Lp.memLp c_bulk).add (Lp.memLp c_harm))).sub
      (hint_E u_bulk _ (Lp.memLp c_bulk))).sub
      (hint_E u_harm _ (Lp.memLp c_harm))).const_mul (1 / 2)
  have hae_exp : (fun x => (elastIso Y ν).energyDensity (E.symmGrad u_tot x - c x • (η • (1 : Mat3)))) =ᵐ[volume.restrict D.Ω]
      fun x => (elastIso Y ν).energyDensity (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) +
        2 * (elastIso Y ν).pairing
          (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))
          (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) +
        (elastIso Y ν).energyDensity (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3))) := by
    filter_upwards [hstrain_ae] with x hx
    rw [hx, (elastIso Y ν).energyDensity_add, (elastIso Y ν).pairing_symm]
  simp only [strainEnergy]
  have h12 : Integrable (fun x =>
      (elastIso Y ν).energyDensity (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))) +
      2 * (elastIso Y ν).pairing
        (E.symmGrad u_bulk x - (c_bulk : Vec3 → ℝ) x • (η • (1 : Mat3)))
        (E.symmGrad u_harm x - (c_harm : Vec3 → ℝ) x • (η • (1 : Mat3))))
      (volume.restrict D.Ω) :=
    (hint_E u_harm _ (Lp.memLp c_harm)).add (hint_cross.const_mul 2)
  rw [integral_congr_ae hae_exp,
    integral_add h12 (hint_E u_bulk _ (Lp.memLp c_bulk)),
    integral_add (hint_E u_harm _ (Lp.memLp c_harm)) (hint_cross.const_mul 2),
    integral_const_mul]
  linarith

/-- **Theorem 1(1) (Concrete `H₀²(Ω)` Beltrami Representation of Bulk Modes):** -/
theorem theorem1_part1_beltrami_bulk {D : BoundedDomain} (E : ElasticSobolevSetup D)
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
  let H := mkH02BeltramiSetup D E
  have hhb : harmonicBergmanInternal H = harmonicBergman D := mkH02BeltramiSetup_harmonicBergman D E
  have hc_bulk' : c_bulk ∈ (harmonicBergmanInternal H)ᗮ := by rwa [hhb]
  obtain ⟨ψ, ⟨hψ, u_bulk, hgrad, hstress, hweq, henergy⟩, huniq⟩ :=
    theorem1_part1_beltrami_bulk_aux H hY hνlo hνhi c_bulk hc_bulk'
  refine ⟨ψ, ⟨hψ, u_bulk, ?_, ?_, hweq, henergy⟩, fun ψ' hψ' => ?_⟩
  · filter_upwards [hgrad, mkH02BeltramiSetup_hess_ae D E ψ] with x hx1 hx2
    rw [hx1, hx2]
  · filter_upwards [hstress, mkH02BeltramiSetup_hess_ae D E ψ] with x hx1 hx2
    rw [hx1, hx2]
  · exact laplL2_injective H (hψ'.1.trans hψ.symm)

theorem existsUnique_three_way_decomposition {D : BoundedDomain} (E : ElasticSobolevSetup D)
    (c : L2Dom D.Ω) :
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman D ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman D)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 := by
  let H := mkH02BeltramiSetup D E
  rw [← mkH02BeltramiSetup_harmonicBergman D E]
  exact existsUnique_three_way_decomposition_aux H c

/-- **Theorem 1(2) (Canonical Three-Way Orthogonal Decomposition and Pythagorean Splitting):**
For every `c : L2Dom D.Ω`, there is a unique orthogonal decomposition `c = c_aff + c_harm_perp + c_bulk`
into `affineSubspace D`, `harmonicBergman D ⊓ (affineSubspace D)ᗮ`, and `(harmonicBergman D)ᗮ`,
and the free elastic energy splits with zero cross-terms:
`Efree[c] = bcModulus Y ν η * ‖c_bulk‖² + Efree[c_harm_perp]`. -/
theorem theorem1_part2_canonical {D : BoundedDomain} (E : ElasticSobolevSetup D)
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
  let H := mkH02BeltramiSetup D E
  rw [← mkH02BeltramiSetup_harmonicBergman D E]
  obtain ⟨⟨c_aff, c_hp, c_bulk⟩, ⟨hc_aff, ⟨hc_hp_harm, hc_hp_orth⟩, hc_bulk, hsum⟩, huniq⟩ :=
    existsUnique_three_way_decomposition_aux H c
  obtain ⟨a₀, g, haff_ae⟩ := hc_aff
  have hc_decomp : (c : Vec3 → ℝ) =ᵐ[volume.restrict D.Ω]
      fun x => cAff a₀ g 0 x + (c_hp : Vec3 → ℝ) x + (c_bulk : Vec3 → ℝ) x := by
    have h1 := Lp.coeFn_add (c_aff + c_hp) c_bulk
    have h2 := Lp.coeFn_add c_aff c_hp
    rw [hsum]
    filter_upwards [h1, h2, haff_ae] with x hx1 hx2 hax
    simp only [hx1, hx2, Pi.add_apply, hax]
  have hsplit := theorem1_part2_pythagorean_splitting H (η := η) hY hνlo hνhi a₀ g 0
    c_hp hc_hp_harm c_bulk hc_bulk (c : Vec3 → ℝ) hc_decomp
  refine ⟨(c_aff, c_hp, c_bulk),
    ⟨⟨a₀, g, haff_ae⟩, ⟨hc_hp_harm, hc_hp_orth⟩, hc_bulk, hsum, hsplit⟩, ?_⟩
  rintro p ⟨hp1, hp2, hp3, hp4, _⟩
  exact huniq p ⟨hp1, hp2, hp3, hp4⟩

/-- Pointwise Newtonian-trial strain energy density identity (Step 1.5 algebra):
for any symmetric Hessian matrix `Hmat` with `tr Hmat = f`,
`½ ((η(1+ν)/(1-ν)) Hmat - f (η I)) : ℂ_iso : ((η(1+ν)/(1-ν)) Hmat - f (η I)) =
  (η² Y / (2 (1 - ν)²)) * ((1 - 3ν) (tr Hmat)² + (1 + ν) |Hmat|_F²)`. -/
theorem newtonian_trial_energy_density (Y ν η : ℝ)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (Hmat : Mat3) :
    (1 / 2 : ℝ) * (elastIso Y ν).energyDensity
        ((η * (1 + ν) / (1 - ν)) • Hmat - (matTrace Hmat) • (η • (1 : Mat3))) =
      (η ^ 2 * Y / (2 * (1 - ν) ^ 2)) *
        ((1 - 3 * ν) * (matTrace Hmat) ^ 2 + (1 + ν) * frobNormSq Hmat) := by
  have hsub : (η * (1 + ν) / (1 - ν)) • Hmat - (matTrace Hmat) • (η • (1 : Mat3)) =
      (η * (1 + ν) / (1 - ν)) • Hmat - (η * matTrace Hmat) • (1 : Mat3) := by
    rw [smul_smul]; ring_nf
  rw [hsub]
  simp only [ElastTensor.energyDensity]
  rw [beltrami_hooke_matrix Y ν η h1 h2 h3 Hmat]
  simp only [frobNormSq, frobInner, matTrace, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num
  field_simp [h2]
  ring

/-- **Step 1.5 Elasticity Calculation in Lean:** From `NewtonianZeroExtInput D E`,
constructs the scaled trial displacement `v₀ = (η(1+ν)/(1-ν)) • u_w ∈ E.V` and proves
`strainEnergy(v₀) + (η² Y (1 + ν) / (2 (1 - ν)²)) E_hess_ext = bcModulus Y ν η * ‖f‖²`. -/
theorem newtonian_elastic_energy_split {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (N : NewtonianZeroExtInput D E) (f : L2Dom D.Ω) :
    ∃ (v₀ : E.V) (E_hess_ext : ℝ),
      0 ≤ E_hess_ext ∧
      strainEnergy D.Ω (fun _ => elastIso Y ν) (η • (1 : Mat3)) (f : Vec3 → ℝ) (E.symmGrad v₀) +
        (η ^ 2 * Y * (1 + ν) / (2 * (1 - ν) ^ 2)) * E_hess_ext =
        bcModulus Y ν η * ‖f‖ ^ 2 ∧
      (IsConnected (closure D.Ω)ᶜ → E_hess_ext = 0 → ∃ w : H02Space D, laplH02 D w = f) := by
  have h1 : 1 + ν ≠ 0 := by linarith
  have h2 : 1 - ν ≠ 0 := by linarith
  have h3 : 1 - 2 * ν ≠ 0 := by linarith
  obtain ⟨u_w, E_hess_ext, hE_nn, htr_ae, hplanch, hzero_ext⟩ := N.newtonian_potential f
  let v₀ : E.V := (η * (1 + ν) / (1 - ν)) • u_w
  refine ⟨v₀, E_hess_ext, hE_nn, ?_, hzero_ext⟩
  have hpt_ae : (fun x => (1 / 2 : ℝ) * (elastIso Y ν).energyDensity
      (E.symmGrad v₀ x - (f : Vec3 → ℝ) x • (η • (1 : Mat3)))) =ᵐ[volume.restrict D.Ω]
      fun x => (η ^ 2 * Y / (2 * (1 - ν) ^ 2)) *
        ((1 - 3 * ν) * ((f : Vec3 → ℝ) x) ^ 2 + (1 + ν) * frobNormSq (E.symmGrad u_w x)) := by
    filter_upwards [htr_ae] with x hx
    simp only [v₀, map_smul, Pi.smul_apply, ← hx]
    exact newtonian_trial_energy_density Y ν η h1 h2 h3 (E.symmGrad u_w x)
  have hnorm_f : ∫ x in D.Ω, ((f : Vec3 → ℝ) x) ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); simp [sq]
  have hf2_int : Integrable (fun x => ((f : Vec3 → ℝ) x) ^ 2) (volume.restrict D.Ω) :=
    (Lp.memLp f).integrable_sq
  have hse : strainEnergy D.Ω (fun _ => elastIso Y ν) (η • (1 : Mat3)) (f : Vec3 → ℝ) (E.symmGrad v₀) =
      (η ^ 2 * Y / (2 * (1 - ν) ^ 2)) *
        ((1 - 3 * ν) * ‖f‖ ^ 2 + (1 + ν) * ∫ x in D.Ω, frobNormSq (E.symmGrad u_w x)) := by
    simp only [strainEnergy]
    rw [← integral_const_mul, integral_congr_ae hpt_ae, integral_const_mul,
      integral_add (hf2_int.const_mul (1 - 3 * ν)) ((E.symmGrad_sq_integrable u_w).const_mul (1 + ν)),
      integral_const_mul, integral_const_mul, hnorm_f]
  rw [hse]
  have hhess_eq : ∫ x in D.Ω, frobNormSq (E.symmGrad u_w x) = ‖f‖ ^ 2 - E_hess_ext :=
    eq_sub_of_add_eq hplanch
  rw [hhess_eq]
  simp only [bcModulus]
  field_simp [h2]
  ring

/-- **Theorem 1(3)–(4) (Universal Upper Bound and Connected-Complement Bitter–Crum Rigidity):** -/
theorem theorem1_part3_and_part4 {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E)
    (c₀ : L2Dom D.Ω) :
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) ≤
      bcModulus Y ν η * ‖c₀‖ ^ 2 ∧
    (IsConnected (closure D.Ω)ᶜ →
      (Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) =
        bcModulus Y ν η * ‖c₀‖ ^ 2 ↔ c₀ ∈ (harmonicBergman D)ᗮ)) := by
  let H := mkH02BeltramiSetup D E
  have hC := elastIso_uniformlyCoercive D.Ω hY hνlo hνhi
  have h1sym : (η • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul η
  obtain ⟨v₀, E_hess_ext, hE_nn, hsplit, hzero_ext⟩ :=
    newtonian_elastic_energy_split E hY hνlo hνhi N c₀
  have hcoef_pos : 0 < η ^ 2 * Y * (1 + ν) / (2 * (1 - ν) ^ 2) := by
    have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    have h1p : 0 < 1 + ν := by linarith
    have h1m2 : 0 < (1 - ν) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  have hE_ext_nn : 0 ≤ (η ^ 2 * Y * (1 + ν) / (2 * (1 - ν) ^ 2)) * E_hess_ext :=
    mul_nonneg (le_of_lt hcoef_pos) hE_nn
  have hle_v0 : Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) ≤
      strainEnergy D.Ω (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) (E.symmGrad v₀) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro e ⟨εw, ⟨w, rfl⟩, rfl⟩
      simp only [strainEnergy]
      exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
        (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
          fun x => (E.symmGrad_symm w x).sub (h1sym.smul _)))
    · exact ⟨E.symmGrad v₀, ⟨v₀, rfl⟩, rfl⟩
  refine ⟨by linarith, fun hconn => ?_⟩
  constructor
  · intro heq
    have hprod0 : (η ^ 2 * Y * (1 + ν) / (2 * (1 - ν) ^ 2)) * E_hess_ext = 0 := by linarith
    have hE_hess_zero : E_hess_ext = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hcoef_pos)
    obtain ⟨w, hw⟩ := hzero_ext hconn hE_hess_zero
    rw [← mkH02BeltramiSetup_harmonicBergman D E]
    change c₀ ∈ (harmonicBergmanInternal H)ᗮ
    rw [← hw]
    rw [← orthogonal_range_laplL2_eq_harmonicBergman H]
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_orthogonal] at hu
    rw [real_inner_comm]
    exact hu (H.laplL2 w) ⟨w, rfl⟩
  · intro hbulk
    obtain ⟨ψ, ⟨_, _, _, _, _, henergy⟩, _⟩ :=
      theorem1_part1_beltrami_bulk E hY hνlo hνhi c₀ hbulk
    exact henergy

/-- **Theorem 1(2) Radial Core-Shell Rigidity Corollary (via Weyl's Mean-Value Identity):**
Every radial composition profile `c₀ = c - c̄ ∈ L²(B_R)` with zero mean is orthogonal to the
harmonic Bergman space `ℋ(B_R)`, and hence satisfies exact Bitter–Crum rigidity
`Efree[c₀; B_R] = (η² Y / (1 - ν)) ‖c₀‖²`. -/
theorem theorem1_part2_radial_coreshell_rigidity {R Y ν η : ℝ}
    {D : BoundedDomain} (E : ElasticSobolevSetup D)
    (W : WeylMeanValueInput R D)
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c₀ : L2Dom D.Ω) (g : ℝ → ℝ)
    (hrad : ∀ᵐ x ∂(volume.restrict D.Ω), c₀ x = g (normSq3 x))
    (hmean : (∫ x in D.Ω, c₀ x) = 0) :
    c₀ ∈ (harmonicBergman D)ᗮ ∧
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) =
      bcModulus Y ν η * ‖c₀‖ ^ 2 := by
  have hbulk : c₀ ∈ (harmonicBergman D)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro h hh
    rw [L2.inner_def]
    have hcomm : ∫ x in D.Ω, inner ℝ ((h : Vec3 → ℝ) x) ((c₀ : Vec3 → ℝ) x) =
        ∫ x in D.Ω, (c₀ : Vec3 → ℝ) x * (h : Vec3 → ℝ) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
    rw [hcomm, W.radial_mean_value c₀ g hrad h hh, hmean, mul_zero]
  refine ⟨hbulk, ?_⟩
  obtain ⟨ψ, ⟨_, _, _, _, _, henergy⟩, _⟩ :=
    theorem1_part1_beltrami_bulk E hY hνlo hνhi c₀ hbulk
  exact henergy

/-- **Theorem 1(3) (Complete Two-Sided Universal Bitter–Crum Bracket on Canonical Decomposition):**
For every `c : L2Dom D.Ω`, its canonical three-way decomposition `c = c_aff + c_harm_perp + c_bulk`
obeys `bcModulus Y ν η * ‖c_bulk‖² ≤ Efree[c] ≤ bcModulus Y ν η * ‖c_harm_perp + c_bulk‖²`. -/
theorem theorem1_part3_universal_bracket {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E)
    (c : L2Dom D.Ω) :
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman D ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman D)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 ∧
      bcModulus Y ν η * ‖p.2.2‖ ^ 2 ≤
        Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c : Vec3 → ℝ) ∧
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c : Vec3 → ℝ) ≤
        bcModulus Y ν η * ‖p.2.1 + p.2.2‖ ^ 2 := by
  have hC := elastIso_uniformlyCoercive D.Ω hY hνlo hνhi
  have h1sym : (η • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul η
  obtain ⟨⟨c_aff, c_hp, c_bulk⟩, ⟨hc_aff, ⟨hc_hp_harm, hc_hp_orth⟩, hc_bulk, hsum, hsplit⟩, huniq⟩ :=
    theorem1_part2_canonical E (η := η) hY hνlo hνhi c
  have hEharm_nn : 0 ≤ Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_hp : Vec3 → ℝ) := by
    apply le_csInf
    · exact ⟨strainEnergy D.Ω (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_hp : Vec3 → ℝ) (E.symmGrad 0),
        E.symmGrad 0, ⟨0, rfl⟩, rfl⟩
    · rintro e ⟨εw, ⟨w, rfl⟩, rfl⟩
      simp only [strainEnergy]
      exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
        (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
          fun x => (E.symmGrad_symm w x).sub (h1sym.smul _)))
  have hEharm_ub := (theorem1_part3_and_part4 E hY hνlo hνhi hη N c_hp).1
  have horth : inner ℝ c_hp c_bulk = 0 :=
    (Submodule.mem_orthogonal _ _).mp hc_bulk c_hp hc_hp_harm
  have hpyth : ‖c_hp + c_bulk‖ ^ 2 = ‖c_hp‖ ^ 2 + ‖c_bulk‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  refine ⟨(c_aff, c_hp, c_bulk),
    ⟨hc_aff, ⟨hc_hp_harm, hc_hp_orth⟩, hc_bulk, hsum, by linarith, by rw [hsplit, hpyth]; linarith⟩, ?_⟩
  rintro p ⟨hp1, hp2, hp3, hp4, _⟩
  exact (existsUnique_three_way_decomposition E c).unique ⟨hp1, hp2, hp3, hp4⟩
    ⟨hc_aff, ⟨hc_hp_harm, hc_hp_orth⟩, hc_bulk, hsum⟩

/-- Every bulk mode `c_bulk ∈ ℋ(Ω)ᗮ` has zero mean on `Ω`, hence `Efree[c_bulk] = EBCBounded[c_bulk]`. -/
theorem integral_eq_zero_of_mem_harmonicBergman_orth {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergman D)ᗮ) :
    (∫ x in D.Ω, (c_bulk : Vec3 → ℝ) x) = 0 ∧
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_bulk : Vec3 → ℝ) =
      EBCBounded D.Ω Y ν η (c_bulk : Vec3 → ℝ) := by
  let H := mkH02BeltramiSetup D E
  have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  have h1_memLp : MemLp (fun _ : Vec3 => (1 : ℝ)) 2 (volume.restrict D.Ω) := memLp_const 1
  let oneL2 : L2Dom D.Ω := h1_memLp.toLp (fun _ : Vec3 => (1 : ℝ))
  have hone_harm : oneL2 ∈ harmonicBergman D := by
    rw [← mkH02BeltramiSetup_harmonicBergman D E]
    refine affineSubspace_le_harmonicBergman H ⟨1, 0, ?_⟩
    filter_upwards [MemLp.coeFn_toLp h1_memLp] with x hx
    simpa [oneL2, cAff, dot3] using hx
  have hinner0 : inner ℝ oneL2 c_bulk = 0 :=
    (Submodule.mem_orthogonal _ _).mp hc_bulk oneL2 hone_harm
  have hmean0 : ∫ x in D.Ω, (c_bulk : Vec3 → ℝ) x = 0 := by
    rw [L2.inner_def] at hinner0
    have hae : (fun x => inner ℝ (oneL2 x) ((c_bulk : Vec3 → ℝ) x)) =ᵐ[volume.restrict D.Ω]
        fun x => (c_bulk : Vec3 → ℝ) x := by
      filter_upwards [MemLp.coeFn_toLp h1_memLp] with x hx
      change inner ℝ ((h1_memLp.toLp (fun _ : Vec3 => (1 : ℝ)) : Vec3 → ℝ) x) _ = _
      rw [hx]; simp
    rw [integral_congr_ae hae] at hinner0
    exact hinner0
  refine ⟨hmean0, ?_⟩
  obtain ⟨_, ⟨_, _, _, _, _, henergy⟩, _⟩ := theorem1_part1_beltrami_bulk E hY hνlo hνhi c_bulk hc_bulk
  rw [henergy]
  simp only [EBCBounded, meanOn, hmean0, zero_div, sub_zero]
  congr 1
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [sq]

/-- **Theorem 1(4) Strict Relaxation Corollary:**
When `(closure D.Ω)ᶜ` is connected and `η ≠ 0`, every nonzero harmonic mode `h ∈ ℋ(Ω)` with
zero mean experiences strict free-surface relaxation: `Efree[h; Ω] < EBCBounded[h; Ω]`. -/
theorem strict_relaxation_nonconst_harmonic {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Y ν η : ℝ} (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E)
    (hconn : IsConnected (closure D.Ω)ᶜ)
    (h : L2Dom D.Ω) (hh_harm : h ∈ harmonicBergman D) (hh_ne : h ≠ 0)
    (hh_mean : ∫ x in D.Ω, (h : Vec3 → ℝ) x = 0) :
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (h : Vec3 → ℝ) <
      EBCBounded D.Ω Y ν η (h : Vec3 → ℝ) := by
  have hnorm_eq : EBCBounded D.Ω Y ν η (h : Vec3 → ℝ) = bcModulus Y ν η * ‖h‖ ^ 2 := by
    simp only [EBCBounded, meanOn, hh_mean, zero_div, sub_zero]
    congr 1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [sq]
  rw [hnorm_eq]
  obtain ⟨hle, hiff⟩ := theorem1_part3_and_part4 E hY hνlo hνhi hη N h
  refine lt_of_le_of_ne hle fun heq => ?_
  have horth : h ∈ (harmonicBergman D)ᗮ := (hiff hconn).mp heq
  have h0 : inner ℝ h h = 0 := (Submodule.mem_orthogonal _ _).mp horth h hh_harm
  exact hh_ne (inner_self_eq_zero.mp h0)

end CoherentPhaseLaw.Proofs.Theorem1

end
