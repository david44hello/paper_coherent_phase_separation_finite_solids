-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linear Elasticity Variational Foundations & Lax–Milgram Theorem

Proves from first principles in Mathlib (zero external PDE axioms beyond Korn's 2nd inequality
in `ElasticSobolevSetup`):
1. General Lax–Milgram Theorem (`lax_milgram`) on real Hilbert spaces via Riesz representation
   (`InnerProductSpace.toDual`) and Banach's contraction mapping theorem (`ContractingWith`).
2. Existence, uniqueness, and variational minimality of the traction-free elastic equilibrium
   displacement `u[c] ∈ E.V` on any bounded domain equipped with `ElasticSobolevSetup`.
3. Exact stress-trace bilinear energy identity `B(c₁, c₂) = -(η/2) ∫_Ω tr(σ[c₁]) c₂ dV`.
4. Pointwise Loewner monotonicity of `Efree` (Theorem 5(1)).
-/

@[expose] public section

namespace CoherentPhaseLaw

open scoped BigOperators Matrix
open MeasureTheory CoherentPhaseLaw.Inputs

/-! ## 1. Basic Frobenius & Elasticity Tensor Algebra -/

lemma frobInner_comm (A B : Mat3) : frobInner A B = frobInner B A := by
  simp only [frobInner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma frobInner_add_left (A₁ A₂ B : Mat3) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobInner_add_right (A B₁ B₂ : Mat3) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  rw [frobInner_comm, frobInner_add_left, frobInner_comm B₁ A, frobInner_comm B₂ A]

lemma frobInner_sub_left (A₁ A₂ B : Mat3) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [frobInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_sub_right (A B₁ B₂ : Mat3) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  rw [frobInner_comm, frobInner_sub_left, frobInner_comm B₁ A, frobInner_comm B₂ A]

lemma frobInner_smul_left (r : ℝ) (A B : Mat3) :
    frobInner (r • A) B = r * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

lemma frobInner_smul_right (r : ℝ) (A B : Mat3) :
    frobInner A (r • B) = r * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

lemma frobInner_zero_left (B : Mat3) : frobInner 0 B = 0 := by
  simp [frobInner]

lemma frobInner_zero_right (A : Mat3) : frobInner A 0 = 0 := by
  simp [frobInner]

lemma frobNormSq_nonneg (A : Mat3) : 0 ≤ frobNormSq A := by
  simp only [frobNormSq, frobInner]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

lemma frobInner_one_right (A : Mat3) : frobInner A (1 : Mat3) = matTrace A := by
  simp only [frobInner, matTrace, Matrix.one_apply, Fin.sum_univ_three]
  norm_num

lemma frobInner_one_left (A : Mat3) : frobInner (1 : Mat3) A = matTrace A := by
  rw [frobInner_comm, frobInner_one_right]

lemma ElastTensor.pairing_symm (C : ElastTensor) (A B : Mat3) :
    C.pairing A B = C.pairing B A := by
  simp only [ElastTensor.pairing]
  rw [frobInner_comm, C.symm]

lemma ElastTensor.pairing_add_left (C : ElastTensor) (A₁ A₂ B : Mat3) :
    C.pairing (A₁ + A₂) B = C.pairing A₁ B + C.pairing A₂ B := by
  simp only [ElastTensor.pairing, frobInner_add_left]

lemma ElastTensor.pairing_add_right (C : ElastTensor) (A B₁ B₂ : Mat3) :
    C.pairing A (B₁ + B₂) = C.pairing A B₁ + C.pairing A B₂ := by
  simp only [ElastTensor.pairing, map_add, frobInner_add_right]

lemma ElastTensor.pairing_sub_left (C : ElastTensor) (A₁ A₂ B : Mat3) :
    C.pairing (A₁ - A₂) B = C.pairing A₁ B - C.pairing A₂ B := by
  simp only [ElastTensor.pairing, frobInner_sub_left]

lemma ElastTensor.pairing_sub_right (C : ElastTensor) (A B₁ B₂ : Mat3) :
    C.pairing A (B₁ - B₂) = C.pairing A B₁ - C.pairing A B₂ := by
  simp only [ElastTensor.pairing, map_sub, frobInner_sub_right]

lemma ElastTensor.pairing_smul_left (C : ElastTensor) (r : ℝ) (A B : Mat3) :
    C.pairing (r • A) B = r * C.pairing A B := by
  simp only [ElastTensor.pairing, frobInner_smul_left]

lemma ElastTensor.pairing_smul_right (C : ElastTensor) (r : ℝ) (A B : Mat3) :
    C.pairing A (r • B) = r * C.pairing A B := by
  simp only [ElastTensor.pairing, map_smul, frobInner_smul_right]

lemma ElastTensor.energyDensity_add (C : ElastTensor) (A B : Mat3) :
    C.energyDensity (A + B) = C.energyDensity A + 2 * C.pairing A B + C.energyDensity B := by
  change C.pairing (A + B) (A + B) = _
  rw [C.pairing_add_left, C.pairing_add_right, C.pairing_add_right, C.pairing_symm B A]
  change C.energyDensity A + C.pairing A B + (C.pairing A B + C.energyDensity B) = _
  ring

lemma ElastTensor.energyDensity_sub (C : ElastTensor) (A B : Mat3) :
    C.energyDensity (A - B) = C.energyDensity A - 2 * C.pairing A B + C.energyDensity B := by
  change C.pairing (A - B) (A - B) = _
  rw [C.pairing_sub_left, C.pairing_sub_right, C.pairing_sub_right, C.pairing_symm B A]
  change C.energyDensity A - C.pairing A B - (C.pairing A B - C.energyDensity B) = _
  ring

lemma ElastTensor.energyDensity_zero (C : ElastTensor) : C.energyDensity 0 = 0 := by
  simp [ElastTensor.energyDensity, frobInner_zero_left]

lemma ElastTensor.energyDensity_nonneg_ae_of_coercive {Ω : Set Vec3} {C : Vec3 → ElastTensor}
    {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn Ω C c₀ C₀)
    {E : Vec3 → Mat3} (hE : ∀ x, (E x).IsSymm) :
    ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (C x).energyDensity (E x) := by
  filter_upwards [hC.2.2.2] with x hx
  have h1 := (hx (E x) (hE x)).1
  have h2 : 0 ≤ c₀ * frobNormSq (E x) := mul_nonneg (le_of_lt hC.1) (frobNormSq_nonneg (E x))
  linarith

private def basisMat3 (i j : Fin 3) : Mat3 :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

private lemma mat3_eq_sum_basis (M : Mat3) :
    M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • basisMat3 i j := by
  ext a b
  simp only [Matrix.sum_apply, basisMat3, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp

private lemma ElastTensor.pairing_sum_left {ι : Type*} (C : ElastTensor) (s : Finset ι)
    (f : ι → Mat3) (B : Mat3) :
    C.pairing (∑ i ∈ s, f i) B = ∑ i ∈ s, C.pairing (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ElastTensor.pairing, frobInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, C.pairing_add_left, ih, Finset.sum_insert ha]

private lemma ElastTensor.pairing_sum_right {ι : Type*} (C : ElastTensor) (A : Mat3)
    (s : Finset ι) (g : ι → Mat3) :
    C.pairing A (∑ i ∈ s, g i) = ∑ i ∈ s, C.pairing A (g i) := by
  rw [C.pairing_symm, C.pairing_sum_left]
  exact Finset.sum_congr rfl fun i _ => C.pairing_symm _ _

private lemma elastTensor_pairing_eq_sum (C : ElastTensor) (A B : Mat3) :
    C.pairing A B =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (A i j * B k l) * C.pairing (basisMat3 i j) (basisMat3 k l) := by
  conv_lhs => rw [mat3_eq_sum_basis A]
  rw [C.pairing_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.pairing_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.pairing_smul_left]
  conv_lhs => rw [mat3_eq_sum_basis B]
  rw [C.pairing_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C.pairing_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [C.pairing_smul_right]; ring

/-- General integrability of `(C x).pairing (A x) (B x)` proved from measurability and
a.e. coercivity of `C` plus `L²` integrability of symmetric matrix fields `A, B`. -/
theorem integrable_elastTensor_pairing {Ω : Set Vec3} {C : Vec3 → ElastTensor}
    {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn Ω C c₀ C₀)
    {A B : Vec3 → Mat3}
    (hAsym : ∀ x, (A x).IsSymm) (hBsym : ∀ x, (B x).IsSymm)
    (hAm : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (volume.restrict Ω))
    (hBm : ∀ i j : Fin 3, AEStronglyMeasurable (fun x => B x i j) (volume.restrict Ω))
    (hAsq : Integrable (fun x => frobNormSq (A x)) (volume.restrict Ω))
    (hBsq : Integrable (fun x => frobNormSq (B x)) (volume.restrict Ω)) :
    Integrable (fun x => (C x).pairing (A x) (B x)) (volume.restrict Ω) := by
  have hmeas : AEStronglyMeasurable (fun x => (C x).pairing (A x) (B x)) (volume.restrict Ω) := by
    have heq : (fun x => (C x).pairing (A x) (B x)) =
        fun x => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (A x i j * B x k l) * (C x).pairing (basisMat3 i j) (basisMat3 k l) :=
      funext fun x => elastTensor_pairing_eq_sum (C x) (A x) (B x)
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun j _ =>
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun k _ =>
      Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun l _ => ?_
    exact ((hAm i j).mul (hBm k l)).mul (hC.2.2.1 (basisMat3 i j) (basisMat3 k l))
  have hdom : Integrable (fun x => (C₀ / 2) * (frobNormSq (A x) + frobNormSq (B x)))
      (volume.restrict Ω) := (hAsq.add hBsq).const_mul (C₀ / 2)
  refine hdom.mono' hmeas ?_
  filter_upwards [hC.2.2.2] with x hx
  have hpos_add : 0 ≤ (C x).energyDensity (A x + B x) := by
    have h1 := (hx (A x + B x) ((hAsym x).add (hBsym x))).1
    have h2 : 0 ≤ c₀ * frobNormSq (A x + B x) := mul_nonneg (le_of_lt hC.1) (frobNormSq_nonneg _)
    linarith
  have hpos_sub : 0 ≤ (C x).energyDensity (A x - B x) := by
    have h1 := (hx (A x - B x) ((hAsym x).sub (hBsym x))).1
    have h2 : 0 ≤ c₀ * frobNormSq (A x - B x) := mul_nonneg (le_of_lt hC.1) (frobNormSq_nonneg _)
    linarith
  rw [(C x).energyDensity_add] at hpos_add
  rw [(C x).energyDensity_sub] at hpos_sub
  have hAhi := (hx (A x) (hAsym x)).2
  have hBhi := (hx (B x) (hBsym x)).2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

lemma Inputs.ElasticSobolevSetup.pairing_integrable {D : BoundedDomain} (E : ElasticSobolevSetup D)
    (C : Vec3 → ElastTensor) (c₀ C₀ : ℝ) (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    (u v : E.V) :
    Integrable (fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad v x)) (volume.restrict D.Ω) :=
  integrable_elastTensor_pairing hC (E.symmGrad_symm u) (E.symmGrad_symm v)
    (E.symmGrad_aestronglyMeasurable u) (E.symmGrad_aestronglyMeasurable v)
    (E.symmGrad_sq_integrable u) (E.symmGrad_sq_integrable v)

lemma Inputs.ElasticSobolevSetup.eigen_pairing_integrable {D : BoundedDomain} (E : ElasticSobolevSetup D)
    (C : Vec3 → ElastTensor) (c₀ C₀ : ℝ) (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    (ε₀ : Mat3) (hε₀ : ε₀.IsSymm) (c : Vec3 → ℝ) (hc : MemLp c 2 (volume.restrict D.Ω))
    (v : E.V) :
    Integrable (fun x => (C x).pairing (E.symmGrad v x) (c x • ε₀)) (volume.restrict D.Ω) := by
  refine integrable_elastTensor_pairing hC (E.symmGrad_symm v) (fun x => hε₀.smul (c x))
    (E.symmGrad_aestronglyMeasurable v) (fun i j => ?_) (E.symmGrad_sq_integrable v) ?_
  · simpa [Matrix.smul_apply, smul_eq_mul] using hc.aestronglyMeasurable.mul_const (ε₀ i j)
  · have hpt : (fun x => frobNormSq (c x • ε₀)) = fun x => frobNormSq ε₀ * (c x) ^ 2 := by
      ext x
      simp only [frobNormSq, frobInner, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hpt]
    exact hc.integrable_sq.const_mul (frobNormSq ε₀)

lemma Inputs.ElasticSobolevSetup.eigen_self_integrable {D : BoundedDomain} (_ : ElasticSobolevSetup D)
    (C : Vec3 → ElastTensor) (c₀ C₀ : ℝ) (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    (ε₀ : Mat3) (hε₀ : ε₀.IsSymm) (c : Vec3 → ℝ) (hc : MemLp c 2 (volume.restrict D.Ω)) :
    Integrable (fun x => (C x).energyDensity (c x • ε₀)) (volume.restrict D.Ω) := by
  have hm : ∀ i j : Fin 3,
      AEStronglyMeasurable (fun x => (c x • ε₀) i j) (volume.restrict D.Ω) := fun i j => by
    simpa [Matrix.smul_apply, smul_eq_mul] using hc.aestronglyMeasurable.mul_const (ε₀ i j)
  have hsq : Integrable (fun x => frobNormSq (c x • ε₀)) (volume.restrict D.Ω) := by
    have hpt : (fun x => frobNormSq (c x • ε₀)) = fun x => frobNormSq ε₀ * (c x) ^ 2 := by
      ext x
      simp only [frobNormSq, frobInner, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hpt]
    exact hc.integrable_sq.const_mul (frobNormSq ε₀)
  exact integrable_elastTensor_pairing hC (fun x => hε₀.smul (c x)) (fun x => hε₀.smul (c x))
    hm hm hsq hsq

namespace Proofs

/-! ## 2. Real Lax–Milgram Theorem (Proved in Lean from Mathlib!) -/

/-- **Lax–Milgram Theorem on Real Hilbert Spaces** (Brezis, Cor. 5.8):
For any bounded coercive bilinear form `a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` on a real Hilbert space `V`
and any continuous linear functional `L : V →L[ℝ] ℝ`, there exists a unique `u : V` such that
`a u v = L v` for all `v : V`.

Proved directly in Lean from Mathlib's Riesz representation (`InnerProductSpace.toDual`)
and Banach's contraction mapping theorem (`ContractingWith.fixedPoint`). -/
theorem lax_milgram {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbdd : ∀ u v : V, |a u v| ≤ C * ‖u‖ * ‖v‖)
    (hcoerc : ∀ v : V, c * ‖v‖ ^ 2 ≤ a v v)
    (L : V →L[ℝ] ℝ) :
    ∃! u : V, ∀ v : V, a u v = L v := by
  -- Step 1: Represent `v ↦ a u v` via Riesz representation as `⟪A u, v⟫ = a u v`.
  have ha_cont : ∀ u : V, Continuous (fun v => a u v) := by
    intro u
    exact ((a u).mkContinuous (C * ‖u‖) fun v => by
      simpa [Real.norm_eq_abs] using hbdd u v).continuous
  let Afun : V → V := fun u =>
    (InnerProductSpace.toDual ℝ V).symm ⟨a u, ha_cont u⟩
  have hA_inner : ∀ u v : V, inner ℝ (Afun u) v = a u v := by
    intro u v
    have h := (InnerProductSpace.toDual ℝ V).apply_symm_apply ⟨a u, ha_cont u⟩
    exact congr_fun (congr_arg DFunLike.coe h) v
  have hA_sub : ∀ u₁ u₂ : V, Afun u₁ - Afun u₂ = Afun (u₁ - u₂) := by
    intro u₁ u₂
    apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left, hA_inner, hA_inner, hA_inner, map_sub, LinearMap.sub_apply]
  have hA_norm : ∀ d : V, ‖Afun d‖ ≤ C * ‖d‖ := by
    intro d
    by_cases hAd : ‖Afun d‖ = 0
    · rw [hAd]; exact mul_nonneg (le_of_lt hC) (norm_nonneg d)
    · have hpos : 0 < ‖Afun d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAd)
      have hsq : ‖Afun d‖ ^ 2 = a d (Afun d) := by
        rw [← hA_inner d (Afun d), real_inner_self_eq_norm_sq]
      have hle : ‖Afun d‖ ^ 2 ≤ C * ‖d‖ * ‖Afun d‖ := by
        rw [hsq]
        exact le_trans (le_abs_self _) (hbdd d (Afun d))
      nlinarith
  -- Step 2: Represent `L` as `⟪w, v⟫ = L v`.
  let w : V := (InnerProductSpace.toDual ℝ V).symm L
  have hw_inner : ∀ v : V, inner ℝ w v = L v := by
    intro v
    have h := (InnerProductSpace.toDual ℝ V).apply_symm_apply L
    exact congr_fun (congr_arg DFunLike.coe h) v
  -- Step 3: Show `c ≤ C` (or handle V = {0}), then contract with `τ = c / C²`.
  by_cases htriv : ∀ v : V, v = 0
  · refine ⟨0, fun v => ?_, fun u _ => htriv u⟩
    rw [htriv v, map_zero, map_zero]
  · push Not at htriv
    obtain ⟨v₀, hv₀⟩ := htriv
    have hv₀_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
    have hc_le_C : c ≤ C := by
      have h1 : c * ‖v₀‖ ^ 2 ≤ a v₀ v₀ := hcoerc v₀
      have h2 : a v₀ v₀ ≤ C * ‖v₀‖ * ‖v₀‖ := le_trans (le_abs_self _) (hbdd v₀ v₀)
      nlinarith
    let τ : ℝ := c / C ^ 2
    have hτ_pos : 0 < τ := div_pos hc (sq_pos_of_pos hC)
    have hq_nonneg : 0 ≤ 1 - c ^ 2 / C ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hC)]
      nlinarith
    have hq_lt_one : 1 - c ^ 2 / C ^ 2 < 1 := by
      have : 0 < c ^ 2 / C ^ 2 := div_pos (sq_pos_of_pos hc) (sq_pos_of_pos hC)
      linarith
    let K : NNReal := ⟨Real.sqrt (1 - c ^ 2 / C ^ 2), Real.sqrt_nonneg _⟩
    have hK_lt : K < 1 := by
      change Real.sqrt (1 - c ^ 2 / C ^ 2) < 1
      rw [Real.sqrt_lt' one_pos]
      simpa using hq_lt_one
    let T : V → V := fun u => u - τ • (Afun u - w)
    have hT_lip : LipschitzWith K T := by
      refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hdiff : T u₁ - T u₂ = (u₁ - u₂) - τ • Afun (u₁ - u₂) := by
        simp only [T]
        rw [← hA_sub u₁ u₂]
        abel_nf
        module
      rw [hdiff]
      set d := u₁ - u₂
      have hsq : ‖d - τ • Afun d‖ ^ 2 ≤ (1 - c ^ 2 / C ^ 2) * ‖d‖ ^ 2 := by
        have hdot : inner ℝ d (τ • Afun d) = τ * a d d := by
          rw [inner_smul_right, real_inner_comm (Afun d) d, hA_inner d d]
        have hns : ‖τ • Afun d‖ = τ * ‖Afun d‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
        rw [norm_sub_sq_real, hdot, hns]
        have h1 : c * ‖d‖ ^ 2 ≤ a d d := hcoerc d
        have h2 : ‖Afun d‖ ^ 2 ≤ (C * ‖d‖) ^ 2 := by
          nlinarith [hA_norm d, norm_nonneg (Afun d)]
        have hτC : τ ^ 2 * C ^ 2 = c ^ 2 / C ^ 2 := by
          simp only [τ]; field_simp [ne_of_gt hC]
        have h2τc : 2 * τ * c = 2 * (c ^ 2 / C ^ 2) := by
          simp only [τ]; field_simp [ne_of_gt hC]
        have h3 : (τ * ‖Afun d‖) ^ 2 ≤ (c ^ 2 / C ^ 2) * ‖d‖ ^ 2 := by
          calc (τ * ‖Afun d‖) ^ 2 = τ ^ 2 * ‖Afun d‖ ^ 2 := by ring
            _ ≤ τ ^ 2 * (C * ‖d‖) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
            _ = (τ ^ 2 * C ^ 2) * ‖d‖ ^ 2 := by ring
            _ = (c ^ 2 / C ^ 2) * ‖d‖ ^ 2 := by rw [hτC]
        nlinarith
      have hK_sq : ((K : ℝ) * ‖d‖) ^ 2 = (1 - c ^ 2 / C ^ 2) * ‖d‖ ^ 2 := by
        have hKval : (K : ℝ) = Real.sqrt (1 - c ^ 2 / C ^ 2) := rfl
        rw [hKval, mul_pow, Real.sq_sqrt hq_nonneg]
      have hle_sq : ‖d - τ • Afun d‖ ^ 2 ≤ ((K : ℝ) * ‖d‖) ^ 2 := by linarith
      nlinarith [norm_nonneg (d - τ • Afun d),
        mul_nonneg (NNReal.coe_nonneg K) (norm_nonneg d)]
    have hcontr : ContractingWith K T := ⟨hK_lt, hT_lip⟩
    let u := hcontr.fixedPoint T
    have hu_fix : T u = u := hcontr.fixedPoint_isFixedPt
    have hAu_eq_w : Afun u = w := by
      have h0 : τ • (Afun u - w) = 0 := by
        have hfix : u - τ • (Afun u - w) = u := hu_fix
        exact sub_eq_self.mp hfix
      rcases smul_eq_zero.mp h0 with hτ0 | hdiff0
      · exact absurd hτ0 (ne_of_gt hτ_pos)
      · exact sub_eq_zero.mp hdiff0
    refine ⟨u, fun v => ?_, fun u' hu' => ?_⟩
    · rw [← hA_inner u v, hAu_eq_w, hw_inner v]
    · have hAu' : Afun u' = w := by
        apply ext_inner_right ℝ
        intro v
        rw [hA_inner u' v, hu' v, hw_inner v]
      have hfix' : Function.IsFixedPt T u' := by simp [Function.IsFixedPt, T, hAu']
      exact hcontr.fixedPoint_unique hfix'

/-! ## 3. Equilibrium Existence, Uniqueness, and Variational Minimality (Theorem 1 Step 1.1) -/

/-- Exact square-completion expansion for `strainEnergy` around any displacement `u ∈ E.V`. -/
lemma strainEnergy_expand {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω))
    (u w : E.V) :
    strainEnergy D.Ω C ε₀ c (E.symmGrad (u + w)) =
      strainEnergy D.Ω C ε₀ c (E.symmGrad u) +
      (∫ x in D.Ω, (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x)) +
      (1 / 2 : ℝ) * ∫ x in D.Ω, (C x).energyDensity (E.symmGrad w x) := by
  have h1 : Integrable (fun x => (C x).energyDensity (E.symmGrad u x)) (volume.restrict D.Ω) :=
    E.pairing_integrable C c₀ C₀ hC u u
  have h2 : Integrable (fun x => (C x).pairing (E.symmGrad u x) (c x • ε₀)) (volume.restrict D.Ω) :=
    E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc u
  have h3 : Integrable (fun x => (C x).energyDensity (c x • ε₀)) (volume.restrict D.Ω) :=
    E.eigen_self_integrable C c₀ C₀ hC ε₀ hε₀ c hc
  have h4 : Integrable (fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad w x)) (volume.restrict D.Ω) :=
    E.pairing_integrable C c₀ C₀ hC u w
  have h5 : Integrable (fun x => (C x).pairing (E.symmGrad w x) (c x • ε₀)) (volume.restrict D.Ω) :=
    E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc w
  have h6 : Integrable (fun x => (C x).energyDensity (E.symmGrad w x)) (volume.restrict D.Ω) :=
    E.pairing_integrable C c₀ C₀ hC w w
  have hA : Integrable (fun x => (C x).energyDensity (E.symmGrad u x - c x • ε₀)) (volume.restrict D.Ω) := by
    have heq : (fun x => (C x).energyDensity (E.symmGrad u x - c x • ε₀)) =
        fun x => (C x).energyDensity (E.symmGrad u x) -
          2 * (C x).pairing (E.symmGrad u x) (c x • ε₀) +
          (C x).energyDensity (c x • ε₀) := by
      ext x; exact (C x).energyDensity_sub _ _
    rw [heq]
    exact (h1.sub (h2.const_mul 2)).add h3
  have hB : Integrable (fun x => (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x))
      (volume.restrict D.Ω) := by
    have heq : (fun x => (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x)) =
        fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad w x) -
          (C x).pairing (E.symmGrad w x) (c x • ε₀) := by
      ext x
      rw [(C x).pairing_sub_left, (C x).pairing_symm (c x • ε₀) (E.symmGrad w x)]
    rw [heq]
    exact h4.sub h5
  have hpt : (fun x => (C x).energyDensity (E.symmGrad (u + w) x - c x • ε₀)) =
      fun x => (C x).energyDensity (E.symmGrad u x - c x • ε₀) +
        2 * (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x) +
        (C x).energyDensity (E.symmGrad w x) := by
    ext x
    have hlin : E.symmGrad (u + w) x - c x • ε₀ = (E.symmGrad u x - c x • ε₀) + E.symmGrad w x := by
      simp only [map_add, Pi.add_apply]
      abel
    rw [hlin, (C x).energyDensity_add]
  simp only [strainEnergy]
  rw [hpt]
  have hint1 : ∫ x in D.Ω, ((C x).energyDensity (E.symmGrad u x - c x • ε₀) +
      2 * (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x) +
      (C x).energyDensity (E.symmGrad w x)) =
      (∫ x in D.Ω, ((C x).energyDensity (E.symmGrad u x - c x • ε₀) +
        2 * (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x))) +
      (∫ x in D.Ω, (C x).energyDensity (E.symmGrad w x)) :=
    integral_add (hA.add (hB.const_mul 2)) h6
  have hint2 : ∫ x in D.Ω, ((C x).energyDensity (E.symmGrad u x - c x • ε₀) +
      2 * (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x)) =
      (∫ x in D.Ω, (C x).energyDensity (E.symmGrad u x - c x • ε₀)) +
      (∫ x in D.Ω, 2 * (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad w x)) :=
    integral_add hA (hB.const_mul 2)
  rw [hint1, hint2, integral_const_mul]
  ring

/-- **Variational optimality criterion:** If `u ∈ E.V` satisfies the weak traction-free equilibrium
equation `∫_Ω (ℂ : (ε(u) - c ε₀)) : ε(v) dV = 0` for all `v ∈ E.V`, then `u` is a global minimizer
of `strainEnergy` over `E.V`, and `Efree D.Ω E.strainSet C ε₀ c = strainEnergy D.Ω C ε₀ c (E.symmGrad u)`. -/
theorem efree_eq_of_weak_equilibrium {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω))
    (u : E.V)
    (heq : ∀ v : E.V,
      ∫ x in D.Ω, (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad v x) = 0) :
    Efree D.Ω E.strainSet C ε₀ c = strainEnergy D.Ω C ε₀ c (E.symmGrad u) := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro e ⟨εv, ⟨v, rfl⟩, rfl⟩
      simp only [strainEnergy]
      apply mul_nonneg (by norm_num)
      exact integral_nonneg_of_ae (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
        fun x => (E.symmGrad_symm v x).sub (hε₀.smul (c x)))
    · exact ⟨E.symmGrad u, ⟨u, rfl⟩, rfl⟩
  · apply le_csInf
    · exact ⟨strainEnergy D.Ω C ε₀ c (E.symmGrad u), E.symmGrad u, ⟨u, rfl⟩, rfl⟩
    · rintro e ⟨εv, ⟨v, rfl⟩, rfl⟩
      have hv : v = u + (v - u) := by abel
      rw [hv, strainEnergy_expand E hC hε₀ hc u (v - u), heq (v - u), add_zero]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ x in D.Ω, (C x).energyDensity (E.symmGrad (v - u) x) := by
        apply mul_nonneg (by norm_num)
        exact integral_nonneg_of_ae (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
          (E.symmGrad_symm (v - u)))
      linarith

/-- **Existence and Uniqueness of Traction-Free Elastic Equilibrium** (Theorem 1 Step 1.1):
Given `ElasticSobolevSetup D` (Nitsche's 2nd Korn inequality) and uniformly coercive `ℂ`,
for every `c ∈ L²(Ω)` there exists a unique `u ∈ E.V` solving the weak traction-free equilibrium
equation `∫_Ω (ℂ : (ε(u) - c ε₀)) : ε(v) dV = 0` for all `v ∈ E.V`. -/
theorem existsUnique_tractionFree_equilibrium {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω)) :
    ∃! u : E.V, ∀ v : E.V,
      ∫ x in D.Ω, (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad v x) = 0 := by
  obtain ⟨M, hM, hMbdd⟩ := E.symmGrad_bdd
  obtain ⟨cK, hcK, hKorn⟩ := E.korn_second
  -- Construct bilinear form `a(u, v) = ∫_Ω ε(u) : ℂ : ε(v) dV`
  let a : E.V →ₗ[ℝ] E.V →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∫ x in D.Ω, (C x).pairing (E.symmGrad u x) (E.symmGrad v x)
          map_add' := fun v₁ v₂ => by
            have h1 := E.pairing_integrable C c₀ C₀ hC u v₁
            have h2 := E.pairing_integrable C c₀ C₀ hC u v₂
            have hpt : (fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad (v₁ + v₂) x)) =
                fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad v₁ x) +
                  (C x).pairing (E.symmGrad u x) (E.symmGrad v₂ x) := by
              ext x; simp only [map_add, Pi.add_apply, ElastTensor.pairing_add_right]
            rw [hpt, integral_add h1 h2]
          map_smul' := fun r v => by
            have hpt : (fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad (r • v) x)) =
                fun x => r * (C x).pairing (E.symmGrad u x) (E.symmGrad v x) := by
              ext x; simp only [map_smul, Pi.smul_apply, ElastTensor.pairing_smul_right]
            rw [hpt, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ => by
        ext v
        have h1 := E.pairing_integrable C c₀ C₀ hC u₁ v
        have h2 := E.pairing_integrable C c₀ C₀ hC u₂ v
        have hpt : (fun x => (C x).pairing (E.symmGrad (u₁ + u₂) x) (E.symmGrad v x)) =
            fun x => (C x).pairing (E.symmGrad u₁ x) (E.symmGrad v x) +
              (C x).pairing (E.symmGrad u₂ x) (E.symmGrad v x) := by
          ext x; simp only [map_add, Pi.add_apply, ElastTensor.pairing_add_left]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [hpt, integral_add h1 h2]
      map_smul' := fun r u => by
        ext v
        have hpt : (fun x => (C x).pairing (E.symmGrad (r • u) x) (E.symmGrad v x)) =
            fun x => r * (C x).pairing (E.symmGrad u x) (E.symmGrad v x) := by
          ext x; simp only [map_smul, Pi.smul_apply, ElastTensor.pairing_smul_left]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [hpt, integral_const_mul] }
  -- Helper: Cauchy–Schwarz for the positive-semidefinite bilinear form `a`
  have ha_nonneg : ∀ w : E.V, 0 ≤ a w w := fun w =>
    integral_nonneg_of_ae (ElastTensor.energyDensity_nonneg_ae_of_coercive hC (E.symmGrad_symm w))
  have ha_symm : ∀ u v : E.V, a u v = a v u := fun u v => by
    simp only [a, LinearMap.coe_mk, AddHom.coe_mk]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (C x).pairing_symm _ _)
  have ha_upper : ∀ w : E.V, a w w ≤ (C₀ * M) * ‖w‖ ^ 2 := by
    intro w
    have hle : ∫ x in D.Ω, (C x).energyDensity (E.symmGrad w x) ≤
        ∫ x in D.Ω, C₀ * frobNormSq (E.symmGrad w x) := by
      refine integral_mono_ae (E.pairing_integrable C c₀ C₀ hC w w)
        ((E.symmGrad_sq_integrable w).const_mul C₀) ?_
      filter_upwards [hC.2.2.2] with x hx
      exact (hx (E.symmGrad w x) (E.symmGrad_symm w x)).2
    have hM' := hMbdd w
    have hC0_pos : 0 < C₀ := lt_of_lt_of_le hC.1 hC.2.1
    calc a w w = ∫ x in D.Ω, (C x).energyDensity (E.symmGrad w x) := rfl
      _ ≤ ∫ x in D.Ω, C₀ * frobNormSq (E.symmGrad w x) := hle
      _ = C₀ * ∫ x in D.Ω, frobNormSq (E.symmGrad w x) := integral_const_mul _ _
      _ ≤ C₀ * (M * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hM' (le_of_lt hC0_pos)
      _ = (C₀ * M) * ‖w‖ ^ 2 := by ring
  have ha_bdd : ∀ u v : E.V, |a u v| ≤ (C₀ * M) * ‖u‖ * ‖v‖ := by
    intro u v
    -- Standard Cauchy–Schwarz: `(a u v)² ≤ (a u u) * (a v v)`
    have hcs : (a u v) ^ 2 ≤ a u u * a v v := by
      by_cases hv0 : a v v = 0
      · have hzero : a u v = 0 := by
          by_contra hne
          let t : ℝ := -a u v
          have hq : 0 ≤ a (u + t • v) (u + t • v) := ha_nonneg _
          have hexp : ∀ s : ℝ, 0 ≤ a u u + 2 * s * a u v := by
            intro s
            have h1 := ha_nonneg (u + s • v)
            have h2 : a (u + s • v) (u + s • v) =
                a u u + 2 * s * a u v + s ^ 2 * a v v := by
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
              rw [ha_symm v u]; ring
            rw [h2, hv0, mul_zero, add_zero] at h1
            exact h1
          have hbad := hexp (-(a u u + 1) / (2 * a u v))
          have hsimp : a u u + 2 * (-(a u u + 1) / (2 * a u v)) * a u v = -1 := by
            field_simp [hne]; ring
          linarith
        rw [hzero, hv0]; simp
      · have hv_pos : 0 < a v v := lt_of_le_of_ne (ha_nonneg v) (Ne.symm hv0)
        have h1 := ha_nonneg (u + (-(a u v / a v v)) • v)
        have h2 : a (u + (-(a u v / a v v)) • v) (u + (-(a u v / a v v)) • v) =
            a u u - (a u v) ^ 2 / a v v := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [ha_symm v u]
          field_simp [ne_of_gt hv_pos]; ring
        rw [h2] at h1
        have h3 : (a u v) ^ 2 / a v v ≤ a u u := by linarith
        exact (div_le_iff₀ hv_pos).mp h3
    have hC0_pos : 0 < C₀ := lt_of_lt_of_le hC.1 hC.2.1
    have hCM_pos : 0 < C₀ * M := mul_pos hC0_pos hM
    have hprod : (a u v) ^ 2 ≤ ((C₀ * M) * ‖u‖ * ‖v‖) ^ 2 := by
      calc (a u v) ^ 2 ≤ a u u * a v v := hcs
        _ ≤ ((C₀ * M) * ‖u‖ ^ 2) * ((C₀ * M) * ‖v‖ ^ 2) :=
            mul_le_mul (ha_upper u) (ha_upper v) (ha_nonneg v) (by positivity)
        _ = ((C₀ * M) * ‖u‖ * ‖v‖) ^ 2 := by ring
    have hrhs_nn : 0 ≤ (C₀ * M) * ‖u‖ * ‖v‖ := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have ha_coerc : ∀ v : E.V, (c₀ * cK) * ‖v‖ ^ 2 ≤ a v v := by
    intro v
    have hle : ∫ x in D.Ω, c₀ * frobNormSq (E.symmGrad v x) ≤
        ∫ x in D.Ω, (C x).energyDensity (E.symmGrad v x) := by
      refine integral_mono_ae ((E.symmGrad_sq_integrable v).const_mul c₀)
        (E.pairing_integrable C c₀ C₀ hC v v) ?_
      filter_upwards [hC.2.2.2] with x hx
      exact (hx (E.symmGrad v x) (E.symmGrad_symm v x)).1
    calc (c₀ * cK) * ‖v‖ ^ 2 = c₀ * (cK * ‖v‖ ^ 2) := by ring
      _ ≤ c₀ * ∫ x in D.Ω, frobNormSq (E.symmGrad v x) :=
          mul_le_mul_of_nonneg_left (hKorn v) (le_of_lt hC.1)
      _ = ∫ x in D.Ω, c₀ * frobNormSq (E.symmGrad v x) := (integral_const_mul _ _).symm
      _ ≤ a v v := hle
  -- Construct continuous linear functional `L(v) = ∫_Ω (c ε₀) : ℂ : ε(v) dV`
  let Llin : E.V →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ x in D.Ω, (C x).pairing (E.symmGrad v x) (c x • ε₀)
      map_add' := fun v₁ v₂ => by
        have h1 := E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc v₁
        have h2 := E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc v₂
        have hpt : (fun x => (C x).pairing (E.symmGrad (v₁ + v₂) x) (c x • ε₀)) =
            fun x => (C x).pairing (E.symmGrad v₁ x) (c x • ε₀) +
              (C x).pairing (E.symmGrad v₂ x) (c x • ε₀) := by
          ext x; simp only [map_add, Pi.add_apply, ElastTensor.pairing_add_left]
        rw [hpt, integral_add h1 h2]
      map_smul' := fun r v => by
        have hpt : (fun x => (C x).pairing (E.symmGrad (r • v) x) (c x • ε₀)) =
            fun x => r * (C x).pairing (E.symmGrad v x) (c x • ε₀) := by
          ext x; simp only [map_smul, Pi.smul_apply, ElastTensor.pairing_smul_left]
        rw [hpt, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hE0_nn : 0 ≤ ∫ x in D.Ω, (C x).energyDensity (c x • ε₀) :=
    integral_nonneg_of_ae (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
      fun x => hε₀.smul (c x))
  have hL_cont : Continuous Llin := by
    let B : ℝ := Real.sqrt (C₀ * M) * Real.sqrt (∫ x in D.Ω, (C x).energyDensity (c x • ε₀))
    refine (Llin.mkContinuous B fun v => ?_).continuous
    -- Pointwise Cauchy–Schwarz integrated: `(L v)² ≤ (a v v) * E0`
    have hcs_L : (Llin v) ^ 2 ≤ a v v * ∫ x in D.Ω, (C x).energyDensity (c x • ε₀) := by
      have hquad : ∀ t : ℝ,
          0 ≤ t ^ 2 * a v v + 2 * t * Llin v + ∫ x in D.Ω, (C x).energyDensity (c x • ε₀) := by
        intro t
        have hint_nn : 0 ≤ ∫ x in D.Ω, (C x).energyDensity (t • E.symmGrad v x + c x • ε₀) :=
          integral_nonneg_of_ae (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
            fun x => ((E.symmGrad_symm v x).smul t).add (hε₀.smul (c x)))
        have h1 := E.pairing_integrable C c₀ C₀ hC v v
        have h2 := E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc v
        have h3 := E.eigen_self_integrable C c₀ C₀ hC ε₀ hε₀ c hc
        have hpt : (fun x => (C x).energyDensity (t • E.symmGrad v x + c x • ε₀)) =
            fun x => t ^ 2 * (C x).energyDensity (E.symmGrad v x) +
              (2 * t) * (C x).pairing (E.symmGrad v x) (c x • ε₀) +
              (C x).energyDensity (c x • ε₀) := by
          ext x
          rw [(C x).energyDensity_add]
          have hsm1 : (C x).energyDensity (t • E.symmGrad v x) =
              t ^ 2 * (C x).energyDensity (E.symmGrad v x) := by
            change (C x).pairing (t • E.symmGrad v x) (t • E.symmGrad v x) =
              t ^ 2 * (C x).pairing (E.symmGrad v x) (E.symmGrad v x)
            rw [(C x).pairing_smul_left, (C x).pairing_smul_right]; ring
          have hsm2 : (C x).pairing (t • E.symmGrad v x) (c x • ε₀) =
              t * (C x).pairing (E.symmGrad v x) (c x • ε₀) := (C x).pairing_smul_left _ _ _
          rw [hsm1, hsm2]; ring
        rw [hpt] at hint_nn
        have hi1 : ∫ x in D.Ω, (t ^ 2 * (C x).energyDensity (E.symmGrad v x) +
            (2 * t) * (C x).pairing (E.symmGrad v x) (c x • ε₀) +
            (C x).energyDensity (c x • ε₀)) =
            (∫ x in D.Ω, (t ^ 2 * (C x).energyDensity (E.symmGrad v x) +
              (2 * t) * (C x).pairing (E.symmGrad v x) (c x • ε₀))) +
            (∫ x in D.Ω, (C x).energyDensity (c x • ε₀)) :=
          integral_add ((h1.const_mul (t ^ 2)).add (h2.const_mul (2 * t))) h3
        have hi2 : ∫ x in D.Ω, (t ^ 2 * (C x).energyDensity (E.symmGrad v x) +
            (2 * t) * (C x).pairing (E.symmGrad v x) (c x • ε₀)) =
            (∫ x in D.Ω, t ^ 2 * (C x).energyDensity (E.symmGrad v x)) +
            (∫ x in D.Ω, (2 * t) * (C x).pairing (E.symmGrad v x) (c x • ε₀)) :=
          integral_add (h1.const_mul (t ^ 2)) (h2.const_mul (2 * t))
        rw [hi1, hi2, integral_const_mul, integral_const_mul] at hint_nn
        change 0 ≤ t ^ 2 * a v v + (2 * t) * Llin v + _ at hint_nn
        linarith
      by_cases ha0 : a v v = 0
      · have hL0 : Llin v = 0 := by
          by_contra hne
          set E0 : ℝ := ∫ x in D.Ω, (C x).energyDensity (c x • ε₀)
          have hbad := hquad (-(E0 + 1) / (2 * Llin v))
          rw [ha0, mul_zero, zero_add] at hbad
          have hsimp : 2 * (-(E0 + 1) / (2 * Llin v)) * Llin v + E0 = -1 := by
            field_simp [hne]; ring
          linarith
        rw [hL0, ha0]; simp
      · have hapos : 0 < a v v := lt_of_le_of_ne (ha_nonneg v) (Ne.symm ha0)
        have hbad := hquad (-(Llin v / a v v))
        have hsimp : (-(Llin v / a v v)) ^ 2 * a v v + 2 * (-(Llin v / a v v)) * Llin v =
            -(Llin v ^ 2 / a v v) := by
          field_simp [ne_of_gt hapos]; ring
        rw [hsimp] at hbad
        have hle : (Llin v) ^ 2 / a v v ≤ ∫ x in D.Ω, (C x).energyDensity (c x • ε₀) := by linarith
        simpa [mul_comm] using (div_le_iff₀ hapos).mp hle
    have hC0_pos : 0 < C₀ := lt_of_lt_of_le hC.1 hC.2.1
    have hCM_pos : 0 < C₀ * M := mul_pos hC0_pos hM
    have hB_nn : 0 ≤ B * ‖v‖ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (norm_nonneg v)
    have hB_sq : (B * ‖v‖) ^ 2 = ((C₀ * M) * ‖v‖ ^ 2) * ∫ x in D.Ω, (C x).energyDensity (c x • ε₀) := by
      simp only [B]
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hCM_pos), Real.sq_sqrt hE0_nn]
      ring
    have hsq_le : (Llin v) ^ 2 ≤ (B * ‖v‖) ^ 2 := by
      rw [hB_sq]
      exact le_trans hcs_L (mul_le_mul_of_nonneg_right (ha_upper v) hE0_nn)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  -- Apply Lax–Milgram!
  have hC0_pos : 0 < C₀ := lt_of_lt_of_le hC.1 hC.2.1
  obtain ⟨u, hu, hu_uniq⟩ :=
    lax_milgram a (mul_pos hC.1 hcK) (mul_pos hC0_pos hM) ha_bdd ha_coerc ⟨Llin, hL_cont⟩
  refine ⟨u, fun v => ?_, fun u' hu' => hu_uniq u' fun v => ?_⟩
  · have hsub : (fun x => (C x).pairing (E.symmGrad u x - c x • ε₀) (E.symmGrad v x)) =
        fun x => (C x).pairing (E.symmGrad u x) (E.symmGrad v x) -
          (C x).pairing (E.symmGrad v x) (c x • ε₀) := by
      ext x
      rw [(C x).pairing_sub_left, (C x).pairing_symm (c x • ε₀) (E.symmGrad v x)]
    rw [hsub, integral_sub (E.pairing_integrable C c₀ C₀ hC u v)
      (E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc v)]
    exact sub_eq_zero.mpr (hu v)
  · have hsub : (fun x => (C x).pairing (E.symmGrad u' x - c x • ε₀) (E.symmGrad v x)) =
        fun x => (C x).pairing (E.symmGrad u' x) (E.symmGrad v x) -
          (C x).pairing (E.symmGrad v x) (c x • ε₀) := by
      ext x
      rw [(C x).pairing_sub_left, (C x).pairing_symm (c x • ε₀) (E.symmGrad v x)]
    have h0 := hu' v
    rw [hsub, integral_sub (E.pairing_integrable C c₀ C₀ hC u' v)
      (E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc v)] at h0
    exact sub_eq_zero.mp h0

/-- **Bilinear Stress-Trace Energy Identity** (Theorem 1 Step 1.1, Eq. `eq:bilinear-trace`):
For dilatational eigenstrain `ε₀ = η I` and equilibrium displacement `u₁` for `c₁`,
`½ ∫_Ω σ[c₁] : (ε(u₂) - η c₂ I) dV = -(η/2) ∫_Ω tr(σ[c₁]) c₂ dV`. -/
theorem bilinear_stress_trace_identity {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {η : ℝ} {c₁ c₂ : Vec3 → ℝ}
    (hc₁ : MemLp c₁ 2 (volume.restrict D.Ω)) (hc₂ : MemLp c₂ 2 (volume.restrict D.Ω))
    (u₁ u₂ : E.V)
    (heq₁ : ∀ v : E.V,
      ∫ x in D.Ω, (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3))) (E.symmGrad v x) = 0) :
    (1 / 2 : ℝ) * ∫ x in D.Ω,
        (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))
          (E.symmGrad u₂ x - c₂ x • (η • (1 : Mat3))) =
      -(η / 2) * ∫ x in D.Ω,
        matTrace ((C x).apply (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))) * c₂ x := by
  have h1sym : (η • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul η
  have hint_u2 : Integrable
      (fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3))) (E.symmGrad u₂ x))
      (volume.restrict D.Ω) := by
    have heq : (fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3))) (E.symmGrad u₂ x)) =
        fun x => (C x).pairing (E.symmGrad u₁ x) (E.symmGrad u₂ x) -
          (C x).pairing (E.symmGrad u₂ x) (c₁ x • (η • (1 : Mat3))) := by
      ext x; rw [(C x).pairing_sub_left, (C x).pairing_symm (c₁ x • (η • (1 : Mat3)))]
    rw [heq]
    exact (E.pairing_integrable C c₀ C₀ hC u₁ u₂).sub
      (E.eigen_pairing_integrable C c₀ C₀ hC (η • 1) h1sym c₁ hc₁ u₂)
  have hint_c2 : Integrable
      (fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))
        (c₂ x • (η • (1 : Mat3))))
      (volume.restrict D.Ω) := by
    have heq : (fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))
        (c₂ x • (η • (1 : Mat3)))) =
        fun x => (C x).pairing (E.symmGrad u₁ x) (c₂ x • (η • (1 : Mat3))) -
          (C x).pairing (c₁ x • (η • (1 : Mat3))) (c₂ x • (η • (1 : Mat3))) := by
      ext x; exact (C x).pairing_sub_left _ _ _
    rw [heq]
    refine (E.eigen_pairing_integrable C c₀ C₀ hC (η • 1) h1sym c₂ hc₂ u₁).sub ?_
    have hpol : (fun x => (C x).pairing (c₁ x • (η • (1 : Mat3))) (c₂ x • (η • (1 : Mat3)))) =
        fun x => (1 / 2 : ℝ) * ((C x).energyDensity ((c₁ x + c₂ x) • (η • (1 : Mat3))) -
          (C x).energyDensity (c₁ x • (η • (1 : Mat3))) -
          (C x).energyDensity (c₂ x • (η • (1 : Mat3)))) := by
      ext x
      rw [add_smul, (C x).energyDensity_add]
      ring
    rw [hpol]
    exact (((E.eigen_self_integrable C c₀ C₀ hC (η • 1) h1sym (c₁ + c₂) (hc₁.add hc₂)).sub
      (E.eigen_self_integrable C c₀ C₀ hC (η • 1) h1sym c₁ hc₁)).sub
      (E.eigen_self_integrable C c₀ C₀ hC (η • 1) h1sym c₂ hc₂)).const_mul (1 / 2)
  have hsplit : (fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))
      (E.symmGrad u₂ x - c₂ x • (η • (1 : Mat3)))) =
      fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3))) (E.symmGrad u₂ x) -
        (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3))) (c₂ x • (η • (1 : Mat3))) := by
    ext x; exact (C x).pairing_sub_right _ _ _
  rw [hsplit, integral_sub hint_u2 hint_c2, heq₁ u₂, zero_sub]
  have htr : (fun x => (C x).pairing (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))
      (c₂ x • (η • (1 : Mat3)))) =
      fun x => η * (matTrace ((C x).apply (E.symmGrad u₁ x - c₁ x • (η • (1 : Mat3)))) * c₂ x) := by
    ext x
    rw [(C x).pairing_symm, ElastTensor.pairing, frobInner_smul_left, frobInner_smul_left,
      frobInner_one_left]
    ring
  rw [htr, integral_const_mul]
  ring

/-! ## 4. Theorem 5(1): Pointwise Loewner Monotonicity of `Efree` -/

/-- **Theorem 5(1) (Loewner Monotonicity):**
If `ℂ₁(x) ≤ ℂ₂(x)` in the symmetric quadratic-form (Loewner) order a.e. on `Ω`,
then `E_el^free[c; Ω, ℂ₁, ε₀] ≤ E_el^free[c; Ω, ℂ₂, ε₀]` for every `c ∈ L²(Ω)` and symmetric `ε₀`. -/
theorem loewner_monotonicity {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C₁ C₂ : Vec3 → ElastTensor} {c₁ C₁hi c₂ C₂hi : ℝ}
    (hC₁ : UniformlyCoerciveOn D.Ω C₁ c₁ C₁hi)
    (hC₂ : UniformlyCoerciveOn D.Ω C₂ c₂ C₂hi)
    (hle : ∀ᵐ x ∂(volume.restrict D.Ω), LoewnerLe (C₁ x) (C₂ x))
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω)) :
    Efree D.Ω E.strainSet C₁ ε₀ c ≤ Efree D.Ω E.strainSet C₂ ε₀ c := by
  have hint : ∀ (C : Vec3 → ElastTensor) (c₀ C₀ : ℝ), UniformlyCoerciveOn D.Ω C c₀ C₀ →
      ∀ v : E.V, Integrable (fun x => (C x).energyDensity (E.symmGrad v x - c x • ε₀))
        (volume.restrict D.Ω) := by
    intro C c₀ C₀ hC v
    have heq : (fun x => (C x).energyDensity (E.symmGrad v x - c x • ε₀)) =
        fun x => (C x).energyDensity (E.symmGrad v x) -
          2 * (C x).pairing (E.symmGrad v x) (c x • ε₀) +
          (C x).energyDensity (c x • ε₀) := by
      ext x; exact (C x).energyDensity_sub _ _
    rw [heq]
    exact ((E.pairing_integrable C c₀ C₀ hC v v).sub
      ((E.eigen_pairing_integrable C c₀ C₀ hC ε₀ hε₀ c hc v).const_mul 2)).add
      (E.eigen_self_integrable C c₀ C₀ hC ε₀ hε₀ c hc)
  apply le_csInf
  · exact ⟨strainEnergy D.Ω C₂ ε₀ c (E.symmGrad 0), E.symmGrad 0, ⟨0, rfl⟩, rfl⟩
  · rintro e ⟨εv, ⟨v, rfl⟩, rfl⟩
    have hpt : strainEnergy D.Ω C₁ ε₀ c (E.symmGrad v) ≤
        strainEnergy D.Ω C₂ ε₀ c (E.symmGrad v) := by
      simp only [strainEnergy]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine integral_mono_ae (hint C₁ c₁ C₁hi hC₁ v) (hint C₂ c₂ C₂hi hC₂ v) ?_
      filter_upwards [hle] with x hx
      exact hx _ ((E.symmGrad_symm v x).sub (hε₀.smul (c x)))
    refine le_trans (csInf_le ?_ ⟨E.symmGrad v, ⟨v, rfl⟩, rfl⟩) hpt
    refine ⟨0, ?_⟩
    rintro e' ⟨εw, ⟨w, rfl⟩, rfl⟩
    simp only [strainEnergy]
    exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
      (ElastTensor.energyDensity_nonneg_ae_of_coercive hC₁
        fun x => (E.symmGrad_symm w x).sub (hε₀.smul (c x))))

end Proofs

end CoherentPhaseLaw

end
