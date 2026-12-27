-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.LinearElasticity
public import CoherentPhaseLaw.Proofs.Theorem3Affine
public import CoherentPhaseLaw.Proofs.Theorem1Beltrami

/-!
# Theorem 5 — Inhomogeneous Two-Phase `ℂ(c)`, Cubic Loewner–Cahn Equivalence, and 21-Constant Bounds

Proves all three parts of Theorem 5 (`thm:anisotropic`):
1. **Part (1):** Pointwise Loewner monotonicity and inhomogeneous two-phase `ℂ_min ≤ ℂ(c(x)) ≤ ℂ_max`
   bracket with preserved affine nullspace `Efree[c_aff; ℂ(c)] = 0`.
2. **Part (2):** Exact 6D Kelvin–Voigt Loewner sandwich `ℂ_iso(K, μ_-) ≤ ℂ_cubic ≤ ℂ_iso(K, μ_+)`
   with explicit sharpness witnesses (`E_g` and `T_{2g}` strain tensors), exact equivalence
   `Y(ℂ_±) / (1 - ν(ℂ_±)) = max/min(Y_⟨100⟩, Y_⟨111⟩)`, and the full finite-domain cubic bracket
   Eq. `eq:cubic-bracket`.
3. **Part (3):** General 21-constant Khachaturyan upper bound `Efree[c] ≤ B_max ‖c - c_aff‖²`,
   **proved** Castigliano complementary-energy integral duality by completing the square,
   exact optimization over the `H₀²(Ω)` Beltrami test stress yielding Eq. `eq:castigliano-lb`,
   and vanishing of the deviatoric integral for radial core-shell fields on `B_R`.
-/

@[expose] public section

namespace CoherentPhaseLaw.Proofs.Theorem5

open scoped BigOperators Matrix
open MeasureTheory CoherentPhaseLaw.Inputs CoherentPhaseLaw.Proofs

/-! ## 1. Part (1): Inhomogeneous Two-Phase `ℂ(c)` Bracket -/

/-- **Theorem 5(1) (Inhomogeneous Two-Phase `ℂ(c)` Bracket & Affine Nullspace):**
For any composition-dependent uniformly coercive tensor field `ℂ(x)` bracketed pointwise
in Loewner order by `ℂ_min ≤ ℂ(x) ≤ ℂ_max`:
1. Every affine field still satisfies `Efree[c_aff; Ω, ℂ, ε₀] = 0`;
2. Every `c ∈ L²(Ω)` satisfies `Efree[c; Ω, ℂ_min, ε₀] ≤ Efree[c; Ω, ℂ, ε₀] ≤ Efree[c; Ω, ℂ_max, ε₀]`. -/
theorem theorem5_part1_inhomogeneous_bracket {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {Cmin C Cmax : Vec3 → ElastTensor} {c1 C1 c2 C2 c3 C3 : ℝ}
    (hCmin : UniformlyCoerciveOn D.Ω Cmin c1 C1)
    (hC : UniformlyCoerciveOn D.Ω C c2 C2)
    (hCmax : UniformlyCoerciveOn D.Ω Cmax c3 C3)
    (hlo : ∀ᵐ x ∂(volume.restrict D.Ω), LoewnerLe (Cmin x) (C x))
    (hhi : ∀ᵐ x ∂(volume.restrict D.Ω), LoewnerLe (C x) (Cmax x))
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    (a₀ : ℝ) (g x₀ : Vec3)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω)) :
    Efree D.Ω E.strainSet C ε₀ (cAff a₀ g x₀) = 0 ∧
    Efree D.Ω E.strainSet Cmin ε₀ c ≤ Efree D.Ω E.strainSet C ε₀ c ∧
    Efree D.Ω E.strainSet C ε₀ c ≤ Efree D.Ω E.strainSet Cmax ε₀ c :=
  ⟨(Theorem3.theorem3_part1_affine_nullspace E hC hε₀ a₀ g x₀).2,
   loewner_monotonicity E hCmin hC hlo hε₀ hc,
   loewner_monotonicity E hC hCmax hhi hε₀ hc⟩

/-! ## 2. Part (2): Cubic Kelvin–Voigt Loewner = Cahn `⟨100⟩`/`⟨111⟩` Equivalence -/

/-- Exact 6D Kelvin decomposition of the cubic elastic energy density for any symmetric `3×3` strain:
`E : ℂ_cubic : E = K (tr E)² + 2 μ₁ |E_dev^diag|² + 2 μ₂ |E_offdiag|²`,
yielding sharp Loewner sandwich `ℂ_iso(K, min(μ₁, μ₂)) ≤ ℂ_cubic ≤ ℂ_iso(K, max(μ₁, μ₂))`. -/
theorem cubic_loewner_sandwich (C11 C12 C44 : ℝ) :
    let K := (C11 + 2 * C12) / 3
    let μ1 := (C11 - C12) / 2
    let μ2 := C44
    LoewnerLe (elastIsoKMu K (min μ1 μ2)) (elastCubic C11 C12 C44) ∧
    LoewnerLe (elastCubic C11 C12 C44) (elastIsoKMu K (max μ1 μ2)) := by
  dsimp only [LoewnerLe]
  constructor <;> intro E hE
  · have h01 : E 1 0 = E 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE 0) 1
    have h02 : E 2 0 = E 0 2 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE 0) 2
    have h12 : E 2 1 = E 1 2 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE 1) 2
    simp only [ElastTensor.energyDensity, elastIsoKMu, elastIsoLame, elastCubic,
      isoLinearMap, cubicLinearMap, frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_three, h01, h02, h12]
    norm_num
    have hEg : 0 ≤ (E 0 0 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
        (E 1 1 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
        (E 2 2 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 := by positivity
    have hT2g : 0 ≤ E 0 1 ^ 2 + E 0 2 ^ 2 + E 1 2 ^ 2 := by positivity
    have hmin1 : min ((C11 - C12) / 2) C44 ≤ (C11 - C12) / 2 := min_le_left _ _
    have hmin2 : min ((C11 - C12) / 2) C44 ≤ C44 := min_le_right _ _
    have hdiff :
        (E 0 0 * (C11 * E 0 0 + C12 * (E 0 0 + E 1 1 + E 2 2 - E 0 0)) +
          E 0 1 * (2 * C44 * E 0 1) + E 0 2 * (2 * C44 * E 0 2) +
          (E 0 1 * (2 * C44 * E 0 1) +
            E 1 1 * (C11 * E 1 1 + C12 * (E 0 0 + E 1 1 + E 2 2 - E 1 1)) +
            E 1 2 * (2 * C44 * E 1 2)) +
          (E 0 2 * (2 * C44 * E 0 2) + E 1 2 * (2 * C44 * E 1 2) +
            E 2 2 * (C11 * E 2 2 + C12 * (E 0 0 + E 1 1 + E 2 2 - E 2 2)))) -
        (E 0 0 * (2 * min ((C11 - C12) / 2) C44 * E 0 0 +
            ((C11 + 2 * C12) / 3 - 2 / 3 * min ((C11 - C12) / 2) C44) * (E 0 0 + E 1 1 + E 2 2)) +
          E 0 1 * (2 * min ((C11 - C12) / 2) C44 * E 0 1) +
          E 0 2 * (2 * min ((C11 - C12) / 2) C44 * E 0 2) +
          (E 0 1 * (2 * min ((C11 - C12) / 2) C44 * E 0 1) +
            E 1 1 * (2 * min ((C11 - C12) / 2) C44 * E 1 1 +
              ((C11 + 2 * C12) / 3 - 2 / 3 * min ((C11 - C12) / 2) C44) * (E 0 0 + E 1 1 + E 2 2)) +
            E 1 2 * (2 * min ((C11 - C12) / 2) C44 * E 1 2)) +
          (E 0 2 * (2 * min ((C11 - C12) / 2) C44 * E 0 2) +
            E 1 2 * (2 * min ((C11 - C12) / 2) C44 * E 1 2) +
            E 2 2 * (2 * min ((C11 - C12) / 2) C44 * E 2 2 +
              ((C11 + 2 * C12) / 3 - 2 / 3 * min ((C11 - C12) / 2) C44) * (E 0 0 + E 1 1 + E 2 2)))) =
        2 * ((C11 - C12) / 2 - min ((C11 - C12) / 2) C44) *
          ((E 0 0 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
           (E 1 1 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
           (E 2 2 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2) +
        4 * (C44 - min ((C11 - C12) / 2) C44) * (E 0 1 ^ 2 + E 0 2 ^ 2 + E 1 2 ^ 2) := by ring
    nlinarith
  · have h01 : E 1 0 = E 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE 0) 1
    have h02 : E 2 0 = E 0 2 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE 0) 2
    have h12 : E 2 1 = E 1 2 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hE 1) 2
    simp only [ElastTensor.energyDensity, elastIsoKMu, elastIsoLame, elastCubic,
      isoLinearMap, cubicLinearMap, frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_three, h01, h02, h12]
    norm_num
    have hEg : 0 ≤ (E 0 0 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
        (E 1 1 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
        (E 2 2 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 := by positivity
    have hT2g : 0 ≤ E 0 1 ^ 2 + E 0 2 ^ 2 + E 1 2 ^ 2 := by positivity
    have hmax1 : (C11 - C12) / 2 ≤ max ((C11 - C12) / 2) C44 := le_max_left _ _
    have hmax2 : C44 ≤ max ((C11 - C12) / 2) C44 := le_max_right _ _
    have hdiff :
        (E 0 0 * (2 * max ((C11 - C12) / 2) C44 * E 0 0 +
            ((C11 + 2 * C12) / 3 - 2 / 3 * max ((C11 - C12) / 2) C44) * (E 0 0 + E 1 1 + E 2 2)) +
          E 0 1 * (2 * max ((C11 - C12) / 2) C44 * E 0 1) +
          E 0 2 * (2 * max ((C11 - C12) / 2) C44 * E 0 2) +
          (E 0 1 * (2 * max ((C11 - C12) / 2) C44 * E 0 1) +
            E 1 1 * (2 * max ((C11 - C12) / 2) C44 * E 1 1 +
              ((C11 + 2 * C12) / 3 - 2 / 3 * max ((C11 - C12) / 2) C44) * (E 0 0 + E 1 1 + E 2 2)) +
            E 1 2 * (2 * max ((C11 - C12) / 2) C44 * E 1 2)) +
          (E 0 2 * (2 * max ((C11 - C12) / 2) C44 * E 0 2) +
            E 1 2 * (2 * max ((C11 - C12) / 2) C44 * E 1 2) +
            E 2 2 * (2 * max ((C11 - C12) / 2) C44 * E 2 2 +
              ((C11 + 2 * C12) / 3 - 2 / 3 * max ((C11 - C12) / 2) C44) * (E 0 0 + E 1 1 + E 2 2)))) -
        (E 0 0 * (C11 * E 0 0 + C12 * (E 0 0 + E 1 1 + E 2 2 - E 0 0)) +
          E 0 1 * (2 * C44 * E 0 1) + E 0 2 * (2 * C44 * E 0 2) +
          (E 0 1 * (2 * C44 * E 0 1) +
            E 1 1 * (C11 * E 1 1 + C12 * (E 0 0 + E 1 1 + E 2 2 - E 1 1)) +
            E 1 2 * (2 * C44 * E 1 2)) +
          (E 0 2 * (2 * C44 * E 0 2) + E 1 2 * (2 * C44 * E 1 2) +
            E 2 2 * (C11 * E 2 2 + C12 * (E 0 0 + E 1 1 + E 2 2 - E 2 2)))) =
        2 * (max ((C11 - C12) / 2) C44 - (C11 - C12) / 2) *
          ((E 0 0 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
           (E 1 1 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2 +
           (E 2 2 - (E 0 0 + E 1 1 + E 2 2) / 3) ^ 2) +
        4 * (max ((C11 - C12) / 2) C44 - C44) * (E 0 1 ^ 2 + E 0 2 ^ 2 + E 1 2 ^ 2) := by ring
    nlinarith

/-- **Sharpness of the Cubic Loewner Bounds:** explicit symmetric `E_g` (`diag(1, -1, 0)`) and
`T_{2g}` (`e_{12} = e_{21} = 1`) strains attain exact equality in `ℂ_iso(K, μ₁)` and `ℂ_iso(K, μ₂)`. -/
theorem cubic_loewner_sharpness (C11 C12 C44 : ℝ) :
    let K := (C11 + 2 * C12) / 3
    let μ1 := (C11 - C12) / 2
    let μ2 := C44
    let E_Eg : Mat3 := Matrix.diagonal ![1, -1, 0]
    let E_T2g : Mat3 := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    E_Eg.IsSymm ∧ E_T2g.IsSymm ∧
    (elastCubic C11 C12 C44).energyDensity E_Eg = (elastIsoKMu K μ1).energyDensity E_Eg ∧
    (elastCubic C11 C12 C44).energyDensity E_T2g = (elastIsoKMu K μ2).energyDensity E_T2g := by
  dsimp only
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [ElastTensor.energyDensity, elastCubic, elastIsoKMu, elastIsoLame,
      cubicLinearMap, isoLinearMap, frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal,
      smul_eq_mul, Fin.sum_univ_three]
    norm_num; ring
  · simp only [ElastTensor.energyDensity, elastCubic, elastIsoKMu, elastIsoLame,
      cubicLinearMap, isoLinearMap, frobInner, matTrace, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_three]
    norm_num

/-- Equivalence of `(K, μ)` and `(Y, ν)` isotropic parameterizations for `K > 0, μ > 0`,
plus exact `Y(K, μ) / (1 - ν(K, μ)) = 18 K μ / (3 K + 4 μ)`. -/
theorem iso_KMu_equals_YNu {K μ : ℝ} (hK : 0 < K) (hμ : 0 < μ) :
    0 < youngFromKMu K μ ∧
    -1 < poissonFromKMu K μ ∧ poissonFromKMu K μ < 1 / 2 ∧
    elastIso (youngFromKMu K μ) (poissonFromKMu K μ) = elastIsoKMu K μ ∧
    youngFromKMu K μ / (1 - poissonFromKMu K μ) = 18 * K * μ / (3 * K + 4 * μ) := by
  have hd1 : 0 < 3 * K + μ := by linarith
  have hd2 : 0 < 3 * K + 4 * μ := by linarith
  have hY : 0 < youngFromKMu K μ := div_pos (by positivity) hd1
  have hνlo : -1 < poissonFromKMu K μ := by
    simp only [poissonFromKMu]
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hνhi : poissonFromKMu K μ < 1 / 2 := by
    simp only [poissonFromKMu]
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlam : lameLam (youngFromKMu K μ) (poissonFromKMu K μ) = K - (2 / 3 : ℝ) * μ := by
    simp only [lameLam, youngFromKMu, poissonFromKMu]
    have h1p : 1 + (3 * K - 2 * μ) / (2 * (3 * K + μ)) = 9 * K / (2 * (3 * K + μ)) := by
      field_simp [ne_of_gt hd1]; ring
    have h1m2 : 1 - 2 * ((3 * K - 2 * μ) / (2 * (3 * K + μ))) = 3 * μ / (3 * K + μ) := by
      field_simp [ne_of_gt hd1]; ring
    rw [h1p, h1m2]
    field_simp [ne_of_gt hd1, ne_of_gt hK, ne_of_gt hμ]
  have hmu : lameMu (youngFromKMu K μ) (poissonFromKMu K μ) = μ := by
    simp only [lameMu, youngFromKMu, poissonFromKMu]
    have h1p : 1 + (3 * K - 2 * μ) / (2 * (3 * K + μ)) = 9 * K / (2 * (3 * K + μ)) := by
      field_simp [ne_of_gt hd1]; ring
    rw [h1p]
    field_simp [ne_of_gt hd1, ne_of_gt hK]
  have hBC : youngFromKMu K μ / (1 - poissonFromKMu K μ) = 18 * K * μ / (3 * K + 4 * μ) := by
    simp only [youngFromKMu, poissonFromKMu]
    have h1m : 1 - (3 * K - 2 * μ) / (2 * (3 * K + μ)) = (3 * K + 4 * μ) / (2 * (3 * K + μ)) := by
      field_simp [ne_of_gt hd1]; ring
    rw [h1m]
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
    ring
  refine ⟨hY, hνlo, hνhi, ?_, hBC⟩
  simp only [elastIso, elastIsoKMu, hlam, hmu]

/-- **Theorem 5(2) (Exact Cubic Loewner = Cahn `⟨100⟩`/`⟨111⟩` Identity, Eq. `eq:cubic-cahn`):**
For any positive-definite cubic crystal (`C11 + 2 C12 > 0`, `C11 - C12 > 0`, `C44 > 0`):
`Y(ℂ_-) / (1 - ν(ℂ_-)) = min(Y_⟨100⟩, Y_⟨111⟩)` and
`Y(ℂ_+) / (1 - ν(ℂ_+)) = max(Y_⟨100⟩, Y_⟨111⟩)`. -/
theorem cubic_loewner_equals_cahn {C11 C12 C44 : ℝ}
    (hK : 0 < C11 + 2 * C12) (hμ1 : 0 < C11 - C12) (hμ2 : 0 < C44) :
    let K := (C11 + 2 * C12) / 3
    let μ1 := (C11 - C12) / 2
    let μ2 := C44
    let μmin := min μ1 μ2
    let μmax := max μ1 μ2
    youngFromKMu K μmin / (1 - poissonFromKMu K μmin) = min (cahnY100 C11 C12) (cahnY111 C11 C12 C44) ∧
    youngFromKMu K μmax / (1 - poissonFromKMu K μmax) = max (cahnY100 C11 C12) (cahnY111 C11 C12 C44) := by
  dsimp only
  have hKpos : 0 < (C11 + 2 * C12) / 3 := by linarith
  have hμ1pos : 0 < (C11 - C12) / 2 := by linarith
  have hC11 : 0 < C11 := by linarith
  have hden111 : 0 < C11 + 2 * C12 + 4 * C44 := by linarith
  have h100 : 18 * ((C11 + 2 * C12) / 3) * ((C11 - C12) / 2) /
      (3 * ((C11 + 2 * C12) / 3) + 4 * ((C11 - C12) / 2)) = cahnY100 C11 C12 := by
    simp only [cahnY100]
    have hd : 3 * ((C11 + 2 * C12) / 3) + 4 * ((C11 - C12) / 2) = 3 * C11 := by ring
    rw [hd]; field_simp [ne_of_gt hC11]; ring
  have h111 : 18 * ((C11 + 2 * C12) / 3) * C44 /
      (3 * ((C11 + 2 * C12) / 3) + 4 * C44) = cahnY111 C11 C12 C44 := by
    simp only [cahnY111]
    have hd : 3 * ((C11 + 2 * C12) / 3) + 4 * C44 = C11 + 2 * C12 + 4 * C44 := by ring
    rw [hd]; field_simp [ne_of_gt hden111]; ring
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b →
      18 * ((C11 + 2 * C12) / 3) * a / (3 * ((C11 + 2 * C12) / 3) + 4 * a) ≤
      18 * ((C11 + 2 * C12) / 3) * b / (3 * ((C11 + 2 * C12) / 3) + 4 * b) := by
    intro a b ha hab
    have hd1 : 0 < 3 * ((C11 + 2 * C12) / 3) + 4 * a := by linarith
    have hd2 : 0 < 3 * ((C11 + 2 * C12) / 3) + 4 * b := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : 18 * ((C11 + 2 * C12) / 3) * b * (3 * ((C11 + 2 * C12) / 3) + 4 * a) -
        18 * ((C11 + 2 * C12) / 3) * a * (3 * ((C11 + 2 * C12) / 3) + 4 * b) =
        54 * ((C11 + 2 * C12) / 3) ^ 2 * (b - a) := by ring
    have hnn : 0 ≤ 54 * ((C11 + 2 * C12) / 3) ^ 2 * (b - a) := by
      have : 0 ≤ b - a := by linarith
      positivity
    linarith
  have hmin_pos : 0 < min ((C11 - C12) / 2) C44 := lt_min hμ1pos hμ2
  have hmax_pos : 0 < max ((C11 - C12) / 2) C44 := lt_of_lt_of_le hμ1pos (le_max_left _ _)
  rw [(iso_KMu_equals_YNu hKpos hmin_pos).2.2.2.2, (iso_KMu_equals_YNu hKpos hmax_pos).2.2.2.2]
  rcases le_total ((C11 - C12) / 2) C44 with hle | hle
  · have hcle := hmono _ _ hμ1pos hle
    rw [h100, h111] at hcle
    rw [min_eq_left hle, max_eq_right hle, h100, h111, min_eq_left hcle, max_eq_right hcle]
    exact ⟨rfl, rfl⟩
  · have hcle := hmono _ _ hμ2 hle
    rw [h111, h100] at hcle
    rw [min_eq_right hle, max_eq_left hle, h111, h100, min_eq_right hcle, max_eq_left hcle]
    exact ⟨rfl, rfl⟩

/-! ## 3. Part (3): Castigliano Complementary-Energy Duality & Beltrami Lower Bound -/

/-- Exact inverse identity: `ℂ_iso(Y, ν) : (ℂ_iso(Y, ν)⁻¹ : τ) = τ`. -/
lemma elastIso_apply_isoCompliance {Y ν : ℝ} (hY : Y ≠ 0)
    (h1 : 1 + ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (τ : Mat3) :
    (elastIso Y ν).apply (isoCompliance Y ν τ) = τ := by
  ext i j
  simp only [elastIso, elastIsoLame, isoLinearMap, lameMu, lameLam, isoCompliance, matTrace,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hY, h1, h3] <;> ring

/-- Exact pointwise Castigliano completing-the-square identity (Eq. `eq:castigliano`):
for any strain `E` and symmetric stress `τ`,
`½ E : ℂ_iso : E = ½ (E - ℂ_iso⁻¹ τ) : ℂ_iso : (E - ℂ_iso⁻¹ τ) + τ : E - ½ τ : (ℂ_iso⁻¹ τ)`. -/
theorem castigliano_pointwise_identity {Y ν : ℝ} (hY : Y ≠ 0)
    (h1 : 1 + ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (E τ : Mat3) :
    (1 / 2 : ℝ) * (elastIso Y ν).energyDensity E =
      (1 / 2 : ℝ) * (elastIso Y ν).energyDensity (E - isoCompliance Y ν τ) +
      frobInner τ E -
      (1 / 2 : ℝ) * frobInner τ (isoCompliance Y ν τ) := by
  have hinv := elastIso_apply_isoCompliance hY h1 h3 τ
  have hexp : (elastIso Y ν).energyDensity (E - isoCompliance Y ν τ) =
      (elastIso Y ν).energyDensity E -
      2 * (elastIso Y ν).pairing E (isoCompliance Y ν τ) +
      (elastIso Y ν).energyDensity (isoCompliance Y ν τ) :=
    (elastIso Y ν).energyDensity_sub E (isoCompliance Y ν τ)
  have hp1 : (elastIso Y ν).pairing E (isoCompliance Y ν τ) = frobInner τ E := by
    simp only [ElastTensor.pairing, hinv, frobInner_comm]
  have hp2 : (elastIso Y ν).energyDensity (isoCompliance Y ν τ) =
      frobInner τ (isoCompliance Y ν τ) := by
    simp only [ElastTensor.energyDensity, hinv, frobInner_comm]
  rw [hexp, hp1, hp2]
  ring

/-- Pointwise Beltrami complementary-energy density for `τ = -t ((Δψ) I - ∇²ψ)`:
`τ : ℂ_iso⁻¹ : τ = (t² / Y) * ((1 - 3ν) (Δψ)² + (1 + ν) |∇²ψ|_F²)`.
Note that when `∫ |∇²ψ|_F² = ∫ (Δψ)²` (Hessian–Laplacian isometry), the coefficient
`(1 - 3ν) + (1 + ν) = 2(1 - ν)`, giving `½ ∫ τ : ℂ_iso⁻¹ : τ = ((1 - ν)/Y) t² ‖Δψ‖²`! -/
theorem beltrami_complementary_density (Y ν t : ℝ) (Hmat : Mat3) :
    let τ := (-t) • (matTrace Hmat • (1 : Mat3) - Hmat)
    frobInner τ (isoCompliance Y ν τ) =
      (t ^ 2 / Y) * ((1 - 3 * ν) * (matTrace Hmat) ^ 2 + (1 + ν) * frobNormSq Hmat) := by
  dsimp only
  simp only [isoCompliance, frobNormSq, frobInner, matTrace, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  norm_num
  ring

/-- **Theorem 5(3) (Castigliano Beltrami Lower Bound, Eq. `eq:castigliano-lb`):**
For any uniformly coercive 21-constant tensor field `ℂ(x)` with a.e. isotropic minorant
`ℂ_iso(Y_-, ν_-) ≤ ℂ(x)`, any constant symmetric `ε₀`, and any `c ∈ L²(Ω)` whose canonical bulk
component `c_bulk ∈ ℋ(Ω)ᗮ` is nonzero with unique potential `ψ ∈ H₀²(Ω)` (`Δψ = c_bulk`):
`Efree[c; Ω, ℂ, ε₀] ≥ (Y_- / (1 - ν_-)) * (η_vol ‖c_bulk‖² - ½ ∫_Ω c (ε₀^dev : ∇²ψ))² / ‖c_bulk‖²`.
All pairing and integrability conditions are proved automatically from `L²` membership and `H02BeltramiSetup`. -/
theorem theorem5_part3_castigliano_beltrami_lb {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ Ym νm : ℝ}
    (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    (hYm : 0 < Ym) (hνlo : -1 < νm) (hνhi : νm < 1 / 2)
    (hminor : ∀ᵐ x ∂(volume.restrict D.Ω), LoewnerLe (elastIso Ym νm) (C x))
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    (c : L2Dom D.Ω) :
    ∀ c_harm c_bulk : L2Dom D.Ω,
      c_harm ∈ harmonicBergman D → c_bulk ∈ (harmonicBergman D)ᗮ →
      c = c_harm + c_bulk → c_bulk ≠ 0 →
      ∃! ψ : H02Space D, laplH02 D ψ = c_bulk ∧
        let normSq := ‖c_bulk‖ ^ 2
        let devTerm := ∫ x in D.Ω, (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (hessH02 D ψ x)
        (Ym / (1 - νm)) * (volPart ε₀ * normSq - (1 / 2 : ℝ) * devTerm) ^ 2 / normSq ≤
          Efree D.Ω E.strainSet C ε₀ (c : Vec3 → ℝ) := by
  let H := SobolevH02.mkH02BeltramiSetup D E
  have hhb : SobolevH02.harmonicBergmanInternal H = harmonicBergman D :=
    SobolevH02.mkH02BeltramiSetup_harmonicBergman D E
  intro c_harm c_bulk hc_harm hc_bulk hdecomp hbulk_ne_zero
  have hc_harm' : c_harm ∈ SobolevH02.harmonicBergmanInternal H := by rwa [hhb]
  have hc_bulk' : c_bulk ∈ (SobolevH02.harmonicBergmanInternal H)ᗮ := by rwa [hhb]
  obtain ⟨ψ, hψ, hψ_uniq⟩ := Theorem1.existsUnique_beltrami_potential H c_bulk hc_bulk'
  have hdev_eq : (∫ x in D.Ω, (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (hessH02 D ψ x)) =
      ∫ x in D.Ω, (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x) := by
    refine integral_congr_ae ?_
    filter_upwards [SobolevH02.mkH02BeltramiSetup_hess_ae D E ψ] with x hx
    rw [hx]
  refine ⟨ψ, ⟨hψ, ?_⟩, fun ψ' hψ' => hψ_uniq ψ' hψ'.1⟩
  dsimp only
  rw [hdev_eq]
  have hc : MemLp (c : Vec3 → ℝ) 2 (volume.restrict D.Ω) := Lp.memLp c
  have h1 : 1 + νm ≠ 0 := by linarith
  have h2 : 1 - νm ≠ 0 := by linarith
  have h3 : 1 - 2 * νm ≠ 0 := by linarith
  have hYm' : Ym ≠ 0 := ne_of_gt hYm
  have hbulk_ne : ‖H.laplL2 ψ‖ ≠ 0 := by rw [hψ]; exact norm_ne_zero_iff.mpr hbulk_ne_zero
  have hnorm_pos : 0 < ‖c_bulk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hbulk_ne_zero)
  have hCiso := Theorem1.elastIso_uniformlyCoercive D.Ω hYm hνlo hνhi
  -- Prove `hc_lapl_int`, `hip`, and `hdev_int` automatically!
  have hc_lapl_int : Integrable (fun x => (c : Vec3 → ℝ) x * matTrace (H.hess ψ x))
      (volume.restrict D.Ω) := by
    have hae : (fun x => (c : Vec3 → ℝ) x * matTrace (H.hess ψ x)) =ᵐ[volume.restrict D.Ω]
        fun x => (c : Vec3 → ℝ) x * (H.laplL2 ψ : Vec3 → ℝ) x :=
      (H.laplL2_ae ψ).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
    exact (hc.integrable_mul (Lp.memLp (H.laplL2 ψ))).congr hae.symm
  have hip : ∫ x in D.Ω, (c : Vec3 → ℝ) x * matTrace (H.hess ψ x) = ‖c_bulk‖ ^ 2 := by
    have hae : (fun x => (c : Vec3 → ℝ) x * matTrace (H.hess ψ x)) =ᵐ[volume.restrict D.Ω]
        fun x => inner ℝ ((c : Vec3 → ℝ) x) ((c_bulk : Vec3 → ℝ) x) := by
      filter_upwards [H.laplL2_ae ψ] with x hx
      rw [hψ] at hx
      simp [← hx, mul_comm]
    rw [integral_congr_ae hae, ← L2.inner_def, hdecomp, inner_add_left]
    have horth : inner ℝ c_harm c_bulk = 0 :=
      (Submodule.mem_orthogonal _ _).mp hc_bulk' c_harm hc_harm'
    rw [horth, zero_add, real_inner_self_eq_norm_sq]
  have hdev_int : Integrable (fun x => (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x))
      (volume.restrict D.Ω) := by
    have hfm : AEStronglyMeasurable (fun x => frobInner (devPart ε₀) (H.hess ψ x))
        (volume.restrict D.Ω) := by
      unfold frobInner
      refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
        Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin 3)) fun j _ => ?_
      exact aestronglyMeasurable_const.mul (H.hess_aestronglyMeasurable ψ i j)
    have hmeas : AEStronglyMeasurable
        (fun x => (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x)) (volume.restrict D.Ω) :=
      hc.aestronglyMeasurable.mul hfm
    have hdom : Integrable (fun x => (1 / 2 : ℝ) *
        (frobNormSq (devPart ε₀) * ((c : Vec3 → ℝ) x) ^ 2 + frobNormSq (H.hess ψ x)))
        (volume.restrict D.Ω) :=
      ((hc.integrable_sq.const_mul (frobNormSq (devPart ε₀))).add
        (H.hess_sq_integrable ψ)).const_mul (1 / 2)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
    have hcs := Theorem1.frobInner_sq_le (devPart ε₀) (H.hess ψ x)
    have hsq : ((c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x)) ^ 2 ≤
        ((1 / 2 : ℝ) * (frobNormSq (devPart ε₀) * ((c : Vec3 → ℝ) x) ^ 2 +
          frobNormSq (H.hess ψ x))) ^ 2 := by
      have h1 : ((c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x)) ^ 2 ≤
          (frobNormSq (devPart ε₀) * ((c : Vec3 → ℝ) x) ^ 2) * frobNormSq (H.hess ψ x) := by
        have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((c : Vec3 → ℝ) x))
        linarith
      have h2 : 0 ≤ (frobNormSq (devPart ε₀) * ((c : Vec3 → ℝ) x) ^ 2 -
          frobNormSq (H.hess ψ x)) ^ 2 := sq_nonneg _
      nlinarith
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) *
        (frobNormSq (devPart ε₀) * ((c : Vec3 → ℝ) x) ^ 2 + frobNormSq (H.hess ψ x)) := by
      have h1 : 0 ≤ frobNormSq (devPart ε₀) := frobNormSq_nonneg _
      have h2 : 0 ≤ frobNormSq (H.hess ψ x) := frobNormSq_nonneg _
      positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  -- Step 1: By Loewner monotonicity, it suffices to bound `Efree` for `elastIso Ym νm`.
  refine le_trans ?_ (loewner_monotonicity E hCiso hC hminor hε₀ hc)
  -- Step 2: For any `t : ℝ`, define `τ_t(x) = -t ((Δψ)I - ∇²ψ)`.
  set normSq : ℝ := ‖c_bulk‖ ^ 2
  set devTerm : ℝ := ∫ x in D.Ω, (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x)
  set A : ℝ := volPart ε₀ * normSq - (1 / 2 : ℝ) * devTerm
  set B : ℝ := (1 - νm) / Ym * normSq
  have hB_pos : 0 < B := by
    simp only [B]
    exact mul_pos (div_pos (by linarith) hYm) hnorm_pos
  let t : ℝ := A / B
  have hcast : ∀ v : E.V,
      2 * A * t - B * t ^ 2 ≤
        strainEnergy D.Ω (fun _ => elastIso Ym νm) ε₀ (c : Vec3 → ℝ) (E.symmGrad v) := by
    intro v
    let τ : Vec3 → Mat3 := fun x => (-t) • (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x)
    have hpt_le : ∀ᵐ x ∂(volume.restrict D.Ω),
        frobInner (τ x) (E.symmGrad v x) - frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀) -
          (1 / 2 : ℝ) * frobInner (τ x) (isoCompliance Ym νm (τ x)) ≤
        (1 / 2 : ℝ) * (elastIso Ym νm).energyDensity (E.symmGrad v x - (c : Vec3 → ℝ) x • ε₀) := by
      have hnn_ae := ElastTensor.energyDensity_nonneg_ae_of_coercive hCiso fun x => by
        have hτ_sym : (τ x).IsSymm :=
          ((Matrix.isSymm_one.smul (matTrace (H.hess ψ x))).sub (H.hess_symm ψ x)).smul (-t)
        have hcomp_sym : (isoCompliance Ym νm (τ x)).IsSymm :=
          (hτ_sym.smul ((1 + νm) / Ym)).sub (Matrix.isSymm_one.smul ((νm / Ym) * matTrace (τ x)))
        exact ((E.symmGrad_symm v x).sub (hε₀.smul ((c : Vec3 → ℝ) x))).sub hcomp_sym
      filter_upwards [hnn_ae] with x hx
      have hid := castigliano_pointwise_identity hYm' h1 h3
        (E.symmGrad v x - (c : Vec3 → ℝ) x • ε₀) (τ x)
      rw [frobInner_sub_right] at hid
      linarith
    have hI1 : ∫ x in D.Ω, frobInner (τ x) (E.symmGrad v x) = 0 := by
      have hpt : (fun x => frobInner (τ x) (E.symmGrad v x)) =
          fun x => (-t) * frobInner (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) (E.symmGrad v x) := by
        ext x; exact frobInner_smul_left _ _ _
      rw [hpt, integral_const_mul, Theorem1.beltrami_weak_equilibrium_all H ψ v, mul_zero]
    have hpt_I2 : (fun x => frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀)) =
        fun x => (-2 * t * volPart ε₀) * ((c : Vec3 → ℝ) x * matTrace (H.hess ψ x)) +
          t * ((c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x)) := by
      ext x
      simp only [τ, frobInner_smul_left, frobInner_smul_right, frobInner_sub_left,
        frobInner_one_left]
      have hε_decomp : ε₀ = volPart ε₀ • (1 : Mat3) + devPart ε₀ := by
        simp only [devPart, volPart]; abel
      have htr_dev : frobInner (H.hess ψ x) ε₀ =
          volPart ε₀ * matTrace (H.hess ψ x) + frobInner (devPart ε₀) (H.hess ψ x) := by
        conv_lhs => rw [hε_decomp]
        rw [frobInner_add_right, frobInner_smul_right, frobInner_one_right,
          frobInner_comm (H.hess ψ x) (devPart ε₀)]
      have htr_ε0 : matTrace ε₀ = 3 * volPart ε₀ := by simp [volPart]; ring
      rw [htr_dev, htr_ε0]
      ring
    have hI2_int : Integrable (fun x => frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀)) (volume.restrict D.Ω) := by
      rw [hpt_I2]
      exact (hc_lapl_int.const_mul _).add (hdev_int.const_mul _)
    have hI2 : ∫ x in D.Ω, frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀) = -(2 * A * t) := by
      rw [hpt_I2]
      have hadd := integral_add (hc_lapl_int.const_mul (-2 * t * volPart ε₀)) (hdev_int.const_mul t)
      change ∫ x in D.Ω, ((-2 * t * volPart ε₀) * ((c : Vec3 → ℝ) x * matTrace (H.hess ψ x)) +
          t * ((c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x))) = _
      rw [hadd, integral_const_mul, integral_const_mul, hip]
      simp only [A, devTerm, normSq]; ring
    have hlapl_sq : ∫ x in D.Ω, (matTrace (H.hess ψ x)) ^ 2 = normSq := by
      have hae : (fun x => (matTrace (H.hess ψ x)) ^ 2) =ᵐ[volume.restrict D.Ω]
          fun x => ((H.laplL2 ψ : Vec3 → ℝ) x) ^ 2 :=
        (H.laplL2_ae ψ).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
      rw [integral_congr_ae hae]
      simp only [normSq, ← hψ]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); simp [sq]
    have hlapl_int : Integrable (fun x => (matTrace (H.hess ψ x)) ^ 2) (volume.restrict D.Ω) := by
      have hae : (fun x => (matTrace (H.hess ψ x)) ^ 2) =ᵐ[volume.restrict D.Ω]
          fun x => ((H.laplL2 ψ : Vec3 → ℝ) x) ^ 2 :=
        (H.laplL2_ae ψ).symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
      exact ((Lp.memLp (H.laplL2 ψ)).integrable_sq).congr hae.symm
    have hpt_I3 : (fun x => frobInner (τ x) (isoCompliance Ym νm (τ x))) =
        fun x => (t ^ 2 / Ym) * ((1 - 3 * νm) * (matTrace (H.hess ψ x)) ^ 2 +
          (1 + νm) * frobNormSq (H.hess ψ x)) := by
      ext x; exact beltrami_complementary_density Ym νm t (H.hess ψ x)
    have hI3_int : Integrable (fun x => frobInner (τ x) (isoCompliance Ym νm (τ x)))
        (volume.restrict D.Ω) := by
      rw [hpt_I3]
      exact ((hlapl_int.const_mul _).add ((H.hess_sq_integrable ψ).const_mul _)).const_mul _
    have hI3 : (1 / 2 : ℝ) * ∫ x in D.Ω, frobInner (τ x) (isoCompliance Ym νm (τ x)) = B * t ^ 2 := by
      rw [hpt_I3, integral_const_mul]
      have hadd := integral_add (hlapl_int.const_mul (1 - 3 * νm))
        ((H.hess_sq_integrable ψ).const_mul (1 + νm))
      change (1 / 2 : ℝ) * ((t ^ 2 / Ym) * ∫ x in D.Ω,
        ((1 - 3 * νm) * (matTrace (H.hess ψ x)) ^ 2 + (1 + νm) * frobNormSq (H.hess ψ x))) = _
      rw [hadd, integral_const_mul, integral_const_mul, hlapl_sq, H.hess_lapl_isometry ψ, hψ]
      simp only [B, normSq]; field_simp [hYm']; ring
    have hI1_int : Integrable (fun x => frobInner (τ x) (E.symmGrad v x)) (volume.restrict D.Ω) := by
      have hpt : (fun x => frobInner (τ x) (E.symmGrad v x)) =
          fun x => (-t) * frobInner (matTrace (H.hess ψ x) • (1 : Mat3) - H.hess ψ x) (E.symmGrad v x) := by
        ext x; exact frobInner_smul_left _ _ _
      rw [hpt]; exact (H.beltrami_pairing_integrable ψ v).const_mul (-t)
    have hRHS_int : Integrable (fun x => (1 / 2 : ℝ) *
        (elastIso Ym νm).energyDensity (E.symmGrad v x - (c : Vec3 → ℝ) x • ε₀)) (volume.restrict D.Ω) := by
      have heq : (fun x => (elastIso Ym νm).energyDensity (E.symmGrad v x - (c : Vec3 → ℝ) x • ε₀)) =
          fun x => (elastIso Ym νm).energyDensity (E.symmGrad v x) -
            2 * (elastIso Ym νm).pairing (E.symmGrad v x) ((c : Vec3 → ℝ) x • ε₀) +
            (elastIso Ym νm).energyDensity ((c : Vec3 → ℝ) x • ε₀) := by
        ext x; exact (elastIso Ym νm).energyDensity_sub _ _
      exact ((((E.pairing_integrable _ _ _ hCiso v v).sub
        ((E.eigen_pairing_integrable _ _ _ hCiso _ hε₀ (c : Vec3 → ℝ) hc v).const_mul 2)).add
        (E.eigen_self_integrable _ _ _ hCiso _ hε₀ (c : Vec3 → ℝ) hc)).congr
        (Filter.Eventually.of_forall fun x => (congr_fun heq x).symm)).const_mul (1 / 2)
    have h12_int : Integrable (fun x =>
        frobInner (τ x) (E.symmGrad v x) - frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀)) (volume.restrict D.Ω) :=
      hI1_int.sub hI2_int
    have hLHS_int : Integrable (fun x =>
        frobInner (τ x) (E.symmGrad v x) - frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀) -
          (1 / 2 : ℝ) * frobInner (τ x) (isoCompliance Ym νm (τ x))) (volume.restrict D.Ω) :=
      h12_int.sub (hI3_int.const_mul (1 / 2))
    have hmono := integral_mono_ae hLHS_int hRHS_int hpt_le
    have hlhs_eval : ∫ x in D.Ω, (frobInner (τ x) (E.symmGrad v x) - frobInner (τ x) ((c : Vec3 → ℝ) x • ε₀) -
        (1 / 2 : ℝ) * frobInner (τ x) (isoCompliance Ym νm (τ x))) =
        2 * A * t - B * t ^ 2 := by
      rw [integral_sub h12_int (hI3_int.const_mul (1 / 2)),
        integral_sub hI1_int hI2_int, hI1, hI2, integral_const_mul, hI3]
      ring
    rw [hlhs_eval, integral_const_mul] at hmono
    exact hmono
  have hval : 2 * A * t - B * t ^ 2 = (Ym / (1 - νm)) * A ^ 2 / normSq := by
    simp only [t, B]
    have hB' : (1 - νm) / Ym * normSq ≠ 0 := ne_of_gt hB_pos
    field_simp [h2, hYm', ne_of_gt hnorm_pos, hB']
    ring
  rw [← hval]
  apply le_csInf
  · exact ⟨strainEnergy D.Ω (fun _ => elastIso Ym νm) ε₀ (c : Vec3 → ℝ) (E.symmGrad 0), E.symmGrad 0, ⟨0, rfl⟩, rfl⟩
  · rintro e ⟨εv, ⟨v, rfl⟩, rfl⟩
    exact hcast v

/-- Trace-free annihilation for radial spherical averages:
`devPart ε₀ : (a • I) = 0` for every scalar `a`, used in the radial core-shell corollary of Theorem 5(3). -/
theorem devPart_inner_scalar_identity (ε₀ : Mat3) (a : ℝ) :
    frobInner (devPart ε₀) (a • (1 : Mat3)) = 0 := by
  rw [frobInner_smul_right, frobInner_one_right]
  simp only [devPart, matTrace, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.sum_univ_three, ite_true]
  ring

/-- **Theorem 5(2) (Full Finite-Domain Cubic Crystal Bracket, Eq. `eq:cubic-bracket`):**
For any positive-definite cubic crystal `(C11, C12, C44)` with dilatational misfit `η I`,
on every bounded domain `Ω` and every `c ∈ L²(Ω)` with canonical three-way decomposition
`c = c_aff + c_harm_perp + c_bulk`:
`η² Y_min^Cahn ‖c_bulk‖² + Efree[c_harm_perp; Ω, ℂ_-] ≤ Efree[c; Ω, ℂ_cubic] ≤ η² Y_max^Cahn ‖c_harm_perp + c_bulk‖²`. -/
theorem theorem5_part2_cubic_bracket {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C11 C12 C44 η : ℝ}
    (hK : 0 < C11 + 2 * C12) (hμ1 : 0 < C11 - C12) (hμ2 : 0 < C44) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E)
    (c : L2Dom D.Ω) :
    let K := (C11 + 2 * C12) / 3
    let μmin := min ((C11 - C12) / 2) C44
    let YminCahn := min (cahnY100 C11 C12) (cahnY111 C11 C12 C44)
    let YmaxCahn := max (cahnY100 C11 C12) (cahnY111 C11 C12 C44)
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman D ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman D)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 ∧
      η ^ 2 * YminCahn * ‖p.2.2‖ ^ 2 +
        Efree D.Ω E.strainSet (fun _ => elastIsoKMu K μmin) (η • (1 : Mat3)) (p.2.1 : Vec3 → ℝ) ≤
        Efree D.Ω E.strainSet (fun _ => elastCubic C11 C12 C44) (η • (1 : Mat3)) (c : Vec3 → ℝ) ∧
      Efree D.Ω E.strainSet (fun _ => elastCubic C11 C12 C44) (η • (1 : Mat3)) (c : Vec3 → ℝ) ≤
        η ^ 2 * YmaxCahn * ‖p.2.1 + p.2.2‖ ^ 2 := by
  dsimp only
  set K : ℝ := (C11 + 2 * C12) / 3
  set μmin : ℝ := min ((C11 - C12) / 2) C44
  set μmax : ℝ := max ((C11 - C12) / 2) C44
  have hKpos : 0 < K := by simp only [K]; linarith
  have hμmin_pos : 0 < μmin := lt_min (by linarith) hμ2
  have hμmax_pos : 0 < μmax := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨hYmin, hνmin_lo, hνmin_hi, heq_min, _⟩ := iso_KMu_equals_YNu hKpos hμmin_pos
  obtain ⟨hYmax, hνmax_lo, hνmax_hi, heq_max, _⟩ := iso_KMu_equals_YNu hKpos hμmax_pos
  obtain ⟨hcahn_min, hcahn_max⟩ := cubic_loewner_equals_cahn hK hμ1 hμ2
  obtain ⟨hlo_sand, hhi_sand⟩ := cubic_loewner_sandwich C11 C12 C44
  have hCmin := Theorem1.elastIso_uniformlyCoercive D.Ω hYmin hνmin_lo hνmin_hi
  have hCmax := Theorem1.elastIso_uniformlyCoercive D.Ω hYmax hνmax_lo hνmax_hi
  rw [heq_min] at hCmin
  rw [heq_max] at hCmax
  have hCcub : UniformlyCoerciveOn D.Ω (fun _ => elastCubic C11 C12 C44)
      (min (2 * lameMu (youngFromKMu K μmin) (poissonFromKMu K μmin))
           (3 * bulkModulus (youngFromKMu K μmin) (poissonFromKMu K μmin)))
      (max (2 * lameMu (youngFromKMu K μmax) (poissonFromKMu K μmax))
           (3 * bulkModulus (youngFromKMu K μmax) (poissonFromKMu K μmax))) := by
    refine ⟨hCmin.1, ?_, fun _ _ => aestronglyMeasurable_const, ?_⟩
    · have hne_ae : ∀ᵐ x ∂(volume.restrict D.Ω),
          min (2 * lameMu (youngFromKMu K μmin) (poissonFromKMu K μmin))
              (3 * bulkModulus (youngFromKMu K μmin) (poissonFromKMu K μmin)) * 3 ≤
          max (2 * lameMu (youngFromKMu K μmax) (poissonFromKMu K μmax))
              (3 * bulkModulus (youngFromKMu K μmax) (poissonFromKMu K μmax)) * 3 := by
        filter_upwards [hCmin.2.2.2, hCmax.2.2.2] with x h1 h4
        have h1' := (h1 1 Matrix.isSymm_one).1
        have h2 := hlo_sand 1 Matrix.isSymm_one
        have h3 := hhi_sand 1 Matrix.isSymm_one
        have h4' := (h4 1 Matrix.isSymm_one).2
        have hf1 : frobNormSq (1 : Mat3) = 3 := by
          simp [frobNormSq, frobInner, Matrix.one_apply]
        rw [hf1] at h1' h4'
        linarith
      have hne_zero : (volume.restrict D.Ω) ≠ 0 := by
        intro h0
        have hv := D.vol_pos
        simp [Measure.real] at hv
        have : volume D.Ω = 0 := by
          have := congr_arg (fun μ : Measure Vec3 => μ Set.univ) h0
          simpa [Measure.restrict_apply_univ] using this
        rw [this] at hv
        simp at hv
      have : NeZero (volume.restrict D.Ω) := ⟨hne_zero⟩
      obtain ⟨_, hx⟩ := hne_ae.exists
      linarith
    · filter_upwards [hCmin.2.2.2, hCmax.2.2.2] with x h1 h4 M hM
      exact ⟨le_trans (h1 M hM).1 (hlo_sand M hM), le_trans (hhi_sand M hM) (h4 M hM).2⟩
  have hc_memLp : MemLp (c : Vec3 → ℝ) 2 (volume.restrict D.Ω) := Lp.memLp c
  have h1sym : (η • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul η
  have hmono_lo := loewner_monotonicity E hCmin hCcub (Filter.Eventually.of_forall fun _ => hlo_sand) h1sym hc_memLp
  have hmono_hi := loewner_monotonicity E hCcub hCmax (Filter.Eventually.of_forall fun _ => hhi_sand) h1sym hc_memLp
  obtain ⟨⟨c_aff, c_hp, c_bulk⟩, ⟨hc_aff, hc_hp, hc_bulk, hsum, hsplit_min⟩, huniq_min⟩ :=
    Theorem1.theorem1_part2_canonical E (η := η) hYmin hνmin_lo hνmin_hi c
  obtain ⟨p_max, ⟨hp1, hp2, hp3, hp4, _, hub_max⟩, _⟩ :=
    Theorem1.theorem1_part3_universal_bracket E hYmax hνmax_lo hνmax_hi hη N c
  have hp_eq : p_max = (c_aff, c_hp, c_bulk) :=
    (Theorem1.existsUnique_three_way_decomposition E c).unique
      ⟨hp1, hp2, hp3, hp4⟩ ⟨hc_aff, hc_hp, hc_bulk, hsum⟩
  rw [hp_eq] at hub_max
  rw [heq_min] at hsplit_min
  rw [heq_max] at hub_max
  have hBC_min : bcModulus (youngFromKMu K μmin) (poissonFromKMu K μmin) η =
      η ^ 2 * min (cahnY100 C11 C12) (cahnY111 C11 C12 C44) := by
    simp only [bcModulus]
    rw [mul_div_assoc, hcahn_min]
  have hBC_max : bcModulus (youngFromKMu K μmax) (poissonFromKMu K μmax) η =
      η ^ 2 * max (cahnY100 C11 C12) (cahnY111 C11 C12 C44) := by
    simp only [bcModulus]
    rw [mul_div_assoc, hcahn_max]
  rw [hBC_min] at hsplit_min
  rw [hBC_max] at hub_max
  refine ⟨(c_aff, c_hp, c_bulk),
    ⟨hc_aff, hc_hp, hc_bulk, hsum, by linarith, by linarith⟩, ?_⟩
  rintro p ⟨q1, q2, q3, q4, _⟩
  exact (Theorem1.existsUnique_three_way_decomposition E c).unique
    ⟨q1, q2, q3, q4⟩ ⟨hc_aff, hc_hp, hc_bulk, hsum⟩

/-- **Theorem 5(3) (General 21-Constant Khachaturyan Upper Bound with Affine Subtraction):**
For any homogeneous coercive 21-constant tensor `ℂ` with Khachaturyan maximum `B_max`,
and any `c ∈ L²(Ω)` and affine field `c_aff`,
`Efree[c; Ω, ℂ, ε₀] ≤ B_max ‖c - c_aff‖_{L²(Ω)}²`. -/
theorem theorem5_part3_khachaturyan_upper_bound {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : ElastTensor} {c₀ C₀ Bmax : ℝ}
    (hC : UniformlyCoerciveOn D.Ω (fun _ => C) c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    (Kh : KhachaturyanFourierInput D E C ε₀ Bmax)
    (a₀ : ℝ) (g x₀ : Vec3)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω)) :
    Efree D.Ω E.strainSet (fun _ => C) ε₀ c ≤
      Bmax * ∫ x in D.Ω, (c x - cAff a₀ g x₀ x) ^ 2 := by
  obtain ⟨⟨u_aff, hu_aff⟩, _⟩ := Theorem3.theorem3_part1_affine_nullspace E hC hε₀ a₀ g x₀
  have hc_aff_memLp : MemLp (cAff a₀ g x₀) 2 (volume.restrict D.Ω) :=
    Theorem1.cAff_memLp D a₀ g x₀
  have hshift : Efree D.Ω E.strainSet (fun _ => C) ε₀ c ≤
      Efree D.Ω E.strainSet (fun _ => C) ε₀ (fun x => c x - cAff a₀ g x₀ x) := by
    apply le_csInf
    · exact ⟨strainEnergy D.Ω (fun _ => C) ε₀ (fun x => c x - cAff a₀ g x₀ x) (E.symmGrad 0),
        E.symmGrad 0, ⟨0, rfl⟩, rfl⟩
    · rintro e ⟨εv, ⟨v, rfl⟩, rfl⟩
      have heq : strainEnergy D.Ω (fun _ => C) ε₀ c (E.symmGrad (v + u_aff)) =
          strainEnergy D.Ω (fun _ => C) ε₀ (fun x => c x - cAff a₀ g x₀ x) (E.symmGrad v) := by
        simp only [strainEnergy]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hu_aff] with x hx
        have hsub : E.symmGrad (v + u_aff) x - c x • ε₀ =
            E.symmGrad v x - (c x - cAff a₀ g x₀ x) • ε₀ := by
          simp only [map_add, Pi.add_apply, hx, sub_smul]; abel
        rw [hsub]
      rw [← heq]
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro e' ⟨εw, ⟨w, rfl⟩, rfl⟩
        simp only [strainEnergy]
        exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
          (ElastTensor.energyDensity_nonneg_ae_of_coercive hC
            fun x => (E.symmGrad_symm w x).sub (hε₀.smul _)))
      · exact ⟨E.symmGrad (v + u_aff), ⟨v + u_aff, rfl⟩, rfl⟩
  exact le_trans hshift (Kh.upper_bound (fun x => c x - cAff a₀ g x₀ x) (hc.sub hc_aff_memLp))

end CoherentPhaseLaw.Proofs.Theorem5

end
