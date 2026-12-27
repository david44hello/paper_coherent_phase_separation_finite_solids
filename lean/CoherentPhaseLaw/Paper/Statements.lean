-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CoherentPhaseLaw.Defs
public import CoherentPhaseLaw.Proofs.LinearElasticity
public import CoherentPhaseLaw.Proofs.Theorem1Beltrami
public import CoherentPhaseLaw.Proofs.Theorem2Curvature
public import CoherentPhaseLaw.Proofs.Theorem3Affine
public import CoherentPhaseLaw.Proofs.Theorem3SphereSpinodal
public import CoherentPhaseLaw.Proofs.Theorem4Bathtub
public import CoherentPhaseLaw.Proofs.Theorem5Anisotropic
public import CoherentPhaseLaw.Proofs.Theorem6Dynamics

/-!
# Public Statements of Theorems 1 to 6 and Corollary 1 (Version 1)

One public declaration per mapped claim-map row of *No Misfit Strain, However Large,
Can Stop Spinodal Decomposition in a Large Enough Free-Standing Crystal* (version 1).
Each comment summarizes the hypotheses of the theorem below it; read the Lean statements
for all premises of individual implications.
-/

@[expose] public section

namespace CoherentPhaseLaw

open scoped BigOperators Matrix Topology
open Filter MeasureTheory CoherentPhaseLaw.Inputs

/-! ## Theorem 1: Splitting of the Energy (`thm:splitting`) -/

/-- Theorem 1 (1), Beltrami stress and potential of the non-harmonic part.
Given a bounded open domain `D`, an `ElasticSobolevSetup D`, an `H02BeltramiSetup D E`,
isotropic moduli `Y > 0` and `-1 < ν < 1/2`, dilatational misfit `η`, and `c_bulk ∈ (harmonicBergman H)ᗮ`,
there is a unique `ψ : H.H02` with `H.laplL2 ψ = c_bulk`, together with a weak traction-free equilibrium
element `u_bulk : E.V` whose symmetric gradient is `(η(1+ν)/(1-ν)) • H.hess ψ` a.e. on `D.Ω`,
whose isotropic stress equals the explicit Beltrami tensor `-(η Y/(1-ν))((tr ∇²ψ)I - ∇²ψ)` a.e.,
and whose free elastic energy equals `bcModulus Y ν η * ‖c_bulk‖ ^ 2`.
Only the symmetric gradient of `u_bulk` is specified; its explicit identification with
`(η(1+ν)/(1-ν)) ∇ψ` and membership in `H₀¹(Ω; ℝ³)` are external. -/
theorem theorem1_part1 {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergman H)ᗮ) :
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
          bcModulus Y ν η * ‖c_bulk‖ ^ 2 :=
  Proofs.Theorem1.theorem1_part1_beltrami_bulk H hY hνlo hνhi c_bulk hc_bulk

/-- Theorem 1 (2), canonical three-way orthogonal decomposition and Pythagorean energy splitting.
Given `D`, `E`, `H`, homogeneous isotropic stiffness `elastIso Y ν` (`Y > 0`, `-1 < ν < 1/2`),
dilatational misfit `η • I`, and any `c : L2Dom D.Ω`, there is a unique orthogonal decomposition
`c = c_aff + c_harm_perp + c_bulk` with `c_aff ∈ affineSubspace D`,
`c_harm_perp ∈ harmonicBergman H ⊓ (affineSubspace D)ᗮ`, and `c_bulk ∈ (harmonicBergman H)ᗮ`,
and for homogeneous isotropic stiffness and dilatational misfit `η • I` the free elastic energy
splits with zero cross-terms:
`Efree[c] = bcModulus Y ν η * ‖c_bulk‖ ^ 2 + Efree[c_harm_perp]`. -/
theorem theorem1_part2 {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c : L2Dom D.Ω) :
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman H ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman H)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 ∧
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c : Vec3 → ℝ) =
        bcModulus Y ν η * ‖p.2.2‖ ^ 2 +
        Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (p.2.1 : Vec3 → ℝ) :=
  Proofs.Theorem1.theorem1_part2_canonical H hY hνlo hνhi c

/-- Theorem 1 (2), zero mean for every bulk mode, and Bitter–Crum identity for homogeneous
isotropic stiffness and dilatational misfit `η • I`.
Given `D`, `E`, `H`, `Y > 0`, `-1 < ν < 1/2`, `η`, and `c_bulk ∈ (harmonicBergman H)ᗮ`,
the integral of `c_bulk` over `D.Ω` vanishes and, for `fun _ => elastIso Y ν` and `η • (1 : Mat3)`,
`Efree[c_bulk] = EBCBounded[c_bulk]`. -/
theorem theorem1_part2_bulk_ebc {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c_bulk : L2Dom D.Ω) (hc_bulk : c_bulk ∈ (harmonicBergman H)ᗮ) :
    (∫ x in D.Ω, (c_bulk : Vec3 → ℝ) x) = 0 ∧
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c_bulk : Vec3 → ℝ) =
      EBCBounded D.Ω Y ν η (c_bulk : Vec3 → ℝ) :=
  Proofs.Theorem1.integral_eq_zero_of_mem_harmonicBergman_orth H hY hνlo hνhi c_bulk hc_bulk

/-- Theorem 1 (2), radial core-shell Bitter–Crum rigidity on a ball.
Given `D`, `E`, `H`, `W : WeylMeanValueInput R D E H`, `Y > 0`, `-1 < ν < 1/2`, `η`,
and a radial `c₀ ∈ L²(D.Ω)` (`c₀ x = g (normSq3 x)` a.e.) with zero integral on `D.Ω`,
`c₀ ∈ (harmonicBergman H)ᗮ` and `Efree[c₀] = bcModulus Y ν η * ‖c₀‖ ^ 2`. -/
theorem theorem1_part2_radial_coreshell {R Y ν η : ℝ}
    {D : BoundedDomain} {E : ElasticSobolevSetup D} (H : H02BeltramiSetup D E)
    (W : WeylMeanValueInput R D E H)
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (c₀ : L2Dom D.Ω) (g : ℝ → ℝ)
    (hrad : ∀ᵐ x ∂(volume.restrict D.Ω), c₀ x = g (normSq3 x))
    (hmean : (∫ x in D.Ω, c₀ x) = 0) :
    c₀ ∈ (harmonicBergman H)ᗮ ∧
    Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) =
      bcModulus Y ν η * ‖c₀‖ ^ 2 :=
  Proofs.Theorem1.theorem1_part2_radial_coreshell_rigidity H W hY hνlo hνhi c₀ g hrad hmean

/-- Theorem 1 (3), universal two-sided Bitter–Crum bracket on the canonical three-way decomposition.
Given `D`, `E`, `H`, `Y > 0`, `-1 < ν < 1/2`, `η ≠ 0`, `N : NewtonianZeroExtInput D E H` (supplying an
admissible trial strain `u_w` with trace `f`, squared-norm balance with nonnegative remainder, and
rigidity implication), and any `c : L2Dom D.Ω`, its unique canonical decomposition
`c = c_aff + c_harm_perp + c_bulk` satisfies
`bcModulus Y ν η * ‖c_bulk‖ ^ 2 ≤ Efree[c] ≤ bcModulus Y ν η * ‖c_harm_perp + c_bulk‖ ^ 2`. -/
theorem theorem1_part3 {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E H)
    (c : L2Dom D.Ω) :
    ∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman H ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman H)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 ∧
      bcModulus Y ν η * ‖p.2.2‖ ^ 2 ≤
        Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c : Vec3 → ℝ) ∧
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c : Vec3 → ℝ) ≤
        bcModulus Y ν η * ‖p.2.1 + p.2.2‖ ^ 2 :=
  Proofs.Theorem1.theorem1_part3_universal_bracket H hY hνlo hνhi hη N c

/-- Theorem 1 (4), connected-complement equality characterization and strict harmonic relaxation.
Given `D`, `E`, `H`, `Y > 0`, `-1 < ν < 1/2`, `η ≠ 0`, `N : NewtonianZeroExtInput D E H`, and
`IsConnected (closure D.Ω)ᶜ`: for every `c₀ : L2Dom D.Ω`, `Efree[c₀] ≤ bcModulus Y ν η * ‖c₀‖ ^ 2` with
equality if and only if `c₀ ∈ (harmonicBergman H)ᗮ` (taking `c₀ = c - meanOn D.Ω c` gives the paper's
Bitter–Crum comparison); and every nonzero zero-mean `h ∈ harmonicBergman H` satisfies strict relaxation
`Efree[h] < EBCBounded[h]`. -/
theorem theorem1_part4 {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E) {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E H)
    (hconn : IsConnected (closure D.Ω)ᶜ) :
    (∀ c₀ : L2Dom D.Ω,
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) ≤
        bcModulus Y ν η * ‖c₀‖ ^ 2 ∧
      (Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (c₀ : Vec3 → ℝ) =
        bcModulus Y ν η * ‖c₀‖ ^ 2 ↔ c₀ ∈ (harmonicBergman H)ᗮ)) ∧
    (∀ h : L2Dom D.Ω, h ∈ harmonicBergman H → h ≠ 0 → (∫ x in D.Ω, (h : Vec3 → ℝ) x) = 0 →
      Efree D.Ω E.strainSet (fun _ => elastIso Y ν) (η • (1 : Mat3)) (h : Vec3 → ℝ) <
        EBCBounded D.Ω Y ν η (h : Vec3 → ℝ)) :=
  ⟨fun c₀ => let r := Proofs.Theorem1.theorem1_part3_and_part4 H hY hνlo hνhi hη N c₀
             ⟨r.1, r.2 hconn⟩,
   fun h hh hne hmean =>
     Proofs.Theorem1.strict_relaxation_nonconst_harmonic H hY hνlo hνhi hη N hconn h hh hne hmean⟩

/-! ## Theorem 2: Relaxation at Flat, Convex, and Concave Surfaces (`thm:curvature`) -/

/-- Theorem 2 (1), half-space Hooke identity and two-eigenvalue law.
For `Y ≠ 0`, `η ≠ 0`, `1 + ν ≠ 0`, `1 - ν ≠ 0`, `1 - 2ν ≠ 0`, any `h`, and any `normBulkSq, normHarmSq`,
the diagonal harmonic strain `diag(η ν h, -η h, η ν h)` has uniaxial stress `diag(0, -η Y h, 0)`,
energy ratio `lamHalf ν = (1 - ν)/2`, and the orthogonal stress-trace energy equals
`bcModulus Y ν η * normBulkSq + lamHalf ν * (bcModulus Y ν η * normHarmSq)`. -/
theorem theorem2_part1_halfspace (Y ν η h normBulkSq normHarmSq : ℝ)
    (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (hY : Y ≠ 0) (hη : η ≠ 0) :
    (let eDiag : Mat3 := Matrix.diagonal ![η * ν * h, -(η * h), η * ν * h]
     (elastIso Y ν).apply eDiag = Matrix.diagonal ![0, -(η * Y * h), 0] ∧
     (1 / 2 : ℝ) * (elastIso Y ν).energyDensity eDiag = (1 / 2 : ℝ) * η ^ 2 * Y * h ^ 2 ∧
     ((1 / 2 : ℝ) * η ^ 2 * Y) / bcModulus Y ν η = lamHalf ν) ∧
    -(η / 2) * (-(2 * η * Y / (1 - ν)) * normBulkSq + -(η * Y) * normHarmSq) =
      bcModulus Y ν η * normBulkSq + lamHalf ν * (bcModulus Y ν η * normHarmSq) :=
  ⟨Proofs.Theorem2.half_space_hooke_and_ratio Y ν η h h1 h2 h3 hY hη,
   Proofs.Theorem2.half_space_two_eigenvalue_law Y ν η normBulkSq normHarmSq h2⟩

/-- Theorem 2 (2)–(3) core elimination and Cosserat Möbius equivalence.
For any real degree `p ≠ 1`, `μ ≠ 0`, `η ≠ 0`, `1 + ν ≠ 0`, `1 - ν ≠ 0`, `1 - 2ν ≠ 0`,
`lamDenom p ν ≠ 0`, and `2 p² + 4 p + 3 ≠ 0`, the closed-form `(A, B, C)` coefficients satisfy
the Navier–Cauchy and traction-free boundary equations with energy ratio `lamUnified p ν`,
which equals `cosseratMobius ν (cosseratRho p)` (with `cosseratMobius ν (-1) = 1`). -/
theorem theorem2_navier_cauchy (p μ ν η : ℝ)
    (hμ : μ ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - ν ≠ 0) (h3 : 1 - 2 * ν ≠ 0) (hη : η ≠ 0)
    (hQ : lamDenom p ν ≠ 0) (hp1 : p ≠ 1) (hCoss : 2 * p ^ 2 + 4 * p + 3 ≠ 0) :
    (let lam := 2 * μ * ν / (1 - 2 * ν)
     let K3 := 3 * lam + 2 * μ
     let Y := 2 * μ * (1 + ν)
     let Q := lamDenom p ν
     let B := -(3 * η * (1 + ν)) / (2 * Q)
     let C := (2 * p + 1) * η * (1 + ν) / Q
     let A := -(2 * p * B + C) / (2 * (p - 1))
     let D := 2 * p * B + (p + 3) * C
     (((4 * p + 2) * μ + 2 * p * (lam + μ)) * B +
       (2 * μ + (p + 3) * (lam + μ)) * C = K3 * η) ∧
     (2 * (p - 1) * A + 2 * p * B + C = 0) ∧
     (2 * p * (lam + μ) * B + ((p + 2) * μ + (p + 3) * lam) * C = K3 * η) ∧
     (3 * η - D = η * p * (p - 1) * (1 - 2 * ν) / Q) ∧
     (((1 / 2 : ℝ) * K3 * η * (3 * η - D)) / bcModulus Y ν η = lamUnified p ν)) ∧
    cosseratMobius ν (cosseratRho p) = lamUnified p ν ∧
    cosseratMobius ν (-1) = 1 :=
  ⟨Proofs.Theorem2.unified_navier_cauchy_elimination p μ ν η hμ h1 h2 h3 hη hQ hp1,
   Proofs.Theorem2.cosserat_mobius_equivalence p ν h2 hCoss hQ⟩

/-- Theorem 2 (2), interior sphere spectrum, strict monotonicity, limit, and spectral gap.
For `-1 < ν < 1/2`: `lamInt 0 ν = 0`, `lamInt 1 ν = 0`, `lamInt ℓ ν < lamInt (ℓ + 1) ν < lamHalf ν`
for every `ℓ ≥ 1`, `lim_{ℓ → ∞} lamInt ℓ ν = lamHalf ν`, and no point of `(lamHalf ν, 1)` lies in
`{lamInt ℓ ν | ℓ : ℕ} ∪ {lamHalf ν, 1}`. -/
theorem theorem2_part2_ball_spectrum {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    (lamInt 0 ν = 0 ∧ lamInt 1 ν = 0) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → lamInt ℓ ν < lamInt (ℓ + 1) ν ∧ lamInt ℓ ν < lamHalf ν) ∧
    Tendsto (fun ℓ : ℕ => lamInt ℓ ν) atTop (nhds (lamHalf ν)) ∧
    (∀ lam ∈ Set.Ioo (lamHalf ν) 1,
      lam ≠ lamHalf ν ∧ lam ≠ 1 ∧ ∀ ℓ : ℕ, lam ≠ lamInt ℓ ν) :=
  ⟨Proofs.Theorem2.lamInt_zero_and_one ν,
   fun _ hℓ => Proofs.Theorem2.lamInt_strict_mono_and_lt_halfspace hℓ hνlo hνhi,
   Proofs.Theorem2.tendsto_lamInt hνlo hνhi,
   (Proofs.Theorem2.curvature_dichotomy_and_spectral_gap hνlo hνhi).2⟩

/-- Theorem 2 (2), sharp sphere coercivity floor with `(1 - ν)` cancellation.
For `Y > 0`, `-1 < ν < 1/2`, `η`, nonnegative `w_bulk`, and summable nonnegative `w : ℕ → ℝ`,
`lamInt 2 ν * bcModulus Y ν η = η² Y / (7 + 5ν)` and
`(η² Y / (7 + 5ν)) * (w_bulk + ∑' m, w m) ≤ bcModulus Y ν η * (w_bulk + ∑' m, lamInt (m + 2) ν * w m)`. -/
theorem theorem2_part2_coercivity_floor {Y ν η : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (w_bulk : ℝ) (hw_bulk : 0 ≤ w_bulk)
    (w : ℕ → ℝ) (hw_nn : ∀ m, 0 ≤ w m) (hw_sum : Summable w) :
    lamInt 2 ν * bcModulus Y ν η = η ^ 2 * Y / (7 + 5 * ν) ∧
    (η ^ 2 * Y / (7 + 5 * ν)) * (w_bulk + ∑' m : ℕ, w m) ≤
      bcModulus Y ν η * (w_bulk + ∑' m : ℕ, lamInt (m + 2) ν * w m) :=
  Proofs.Theorem2.sphere_coercivity_floor_series hY hνlo hνhi w_bulk hw_bulk w hw_nn hw_sum

/-- Theorem 2 (3), exterior spherical cavity spectrum and full curvature dichotomy chain.
For `-1 < ν < 1/2` and any `B : ℝ`: `lamExt 1 ν = 1` with rigid-translation boundary collapse,
`lamHalf ν < lamExt (ℓ + 1) ν < lamExt ℓ ν` for all `ℓ ≥ 1`, `lim_{ℓ → ∞} lamExt ℓ ν = lamHalf ν`,
and for all `ℓ ≥ 2` the strict dichotomy chain
`0 = λ₁^int < λ₂^int ≤ λ_ℓ^int < (1-ν)/2 < λ_ℓ^ext ≤ λ₂^ext < λ₁^ext = 1` holds. -/
theorem theorem2_part3_cavity_dichotomy {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (B : ℝ) :
    (lamExt 1 ν = 1 ∧
      (let C := 2 * B; let A := -(B / 3); -3 * (A + B) + C = 0 ∧ A + B = 2 * B / 3)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → lamHalf ν < lamExt (ℓ + 1) ν ∧ lamExt (ℓ + 1) ν < lamExt ℓ ν) ∧
    Tendsto (fun ℓ : ℕ => lamExt ℓ ν) atTop (nhds (lamHalf ν)) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ →
      lamInt 1 ν < lamInt 2 ν ∧ lamInt 2 ν ≤ lamInt ℓ ν ∧ lamInt ℓ ν < lamHalf ν ∧
      lamHalf ν < lamExt ℓ ν ∧ lamExt ℓ ν ≤ lamExt 2 ν ∧ lamExt 2 ν < lamExt 1 ν ∧
      lamExt 1 ν = 1) :=
  ⟨Proofs.Theorem2.lamExt_dipole_attains_one hνhi B,
   fun _ hℓ => Proofs.Theorem2.lamExt_strict_anti_and_gt_halfspace hℓ hνlo hνhi,
   Proofs.Theorem2.tendsto_lamExt hνlo hνhi,
   (Proofs.Theorem2.curvature_dichotomy_and_spectral_gap hνlo hνhi).1⟩

/-- Theorem 2 (4), 2D holomorphic trial energy density and thin-plate `O(h²)` ceiling.
For `Y > 0`, `-1 < ν < 1/2`, `η ≠ 0`, `h > 0`, `gradSq ≥ 0`, `varSq > 0`, and any `c, cbar, z, cx, cy`:
the 2D holomorphic trial strain has density `lamHalf ν * bcModulus Y ν η * (c - cbar)²`,
the thin-plate trial shear strain has density `(lameMu Y ν * η² / 2) * z² * (cx² + cy²)`,
`∫ z in (-h/2)..(h/2), z² = h³ / 12`, and the integrated energy and ratio equal
`(lameMu Y ν * η² * h³ / 24) * gradSq` and `((1 - ν) * h² / (48 * (1 + ν))) * (gradSq / varSq)`. -/
theorem theorem2_part4_thin_plate (Y ν η h c cbar z cx cy gradSq varSq : ℝ)
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2) (hη : η ≠ 0)
    (hh : 0 < h) (hgrad : 0 ≤ gradSq) (hvar : 0 < varSq) :
    (let E : Mat3 := Matrix.diagonal ![η * ν * (c - cbar), η * ν * (c - cbar), -(η * (c - cbar))]
     (elastIso Y ν).apply E = Matrix.diagonal ![0, 0, -(η * Y * (c - cbar))] ∧
     (1 / 2 : ℝ) * (elastIso Y ν).energyDensity E =
       lamHalf ν * (bcModulus Y ν η * (c - cbar) ^ 2)) ∧
    (let E : Mat3 := Matrix.of ![
      ![0, 0, (1 / 2 : ℝ) * η * z * cx],
      ![0, 0, (1 / 2 : ℝ) * η * z * cy],
      ![(1 / 2 : ℝ) * η * z * cx, (1 / 2 : ℝ) * η * z * cy, 0]]
     (1 / 2 : ℝ) * (elastIso Y ν).energyDensity E =
       (lameMu Y ν * η ^ 2 / 2) * z ^ 2 * (cx ^ 2 + cy ^ 2)) ∧
    (∫ t in (-(h / 2))..(h / 2), t ^ 2 = h ^ 3 / 12) ∧
    ((lameMu Y ν * η ^ 2 / 2) * (∫ t in (-(h / 2))..(h / 2), t ^ 2) * gradSq =
       lameMu Y ν * η ^ 2 * h ^ 3 / 24 * gradSq ∧
     (lameMu Y ν * η ^ 2 * h ^ 3 / 24 * gradSq) / (bcModulus Y ν η * h * varSq) =
       ((1 - ν) * h ^ 2 / (48 * (1 + ν))) * (gradSq / varSq)) :=
  ⟨Proofs.Theorem2.holomorphic_2d_trial_energy_density Y ν η c cbar
      (by linarith) (by linarith) (by linarith),
   Proofs.Theorem2.thin_plate_trial_energy_density Y ν η z cx cy,
   Proofs.Theorem2.thin_plate_z_integral h,
   Proofs.Theorem2.thin_plate_integrated_bound Y ν η h gradSq varSq hY hνlo hνhi hη hh hgrad hvar⟩

/-! ## Theorem 3 & Corollary 1: Affine Nullspace, Threshold Ceiling, Critical Size, and Exact Sphere Law -/

/-- Theorem 3 (1), universal affine zero-stress nullspace.
For any bounded domain `D`, `ElasticSobolevSetup D`, uniformly coercive measurable 21-constant
inhomogeneous elasticity field `C` (`UniformlyCoerciveOn D.Ω C c₀ C₀`), symmetric `ε₀`, and affine field
`cAff a₀ g x₀`, `uAff ε₀ a₀ g x₀` is everywhere Fréchet differentiable with Jacobian whose symmetric part
is `cAff a₀ g x₀ x • ε₀`, defines an admissible `v : E.V` matching `cAff • ε₀` a.e. on `D.Ω`, and gives
`Efree D.Ω E.strainSet C ε₀ (cAff a₀ g x₀) = 0`. -/
theorem theorem3_part1 {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm) (a₀ : ℝ) (g x₀ : Vec3) :
    (∀ x : Vec3, HasFDerivAt (uAff ε₀ a₀ g x₀) (matToCLM (uAffJacobian ε₀ a₀ g x₀ x)) x ∧
      symmPart (uAffJacobian ε₀ a₀ g x₀ x) = cAff a₀ g x₀ x • ε₀) ∧
    (∃ v : E.V, ∀ᵐ x ∂(volume.restrict D.Ω), E.symmGrad v x = cAff a₀ g x₀ x • ε₀) ∧
    Efree D.Ω E.strainSet C ε₀ (cAff a₀ g x₀) = 0 :=
  ⟨fun x => ⟨Proofs.Theorem3.hasFDerivAt_uAff ε₀ hε₀ a₀ g x₀ x,
             Proofs.Theorem3.symmPart_uAffJacobian ε₀ hε₀ a₀ g x₀ x⟩,
   Proofs.Theorem3.theorem3_part1_affine_nullspace E hC hε₀ a₀ g x₀⟩

/-- Theorem 3 (2), directional inertia-tensor spinodal ceiling.
Given bounded `D`, `E`, `isH1` containing all zero-mean affine fields `cAff 0 g (centroidOn D.Ω)` with
gradient `g`, positive-semidefinite gradient tensor `K`, uniformly coercive `C`, symmetric `ε₀`, and
any `g : Vec3` with `gᵀ M_Ω g > 0`, `Lambda1Free D E isH1 K C ε₀ ≤ (gᵀ K g) / (gᵀ M_Ω g)`. -/
theorem theorem3_part2_inertia_ceiling {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {isH1 : (Vec3 → ℝ) → (Vec3 → Vec3) → Prop}
    {K : Mat3} (hK_psd : ∀ v : Vec3, 0 ≤ dot3 v (K.mulVec v))
    {C : Vec3 → ElastTensor} {c₀ C₀ : ℝ} (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    (haff_H1 : ∀ g : Vec3, isH1 (cAff 0 g (centroidOn D.Ω)) (fun _ => g))
    (g : Vec3) (hgM : 0 < dot3 g ((inertiaTensorOn D.Ω).mulVec g)) :
    Lambda1Free D E isH1 K C ε₀ ≤
      dot3 g (K.mulVec g) / dot3 g ((inertiaTensorOn D.Ω).mulVec g) :=
  Proofs.Theorem3.theorem3_part2_inertia_ceiling E hK_psd hC hε₀ haff_H1 g hgM

/-- Theorem 3 (2) and Corollary 1 numerical constants for the ball and rectangular box.
Unconditionally proves: the 1D integral ratio `(∫_{-1}^1 z²(1 - z²))/(∫_{-1}^1 (1 - z²)) = 1/5`;
`sphBesselJ1Deriv z = 0` has a unique root `z₁₁` on `(0, π)`, which is the first positive root
(`∀ z ∈ (0, z₁₁), sphBesselJ1Deriv z ≠ 0`) and satisfies `2.08157597 < z₁₁ < 2.081576`,
`5 / z₁₁² - 1 < 0.153946`, and `√5 / z₁₁ < 1.0743`; and `√12 / π < 1.1027`. -/
theorem theorem3_part2_sphere_and_box_caps :
    ((∫ z in (-1 : ℝ)..1, z ^ 2 * (1 - z ^ 2)) / (∫ z in (-1 : ℝ)..1, (1 - z ^ 2)) = 1 / 5) ∧
    ((∃! z11 : ℝ, z11 ∈ Set.Ioo (0 : ℝ) Real.pi ∧ sphBesselJ1Deriv z11 = 0) ∧
      (∀ z11 : ℝ, z11 ∈ Set.Ioo (0 : ℝ) Real.pi → sphBesselJ1Deriv z11 = 0 →
        2.08157597 < z11 ∧ z11 < 2.081576 ∧
        5 / z11 ^ 2 - 1 < 0.153946 ∧ Real.sqrt 5 / z11 < 1.0743 ∧
        ∀ z : ℝ, 0 < z → z < z11 → sphBesselJ1Deriv z ≠ 0)) ∧
    Real.sqrt 12 / Real.pi < 1.1027 :=
  ⟨Proofs.Theorem4.ball_inertia_ratio_eq_one_fifth,
   Proofs.Theorem3Sphere.existsUnique_z11,
   Proofs.Theorem3.box_critical_size_cap⟩

/-- Corollary 1 (`cor:critical-size`), existence, uniqueness, and misfit-independent critical-size bracket.
Given `μK > 0`, `Minv > 0`, `α₀ > 0`, and a continuous strictly decreasing scaled threshold `Λ` on `(0, ∞)`
satisfying `μK / L² ≤ Λ L ≤ Minv / L²` for all `L > 0`, there is a unique `L_c > 0` with `Λ L_c = α₀`,
linear stability for `0 < L < L_c`, linear instability for `L > L_c`, and
`1 ≤ L_c / √(μK / α₀) ≤ √(Minv / μK)`; moreover any concave `g` on `(0, ∞)` makes `L ↦ g(L⁻²)` continuous. -/
theorem corollary1_critical_size
    (Λ : ℝ → ℝ) {μK Minv α₀ : ℝ}
    (hμK : 0 < μK) (hMinv : 0 < Minv) (hα₀ : 0 < α₀)
    (hcont : ContinuousOn Λ (Set.Ioi 0))
    (hanti : StrictAntiOn Λ (Set.Ioi 0))
    (hbracket : ∀ L : ℝ, 0 < L → μK / L ^ 2 ≤ Λ L ∧ Λ L ≤ Minv / L ^ 2) :
    (∃! Lc : ℝ, 0 < Lc ∧ Λ Lc = α₀ ∧
      (∀ L : ℝ, 0 < L → L < Lc → α₀ < Λ L) ∧
      (∀ L : ℝ, Lc < L → Λ L < α₀) ∧
      let L0 := Real.sqrt (μK / α₀)
      1 ≤ Lc / L0 ∧ Lc / L0 ≤ Real.sqrt (Minv / μK)) ∧
    (∀ g : ℝ → ℝ, ConcaveOn ℝ (Set.Ioi 0) g →
      ContinuousOn (fun L : ℝ => g (L ^ (-2 : ℤ))) (Set.Ioi 0)) :=
  ⟨Proofs.Theorem3.corollary1_critical_size Λ hμK hMinv hα₀ hcont hanti hbracket,
   fun g hg => Proofs.Theorem3.continuousOn_scaled_threshold_of_concave g hg⟩

/-- Theorem 3 (3), exact radial `ℓ = 1` modified spherical Bessel ODE and radial-moment identities.
For `s ≠ 0` and `r ≠ 0`: `modSphBesselI1 (s * r)` solves the radial `ℓ = 1` modified Bessel ODE,
`d/dr (r³ i₂(s r)) = s r³ i₁(s r)`, and `d/dr (r³ j₂(s r)) = s r³ j₁(s r)`. -/
theorem theorem3_part3_bessel_identities {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    (let u := modSphBesselI1 (s * r)
     let u' := s * modSphBesselI1Deriv (s * r)
     (HasDerivAt (fun t => modSphBesselI1 (s * t)) u' r) ∧
     (HasDerivAt (fun t => s * modSphBesselI1Deriv (s * t))
       (s ^ 2 * (((s * r) ^ 3 + 6 * (s * r)) * Real.cosh (s * r) -
         (3 * (s * r) ^ 2 + 6) * Real.sinh (s * r)) / (s * r) ^ 4) r) ∧
     (-((((s ^ 2 * (((s * r) ^ 3 + 6 * (s * r)) * Real.cosh (s * r) -
         (3 * (s * r) ^ 2 + 6) * Real.sinh (s * r)) / (s * r) ^ 4)) +
       (2 / r) * u' - (2 / r ^ 2) * u)) + s ^ 2 * u = 0)) ∧
    HasDerivAt (fun t => t ^ 3 * modSphBesselI2 (s * t))
      (s * r ^ 3 * modSphBesselI1 (s * r)) r ∧
    HasDerivAt (fun t => t ^ 3 * sphBesselJ2 (s * t))
      (s * r ^ 3 * sphBesselJ1 (s * r)) r :=
  ⟨Proofs.Theorem3Sphere.modSphBesselI1_ode hs hr,
   Proofs.Theorem3Sphere.hasDerivAt_r3_modSphBesselI2 hs hr,
   Proofs.Theorem3Sphere.hasDerivAt_r3_sphBesselJ2 hs hr⟩

/-- Theorem 3 (3), exact cubic polynomial eigenmode `f(r) = r (3 - r²)` at `β = Λ̂ = 35 / 8`.
Unconditionally verifies `f'(1) = 0`, negative radial `ℓ = 1` Laplacian `10 r`, radial moment `16 / 7`,
and exact ratio `35 / 8`. -/
theorem theorem3_part3_polynomial_mode :
    let f : ℝ → ℝ := fun r => r * (3 - r ^ 2)
    let f' : ℝ → ℝ := fun r => 3 - 3 * r ^ 2
    let f'' : ℝ → ℝ := fun r => -(6 * r)
    (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
    (f' 1 = 0) ∧
    (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
    (∀ r : ℝ, r ≠ 0 → -(f'' r + (2 / r) * f' r - (2 / r ^ 2) * f r) = 10 * r) ∧
    (5 * ∫ r in (0 : ℝ)..1, r ^ 3 * f r = 16 / 7) ∧
    ((10 : ℝ) / (5 * ∫ r in (0 : ℝ)..1, r ^ 3 * f r) = 35 / 8) :=
  Proofs.Theorem3Sphere.exact_polynomial_eigenmode_35_8

/-- Theorem 3 (3), exact large-`β` boundary-layer expansion of the sphere spinodal eigenvalue.
Unconditionally proves `Λ̂(s) = 5 - 5 s⁻¹ + 20 s⁻² + O(s⁻³)` and
`Λ̂(s) = 5 - 5 β(s)⁻¹/² + 20 β(s)⁻¹ + O(β(s)⁻³/²)` as `s → +∞`. -/
theorem theorem3_part3_asymptotics :
    let r : ℝ → ℝ := fun s => modSphBesselI2 s / modSphBesselI1Deriv s
    let beta : ℝ → ℝ := fun s => s ^ 2 / (1 - 5 * r s / s ^ 2)
    let lamHat : ℝ → ℝ := fun s => beta s - s ^ 2
    ((fun s : ℝ => lamHat s - (5 - 5 * s⁻¹ + 20 * s ^ (-2 : ℤ))) =O[atTop]
      (fun s : ℝ => s ^ (-3 : ℤ))) ∧
    ((fun s : ℝ => lamHat s - (5 - 5 * (beta s) ^ (-(1 / 2 : ℝ)) + 20 * (beta s)⁻¹)) =O[atTop]
      (fun s : ℝ => (beta s) ^ (-(3 / 2 : ℝ)))) :=
  Proofs.Theorem3Sphere.lambdaHat_large_beta_asymptotic

/-! ## Theorem 4: Two-Phase Patterns (`thm:bathtub`) -/

/-- Theorem 4 (1), Bathtub superlevel minimizer of binary `L²` distance for a fixed function `a`
(planar cut when `a` is non-constant affine).
Given `D`, `B : BathtubPrincipleInput D`, `0 < cbar < 1`, and a measurable integrable `a` with `a²` integrable
and measure-zero level sets on `D.Ω`, there exists a threshold `tStar` whose superlevel slice
`EStar = D.Ω ∩ {x | tStar < a x}` has measure `cbar * volume.real D.Ω` and minimizes
`∫_Ω (1_E - a)²` over all measurable `E ⊆ D.Ω` of measure `cbar * volume.real D.Ω`. -/
theorem theorem4_part1 {D : BoundedDomain}
    (B : BathtubPrincipleInput D) {cbar : ℝ} (h0 : 0 < cbar) (h1 : cbar < 1)
    (a : Vec3 → ℝ) (ha_meas : Measurable a) (ha_int : Integrable a (volume.restrict D.Ω))
    (ha2_int : Integrable (fun x => (a x) ^ 2) (volume.restrict D.Ω))
    (hlevel : ∀ t : ℝ, volume (D.Ω ∩ { x | a x = t }) = 0) :
    ∃ tStar : ℝ,
      let EStar := D.Ω ∩ { x | tStar < a x }
      MeasurableSet EStar ∧
      volume.real EStar = cbar * volume.real D.Ω ∧
      (∀ E : Set Vec3, MeasurableSet E → E ⊆ D.Ω →
        volume.real E = cbar * volume.real D.Ω →
        ∫ x in D.Ω, (Set.indicator E (fun _ => (1 : ℝ)) x - a x) ^ 2 =
          cbar * volume.real D.Ω + (∫ x in D.Ω, (a x) ^ 2) - 2 * ∫ x in E, a x) ∧
      (∀ E : Set Vec3, MeasurableSet E → E ⊆ D.Ω →
        volume.real E = cbar * volume.real D.Ω →
        ∫ x in D.Ω, (Set.indicator EStar (fun _ => (1 : ℝ)) x - a x) ^ 2 ≤
          ∫ x in D.Ω, (Set.indicator E (fun _ => (1 : ℝ)) x - a x) ^ 2) :=
  Proofs.Theorem4.theorem4_part1_bathtub_planar_cut B h0 h1 a ha_meas ha_int ha2_int hlevel

/-- Theorem 4 (2), spherical-cap geometric profile `Φ(s)` and exact binary elastic floor in a ball.
Proves the spherical-cap integrals, unique cut height `s ∈ (-1, 1)` for every `cbar ∈ (0, 1)`,
`Φ(s) ≥ 19/64` with minimum at `s = 0`, strict increase on `[0, 1)`, and `lim_{s → 1⁻} Φ(s) = 1`;
and for `Y > 0`, `-1 < ν < 1/2`, `η`, `s ∈ (-1, 1)`, `vol ≥ 0`, `cbar ∈ (0, 1)`, given geometric
floor `capPhi s * (cbar * (1 - cbar) * vol) ≤ nonAffSq` and sphere coercivity
`(η² Y / (7 + 5ν)) * nonAffSq ≤ EfreeVal`, establishes the full chain down to
`(19(1 - ν) / (64(7 + 5ν))) * EBC`. -/
theorem theorem4_part2 {Y ν η s cbar vol EfreeVal nonAffSq : ℝ}
    (hY : 0 < Y) (hνlo : -1 < ν) (hνhi : ν < 1 / 2)
    (hs1 : -1 < s) (hs2 : s < 1) (hvol : 0 ≤ vol)
    (hcbar0 : 0 < cbar) (hcbar1 : cbar < 1)
    (hgeom : capPhi s * (cbar * (1 - cbar) * vol) ≤ nonAffSq)
    (hcoerc : (η ^ 2 * Y / (7 + 5 * ν)) * nonAffSq ≤ EfreeVal) :
    ((3 / 4 : ℝ) * ∫ z in s..1, (1 - z ^ 2) = capCbar s) ∧
    ((3 / 4 : ℝ) * ∫ z in s..1, z * (1 - z ^ 2) = capM1 s) ∧
    (∃! s' : ℝ, s' ∈ Set.Ioo (-1 : ℝ) 1 ∧ capCbar s' = cbar) ∧
    ((∀ t : ℝ, -1 < t → t < 1 →
        1 - 5 * (capM1 t) ^ 2 / (capCbar t * (1 - capCbar t)) = capPhi t) ∧
      (∀ t : ℝ, -1 < t → t < 1 → 19 / 64 ≤ capPhi t) ∧
      capPhi 0 = 19 / 64 ∧
      (∀ s1 s2 : ℝ, 0 ≤ s1 → s1 < s2 → s2 < 1 → capPhi s1 < capPhi s2 ∧ capPhi s2 < 1) ∧
      Tendsto capPhi (𝓝[<] 1) (𝓝 1)) ∧
    (let ebc := bcModulus Y ν η * (cbar * (1 - cbar) * vol)
     (η ^ 2 * Y / (7 + 5 * ν)) * capPhi s * (cbar * (1 - cbar) * vol) ≤ EfreeVal ∧
     (η ^ 2 * Y / (7 + 5 * ν)) * capPhi s * (cbar * (1 - cbar) * vol) =
       ((1 - ν) / (7 + 5 * ν)) * capPhi s * ebc ∧
     (19 * (1 - ν) / (64 * (7 + 5 * ν))) * ebc ≤ EfreeVal) :=
  ⟨Proofs.Theorem4.capCbar_eq_integral s,
   Proofs.Theorem4.capM1_eq_integral s,
   Proofs.Theorem4.existsUnique_cap_height hcbar0 hcbar1,
   Proofs.Theorem4.spherical_cap_phi_properties,
   Proofs.Theorem4.theorem4_part2_binary_elastic_floor hY hνlo hνhi hs1 hs2 hvol hcbar0 hcbar1
     hgeom hcoerc⟩

/-- Theorem 4 (3), exact Janus half-ball odd Legendre integrals, affine weight `45/64`, and series convergence.
For every `-1 < ν < 1/2`: `∫_0^1 P_{2m+1}(t) dt = janusOddIntegral m` for all `m : ℕ`,
`janusWeight 0 = 45 / 64`, and both series `∑' m, janusWeight m` and
`∑' m, lamInt (2*(m+1)+1) ν * janusWeight (m+1)` are summable. -/
theorem theorem4_part3 {ν : ℝ} (hνlo : -1 < ν) (hνhi : ν < 1 / 2) :
    (∀ m : ℕ, ∫ t in (0 : ℝ)..1, (legendreP (2 * m + 1)).eval t = janusOddIntegral m) ∧
    janusWeight 0 = 45 / 64 ∧
    Summable janusWeight ∧
    Summable (fun m : ℕ => lamInt (2 * (m + 1) + 1) ν * janusWeight (m + 1)) :=
  ⟨Proofs.Theorem4.integral_legendreP_odd_eq,
   Proofs.Theorem4.janusWeight_zero,
   Proofs.Theorem4.summable_janus_series hνlo hνhi⟩

/-- Theorem 4 (4), conditional pointwise excess-energy sign tests using supplied perimeter data.
Given `BS : BokowskiSpernerInput R`, `γint > 0`, `0 < cbar < 1`, any measurable finite-perimeter
`E ⊆ ball3 R` with `volume.real E = cbar * volume.real (ball3 R)`, and scalar elastic floor
`EfreeVal ≥ e_floor * (4π/3) R³`: proves the excess sharp-interface free-energy lower bound,
positivity when `Δfch ≤ e_floor`, positivity for `R < 3 γint ψ_iso(cbar) / (4(Δfch - e_floor))`
when `e_floor < Δfch`, and negative hemisphere value for `R > 3 γint / (4(Δfch - e_janus))`
when `e_janus < Δfch`. -/
theorem theorem4_part4 {R γint cbar Δfch e_floor e_janus : ℝ}
    (BS : BokowskiSpernerInput R) (hγ : 0 < γint)
    (hc0 : 0 < cbar) (hc1 : cbar < 1)
    (E : Set Vec3) (hE_meas : MeasurableSet E) (hE_fp : BS.isFinitePerim E) (hE_sub : E ⊆ ball3 R)
    (hE_vol : volume.real E = cbar * volume.real (ball3 R))
    (EfreeVal : ℝ) (hE_el : e_floor * (4 * Real.pi / 3 * R ^ 3) ≤ EfreeVal) :
    let ΔF := γint * BS.perim E + EfreeVal - Δfch * (4 * Real.pi / 3 * R ^ 3)
    Real.pi * R ^ 2 * γint * BS.psiIso cbar + (e_floor - Δfch) * (4 * Real.pi / 3 * R ^ 3) ≤ ΔF ∧
    (Δfch ≤ e_floor → 0 < ΔF) ∧
    (e_floor < Δfch → R < 3 * γint * BS.psiIso cbar / (4 * (Δfch - e_floor)) → 0 < ΔF) ∧
    (e_janus < Δfch → 3 * γint / (4 * (Δfch - e_janus)) < R →
      γint * BS.perim (sphCap3 R 0) + (e_janus - Δfch) * (4 * Real.pi / 3 * R ^ 3) < 0) :=
  Proofs.Theorem4.theorem4_part4_critical_radius_with_isoperimetry BS hγ hc0 hc1 E hE_meas hE_fp hE_sub
    hE_vol EfreeVal hE_el

/-- Remark on rank-1 uniaxial misfit (`rem:aniso-counterexample`).
For any elasticity tensor `C` and any `x : Vec3` with `x 2 ≠ 0`, the uniaxial eigenstrain `diag(0, 0, 1)`
matched by the prescribed piecewise-constant binary strain on `{x 2 > 0}` has zero pointwise strain energy density. -/
theorem remark_rank1_counterexample (C : ElastTensor) (x : Vec3) (hx : x 2 ≠ 0) :
    let ε₀ : Mat3 := Matrix.diagonal ![0, 0, 1]
    let c : ℝ := if 0 < x 2 then 1 else 0
    let εu : Mat3 := if 0 < x 2 then ε₀ else 0
    C.energyDensity (εu - c • ε₀) = 0 :=
  Proofs.Theorem4.rank1_uniaxial_zero_energy_counterexample C x hx

/-! ## Theorem 5: Anisotropic and Composition-Dependent Stiffness (`thm:anisotropic`) -/

/-- Theorem 5 (1), Loewner monotonicity and inhomogeneous two-phase stiffness bracket.
Given bounded `D`, `E`, uniformly coercive measurable tensor fields `Cmin`, `C`, `Cmax` on `D.Ω` with a.e.
Loewner order `Cmin x ≤ C x ≤ Cmax x` on `D.Ω`, symmetric `ε₀`, affine parameters `(a₀, g, x₀)`,
and `c ∈ L²(D.Ω)`: `Efree[cAff; C] = 0` and `Efree[c; Cmin] ≤ Efree[c; C] ≤ Efree[c; Cmax]`. -/
theorem theorem5_part1 {D : BoundedDomain} (E : ElasticSobolevSetup D)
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
  Proofs.Theorem5.theorem5_part1_inhomogeneous_bracket E hCmin hC hCmax hlo hhi hε₀ a₀ g x₀ hc

/-- Theorem 5 (2), sharp cubic Voigt–Kelvin Loewner sandwich with `E_g`/`T_{2g}` attainment,
exact Cahn directional modulus identity, and finite-domain bracket on the canonical three-way decomposition.
Given `D`, `E`, `H`, positive-definite cubic Voigt constants `C11 + 2 C12 > 0`, `C11 - C12 > 0`, `C44 > 0`,
`η ≠ 0`, `N : NewtonianZeroExtInput D E H`, and any `c : L2Dom D.Ω`:
proves `ℂ_- ≤ ℂ_cubic ≤ ℂ_+`, explicit `E_g`/`T_{2g}` equality attainment, equality of `Y(ℂ_±)/(1 - ν(ℂ_±))`
with `Y_min^Cahn` / `Y_max^Cahn`, and the finite-domain cubic bracket for `c = c_aff + c_harm_perp + c_bulk`. -/
theorem theorem5_part2 {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E)
    {C11 C12 C44 η : ℝ}
    (hK : 0 < C11 + 2 * C12) (hμ1 : 0 < C11 - C12) (hμ2 : 0 < C44) (hη : η ≠ 0)
    (N : NewtonianZeroExtInput D E H)
    (c : L2Dom D.Ω) :
    let K := (C11 + 2 * C12) / 3
    let μ1 := (C11 - C12) / 2
    let μ2 := C44
    let μmin := min μ1 μ2
    let μmax := max μ1 μ2
    let YminCahn := min (cahnY100 C11 C12) (cahnY111 C11 C12 C44)
    let YmaxCahn := max (cahnY100 C11 C12) (cahnY111 C11 C12 C44)
    (LoewnerLe (elastIsoKMu K μmin) (elastCubic C11 C12 C44) ∧
     LoewnerLe (elastCubic C11 C12 C44) (elastIsoKMu K μmax)) ∧
    (let E_Eg : Mat3 := Matrix.diagonal ![1, -1, 0]
     let E_T2g : Mat3 := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
     E_Eg.IsSymm ∧ E_T2g.IsSymm ∧
     (elastCubic C11 C12 C44).energyDensity E_Eg = (elastIsoKMu K μ1).energyDensity E_Eg ∧
     (elastCubic C11 C12 C44).energyDensity E_T2g = (elastIsoKMu K μ2).energyDensity E_T2g) ∧
    (youngFromKMu K μmin / (1 - poissonFromKMu K μmin) = YminCahn ∧
     youngFromKMu K μmax / (1 - poissonFromKMu K μmax) = YmaxCahn) ∧
    (∃! p : L2Dom D.Ω × L2Dom D.Ω × L2Dom D.Ω,
      p.1 ∈ affineSubspace D ∧
      p.2.1 ∈ harmonicBergman H ⊓ (affineSubspace D)ᗮ ∧
      p.2.2 ∈ (harmonicBergman H)ᗮ ∧
      c = p.1 + p.2.1 + p.2.2 ∧
      η ^ 2 * YminCahn * ‖p.2.2‖ ^ 2 +
        Efree D.Ω E.strainSet (fun _ => elastIsoKMu K μmin) (η • (1 : Mat3)) (p.2.1 : Vec3 → ℝ) ≤
        Efree D.Ω E.strainSet (fun _ => elastCubic C11 C12 C44) (η • (1 : Mat3)) (c : Vec3 → ℝ) ∧
      Efree D.Ω E.strainSet (fun _ => elastCubic C11 C12 C44) (η • (1 : Mat3)) (c : Vec3 → ℝ) ≤
        η ^ 2 * YmaxCahn * ‖p.2.1 + p.2.2‖ ^ 2) :=
  ⟨Proofs.Theorem5.cubic_loewner_sandwich C11 C12 C44,
   Proofs.Theorem5.cubic_loewner_sharpness C11 C12 C44,
   Proofs.Theorem5.cubic_loewner_equals_cahn hK hμ1 hμ2,
   Proofs.Theorem5.theorem5_part2_cubic_bracket H hK hμ1 hμ2 hη N c⟩

/-- Theorem 5 (3), affine-subtracted upper bound from a supplied Khachaturyan constant `Bmax`.
Given `D`, `E`, uniformly coercive homogeneous `C`, symmetric `ε₀`, `Kh : KhachaturyanFourierInput D E C ε₀ Bmax`,
affine `(a₀, g, x₀)`, and `c ∈ L²(D.Ω)`, we have `Efree[c; Ω, C, ε₀] ≤ Bmax * ∫_Ω (c - c_aff)²`. -/
theorem theorem5_part3_khachaturyan {D : BoundedDomain} (E : ElasticSobolevSetup D)
    {C : ElastTensor} {c₀ C₀ Bmax : ℝ}
    (hC : UniformlyCoerciveOn D.Ω (fun _ => C) c₀ C₀)
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    (Kh : KhachaturyanFourierInput D E C ε₀ Bmax)
    (a₀ : ℝ) (g x₀ : Vec3)
    {c : Vec3 → ℝ} (hc : MemLp c 2 (volume.restrict D.Ω)) :
    Efree D.Ω E.strainSet (fun _ => C) ε₀ c ≤
      Bmax * ∫ x in D.Ω, (c x - cAff a₀ g x₀ x) ^ 2 :=
  Proofs.Theorem5.theorem5_part3_khachaturyan_upper_bound E hC hε₀ Kh a₀ g x₀ hc

/-- Theorem 5 (3), Castigliano Beltrami lower bound for general 21-constant crystals and non-dilatational misfit.
Given `D`, `E`, `H`, uniformly coercive measurable `C` with a.e. isotropic minorant `elastIso Ym νm ≤ C x`
(`Ym > 0`, `-1 < νm < 1/2`), symmetric `ε₀`, and any `c : L2Dom D.Ω`: for its orthogonal splitting
`c = c_harm + c_bulk` with `c_bulk ≠ 0`, proves the unique Beltrami potential `ψ : H.H02` (`H.laplL2 ψ = c_bulk`)
and the Castigliano Beltrami lower bound (all pairing and integrability conditions proved in Lean),
plus pointwise `devPart ε₀ : (a • I) = 0`. -/
theorem theorem5_part3_castigliano {D : BoundedDomain} {E : ElasticSobolevSetup D}
    (H : H02BeltramiSetup D E)
    {C : Vec3 → ElastTensor} {c₀ C₀ Ym νm : ℝ}
    (hC : UniformlyCoerciveOn D.Ω C c₀ C₀)
    (hYm : 0 < Ym) (hνlo : -1 < νm) (hνhi : νm < 1 / 2)
    (hminor : ∀ᵐ x ∂(volume.restrict D.Ω), LoewnerLe (elastIso Ym νm) (C x))
    {ε₀ : Mat3} (hε₀ : ε₀.IsSymm)
    (c : L2Dom D.Ω) :
    (∀ c_harm c_bulk : L2Dom D.Ω,
      c_harm ∈ harmonicBergman H → c_bulk ∈ (harmonicBergman H)ᗮ →
      c = c_harm + c_bulk → c_bulk ≠ 0 →
      ∃! ψ : H.H02, H.laplL2 ψ = c_bulk ∧
        let normSq := ‖c_bulk‖ ^ 2
        let devTerm := ∫ x in D.Ω, (c : Vec3 → ℝ) x * frobInner (devPart ε₀) (H.hess ψ x)
        (Ym / (1 - νm)) * (volPart ε₀ * normSq - (1 / 2 : ℝ) * devTerm) ^ 2 / normSq ≤
          Efree D.Ω E.strainSet C ε₀ (c : Vec3 → ℝ)) ∧
    (∀ a : ℝ, frobInner (devPart ε₀) (a • (1 : Mat3)) = 0) :=
  ⟨Proofs.Theorem5.theorem5_part3_castigliano_beltrami_lb H hC hYm hνlo hνhi hminor hε₀ c,
   Proofs.Theorem5.devPart_inner_scalar_identity ε₀⟩

/-! ## Theorem 6: Stability of the Uniform State Below the Threshold (`thm:dynamics`) -/

/-- Theorem 6 (1), scalar `C²` Taylor convexity lower bound, global `γ`-strong convexity floors, and
conditional zero-norm conclusions.
Given `0 ≤ α < Λ₁`, `normSq ≥ 0`, Rayleigh bound `Λ₁ * normSq ≤ Q`, and `½(Q - α * normSq) ≤ ΔF`:
proves `ΔF ≥ (γ/2) normSq`, `ΔF ≥ ½(1 - α/Λ₁) Q`, `ΔF ≤ 0 → normSq = 0`, and
`0 ≤ dF_pair → dF_pair + γ/2 * normSq ≤ -ΔF → normSq = 0`; plus the scalar `C²` Taylor lower bound
for any `f` with `f'' ≥ -α` on `[cmin, cmax]`. -/
theorem theorem6_part1
    {ΔF Q normSq α Λ₁ : ℝ}
    (hΛ : 0 < Λ₁) (hα0 : 0 ≤ α) (hαlt : α < Λ₁)
    (hnorm_nn : 0 ≤ normSq)
    (hray : Λ₁ * normSq ≤ Q)
    (hF : (1 / 2 : ℝ) * (Q - α * normSq) ≤ ΔF) :
    (let γ := Λ₁ - α
     (γ / 2 * normSq ≤ ΔF) ∧
     ((1 / 2 : ℝ) * (1 - α / Λ₁) * Q ≤ ΔF) ∧
     (ΔF ≤ 0 → normSq = 0) ∧
     (∀ dF_pair : ℝ, 0 ≤ dF_pair → dF_pair + γ / 2 * normSq ≤ -ΔF → normSq = 0)) ∧
    (∀ (f f' f'' : ℝ → ℝ) (cmin cmax : ℝ),
      (∀ s ∈ Set.Icc cmin cmax, HasDerivAt f (f' s) s) →
      (∀ s ∈ Set.Icc cmin cmax, HasDerivAt f' (f'' s) s) →
      (∀ s ∈ Set.Icc cmin cmax, -α ≤ f'' s) →
      ∀ x y : ℝ, x ∈ Set.Icc cmin cmax → y ∈ Set.Icc cmin cmax →
        -(α / 2) * (y - x) ^ 2 ≤ f y - f x - f' x * (y - x)) :=
  ⟨Proofs.Theorem6.theorem6_part1_strong_convexity_and_uniqueness hΛ hα0 hαlt hnorm_nn hray hF,
   fun _ _ _ _ _ hf hf' hsec _ _ hx hy =>
     Proofs.Theorem6.scalar_taylor_lower_bound hf hf' hsec hx hy⟩

/-- Theorem 6 (2), scalar exponential decay estimate from assumed floor, dissipation, PL, Poincaré,
weighted FTC, and interval integrability.
Given `D`, `NP : NeumannPoincareInput D`, `M0 > 0`, `γ > 0`, `t ≥ 0`, `∀ s, 0 ≤ normSq s`,
`γ/2 * normSq s ≤ y s`, a.e. dissipation with `NP.isH1` witness `(μ, gradμ)` satisfying
`y'(s) ≤ -M0 ∫ |∇μ|²` and PL bound `y(s) ≤ (1/(2γ)) ∫ (μ - μ̄)²`, weighted FTC identity on `[0, t]`,
and interval integrability of the weighted FTC integrand:
proves both `y t ≤ y 0 * exp(-2 M0 NP.mu1N γ t)` and `normSq t ≤ (2/γ) y 0 * exp(-2 M0 NP.mu1N γ t)`,
plus scalar PL (`ΔF ≤ gNorm² / (2γ)`) assuming `ip ≤ gNorm * cNorm` and `ΔF ≤ ip - γ/2 * cNorm²`. -/
theorem theorem6_part2
    {D : BoundedDomain} (NP : NeumannPoincareInput D)
    {y y' normSq : ℝ → ℝ} {M0 γ t : ℝ}
    (hM0 : 0 < M0) (hγ : 0 < γ) (ht : 0 ≤ t)
    (hnorm_nn : ∀ s, 0 ≤ normSq s)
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
    (y t ≤ y 0 * Real.exp (-(2 * M0 * NP.mu1N * γ * t)) ∧
     normSq t ≤ (2 / γ) * y 0 * Real.exp (-(2 * M0 * NP.mu1N * γ * t))) ∧
    (∀ ΔF ip gNorm cNorm : ℝ, ip ≤ gNorm * cNorm → ΔF ≤ ip - γ / 2 * cNorm ^ 2 →
      ΔF ≤ gNorm ^ 2 / (2 * γ)) :=
  ⟨Proofs.Theorem6.theorem6_part2_exponential_attractor_with_poincare NP hM0 hγ ht hnorm_nn hfloor
     hdiss_ae hftc hint,
   fun _ _ _ _ hcs hconv => Proofs.Theorem6.pl_inequality hγ hcs hconv⟩

/-- Theorem 6 (3), crossover cubic root `s_*`, dilute fraction `c_*`, area sign equivalence, and scalar crossover test.
Unconditionally proves: `5 s³ + 15 s² + 3 s - 15 = 0` has a unique root `s_*` on `(-1, 1)`, which satisfies
`0.81191 < s_* < 0.81192` and `0.024867 < capCbar s_* < 0.024870`; for every `s < 1`,
`(1 - s²)³ ≤ 64 capCbar(s)² ↔ crossoverPoly s ≤ 0` and its strict counterpart; and for `R, γint, ΔA, Δe > 0`,
`0 < γint ΔA / Δe` and `γint ΔA R² - Δe R³ < 0 ↔ γint ΔA / Δe < R`. -/
theorem theorem6_part3 :
    ((∃! sStar : ℝ, sStar ∈ Set.Ioo (-1 : ℝ) 1 ∧ crossoverPoly sStar = 0) ∧
      (∀ sStar : ℝ, sStar ∈ Set.Ioo (-1 : ℝ) 1 → crossoverPoly sStar = 0 →
        0.81191 < sStar ∧ sStar < 0.81192 ∧
        0.024867 < capCbar sStar ∧ capCbar sStar < 0.024870)) ∧
    (∀ s : ℝ, s < 1 →
      ((1 - s ^ 2) ^ 3 ≤ 64 * (capCbar s) ^ 2 ↔ crossoverPoly s ≤ 0) ∧
      (64 * (capCbar s) ^ 2 < (1 - s ^ 2) ^ 3 ↔ 0 < crossoverPoly s) ∧
      (∀ R γint ΔA Δe : ℝ, 0 < R → 0 < γint → 0 < ΔA → 0 < Δe →
        0 < γint * ΔA / Δe ∧ (γint * ΔA * R ^ 2 - Δe * R ^ 3 < 0 ↔ γint * ΔA / Δe < R))) :=
  ⟨Proofs.Theorem6.existsUnique_crossover_root,
   fun _ hs => Proofs.Theorem6.cap_vs_coreshell_area_and_crossover hs⟩

end CoherentPhaseLaw

end
