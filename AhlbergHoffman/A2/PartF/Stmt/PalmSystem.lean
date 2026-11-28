/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants

/-!
# Statements of `Obligations/PalmSystem.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/PalmSystem.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement: `Sbi^heavy(0; θ_x ω) = Sbi^heavy(x; ω)`, and almost surely `ω ∈ A_{H₀}(x)` iff
`θ_x ω ∈ A_{H₀}(0)`, and `S_{H₀}(x, ρ; ω) = x + S_{H₀}(0, ρ; θ_x ω)`. -/
abbrev Stmt.F500 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ : ℝ},
    (∀ (ω : Config) (x : Vertex),
      heavyBigeoSlopes μ J t₀ (latticeShift x ω) 0 = heavyBigeoSlopes μ J t₀ ω x) ∧
    ∀ᵐ ω ∂P, ∀ (H₀ : ℝ) (x : Vertex),
      (ω ∈ heavyEventA μ C J t₀ H₀ x ↔ latticeShift x ω ∈ heavyEventA μ C J t₀ H₀ 0) ∧
      ∀ ρ : Slope, horizontalSet μ C J t₀ H₀ x ρ ω =
        (fun y : Vertex => y + x) '' horizontalSet μ C J t₀ H₀ 0 ρ (latticeShift x ω)

/-- Statement: there is `H₀ ≥ 1` with `P(A_{H₀}(0)) > 0`. -/
abbrev Stmt.F501 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ),
    ∃ H₀ : ℕ, 1 ≤ H₀ ∧ 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0)

/-- Statement: almost surely the one-sided rays `G_{ρ±}`, `G_{(-ρ)±}` and cocycles `B_{ρ±}`, `B_{(-ρ)±}`
are covariant under the lattice shifts. -/
abbrev Stmt.F502 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ y z : Vertex,
      O.Gp ρ (latticeShift x ω) z = (fun n : ℕ => O.Gp ρ ω (z + x) n - x) ∧
      O.Gm ρ (latticeShift x ω) z = (fun n : ℕ => O.Gm ρ ω (z + x) n - x) ∧
      O.Gnp ρ (latticeShift x ω) z = (fun n : ℕ => O.Gnp ρ ω (z + x) n - x) ∧
      O.Gnm ρ (latticeShift x ω) z = (fun n : ℕ => O.Gnm ρ ω (z + x) n - x) ∧
      O.Bp ρ (latticeShift x ω) y z = O.Bp ρ ω (y + x) (z + x) ∧
      O.Bm ρ (latticeShift x ω) y z = O.Bm ρ ω (y + x) (z + x) ∧
      O.Bnp ρ (latticeShift x ω) y z = O.Bnp ρ ω (y + x) (z + x) ∧
      O.Bnm ρ (latticeShift x ω) y z = O.Bnm ρ ω (y + x) (z + x)

/-- Statement: on a Borel full event `Ω₂`, the Palm space `𝒳` is a Borel subset of
`Config × Slope`. -/
abbrev Stmt.F503 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₂) ∧
      MeasurableSet {z : Config × Slope | z.1 ∈ Ω₂ ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ)}

/-- Statement: for a measurable `F ⊆ Config × Slope`, the function
`ω ↦ 1_{A_{H₀}(0)}(ω) #{ρ ∈ Sbi^heavy(0; ω) : (ω, ρ) ∈ F}` is almost everywhere measurable. -/
abbrev Stmt.F504 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀) {F : Set (Config × Slope)}
    (_ : MeasurableSet F),
    AEMeasurable (fun ω => ∑' ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0),
      F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope)) *
        (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) ω) P

/-- Statement: for `H₀ ≥ 1` a Palm measure `Q₀` exists (`IsPalmMeasure`). -/
abbrev Stmt.F505 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀),
    ∃ Q₀ : Measure (Config × Slope), IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀

/-- Statement: the Palm measure `Q₀` is finite and carried by `𝒳`, `Q₀(𝒳) ≥ P(A_{H₀}(0)) > 0`, and
its environment marginal is absolutely continuous with respect to `P`. -/
abbrev Stmt.F506 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0)) {Q₀ : Measure (Config × Slope)}
    (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    IsFiniteMeasure Q₀ ∧ Q₀ (palmSpace μ C J t₀ (H₀ : ℝ))ᶜ = 0 ∧
      P (heavyEventA μ C J t₀ (H₀ : ℝ) 0) ≤ Q₀ (palmSpace μ C J t₀ (H₀ : ℝ)) ∧
      0 < Q₀ (palmSpace μ C J t₀ (H₀ : ℝ)) ∧
      Q₀ (palmSpace μ C J t₀ (H₀ : ℝ)) ≤
        ∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
          ∫⁻ ω, heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω ∂P ∧
      (∑' e₀ : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
          ∫⁻ ω, heavyEdgeCount μ C J t₀ (H₀ : ℝ) e₀ ω ∂P) < ⊤ ∧
      Measure.map Prod.fst Q₀ ≪ P

/-- Statement: for `H₀ ≥ 1` site data `X` exist (`IsSiteData`): `X ω ρ m = x_m(ω, ρ)` wherever the
sites are defined. -/
abbrev Stmt.F507 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀),
    ∃ X : Config → Slope → ℤ → Vertex, IsSiteData μ C J t₀ (H₀ : ℝ) X

/-- Statement: almost surely, for `(ω, ρ) ∈ 𝒳`, the sites `x_m(ω, ρ)` enumerate `S(ρ; ω)` in order,
with `x₀ = 0`. -/
abbrev Stmt.F508 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
      IsSiteEnumeration μ C J t₀ (H₀ : ℝ) ω ρ (X ω ρ)

/-- Statement: almost surely `T` maps `𝒳` into `𝒳`, and the sites are covariant:
`x_k(θ_{x_m} ω, ρ) = x_{m+k}(ω, ρ) - x_m(ω, ρ)`. -/
abbrev Stmt.F509 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) → ∀ m : ℤ,
      (latticeShift (X ω ρ m) ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧
        ∀ k : ℤ, X (latticeShift (X ω ρ m) ω) ρ k = X ω ρ (m + k) - X ω ρ m

/-- Statement: for site data `X`, an inverse `R = T⁻¹` of the shift `T = siteShift X` exists
(`IsPalmInverse`). -/
abbrev Stmt.F510 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X),
    ∃ R : Config × Slope → Config × Slope, IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R

/-- Statement: almost surely `T^m(ω, ρ) = (θ_{x_m(ω, ρ)} ω, ρ)` for all `m ∈ ℤ`. -/
abbrev Stmt.F511 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) → ∀ m : ℤ,
      zIter (siteShift X) R m (ω, ρ) = (latticeShift (X ω ρ m) ω, ρ)

/-- Statement: when `P(A_{H₀}(0)) > 0`, the shift `T = siteShift X` and its inverse `R` are
`Q₀`-almost everywhere measurable. -/
abbrev Stmt.F512 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    AEMeasurable (siteShift X) Q₀ ∧ AEMeasurable R Q₀

/-- Statement: `T` and `T⁻¹` preserve `Q₀`. -/
abbrev Stmt.F513 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ}
    (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    Measure.map (siteShift X) Q₀ = Q₀ ∧ Measure.map R Q₀ = Q₀

/-- Statement: almost surely `(ω, ρ) ∈ 𝒳_int^+` iff some finite path `P` from `0`, other than the
prefixes of `G_{ρ±}(0)`, has `Qbi_{0,(q₁,q₂)_J,P}(ω) ≠ ∅` for every rational bin `(q₁, q₂)_J` around `ρ`;
likewise for `𝒳_int^-`. -/
abbrev Stmt.F514 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) →
      (((ω, ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O ↔
        ∃ (m : ℕ) (Pq : List Vertex), 1 ≤ m ∧ Pq.length = m ∧ IsSimplePathFrom 0 Pq ∧
          Pq ≠ PartD.pathPrefix (O.Gp ρ ω 0) m ∧ Pq ≠ PartD.pathPrefix (O.Gm ρ ω 0) m ∧
          ∀ q₁ q₂ : Slope, q₁ ∈ Q ∩ J.arc μ → q₂ ∈ Q ∩ J.arc μ →
            Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ →
              (Qbi ω 0 (J.openBin μ q₁ q₂) Pq).Nonempty) ∧
      ((ω, ρ) ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O ↔
        ∃ (m : ℕ) (Pq : List Vertex), 1 ≤ m ∧ Pq.length = m ∧ IsSimplePathFrom 0 Pq ∧
          Pq ≠ PartD.pathPrefix (O.Gnp ρ ω 0) m ∧ Pq ≠ PartD.pathPrefix (O.Gnm ρ ω 0) m ∧
          ∀ q₁ q₂ : Slope, q₁ ∈ Q ∩ J.arc μ → q₂ ∈ Q ∩ J.arc μ →
            Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ →
              ∃ q ∈ Qbi₀ ω 0 (J.openBin μ q₁ q₂),
                PartD.pathPrefix (fun n : ℕ => q (-(n : ℤ))) m = Pq))

/-- Statement: on a Borel full event, `𝒳_int^+` and `𝒳_int^-` are Borel. -/
abbrev Stmt.F515 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀),
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₂) ∧
      MeasurableSet {z : Config × Slope | z.1 ∈ Ω₂ ∧ z ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O} ∧
      MeasurableSet {z : Config × Slope | z.1 ∈ Ω₂ ∧ z ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O}

end AhlbergHoffman.A2.PartF
