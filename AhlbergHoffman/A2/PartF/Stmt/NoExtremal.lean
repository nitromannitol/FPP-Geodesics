/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants

/-!
# Statements of `Obligations/NoExtremal.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/NoExtremal.lean`,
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

/-- Statement of `ae_palmExt_bigeodesics_mem_oneSided` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F516 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m : ℤ,
      ∀ q ∈ Qbi₀ ω (X ω ρ m) (J.int μ), BusemannLinearTo ω (fun n : ℕ => q n) ρ →
        ((fun n : ℕ => q n) = O.Gp ρ ω (X ω ρ m) ∨ (fun n : ℕ => q n) = O.Gm ρ ω (X ω ρ m)) ∧
        ((fun n : ℕ => q (-(n : ℤ))) = O.Gnp ρ ω (X ω ρ m) ∨
          (fun n : ℕ => q (-(n : ℤ))) = O.Gnm ρ ω (X ω ρ m))

/-- Statement of `measure_palmExt_compl_eq_zero` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F517 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (_ : Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪ palmIntMinus μ C J t₀ (H₀ : ℝ) O) = 0),
    Q₀ (palmExt μ C J t₀ (H₀ : ℝ) O X R)ᶜ = 0

/-- Statement of `exists_palmBigeoSelection` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F518 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R),
    ∃ q₀ : Config × Slope → ℤ → Vertex, IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀

/-- Statement of `ae_palmBigeo_mem_Qbi_exists_sign` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F519 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m : ℤ,
      palmBigeo X R q₀ m (ω, ρ) ∈ Qbi₀ ω (X ω ρ m) (J.int μ) ∧
      BusemannLinearTo ω (fun n : ℕ => palmBigeo X R q₀ m (ω, ρ) n) ρ ∧
      (∃ σ : Bool, IsSignPlus O X R q₀ m σ (ω, ρ)) ∧ ∃ σ : Bool, IsSignMinus O X R q₀ m σ (ω, ρ)

/-- Statement of `ae_palmBigeo_start_not_mem_range` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F520 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m n : ℤ, m ≠ n →
      palmBigeo X R q₀ n (ω, ρ) 0 ∉ Set.range (palmBigeo X R q₀ m (ω, ρ))

/-- Statement of `ae_not_coalesce_palmBigeo_both_ends` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F521 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m n : ℤ, m ≠ n →
      ¬ (Coalesce (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) k) (fun k : ℕ => palmBigeo X R q₀ n (ω, ρ) k) ∧
        Coalesce (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) (-(k : ℤ)))
          (fun k : ℕ => palmBigeo X R q₀ n (ω, ρ) (-(k : ℤ))))

/-- Statement of `ae_exists_endSet_encard_two` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F522 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R →
      ∃ σ : Bool, 2 ≤ (endSetPlus O X R q₀ σ (ω, ρ)).encard ∨
        2 ≤ (endSetMinus O X R q₀ σ (ω, ρ)).encard

/-- Statement of `exists_rotated_canon_oneSided` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F559 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω)),
    ∃ (C' : Canon) (O' : OneSided),
      (∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n)) ∧
      (∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y)) ∧
      IsCanon P C' ∧ IsOneSided P μ Q J C' O'

/-- Statement of `ae_palmSpace_intPlusMinus_rotated` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F560 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y)),
    (∀ (ω : Config) (z : Vertex), coneHeight C' J ω z = coneHeight C J (ι ω) (-z)) ∧
    ∀ᵐ ω ∂P,
      (∀ x : Vertex, heavyBigeoSlopes μ J t₀ ω x = heavyBigeoSlopes μ J t₀ (ι ω) (-x)) ∧
      (∀ x : Vertex, ω ∈ heavyEventA μ C' J t₀ (H₀ : ℝ) x ↔
        ι ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) (-x)) ∧
      (∀ ρ : Slope, horizontalSet μ C' J t₀ (H₀ : ℝ) 0 ρ ω =
        (fun y : Vertex => -y) '' horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ (ι ω)) ∧
      ∀ ρ : Slope,
        ((ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) ↔ (ι ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ)) ∧
        ((ω, ρ) ∈ palmIntPlus μ C' J t₀ (H₀ : ℝ) O' ↔ (ι ω, ρ) ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
        ((ω, ρ) ∈ palmIntMinus μ C' J t₀ (H₀ : ℝ) O' ↔ (ι ω, ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O)

/-- Statement of `exists_rotated_sites_inverse` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F561 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)),
    ∃ (X' : Config → Slope → ℤ → Vertex) (R' : Config × Slope → Config × Slope),
      IsSiteData μ C' J t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R' ∧
      (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
        ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m))) ∧
      ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ)

/-- Statement of `isPalmMeasure_map_rotated` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F562 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
 (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0)) {Q₀ : Measure (Config × Slope)}
    (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)),
    IsPalmMeasure P μ C' J t₀ (H₀ : ℝ) (Measure.map (fun z : Config × Slope => (ι z.1, z.2)) Q₀) ∧
      0 < P (heavyEventA μ C' J t₀ (H₀ : ℝ) 0)

/-- Statement of `palmExt_selection_rotated` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F563 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y))
    {X' : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C' J t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R')
    (_ : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m)))
    (_ : ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ)),
    (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ↔
      (ι ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R) ∧
    IsPalmBigeoSelection P μ C' J t₀ (H₀ : ℝ) O' X' R' (fun z n => -(q₀ (ι z.1, z.2) (-n)))

/-- Statement of `ae_encard_endSet_rotated` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F564 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y))
    {X' : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C' J t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R')
    (_ : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m)))
    (_ : ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (_ : q₀' = fun z n => -(q₀ (ι z.1, z.2) (-n))),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' → ∀ σ : Bool,
      (endSetPlus O' X' R' q₀' σ (ω, ρ)).encard = (endSetMinus O X R q₀ σ (ι ω, ρ)).encard ∧
      (endSetMinus O' X' R' q₀' σ (ω, ρ)).encard = (endSetPlus O X R q₀ σ (ι ω, ρ)).encard

/-- Statement of `measure_identities_rotated` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F565 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
 (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (ι : Config → Config) (_ : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y))
    {X' : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C' J t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R')
    (_ : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m)))
    (_ : ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (_ : q₀' = fun z n => -(q₀ (ι z.1, z.2) (-n)))
    {Q₀' : Measure (Config × Slope)}
    (_ : Q₀' = Measure.map (fun z : Config × Slope => (ι z.1, z.2)) Q₀),
    Q₀' (palmIntPlus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
    Q₀' (palmIntMinus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ σ z).encard}) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ σ z).encard})

/-- Statement of `exists_rotated_palmData` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F523 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∃ (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
      (q₀' : Config × Slope → ℤ → Vertex),
      IsCanon P C' ∧ IsOneSided P μ Q J C' O' ∧ 0 < P (heavyEventA μ C' J t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J t₀ (H₀ : ℝ) Q₀' ∧
      IsPalmBigeoSelection P μ C' J t₀ (H₀ : ℝ) O' X' R' q₀' ∧
      Q₀' (palmIntPlus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
      Q₀' (palmIntMinus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ σ z).encard}) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ σ z).encard})

/-- Statement of `palmSpace_intPlusMinus_reflected` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F566 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y)),
    ∀ (ω : Config) (ρ : Slope),
      ((ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) ↔ (Hc ω, Hs ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ)) ∧
      ((ω, ρ) ∈ palmIntPlus μ C' J' t₀ (H₀ : ℝ) O' ↔
        (Hc ω, Hs ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
      ((ω, ρ) ∈ palmIntMinus μ C' J' t₀ (H₀ : ℝ) O' ↔
        (Hc ω, Hs ρ) ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O)

/-- Statement of `exists_reflected_sites_inverse` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F567 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)),
    ∃ (X' : Config → Slope → ℤ → Vertex) (R' : Config × Slope → Config × Slope),
      IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
      (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
        ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m))) ∧
      ∀ (ω : Config) (ρ : Slope),
        R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ)

/-- Statement of `isPalmMeasure_map_reflected` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F568 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
 (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0)) {Q₀ : Measure (Config × Slope)}
    (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)),
    IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ)
        (Measure.map (fun z : Config × Slope => (Hc z.1, Hs z.2)) Q₀) ∧
      0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0)

/-- Statement of `palmExt_selection_reflected` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F569 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    {X' : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C' J' t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R')
    (_ : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m)))
    (_ : ∀ (ω : Config) (ρ : Slope),
      R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ)),
    (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ↔
      (Hc ω, Hs ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R) ∧
    IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' (fun z n => Hv (q₀ (Hc z.1, Hs z.2) n))

/-- Statement of `ae_encard_endSet_reflected` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F570 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    {X' : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C' J' t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R')
    (_ : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m)))
    (_ : ∀ (ω : Config) (ρ : Slope),
      R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (_ : q₀' = fun z n => Hv (q₀ (Hc z.1, Hs z.2) n)),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' → ∀ σ : Bool,
      (endSetPlus O' X' R' q₀' σ (ω, ρ)).encard = (endSetPlus O X R q₀ (!σ) (Hc ω, Hs ρ)).encard ∧
      (endSetMinus O' X' R' q₀' σ (ω, ρ)).encard = (endSetMinus O X R q₀ (!σ) (Hc ω, Hs ρ)).encard

/-- Statement of `measure_identities_reflected` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F571 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (_ : 1 ≤ H₀)
 (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (Hv : Vertex → Vertex) (_ : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (_ : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (_ : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (_ : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (_ : J'.ρl = Hs J.ρr) (_ : J'.ρr = Hs J.ρl)
    (C' : Canon) (_ : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (_ : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (_ : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (_ : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (_ : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    {X' : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C' J' t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R')
    (_ : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m)))
    (_ : ∀ (ω : Config) (ρ : Slope),
      R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (_ : q₀' = fun z n => Hv (q₀ (Hc z.1, Hs z.2) n))
    {Q₀' : Measure (Config × Slope)}
    (_ : Q₀' = Measure.map (fun z : Config × Slope => (Hc z.1, Hs z.2)) Q₀),
    Q₀' (palmIntPlus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
    Q₀' (palmIntMinus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ (!σ) z).encard}) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ (!σ) z).encard})

/-- Statement of `exists_reflected_palmData` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F524 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∃ (J' : Chart) (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
      (q₀' : Config × Slope → ℤ → Vertex),
      IsChart P μ Q J' ∧ IsCanon P C' ∧ IsOneSided P μ Q J' C' O' ∧
      0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ) Q₀' ∧
      IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀' ∧
      Q₀' (palmIntPlus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
      Q₀' (palmIntMinus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ (!σ) z).encard}) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ (!σ) z).encard})

/-- Statement of `exists_data_palmExtTwoEnds_pos` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F525 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (τ σ : Bool)
    (_ : 0 < Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧
      2 ≤ (if τ then endSetPlus O X R q₀ σ z else endSetMinus O X R q₀ σ z).encard}),
    ∃ (J' : Chart) (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
      (q₀' : Config × Slope → ℤ → Vertex),
      IsChart P μ Q J' ∧ IsCanon P C' ∧ IsOneSided P μ Q J' C' O' ∧
      0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ) Q₀' ∧
      IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀' ∧
      0 < Q₀' (palmExtTwoEnds μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀')

/-- Statement of `ae_exists_sites_bin_prefix` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F526 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExtTwoEnds μ C J t₀ (H₀ : ℝ) O X R q₀ →
      ∃ (m₁ m₂ : ℤ) (α₀ β₀ : Slope) (Pstar : List Vertex),
        IsSignPlus O X R q₀ m₁ true (ω, ρ) ∧ IsSignPlus O X R q₀ m₂ true (ω, ρ) ∧
        cutLT C J ω (X ω ρ m₂) (O.Gp ρ ω (X ω ρ m₂)) (O.Gp ρ ω (X ω ρ m₁)) ∧
        IsRationalBin μ Q J α₀ β₀ ∧ bigeoSlopes ω (X ω ρ m₂) ∩ J.openBin μ α₀ β₀ = {ρ} ∧
        IsSimplePathFrom (X ω ρ m₂) Pstar ∧ 1 ≤ Pstar.length ∧
        Pstar = PartD.pathPrefix (O.Gp ρ ω (X ω ρ m₂)) Pstar.length ∧
        (O.Gp ρ ω (X ω ρ m₂) ≠ O.Gm ρ ω (X ω ρ m₂) →
          Pstar ≠ PartD.pathPrefix (O.Gm ρ ω (X ω ρ m₂)) Pstar.length) ∧
        (∀ G : grid.Walk (X ω ρ m₂) (X ω ρ m₁), G.IsPath → IsGeodesic ω G →
          ∃ i : ℕ, O.Gp ρ ω (X ω ρ m₂) i ∈ G.support ∧
            (∀ j : ℕ, i < j → O.Gp ρ ω (X ω ρ m₂) j ∉ G.support) ∧ i + 1 < Pstar.length) ∧
        palmBigeo X R q₀ m₂ (ω, ρ) ∈ Qbi ω (X ω ρ m₂) (J.openBin μ α₀ β₀) Pstar ∧
        ∀ q ∈ Qbi ω (X ω ρ m₂) (J.openBin μ α₀ β₀) Pstar,
          (fun n : ℕ => q n) = O.Gp ρ ω (X ω ρ m₂)

/-- Statement of `detourMax_mem_Icc_of_nonCoalescing` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F527 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ (α₀ β₀ : Slope) (Pstar : List Vertex), IsRationalBin μ Q J α₀ β₀ →
          IsSimplePathFrom x₂ Pstar → (Qbi ω x₂ (J.openBin μ α₀ β₀) Pstar).Nonempty →
          (∀ q ∈ Qbi ω x₂ (J.openBin μ α₀ β₀) Pstar, (fun n : ℕ => q n) = O.Gp ρ ω x₂) →
          (∀ G : grid.Walk x₂ x₁, G.IsPath → IsGeodesic ω G →
            ∃ i : ℕ, O.Gp ρ ω x₂ i ∈ G.support ∧ (∀ j : ℕ, i < j → O.Gp ρ ω x₂ j ∉ G.support) ∧
              i + 1 < Pstar.length) →
            0 ≤ detourMax ω x₂ (J.openBin μ α₀ β₀) Pstar ∧
              detourMax ω x₂ (J.openBin μ α₀ β₀) Pstar ≤ ((4 * (passageTime ω x₁ x₂ : ℝ) : ℝ) : EReal)

/-- Statement of `measure_palmExtTwoEnds_eq_zero` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F528 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (_ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀),
    Q₀ (palmExtTwoEnds μ C J t₀ (H₀ : ℝ) O X R q₀) = 0

/-- Statement of `exists_pos_palmIntPlus_or_palmIntMinus` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F529 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀),
    0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∨ 0 < Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O)

/-- Statement of `ae_zIter_mem_palmExt` (`Obligations/NoExtremal.lean`). -/
abbrev Stmt.F558 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (_ : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (_ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R),
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m : ℤ,
      (latticeShift (X ω ρ m) ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R

end AhlbergHoffman.A2.PartF
