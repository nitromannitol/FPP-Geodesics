/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs

/-!
# Statements of `Obligations/AnchoredExcess.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/AnchoredExcess.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Statement of `labelRays_eq_endInterval` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F617 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex,
      labelRays ω x ρ = endInterval C J O ω x ρ

/-- Statement of `tendsto_canonExcess_defect` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F618 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ : Ray) (hγ : γ ∈ labelRays ω x ρ),
      0 ≤ canonExcessPlus O ω x ρ γ hγ.1 ∧
      Tendsto (fun m : ℕ => (((O.Bp ρ ω x (O.Gp ρ ω x m) -
        PartE.rayBusemann ω γ x (O.Gp ρ ω x m) hγ.1 : ℝ)) : EReal)) atTop
        (𝓝 (canonExcessPlus O ω x ρ γ hγ.1)) ∧
      0 ≤ canonExcessMinus O ω x ρ γ hγ.1 ∧
      Tendsto (fun m : ℕ => (((O.Bm ρ ω x (O.Gm ρ ω x m) -
        PartE.rayBusemann ω γ x (O.Gm ρ ω x m) hγ.1 : ℝ)) : EReal)) atTop
        (𝓝 (canonExcessMinus O ω x ρ γ hγ.1))

/-- Statement of `cocycleDefect_le_canonExcessPlus` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F619 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ h : O.Gm ρ ω x ∈ rays ω x,
      (⨆ z ∈ Set.range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - O.Bm ρ ω x z : ℝ) : EReal)) ≤
        canonExcessPlus O ω x ρ (O.Gm ρ ω x) h

/-- Statement of `fourEnd_busemann_inequality` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F620 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' → γ ≠ γ' →
        γ ≠ O.Gp ρ ω x → ∀ z ∈ Set.range (O.Gp ρ ω x),
          min (O.Bp ρ ω x z - PartE.rayBusemann ω γ x z hγ.1) (O.Bp ρ ω x z - C.B J.rStar ω x z) ≤
            O.Bp ρ ω x z - PartE.rayBusemann ω γ' x z hγ'.1

/-- Statement of `fourEnd_busemann_inequality_minus` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F699 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope}
    (_ : IsSlopeNet (slopeSet P) Q) {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J)
    {O : OneSided} (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' → γ ≠ γ' →
        γ' ≠ O.Gm ρ ω x → ∀ z ∈ Set.range (O.Gm ρ ω x),
          min (O.Bm ρ ω x z - PartE.rayBusemann ω γ' x z hγ'.1) (O.Bm ρ ω x z - C.B J.rStar ω x z) ≤
            O.Bm ρ ω x z - PartE.rayBusemann ω γ x z hγ.1

/-- Statement of `tendsto_oneSided_sub_rStar` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F621 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex,
      Tendsto (fun m : ℕ => O.Bp ρ ω x (O.Gp ρ ω x m) - C.B J.rStar ω x (O.Gp ρ ω x m)) atTop atTop ∧
      Tendsto (fun m : ℕ => O.Bm ρ ω x (O.Gm ρ ω x m) - C.B J.rStar ω x (O.Gm ρ ω x m)) atTop atTop

/-- Statement of `canonExcessPlus_mono` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F622 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' →
        canonExcessPlus O ω x ρ γ hγ.1 ≤ canonExcessPlus O ω x ρ γ' hγ'.1

/-- Statement of `canonExcessMinus_anti` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F623 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O),
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' →
        canonExcessMinus O ω x ρ γ' hγ'.1 ≤ canonExcessMinus O ω x ρ γ hγ.1

/-- Statement of `monotone_and_divergent_at_extremes` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F624 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex,
      (∀ (γ γ' : Ray) (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' →
        canonExcessPlus O ω x ρ γ hγ.1 ≤ canonExcessPlus O ω x ρ γ' hγ'.1 ∧
          canonExcessMinus O ω x ρ γ' hγ'.1 ≤ canonExcessMinus O ω x ρ γ hγ.1) ∧
      ∀ P₁ : List Vertex, IsAdmissibleCyl C J O ω x ρ P₁ →
        (IsAnchoredLeft P μ J O Ms ω x ρ → ∀ γ, IsCutMax C J ω x (PartD.cyl ω x P₁) γ →
          ∀ h : γ ∈ rays ω x, canonExcessPlus O ω x ρ γ h = ⊤) ∧
        (IsAnchoredRight P μ J O Ms ω x ρ → ∀ γ, IsCutMin C J ω x (PartD.cyl ω x P₁) γ →
          ∀ h : γ ∈ rays ω x, canonExcessMinus O ω x ρ γ h = ⊤)

/-- Statement of `no_ray_between_of_finite_excess` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F625 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredLeft P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessPlus O ω x ρ h hh.1 ≠ ⊤ →
          ∀ w ∈ rays ω x, ¬ (cutLT C J ω x (O.Gp ρ ω x) w ∧ cutLT C J ω x w h)

/-- Statement of `exists_ray_above_of_finite_excess` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F626 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredLeft P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessPlus O ω x ρ h hh.1 ≠ ⊤ →
          ∀ m : ℕ, 1 ≤ m → ∃ w ∈ PartD.cyl ω x (PartD.pathPrefix h m) ∩ labelRays ω x ρ,
            cutLT C J ω x h w

/-- Statement of `single_exception_recovery_plus` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F627 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredLeft P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessPlus O ω x ρ h hh.1 ≠ ⊤ →
          (∀ w ∈ rays ω x, ¬ (cutLT C J ω x (O.Gp ρ ω x) w ∧ cutLT C J ω x w h)) ∧
          ∀ m : ℕ, 1 ≤ m → ∃ w ∈ PartD.cyl ω x (PartD.pathPrefix h m) ∩ labelRays ω x ρ,
            cutLT C J ω x h w

/-- Statement of `single_exception_recovery_minus` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F628 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredRight P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessMinus O ω x ρ h hh.1 ≠ ⊤ →
          (∀ w ∈ rays ω x, ¬ (cutLT C J ω x h w ∧ cutLT C J ω x w (O.Gm ρ ω x))) ∧
          ∀ m : ℕ, 1 ≤ m → ∃ w ∈ PartD.cyl ω x (PartD.pathPrefix h m) ∩ labelRays ω x ρ,
            cutLT C J ω x w h

/-- Statement of `boundary_divergence_left` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F629 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredLeft P μ J O Ms ω x ρ →
      O.Gp ρ ω x ≠ O.Gm ρ ω x → ∀ h : O.Gm ρ ω x ∈ rays ω x,
        canonExcessPlus O ω x ρ (O.Gm ρ ω x) h = ⊤

/-- Statement of `boundary_divergence_right` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F630 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredRight P μ J O Ms ω x ρ →
      O.Gp ρ ω x ≠ O.Gm ρ ω x → ∀ h : O.Gp ρ ω x ∈ rays ω x,
        canonExcessMinus O ω x ρ (O.Gp ρ ω x) h = ⊤

/-- Statement of `cylinder_supremum_divergence_left` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F631 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredLeft P μ J O Ms ω x ρ → ∀ P₁ : List Vertex,
      IsAdmissibleCyl C J O ω x ρ P₁ →
        (⨆ (γ : Ray) (h : γ ∈ PartD.cyl ω x P₁), canonExcessPlus O ω x ρ γ h.1) = ⊤

/-- Statement of `cylinder_supremum_divergence_right` (`Obligations/AnchoredExcess.lean`). -/
abbrev Stmt.F632 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (_ : 6 * μ.1 (toPlane (1, 0)) < A₀),
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredRight P μ J O Ms ω x ρ → ∀ P₁ : List Vertex,
      IsAdmissibleCyl C J O ω x ρ P₁ →
        (⨆ (γ : Ray) (h : γ ∈ PartD.cyl ω x P₁), canonExcessMinus O ω x ρ γ h.1) = ⊤

end AhlbergHoffman.A2.PartF
