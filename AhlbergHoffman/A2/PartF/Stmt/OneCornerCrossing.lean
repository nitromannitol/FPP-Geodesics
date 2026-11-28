/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.Dir

/-!
# Statements of `Obligations/OneCornerCrossing.lean` as propositions

Each `Stmt.Fnnn` below is the statement of the theorem `Fnnn` of `AhlbergHoffman/A2/PartF/Obligations/OneCornerCrossing.lean`,
written as a proposition (its binders become a `∀`), with the same imports and scope lines, so that it
elaborates to the theorem's type. A route theorem `Route.Fnnn : Stmt.Fa → … → Stmt.Fnnn` takes the statements of
the theorems it uses as hypotheses; `AhlbergHoffman/A2/PartF/Wired.lean` chains the routes and the theorems
are closed from it. Generated automatically; do not edit by hand.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- Statement: for a corner `p` with direction `u_p` and `r₁, r₂ ∈ D ∩ int(I_p)`,
`S_{r₁} = S_{r₂} = {u_p}`, and almost surely `Dir(G_{r₁}(x)) = Dir(G_{r₂}(x)) = {u_p}` for every `x`. -/
abbrev Stmt.F100 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C)
    {p u : Plane} (_ : IsCornerDir μ p u) {r₁ r₂ : Slope}
    (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p) (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p),
    contactArc μ r₁ = {u} ∧ contactArc μ r₂ = {u} ∧
      ∀ᵐ ω ∂P, ∀ x : Vertex, dir (C.G r₁ ω x) = {u} ∧ dir (C.G r₂ ω x) = {u}

/-- Statement: almost surely the Busemann cocycle `B_r` of a canonical family is additive, dominated
by `T`, tight along the rays of the family and covariant. -/
abbrev Stmt.F101 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r : Slope} (_ : r ∈ slopeSet P),
    ∀ᵐ ω ∂P, (∀ x y z : Vertex, C.B r ω x z = C.B r ω x y + C.B r ω y z) ∧
      (∀ x y : Vertex, |C.B r ω x y| ≤ (passageTime ω x y : ℝ)) ∧
      (∀ (x : Vertex) (k : ℕ), C.B r ω (C.G r ω x k) (C.G r ω x (k + 1)) =
        (passageTime ω (C.G r ω x k) (C.G r ω x (k + 1)) : ℝ)) ∧
      ∀ z x y : Vertex, C.B r (latticeShift z ω) x y = C.B r ω (x + z) (y + z)

/-- Statement: almost surely the level `A = (B_{r₂} - B_{r₁})(0, ·)` is nondecreasing along
`G_{r₂}(x)` and nonincreasing along `G_{r₁}(x)`. -/
abbrev Stmt.F102 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ x : Vertex,
      (∀ k : ℕ, level C r₁ r₂ ω (C.G r₂ ω x k) ≤ level C r₁ r₂ ω (C.G r₂ ω x (k + 1))) ∧
      (∀ k : ℕ, level C r₁ r₂ ω (C.G r₁ ω x (k + 1)) ≤ level C r₁ r₂ ω (C.G r₁ ω x k)) ∧
      (∀ s : ℝ, s < level C r₁ r₂ ω x → ∀ k : ℕ, s < level C r₁ r₂ ω (C.G r₂ ω x k)) ∧
      ∀ s : ℝ, level C r₁ r₂ ω x < s → ∀ k : ℕ, level C r₁ r₂ ω (C.G r₁ ω x k) < s

/-- Statement: the orbit of a crossing state consists of crossings of the same level in the same
environment, it is a `ℤ`-chain of `crossNext`, and two orbit states with the same crossed edge are equal. -/
abbrev Stmt.F139 : Prop :=
  ∀ (A : Config → Vertex → ℝ) {ξ : State} (_ : IsCrossing A ξ),
    (∀ n : ℤ, IsCrossing A (crossAt A ξ n) ∧ (crossAt A ξ n).ω = ξ.ω ∧ (crossAt A ξ n).s = ξ.s) ∧
      (∀ (n : ℤ) (k : ℕ), crossAt A ξ (n + k) = (crossNext A)^[k] (crossAt A ξ n)) ∧
      ∀ m n : ℤ, (xMinus A ξ m, xPlus A ξ m) = (xMinus A ξ n, xPlus A ξ n) →
        crossAt A ξ m = crossAt A ξ n

/-- Statement: a crossing state is not periodic under `crossNext` when simple lattice rays from the two
ends of its crossed edge stay above and below its level. -/
abbrev Stmt.F140 : Prop :=
  ∀ (A : Config → Vertex → ℝ) {ξ : State}
    (_ : IsCrossing A ξ) {gh gl : Ray} (_ : gh 0 = xMinus A ξ 0) (_ : gl 0 = xPlus A ξ 0)
    (_ : Planar.IsRay Planar.squareLattice gh) (_ : Planar.IsRay Planar.squareLattice gl)
    (_ : ∀ k : ℕ, ξ.s < A ξ.ω (gh k)) (_ : ∀ k : ℕ, A ξ.ω (gl k) < ξ.s) {d : ℕ} (_ : 0 < d),
    (crossNext A)^[d] ξ ≠ ξ

/-- Statement: almost surely the crossing sequence of every crossing state is injective: no level
curve is a loop. -/
abbrev Stmt.F103 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ →
      Function.Injective (crossAt (level C r₁ r₂) ξ) ∧
        ∀ m n : ℤ, (xMinus (level C r₁ r₂) ξ m, xPlus (level C r₁ r₂) ξ m) =
          (xMinus (level C r₁ r₂) ξ n, xPlus (level C r₁ r₂) ξ n) → m = n

/-- Statement: almost surely the crossed edges of every crossing orbit tend to infinity in both
directions. -/
abbrev Stmt.F104 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P)
    (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ →
      Tendsto (fun n : ℤ => ‖toPlane (xMinus (level C r₁ r₂) ξ n)‖) (cocompact ℤ) atTop ∧
        Tendsto (fun n : ℤ => ‖toPlane (xPlus (level C r₁ r₂) ξ n)‖) (cocompact ℤ) atTop

/-- Statement: the measure `M` on `Σ_cross` is finite, and its environment marginal has density at
most `4 W_{K₁}(ω)` with respect to `P`. -/
abbrev Stmt.F105 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    IsFiniteMeasure (crossMeasure (level C r₁ r₂) P) ∧
      (crossMeasure (level C r₁ r₂) P).map (fun ξ : State => ξ.ω) ≤
        P.withDensity (fun ω => ENNReal.ofReal (4 * PartE.boxWeight ω 1))

/-- Statement: `S⁻¹ ∘ S = S ∘ S⁻¹ = id` `M`-almost everywhere. -/
abbrev Stmt.F106 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P),
      crossBack (level C r₁ r₂) (crossStep (level C r₁ r₂) ξ) = ξ ∧
        crossStep (level C r₁ r₂) (crossBack (level C r₁ r₂) ξ) = ξ

/-- Statement: `S` and `S⁻¹` are `M`-almost everywhere measurable and preserve `M`. -/
abbrev Stmt.F107 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    (AEMeasurable (crossStep (level C r₁ r₂)) (crossMeasure (level C r₁ r₂) P) ∧
        (crossMeasure (level C r₁ r₂) P).map (crossStep (level C r₁ r₂)) =
          crossMeasure (level C r₁ r₂) P) ∧
      (AEMeasurable (crossBack (level C r₁ r₂)) (crossMeasure (level C r₁ r₂) P) ∧
        (crossMeasure (level C r₁ r₂) P).map (crossBack (level C r₁ r₂)) =
          crossMeasure (level C r₁ r₂) P)

/-- Statement: `M`-almost surely `S^j χ` has environment `θ_{z_j(χ)} ω` and crossing sequence
`x̃_n^∓(S^j χ) = x̃_{n+j}^∓(χ) - z_j(χ)`, and likewise for `S⁻¹`. -/
abbrev Stmt.F108 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    ∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P),
      (∀ j : ℕ, ((crossStep (level C r₁ r₂))^[j] ξ).ω = latticeShift (zPos (level C r₁ r₂) ξ j) ξ.ω ∧
        ∀ n : ℤ, zPos (level C r₁ r₂) ((crossStep (level C r₁ r₂))^[j] ξ) n =
            zPos (level C r₁ r₂) ξ (n + j) - zPos (level C r₁ r₂) ξ j ∧
          xMinus (level C r₁ r₂) ((crossStep (level C r₁ r₂))^[j] ξ) n =
            xMinus (level C r₁ r₂) ξ (n + j) - zPos (level C r₁ r₂) ξ j ∧
          xPlus (level C r₁ r₂) ((crossStep (level C r₁ r₂))^[j] ξ) n =
            xPlus (level C r₁ r₂) ξ (n + j) - zPos (level C r₁ r₂) ξ j) ∧
      (∀ j : ℕ, ((crossBack (level C r₁ r₂))^[j] ξ).ω =
          latticeShift (zPos (level C r₁ r₂) ξ (-(j : ℤ))) ξ.ω ∧
        ∀ n : ℤ, zPos (level C r₁ r₂) ((crossBack (level C r₁ r₂))^[j] ξ) n =
            zPos (level C r₁ r₂) ξ (n - j) - zPos (level C r₁ r₂) ξ (-(j : ℤ)) ∧
          xMinus (level C r₁ r₂) ((crossBack (level C r₁ r₂))^[j] ξ) n =
            xMinus (level C r₁ r₂) ξ (n - j) - zPos (level C r₁ r₂) ξ (-(j : ℤ)) ∧
          xPlus (level C r₁ r₂) ((crossBack (level C r₁ r₂))^[j] ξ) n =
            xPlus (level C r₁ r₂) ξ (n - j) - zPos (level C r₁ r₂) ξ (-(j : ℤ)))

/-- Statement: the displacement `d_mid` between the midpoints of `ẽ_0` and `ẽ_1` is `M`-integrable,
and `∫ d_mid dM = -ℛ(E[A(e₁)], E[A(e₂)])` for the quarter turn `ℛ`. -/
abbrev Stmt.F109 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r₁ r₂ : Slope} (_ : r₁ ∈ slopeSet P) (_ : r₂ ∈ slopeSet P),
    Integrable (midDisp (level C r₁ r₂)) (crossMeasure (level C r₁ r₂) P) ∧
      ∀ w : Plane,
        inner ℝ (∫ ξ, midDisp (level C r₁ r₂) ξ ∂(crossMeasure (level C r₁ r₂) P)) w =
          ∫ ω, (level C r₁ r₂ ω (1, 0) * (planeRot w) 0 + level C r₁ r₂ ω (0, 1) * (planeRot w) 1) ∂P

/-- Statement: for `r ∈ D`, `B_r(0, z)` is integrable and `E[B_r(0, z)] = r(z)`. -/
abbrev Stmt.F110 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {C : Canon} (_ : IsCanon P C) {r : Slope} (_ : r ∈ slopeSet P) (z : Vertex),
    Integrable (fun ω => C.B r ω 0 z) P ∧ ∫ ω, C.B r ω 0 z ∂P = r (toPlane z)

/-- Statement: the flux identity `∫ d_mid dM = |r₂ - r₁| u_p`. -/
abbrev Stmt.F111 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    Integrable (midDisp (level C r₁ r₂)) (crossMeasure (level C r₁ r₂) P) ∧
      ∫ ξ, midDisp (level C r₁ r₂) ξ ∂(crossMeasure (level C r₁ r₂) P) = ‖r₂ - r₁‖ • u

/-- Statement: there is a Borel integrable velocity `V` with `x̃_n^±(χ)/n → V(χ)` and
`x̃_{-n}^±(χ)/n → -V(χ)`, `V ∘ S = V` and `∫ V dM = |r₂ - r₁| u_p`. -/
abbrev Stmt.F112 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∃ V : State → Plane, Measurable V ∧ Integrable V (crossMeasure (level C r₁ r₂) P) ∧
      (∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P), HasVelocity (level C r₁ r₂) ξ (V ξ)) ∧
      (∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P), V (crossStep (level C r₁ r₂) ξ) = V ξ) ∧
      ∫ ξ, V ξ ∂(crossMeasure (level C r₁ r₂) P) = ‖r₂ - r₁‖ • u

/-- Statement: `M`-almost surely every velocity of the crossing sequence is parallel to `u_p`. -/
abbrev Stmt.F113 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    ∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P),
      ∀ v : Plane, HasVelocity (level C r₁ r₂) ξ v → v = inner ℝ v u • u

/-- Statement: `Σ_cross^+ = {v · u_p > 0}` has positive `M`-measure and is invariant under `S` and
`S⁻¹`. -/
abbrev Stmt.F114 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (_ : AssumptionA2 P) {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C)
    {p u : Plane} (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope}
    (_ : a ∈ (supportSet μ p).extremePoints ℝ) (_ : b ∈ (supportSet μ p).extremePoints ℝ)
    (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p) (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    0 < crossMeasure (level C r₁ r₂) P (plusSet (level C r₁ r₂) u) ∧
      ∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P),
        (crossStep (level C r₁ r₂) ξ ∈ plusSet (level C r₁ r₂) u ↔ ξ ∈ plusSet (level C r₁ r₂) u) ∧
          (crossBack (level C r₁ r₂) ξ ∈ plusSet (level C r₁ r₂) u ↔ ξ ∈ plusSet (level C r₁ r₂) u)

/-- Statement: `P₊ = M(· | Σ_cross^+)` is a probability measure preserved by `S` and `S⁻¹`, which
are inverse to each other `P₊`-almost everywhere, and `π_Ω # P₊ ≪ P`. -/
abbrev Stmt.F115 : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {C : Canon} (_ : IsCanon P C) {p u : Plane}
    (_ : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (_ : a ∈ (supportSet μ p).extremePoints ℝ)
    (_ : b ∈ (supportSet μ p).extremePoints ℝ) (_ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (_ : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b),
    IsProbabilityMeasure (plusMeasure (level C r₁ r₂) P u) ∧
      ((AEMeasurable (crossStep (level C r₁ r₂)) (plusMeasure (level C r₁ r₂) P u) ∧
          (plusMeasure (level C r₁ r₂) P u).map (crossStep (level C r₁ r₂)) =
            plusMeasure (level C r₁ r₂) P u) ∧
        (AEMeasurable (crossBack (level C r₁ r₂)) (plusMeasure (level C r₁ r₂) P u) ∧
          (plusMeasure (level C r₁ r₂) P u).map (crossBack (level C r₁ r₂)) =
            plusMeasure (level C r₁ r₂) P u)) ∧
      (∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u),
        crossBack (level C r₁ r₂) (crossStep (level C r₁ r₂) ξ) = ξ ∧
          crossStep (level C r₁ r₂) (crossBack (level C r₁ r₂) ξ) = ξ) ∧
      (plusMeasure (level C r₁ r₂) P u).map (fun ξ : State => ξ.ω) ≪ P

end AhlbergHoffman.A2.PartF
