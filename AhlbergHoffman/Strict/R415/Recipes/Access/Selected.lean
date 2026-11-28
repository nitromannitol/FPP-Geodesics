/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinTails
public import AhlbergHoffman.Strict.R415.P7.Links.ExtractionData
import Mathlib.Tactic

/-! # Selected tunnel and cut losses

A local access test has a reference index `z ∈ ℤ²` and a type `t` from the
fixed finite family. The tail functional is

  `H_N = sup_S ∑_{(z,t) ∈ S} [Y_{z,t} 1{Y_{z,t} > T} + E_z 1{E_z > T}]`,

the supremum over all lists `S` of (site, type) pairs whose sites obey the
all-pairs order, the thin box, the multiplicity bound and the visit-length
bound. It is taken before any path or piece is
selected, and is NOT set to zero off the extraction event.
Here `Y` is the charged tunnel field and `E` the local selected-cut error
field; `x 1{x > T}` is exactly `P7.tailCharge T x`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

/-- The unit-cell lattice `ℤ²` of reference indices, in the (A,B) coordinates, as a
full-rank lattice in `P4.Plane = Fin 2 → ℝ`. -/
def siteLattice : Submodule ℤ P4.Plane := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

/-- Reference indices of local access tests. -/
abbrev Site := ↥siteLattice

instance : DiscreteTopology Site := inferInstanceAs (DiscreteTopology ↥(Submodule.span ℤ _))

instance : IsZLattice ℝ siteLattice := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ _))

/-- The thin-diagram shape: the matrix `E`, the
order/box error `H`, the box length `c` (also the visit-length constant), the
thin width `δ` and the multiplicity `m₀`. -/
structure ThinShape where
  E : P4.PlaneMatrix
  H : ℝ
  c : ℝ
  δ : ℝ
  m₀ : ℕ

/-- A list of (site, type) pairs, in chronological order, is admissible when its
sites form a thin sequence: all-pairs `E`-order up to `H`, the thin box
`E([-H,cN+H]×[-H,δN+H])`, at most `m₀` occurrences of each site, and a visiting
tour of its distinct sites of length at most `c(N+1)` from the origin. -/
def IsSelectedList {τ : ℕ} (θ : ThinShape) (N : ℕ) (l : List (Site × Fin τ)) : Prop :=
  P4.IsThinSequence θ.E θ.H θ.c θ.m₀ N θ.δ (l.map Prod.fst)

/-- The tail loss of one selected list. -/
def selectedLoss {Ω : Type*} {τ : ℕ} (T : ℝ) (Y : Site → Fin τ → Ω → ℝ≥0)
    (E : Site → Ω → ℝ≥0) (l : List (Site × Fin τ)) (ω : Ω) : ℝ :=
  (l.map (fun p => P7.tailCharge T (Y p.1 p.2 ω) + P7.tailCharge T (E p.1 ω))).sum

/-- The tail functional `H_N` on the whole probability space:
the supremum of the selected losses over all admissible lists. -/
def selectedTail {Ω : Type*} {τ : ℕ} (θ : ThinShape) (N : ℕ) (T : ℝ)
    (Y : Site → Fin τ → Ω → ℝ≥0) (E : Site → Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact ⨆ l : List (Site × Fin τ),
    if IsSelectedList θ N l then ENNReal.ofReal (selectedLoss T Y E l ω) else 0

theorem le_selectedTail {Ω : Type*} {τ : ℕ} {θ : ThinShape} {N : ℕ} {T : ℝ}
    {Y : Site → Fin τ → Ω → ℝ≥0} {E : Site → Ω → ℝ≥0} {l : List (Site × Fin τ)}
    (hl : IsSelectedList θ N l) (ω : Ω) :
    ENNReal.ofReal (selectedLoss T Y E l ω) ≤ selectedTail θ N T Y E ω := by
  classical
  unfold selectedTail
  refine le_trans (le_of_eq ?_) (le_iSup _ l)
  rw [ite_eq_left hl]

end AhlbergHoffman.Strict.R415.Recipes.Access
