/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.FiniteWalk
public import AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
public import AhlbergHoffman.Strict.Roads.WindowDefect
public import AhlbergHoffman.Infra.RayGlue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical replacement walks and their corrected costs

Everything is a statement about finite lattice walks, the `ParametrizedWalk`, an
edge-weight configuration `ω : Config` and real gauges; no measure occurs.

* `forwardPortion R i j`: the actual forward subwalk of a road between occurrences
  `i ≤ j`, with repetitions and zero-weight edges retained.
* `correctedPathCost h ω p g₀ g₁ = walkCost ω p - h(y - x) - g₁ + g₀`: the corrected cost
  of a finite walk `p : x ⟶ y` between endpoint gauges; it is additive under
  concatenation and invariant under `copy`.
* `SpareArrival`/`SpareDeparture`: an incoming transition ends by following the spare
  road **forward** to its marked cut, the outgoing transition begins by following it
  forward from its cut. `replacementWalk` merges these fractional intervals into one
  genuine finite lattice walk, and `replacementWalk_correctedCost` proves exact cancellation
  of every intermediate gauge.

No signed reverse traversal, new edge or positive-weight assumption is used.
-/

@[expose] public noncomputable section

open Set SimpleGraph
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### Forward portions of a road -/

/-- The forward subwalk of a road from occurrence `i` to occurrence `j ≥ i`. -/
def forwardPortion (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) :
    grid.Walk (R.1.1 i) (R.1.1 j) :=
  (P1.occurrenceWalk R i (j - i).toNat).copy rfl
    (by
      have he : i + ((j - i).toNat : ℤ) = j := by
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr hij)]
        omega
      exact congrArg R.1.1 he)

theorem forwardPortion_length (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) :
    (forwardPortion R i j hij).length = (j - i).toNat := by
  rw [forwardPortion, Walk.length_copy, P1.occurrenceWalk_length]

theorem forwardPortion_getVert (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) (k : ℕ)
    (hk : k ≤ (j - i).toNat) :
    (forwardPortion R i j hij).getVert k = R.1.1 (i + k) := by
  rw [forwardPortion, Walk.getVert_copy, P1.occurrenceWalk_getVert _ _ _ _ hk]

theorem occurrence_le_of_clock_lt (R : ParametrizedWalk) {i j : ℤ}
    (hij : R.1.2 i < R.1.2 j) : i ≤ j := by
  by_contra hh
  have hji : (j : ℝ) ≤ i := by exact_mod_cast (le_of_not_ge hh)
  exact hij.not_ge (P1.clock_monotone R hji)

/-! ### Corrected path costs -/

/-- The corrected cost of a finite walk `p : x ⟶ y` with endpoint gauges `g₀, g₁`. -/
def correctedPathCost (h : Plane →L[ℝ] ℝ) (ω : Config) {x y : ℤ × ℤ}
    (p : grid.Walk x y) (g₀ g₁ : ℝ) : ℝ :=
  (walkCost ω p : ℝ) - h (toPlane y - toPlane x) - g₁ + g₀

theorem correctedPathCost_append (h : Plane →L[ℝ] ℝ) (ω : Config) {x y z : ℤ × ℤ}
    (p : grid.Walk x y) (q : grid.Walk y z) (g₀ g₁ g₂ : ℝ) :
    correctedPathCost h ω (p.append q) g₀ g₂ =
      correctedPathCost h ω p g₀ g₁ + correctedPathCost h ω q g₁ g₂ := by
  simp only [correctedPathCost, Glue.walkCost_append, NNReal.coe_add, map_sub]
  ring

theorem correctedPathCost_copy (h : Plane →L[ℝ] ℝ) (ω : Config) {x y x' y' : ℤ × ℤ}
    (p : grid.Walk x y) (hx : x = x') (hy : y = y') (gx gy : ℝ) :
    correctedPathCost h ω (p.copy hx hy) gx gy = correctedPathCost h ω p gx gy := by
  subst x'
  subst y'
  rfl

theorem walkCost_copy_eq (ω : Config) {x y x' y' : ℤ × ℤ} (p : grid.Walk x y)
    (hx : x = x') (hy : y = y') : walkCost ω (p.copy hx hy) = walkCost ω p := by
  subst x'
  subst y'
  rfl

/-- The corrected cost of a forward portion is the raw occurrence cost between its two
integer occurrences, corrected by the endpoint gauges. -/
theorem corrected_forwardPortion (h : Plane →L[ℝ] ℝ) (ω : Config) (S : ParametrizedWalk)
    (i j : ℤ) (hij : i ≤ j) (gi gj : ℝ) :
    correctedPathCost h ω (forwardPortion S i j hij) gi gj =
      P2.rawOccurrenceCost h ω S i j - gj + gi := by
  have hj : i + ((j - i).toNat : ℤ) = j := by rw [Int.toNat_of_nonneg (by omega)]; omega
  have hc : (walkCost ω (forwardPortion S i j hij) : ℝ) =
      Roads.costPrimitive ω S j - Roads.costPrimitive ω S i := by
    rw [forwardPortion, walkCost_copy_eq, Roads.occurrenceWalk_cost, hj]
  simp only [correctedPathCost, hc, P2.rawOccurrenceCost, P2.signedOccurrencePrimitive,
    Roads.interpolateSequence_int, Roads.walkPoint_int, map_sub]
  ring

/-! ### The window-variation bound -/

/-! ### Merging the fractional spare cuts -/

/-- The vertex-ended prefix of an incoming transition before its final forward spare
arm to the marked cut `u`. -/
structure SpareArrival (S : ParametrizedWalk) (x : ℤ × ℤ) (u : ℝ) where
  occurrence : ℤ
  path : grid.Walk x (S.1.1 occurrence)
  forward_to_cut : (occurrence : ℝ) ≤ u

/-- The vertex-ended suffix of an outgoing transition after its first forward spare arm
from the marked cut `v`. -/
structure SpareDeparture (S : ParametrizedWalk) (v : ℝ) (y : ℤ × ℤ) where
  occurrence : ℤ
  suffix : grid.Walk (S.1.1 occurrence) y
  cut_to_occurrence : v ≤ (occurrence : ℝ)

theorem spare_occurrences_order {S : ParametrizedWalk} {x y : ℤ × ℤ} {u v : ℝ}
    (A : SpareArrival S x u) (D : SpareDeparture S v y) (huv : u ≤ v) :
    A.occurrence ≤ D.occurrence := by
  exact_mod_cast A.forward_to_cut.trans (huv.trans D.cut_to_occurrence)

/-- The merged replacement: incoming prefix, the actual spare occurrences between the
two integer occurrences, outgoing suffix. -/
def replacementWalk {S : ParametrizedWalk} {x y : ℤ × ℤ} {u v : ℝ}
    (A : SpareArrival S x u) (D : SpareDeparture S v y) (huv : u ≤ v) : grid.Walk x y :=
  (A.path.append (forwardPortion S A.occurrence D.occurrence
    (spare_occurrences_order A D huv))).append D.suffix

/-- The corrected cost of the incoming transition up to the marked spare cut `u`, with
the spare gauge `g` at the spare points. -/
def arrivalCost {S : ParametrizedWalk} {x : ℤ × ℤ} {u : ℝ} (A : SpareArrival S x u)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℝ → ℝ) (gx : ℝ) : ℝ :=
  correctedPathCost h ω A.path gx (g A.occurrence) +
    (P2.rawOccurrenceCost h ω S A.occurrence u - g u + g A.occurrence)

/-- The corrected cost of the outgoing transition from the marked spare cut `v`. -/
def departureCost {S : ParametrizedWalk} {v : ℝ} {y : ℤ × ℤ} (D : SpareDeparture S v y)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℝ → ℝ) (gy : ℝ) : ℝ :=
  (P2.rawOccurrenceCost h ω S v D.occurrence - g D.occurrence + g v) +
    correctedPathCost h ω D.suffix (g D.occurrence) gy

/-- Exact telescoping: every intermediate gauge cancels. -/
theorem replacementWalk_correctedCost {S : ParametrizedWalk} {x y : ℤ × ℤ} {u v : ℝ}
    (A : SpareArrival S x u) (D : SpareDeparture S v y) (huv : u ≤ v)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℝ → ℝ) (gx gy : ℝ) :
    correctedPathCost h ω (replacementWalk A D huv) gx gy =
      arrivalCost A h ω g gx + (P2.rawOccurrenceCost h ω S u v - g v + g u) +
        departureCost D h ω g gy := by
  rw [replacementWalk, correctedPathCost_append _ _ _ _ gx (g D.occurrence) gy,
    correctedPathCost_append _ _ _ _ gx (g A.occurrence) (g D.occurrence),
    corrected_forwardPortion]
  simp only [arrivalCost, departureCost, P2.rawOccurrenceCost]
  ring

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
