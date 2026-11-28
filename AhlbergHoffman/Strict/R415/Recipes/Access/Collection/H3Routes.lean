/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Envelope
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Tracking
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Staircase
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Corridors
import Mathlib.Tactic

/-! # H3 from the corridor routes and the covariance of the access construction

The two template inputs of H3 are obtained:
* the finite-volume collection bound from the corridor
  routes of every square (with a linear count of corridor terms), the locality and
  measurability of the test improvements and access envelopes, finite envelope means at fixed
  phases, and the sparse separation of envelope supports from other observation boxes
  (`disjoint_cellBox_of_far`, `disjoint_sparse_offset`);
* the equality in law along residue classes from the integrator's translation covariance, the
  covariance of the tunnel field and a compatible injective key family.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- Cell boxes of radii `R, R'` whose centers are more than `R + R'` apart are disjoint. -/
theorem disjoint_cellBox_of_far {a b : ℤ × ℤ} {R R' : ℕ}
    (h : (R : ℤ) + R' < max |a.1 - b.1| |a.2 - b.2|) : Disjoint (cellBox a R) (cellBox b R') := by
  rw [Finset.disjoint_left]
  intro c hca hcb
  rw [mem_cellBox] at hca hcb
  have h1 : |a.1 - b.1| ≤ R + R' := by
    calc |a.1 - b.1| = |(c.1 - b.1) - (c.1 - a.1)| := by ring_nf
      _ ≤ |c.1 - b.1| + |c.1 - a.1| := abs_sub _ _
      _ ≤ R + R' := by linarith [hca.1, hcb.1]
  have h2 : |a.2 - b.2| ≤ R + R' := by
    calc |a.2 - b.2| = |(c.2 - b.2) - (c.2 - a.2)| := by ring_nf
      _ ≤ |c.2 - b.2| + |c.2 - a.2| := abs_sub _ _
      _ ≤ R + R' := by linarith [hca.2, hcb.2]
  exact absurd (max_le h1 h2) (not_le.2 h)

/-- **Sparse separation of offset boxes**: if `S` exceeds the offset plus both radii, the box of
radius `R` around `o + ρ_v + S w` misses the box of radius `R'` around `ρ_v + S w'` for `w ≠ w'`. -/
theorem disjoint_sparse_offset (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) {w w' : Site} (hne : w ≠ w')
    (o : ℤ × ℤ) (R R' : ℕ) (hS : max |o.1| |o.2| + R + R' < (Sp : ℤ)) :
    Disjoint (cellBox (o + siteVec (sparseSite Sp v w)) R)
      (cellBox (siteVec (sparseSite Sp v w')) R') := by
  apply disjoint_cellBox_of_far
  have hfar := sparse_far Sp v hne
  have ho1 : |o.1| ≤ max |o.1| |o.2| := le_max_left _ _
  have ho2 : |o.2| ≤ max |o.1| |o.2| := le_max_right _ _
  simp only [Prod.fst_add, Prod.snd_add]
  rcases le_max_iff.1 hfar with h | h
  · have ht : |(siteVec (sparseSite Sp v w)).1 - (siteVec (sparseSite Sp v w')).1| ≤
        |o.1 + (siteVec (sparseSite Sp v w)).1 - (siteVec (sparseSite Sp v w')).1| + |o.1| := by
      calc _ = |(o.1 + (siteVec (sparseSite Sp v w)).1 - (siteVec (sparseSite Sp v w')).1) -
            o.1| := by ring_nf
        _ ≤ _ := abs_sub _ _
    exact lt_max_of_lt_left (by linarith)
  · have ht : |(siteVec (sparseSite Sp v w)).2 - (siteVec (sparseSite Sp v w')).2| ≤
        |o.2 + (siteVec (sparseSite Sp v w)).2 - (siteVec (sparseSite Sp v w')).2| + |o.2| := by
      calc _ = |(o.2 + (siteVec (sparseSite Sp v w)).2 - (siteVec (sparseSite Sp v w')).2) -
            o.2| := by ring_nf
        _ ≤ _ := abs_sub _ _
    exact lt_max_of_lt_right (by linarith)

end AhlbergHoffman.Strict.R415.Recipes.Access
