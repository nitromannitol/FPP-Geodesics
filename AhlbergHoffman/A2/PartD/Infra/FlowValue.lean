/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.Label

/-!
# Continuous tests of flow coordinates

`step1FlowAt` extends evaluation on an actual directed edge by zero on nonedges.
It is used for continuous tests on discrete vertex-pair labels, not as a source flow value.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped unitInterval Topology

namespace AhlbergHoffman.A2.PartD

open Classical in
/-- The coordinate test for a discrete vertex pair; it agrees with evaluation on every directed edge. -/
noncomputable def step1FlowAt (φ : FlowSpace) (v : ℤ × ℤ) (xy : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
  if h : grid.Adj xy.1 xy.2 then ((φ v ⟨(xy.1, xy.2), h⟩ : unitInterval) : ℝ) else 0

theorem step1FlowAt_eq_of_edge (φ : FlowSpace) (v : ℤ × ℤ) (e : DirEdge) :
    step1FlowAt φ v e.1 = φ v e := by
  simp [step1FlowAt, e.2]

theorem StabGood.flowValue_le {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {p : Config × FlowSpace}
    (hp : StabGood Gm p) {u v : ℤ × ℤ} {k k' : ℕ} {g g' : ℕ → ℤ × ℤ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hg : IsGoodRay (Gm p.1 u) p.1 u k g)
    (hg' : IsGoodRay (Gm p.1 v) p.1 v k' g') (hle : EndsLE (Gm p.1 0) g g') :
    step1FlowAt p.2 u (g (k - 1), g k) ≤ step1FlowAt p.2 v (g' (k' - 1), g' k') := by
  have ha : grid.Adj (g (k - 1)) (g k) := by
    simpa [Nat.sub_add_cancel hk] using hg.1.2.1 (k - 1)
  have hb : grid.Adj (g' (k' - 1)) (g' k') := by
    simpa [Nat.sub_add_cancel hk'] using hg'.1.2.1 (k' - 1)
  simpa [step1FlowAt, ha, hb] using hp.2 u v k k' g g' hk hk' hg hg' hle ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl

end AhlbergHoffman.A2.PartD
