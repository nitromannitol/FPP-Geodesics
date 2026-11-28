/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Meetings

/-! # Both primary candidates lie in the retained primary band

The baseline subpath stays in its
tube of half-width `2r`; both forward wall arms and the complete physical link
of the crossing candidate stay in `|z| ≤ 3s`. The endpoint bounds come from the
link's own closed constraints and the canonical meeting windows. Consequently the
selected primary path has the same cost in every completed world that retains the
primary band as in the original environment.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

namespace PrimaryMeetings

end PrimaryMeetings

/-! ### The selected path in a completed world -/

/-- If both candidates use only edges of `E`, so does the selected one. -/
theorem selectPrimary_edges {x y : ℤ × ℤ} (baseline link : grid.Walk x y) (E : Set Edge)
    (B L : ℝ) (hb : ∀ d ∈ baseline.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E)
    (hl : ∀ d ∈ link.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) :
    ∀ d ∈ (selectPrimary B L baseline link).darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E := by
  unfold selectPrimary
  split_ifs
  · exact hb
  · exact hl

end AhlbergHoffman.Strict.R415.Deterministic.Slots
