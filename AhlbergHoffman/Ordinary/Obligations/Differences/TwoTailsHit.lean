/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Differences.TwoTailsHitAuxFrame

/-!
# A path from behind to ahead must hit one of two tails

Source: Part I, Section 7 (bracket u between two rational directions; the tails after their last common vertex form a proper simple line; the path p → z must hit one tail).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A path from behind to ahead must hit one of two tails** (Part I, Section 7). Let two injective lattice paths from `0`
have limiting directions `v 0 ≠ v 1`, at an angle below `90°`, and let `u` be a positive combination of them. If
`p n` tends to infinity in direction `-u` and `z n` tends to infinity in direction `u`, then for all large `n` every
walk from `p n` to `z n` visits a site of one of the two tails. -/
theorem eventually_exists_mem_support_of_two_tails (t : Fin 2 → ℕ → ℤ × ℤ)
    (hadj : ∀ i n, grid.Adj (t i n) (t i (n + 1))) (hinj : ∀ i, Function.Injective (t i)) (h0 : ∀ i, t i 0 = 0)
    (v : Fin 2 → Plane) (hv : ∀ i, ‖v i‖ = 1) (hdir : ∀ i, Tendsto (fun n => unitDir (t i n)) atTop (𝓝 (v i)))
    (hne : v 0 ≠ v 1) (harc : 0 < inner ℝ (v 0) (v 1)) (u : Plane)
    (hu : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ u = c₁ • v 0 + c₂ • v 1) (p z : ℕ → ℤ × ℤ)
    (hp : Tendsto (fun n => ‖toPlane (p n)‖) atTop atTop) (hpu : Tendsto (fun n => unitDir (p n)) atTop (𝓝 (-u)))
    (hz : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop) (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) :
    ∀ᶠ n in atTop, ∀ W : grid.Walk (p n) (z n), ∃ i k, t i k ∈ W.support := by
  obtain ⟨F, hF0, hF1⟩ := TwoTailsHitAux.exists_frame (hv 0) (hv 1) harc
  have hsl : F.slope (v 0) ≠ F.slope (v 1) := fun h =>
    hne (Convex.eq_of_chartSlope_eq F.orth (hv 0) (hv 1) hF0 hF1 h)
  obtain ⟨c₁, c₂, hc₁, hc₂, hu⟩ := hu
  have h00 : t 0 0 = t 1 0 := (h0 0).trans (h0 1).symm
  rcases lt_or_gt_of_ne hsl with h | h
  · filter_upwards [TwoTailsHitAux.eventually_hit F (hadj 0) (hinj 0) (hadj 1) (hinj 1) h00
      (hdir 0) (hdir 1) hF0 hF1 h hc₁ hc₂ hu hp hpu hz hzu] with n hn W
    obtain ⟨k, hk | hk⟩ := hn W
    · exact ⟨0, k, hk⟩
    · exact ⟨1, k, hk⟩
  · have hu' : u = c₂ • v 1 + c₁ • v 0 := by rw [hu, add_comm]
    filter_upwards [TwoTailsHitAux.eventually_hit F (hadj 1) (hinj 1) (hadj 0) (hinj 0) h00.symm
      (hdir 1) (hdir 0) hF1 hF0 h hc₂ hc₁ hu' hp hpu hz hzu] with n hn W
    obtain ⟨k, hk | hk⟩ := hn W
    · exact ⟨1, k, hk⟩
    · exact ⟨0, k, hk⟩

end AhlbergHoffman.Ordinary
