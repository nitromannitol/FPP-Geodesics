/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Order
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.TranslateOrder

/-!
# Order of ends for the convex-class argument

Cut-chart facts for ends of rays with arbitrary roots.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.B10

/-- The inner interval `(L, B)` sits inside the cut chart of `E`. -/
theorem outer {E L B g : ℕ → ℤ × ℤ} (h1 : EndsCCW E L B) (h2 : EndsCCW L g B) :
    EndsCCW E L g :=
  Transfer.endsCCW_trans_at_cut (E := B) h1.rotate.rotate h2.rotate.rotate

/-- From the chart cut at `E` to the chart cut at `L`. -/
theorem inner {E L w h : ℕ → ℤ × ℤ} (h1 : EndsCCW E L w) (h2 : EndsCCW E w h) :
    EndsCCW L w h :=
  Transfer.endsCCW_trans_at_cut h1 h2

theorem trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsCCW E a b) (h2 : EndsCCW E b c) :
    EndsCCW E a c :=
  B09.endsCCW_trans_cut h1 h2

theorem not_coalesce_left {a b c : ℕ → ℤ × ℤ} (h : EndsCCW a b c) : ¬ Coalesce a b := by
  intro hc
  have := (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := b) (k := c) hc).1 h
  exact this.distinct.1 rfl

theorem not_coalesce_right {a b c : ℕ → ℤ × ℤ} (h : EndsCCW a b c) : ¬ Coalesce b c :=
  not_coalesce_left h.rotate

theorem not_coalesce_outer {a b c : ℕ → ℤ × ℤ} (h : EndsCCW a b c) : ¬ Coalesce a c := fun hc =>
  not_coalesce_left h.rotate.rotate (AhlbergHoffman.A2.PartA.coalesce_symmetric hc)

theorem coalesce_add {a b : ℕ → ℤ × ℤ} (z : ℤ × ℤ) (h : Coalesce a b) :
    Coalesce (fun k => a k + z) (fun k => b k + z) := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨i, j, fun k => by simp [h k]⟩

/-- Translation preserves the order of ends of three rays of a metric configuration. -/
theorem endsCCW_shift_iff {ω : Config} {z : ℤ × ℤ} (hθ : IsMetricConfig (latticeShift z ω))
    {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays (latticeShift z ω) (a 0))
    (hb : b ∈ rays (latticeShift z ω) (b 0)) (hc : c ∈ rays (latticeShift z ω) (c 0)) :
    EndsCCW (fun k => a k + z) (fun k => b k + z) (fun k => c k + z) ↔ EndsCCW a b c := by
  by_cases hab : Coalesce a b
  · exact iff_of_false (fun h => not_coalesce_left h (coalesce_add z hab))
      (fun h => not_coalesce_left h hab)
  by_cases hbc : Coalesce b c
  · exact iff_of_false (fun h => not_coalesce_right h (coalesce_add z hbc))
      (fun h => not_coalesce_right h hbc)
  by_cases hac : Coalesce a c
  · exact iff_of_false (fun h => not_coalesce_outer h (coalesce_add z hac))
      (fun h => not_coalesce_outer h hac)
  exact CornerFlux.endsCCW_add_iff_of_finite_intersections
    (Glue.isRay_planar hθ.1 ha.2) (Glue.isRay_planar hθ.1 hb.2) (Glue.isRay_planar hθ.1 hc.2)
    (AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce hθ ha hb hab)
    (AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce hθ hb hc hbc)
    (AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce hθ ha hc hac) z

end AhlbergHoffman.A2.PartB.B10
