/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Selection.Clipped
public import AhlbergHoffman.R418.Metric.PathEdges

/-!
# The fixed step-sequence order selects a unique minimizer

Natural-number coding is translation invariant and well orders the finite step sequences, so ties
cause no selection ambiguity.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem eq_of_stepList_eq : ∀ {u v : ℤ × ℤ} (p q : grid.Walk u v),
    p.darts.map (fun d => d.snd - d.fst) = q.darts.map (fun d => d.snd - d.fst) → p = q
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => by
    simp only [SimpleGraph.Walk.darts_nil, SimpleGraph.Walk.darts_cons,
      List.map_nil, List.map_cons] at h
    cases h
  | _, _, .cons _ _, .nil, h => by simp only [SimpleGraph.Walk.darts_nil,
      SimpleGraph.Walk.darts_cons, List.map_nil, List.map_cons, List.cons_ne_nil] at h
  | u, _, .cons (v := a) ha p, .cons (v := b) hb q, h => by
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons] at h
    have hab : a = b := (sub_left_inj).mp (List.cons.inj h).1
    subst b
    have hpq := eq_of_stepList_eq p q (List.cons.inj h).2
    cases hpq
    rfl

/-- With fixed endpoints, the code determines the whole finite walk. -/
theorem walkCode_injective {u v : ℤ × ℤ} : Function.Injective (@walkCode u v) := by
  intro p q h
  exact eq_of_stepList_eq p q (Encodable.encode_injective h)

/-- Every nonempty set of self-avoiding minimizers has a first element in the fixed order. -/
theorem exists_isSelectedGeodesic {ω : Config} {M : ℝ≥0∞} {u v : ℤ × ℤ}
    (h : ∃ path : grid.Walk u v, path.IsPath ∧
      ∀ other : grid.Walk u v, clippedWalkCost ω M path ≤ clippedWalkCost ω M other) :
    ∃ path : grid.Walk u v, IsSelectedGeodesic ω M path := by
  classical
  have hex : ∃ n : ℕ, ∃ path : grid.Walk u v, path.IsPath ∧
      (∀ other : grid.Walk u v, clippedWalkCost ω M path ≤ clippedWalkCost ω M other) ∧
      walkCode path = n := by
    obtain ⟨path, hp, hm⟩ := h
    exact ⟨walkCode path, path, hp, hm, rfl⟩
  obtain ⟨path, hp, hm, hcode⟩ := Nat.find_spec hex
  refine ⟨path, hp, hm, fun other hother heq => ?_⟩
  rw [hcode]
  apply Nat.find_min' hex
  exact ⟨other, hother, fun r => heq.symm ▸ hm r, rfl⟩

/-- First minimizers are unique, even when edge weights have atoms or vanish. -/
theorem isSelectedGeodesic_unique {ω : Config} {M : ℝ≥0∞} {u v : ℤ × ℤ}
    {p q : grid.Walk u v} (hp : IsSelectedGeodesic ω M p)
    (hq : IsSelectedGeodesic ω M q) : p = q := by
  have heq : clippedWalkCost ω M p = clippedWalkCost ω M q :=
    le_antisymm (hp.2.1 q) (hq.2.1 p)
  exact walkCode_injective (le_antisymm (hp.2.2 q hq.1 heq.symm) (hq.2.2 p hp.1 heq))

end AhlbergHoffman.Strict.MI
