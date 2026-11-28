/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelExtensionAux

/-!
# Level counting and joint feasibility for a further site
Part III, Section 2 (lem:collection: "Count the levels and the finite input prescriptions ... jointly feasible").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Level counting and joint feasibility for a further site** (Part III, Section 2). Let the prescribed
initial paths `L` (containing the trivial path at `a`) be feasible at a metric configuration `ω` in which `J_h ⊆ J_{h+1}`
for all `h`, and let `v` be a further site. Then there are a nonempty finite path `W` from `a` and the geodesic `ρ` from
`v` to its endpoint `a'` such that the prescriptions `x.2 ++ W`, together with `ρ` and the trivial path at `a'`, are
jointly feasible. -/
theorem exists_feasible_extension (ω : Config) (hω : IsMetricConfig ω) (F : Filter (ℤ × ℤ)) (δ : ℝ)
    (hδ : 0 < δ) (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a))
    (hL : (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L) (v : ℤ × ℤ)
    (J : ℤ → Set Config)
    (hJ : ∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
      (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z})
    (hclosed : ∀ h : ℤ, ω ∈ J h → ω ∈ J (h + 1))
    (hfeas : ∃ᶠ z in F, ∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ x.2.length < p.length ∧
      ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l) :
    ∃ (a' : ℤ × ℤ) (W : grid.Walk a a') (ρ : grid.Walk v a'), 0 < W.length ∧
      ∃ᶠ z in F, ∀ x ∈ (⟨a', SimpleGraph.Walk.nil⟩ :: ((L.map fun x =>
          (⟨x.1, x.2.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u a')) ++ [⟨v, ρ⟩])),
        ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ x.2.length < p.length ∧
          ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l := by
  classical
  have hu := hω.2.2
  -- the integer `c` with `T(a, v) ≤ c δ`
  set c : ℕ := ⌈(passageTime ω a v : ℝ) / δ⌉₊ with hc
  have hcδ : (passageTime ω a v : ℝ) ≤ c * δ := by
    have := Nat.le_ceil ((passageTime ω a v : ℝ) / δ)
    rwa [← hc, div_le_iff₀ hδ] at this
  -- level `-c` is witnessed by the empty path
  have h0 : ω ∈ J (-(c : ℤ)) := by
    rw [hJ]
    refine ⟨a, SimpleGraph.Walk.nil, hfeas.mono fun z hz => ⟨fun x hx => ?_, ?_⟩⟩
    · obtain ⟨p, hp1, hp2, hp3⟩ := hz x hx
      simp only [SimpleGraph.Walk.append_nil]
      exact ⟨p, hp1, hp2, hp3⟩
    · refine levelExt_nil_level ω a v z ?_
      push_cast
      nlinarith
  -- all higher levels are witnessed
  have hall : ∀ k : ℕ, ω ∈ J (-(c : ℤ) + k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := hclosed _ ih
      push_cast
      rwa [← add_assoc]
  have hhigh := hall (2 * c + 1)
  rw [hJ] at hhigh
  obtain ⟨a', W, hW⟩ := hhigh
  have hlevel : (passageTime ω a v : ℝ) < (((-(c : ℤ) + ((2 * c + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * δ := by
    push_cast
    nlinarith
  obtain ⟨ρ, hρ, -⟩ := hu v a'
  -- the conclusion at a terminal witnessing both parts of the level
  have key : ∀ z, ((∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (((-(c : ℤ) + ((2 * c + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z) →
      0 < W.length ∧ ∀ x ∈ (⟨a', SimpleGraph.Walk.nil⟩ :: ((L.map fun x =>
          (⟨x.1, x.2.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u a')) ++ [⟨v, ρ⟩])),
        ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ x.2.length < p.length ∧
          ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l := by
    rintro z ⟨hA, hB⟩
    obtain ⟨γ, hγ, -⟩ := hu v z
    obtain ⟨p, hp, hplen, hpre⟩ := hA ⟨a, SimpleGraph.Walk.nil⟩ hL
    simp only [SimpleGraph.Walk.nil_append] at hplen hpre
    have hedge := levelExt_geodesic_meets_edges ω {f | f ∈ W.edges} hlevel hB hγ
    obtain ⟨i, hi, hiv⟩ := levelExt_through_endpoint hu W hγ hp hplen hpre hedge
    obtain ⟨hiρ, hpref⟩ := levelExt_prefix_eq hu hρ hγ hi.le hiv
    refine ⟨?_, ?_⟩
    · obtain ⟨e, -, he⟩ := hedge
      exact List.length_pos_of_mem he |>.trans_eq W.length_edges
    · intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨x₀, hx₀, rfl⟩ | rfl
      · obtain ⟨q, hq, hqlen⟩ := levelExt_drop_geodesic hp hplen
          (by rw [hpre _ le_rfl, SimpleGraph.Walk.getVert_length] : p.getVert W.length = a')
        refine ⟨q, hq, hqlen, fun l hl => ?_⟩
        have hl0 : l = 0 := by simpa using hl
        subst hl0
        simp
      · exact hA x₀ hx₀
      · exact ⟨γ, hγ, hiρ ▸ hi, hpref⟩
  obtain ⟨z₀, hz₀⟩ := hW.exists
  exact ⟨a', W, ρ, (key z₀ hz₀).1, hW.mono fun z hz => (key z hz).2⟩

end AhlbergHoffman.A2.Prescribed
