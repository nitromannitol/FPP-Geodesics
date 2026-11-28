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
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelRestoredAux

/-!
# Restore step: the output witness uses the edited edge and shares the input prefix through it
Part III, Section 2 (lem:collection: "Its chosen ray from a must use e. Otherwise ... Restoring the input weight ... Finite uniqueness makes their prefixes through it identical").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Restore step: the output witness uses the edited edge and shares the input prefix through it**
(Part III, Section 2). Let `ω ∉ J_{h+1}` be a metric configuration, `e` an edge off the prescribed
paths with `s ≤ ω_e` such that the lowered configuration is metric, and `g` a ray of `ω` through `e` at index `i`.
If `(W', z', g')` witnesses `J_{h+1}` at the lowered configuration, then `g'` has the same first `i + 1` steps
as `g` (in particular it uses `e` in the same direction at the same index). -/
theorem prefix_eq_of_level_witness_update (ω : Config) (hω : IsMetricConfig ω) (F : Filter (ℤ × ℤ))
    (δ : ℝ) (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)) (v : ℤ × ℤ) (J : ℤ → Set Config)
    (hJ : ∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
      (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z}) (h : ℤ) (hnot : ω ∉ J (h + 1))
    (e : Edge) (s : ℝ≥0) (hs : s ≤ ω e) (hω' : IsMetricConfig (Function.update ω e s))
    (heL : ∀ x ∈ L, (e : Sym2 (ℤ × ℤ)) ∉ x.2.edges)
    (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω a) (i : ℕ) (hei : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (a'' : ℤ × ℤ) (W' : grid.Walk a a'') (z' : ℕ → ℤ × ℤ) (hz' : Tendsto z' atTop F)
    (hzW' : ∀ k, (∀ x ∈ L, ∃ p : grid.Walk x.1 (z' k), IsGeodesic (Function.update ω e s) p ∧
        (x.2.append W').length < p.length ∧
        ∀ l ≤ (x.2.append W').length, p.getVert l = (x.2.append W').getVert l) ∧
      ENNReal.ofReal ((passageTime (Function.update ω e s) a (z' k) : ℝ) + ((h + 1 : ℤ) : ℝ) * δ) ≤
        deletedPassageTime (Function.update ω e s) {f | f ∈ W'.edges} v (z' k))
    (g' : ℕ → ℤ × ℤ) (hg' : g' ∈ rays (Function.update ω e s) a)
    (hg'z : ∀ m : ℕ, ∀ᶠ k in atTop, ∃ p : grid.Walk a (z' k),
      IsGeodesic (Function.update ω e s) p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = g' l) :
    ∀ l ≤ i + 1, g' l = g l := by
  have huse : ∃ i' : ℕ, s(g' i', g' (i' + 1)) = (e : Sym2 (ℤ × ℤ)) := by
    by_contra hno
    push Not at hno
    refine hnot ?_
    rw [hJ]
    exact ⟨a'', W', levelRestored_frequently_of_avoids ω F δ a L v h e s hs hω' heL (g i) (g (i + 1))
      hei a'' W' z' hz' hzW' g' hg'z hno⟩
  obtain ⟨i', hi'⟩ := huse
  have hgu : g ∈ rays (Function.update ω e s) a :=
    PartB.Transfer.mem_rays_update_of_edge hω hs hg hei
  exact levelRestored_prefix_eq hω'.2.2 hgu hg' (hi'.trans hei.symm)

end AhlbergHoffman.A2.Prescribed
