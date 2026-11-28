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
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelLoweredAux

/-!
# Edit step: lowering a heavy late edge of the witness ray raises the level
Part III, Section 2 (lem:collection: "use a heavy edge of the selected ray past W ... Thus J_{h+1} holds in the output").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Edit step: lowering a heavy late edge of the witness ray raises the level** (Part III, Section 2). Let `(W, z, g)` witness `J_h` at a metric configuration `ω` (for the level inequality at `h`), and
let `e = {g_i, g_{i+1}}` be an edge of `g` beyond `W` with weight `> t`. Lowering the weight of `e` to `s < t - δ`
produces a configuration in `J_{h+1}`. -/
theorem update_mem_level_succ (ω : Config) (hω : IsMetricConfig ω) (F : Filter (ℤ × ℤ))
    (δ t : ℝ) (hδ : 0 < δ) (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)) (v : ℤ × ℤ)
    (J : ℤ → Set Config)
    (hJ : ∀ h : ℤ, J h = {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in F,
      (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z}) (h : ℤ)
    (a' : ℤ × ℤ) (W : grid.Walk a a') (z : ℕ → ℤ × ℤ) (hz : Tendsto z atTop F)
    (hzW : ∀ k, (∀ x ∈ L, ∃ p : grid.Walk x.1 (z k), IsGeodesic ω p ∧
        (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a (z k) : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v (z k))
    (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω a) (hgW : ∀ l ≤ W.length, g l = W.getVert l)
    (hgz : ∀ m : ℕ, ∀ᶠ k in atTop, ∃ p : grid.Walk a (z k), IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = g l)
    (e : Edge) (s : ℝ≥0) (ht : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ) (i : ℕ) (hi : W.length ≤ i)
    (hei : s(g i, g (i + 1)) = (e : Sym2 (ℤ × ℤ))) :
    Function.update ω e s ∈ J (h + 1) := by
  have hpos := hω.1
  obtain ⟨W', -, hW'len, hW'g⟩ := R418.Trap.exists_walk_of_ray hg (i + 1)
  have hsω : s ≤ ω e := by
    have : (s : ℝ) ≤ (ω e : ℝ) := by linarith only [hs, ht, hδ]
    exact_mod_cast this
  have heW' : (e : Sym2 (ℤ × ℤ)) ∈ W'.edges := by
    have := PartB.Transfer.edge_mem_of_getVert W' (i := i) (by omega)
    rwa [hW'g i (by omega), hW'g (i + 1) le_rfl, hei] at this
  rw [hJ (h + 1), Set.mem_ofPred_eq]
  refine ⟨g (i + 1), W', ?_⟩
  refine Filter.Tendsto.frequently hz (Filter.Eventually.frequently ?_)
  filter_upwards [hgz (i + 1)] with k hk
  obtain ⟨p, hp, hplen, hpg⟩ := hk
  obtain ⟨hprescr, hdel⟩ := hzW k
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨px, hpx, hlenx, hagx⟩ := hprescr x hx
    obtain ⟨h1, h2, h3⟩ := levelLowered_prescribed hω hsω x.2 W W' hW'len hW'g hei p hp hplen hpg
      px hpx hlenx hagx
    exact ⟨px, h1, h2, h3⟩
  · have hpath := Glue.isPath_of_isGeodesic hpos hp
    have hmem : (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
      have := PartB.Transfer.edge_mem_of_getVert p (i := i) (by omega)
      rwa [hpg i (by omega), hpg (i + 1) le_rfl, hei] at this
    have hgeo' := PartB.Transfer.isGeodesic_update_of_mem_edges hsω hpath hp hmem
    have hT' : (passageTime (Function.update ω e s) a (z k) : ℝ) =
        (passageTime ω a (z k) : ℝ) - ((ω e : ℝ) - s) := by
      rw [← hgeo', PartB.Transfer.walkCost_update_eq_of_mem_edges hpath hmem, hp]
    have hsub : {f | f ∈ W.edges} ⊆ {f | f ∈ W'.edges} :=
      levelLowered_edges_subset hgW (fun l hl => hW'g l (by omega)) (by omega)
    calc ENNReal.ofReal ((passageTime (Function.update ω e s) a (z k) : ℝ) + ((h + 1 : ℤ) : ℝ) * δ)
        ≤ ENNReal.ofReal ((passageTime ω a (z k) : ℝ) + (h : ℝ) * δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          linarith only [hT', hs, ht]
      _ ≤ deletedPassageTime ω {f | f ∈ W.edges} v (z k) := hdel
      _ ≤ deletedPassageTime ω {f | f ∈ W'.edges} v (z k) := deletedPassageTime_mono ω hsub v _
      _ ≤ _ := levelLowered_deleted_le_update _ heW' v _

end AhlbergHoffman.A2.Prescribed
