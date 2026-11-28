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
public import AhlbergHoffman.R418.Trap.Walk

/-!
# A prefix limit of simple geodesics is a simple ray

Source: Part I, Section 7 ("Their simple geodesics from every root have lengths tending to infinity. Finite branching gives a subsequential limit in every finite prefix. The resulting ray ...").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **A prefix limit of simple geodesics is a simple ray** (Part I, Section 7). If `p n` are geodesic walks that are paths
from `x` to sites `z n` tending to infinity, there is an injective ray `g` from `x` such that for every `k` its first
`k` steps agree with those of `p n` for infinitely many `n`. -/
theorem exists_injective_isRay_of_isPath_isGeodesic (ω : Config) (x : ℤ × ℤ) (z : ℕ → ℤ × ℤ)
    (hz : Tendsto z atTop cofinite) (p : ∀ n, grid.Walk x (z n)) (hpath : ∀ n, (p n).IsPath)
    (hgeo : ∀ n, IsGeodesic ω (p n)) :
    ∃ g ∈ rays ω x, Function.Injective g ∧ ∀ k : ℕ, ∃ᶠ n in atTop, ∀ j ≤ k, (p n).getVert j = g j := by
  classical
  -- the vertex sequences of the walks lie in the compact rooted path space, so they have a cluster point `h`
  have hmem : ∀ n, (fun i => (p n).getVert i) ∈ R418.Trap.pathBox x := fun n =>
    R418.Trap.getVert_mem_pathBox (p n)
  obtain ⟨h, -, hc⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt_of_frequently
    (l := atTop) (f := fun n i => (p n).getVert i) (Frequently.of_forall hmem)
  -- the walks are eventually longer than any `k`, since only finitely many sites lie within distance `k` of `x`
  have hlen : ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ (p n).length := by
    intro k
    have hfin : {y : ℤ × ℤ | |y.1 - x.1| ≤ k ∧ |y.2 - x.2| ≤ k}.Finite := by
      have : {y : ℤ × ℤ | |y.1 - x.1| ≤ k ∧ |y.2 - x.2| ≤ k} =
          Icc (x.1 - k) (x.1 + k) ×ˢ Icc (x.2 - k) (x.2 + k) := by
        ext y
        simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
        omega
      rw [this]
      exact (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    filter_upwards [hz.eventually hfin.compl_mem_cofinite] with n hn
    by_contra hlt
    rw [not_le] at hlt
    refine hn ?_
    obtain ⟨hb1, hb2⟩ : |((p n).getVert (p n).length).1 - x.1| ≤ ((p n).length : ℤ) ∧
        |((p n).getVert (p n).length).2 - x.2| ≤ ((p n).length : ℤ) := hmem n (p n).length (mem_univ _)
    rw [SimpleGraph.Walk.getVert_length] at hb1 hb2
    refine ⟨?_, ?_⟩ <;> omega
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, R418.Trap.Agree k (fun i => (p n).getVert i) h := fun k =>
    R418.Trap.frequently_agree_of_mapClusterPt hc k
  have hboth : ∀ k : ℕ, ∃ n, R418.Trap.Agree k (fun i => (p n).getVert i) h ∧
      k ≤ (p n).length := fun k => ((hfreq k).and_eventually (hlen k)).exists
  refine ⟨h, ?_, ?_, fun k => hfreq k⟩
  · -- every finite segment of `h` is a segment of one of the geodesics
    refine R418.Trap.mem_rays_of_approx fun k => ?_
    obtain ⟨n, hn, hl⟩ := hboth k
    exact ⟨z n, p n, hgeo n, hl, hn⟩
  · -- injectivity: two indices are both visited by a single path
    intro i j hij
    obtain ⟨n, hn, hl⟩ := hboth (max i j)
    have hi := hn i (le_max_left _ _)
    have hj := hn j (le_max_right _ _)
    exact (hpath n).getVert_injOn (le_trans (le_max_left _ _) hl) (le_trans (le_max_right _ _) hl)
      (show (p n).getVert i = (p n).getVert j from hi.trans (hij.trans hj.symm))

end AhlbergHoffman.Ordinary
