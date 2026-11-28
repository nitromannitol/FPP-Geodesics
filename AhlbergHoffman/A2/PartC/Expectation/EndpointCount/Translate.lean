/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Prefixes
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Counting

/-! # Canonical merger vertices on translated finite geodesics -/

@[expose] public section

open MeasureTheory Filter Set SimpleGraph
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_exists_rooted_walk {ω : Config} {a b : ℤ × ℤ}
    (p : grid.Walk a b) (hp : IsGeodesic ω p) :
    ∃ q : grid.Walk 0 (b - a), IsGeodesic (latticeShift a ω) q ∧
      ∀ n, p.getVert n = q.getVert n + a := by
  let e := Bridge.walkEquivOfIso (Bridge.shiftIso a) 0 (b - a)
  have h0 : Bridge.shiftIso a 0 = a := zero_add a
  have hb : Bridge.shiftIso a (b - a) = b := sub_add_cancel b a
  let p' : grid.Walk (Bridge.shiftIso a 0) (Bridge.shiftIso a (b - a)) :=
    p.copy h0.symm hb.symm
  let q := e.symm p'
  have heq : e q = p' := Equiv.apply_symm_apply e p'
  have hp' : IsGeodesic ω p' := by
    unfold IsGeodesic at hp ⊢
    rw [Glue.walkCost_copy]
    simpa only [h0, hb] using hp
  refine ⟨q, (isGeodesic_latticeShift_iff a ω q).mpr (heq ▸ hp'), fun n => ?_⟩
  have hv := congrArg (fun t => t.getVert n) heq
  have hleft : (e q).getVert n = q.getVert n + a := Walk.getVert_map _ q n
  have hright : p'.getVert n = p.getVert n := Walk.getVert_copy p n _ _
  exact hright.symm.trans (hv.symm.trans hleft)

theorem expectationEnd_merger_on_prefix {ω : Config} {a b : ℤ × ℤ}
    (p : grid.Walk a b) (hp : IsGeodesic ω p)
    (G : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R : Fin 6 → Config → ℕ → ℤ × ℤ) (left : Fin 6 → ℤ × ℤ)
    {m K : ℕ} (hprefix : latticeShift a ω ∈ expectationEnd_prefixEvent G R m K)
    (hfar : (K : ℤ) ≤ max |(b - a).1| |(b - a).2|)
    {α : Fin 5} (hminor : α ≠ 2)
    (hwedge : ω ∈ expectationEnd_wedgeEvent (R α.castSucc) (R α.succ) a (b - a))
    (hcov : ∀ s, G s (latticeShift a ω) 0 = fun n => G s ω a n - a)
    (hmerger : ∀ s, ∃ n ≤ m, G s ω a n = left s) :
    ∃ s : Fin 6, ∃ n ≤ m, p.getVert n = left s := by
  obtain ⟨q, hq, heq⟩ := expectationEnd_exists_rooted_walk p hp
  obtain ⟨s, hs⟩ := hprefix (b - a) hfar α hminor hwedge q hq
  obtain ⟨n, hn, hm⟩ := hmerger s
  refine ⟨s, n, hn, ?_⟩
  rw [heq n, hs n hn, congrFun (hcov s) n, hm, sub_add_cancel]

end AhlbergHoffman.A2.PartC
