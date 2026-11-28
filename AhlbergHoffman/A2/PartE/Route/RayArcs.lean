/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Basic
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Obligations.EndpointFlow
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Cyclic arcs of rays from one root

* `isClosed_arc`: the closed cyclic arc of rays from one root between two distinct rays is closed
  in the prefix topology.
* `endsLT_trans_endsLE`: mirror transitivity of the cut order (strict then non-strict).
* `endsLE_interval_eq_arc`: for rays `p ⪯ q` from one root, the `⪯`-interval is the cyclic arc;
  the pointwise form is `rayArcs_endsLE_interval_iff`, which needs no ray hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.CornerFlux

namespace AhlbergHoffman.A2.PartE

/-! ### Cyclic order lemmas -/

/-- `Coalesce` is reflexive. -/
theorem rayArcs_coalesce_refl (g : Ray) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩

/-- A ray from `x` is a ray from its own initial vertex. -/
theorem rayArcs_mem_rays_self {ω : Config} {x : Vertex} {g : Ray} (hg : g ∈ rays ω x) :
    g ∈ rays ω (g 0) := by
  have h0 : g 0 = x := hg.1
  rw [h0]
  exact hg

/-- From `(E, p, q)` and `(p, k, q)` the ray `k` follows `p` in the order cut at `E`. -/
theorem rayArcs_ccw_left {E p k q : Ray} (hEpq : EndsCCW E p q) (hpkq : EndsCCW p k q) :
    EndsCCW E p k :=
  (PartA.endsCCW_trans hpkq hEpq.rotate).rotate.rotate

/-- From `(E, p, q)` and `(p, k, q)` the ray `k` precedes `q` in the order cut at `E`. -/
theorem rayArcs_ccw_right {E p k q : Ray} (hEpq : EndsCCW E p q) (hpkq : EndsCCW p k q) :
    EndsCCW E k q :=
  (PartA.endsCCW_trans hEpq.rotate.rotate hpkq.rotate.rotate).rotate

/-- `(E, p, k)` and `(E, k, q)` give `(p, k, q)`. -/
theorem rayArcs_ccw_mid {E p k q : Ray} (hEpk : EndsCCW E p k) (hEkq : EndsCCW E k q) :
    EndsCCW p k q :=
  (PartA.endsCCW_trans hEkq.rotate hEpk.rotate.rotate).rotate.rotate

/-- For strict order cut at `E`, `F ≺ σ ≺ F'` gives `(F, σ, F')`. -/
theorem rayArcs_ccw_of_endsLT_endsLT {E F σ F' : Ray} (h₁ : PartD.EndsLT E F σ)
    (h₂ : PartD.EndsLT E σ F') : EndsCCW F σ F' := by
  rcases h₁ with ⟨hFE, hσE⟩ | h₁
  · rcases h₂ with ⟨hσE', -⟩ | h₂
    · exact absurd hσE' hσE
    · exact PartD.flowOrd_first (PartA.coalesce_symmetric hFE) h₂
  · rcases h₂ with ⟨hσE', -⟩ | h₂
    · exact (PartA.not_endsCCW_same (PartD.flowOrd_third hσE' h₁)).elim
    · exact (PartA.endsCCW_trans h₂.rotate h₁.rotate.rotate).rotate.rotate

/-- For `F ≺ F'` in the order cut at `E` and `(E, F', G)`, the end `G` is exterior: `(F', G, F)`. -/
theorem rayArcs_ccw_exterior {E F F' G : Ray} (h₁ : PartD.EndsLT E F F')
    (h₂ : EndsCCW E F' G) : EndsCCW F' G F := by
  rcases h₁ with ⟨hFE, -⟩ | h₁
  · exact (PartD.flowOrd_first (PartA.coalesce_symmetric hFE) h₂).rotate
  · exact PartA.endsCCW_trans h₂.rotate h₁.rotate.rotate

/-! ### S0 -/

/-- S0a: closed cyclic arcs of rays from one root are closed in the prefix topology. -/
theorem isClosed_arc {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {a b : Ray}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hab : a ≠ b) :
    IsClosed {k | k ∈ rays ω x ∧ (Coalesce k a ∨ Coalesce k b ∨ EndsCCW a k b)} := by
  refine IsSeqClosed.isClosed ?_
  intro s g hs hlim
  have hsr : ∀ n, s n ∈ rays ω x := fun n => (hs n).1
  have hgr : g ∈ rays ω x :=
    (isCompact_rays' ω x).isClosed.mem_of_tendsto hlim (Eventually.of_forall hsr)
  refine ⟨hgr, ?_⟩
  have hnot := not_endsCCW_of_limit_of_mem_Icc hω ha hb hgr hsr hlim (fun n => (hs n).2)
  rcases mem_Icc_of_not_endsCCW hω ha hb hgr hab hnot with h | h | h
  · rw [h]
    exact Or.inl (rayArcs_coalesce_refl a)
  · rw [h]
    exact Or.inr (Or.inl (rayArcs_coalesce_refl b))
  · exact Or.inr (Or.inr h)

/-- Mixed transitivity of the cut order: `EndsLT E g h` and `EndsLE E h k` give `EndsLT E g k`
(the mirror of `PartD.EndsLE.trans_endsLT`). -/
theorem endsLT_trans_endsLE {E g h k : Ray} (h₁ : PartD.EndsLT E g h) (h₂ : PartD.EndsLE E h k) :
    PartD.EndsLT E g k := by
  rcases h₁ with ⟨hgE, hhE⟩ | h₁
  · refine Or.inl ⟨hgE, fun hkE => ?_⟩
    rcases h₂ with h₂ | h₂ | h₂
    · exact hhE (PartA.coalesce_trans h₂ hkE)
    · exact hhE h₂
    · exact PartA.not_endsCCW_same (PartD.flowOrd_third hkE h₂)
  · rcases h₂ with h₂ | h₂ | h₂
    · exact Or.inr (PartD.flowOrd_third h₂ h₁)
    · exact (PartA.not_endsCCW_same (PartD.flowOrd_third h₂ h₁)).elim
    · exact Or.inr (PartB.B09.endsCCW_trans_cut h₁ h₂)

/-- The `⪯`-interval of `p ⪯ q` is the cyclic arc, pointwise and without hypotheses on the rays. -/
theorem rayArcs_endsLE_interval_iff {E p q k : Ray} (hpq : PartD.EndsLE E p q) :
    (PartD.EndsLE E p k ∧ PartD.EndsLE E k q) ↔
      (Coalesce k p ∨ Coalesce k q ∨ EndsCCW p k q) := by
  by_cases hpE : Coalesce p E
  · constructor
    · rintro ⟨-, hkq⟩
      rcases hkq with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (PartA.coalesce_trans h (PartA.coalesce_symmetric hpE))
      · exact Or.inr (Or.inr (PartD.flowOrd_first (PartA.coalesce_symmetric hpE) h))
    · intro h
      refine ⟨Or.inr (Or.inl hpE), ?_⟩
      rcases h with h | h | h
      · exact Or.inr (Or.inl (PartA.coalesce_trans h hpE))
      · exact Or.inl h
      · exact Or.inr (Or.inr (PartD.flowOrd_first hpE h))
  by_cases hpq' : Coalesce p q
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 : PartD.EndsLE E k p := PartD.flowOrd_endsLE_right (PartA.coalesce_symmetric hpq') h2
      exact Or.inl (PartA.coalesce_symmetric (PartD.coalesce_of_endsLE_of_endsLE h1 h3))
    · intro h
      rcases h with h | h | h
      · exact ⟨Or.inl (PartA.coalesce_symmetric h),
          PartD.flowOrd_endsLE_right hpq' (Or.inl h)⟩
      · exact ⟨Or.inl (PartA.coalesce_trans hpq' (PartA.coalesce_symmetric h)), Or.inl h⟩
      · exact (PartA.not_endsCCW_same
          (PartD.flowOrd_third (PartA.coalesce_symmetric hpq') h)).elim
  have hEpq : EndsCCW E p q := by
    rcases hpq with h | h | h
    · exact absurd h hpq'
    · exact absurd h hpE
    · exact h
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1 | h1
    · exact Or.inl (PartA.coalesce_symmetric h1)
    · exact absurd h1 hpE
    · rcases h2 with h2 | h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact (PartA.not_endsCCW_same (PartD.flowOrd_third h2 h1)).elim
      · exact Or.inr (Or.inr (rayArcs_ccw_mid h1 h2))
  · intro h
    rcases h with h | h | h
    · exact ⟨Or.inl (PartA.coalesce_symmetric h),
        Or.inr (Or.inr (PartD.flowOrd_second (PartA.coalesce_symmetric h) hEpq))⟩
    · exact ⟨Or.inr (Or.inr (PartD.flowOrd_third (PartA.coalesce_symmetric h) hEpq)), Or.inl h⟩
    · exact ⟨Or.inr (Or.inr (rayArcs_ccw_left hEpq h)), Or.inr (Or.inr (rayArcs_ccw_right hEpq h))⟩

/-- S0b: for interior rays ordered by `⪯`, the `⪯`-interval is the cyclic arc. -/
theorem endsLE_interval_eq_arc {ω : Config} {x : Vertex} {E p q : Ray} (hpq : PartD.EndsLE E p q) :
    {k | k ∈ rays ω x ∧ PartD.EndsLE E p k ∧ PartD.EndsLE E k q} =
      {k | k ∈ rays ω x ∧ (Coalesce k p ∨ Coalesce k q ∨ EndsCCW p k q)} := by
  exact Set.ext fun k => and_congr_right fun _ => rayArcs_endsLE_interval_iff hpq

/-! ### S6a -/

end AhlbergHoffman.A2.PartE
