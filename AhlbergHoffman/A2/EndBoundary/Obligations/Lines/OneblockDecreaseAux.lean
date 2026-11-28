/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.EscapeHitAux
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments

/-!
# Helpers: segments of an injective bigeodesic and lowering one of its edges

Part IV, Section 2.1 (the decrease step of `lem:oneblock`). Pathwise facts about
the segments `q[a, b]` of an injective bigeodesic `q` when the weight of one edge `{q_c, q_{c+1}}` is lowered:

* `oneblockDec_bigeodesic_update`: the line stays a bigeodesic;
* `oneblockDec_walkCost_segment`: the cost of the segment walk is `lineSegmentCost`;
* `oneblockDec_lineSegmentCost_update`: a segment containing the edge loses exactly the saving;
* `oneblockDec_lineSegmentCost_add`: additivity of `lineSegmentCost`.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

theorem oneblockDec_edge_injective {q : ℤ → ℤ × ℤ} (hinj : Function.Injective q) :
    Function.Injective (fun i : ℤ => s(q i, q (i + 1))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact hinj h.1
  · have := hinj h.1
    have := hinj h.2
    omega

/-- The segment walk of an injective bigeodesic is a path. -/
theorem oneblockDec_segment_path {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) (a b : ℤ) (hab : a ≤ b) :
    (PartC.RowVelocity.segment hbi a b hab).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, PartC.RowVelocity.segment, SimpleGraph.Walk.support_copy,
    Glue.support_rayPrefix]
  exact List.nodup_range.map_on (by
    intro i _ j _ hij
    have := hinj hij
    omega)

/-- The vertices of the segment walk are the `q t`, `a ≤ t ≤ b`. -/
theorem oneblockDec_segment_support {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (a b : ℤ) (hab : a ≤ b) {v : ℤ × ℤ} (hv : v ∈ (PartC.RowVelocity.segment hbi a b hab).support) :
    ∃ t : ℤ, a ≤ t ∧ t ≤ b ∧ q t = v := by
  rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
  obtain ⟨n, hn, hnl⟩ := hv
  rw [PartC.RowVelocity.segment_length] at hnl
  refine ⟨a + n, by omega, by omega, ?_⟩
  rw [← hn, PartC.RowVelocity.segment_getVert hbi a b hab (by omega)]

/-- A segment `q[a, b]`, `a ≤ c < b`, contains the edge `{q_c, q_{c+1}}`. -/
theorem oneblockDec_segment_contains {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    {e : Edge} {c a b : ℤ} (he : s(q c, q (c + 1)) = (e : Sym2 (ℤ × ℤ))) (hac : a ≤ c) (hcb : c < b) :
    (e : Sym2 (ℤ × ℤ)) ∈ (PartC.RowVelocity.segment hbi a b (by omega)).edges := by
  rw [← he, SimpleGraph.Walk.mk_mem_edges_iff_exists]
  refine ⟨(c - a).toNat, ?_, ?_⟩
  · rw [PartC.RowVelocity.segment_length]; omega
  · rw [PartC.RowVelocity.segment_getVert hbi a b (by omega) (by omega),
      PartC.RowVelocity.segment_getVert hbi a b (by omega) (by omega)]
    congr 2 <;> omega

/-- Lowering the weight of an edge of an injective bigeodesic keeps it a bigeodesic. -/
theorem oneblockDec_bigeodesic_update {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) {e : Edge} {r : ℝ≥0} (hr : r ≤ ω e) {c : ℤ}
    (hec : s(q c, q (c + 1)) = (e : Sym2 (ℤ × ℤ))) :
    IsBigeodesic (Function.update ω e r) q := by
  intro a
  have hray : (fun k : ℕ => q (a + k)) ∈ rays (Function.update ω e r) (q a) := by
    apply R418.Trap.mem_rays_of_approx
    intro k
    let u := min a c
    let v := max (a + k) (c + 1)
    have huv : u ≤ v := by dsimp [u, v]; omega
    let p := PartC.RowVelocity.segment hbi u v huv
    have hp : IsGeodesic (Function.update ω e r) p :=
      PartB.Transfer.isGeodesic_update_of_mem_edges hr
        (oneblockDec_segment_path hbi hinj u v huv) (PartC.RowVelocity.segment_isGeodesic hbi u v huv)
        (oneblockDec_segment_contains hbi hec (by dsimp [u]; omega) (by dsimp [v]; omega))
    have hstart : (p.drop (a - u).toNat).getVert 0 = q a := by
      rw [SimpleGraph.Walk.getVert_zero,
        PartC.RowVelocity.segment_getVert hbi u v huv (by dsimp [u, v]; omega)]
      congr 1
      dsimp [u]
      omega
    have hstart' : p.getVert (a - u).toNat = q a := by
      simpa only [SimpleGraph.Walk.drop_getVert, Nat.add_zero] using hstart
    refine ⟨q v, ((p.drop (a - u).toNat).copy hstart' rfl), ?_, ?_, ?_⟩
    · exact PartC.RowVelocity.geodesic_copy _ _ (R418.Trap.isGeodesic_drop hp _)
    · simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, p,
        PartC.RowVelocity.segment_length]
      dsimp [u, v]
      omega
    · intro l hl
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
      rw [PartC.RowVelocity.segment_getVert hbi u v huv (by dsimp [u, v]; omega)]
      congr 1
      dsimp [u]
      omega
  exact hray.2

/-- The cost of the segment walk of the line `q` is `lineSegmentCost`, for every configuration. -/
theorem oneblockDec_walkCost_segment (ω₁ : Config) {ω : Config} {q : ℤ → ℤ × ℤ}
    (hbi : IsBigeodesic ω q) (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (a b : ℤ) (hab : a ≤ b) :
    (walkCost ω₁ (PartC.RowVelocity.segment hbi a b hab) : ℝ) = lineSegmentCost ω₁ q hq a b := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (b - a).toNat = n := ⟨_, rfl⟩
  have hb : b = a + n := by omega
  subst hb
  unfold PartC.RowVelocity.segment
  rw [Glue.walkCost_copy]
  unfold Glue.rayPrefix
  rw [Glue.walkCost_copy, hn, escapeHit_walkCost_raySegment, escapeHit_lineSegmentCost_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  apply Subtype.ext
  simp [add_assoc]

/-- Additivity of the segment cost. -/
theorem oneblockDec_lineSegmentCost_add (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) {i k j : ℤ} (hik : i ≤ k) (hkj : k ≤ j) :
    lineSegmentCost ω q hq i k + lineSegmentCost ω q hq k j = lineSegmentCost ω q hq i j := by
  unfold lineSegmentCost
  rw [← Finset.Ico_union_Ico_eq_Ico hik hkj, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive i k j)]

/-- A segment containing the lowered edge loses exactly the saving. -/
theorem oneblockDec_lineSegmentCost_update (ω : Config) {q : ℤ → ℤ × ℤ}
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hinj : Function.Injective q) {e : Edge} (r : ℝ≥0) {c : ℤ}
    (hec : (e : Sym2 (ℤ × ℤ)) = s(q c, q (c + 1))) {i j : ℤ} (hic : i ≤ c) (hcj : c < j) :
    lineSegmentCost (Function.update ω e r) q hq i j =
      lineSegmentCost ω q hq i j - ((ω e : ℝ) - r) := by
  have hc : c ∈ Finset.Ico i j := Finset.mem_Ico.2 ⟨hic, hcj⟩
  have h1 : (⟨s(q c, q (c + 1)), hq c⟩ : Edge) = e := Subtype.ext hec.symm
  have h2 : ∑ k ∈ (Finset.Ico i j).erase c,
      ((Function.update ω e r ⟨s(q k, q (k + 1)), hq k⟩ : ℝ≥0) : ℝ) =
      ∑ k ∈ (Finset.Ico i j).erase c, ((ω ⟨s(q k, q (k + 1)), hq k⟩ : ℝ≥0) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkc : k ≠ c := Finset.ne_of_mem_erase hk
    have hne : (⟨s(q k, q (k + 1)), hq k⟩ : Edge) ≠ e := by
      intro h
      apply hkc
      apply oneblockDec_edge_injective hinj
      have := congrArg Subtype.val h
      simpa only [hec] using this
    rw [Function.update_of_ne hne]
  unfold lineSegmentCost
  rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ hc, h2, h1, Function.update_self]
  ring

end AhlbergHoffman.A2.EndBoundary
