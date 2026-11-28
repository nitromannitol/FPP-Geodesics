/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.Infra.RayGlue

/-!
# Helpers for the restore step of the collection lemma

Helpers for `prefix_eq_of_level_witness_update` (Part III, Section 2).

* two rays from a root in a configuration with unique finite geodesics that use the same edge share the
  prefix through it (`levelRestored_prefix_eq`);
* a minimizing walk from `a` through a fixed edge reaches the edge by one of two fixed geodesics, so the
  index of the edge is bounded (`levelRestored_index_le`);
* if the output witness ray avoids the edge, restoring the input weight keeps the prescribed paths, the
  passage time to late terminals and the deleted distance (`levelRestored_frequently_of_avoids`).
-/

public section

open Filter NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- Raising the configuration pointwise raises the deleted passage time. -/
theorem levelRestored_deletedPassageTime_mono (ω ω' : Config) (hle : ∀ f, ω' f ≤ ω f)
    (E : Set (Sym2 (ℤ × ℤ))) (v z : ℤ × ℤ) :
    deletedPassageTime ω' E v z ≤ deletedPassageTime ω E v z :=
  le_iInf₂ fun p hp => (deletedPassageTime_le_walkCost ω' E p hp).trans
    (ENNReal.coe_le_coe.2 (R418.Trap.walkCost_mono hle p))

/-- An edge of a walk is the edge between two consecutive vertices. -/
theorem levelRestored_exists_index_of_mem_edges {u v : ℤ × ℤ} {p : grid.Walk u v}
    {f : Sym2 (ℤ × ℤ)} (hf : f ∈ p.edges) :
    ∃ j < p.length, s(p.getVert j, p.getVert (j + 1)) = f := by
  induction f using Sym2.ind with
  | _ x y => exact (SimpleGraph.Walk.mk_mem_edges_iff_exists p).1 hf

/-- With unique finite geodesics, two geodesics from `a` that are at the same site at indices `j` and `k`
have `j = k`. -/
theorem levelRestored_index_eq {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {a y z : ℤ × ℤ}
    {p : grid.Walk a y} {q : grid.Walk a z} (hp : IsGeodesic ω p) (hq : IsGeodesic ω q) {j k : ℕ}
    (hj : j ≤ p.length) (hk : k ≤ q.length) (h : p.getVert j = q.getVert k) : j = k := by
  have h1 : IsGeodesic ω ((p.take j).copy rfl h) := by
    have := R418.Trap.isGeodesic_take hp j
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this, h]
  have heq := (hu _ _).unique h1 (R418.Trap.isGeodesic_take hq k)
  have hl := congrArg SimpleGraph.Walk.length heq
  simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length] at hl
  omega

/-- A geodesic from `a` that passes through the edge `s(u, w)` at index `j` has `j` bounded by the lengths
of the two geodesics from `a` to `u` and to `w`. -/
theorem levelRestored_index_le {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {a u w : ℤ × ℤ}
    {πu : grid.Walk a u} {πw : grid.Walk a w} (hπu : IsGeodesic ω πu) (hπw : IsGeodesic ω πw)
    {z : ℤ × ℤ} {γ : grid.Walk a z} (hγ : IsGeodesic ω γ) {j : ℕ} (hj : j < γ.length)
    (hedge : s(γ.getVert j, γ.getVert (j + 1)) = s(u, w)) : j ≤ max πu.length πw.length := by
  rcases Sym2.eq_iff.1 hedge with ⟨h1, -⟩ | ⟨h1, -⟩
  · have := levelRestored_index_eq hu hγ hπu hj.le le_rfl (h1.trans (πu.getVert_length).symm)
    omega
  · have := levelRestored_index_eq hu hγ hπw hj.le le_rfl (h1.trans (πw.getVert_length).symm)
    omega

/-- Two rays from a root, in a configuration with unique finite geodesics, whose steps `i` and `i'` use the
same edge, agree through the end of the step `i`. -/
theorem levelRestored_prefix_eq {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {a : ℤ × ℤ} {g g' : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω a) (hg' : g' ∈ rays ω a) {i i' : ℕ}
    (h : s(g' i', g' (i' + 1)) = s(g i, g (i + 1))) : ∀ l ≤ i + 1, g' l = g l := by
  obtain ⟨hg'0, hadj', hgeo'⟩ := hg'
  subst hg'0
  have hp : IsGeodesic ω (Glue.rayPrefix g' hadj' (i' + 1)) :=
    Glue.isGeodesic_rayPrefix hadj' hgeo' _
  have hpv : ∀ l ≤ i' + 1, (Glue.rayPrefix g' hadj' (i' + 1)).getVert l = g' l :=
    fun l hl => R418.Trap.getVert_rayPrefix g' hadj' hl
  have hlen : (Glue.rayPrefix g' hadj' (i' + 1)).length = i' + 1 := Glue.length_rayPrefix _ _ _
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hii, hag⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hu hp hg (j := i' + 1) (m := i + 1)
      hlen.ge ((hpv _ le_rfl).trans h2)
    intro l hl
    rw [← hpv l (by omega)]
    exact hag l (by omega)
  · obtain ⟨hii, -⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hu hp hg (j := i') (m := i + 1)
      (by omega) ((hpv _ (by omega)).trans h1)
    obtain ⟨hii', -⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hu hp hg (j := i' + 1) (m := i)
      hlen.ge ((hpv _ le_rfl).trans h2)
    omega

/-- A geodesic `q` from `x` through `a` that begins with the prescribed path `xa` followed by `W`, whose
tail from `a` is a geodesic `p` avoiding the edge `f`, avoids `f` when `f` is off `xa`. -/
theorem levelRestored_not_mem_edges_of_prefix {ω : Config}
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x a b z : ℤ × ℤ}
    (xa : grid.Walk x a) (W : grid.Walk a b) {q : grid.Walk x z} (hq : IsGeodesic ω q)
    (hlen : (xa.append W).length < q.length)
    (hag : ∀ l ≤ (xa.append W).length, q.getVert l = (xa.append W).getVert l)
    {p : grid.Walk a z} (hp : IsGeodesic ω p) {f : Sym2 (ℤ × ℤ)} (hfx : f ∉ xa.edges)
    (hfp : f ∉ p.edges) : f ∉ q.edges := by
  have happ : (xa.append W).length = xa.length + W.length := SimpleGraph.Walk.length_append _ _
  have hvert : ∀ l ≤ xa.length, q.getVert l = xa.getVert l := by
    intro l hl
    rw [hag l (by omega), SimpleGraph.Walk.getVert_append']
    simp only [hl, ↓reduceIte]
  have hqn : q.getVert xa.length = a := by
    rw [hvert _ le_rfl, SimpleGraph.Walk.getVert_length]
  have hd : IsGeodesic ω ((q.drop xa.length).copy hqn rfl) := by
    have := R418.Trap.isGeodesic_drop hq xa.length
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this, hqn]
  have hdp : (q.drop xa.length).copy hqn rfl = p := (hu a z).unique hd hp
  have hdrop : (q.drop xa.length).edges = p.edges := by
    have := congrArg SimpleGraph.Walk.edges hdp
    rwa [SimpleGraph.Walk.edges_copy] at this
  have hedges : q.edges = (q.take xa.length).edges ++ (q.drop xa.length).edges := by
    have := congrArg SimpleGraph.Walk.edges (SimpleGraph.Walk.append_take_drop_eq q xa.length)
    rw [SimpleGraph.Walk.edges_append] at this
    exact this.symm
  have htake : f ∉ (q.take xa.length).edges := by
    intro hmem
    obtain ⟨j, hj, hjf⟩ := levelRestored_exists_index_of_mem_edges hmem
    have hjn : j < xa.length := by
      rw [SimpleGraph.Walk.take_length] at hj
      omega
    rw [SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert,
      min_eq_right hjn.le, min_eq_right hjn, hvert j hjn.le, hvert (j + 1) hjn] at hjf
    exact hfx (hjf ▸ PartB.Transfer.edge_mem_of_getVert xa hjn)
  intro hmem
  rw [hedges, List.mem_append, hdrop] at hmem
  exact hmem.elim htake hfp

/-- **The restored configuration inherits the witness when the output ray avoids the edge.** If the output
ray `g'` never uses the edited edge `e = s(u, w)`, the late output geodesics from `a` avoid `e`; then the
prescribed paths, the passage time to the terminals and the deleted distance persist when the weight of `e`
is restored upward. -/
theorem levelRestored_frequently_of_avoids (ω : Config) (F : Filter (ℤ × ℤ)) (δ : ℝ) (a : ℤ × ℤ)
    (L : List (Σ u : ℤ × ℤ, grid.Walk u a)) (v : ℤ × ℤ) (h : ℤ) (e : Edge) (s : NNReal)
    (hs : s ≤ ω e) (hω' : IsMetricConfig (Function.update ω e s))
    (heL : ∀ x ∈ L, (e : Sym2 (ℤ × ℤ)) ∉ x.2.edges) (u w : ℤ × ℤ)
    (huw : s(u, w) = (e : Sym2 (ℤ × ℤ))) (a'' : ℤ × ℤ) (W' : grid.Walk a a'')
    (z' : ℕ → ℤ × ℤ) (hz' : Tendsto z' atTop F)
    (hzW' : ∀ k, (∀ x ∈ L, ∃ p : grid.Walk x.1 (z' k), IsGeodesic (Function.update ω e s) p ∧
        (x.2.append W').length < p.length ∧
        ∀ l ≤ (x.2.append W').length, p.getVert l = (x.2.append W').getVert l) ∧
      ENNReal.ofReal ((passageTime (Function.update ω e s) a (z' k) : ℝ) +
        ((h + 1 : ℤ) : ℝ) * δ) ≤
        deletedPassageTime (Function.update ω e s) {f | f ∈ W'.edges} v (z' k))
    (g' : ℕ → ℤ × ℤ)
    (hg'z : ∀ m : ℕ, ∀ᶠ k in atTop, ∃ p : grid.Walk a (z' k),
      IsGeodesic (Function.update ω e s) p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = g' l)
    (hno : ∀ j : ℕ, s(g' j, g' (j + 1)) ≠ (e : Sym2 (ℤ × ℤ))) :
    ∃ᶠ z in F, (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧ (x.2.append W').length < p.length ∧
        ∀ l ≤ (x.2.append W').length, p.getVert l = (x.2.append W').getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + ((h + 1 : ℤ) : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W'.edges} v z := by
  have hu := hω'.2.2
  have hle : ∀ f, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hf : f = e
    · subst hf
      simpa only [Function.update_self] using hs
    · rw [Function.update_of_ne hf]
  obtain ⟨πu, hπu⟩ := (hu a u).exists
  obtain ⟨πw, hπw⟩ := (hu a w).exists
  have hev : ∀ᶠ k in atTop, (∀ x ∈ L, ∃ p : grid.Walk x.1 (z' k), IsGeodesic ω p ∧
        (x.2.append W').length < p.length ∧
        ∀ l ≤ (x.2.append W').length, p.getVert l = (x.2.append W').getVert l) ∧
      ENNReal.ofReal ((passageTime ω a (z' k) : ℝ) + ((h + 1 : ℤ) : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W'.edges} v (z' k) := by
    filter_upwards [hg'z (max πu.length πw.length + 1)] with k hk
    obtain ⟨p, hp, hplen, hpag⟩ := hk
    have hpe : (e : Sym2 (ℤ × ℤ)) ∉ p.edges := by
      intro hmem
      rw [← huw] at hmem
      obtain ⟨j, hj, hjeq⟩ := levelRestored_exists_index_of_mem_edges hmem
      have hjB := levelRestored_index_le hu hπu hπw hp hj hjeq
      apply hno j
      rw [← hpag j (by omega), ← hpag (j + 1) (by omega), hjeq, huw]
    obtain ⟨hL, hdel⟩ := hzW' k
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨q, hq, hlen, hag⟩ := hL x hx
      have hqe := levelRestored_not_mem_edges_of_prefix hu x.2 W' hq hlen hag hp (heL x hx) hpe
      exact ⟨q, PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs hq hqe, hlen, hag⟩
    · have hT : passageTime ω a (z' k) ≤ passageTime (Function.update ω e s) a (z' k) :=
        calc passageTime ω a (z' k) ≤ walkCost ω p := Glue.passageTime_le ω p
          _ = walkCost (Function.update ω e s) p :=
            (PartB.Transfer.walkCost_update_eq_of_not_mem_edges p hpe).symm
          _ = _ := hp
      have hT' := NNReal.coe_le_coe.2 hT
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (hdel.trans (levelRestored_deletedPassageTime_mono ω _ hle _ v (z' k)))
      linarith only [hT']
  exact hz'.frequently hev.frequently

end AhlbergHoffman.A2.Prescribed
