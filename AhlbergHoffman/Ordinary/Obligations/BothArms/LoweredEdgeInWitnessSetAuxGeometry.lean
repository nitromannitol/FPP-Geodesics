/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Bigeo.Part1.RaiseAux
public import AhlbergHoffman.R418.Stability.Raise
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.GetVertEqOfIsGeodesicUpdate

/-!
# Helpers for the lowered bond lying among the first steps of every witness

Source: Part I, Section 12.

* `isBigeodesic_raise`: a bigeodesic of the lowered configuration whose edges keep their weight is a bigeodesic of the
  original one.
* `passExcess_le_of_forall_eq`: for such a bigeodesic, the finite excesses can only increase on restoring the weights.
* `eq_of_uses_edge`: a bigeodesic of the lowered configuration from `q 0` that uses the lowered bond traverses it at
  the same position as `q` (the prefix argument of `getVert_eq_of_isGeodesic_update`).
-/

@[expose] public section

open Filter Set NNReal

namespace AhlbergHoffman.Ordinary.LoweredEdgeInWitnessSetAux

/-- A bigeodesic of `ω'` along whose edges `ω` and `ω'` agree, where `ω' ≤ ω`, is a bigeodesic of `ω`. -/
theorem isBigeodesic_raise {ω ω' : Config} (hle : ∀ f, ω' f ≤ ω f) {g : ℤ → ℤ × ℤ}
    (hg : IsBigeodesic ω' g)
    (h : ∀ (n : ℤ) (f : Edge), (f : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω f = ω' f) :
    IsBigeodesic ω g := fun i =>
  Bigeo.Part1.isRay_raise hle (hg i) fun n f hf => h (i + n) f (by
    rw [hf]; push_cast; rw [add_assoc])

/-- Walks along which two configurations agree have the same cost; hence the passage times between two points of a
bigeodesic of both agree. -/
theorem passageTime_eq_of_forall_eq {ω ω' : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g)
    (hg' : IsBigeodesic ω' g)
    (h : ∀ (n : ℤ) (f : Edge), (f : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω f = ω' f)
    (a b : ℤ) (hab : a ≤ b) :
    passageTime ω (g a) (g b) = passageTime ω' (g a) (g b) := by
  obtain ⟨hadj, hgeo⟩ := hg a
  obtain ⟨hadj', hgeo'⟩ := hg' a
  set G : ℕ → ℤ × ℤ := fun k => g (a + k) with hG
  set n : ℕ := (b - a).toNat with hn
  have h1 := hgeo 0 n
  have h2 := hgeo' 0 n
  unfold IsGeodesic at h1 h2
  have h3 : walkCost ω (raySegment G hadj 0 n) = walkCost ω' (raySegment G hadj 0 n) := by
    apply NNReal.coe_injective
    rw [R418.Exist.walkCost_raySegment, R418.Exist.walkCost_raySegment]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h (a + (0 + k : ℕ)) ⟨s(G (0 + k), G (0 + k + 1)), hadj (0 + k)⟩]
    simp only [hG]
    push_cast
    simp [add_assoc]
  have key : passageTime ω (G 0) (G (0 + n)) = passageTime ω' (G 0) (G (0 + n)) := by
    rw [← h1, ← h2]
    exact h3
  have e1 : G 0 = g a := by simp [hG]
  have e2 : G (0 + n) = g b := by
    simp only [hG, hn]
    congr 1
    push_cast
    omega
  rwa [e1, e2] at key

/-- The excess through every site can only increase on restoring the weights along a bigeodesic. -/
theorem passExcess_le_of_forall_eq {ω ω' : Config} (hle : ∀ f, ω' f ≤ ω f) {g : ℤ → ℤ × ℤ}
    (hg : IsBigeodesic ω' g) (hg' : IsBigeodesic ω g)
    (h : ∀ (n : ℤ) (f : Edge), (f : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω f = ω' f)
    (y : ℤ × ℤ) (N : ℕ) :
    passExcess ω' y (g (-(N : ℤ))) (g N) ≤ passExcess ω y (g (-(N : ℤ))) (g N) := by
  have hseg := passageTime_eq_of_forall_eq hg' hg h (-(N : ℤ)) N (by omega)
  have m1 : (passageTime ω' (g (-(N : ℤ))) y : ℝ) ≤ passageTime ω (g (-(N : ℤ))) y := by
    exact_mod_cast R418.Trap.passageTime_mono hle _ _
  have m2 : (passageTime ω' y (g N) : ℝ) ≤ passageTime ω y (g N) := by
    exact_mod_cast R418.Trap.passageTime_mono hle _ _
  have m3 : (passageTime ω (g (-(N : ℤ))) (g N) : ℝ) = passageTime ω' (g (-(N : ℤ))) (g N) := by
    exact_mod_cast hseg
  unfold passExcess
  linarith

/-- The vertices of the prefix of a ray. -/
theorem getVert_rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (M j : ℕ)
    (hj : j ≤ M) : (Glue.rayPrefix g hg M).getVert j = g j := by
  have hl : j ≤ (Glue.rayPrefix g hg M).length := by rw [Glue.length_rayPrefix]; exact hj
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hl]
  simp [Glue.support_rayPrefix]

/-- The `k`-th step of a ray segment lies among its edges. -/
theorem edge_mem_raySegment_edges (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    ∀ n k : ℕ, k < n → s(g (i + k), g (i + k + 1)) ∈ (raySegment g hg i n).edges := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [raySegment, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact Or.inl (ih k h)
    · subst h
      exact Or.inr (List.mem_singleton.2 rfl)

/-- The `k`-th step of a ray lies among the edges of its prefix of length `M > k`. -/
theorem edge_mem_rayPrefix_edges (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (M k : ℕ)
    (hk : k < M) : s(g k, g (k + 1)) ∈ (Glue.rayPrefix g hg M).edges := by
  have := edge_mem_raySegment_edges g hg 0 M k hk
  simpa [Glue.rayPrefix] using this

/-- Copying a geodesic walk along equalities of the endpoints. -/
theorem isGeodesic_copy {ω : Config} {u v u' v' : ℤ × ℤ} (p : grid.Walk u v) (hu : u = u')
    (hv : v = v') (hp : IsGeodesic ω p) : IsGeodesic ω (p.copy hu hv) := by
  subst hu hv
  exact hp

/-- **Position.** A bigeodesic `g` of the lowered configuration with `g 0 = q 0` that uses the lowered bond `e` of the
ray `q` at some step traverses it as the `ie`-th step, in the same orientation, after the first `ie` steps of `q`. -/
theorem eq_of_uses_edge {ω : Config} {q : ℤ → ℤ × ℤ} (hq : IsBigeodesic ω q) (ie : ℕ) (s : ℝ≥0)
    (hs : s ≤ ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))))
    (hpos : ∀ e : Edge, 0 < Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v,
      IsGeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) p)
    {g : ℤ → ℤ × ℤ}
    (hg : IsBigeodesic (Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s) g)
    (hg0 : g 0 = q 0) {k : ℕ}
    (hk : ((R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1)) : Edge) : Sym2 (ℤ × ℤ)) =
      s(g (k : ℤ), g ((k : ℤ) + 1))) :
    g (ie : ℤ) = q (ie : ℤ) ∧ g ((ie : ℤ) + 1) = q ((ie : ℤ) + 1) := by
  set ω' := Function.update ω (R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1))) s with hω'
  set G : ℕ → ℤ × ℤ := fun j => q (j : ℤ) with hG
  set H : ℕ → ℤ × ℤ := fun j => g (j : ℤ) with hH
  have hGray : IsRay ω G := by
    have := hq 0
    simpa [hG] using this
  have hHray : IsRay ω' H := by
    have := hg 0
    simpa [hH] using this
  obtain ⟨hHadj, hHgeo⟩ := hHray
  have hE : R413.toEdge (G ie) (G (ie + 1)) = R413.toEdge (q (ie : ℤ)) (q ((ie : ℤ) + 1)) := by
    simp [hG]
  set M : ℕ := k + ie + 2 with hM
  have hG0 : G 0 = H 0 := by simp [hG, hH, hg0]
  set p : grid.Walk (G 0) (H M) := (Glue.rayPrefix H hHadj M).copy hG0.symm rfl with hp
  have hpgeo : IsGeodesic ω' p :=
    isGeodesic_copy _ _ _ (Glue.isGeodesic_rayPrefix hHadj hHgeo M)
  have hmem : ((R413.toEdge (G ie) (G (ie + 1)) : Edge) : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    rw [hE, hk, hp, SimpleGraph.Walk.edges_copy]
    have := edge_mem_rayPrefix_edges H hHadj M k (by omega)
    simpa [hH] using this
  have key := getVert_eq_of_isGeodesic_update ω G hGray ie s (by rw [hE]; exact hs)
    (by rw [hE]; exact hpos) (by rw [hE]; exact huniq) p (by rw [hE]; exact hpgeo) hmem
  have k0 := key ie (by omega)
  have k1 := key (ie + 1) le_rfl
  rw [hp, SimpleGraph.Walk.getVert_copy, getVert_rayPrefix H hHadj M _ (by omega)] at k0 k1
  exact ⟨by simpa [hG, hH] using k0, by simpa [hG, hH] using k1⟩

end AhlbergHoffman.Ordinary.LoweredEdgeInWitnessSetAux
