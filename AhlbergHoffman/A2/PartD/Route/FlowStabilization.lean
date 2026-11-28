/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.Infra.RayGlue

/-!
# Exact stabilization of the flow along good rays

Rays from `v` through the directed edge
`(g_{n-1}, g_n)` of a good ray `g` share the prefix `g[0, n]` by finite geodesic uniqueness, hence lie
in the cylinder of `g[0, k]` on which `g` is `⪯`-maximal; the cell-averaged cut mass is monotone for
the (transitive) cut order, so the supremum defining the flow is attained at `g`.
-/

@[expose] public section

open Set MeasureTheory

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

private theorem fs_first {a a' b c : ℕ → ℤ × ℤ} (hc : Coalesce a a') (h : EndsCCW a b c) :
    EndsCCW a' b c :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h)

private theorem fs_second {a b b' c : ℕ → ℤ × ℤ} (hc : Coalesce b b') (h : EndsCCW a b c) :
    EndsCCW a b' c :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate).rotate.rotate

private theorem fs_third {a b c c' : ℕ → ℤ × ℤ} (hc : Coalesce c c') (h : EndsCCW a b c) :
    EndsCCW a b c' :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate.rotate).rotate

private theorem fs_endsLE_left {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce a b) (h : EndsLE E b c) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (PartA.coalesce_trans hc h)
  · exact Or.inr (Or.inl (PartA.coalesce_trans hc h))
  · exact Or.inr (Or.inr (fs_second (PartA.coalesce_symmetric hc) h))

private theorem fs_endsLE_right {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce b c) (h : EndsLE E a b) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (PartA.coalesce_trans h hc)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (fs_third hc h))

private theorem fs_endsLE_cut {E E' a b : ℕ → ℤ × ℤ} (hc : Coalesce E E') (h : EndsLE E a b) :
    EndsLE E' a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (PartA.coalesce_trans h hc))
  · exact Or.inr (Or.inr (fs_first hc h))

private theorem fs_endsLE_trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsLE E a b) (h2 : EndsLE E b c) :
    EndsLE E a c := by
  rcases h1 with h | h | h
  · exact fs_endsLE_left h h2
  · exact Or.inr (Or.inl h)
  · rcases h2 with h2 | h2 | h2
    · exact fs_endsLE_right h2 (Or.inr (Or.inr h))
    · exact absurd (fs_third h2 h).left_ne_right (fun h => h rfl)
    · exact Or.inr (Or.inr (PartB.B09.endsCCW_trans_cut h h2))

private theorem fs_cutMass_mono {m : ProbabilityMeasure (ℕ → ℤ × ℤ)} {ω : Config} {u : ℤ × ℤ}
    {E g g' : ℕ → ℤ × ℤ} (h : EndsLE E g' g) : cutMass m ω u E g' ≤ cutMass m ω u E g := by
  unfold cutMass
  have hsub : {x | x ∈ rays ω u ∧ EndsLE E x g'} ⊆ {x | x ∈ rays ω u ∧ EndsLE E x g} :=
    fun x hx => ⟨hx.1, fs_endsLE_trans hx.2 h⟩
  exact_mod_cast m.apply_mono hsub

private theorem fs_cellMass_mono {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {E : ℕ → ℤ × ℤ} {N : ℕ} {ω : Config} {U v : ℤ × ℤ} {g g' : ℕ → ℤ × ℤ} (h : EndsLE E g' g) :
    cellMass M E N ω U v g' ≤ cellMass M E N ω U v g := by
  have hc : (0 : ℝ) < (boxFinset N).card := by exact_mod_cast card_boxFinset_pos N
  unfold cellMass
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ => fs_cutMass_mono h) hc.le

/-- **Exact stabilization**: on the metric event, let `M` be
equal-splitting at every root, `Gm ω v` and `Gm ω 0` rays with the same end (the cut `Γ⋆`), and `g` a `k`-good
ray from `v` for the cut ray `Gm ω v`. Then for every `n ≥ k`, every `N` and every offset `U`, the flow on the
directed edge `e⃗_n(g) = (g_{n-1}, g_n)` is `φ_N(v, e⃗_n(g)) = M_v^N[Γ⋆, end(g)]` (`ℛ_v(ω; e⃗_n(g)) = Cyl_v(g[0, n])`
by finite geodesic uniqueness, and `g` is its `⪯`-maximum). -/
theorem flowN_eq_cellMass_of_isGoodRay_proof {ω : Config} (hω : IsMetricConfig ω) {Ωs : Set Config} (hωs : ω ∈ Ωs)
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) {v : ℤ × ℤ}
    (hEc : Coalesce (Gm ω 0) (Gm ω v)) {k : ℕ} {g : ℕ → ℤ × ℤ} (hg : IsGoodRay (Gm ω v) ω v k g)
    (N : ℕ) (U : ℤ × ℤ) {n : ℕ} (hn : k ≤ n) (e : DirEdge) (he : e.1 = (g (n - 1), g n)) :
    (flowN M Gm Ωs N ω U v e : ℝ) = cellMass M (Gm ω 0) N ω U v g := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact hg.2.1 rfl
  rw [coe_flowN_of_mem hωs]
  have hgr : g ∈ rays ω v := hg.1
  have hn1 : n - 1 + 1 = n := by omega
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨g, ⟨hgr, n - 1, ?_, ?_⟩, rfl⟩
    · rw [he]
    · rw [he]; simp only [hn1]
  · rintro x ⟨g', ⟨hg', m, hm1, hm2⟩, rfl⟩
    rw [he] at hm1 hm2
    simp only at hm1 hm2
    have htl := Glue.treeLike_of_mem_rays hω.2.2 hgr hg'
    obtain ⟨hmm, hag⟩ := htl (n - 1) m hm1.symm
    subst hmm
    have hag' : ∀ i ≤ n, g i = g' i := by
      intro i hi
      rcases Nat.lt_or_ge i n with h | h
      · exact hag i (by omega)
      · have : i = n := by omega
        subst this
        rw [← hm2, hn1]
    have hcyl : g' ∈ cyl ω v (pathPrefix g k) :=
      ⟨hg', fun i hi => by
        rw [getElem_pathPrefix, ← hag' (i + 1) (by simp at hi; omega)]⟩
    exact fs_cellMass_mono (fs_endsLE_cut (PartA.coalesce_symmetric hEc) (hg.2.2 g' hcyl))

end AhlbergHoffman.A2.PartD
