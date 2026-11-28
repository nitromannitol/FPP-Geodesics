/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusGeometry
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction

/-!
# The Palm space and interior arms under a half turn

Reverse orientation and negate vertices;
the smooth-reduction input identifies the backward slope. Every slope is handled
on a single full-measure event.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- The reverse-negated bigeodesic retains its forward slope. -/
theorem reverseNeg_mem_Qbi₀ {μ : PlaneNorm} {J : Chart} {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) {ω : Config}
    (hop : ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      ∀ ρ, BusemannLinearTo ω (fun n : ℕ => q n) ρ →
        BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) (-ρ))
    {x : Vertex} {q : ℤ → Vertex} {ρ : Slope}
    (hq : q ∈ Qbi₀ ω x (J.int μ)) (hbl : BusemannLinearTo ω (fun n : ℕ => q n) ρ)
    (hρ : ρ ∈ J.int μ) :
    reverseNeg q ∈ Qbi₀ (ι ω) (-x) (J.int μ) ∧
      BusemannLinearTo (ι ω) (fun n : ℕ => reverseNeg q n) ρ := by
  have ht : BusemannLinearTo (ι ω) (fun n : ℕ => reverseNeg q n) ρ := by
    simpa only [reverseNeg, neg_neg] using busemannLinearTo_halfTurn hι
      (hop q (Qbi.injective hq) (Qbi.isBigeodesic hq) ρ hbl)
  refine ⟨mem_Qbi₀.2 ⟨?_, reverseNeg_injective (Qbi.injective hq),
    reverseNeg_bigeodesic hι (Qbi.isBigeodesic hq), ρ, hρ, ht⟩, ht⟩
  simp only [reverseNeg, neg_zero, Qbi.zero hq]

/-- A used edge is carried to its half-turn image, even after orientation reversal. -/
theorem reverseNeg_usesEdge {q : ℤ → Vertex} {e : Edge} (h : UsesEdge q e) :
    UsesEdge (reverseNeg q) (gridHalfTurn.mapEdgeSet e) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨-n - 1, ?_⟩
  change s(-(q (-(-n - 1))), -(q (-(-n - 1 + 1)))) = Sym2.map gridHalfTurn e.1
  rw [← hn, Sym2.map_mk, gridHalfTurn_apply, gridHalfTurn_apply]
  have h1 : -(-n - 1) = n + 1 := by omega
  have h2 : -(-n - 1 + 1) = n := by omega
  rw [h1, h2, Sym2.eq_swap]

/-- Heavy slopes are preserved by the half turn combined with orientation reversal. -/
theorem heavyBigeoSlopes_halfTurn_subset {μ : PlaneNorm} {J : Chart} {t₀ : ℝ}
    {ι : Config → Config} (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) {ω : Config}
    (hop : ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      ∀ ρ, BusemannLinearTo ω (fun n : ℕ => q n) ρ →
        BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) (-ρ)) (x : Vertex) :
    heavyBigeoSlopes μ J t₀ ω x ⊆ heavyBigeoSlopes μ J t₀ (ι ω) (-x) := by
  rintro ρ ⟨hρ, e, hxe, hheavy, q, hq, hbl, huses⟩
  obtain ⟨hqt, hbt⟩ := reverseNeg_mem_Qbi₀ hι hop hq hbl hρ
  refine ⟨hρ, gridHalfTurn.mapEdgeSet e, ?_, ?_, reverseNeg q, hqt, hbt, reverseNeg_usesEdge huses⟩
  · exact Sym2.mem_map.2 ⟨x, hxe, gridHalfTurn_apply x⟩
  · have he : gridHalfTurn.mapEdgeSet (gridHalfTurn.mapEdgeSet e) = e := by
      apply Subtype.ext
      change Sym2.map gridHalfTurn (Sym2.map gridHalfTurn e.1) = e.1
      rw [Sym2.map_map]
      have hf : (⇑gridHalfTurn ∘ ⇑gridHalfTurn) = id := by
        funext x
        simp only [Function.comp_apply, gridHalfTurn_apply, neg_neg, id_eq]
      rw [hf, Sym2.map_id]
      rfl
    rw [hι, halfTurn_config]
    change t₀ < (ω (gridHalfTurn.mapEdgeSet (gridHalfTurn.mapEdgeSet e)) : ℝ)
    rwa [he]

/-- Negation of rays is an involution. -/
theorem neg_ray_involutive (g : Ray) : (fun n => -(-(g n))) = g := by
  funext n
  exact neg_neg _

/-- Exclusion from a pair of rays is preserved under negation. -/
theorem neg_ray_not_mem_pair_iff (g a b : Ray) :
    (fun n => -(g n)) ∉ ({(fun n => -(a n)), (fun n => -(b n))} : Set Ray) ↔
      g ∉ ({a, b} : Set Ray) := by
  have hi : Function.Injective (fun g : Ray => fun n => -(g n)) := by
    intro g h he
    simpa only [neg_ray_involutive] using congrArg (fun g : Ray => fun n => -(g n)) he
  simp only [mem_insert_iff, mem_singleton_iff, hi.eq_iff]

end NoExtremalAux

open NoExtremalAux in
/-- Heights, heavy slopes, Palm space and the two interior-arm events transport under the half turn. -/
theorem Route.F560 (hF138 : Stmt.F138) : Stmt.F560 := by
  intro P _ hP μ hμ Q hQ C _ J _ O _ t₀ δ₀ γ _ H₀ _ ι hι C' hG _ O' hGp hGm _ _ hGnp hGnm _ _
  have hinv := halfTurn_involutive hι
  have hmp := halfTurn_preserving hP hι
  have hcone := coneHeight_halfTurn (J := J) hG
  refine ⟨hcone, ?_⟩
  filter_upwards [hF138 P hP hμ hQ, hmp.quasiMeasurePreserving.ae (hF138 P hP hμ hQ)]
    with ω hω hω'
  have hop := fun q hqi hqb ρ hbl => (hω q hqi hqb ρ hbl).2.1.1
  have hop' := fun q hqi hqb ρ hbl => (hω' q hqi hqb ρ hbl).2.1.1
  have hheavy : ∀ x : Vertex, heavyBigeoSlopes μ J t₀ ω x =
      heavyBigeoSlopes μ J t₀ (ι ω) (-x) := by
    intro x
    apply Set.Subset.antisymm (heavyBigeoSlopes_halfTurn_subset hι hop x)
    simpa only [hinv ω, neg_neg] using heavyBigeoSlopes_halfTurn_subset
      (μ := μ) (J := J) (t₀ := t₀) hι hop' (-x)
  have hA : ∀ x : Vertex, ω ∈ heavyEventA μ C' J t₀ (H₀ : ℝ) x ↔
      ι ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) (-x) := by
    intro x
    refine and_congr ?_ (by rw [hheavy x])
    constructor
    · intro h u hu
      have hu' : -u ∈ boxK 1 x := by
        simpa only [neg_neg] using (neg_mem_boxK_iff 1 (-x) u).2 hu
      have ht := h (-u) hu'
      simpa only [hcone, neg_neg] using ht
    · intro h u hu
      rw [hcone]
      exact h (-u) ((neg_mem_boxK_iff 1 x u).2 hu)
  have hspace : ∀ ρ : Slope,
      (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) ↔
        (ι ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
    intro ρ
    change (ρ ∈ J.int μ ∧ _ ∧ _) ↔ (ρ ∈ J.int μ ∧ _ ∧ _)
    rw [hA 0, hheavy 0, neg_zero]
  refine ⟨hheavy, hA, ?_, ?_⟩
  · intro ρ
    ext y
    rw [mem_image]
    constructor
    · rintro ⟨hy, ha, hb⟩
      refine ⟨-y, ⟨?_, ?_, ?_⟩, neg_neg y⟩
      · simpa only [sub_zero] using (neg_mem_horizLattice_iff (H₀ : ℝ) y).2
          (by simpa only [sub_zero] using hy)
      · exact (hA y).1 ha
      · rw [← hheavy y]; exact hb
    · rintro ⟨v, ⟨hv, ha, hb⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa only [sub_zero] using (neg_mem_horizLattice_iff (H₀ : ℝ) v).2
          (by simpa only [sub_zero] using hv)
      · exact (hA (-v)).2 (by simpa only [neg_neg] using ha)
      · rw [hheavy (-v), neg_neg]; exact hb
  · intro ρ
    have hforward : ∀ q, q ∈ Qbi₀ ω 0 (J.int μ) →
        BusemannLinearTo ω (fun n : ℕ => q n) ρ → ρ ∈ J.int μ →
        reverseNeg q ∈ Qbi₀ (ι ω) 0 (J.int μ) ∧
          BusemannLinearTo (ι ω) (fun n : ℕ => reverseNeg q n) ρ := by
      intro q hq hb hρ
      simpa only [neg_zero] using reverseNeg_mem_Qbi₀ hι hop hq hb hρ
    have hbackward : ∀ q, q ∈ Qbi₀ (ι ω) 0 (J.int μ) →
        BusemannLinearTo (ι ω) (fun n : ℕ => q n) ρ → ρ ∈ J.int μ →
        reverseNeg q ∈ Qbi₀ ω 0 (J.int μ) ∧
          BusemannLinearTo ω (fun n : ℕ => reverseNeg q n) ρ := by
      intro q hq hb hρ
      simpa only [hinv ω, neg_zero] using reverseNeg_mem_Qbi₀ hι hop' hq hb hρ
    have hnot : ∀ g a b : Ray, g ∉ ({(fun n => -(a n)), (fun n => -(b n))} : Set Ray) →
        (fun n => -(g n)) ∉ ({a, b} : Set Ray) := by
      intro g a b he
      exact (neg_ray_not_mem_pair_iff (fun n => -(g n)) a b).1
        (by simpa only [neg_neg] using he)
    refine ⟨hspace ρ, ?_, ?_⟩
    · constructor
      · rintro ⟨hs, q, hq, hb, he⟩
        obtain ⟨ht, hbt⟩ := hforward q hq hb hs.1
        refine ⟨(hspace ρ).1 hs, reverseNeg q, ht, hbt, ?_⟩
        rw [hGp, hGm, neg_zero] at he
        simpa only [reverseNeg, neg_neg] using hnot _ _ _ he
      · rintro ⟨hs, q, hq, hb, he⟩
        obtain ⟨ht, hbt⟩ := hbackward q hq hb hs.1
        refine ⟨(hspace ρ).2 hs, reverseNeg q, ht, hbt, ?_⟩
        rw [hGp, hGm, neg_zero]
        exact (neg_ray_not_mem_pair_iff _ _ _).2 he
    · constructor
      · rintro ⟨hs, q, hq, hb, he⟩
        obtain ⟨ht, hbt⟩ := hforward q hq hb hs.1
        refine ⟨(hspace ρ).1 hs, reverseNeg q, ht, hbt, ?_⟩
        rw [hGnp, hGnm, neg_zero] at he
        exact hnot _ _ _ he
      · rintro ⟨hs, q, hq, hb, he⟩
        obtain ⟨ht, hbt⟩ := hbackward q hq hb hs.1
        refine ⟨(hspace ρ).2 hs, reverseNeg q, ht, hbt, ?_⟩
        rw [hGnp, hGnm, neg_zero]
        simpa only [reverseNeg, neg_neg] using (neg_ray_not_mem_pair_iff _ _ _).2 he

end AhlbergHoffman.A2.PartF
