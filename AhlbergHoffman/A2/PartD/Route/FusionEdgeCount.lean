/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.Infra.RayGlue

/-!
# The edge count of the fusion output rays

On a metric configuration with geodesics between box points of length at most `L · 2n`, the box edges
traversed by `N` rays number at most `N (4L + 2) n`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

private theorem fusionEdgeCount_finset_card_le {ω : Config} (hω : IsMetricConfig ω) {L : ℝ} (hL : 0 ≤ L)
    {n : ℕ}
    (hlen : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω (h 0)) (T : Finset ℕ)
    (hT : ∀ k ∈ T, max |(h k).1| |(h k).2| ≤ ((2 * n : ℕ) : ℤ) ∧
      max |(h (k + 1)).1| |(h (k + 1)).2| ≤ ((2 * n : ℕ) : ℤ)) :
    (T.card : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨hg, hgeo⟩ := hh.2
    set m := T.min' hne with hm
    set m' := T.max' hne with hm'
    have hmT : m ∈ T := Finset.min'_mem T hne
    have hm'T : m' ∈ T := Finset.max'_mem T hne
    have hmm' : m ≤ m' := Finset.min'_le T _ hm'T
    have hsub : T ⊆ Finset.Icc m m' := fun k hk =>
      Finset.mem_Icc.2 ⟨Finset.min'_le T _ hk, Finset.le_max' T _ hk⟩
    have hcard : T.card ≤ m' + 1 - m := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      exact this
    have hinj : Function.Injective h := (Glue.isRay_planar hω.1 hh.2).injective
    have hpath : (raySegment h hg m (m' + 1 - m)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, Glue.support_raySegment]
      exact (List.nodup_range).map_on (by
        intro a _ b _ hab
        have := hinj hab
        omega)
    have hb := hlen _ _ (hT m hmT).1 (by
        have := (hT m' hm'T).2
        have e : m + (m' + 1 - m) = m' + 1 := by omega
        rw [e]; exact this) _ hpath (hgeo m (m' + 1 - m))
    rw [Glue.length_raySegment] at hb
    have : ((m' + 1 - m : ℕ) : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := hb
    exact le_trans (by exact_mod_cast hcard) this

/-- **Edge count**: deterministic. If `ω` is metric
and geodesic paths between points of `K_{2n}` have length at most `L · 2n` (`L ≥ 0`), then the edges with both endpoints in `K_{2n}` traversed by `N` rays number at most
`N (4L + 2) n`. Proof: a simple ray visits `K_{2n}` between a first and a last index, a geodesic segment between two
points of the box, so at most `2 L n` of its edges lie in the box. -/
theorem card_edges_of_rays_in_box_proof {ω : Config} (hω : IsMetricConfig ω) {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (hlen : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    {N : ℕ} (g : Fin N → ℕ → ℤ × ℤ) (hg : ∀ i, g i ∈ rays ω (g i 0)) (F : Finset Edge)
    (hF : ∀ e ∈ F, PartB.IsBoxEdge (2 * n) e ∧ ∃ i, RayUsesEdge (g i) e) :
    (F.card : ℝ) ≤ N * (4 * L + 2) * n := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, i0, -⟩ := hF e0 he0
  have key : ∀ e : Edge, ∃ p : Fin N × ℕ, e ∈ F → s(g p.1 p.2, g p.1 (p.2 + 1)) = (e : Sym2 (ℤ × ℤ)) := by
    intro e
    by_cases he : e ∈ F
    · obtain ⟨-, i, k, hk⟩ := hF e he
      exact ⟨(i, k), fun _ => hk⟩
    · exact ⟨(i0, 0), fun h => absurd h he⟩
  choose f hf using key
  have hfib : ∀ i : Fin N, ((F.filter (fun e => (f e).1 = i)).card : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
    intro i
    set A := F.filter (fun e => (f e).1 = i)
    have hinj : Set.InjOn (fun e => (f e).2) (A : Set Edge) := by
      intro e he e' he' hee
      simp only [A, Finset.coe_filter, Set.mem_ofPred_eq] at he he'
      have h1 := hf e he.1
      have h2 := hf e' he'.1
      rw [he.2] at h1
      rw [he'.2] at h2
      have : f e = f e' := Prod.ext (he.2.trans he'.2.symm) hee
      rw [this] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hcA : (A.image (fun e => (f e).2)).card = A.card := Finset.card_image_of_injOn hinj
    rw [← hcA]
    refine fusionEdgeCount_finset_card_le hω hL hlen (hg i) _ ?_
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hk
    simp only [A, Finset.mem_filter] at he
    have h1 := hf e he.1
    rw [he.2] at h1
    have hb := (hF e he.1).1
    have e1 : g i (f e).2 ∈ (e : Sym2 (ℤ × ℤ)) := by rw [← h1]; simp
    have e2 : g i ((f e).2 + 1) ∈ (e : Sym2 (ℤ × ℤ)) := by rw [← h1]; simp
    exact ⟨hb _ e1, hb _ e2⟩
  have hsum : F.card = ∑ i : Fin N, (F.filter (fun e => (f e).1 = i)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun e => (f e).1) (fun _ _ => Finset.mem_univ _)
  have h2 : ((F.card : ℕ) : ℝ) ≤ N * (L * ((2 * n : ℕ) : ℝ)) := by
    rw [hsum]; push_cast
    calc _ ≤ ∑ _i : Fin N, L * ((2 * n : ℕ) : ℝ) := Finset.sum_le_sum fun i _ => hfib i
      _ = _ := by simp
  refine h2.trans ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  push_cast
  have : L * (2 * (n : ℝ)) ≤ (4 * L + 2) * n := by nlinarith
  calc (N : ℝ) * (L * (2 * (n : ℝ))) ≤ N * ((4 * L + 2) * n) := mul_le_mul_of_nonneg_left this hN
    _ = _ := by ring

end AhlbergHoffman.A2.PartD
