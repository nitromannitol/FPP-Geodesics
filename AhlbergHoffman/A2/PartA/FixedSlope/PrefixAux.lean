/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.PrefixAuxCore
public import AhlbergHoffman.A2.PartA.FixedSlope.PrefixAuxMeet
public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxMetric
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Prefix convergence of restricted minimizers to a noncoalescing candidate

Fix a root `p i` and a prefix length `K`. The canonical rays from boundary roots outside the finite
set of ancestors of the prefix avoid it. A good root on the side of the candidate gives a reference
ray that every late restricted minimizer meets (planar crossing). Before the first merger of the
two reference rays every vertex has positive excess, which the boundary equality of the Busemann
limits excludes eventually. Hence the minimizer meets the reference ray after the merger and follows
the prefix of the restricted ray from `p i`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- A noncoalescing candidate with the same boundary limits has restricted minimizers
that converge to the restricted reference ray. -/
theorem fixed_prefix_convergence_of_boundary_eq
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (G : Z2 → ℕ → Z2)
    (hforward : ∀ x : Z2, Tendsto (fun k => normalCoord n (G x k)) atTop atTop)
    (hfin : ∀ y : Z2, (ancestors G y).Finite)
    (hgood : ∀ b : ℤ, (∃ i < b, fixedGood G p i) ∧ (∃ j > b, fixedGood G p j))
    (R : ℤ → ℕ → fixedHalfPlane n a)
    (hR : ∀ i : ℤ, R i 0 = p i ∧ fixedRestrictedRay ω (fixedHalfPlane n a) (R i) ∧
      Coalesce (fixedUnderlying (R i)) (G 0) ∧
      (fixedGood G p i → fixedUnderlying (R i) = G (p i : Z2)))
    (BG : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBG : ∀ i : ℤ, fixedRestrictedLimits ω (fixedHalfPlane n a) (R i) BG)
    (g : ℕ → fixedHalfPlane n a) (hg : IsRay ω (fixedUnderlying g))
    (hgf : Tendsto (fun k => normalCoord n (g k : Z2)) atTop atTop)
    (hne : ¬ Coalesce (fixedUnderlying g) (G 0))
    (Bg : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hBg : fixedRestrictedLimits ω (fixedHalfPlane n a) g Bg)
    (heq : ∀ i j : ℤ, Bg (p i) (p j) = BG (p i) (p j)) :
    ∀ i : ℤ, fixedPrefixConverges ω (fixedHalfPlane n a) (p i) (R i) g := by
  classical
  intro i K
  have gR := fixedRestrictedRay_of_isRay (H := fixedHalfPlane n a) hg
  have hinj : ∀ j j' : ℤ, (p j : Z2) = p j' → j = j' := by
    intro j j' he
    rcases lt_trichotomy j j' with h | h | h
    · have := fixedBoundaryPoint_transverse_lt hn a h
      rw [← hp j, ← hp j', he] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := fixedBoundaryPoint_transverse_lt hn a h
      rw [← hp j, ← hp j', he] at this
      exact absurd this (lt_irrefl _)
  have hS : (⋃ k ∈ Finset.range (K + 1), ancestors G (R i k : Z2)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ => hfin _)
  have hBad : ((fun j : ℤ => (p j : Z2)) ⁻¹'
      (⋃ k ∈ Finset.range (K + 1), ancestors G (R i k : Z2))).Finite :=
    Set.Finite.preimage (fun j _ j' _ he => hinj j j' he) hS
  obtain ⟨Ub, hUb⟩ := hBad.bddAbove
  obtain ⟨Lb, hLb⟩ := hBad.bddBelow
  have hCoalR (j : ℤ) : Coalesce (fixedUnderlying (R i)) (fixedUnderlying (R j)) :=
    coalesce_trans (hR i).2.2.1 (coalesce_symmetric (hR j).2.2.1)
  have hncR (j : ℤ) : ¬ Coalesce (fixedUnderlying g) (fixedUnderlying (R j)) :=
    fun hc => hne (coalesce_trans hc (hR j).2.2.1)
  have hRf (j : ℤ) : Tendsto (fun k => normalCoord n (R j k : Z2)) atTop atTop :=
    fixed_normal_tendsto_of_coalesce n (hforward 0) (coalesce_symmetric (hR j).2.2.1)
  have key : ∀ j : ℤ, fixedGood G p j → ¬ ((p j : Z2) ∈
      ⋃ k ∈ Finset.range (K + 1), ancestors G (R i k : Z2)) →
      ((i < j ∧ Planar.EventuallyBelow (fixedCoords n (fixedUnderlying (R j)))
          (fixedCoords n (fixedUnderlying g))) ∨
        (j < i ∧ Planar.EventuallyBelow (fixedCoords n (fixedUnderlying g))
          (fixedCoords n (fixedUnderlying (R j))))) →
      ∀ᶠ t in atTop, ∀ q : grid.Walk (p i : Z2) (g t : Z2),
        fixedMinimizes ω (fixedHalfPlane n a) q →
          K < q.length ∧ ∀ k ≤ K, q.getVert k = (R i k : Z2) := by
    intro j hj hjS hside
    have hK : ∀ k ≤ K, ∀ m, (R i k : Z2) ≠ (R j m : Z2) := by
      intro k hk m he
      apply hjS
      simp only [Set.mem_iUnion]
      refine ⟨k, Finset.mem_range.mpr (by omega), m, ?_⟩
      have := congrFun ((hR j).2.2.2 hj) m
      simp only [fixedUnderlying] at this
      rw [← this, ← he]
    have hheq : Bg (R i 0) (R j 0) = BG (R i 0) (R j 0) := by
      rw [(hR i).1, (hR j).1]; exact heq i j
    have h1 := fixed_prefix_core hω hties n hn a (hR i).2.1 (hR j).2.1 (hCoalR j) K hK BG Bg
      (hBG j) hBg hheq
    have h2 := fixed_prefix_meet hω hties n hn a p hp (hR j).2.1 gR (hRf j) hgf (hncR j) i j
      (hR j).1 hside
    filter_upwards [h1, h2] with t ht1 ht2 q hq
    have hq0 := fixedMinimizes_copy hq (congrArg Subtype.val (hR i).1.symm) rfl
    obtain ⟨m, hm⟩ := ht2 q hq
    have := ht1 _ hq0 ⟨m, by simpa only [SimpleGraph.Walk.support_copy] using hm⟩
    simpa only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.getVert_copy] using this
  obtain ⟨jp, hjp, hgp⟩ := (hgood (max i Ub)).2
  obtain ⟨jm, hjm, hgm⟩ := (hgood (min i Lb)).1
  have hjpS : ¬ ((p jp : Z2) ∈ ⋃ k ∈ Finset.range (K + 1), ancestors G (R i k : Z2)) :=
    fun h => by have := hUb h; omega
  have hjmS : ¬ ((p jm : Z2) ∈ ⋃ k ∈ Finset.range (K + 1), ancestors G (R i k : Z2)) :=
    fun h => by have := hLb h; omega
  have hg' : ∀ k, Planar.squareLattice.Adj (g k : Z2) (g (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ gR.1 k
  have hR' (j : ℤ) : ∀ k, Planar.squareLattice.Adj (R j k : Z2) (R j (k + 1) : Z2) :=
    fun k => Glue.grid_eq_squareLattice ▸ (hR j).2.1.1 k
  rcases fixed_below_total hn hg' (hR' jp) hgf (hRf jp)
    (fixed_restrictedRay_disjoint_tails hω hties n hn a gR (hR jp).2.1 (hncR jp)) with hb | hb
  · -- the candidate lies below the reference: use a root on the lower side
    have hcg : Coalesce (fixedUnderlying g) (fixedUnderlying g) := ⟨0, 0, fun _ => rfl⟩
    have hcRR : Coalesce (fixedUnderlying (R jp)) (fixedUnderlying (R jm)) :=
      coalesce_trans (hR jp).2.2.1 (coalesce_symmetric (hR jm).2.2.1)
    exact key jm hgm hjmS (Or.inr ⟨by omega,
      (fixed_below_congr_coalesce hn hg' (hR' jp) hgf (hRf jp) hcg hcRR).mp hb⟩)
  · exact key jp hgp hjpS (Or.inl ⟨by omega, hb⟩)

end AhlbergHoffman.A2.PartA
