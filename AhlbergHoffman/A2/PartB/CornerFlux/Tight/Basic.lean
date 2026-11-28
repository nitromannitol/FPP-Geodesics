/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartA.LocalUniquenessAuxPrefixes
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain

/-!
# Prefix convergence of rooted rays

Compactness of the rooted ray space (reproved from the pathwise facts), the
translation between prefix agreement and convergence in the product topology,
and the closedness of an end interval under prefix limits.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Convergence gives eventual agreement on each fixed prefix. -/
theorem eventually_agreeUpTo_of_tendsto {s : ℕ → Ray} {G : Ray} (h : Tendsto s atTop (𝓝 G))
    (m : ℕ) : ∀ᶠ l in atTop, AgreeUpTo (s l) G m := by
  have key : ∀ i, ∀ᶠ l in atTop, s l i = G i := by
    intro i
    have := tendsto_pi_nhds.1 h i
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  have := (Filter.eventually_all_finset (Finset.range (m + 1))).2 (fun i _ => key i)
  filter_upwards [this] with l hl i hi
  exact hl i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- Rooted rays form a compact set for prefix convergence. -/
theorem isCompact_rays' (ω : Config) (x : Vertex) : IsCompact (rays ω x) := by
  refine (AhlbergHoffman.R418.Trap.isCompact_pathBox x).of_isClosed_subset ?_ ?_
  · refine isClosed_iff_clusterPt.2 fun h hc => ?_
    apply AhlbergHoffman.R418.Trap.mem_rays_of_approx_rays
    intro k
    obtain ⟨g, hgk, hg⟩ :=
      clusterPt_principal_iff.1 hc _
        (AhlbergHoffman.R418.Trap.agree_mem_nhds h k)
    exact ⟨g, hg, hgk⟩
  · intro g hg
    exact AhlbergHoffman.R418.Trap.mem_pathBox_of_mem_rays hg

/-- A sequence of rooted rays has a prefix-convergent subsequence with a rooted limit. -/
theorem exists_tendsto_subseq_rays (ω : Config) {x : Vertex} (ks : ℕ → Ray)
    (hks : ∀ n, ks n ∈ rays ω x) :
    ∃ k ∈ rays ω x, ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (ks ∘ p) atTop (𝓝 k) :=
  (isCompact_rays' ω x).tendsto_subseq hks

/-- A prefix limit of rays lying in a closed end interval is not strictly outside it. -/
theorem not_endsCCW_of_limit_of_mem_Icc {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {a b g : Ray} {s : ℕ → Ray} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hg : g ∈ rays ω x) (hs : ∀ n, s n ∈ rays ω x) (hlim : Tendsto s atTop (𝓝 g))
    (hIcc : ∀ n, Coalesce (s n) a ∨ Coalesce (s n) b ∨ EndsCCW a (s n) b) :
    ¬ EndsCCW a b g := by
  intro ho
  have he : ∀ᶠ n in atTop, EndsCCW a b (s n) :=
    AhlbergHoffman.A2.PartA.eventually_endsCCW_of_tendsto hω ha hb hg hs hlim ho
  obtain ⟨n, hn⟩ := he.exists
  rcases hIcc n with hc | hc | hc
  · have := eq_of_coalesce_of_mem_rays hω (hs n) ha hc
    rw [this] at hn
    exact AhlbergHoffman.A2.PartA.not_endsCCW_same hn
  · have := eq_of_coalesce_of_mem_rays hω (hs n) hb hc
    rw [this] at hn
    exact hn.distinct.2.1 rfl
  · exact hn.not_swap hc

/-- Three rays from a root with distinct ends are in one of the two cyclic orders. -/
theorem endsCCW_or_of_mem_rays {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {a b c : Ray} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    EndsCCW a b c ∨ EndsCCW a c b := by
  have hx : ∀ {g : Ray}, g ∈ rays ω x → g ∈ rays ω (g 0) := fun hg => by
    have := hg.1
    rwa [← this] at hg
  refine AhlbergHoffman.A2.PartA.endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 ha.2) (Glue.isRay_planar hω.1 hb.2)
    (Glue.isRay_planar hω.1 hc.2)
    (AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce hω (hx ha) (hx hb) ?_)
    (AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce hω (hx hb) (hx hc) ?_)
    (AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce hω (hx ha) (hx hc) ?_)
  · exact fun h => hab (eq_of_coalesce_of_mem_rays hω ha hb h)
  · exact fun h => hbc (eq_of_coalesce_of_mem_rays hω hb hc h)
  · exact fun h => hac (eq_of_coalesce_of_mem_rays hω ha hc h)

/-- A ray from the root of two distinct rays that is not strictly outside their interval is in it. -/
theorem mem_Icc_of_not_endsCCW {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {a b k : Ray} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hk : k ∈ rays ω x)
    (hab : a ≠ b) (hout : ¬ EndsCCW a b k) : k = a ∨ k = b ∨ EndsCCW a k b := by
  by_cases h1 : k = a
  · exact Or.inl h1
  by_cases h2 : k = b
  · exact Or.inr (Or.inl h2)
  rcases endsCCW_or_of_mem_rays hω ha hk hb (Ne.symm h1) h2 hab with h | h
  · exact Or.inr (Or.inr h)
  · exact absurd h hout

end AhlbergHoffman.A2.PartB.CornerFlux
