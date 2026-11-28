/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Gaps
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Affine

/-! # An explicit node formula for the filled path

For a countable table of nodes `(τ n, D n)` whose continuous completion `F` is known to
exist, the affinely filled path has an explicit formula that uses only countable
operations on the nodes (nearest nodes, one-sided suprema), so that it can later be
shown jointly measurable. This file proves the deterministic identification. -/

@[expose] public section

open Set Filter
open scoped Topology Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The first node within `1/(k+1)` of `s`, or node `0` when there is none. -/
noncomputable def nearNode (τ : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℕ :=
  Nat.find (p := fun N => |τ N - s| < 1 / ((k : ℝ) + 1) ∨
      ∀ j, ¬ |τ j - s| < 1 / ((k : ℝ) + 1))
    (by
      by_cases h : ∃ n, |τ n - s| < 1 / ((k : ℝ) + 1)
      · obtain ⟨n, hn⟩ := h
        exact ⟨n, Or.inl hn⟩
      · exact ⟨0, Or.inr (not_exists.mp h)⟩)

theorem nearNode_spec {τ : ℕ → ℝ} {s : ℝ} (k : ℕ) (h : ∃ n, |τ n - s| < 1 / ((k : ℝ) + 1)) :
    |τ (nearNode τ k s) - s| < 1 / ((k : ℝ) + 1) := by
  have hs := Nat.find_spec (p := fun N => |τ N - s| < 1 / ((k : ℝ) + 1) ∨
      ∀ j, ¬ |τ j - s| < 1 / ((k : ℝ) + 1))
    (by
      by_cases h : ∃ n, |τ n - s| < 1 / ((k : ℝ) + 1)
      · obtain ⟨n, hn⟩ := h
        exact ⟨n, Or.inl hn⟩
      · exact ⟨0, Or.inr (not_exists.mp h)⟩)
  rcases hs with hs | hs
  · exact hs
  · obtain ⟨n, hn⟩ := h
    exact (hs n hn).elim

/-- Limit of the table value at the nearest nodes. -/
noncomputable def nodeLimit (τ : ℕ → ℝ) (D : ℕ → Cocycle) (s : ℝ) (x y : Vertex) : ℝ :=
  limUnder atTop (fun k => D (nearNode τ k s) x y)

/-- Membership in the closed node set, by a countable condition. -/
def MemNodes (τ : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ k : ℕ, ∃ n, |τ n - s| < 1 / ((k : ℝ) + 1)

theorem memNodes_iff {τ : ℕ → ℝ} {s : ℝ} : MemNodes τ s ↔ s ∈ closure (range τ) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h k
    exact ⟨τ n, ⟨n, rfl⟩, by rw [Real.dist_eq, abs_sub_comm]; exact hn.trans hk⟩
  · intro h k
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h _ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    exact ⟨n, by rw [Real.dist_eq, abs_sub_comm] at hn; exact hn⟩

/-- Table value at the node limit equals the continuous completion on the node closure. -/
theorem nodeLimit_eq {τ : ℕ → ℝ} {D : ℕ → Cocycle} {F : ℝ → Cocycle}
    (hFc : ∀ x y, Continuous (fun t => F t x y)) (hF : ∀ n, F (τ n) = D n)
    {s : ℝ} (hs : s ∈ closure (range τ)) (x y : Vertex) :
    nodeLimit τ D s x y = F s x y := by
  have hex := memNodes_iff.mpr hs
  have h1 : Tendsto (fun k => τ (nearNode τ k s)) atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    exact (nearNode_spec k (hex k)).le
  have h2 := ((hFc x y).tendsto s).comp h1
  have h3 : (fun k => D (nearNode τ k s) x y) = fun k => F (τ (nearNode τ k s)) x y :=
    funext fun k => by rw [hF]
  rw [nodeLimit, h3]
  exact h2.limUnder_eq

/-- The nearest closed-set parameter on the left, from the nodes. -/
noncomputable def nodeLeft (τ : ℕ → ℝ) (t : ℝ) : ℝ :=
  if MemNodes τ t then t else ⨆ n, (if τ n ≤ t then τ n else τ 0)

/-- The nearest closed-set parameter on the right, from the nodes. -/
noncomputable def nodeRight (τ : ℕ → ℝ) (L t : ℝ) : ℝ :=
  if MemNodes τ t then t else ⨅ n, (if t ≤ τ n then τ n else L)

theorem nodeLeft_eq {τ : ℕ → ℝ} {L t : ℝ} (h0 : τ 0 = 0)
    (ht : t ∈ Icc 0 L) : nodeLeft τ t = parameterGapLeft (closure (range τ)) t := by
  by_cases hm : MemNodes τ t
  · rw [nodeLeft, parameterGapLeft_eq_of_mem (memNodes_iff.mp hm)]
    simp only [hm, ite_true]
  simp only [nodeLeft, hm, ite_false]
  have htK : t ∉ closure (range τ) := fun h => hm (memNodes_iff.mpr h)
  have hbdd : BddAbove (range fun n => if τ n ≤ t then τ n else τ 0) :=
    ⟨t, by
      rintro _ ⟨n, rfl⟩
      by_cases h : τ n ≤ t
      · simp only [h, ite_true]
      · simpa only [h, ite_false, h0] using ht.1⟩
  have h0K : (0 : ℝ) ∈ closure (range τ) := subset_closure ⟨0, h0⟩
  apply le_antisymm
  · apply ciSup_le
    intro n
    by_cases h : τ n ≤ t
    · simp only [h, ite_true]
      exact le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨subset_closure ⟨n, rfl⟩, h⟩
    · simp only [h, ite_false, h0]
      exact le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨h0K, ht.1⟩
  · unfold parameterGapLeft
    refine csSup_le ⟨0, h0K, ht.1⟩ ?_
    rintro k ⟨hkK, hkt⟩
    have hkt' : k < t := lt_of_le_of_ne hkt (fun he => htK (he ▸ hkK))
    by_contra hlt
    push Not at hlt
    set S := ⨆ n, (if τ n ≤ t then τ n else τ 0) with hS
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp hkK (min (k - S) (t - k))
      (lt_min (sub_pos.mpr hlt) (sub_pos.mpr hkt'))
    rw [Real.dist_eq] at hn
    have hn1 := (abs_lt.mp (hn.trans_le (min_le_left _ _)))
    have hn2 := (abs_lt.mp (hn.trans_le (min_le_right _ _)))
    have hle : τ n ≤ t := by linarith only [hn2.1]
    have := le_ciSup hbdd n
    simp only [hle, ite_true] at this
    linarith only [this, hn1.2, hS]

theorem nodeRight_eq {τ : ℕ → ℝ} {L t : ℝ} (h1 : τ 1 = L)
    (ht : t ∈ Icc 0 L) : nodeRight τ L t = parameterGapRight (closure (range τ)) t := by
  by_cases hm : MemNodes τ t
  · rw [nodeRight, parameterGapRight_eq_of_mem (memNodes_iff.mp hm)]
    simp only [hm, ite_true]
  simp only [nodeRight, hm, ite_false]
  have htK : t ∉ closure (range τ) := fun h => hm (memNodes_iff.mpr h)
  have hbdd : BddBelow (range fun n => if t ≤ τ n then τ n else L) :=
    ⟨t, by
      rintro _ ⟨n, rfl⟩
      by_cases h : t ≤ τ n
      · simp only [h, ite_true]
      · simpa only [h, ite_false] using ht.2⟩
  have hLK : L ∈ closure (range τ) := subset_closure ⟨1, h1⟩
  apply le_antisymm
  · unfold parameterGapRight
    refine le_csInf ⟨L, hLK, ht.2⟩ ?_
    rintro k ⟨hkK, hkt⟩
    have hkt' : t < k := lt_of_le_of_ne hkt (fun he => htK (he ▸ hkK))
    by_contra hlt
    push Not at hlt
    set S := ⨅ n, (if t ≤ τ n then τ n else L) with hS
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp hkK (min (S - k) (k - t))
      (lt_min (sub_pos.mpr hlt) (sub_pos.mpr hkt'))
    rw [Real.dist_eq] at hn
    have hn1 := (abs_lt.mp (hn.trans_le (min_le_left _ _)))
    have hn2 := (abs_lt.mp (hn.trans_le (min_le_right _ _)))
    have hle : t ≤ τ n := by linarith only [hn2.2]
    have := ciInf_le hbdd n
    simp only [hle, ite_true] at this
    linarith only [this, hn1.1, hS]
  · apply le_ciInf
    intro n
    by_cases h : t ≤ τ n
    · simp only [h, ite_true]
      exact csInf_le ⟨t, fun _ hx => hx.2⟩ ⟨subset_closure ⟨n, rfl⟩, h⟩
    · simp only [h, ite_false]
      exact csInf_le ⟨t, fun _ hx => hx.2⟩ ⟨hLK, ht.2⟩

/-- The explicit node formula for the affinely filled path. -/
noncomputable def nodeFill (τ : ℕ → ℝ) (D : ℕ → Cocycle) (L t : ℝ) : Cocycle :=
  let r := max 0 (min t L)
  let l := nodeLeft τ r
  let u := nodeRight τ L r
  if l = u then fun x y => nodeLimit τ D l x y
  else affineCocycle l u (fun x y => nodeLimit τ D l x y) (fun x y => nodeLimit τ D u x y) r

theorem nodeFill_eq {τ : ℕ → ℝ} {D : ℕ → Cocycle} {F : ℝ → Cocycle} {L : ℝ}
    (h0 : τ 0 = 0) (h1 : τ 1 = L) (hτ : ∀ n, τ n ∈ Icc 0 L)
    (hFc : ∀ x y, Continuous (fun t => F t x y)) (hF : ∀ n, F (τ n) = D n) (t : ℝ) :
    nodeFill τ D L t = fillCocycle (closure (range τ)) F 0 L t := by
  have hL : 0 ≤ L := (hτ 0).1.trans (hτ 0).2
  have hr : max 0 (min t L) ∈ Icc 0 L := ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩
  have h0K : (0 : ℝ) ∈ closure (range τ) := subset_closure ⟨0, h0⟩
  have hLK : L ∈ closure (range τ) := subset_closure ⟨1, h1⟩
  obtain ⟨hlK, hrK, -⟩ := parameterGap_bracket (isClosed_closure) h0K hLK hr
  simp only [nodeFill, fillCocycle, nodeLeft_eq h0 hr, nodeRight_eq h1 hr]
  split_ifs with h
  · funext x y
    exact nodeLimit_eq hFc hF hlK x y
  · funext x y
    simp only [affineCocycle, nodeLimit_eq hFc hF hlK, nodeLimit_eq hFc hF hrK]

end AhlbergHoffman.A2.PartB.CornerFlux
