/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesSeg
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Eligible heavy edges on one ray (deterministic part)

On a metric configuration, a ray from `0` has a geodesic segment from its last visit of `K_n` to its first
visit of `∂K_{2n}`; if the segment has more than `γ` times its length heavy edges and total weight at most
`2 B n`, then it has at least `γ n / 2` eligible edges (outside `E(K_n)`, weight in `(t, M]`).
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

/-- The sup norm of a lattice point. -/
abbrev heavyNorm (z : ℤ × ℤ) : ℤ := max |z.1| |z.2|

theorem heavyNorm_adj {u v : ℤ × ℤ} (h : grid.Adj u v) : heavyNorm v ≤ heavyNorm u + 1 := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, (h | h) | (h | h)⟩ := h <;> subst h <;>
    simp only [heavyNorm, abs_eq_max_neg, Prod.fst_add, Prod.snd_add] <;> omega

theorem heavyNorm_box_finite (m : ℕ) : {z : ℤ × ℤ | heavyNorm z ≤ m}.Finite := by
  refine (Set.finite_Icc ((-(m : ℤ), -(m : ℤ)) : ℤ × ℤ) ((m : ℤ), (m : ℤ))).subset fun y hy => ?_
  simp only [mem_ofPred_eq, heavyNorm, abs_eq_max_neg] at hy
  simp only [mem_Icc, Prod.le_def]
  omega

theorem heavyNorm_ray_le {h : ℕ → ℤ × ℤ} (hg : ∀ k, grid.Adj (h k) (h (k + 1))) (i d : ℕ) :
    heavyNorm (h (i + d)) ≤ heavyNorm (h i) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := heavyNorm_adj (hg (i + d))
    rw [← Nat.add_assoc]
    push_cast
    omega

theorem heavyEdges_of_ray {ω : Config} (hω : IsMetricConfig ω) {n : ℕ} {t γ B M : ℝ} (hγ : 0 < γ)
    (hB : 0 ≤ B) (hM : 8 * B / γ < M)
    (hshape : ∀ z : ℤ × ℤ, heavyNorm z ≤ ((2 * n : ℕ) : ℤ) → (passageTime ω 0 z : ℝ) ≤ B * n)
    (hvii : ∀ x y : ℤ × ℤ, heavyNorm x = n → heavyNorm y = 2 * n → ∀ p : grid.Walk x y, p.IsPath →
      IsGeodesic ω p → γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω 0) :
    ∃ F : Finset Edge, γ * n / 2 ≤ (F.card : ℝ) ∧
      ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ t < (ω e : ℝ) ∧ (ω e : ℝ) ≤ M ∧
        ∃ j, n ≤ j ∧ s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp, by simp⟩
  obtain ⟨hg, hgeo⟩ := hh.2
  have hinj : Function.Injective h := (Glue.isRay_planar hω.1 hh.2).injective
  have hN0 : heavyNorm (h 0) = 0 := by simp [hh.1, heavyNorm]
  have hle : ∀ k, heavyNorm (h k) ≤ k := fun k => by
    have := heavyNorm_ray_le hg 0 k
    simpa [hN0] using this
  have hfin : ∀ m : ℕ, {k : ℕ | heavyNorm (h k) ≤ m}.Finite := fun m =>
    (heavyNorm_box_finite m).preimage (s := {z : ℤ × ℤ | heavyNorm z ≤ m}) hinj.injOn
  -- last visit of `K_n`
  have hne : {k : ℕ | heavyNorm (h k) ≤ n}.Nonempty := ⟨0, by show heavyNorm (h 0) ≤ n; rw [hN0]; positivity⟩
  set a := sSup {k : ℕ | heavyNorm (h k) ≤ n} with ha
  have ha_mem : heavyNorm (h a) ≤ n := Nat.sSup_mem hne (hfin n).bddAbove
  have ha_max : ∀ k, a < k → (n : ℤ) < heavyNorm (h k) := fun k hk => by
    by_contra hc
    have : k ≤ a := le_csSup (hfin n).bddAbove (not_lt.1 hc)
    omega
  have hNa : heavyNorm (h a) = n := by
    have := heavyNorm_adj (hg a)
    have := ha_max (a + 1) (by omega)
    omega
  have hna : n ≤ a := by
    have := hle a
    omega
  -- first visit of `∂K_{2n}` after `a`
  have hex : ∃ d : ℕ, 2 * (n : ℤ) ≤ heavyNorm (h (a + d)) := by
    obtain ⟨m, hm⟩ := (hfin (2 * n)).bddAbove
    refine ⟨m + 1, ?_⟩
    by_contra hc
    have : a + (m + 1) ≤ m := hm (by simp only [mem_ofPred_eq]; push_cast; omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.find hex := ⟨_, rfl⟩
  have hd1 : 2 * (n : ℤ) ≤ heavyNorm (h (a + d)) := by rw [hd]; exact Nat.find_spec hex
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [add_zero] at hd1
    omega
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hd2 : ¬ 2 * (n : ℤ) ≤ heavyNorm (h (a + e)) := by
    exact Nat.find_min hex (m := e) (by omega)
  have hdn : heavyNorm (h (a + (e + 1))) = 2 * n := by
    have := heavyNorm_adj (hg (a + e))
    have e1 : a + (e + 1) = a + e + 1 := by omega
    rw [e1] at hd1 ⊢
    omega
  set d := e + 1 with hdd
  have hnd : n ≤ d := by
    have := heavyNorm_ray_le hg a d
    omega
  -- the segment
  have hpath := Glue.isPath_raySegment hω.1 hh.2 hg a d
  have hgd := hgeo a d
  have hv := hvii (h a) (h (a + d)) hNa hdn _ hpath hgd
  rw [Glue.length_raySegment, heavySeg_countP] at hv
  have hcost : (∑ k ∈ Finset.range d, (ω (heavyRayEdge h hg (a + k)) : ℝ)) ≤ 2 * B * n := by
    have h1 : (passageTime ω (h a) (h (a + d)) : ℝ) ≤ 2 * B * n := by
      have t1 := Glue.passageTime_le ω (raySegment h hg a d)
      have tri := Shape.passageTime_triangle ω (h a) 0 (h (a + d))
      have hs1 := hshape (h a) (by push_cast; omega)
      have hs2 := hshape (h (a + d)) (by push_cast; omega)
      rw [Shape.passageTime_symm ω (h a) 0] at tri
      have : (passageTime ω (h a) (h (a + d)) : ℝ) ≤ passageTime ω 0 (h a) + passageTime ω 0 (h (a + d)) :=
        by exact_mod_cast tri
      linarith
    have h2 : (walkCost ω (raySegment h hg a d) : ℝ) = passageTime ω (h a) (h (a + d)) := by
      rw [hgd]
    rw [heavySeg_walkCost] at h2
    rw [← NNReal.coe_sum] at *
    simpa [h2] using h1
  set K1 := (Finset.range d).filter fun k => t < (ω (heavyRayEdge h hg (a + k)) : ℝ) with hK1def
  set K2 := K1.filter fun k => M < (ω (heavyRayEdge h hg (a + k)) : ℝ) with hK2def
  set K3 := K1.filter fun k => ¬ M < (ω (heavyRayEdge h hg (a + k)) : ℝ) with hK3def
  have hK2 : (K2.card : ℝ) * M ≤ 2 * B * n := by
    calc (K2.card : ℝ) * M = ∑ _k ∈ K2, M := by simp
      _ ≤ ∑ k ∈ K2, (ω (heavyRayEdge h hg (a + k)) : ℝ) :=
          Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2.le
      _ ≤ ∑ k ∈ Finset.range d, (ω (heavyRayEdge h hg (a + k)) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun _ _ _ => by positivity
      _ ≤ 2 * B * n := hcost
  have hMpos : 8 * B < M * γ := by
    have := (div_lt_iff₀ hγ).1 hM
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hK2lt : (K2.card : ℝ) < γ * n / 4 := by
    by_contra hc
    push Not at hc
    have : γ * n / 4 * M ≤ K2.card * M := by
      have hMp : 0 < M := by
        have : 0 ≤ 8 * B / γ := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right hc hMp.le
    nlinarith
  have hsum : (K1.card : ℝ) = K2.card + K3.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := K1)
      (fun k => M < (ω (heavyRayEdge h hg (a + k)) : ℝ))).symm
  have hdR : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have hinjE : Function.Injective fun k : ℕ => heavyRayEdge h hg (a + k) :=
    (heavyRayEdge_injective hg hinj).comp (add_right_injective a)
  refine ⟨K3.image fun k => heavyRayEdge h hg (a + k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinjE]
    have hv' : γ * d < (K1.card : ℝ) := hv
    nlinarith
  · intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨hk0, hk3⟩ := Finset.mem_filter.1 hk1
    refine ⟨?_, hk3, not_lt.1 hk2, a + k, by omega, rfl⟩
    intro hbox
    have := hbox (h (a + k + 1)) (by simp [heavyRayEdge])
    have h4 := ha_max (a + k + 1) (by omega)
    simp only [heavyNorm] at h4
    omega

end AhlbergHoffman.A2.PartD
