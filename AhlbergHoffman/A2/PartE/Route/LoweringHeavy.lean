/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesProb
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesRay
public import AhlbergHoffman.A2.PartD.Route.HeavyEdges

/-!
# Heavy edges of a ray in `E(K_{2n}) ∖ E(K_n)`

On a `1 - o(1)` event a ray from `0` has at least
`(γ/2) n` edges `e` forward along its segment after the last visit of `K_n`, in `E(K_{2n}) ∖ E(K_n)`, with
`t < ω_e ≤ M`. The result `PartD.exists_eligible_heavy_edges` states every clause except the box clause
"`e ∈ E(K_{2n})`" and the last-visit clause; its proof helper `PartD.heavyEdges_of_ray` has both in its proof
but not in its statement. Here the helper is restated with both clauses
(`heavyEdges_in_box_of_ray`) and the proof of `PartD.exists_eligible_heavy_edges` is rerun with it
(`exists_eligible_heavy_edges_in_box`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

/-- The deterministic core: on a metric configuration, if the geodesic segments from `∂K_n` to
`∂K_{2n}` carry more than `γ` times their length heavy edges and the passage times from `0` to points of `K_{2n}`
are at most `B n`, then every ray `h` from `0` has, forward after its last visit `k` of `K_n` (and before its first
visit of `∂K_{2n}`), at least `γ n / 2` edges outside `E(K_n)` and inside `E(K_{2n})` of weight in `(t, M]`.
This is `PartD.heavyEdges_of_ray` with the clauses `e ∈ E(K_{2n})` and "after the last visit" added. -/
theorem heavyEdges_in_box_of_ray {ω : Config} (hω : IsMetricConfig ω) {n : ℕ} {t γ B M : ℝ}
    (hγ : 0 < γ) (hB : 0 ≤ B) (hM : 8 * B / γ < M)
    (hshape : ∀ z : ℤ × ℤ, heavyNorm z ≤ ((2 * n : ℕ) : ℤ) → (passageTime ω 0 z : ℝ) ≤ B * n)
    (hvii : ∀ x y : ℤ × ℤ, heavyNorm x = n → heavyNorm y = 2 * n → ∀ p : grid.Walk x y, p.IsPath →
      IsGeodesic ω p → γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω 0) :
    ∃ k : ℕ, n ≤ k ∧ IsLastVisit h n k ∧ ∃ F : Finset Edge, γ * n / 2 ≤ (F.card : ℝ) ∧
      ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧ (ω e : ℝ) ≤ M ∧
        ∃ j, k ≤ j ∧ s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  classical
  obtain ⟨hg, hgeo⟩ := hh.2
  have hinj : Function.Injective h := (Glue.isRay_planar hω.1 hh.2).injective
  have hN0 : heavyNorm (h 0) = 0 := by simp [hh.1, heavyNorm]
  have hle : ∀ k, heavyNorm (h k) ≤ k := fun k => by
    have := heavyNorm_ray_le hg 0 k
    simpa [hN0] using this
  have hfin : ∀ m : ℕ, {k : ℕ | heavyNorm (h k) ≤ m}.Finite := fun m =>
    (heavyNorm_box_finite m).preimage (s := {z : ℤ × ℤ | heavyNorm z ≤ m}) hinj.injOn
  -- last visit of `K_n`
  have hne : {k : ℕ | heavyNorm (h k) ≤ n}.Nonempty :=
    ⟨0, by show heavyNorm (h 0) ≤ n; rw [hN0]; positivity⟩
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
  have hlast : IsLastVisit h n a := ⟨ha_mem, ha_max⟩
  refine ⟨a, hna, hlast, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp, by simp⟩
  -- first visit of `∂K_{2n}` after `a`
  have hex : ∃ d : ℕ, 2 * (n : ℤ) ≤ heavyNorm (h (a + d)) := by
    obtain ⟨m, hm⟩ := (hfin (2 * n)).bddAbove
    refine ⟨m + 1, ?_⟩
    by_contra hc
    have : a + (m + 1) ≤ m := hm (by simp only [mem_ofPred_eq]; push_cast; omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.find hex := ⟨_, rfl⟩
  have hd1 : 2 * (n : ℤ) ≤ heavyNorm (h (a + d)) := by rw [hd]; exact Nat.find_spec hex
  have hdmin : ∀ m, m < d → heavyNorm (h (a + m)) < 2 * (n : ℤ) := fun m hm => by
    have := Nat.find_min hex (m := m) (by omega)
    omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [add_zero] at hd1
    omega
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hd2 : heavyNorm (h (a + e)) < 2 * (n : ℤ) := hdmin e (by omega)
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
    have hkd : k < d := Finset.mem_range.1 hk0
    refine ⟨?_, ?_, hk3, not_lt.1 hk2, a + k, by omega, rfl⟩
    · intro hbox
      have := hbox (h (a + k + 1)) (by simp [heavyRayEdge])
      have h4 := ha_max (a + k + 1) (by omega)
      simp only [heavyNorm] at h4
      omega
    · intro v hv
      have hv' : v = h (a + k) ∨ v = h (a + k + 1) := by
        simpa [heavyRayEdge] using hv
      have b1 : heavyNorm (h (a + k)) ≤ 2 * (n : ℤ) := (hdmin k hkd).le
      have b2 : heavyNorm (h (a + k + 1)) ≤ 2 * (n : ℤ) := by
        rcases Nat.lt_or_ge (k + 1) d with hlt | hge
        · exact (hdmin (k + 1) hlt).le
        · have hkd' : a + k + 1 = a + d := by omega
          rw [hkd', hdn]
      show max |v.1| |v.2| ≤ ((2 * n : ℕ) : ℤ)
      push_cast
      rcases hv' with rfl | rfl
      · exact b1
      · exact b2

/-- **Heavy edges along a ray.** On the `1 - o(1)` event `C_n`, `g[x_n, y_n] ⊆
E(K_{2n}) ∖ E(K_n)` has `> γ n` heavy edges, and at least `(γ/2) n` edges `e` along `g[x_n, y_n]` satisfy
`t < ω_e ≤ M`, where `x_n` is the last visit of `K_n` and `y_n` the first visit of `∂K_{2n}` after it.

Under A2 there are the constants `t, δ, γ` of A2 (vii) (with (vii)(a) for every edge), `A0, M, L` with
`M > max (t, 4 A0 / γ)`, and measurable events `C n` with `P (C n) → 1` such that on `C n` geodesics between points
of `K_{2n}` have length at most `L · 2n` (A2 (vi)) and, on a metric configuration, every ray `h` from `0` (in
particular `G_a(0)`) has a last visit `k ≥ n` of `K_n` and a set `F` of at least `γ n / 2` edges, each outside
`E(K_n)` and inside `E(K_{2n})`, with `t < ω_e ≤ M`, traversed forward by `h` at an index `j ≥ k`. This is
`PartD.exists_eligible_heavy_edges` with the box clause `e ∈ E(K_{2n})` and the last-visit clause added. -/
theorem exists_eligible_heavy_edges_in_box (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ (t δ γ A0 M L : ℝ) (C : ℕ → Set Config), 0 < t ∧ 0 < δ ∧ 0 < γ ∧ 0 < A0 ∧ 0 ≤ L ∧
      max t (4 * A0 / γ) < M ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C n →
        (∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (IsMetricConfig ω → ∀ h ∈ rays ω 0, ∃ k : ℕ, n ≤ k ∧ IsLastVisit h n k ∧
          ∃ F : Finset Edge, γ * n / 2 ≤ (F.card : ℝ) ∧
            ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧
              (ω e : ℝ) ≤ M ∧ ∃ j, k ≤ j ∧ s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ))) := by
  obtain ⟨t, δ, γ, ht, hδ, hγ, ha, hb⟩ := hP.downwardFiniteEnergy
  obtain ⟨L, hL⟩ := hP.linearGeodesicLength
  obtain ⟨B, hB, hsh⟩ := heavy_exists_shape P hP
  have hL' : Tendsto (fun n => P (heavyEventLen (max L 0) n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n)) tendsto_id
    have hc : Tendsto (fun n : ℕ => P (heavyEventLen L n)) atTop (𝓝 1) := hL.comp h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hc tendsto_const_nhds
      (fun n => measure_mono fun ω hω x y hx hy p hp hg => ?_) (fun n => prob_le_one)
    refine (hω x y hx hy p hp hg).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  refine ⟨t, δ, γ, 2 * B + 1, max t (4 * (2 * B + 1) / γ) + 1, max L 0,
    fun n => heavyEventLen (max L 0) n ∩ heavyEventHeavy t γ n ∩ heavyEventShape B n,
    ht, hδ, hγ, by positivity, le_max_right _ _, by linarith [le_max_left t (4 * (2 * B + 1) / γ)],
    ha, fun n => ((measurableSet_heavyEventLen _ n).inter (measurableSet_heavyEventHeavy t γ n)).inter
      (measurableSet_heavyEventShape B n),
    heavy_tendsto_inter (fun n => (measurableSet_heavyEventLen _ n).inter
      (measurableSet_heavyEventHeavy t γ n)) (measurableSet_heavyEventShape B)
      (heavy_tendsto_inter (measurableSet_heavyEventLen _) (measurableSet_heavyEventHeavy t γ)
        hL' hb) hsh, ?_⟩
  intro n ω hω
  refine ⟨hω.1.1, fun hmet h hh => ?_⟩
  refine heavyEdges_in_box_of_ray hmet hγ hB ?_ hω.2 hω.1.2 hh
  have h1 : 8 * B / γ ≤ 4 * (2 * B + 1) / γ := by
    apply div_le_div_of_nonneg_right _ hγ.le
    linarith
  linarith [le_max_right t (4 * (2 * B + 1) / γ)]

end AhlbergHoffman.A2.PartE
