/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesProb

/-!
# Eligible heavy edges on rays from `0`

Under A2, on a good event of probability `1 - o(1)`, every ray from `0` has at least `γ n / 2` edges outside
`E(K_n)`, traversed after the last visit of `K_n`, of weight in `(t, M]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

/-- **Eligible heavy edges**: under A2 there are constants `t, δ, γ` of the heavy-edge condition in A2
(which includes `P(ω_e < t - δ | other edges) > δ`), `A0, M, L` with `M > max(t, 4 A0/γ)`, and measurable
events `C n` with `P(C n) → 1` such that on `C n ∩ {metric}`, every ray `h` from `0` has a set `F` of at least
`γ n / 2` edges, each outside `E(K_n)`, traversed by `h` at an index `j ≥ n` (the segment from the last visit of
`K_n` to the first visit of `∂K_{2n}`), with `t < ω_e ≤ M`; and on `C n` geodesic paths between points of `K_{2n}`
have length at most `L · 2n` (the geodesic-length condition in A2). Proof: the heavy-edge condition gives more than `γ n` heavy edges (length at least `n`),
the shape theorem gives total weight at most `A0 n` (`A0 > 4 μ(e₁)`), so fewer than `A0 n / M < γ n / 4` edges
exceed `M`. Roots other than `0` follow by translation. -/
theorem exists_eligible_heavy_edges_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ (t δ γ A0 M L : ℝ) (C : ℕ → Set Config), 0 < t ∧ 0 < δ ∧ 0 < γ ∧ 0 < A0 ∧ 0 ≤ L ∧
      max t (4 * A0 / γ) < M ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C n →
        (∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (IsMetricConfig ω → ∀ h ∈ rays ω 0, ∃ F : Finset Edge, γ * n / 2 ≤ (F.card : ℝ) ∧
          ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ t < (ω e : ℝ) ∧ (ω e : ℝ) ≤ M ∧
            ∃ j, n ≤ j ∧ s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ))) := by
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
  refine heavyEdges_of_ray hmet hγ hB ?_ hω.2 hω.1.2 hh
  have h1 : 8 * B / γ ≤ 4 * (2 * B + 1) / γ := by
    apply div_le_div_of_nonneg_right _ hγ.le
    linarith
  linarith [le_max_right t (4 * (2 * B + 1) / γ)]

end AhlbergHoffman.A2.PartD
