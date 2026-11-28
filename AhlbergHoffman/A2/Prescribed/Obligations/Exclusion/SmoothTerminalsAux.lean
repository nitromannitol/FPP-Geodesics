/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.PrefixLimitNonemptyAux
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Exist.MeanLimit
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Helpers for `exists_deterministic_terminals_of_smooth`

* `smoothTerminals_mem_tail`, `smoothTerminals_tendsto`: lattice roundings `z k` of `k • u` tend to
  a set `U` of unit directions containing `u`, along the terminal filter;
* `smoothTerminals_eventually_long`: the terminals of a deep tail are far from every root;
* `smoothTerminals_eventually_geodesic_prefix`: if `D_x(U) ⊆ {g}` on a metric configuration, then the
  geodesics to a deterministic sequence of terminals tending to `U` eventually begin with every
  prescribed prefix of `g` (compactness of the rooted path box).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A lattice point within distance `1` of `N • u`, for `u` a unit vector and `N ≥ 2 j + 4`, lies in the
tail `terminalTail U (j + 1)` of any set `U ∋ u`. -/
theorem smoothTerminals_mem_tail {U : Set Plane} {u : Plane} (hu : u ∈ U) (hu1 : ‖u‖ = 1)
    {z : ℤ × ℤ} {N : ℝ} {j : ℕ} (hN : 2 * (j : ℝ) + 4 ≤ N) (hz : ‖toPlane z - N • u‖ ≤ 1) :
    z ∈ terminalTail U (j + 1) := by
  have hNpos : 0 < N := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hb : ‖N • u‖ = N := by
    rw [norm_smul, hu1, Real.norm_eq_abs, abs_of_pos hNpos, mul_one]
  have hnorm : N - 1 ≤ ‖toPlane z‖ := by
    have h := abs_norm_sub_norm_le (toPlane z) (N • u)
    rw [abs_le] at h
    linarith [h.1]
  have hb0 : N • u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb
    exact hNpos.ne hb
  refine ⟨?_, ?_⟩
  · -- escape of the terminal
    have h1 := R418.norm_toPlane_le_abs_add_abs z
    have h2 : (j : ℝ) + 1 < max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
      rcases le_total |(z.1 : ℝ)| |(z.2 : ℝ)| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h3 : ((j + 1 : ℕ) : ℤ) < max |z.1| |z.2| := by
      have : (((j + 1 : ℕ) : ℤ) : ℝ) < ((max |z.1| |z.2| : ℤ) : ℝ) := by
        push_cast
        exact h2
      exact_mod_cast this
    exact h3
  · -- the direction of the terminal is close to `u`
    have hupos : 0 < (((j + 1 : ℕ) : ℝ)) := by positivity
    have hdist : dist (unitDir z) u ≤ 2 / N := by
      have hs : ‖N • u‖⁻¹ • (N • u) = u := by
        rw [hb, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
      rw [dist_eq_norm]
      have := R418.Trap.norm_unitDir_sub_le (a := toPlane z) (b := N • u) hb0
      rw [hs, hb] at this
      refine this.trans ?_
      rw [div_le_div_iff_of_pos_right hNpos]
      linarith
    have hinf : Metric.infDist (unitDir z) U ≤ dist (unitDir z) u :=
      Metric.infDist_le_dist_of_mem hu
    refine lt_of_le_of_lt (hinf.trans hdist) ?_
    rw [div_lt_div_iff₀ hNpos hupos]
    push_cast
    linarith

/-- The lattice roundings `z k` of `k • u`, `u` a unit vector in `U`, tend to `U` along the terminal
filter. -/
theorem smoothTerminals_tendsto {U : Set Plane} {u : Plane} (hu : u ∈ U) (hu1 : ‖u‖ = 1)
    {z : ℕ → ℤ × ℤ} (hz : ∀ k : ℕ, ‖toPlane (z k) - (k : ℝ) • u‖ ≤ 1) :
    Tendsto z atTop (terminalFilter U) := by
  refine (terminalFilter_hasBasis U).tendsto_right_iff.2 fun j _ => ?_
  filter_upwards [eventually_ge_atTop (2 * j + 4)] with k hk
  refine smoothTerminals_mem_tail hu hu1 ?_ (hz k)
  have : ((2 * j + 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast at this
  exact this

/-- Along a sequence of terminals tending to `U`, eventually the terminal lies in the tail `j` and every
walk from the root `x` to it has length `> m`. -/
theorem smoothTerminals_eventually_long {U : Set Plane} {z : ℕ → ℤ × ℤ}
    (hz : Tendsto z atTop (terminalFilter U)) (x : ℤ × ℤ) (m j : ℕ) :
    ∀ᶠ k in atTop, z k ∈ terminalTail U (j + 1) ∧ ∀ p : grid.Walk x (z k), m < p.length := by
  have h := hz.eventually (terminalTail_mem_terminalFilter U (j + m + x.1.natAbs + x.2.natAbs))
  filter_upwards [h] with k hk
  refine ⟨terminalTail_succ_subset (by omega) hk, fun p => ?_⟩
  have h0 := prefixLimitAux_length_gt hk p
  have h1 : |x.1| = (x.1.natAbs : ℤ) := Int.abs_eq_natAbs x.1
  have h2 : |x.2| = (x.2.natAbs : ℤ) := Int.abs_eq_natAbs x.2
  have : (m : ℤ) < (p.length : ℤ) := by omega
  exact_mod_cast this

/-- **Compactness step.** On a metric configuration, if `D_x(U) ⊆ {g}` and `z k → U`, then for every depth
`m` the geodesics from `x` to `z k` eventually have length `> m` and begin with `g 0, …, g m`. -/
theorem smoothTerminals_eventually_geodesic_prefix {ω : Config} (hω : IsMetricConfig ω)
    {U : Set Plane} {z : ℕ → ℤ × ℤ} (hz : Tendsto z atTop (terminalFilter U)) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hD : prefixLimitSet ω x U ⊆ {g}) (m : ℕ) :
    ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = g l := by
  classical
  by_contra hcon
  have hfreq : ∃ᶠ k in atTop, ¬ ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = g l := Filter.not_eventually.1 hcon
  choose p hp using fun k : ℕ => (hω.2.2 x (z k)).exists
  set bad : Set ℕ := {k | ¬ ∃ q : grid.Walk x (z k), IsGeodesic ω q ∧ m < q.length ∧
    ∀ l ≤ m, q.getVert l = g l} with hbad
  have : NeBot (atTop ⊓ 𝓟 bad) := Filter.frequently_iff_neBot.1 hfreq
  obtain ⟨g', -, hg'⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt_of_frequently
    (l := atTop ⊓ 𝓟 bad) (f := fun k i => (p k).getVert i)
    (Filter.Eventually.of_forall fun k => R418.Trap.getVert_mem_pathBox (p k)).frequently
  have hmem : g' ∈ prefixLimitSet ω x U := by
    refine mem_prefixLimitSet_iff.2 fun m' j => ?_
    have hagree := R418.Trap.frequently_agree_of_mapClusterPt hg' m'
    have hlate : ∀ᶠ k in atTop ⊓ 𝓟 bad,
        z k ∈ terminalTail U (j + 1) ∧ ∀ q : grid.Walk x (z k), m' < q.length :=
      (smoothTerminals_eventually_long hz x m' j).filter_mono inf_le_left
    obtain ⟨k, hk1, hk2, hk3⟩ := (hagree.and_eventually hlate).exists
    exact ⟨z k, hk2, p k, hp k, hk3 _, hk1⟩
  have hg'eq : g' = g := hD hmem
  have hagree := R418.Trap.frequently_agree_of_mapClusterPt hg' m
  have hlate : ∀ᶠ k in atTop ⊓ 𝓟 bad, ∀ q : grid.Walk x (z k), m < q.length :=
    ((smoothTerminals_eventually_long hz x m 0).mono fun k hk => hk.2).filter_mono inf_le_left
  have hbadev : ∀ᶠ k in atTop ⊓ 𝓟 bad, k ∈ bad :=
    eventually_inf_principal.2 (Filter.Eventually.of_forall fun k hk => hk)
  obtain ⟨k, ⟨hA, hL⟩, hB⟩ := ((hagree.and_eventually hlate).and_eventually hbadev).exists
  exact hB ⟨p k, hp k, hL _, fun i hi => by rw [← hg'eq]; exact hA i hi⟩

end AhlbergHoffman.A2.Prescribed
