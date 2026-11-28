/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.Infra.Shape.Bypass
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Geometry of the sweep: auxiliary lemmas

Pathwise bookkeeping for `visits_box_of_sweep_excess_le`: the sup norm about the centre changes by at
most one along a step, so a walk from the inner to the outer boundary has an initial segment ending
at its first visit to the outer boundary; costs of walks under a configuration that does not exceed
another one, and that lowers the heavy bonds of a set `D` by `δ`, drop by `δ` times the number of
heavy bonds met.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.Prescribed

/-- The sup norm of `v - c`. -/
def excessGeometryNorm (c v : ℤ × ℤ) : ℤ := max |(v - c).1| |(v - c).2|

theorem excessGeometry_abs_step {a b : ℤ × ℤ} (h : grid.Adj a b) :
    |b.1 - a.1| ≤ 1 ∧ |b.2 - a.2| ≤ 1 := by
  rcases Shape.grid_adj_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

theorem excessGeometry_norm_step {c a b : ℤ × ℤ} (h : grid.Adj a b) :
    excessGeometryNorm c b ≤ excessGeometryNorm c a + 1 := by
  obtain ⟨h1, h2⟩ := excessGeometry_abs_step h
  have e1 := abs_sub_le b.1 a.1 c.1
  have e2 := abs_sub_le b.2 a.2 c.2
  simp only [excessGeometryNorm, Prod.fst_sub, Prod.snd_sub]
  omega

/-- A walk from the inner boundary to a point outside the outer box has an initial segment to its
first visit of the outer boundary, of length at least `n`, inside the outer box. -/
theorem excessGeometry_exists_exit {c a b : ℤ × ℤ} {n : ℕ} (hn : 0 < n) (p : grid.Walk a b)
    (ha : excessGeometryNorm c a = n) (hb : 2 * (n : ℤ) < excessGeometryNorm c b) :
    ∃ k, k ≤ p.length ∧ n ≤ k ∧ excessGeometryNorm c (p.getVert k) = 2 * n ∧
      ∀ i ≤ k, excessGeometryNorm c (p.getVert i) ≤ 2 * n := by
  classical
  have hgrow : ∀ i ≤ p.length, excessGeometryNorm c (p.getVert i) ≤ n + i := by
    intro i
    induction i with
    | zero => intro _; simp [ha]
    | succ i ih =>
      intro hi
      have h1 := excessGeometry_norm_step (c := c) (p.adj_getVert_succ (by omega : i < p.length))
      have h2 := ih (by omega)
      push_cast
      omega
  have hex : ∃ k, 2 * (n : ℤ) ≤ excessGeometryNorm c (p.getVert k) :=
    ⟨p.length, by rw [p.getVert_length]; omega⟩
  obtain ⟨k, hklen, hk, hlt⟩ : ∃ k, k ≤ p.length ∧ 2 * (n : ℤ) ≤ excessGeometryNorm c (p.getVert k) ∧
      ∀ i < k, excessGeometryNorm c (p.getVert i) < 2 * n :=
    ⟨Nat.find hex, Nat.find_min' hex (by rw [p.getVert_length]; omega), Nat.find_spec hex,
      fun i hi => lt_of_not_ge (Nat.find_min hex hi)⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [SimpleGraph.Walk.getVert_zero, ha] at hk
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hstep := excessGeometry_norm_step (c := c) (p.adj_getVert_succ (by omega : j < p.length))
  have hj := hlt j (Nat.lt_succ_self j)
  have heq : excessGeometryNorm c (p.getVert (j + 1)) = 2 * n := by omega
  have hg := hgrow (j + 1) hklen
  refine ⟨j + 1, hklen, by push_cast at hg; omega, heq, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i (j + 1) with h | h
  · exact (hlt i h).le
  · have : i = j + 1 := by omega
    subst this
    exact heq.le

theorem excessGeometry_take_support {u v : ℤ × ℤ} (p : grid.Walk u v) (k : ℕ) {y : ℤ × ℤ}
    (hy : y ∈ (p.take k).support) : ∃ i ≤ k, p.getVert i = y := by
  obtain ⟨m, hm, -⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hy
  rw [SimpleGraph.Walk.take_getVert] at hm
  exact ⟨k ⊓ m, inf_le_left, hm⟩

theorem excessGeometry_list_mono (ω ω' : Config) (hle : ∀ f, ω' f ≤ ω f)
    (L : List grid.Dart) :
    (L.map fun d => ω' ⟨d.edge, d.edge_mem⟩).sum ≤ (L.map fun d => ω ⟨d.edge, d.edge_mem⟩).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle _) ih

theorem excessGeometry_walkCost_mono (ω ω' : Config) (hle : ∀ f, ω' f ≤ ω f) {u v : ℤ × ℤ}
    (p : grid.Walk u v) : walkCost ω' p ≤ walkCost ω p :=
  excessGeometry_list_mono ω ω' hle p.darts

/-- On a list of darts lying in `D`, the output cost is below the input cost by `δ` times the number
of heavy bonds. -/
theorem excessGeometry_list_drop (ω ω' : Config) (t δ : ℝ) (D : Finset Edge)
    (hdec : ∀ f ∈ D, ω' f ≤ ω f) (hlow : ∀ f ∈ D, t < (ω f : ℝ) → (ω' f : ℝ) < t - δ)
    (L : List grid.Dart) (hL : ∀ d ∈ L, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ D) :
    δ * ((L.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ) : ℝ) +
        (((L.map fun d => ω' ⟨d.edge, d.edge_mem⟩).sum : ℝ≥0) : ℝ) ≤
      (((L.map fun d => ω ⟨d.edge, d.edge_mem⟩).sum : ℝ≥0) : ℝ) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hd := hL d List.mem_cons_self
    have ih' := ih fun d' hd' => hL d' (List.mem_cons_of_mem _ hd')
    have hdec' := NNReal.coe_le_coe.2 (hdec _ hd)
    by_cases hh : t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ)
    · have hl := hlow _ hd hh
      simp only [List.map_cons, List.sum_cons, List.countP_cons, hh, decide_true, ite_true,
        NNReal.coe_add, Nat.cast_add, Nat.cast_one]
      nlinarith
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, hh, decide_false,
        NNReal.coe_add, Nat.cast_add]
      simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, add_zero]
      nlinarith

theorem excessGeometry_avoid_cost (ω ω' : Config) (S : Finset (ℤ × ℤ)) (D : Finset Edge)
    (hD : ∀ f : Edge, f ∈ D ↔ ∀ v ∈ (f : Sym2 (ℤ × ℤ)), v ∈ S)
    (hout : ∀ f : Edge, f ∉ D → ω' f = ω f) {x z : ℤ × ℤ} (p : grid.Walk x z)
    (hp : ∀ v ∈ S, v ∉ p.support) : walkCost ω' p = walkCost ω p := by
  unfold walkCost
  congr 1
  apply List.map_congr_left
  intro d hd
  apply hout
  rw [hD]
  intro hall
  have h1 : d.fst ∈ (⟨d.edge, d.edge_mem⟩ : Edge).1 := by simp [SimpleGraph.Dart.edge]
  exact hp _ (hall _ h1) (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p hd)

theorem excessGeometry_route_cost (ω ω' : Config) (hω : IsMetricConfig ω) (t δ γ M : ℝ)
    (hδ : 0 < δ) (w : ℤ × ℤ) (n : ℕ) (hn : M ≤ γ * n * δ) (c : ℤ × ℤ)
    (hc : c = w - ((n : ℤ), 0)) (S : Finset (ℤ × ℤ))
    (hS : ∀ v : ℤ × ℤ, v ∈ S ↔ max |(v - c).1| |(v - c).2| ≤ 2 * n) (D : Finset Edge)
    (hD : ∀ f : Edge, f ∈ D ↔ ∀ v ∈ (f : Sym2 (ℤ × ℤ)), v ∈ S)
    (hheavy : ∀ x y : ℤ × ℤ, max |(x - c).1| |(x - c).2| = n → max |(y - c).1| |(y - c).2| = 2 * n →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
        γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ))
    (hout : ∀ f : Edge, f ∉ D → ω' f = ω f) (hdec : ∀ f ∈ D, ω' f ≤ ω f)
    (hlow : ∀ f ∈ D, t < (ω f : ℝ) → (ω' f : ℝ) < t - δ) (x z : ℤ × ℤ) (hz : z ∉ S)
    (hexc : (passageTime ω x w : ℝ) + passageTime ω w z - passageTime ω x z ≤ M) :
    ∃ r : grid.Walk x z, (walkCost ω' r : ℝ) < passageTime ω x z := by
  classical
  have hle : ∀ f, ω' f ≤ ω f := fun f => by
    by_cases hf : f ∈ D
    · exact hdec f hf
    · rw [hout f hf]
  have hNw : excessGeometryNorm c w = n := by
    have h : w - c = ((n : ℤ), 0) := by rw [hc]; exact sub_sub_cancel _ _
    simp [excessGeometryNorm, h]
  have hNz : 2 * (n : ℤ) < excessGeometryNorm c z := lt_of_not_ge ((hS z).not.1 hz)
  have hnpos : 0 < n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    have hg : IsGeodesic ω (SimpleGraph.Walk.nil : grid.Walk c c) := by
      rw [IsGeodesic, Shape.passageTime_self, Shape.walkCost_nil]
    have := hheavy c c (by simp) (by simp) SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil hg
    simp at this
  obtain ⟨p1, hp1, -⟩ := hω.2.2 x w
  obtain ⟨p2, hp2, -⟩ := hω.2.2 w z
  have hp2path : p2.IsPath := Glue.isPath_of_isGeodesic hω.1 hp2
  obtain ⟨k, hklen, hnk, hNk, hNle⟩ := excessGeometry_exists_exit hnpos p2 hNw hNz
  have hqlen : (p2.take k).length = k := by
    rw [SimpleGraph.Walk.take_length]; exact inf_of_le_left hklen
  have hqpath : (p2.take k).IsPath := hp2path.take k
  have hqgeo : IsGeodesic ω (p2.take k) := R418.Trap.isGeodesic_take hp2 k
  have hheavy' := hheavy w (p2.getVert k) hNw hNk (p2.take k) hqpath hqgeo
  rw [hqlen] at hheavy'
  have hM0 : 0 ≤ M := by
    have h' : (passageTime ω x z : ℝ) ≤ passageTime ω x w + passageTime ω w z := by
      exact_mod_cast Shape.passageTime_triangle ω x w z
    linarith
  have hnδ : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hnpos) hδ
  have hγ : 0 ≤ γ := by
    by_contra hneg
    replace hneg : γ < 0 := not_le.1 hneg
    have h1 : γ * n * δ = γ * (n * δ) := by ring
    have := mul_neg_of_neg_of_pos hneg hnδ
    linarith
  have hMc : M < δ * ((p2.take k).darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ) := by
    calc M ≤ γ * n * δ := hn
      _ ≤ γ * k * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hnk) hγ) hδ.le
      _ < _ * δ := mul_lt_mul_of_pos_right hheavy' hδ
      _ = _ := mul_comm _ _
  have hqD : ∀ d ∈ (p2.take k).darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ D := by
    intro d hd
    rw [hD]
    intro v hv
    have hv' : v = d.fst ∨ v = d.snd := by
      simpa [SimpleGraph.Dart.edge] using hv
    rw [hS]
    rcases hv' with rfl | rfl
    · obtain ⟨i, hi, hiv⟩ := excessGeometry_take_support p2 k
        (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hd)
      rw [← hiv]
      exact hNle i hi
    · obtain ⟨i, hi, hiv⟩ := excessGeometry_take_support p2 k
        (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hd)
      rw [← hiv]
      exact hNle i hi
  have hB := excessGeometry_list_drop ω ω' t δ D hdec hlow (p2.take k).darts hqD
  have hc' : walkCost ω' p2 = walkCost ω' (p2.take k) + walkCost ω' (p2.drop k) := by
    rw [← Glue.walkCost_append, SimpleGraph.Walk.append_take_drop_eq]
  have hcc : walkCost ω p2 = walkCost ω (p2.take k) + walkCost ω (p2.drop k) :=
    (R418.Trap.walkCost_take_add_drop ω p2 k).symm
  have hcc_r : (walkCost ω p2 : ℝ) = walkCost ω (p2.take k) + walkCost ω (p2.drop k) := by
    rw [hcc, NNReal.coe_add]
  have hdrop : (walkCost ω' (p2.drop k) : ℝ) ≤ walkCost ω (p2.drop k) :=
    NNReal.coe_le_coe.2 (excessGeometry_walkCost_mono ω ω' hle _)
  have hp1le : (walkCost ω' p1 : ℝ) ≤ walkCost ω p1 :=
    NNReal.coe_le_coe.2 (excessGeometry_walkCost_mono ω ω' hle _)
  have hp1eq : (walkCost ω p1 : ℝ) = passageTime ω x w := by exact_mod_cast (show walkCost ω p1 = passageTime ω x w from hp1)
  have hp2eq : (walkCost ω p2 : ℝ) = passageTime ω w z := by exact_mod_cast (show walkCost ω p2 = passageTime ω w z from hp2)
  refine ⟨p1.append p2, ?_⟩
  rw [Glue.walkCost_append, hc', NNReal.coe_add, NNReal.coe_add]
  change δ * _ + (walkCost ω' (p2.take k) : ℝ) ≤ (walkCost ω (p2.take k) : ℝ) at hB
  linarith

end AhlbergHoffman.A2.Prescribed
