/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.EscapeHitAux
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime

/-!
# Helpers for `geodesic_through_block_end`

Part IV, Section 2.1. Pathwise facts on a bigeodesic `q` and a configuration `ω`
(no uniqueness of geodesics is used beyond the existence of the walks `Geo(q_0, y)`, `Geo(y, ·)`):

* `twoLegHit_hit`: if a two-leg route `G₁ ++ G₂` from `q_i` to `q_{j'}` through `y` has excess below the
  block bound `K` of `q[a, b]` (`i < a ≤ b < j'`), then one leg meets `q[a, b]`;
* `twoLegHit_hits`: the version for the oriented arm `q^σ`: when `Geo(q_0, y)` misses the arm beyond `k`, the
  geodesic `y → q^σ_j` meets `q^σ[k, m]`;
* `twoLegHit_line_between`: three points of a bigeodesic in line order have additive passage times;
* `twoLegHit_arm`: the arm segment `q^σ_m → q^σ_j` is a geodesic walk with the listed vertices.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-! ### Elementary facts on passage times and walks -/

/-- Reversing a walk does not change its cost. -/
theorem twoLegHit_walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse,
    List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (SimpleGraph.Dart.edge_symm d)

/-- The reverse of a geodesic walk is a geodesic walk. -/
theorem twoLegHit_isGeodesic_reverse {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) : IsGeodesic ω p.reverse := by
  unfold IsGeodesic at hp ⊢
  rw [twoLegHit_walkCost_reverse, hp, Shape.passageTime_symm]

/-- A copy of a geodesic walk with equal endpoints is a geodesic walk. -/
theorem twoLegHit_isGeodesic_copy {ω : Config} {u v u' v' : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) (hu : u = u') (hv : v = v') : IsGeodesic ω (p.copy hu hv) := by
  subst hu hv
  exact hp

/-- Real-valued symmetry of passage times. -/
theorem twoLegHit_passageTime_symm (ω : Config) (u v : ℤ × ℤ) :
    (passageTime ω u v : ℝ) = passageTime ω v u :=
  congrArg (fun x : NNReal => (x : ℝ)) (Shape.passageTime_symm ω u v)

/-- Real-valued triangle inequality for passage times. -/
theorem twoLegHit_passageTime_triangle (ω : Config) (u v w : ℤ × ℤ) :
    (passageTime ω u w : ℝ) ≤ passageTime ω u v + passageTime ω v w := by
  exact_mod_cast Shape.passageTime_triangle ω u v w

/-- The cost of a geodesic walk, in the reals. -/
theorem twoLegHit_walkCost_of_isGeodesic {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v}
    (hp : IsGeodesic ω p) : (walkCost ω p : ℝ) = passageTime ω u v :=
  congrArg (fun x : NNReal => (x : ℝ)) hp

/-! ### Segments of a bigeodesic -/

/-- Additivity of the segment cost along a line. -/
theorem twoLegHit_lineSegmentCost_add (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) :
    lineSegmentCost ω q hq x z = lineSegmentCost ω q hq x y + lineSegmentCost ω q hq y z := by
  unfold lineSegmentCost
  rw [← Finset.Ico_union_Ico_eq_Ico hxy hyz,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive x y z)]

/-- Three points of a bigeodesic in line order have additive passage times. -/
theorem twoLegHit_line_between (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hbi : IsBigeodesic ω q) {x y z : ℤ}
    (h : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)) :
    (passageTime ω (q x) (q z) : ℝ) =
      passageTime ω (q x) (q y) + passageTime ω (q y) (q z) := by
  have key : ∀ {x y z : ℤ}, x ≤ y → y ≤ z → (passageTime ω (q x) (q z) : ℝ) =
      passageTime ω (q x) (q y) + passageTime ω (q y) (q z) := by
    intro x y z hxy hyz
    rw [← escapeHit_lineSegmentCost_eq ω q hq hbi x z (hxy.trans hyz),
      ← escapeHit_lineSegmentCost_eq ω q hq hbi x y hxy,
      ← escapeHit_lineSegmentCost_eq ω q hq hbi y z hyz]
    exact twoLegHit_lineSegmentCost_add ω q hq hxy hyz
  rcases h with ⟨hxy, hyz⟩ | ⟨hzy, hyx⟩
  · exact key hxy hyz
  · have := key hzy hyx
    rw [twoLegHit_passageTime_symm ω (q x) (q z), twoLegHit_passageTime_symm ω (q x) (q y),
      twoLegHit_passageTime_symm ω (q y) (q z)]
    linarith

/-- The vertices of the prefix of a path, read off `getVert`. -/
theorem twoLegHit_getVert_rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) {m i : ℕ}
    (hi : i ≤ m) : (Glue.rayPrefix g hg m).getVert i = g i := by
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [Glue.length_rayPrefix]; exact hi)]
  simp [Glue.support_rayPrefix]

/-- The forward segment of a bigeodesic from `q x` of length `n` is a geodesic walk through `q (x + t)`. -/
theorem twoLegHit_segment (ω : Config) (q : ℤ → ℤ × ℤ) (hbi : IsBigeodesic ω q) (x : ℤ) (n : ℕ) :
    ∃ p : grid.Walk (q x) (q (x + n)), IsGeodesic ω p ∧ p.length = n ∧
      ∀ t : ℕ, t ≤ n → p.getVert t = q (x + t) := by
  obtain ⟨hg, hgeo⟩ := hbi x
  have h0 : (fun k : ℕ => q (x + (k : ℤ))) 0 = q x := by simp
  refine ⟨(Glue.rayPrefix (fun k : ℕ => q (x + (k : ℤ))) hg n).copy h0 rfl, ?_, ?_, ?_⟩
  · exact twoLegHit_isGeodesic_copy (Glue.isGeodesic_rayPrefix hg hgeo n) h0 rfl
  · simp [Glue.length_rayPrefix]
  · intro t ht
    rw [SimpleGraph.Walk.getVert_copy]
    exact twoLegHit_getVert_rayPrefix _ hg ht

/-- The arm segment `q^σ_m → q^σ_j` of a bigeodesic, `m ≤ j`, `σ = ±1`: a geodesic walk of length
`j - m` through `q^σ_{m + i}`. -/
theorem twoLegHit_arm (ω : Config) (q : ℤ → ℤ × ℤ) (hbi : IsBigeodesic ω q) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (m j : ℕ) (hmj : m ≤ j) :
    ∃ p : grid.Walk (q (σ * (m : ℤ))) (q (σ * (j : ℤ))), IsGeodesic ω p ∧ p.length = j - m ∧
      ∀ i : ℕ, i ≤ j - m → p.getVert i = q (σ * ((m : ℤ) + (i : ℤ))) := by
  rcases hσ with rfl | rfl
  · obtain ⟨p, hp, hl, hv⟩ := twoLegHit_segment ω q hbi (m : ℤ) (j - m)
    have e1 : (m : ℤ) = 1 * (m : ℤ) := by simp
    have e2 : (m : ℤ) + ((j - m : ℕ) : ℤ) = 1 * (j : ℤ) := by omega
    refine ⟨p.copy (congrArg q e1) (congrArg q e2), ?_, ?_, ?_⟩
    · exact twoLegHit_isGeodesic_copy hp _ _
    · simp [hl]
    · intro i hi
      rw [SimpleGraph.Walk.getVert_copy, hv i hi]
      simp
  · obtain ⟨p, hp, hl, hv⟩ := twoLegHit_segment ω q hbi (-(j : ℤ)) (j - m)
    have e1 : -(j : ℤ) + ((j - m : ℕ) : ℤ) = -1 * (m : ℤ) := by omega
    have e2 : -(j : ℤ) = -1 * (j : ℤ) := by simp
    refine ⟨p.reverse.copy (congrArg q e1) (congrArg q e2), ?_, ?_, ?_⟩
    · exact twoLegHit_isGeodesic_copy (twoLegHit_isGeodesic_reverse hp) _ _
    · simp [hl]
    · intro i hi
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_reverse, hl,
        hv (j - m - i) (by omega)]
      congr 1
      omega

/-! ### The two-leg route meets the block -/

/-- **The two-leg hit.** If the route `G₁ ++ G₂` from `q_i` to `q_{j'}` through `y` (`i < a ≤ b < j'`) has
excess less than the block bound `K` of `q[a, b]`, one of the two legs meets `q[a, b]`. -/
theorem twoLegHit_hit (ω : Config) (q : ℤ → ℤ × ℤ) (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (hbi : IsBigeodesic ω q) {a b i j' : ℤ} (hia : i < a) (hab : a ≤ b) (hbj : b < j') (K : ℝ)
    (hK : BlockTest ω q hq a b K) {u v y : ℤ × ℤ} (hu : u = q i) (hv : v = q j')
    (G₁ : grid.Walk u y) (G₂ : grid.Walk y v) (hG₁ : IsGeodesic ω G₁) (hG₂ : IsGeodesic ω G₂)
    (hexc : (passageTime ω u y : ℝ) + passageTime ω y v < passageTime ω u v + K) :
    ∃ w ∈ q '' Set.Icc a b, w ∈ G₁.support ∨ w ∈ G₂.support := by
  subst hu hv
  by_contra hno
  push Not at hno
  have havoid : ∀ z ∈ (G₁.append G₂).support, z ∉ q '' Set.Icc a b := by
    intro z hz hzS
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact (hno z hzS).1 hz
    · exact (hno z hzS).2 hz
  have hblock := hK i j' hia hbj (G₁.append G₂) havoid
  have hseg := escapeHit_lineSegmentCost_eq ω q hq hbi i j' (by omega)
  have hcost : (walkCost ω (G₁.append G₂) : ℝ) = passageTime ω (q i) y + passageTime ω y (q j') := by
    rw [Glue.walkCost_append, NNReal.coe_add, twoLegHit_walkCost_of_isGeodesic hG₁,
      twoLegHit_walkCost_of_isGeodesic hG₂]
  rw [hseg, hcost] at hblock
  linarith

/-- **The geodesic to a far point of the arm meets the block.** For `σ = ±1`, `2 T(q_0, y) < k`,
`Geo(q_0, y)` missing the arm `q^σ_i`, `i ≥ k`, and the block test of bound `k` on `q^σ[k, m]`, every
geodesic `G` from `y` to `q^σ_j` (`j > m`) passes through some `q^σ_i` with `k ≤ i ≤ m`. -/
theorem twoLegHit_hits (ω : Config) (q : ℤ → ℤ × ℤ) (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (hbi : IsBigeodesic ω q) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (k m : ℕ) (hkm : k ≤ m)
    (hblock : BlockTest ω q hq (if σ = 1 then (k : ℤ) else -(m : ℤ))
      (if σ = 1 then (m : ℤ) else -(k : ℤ)) (k : ℝ))
    (y : ℤ × ℤ) (hy : 2 * (passageTime ω (q 0) y : ℝ) < k)
    (G₁ : grid.Walk (q 0) y) (hG₁ : IsGeodesic ω G₁)
    (hmiss : ∀ i : ℕ, k ≤ i → q (σ * (i : ℤ)) ∉ geoSet ω (q 0) y) (j : ℕ) (hj : m < j)
    (G₂ : grid.Walk y (q (σ * (j : ℤ)))) (hG₂ : IsGeodesic ω G₂) :
    ∃ i : ℕ, k ≤ i ∧ i ≤ m ∧ q (σ * (i : ℤ)) ∈ G₂.support := by
  have hk0 : (0 : ℤ) < k := by
    have h0 : (0 : ℝ) ≤ passageTime ω (q 0) y := NNReal.coe_nonneg _
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hsym := twoLegHit_passageTime_symm ω (q 0) y
  rcases hσ with rfl | rfl
  · simp only [ite_true] at hblock
    have hexc : (passageTime ω (q 0) y : ℝ) + passageTime ω y (q (1 * (j : ℤ))) <
        passageTime ω (q 0) (q (1 * (j : ℤ))) + k := by
      have h1 := twoLegHit_passageTime_triangle ω y (q 0) (q (1 * (j : ℤ)))
      rw [← hsym] at h1
      linarith
    obtain ⟨w, ⟨n, hn, rfl⟩, hw⟩ := twoLegHit_hit ω q hq hbi (a := (k : ℤ)) (b := (m : ℤ))
      (i := 0) (j' := (j : ℤ)) hk0 (by exact_mod_cast hkm) (by exact_mod_cast hj) (k : ℝ) hblock
      (u := q 0) (v := q (1 * (j : ℤ))) (y := y) rfl (by simp) G₁ G₂ hG₁ hG₂ hexc
    obtain ⟨hn1, hn2⟩ := hn
    have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hqn : q (1 * ((n.toNat : ℕ) : ℤ)) = q n := by rw [hn']; congr 1; ring
    rcases hw with hw | hw
    · exfalso
      refine hmiss n.toNat (by omega) ?_
      rw [hqn]
      exact ⟨G₁, hG₁, hw⟩
    · refine ⟨n.toNat, by omega, by omega, ?_⟩
      rw [hqn]
      exact hw
  · simp only [show ¬ ((-1 : ℤ) = 1) by norm_num, ite_false] at hblock
    have hexc : (passageTime ω (q (-1 * (j : ℤ))) y : ℝ) + passageTime ω y (q 0) <
        passageTime ω (q (-1 * (j : ℤ))) (q 0) + k := by
      have h1 := twoLegHit_passageTime_triangle ω (q (-1 * (j : ℤ))) (q 0) y
      have h2 := twoLegHit_passageTime_triangle ω (q (-1 * (j : ℤ))) y (q 0)
      have h3 := twoLegHit_passageTime_symm ω (q (-1 * (j : ℤ))) (q 0)
      rw [← hsym] at h2 ⊢
      linarith
    obtain ⟨w, ⟨n, hn, rfl⟩, hw⟩ := twoLegHit_hit ω q hq hbi (a := -(m : ℤ)) (b := -(k : ℤ))
      (i := -(j : ℤ)) (j' := 0) (by omega) (by omega) (by omega) (k : ℝ) hblock
      (u := q (-1 * (j : ℤ))) (v := q 0) (y := y) (by simp) rfl G₂.reverse G₁.reverse
      (twoLegHit_isGeodesic_reverse hG₂) (twoLegHit_isGeodesic_reverse hG₁) hexc
    obtain ⟨hn1, hn2⟩ := hn
    have hn' : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hqn : q (-1 * (((-n).toNat : ℕ) : ℤ)) = q n := by rw [hn']; congr 1; ring
    rcases hw with hw | hw
    · refine ⟨(-n).toNat, by omega, by omega, ?_⟩
      rw [hqn]
      simpa [SimpleGraph.Walk.support_reverse] using hw
    · exfalso
      refine hmiss (-n).toNat (by omega) ?_
      rw [hqn]
      exact ⟨G₁, hG₁, by simpa [SimpleGraph.Walk.support_reverse] using hw⟩

end AhlbergHoffman.A2.EndBoundary
