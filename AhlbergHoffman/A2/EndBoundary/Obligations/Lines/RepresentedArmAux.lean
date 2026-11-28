/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.TwoLegHit
public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Simultaneous representation of an arm of a line with block bounds

Helpers for `exists_representedEnd_of_hasBlockBounds`
(Part IV, Section 2.1).

For each site `y` the geodesic from `y` to `q^σ_m` (for a suitable far block end `m`, supplied by
`geodesic_through_block_end`) followed by the arm of `q` beyond `q^σ_m` is the representative `H y`.

* `representedArm_exists_data`: the choice of `m` and of the unique geodesic prefix from `y`;
* `representedArmRep`: the path "prefix, then the arm";
* its ray, coalescence, prefix-limit and base-point properties.
-/

@[expose] public section

namespace AhlbergHoffman.A2.EndBoundary

/-- For every site `y` there is a block end `m` such that, with `p` the unique geodesic from `y` to
`q^σ_m`, the geodesic from `y` to every farther arm vertex `q^σ_j` is `p` followed by the arm. -/
theorem representedArm_exists_data (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hbb : HasBlockBounds ω q hq) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (y : ℤ × ℤ) :
    ∃ (m : ℕ) (p : grid.Walk y (q (s * (m : ℤ)))), IsGeodesic ω p ∧
      ∀ j : ℕ, m < j → ∃ p₂ : grid.Walk (q (s * (m : ℤ))) (q (s * (j : ℤ))),
        p₂.length = j - m ∧ (∀ i : ℕ, i ≤ j - m → p₂.getVert i = q (s * ((m : ℤ) + (i : ℤ)))) ∧
          IsGeodesic ω (p.append p₂) := by
  obtain ⟨p₀, -, -, -, hset⟩ := geoSet_eq_support hω (q 0) y
  have hfinj : Function.Injective (fun i : ℕ => q (s * (i : ℤ))) := by
    intro a b h
    have := hinj h
    rcases hs with rfl | rfl <;> omega
  have hfin : {i : ℕ | q (s * (i : ℤ)) ∈ geoSet ω (q 0) y}.Finite := by
    have h1 : (geoSet ω (q 0) y).Finite := by
      rw [hset]
      exact p₀.support.finite_toSet.subset fun z hz => by simpa using hz
    exact h1.preimage (hfinj.injOn)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (passageTime ω (q 0) y : ℝ))
  have hy : 2 * (passageTime ω (q 0) y : ℝ) < ((N + K + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ N + K + 1))
  have hmiss : ∀ i : ℕ, N + K + 1 ≤ i → q (s * (i : ℤ)) ∉ geoSet ω (q 0) y := by
    intro i hi hmem
    have := hN hmem
    omega
  obtain ⟨m, hkm, hblock⟩ : ∃ m : ℕ, N + K + 1 ≤ m ∧
      BlockTest ω q hq (if s = 1 then ((N + K + 1 : ℕ) : ℤ) else -(m : ℤ))
        (if s = 1 then (m : ℤ) else -((N + K + 1 : ℕ) : ℤ)) ((N + K + 1 : ℕ) : ℝ) := by
    rcases hs with rfl | rfl
    · obtain ⟨m, hm, hb⟩ := (hbb (N + K + 1) (by omega)).1
      exact ⟨m, hm, by simpa using hb⟩
    · obtain ⟨m, hm, hb⟩ := (hbb (N + K + 1) (by omega)).2
      exact ⟨m, hm, by simpa using hb⟩
  obtain ⟨p, hp, huniq⟩ := hω.2.2 y (q (s * (m : ℤ)))
  refine ⟨m, p, hp, fun j hj => ?_⟩
  obtain ⟨p₁, p₂, hp₁, hl, hv, hg⟩ :=
    geodesic_through_block_end ω hω q hq hinj hbi s hs (N + K + 1) m hkm hblock y hy hmiss j hj
  obtain rfl := huniq p₁ hp₁
  exact ⟨p₂, hl, hv, hg⟩

/-- The path "the walk `p` from `y` to `q^σ_m`, then the arm of `q` beyond `q^σ_m`". -/
def representedArmRep (q : ℤ → ℤ × ℤ) (s : ℤ) {y : ℤ × ℤ} {m : ℕ}
    (p : grid.Walk y (q (s * (m : ℤ)))) (i : ℕ) : ℤ × ℤ :=
  if i < p.length then p.getVert i else q (s * ((m : ℤ) + ((i - p.length : ℕ) : ℤ)))

/-- Beyond the end of `p` the path `representedArmRep` follows the arm. -/
theorem representedArmRep_of_length_le (q : ℤ → ℤ × ℤ) (s : ℤ) {y : ℤ × ℤ} {m : ℕ}
    (p : grid.Walk y (q (s * (m : ℤ)))) {i : ℕ} (hi : p.length ≤ i) :
    representedArmRep q s p i = q (s * ((m : ℤ) + ((i - p.length : ℕ) : ℤ))) := by
  simp [representedArmRep, not_lt.2 hi]

/-- On the first `n` arm steps after `p`, the path `representedArmRep` is the walk `p` followed by
a walk along the arm. -/
theorem representedArmRep_eq_append (q : ℤ → ℤ × ℤ) (s : ℤ) {y z : ℤ × ℤ} {m n : ℕ}
    (p : grid.Walk y (q (s * (m : ℤ)))) (p₂ : grid.Walk (q (s * (m : ℤ))) z)
    (hv : ∀ i : ℕ, i ≤ n → p₂.getVert i = q (s * ((m : ℤ) + (i : ℤ)))) {i : ℕ}
    (hi : i - p.length ≤ n) :
    representedArmRep q s p i = (p.append p₂).getVert i := by
  rw [SimpleGraph.Walk.getVert_append]
  unfold representedArmRep
  by_cases h : i < p.length
  · simp [h]
  · simp only [h, ite_false]
    rw [hv _ hi]

/-- The path `representedArmRep` is a geodesic ray from `y`, provided the geodesic to every far arm
vertex is `p` followed by the arm. -/
theorem representedArmRep_mem_rays {ω : Config} (q : ℤ → ℤ × ℤ) (s : ℤ) {y : ℤ × ℤ} {m : ℕ}
    (p : grid.Walk y (q (s * (m : ℤ))))
    (hdata : ∀ j : ℕ, m < j → ∃ p₂ : grid.Walk (q (s * (m : ℤ))) (q (s * (j : ℤ))),
      p₂.length = j - m ∧ (∀ i : ℕ, i ≤ j - m → p₂.getVert i = q (s * ((m : ℤ) + (i : ℤ)))) ∧
        IsGeodesic ω (p.append p₂)) :
    representedArmRep q s p ∈ rays ω y := by
  refine R418.Trap.mem_rays_of_approx fun k => ?_
  obtain ⟨p₂, hl, hv, hg⟩ := hdata (m + k + 1) (by omega)
  refine ⟨_, p.append p₂, hg, ?_, fun i hi => ?_⟩
  · rw [SimpleGraph.Walk.length_append, hl]
    omega
  · exact (representedArmRep_eq_append q s p p₂ hv (by omega)).symm

/-- The paths `representedArmRep` built from two different walks coalesce. -/
theorem representedArmRep_coalesce (q : ℤ → ℤ × ℤ) (s : ℤ) {y y' : ℤ × ℤ} {m m' : ℕ}
    (p : grid.Walk y (q (s * (m : ℤ)))) (p' : grid.Walk y' (q (s * (m' : ℤ)))) :
    Coalesce (representedArmRep q s p) (representedArmRep q s p') := by
  refine ⟨p.length + (max m m' - m), p'.length + (max m m' - m'), fun k => ?_⟩
  rw [representedArmRep_of_length_le q s p (by omega),
    representedArmRep_of_length_le q s p' (by omega)]
  congr 2
  omega

/-- The path `representedArmRep` is a prefix limit of the geodesics to the arm. -/
theorem representedArmRep_prefixLimit {ω : Config} (q : ℤ → ℤ × ℤ) (s : ℤ) {y : ℤ × ℤ} {m : ℕ}
    (p : grid.Walk y (q (s * (m : ℤ))))
    (hdata : ∀ j : ℕ, m < j → ∃ p₂ : grid.Walk (q (s * (m : ℤ))) (q (s * (j : ℤ))),
      p₂.length = j - m ∧ (∀ i : ℕ, i ≤ j - m → p₂.getVert i = q (s * ((m : ℤ) + (i : ℤ)))) ∧
        IsGeodesic ω (p.append p₂)) :
    IsGeodesicPrefixLimit ω y (fun j : ℕ => q (s * (j : ℤ))) (representedArmRep q s p) := by
  intro d
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨p₂, hl, hv, hg⟩ := hdata (m + d + a + 1) (by omega)
  refine ⟨m + d + a + 1, by omega, p.append p₂, hg, ?_, fun i hi => ?_⟩
  · rw [SimpleGraph.Walk.length_append, hl]
    omega
  · exact (representedArmRep_eq_append q s p p₂ hv (by omega)).symm

/-- A bigeodesic arm is a geodesic ray from `q 0`. -/
theorem representedArm_arm_mem_rays {ω : Config} {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : (fun k : ℕ => q (s * (k : ℤ))) ∈ rays ω (q 0) := by
  rcases hs with rfl | rfl
  · have h := Bigeo.upperArm_mem_rays hbi
    simp only [one_mul]
    exact h
  · have h := Bigeo.lowerArm_mem_rays hbi
    simp only [neg_mul, one_mul]
    exact h

/-- From `q 0` the path `representedArmRep` is the arm itself. -/
theorem representedArmRep_base {ω : Config} (hω : IsMetricConfig ω) {q : ℤ → ℤ × ℤ} {s : ℤ}
    (harm : (fun k : ℕ => q (s * (k : ℤ))) ∈ rays ω (q 0)) {m : ℕ}
    (p : grid.Walk (q 0) (q (s * (m : ℤ)))) (hp : IsGeodesic ω p) :
    representedArmRep q s p = fun k : ℕ => q (s * (k : ℤ)) := by
  obtain ⟨hl, hv⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hp harm (j := p.length) (m := m)
    le_rfl (by rw [SimpleGraph.Walk.getVert_length])
  funext i
  by_cases h : i < p.length
  · simp [representedArmRep, h, hv i h.le]
  · rw [representedArmRep_of_length_le q s p (not_lt.1 h)]
    congr 2
    omega

/-- **Both arms of a line with block bounds are represented ends** (assembled form). -/
theorem representedArm_exists (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (hbb : HasBlockBounds ω q hq) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    ∃ H : ℤ × ℤ → ℕ → ℤ × ℤ, IsRepresentedEnd ω H ∧ H (q 0) = (fun k : ℕ => q (s * k)) ∧
      ∀ y, IsGeodesicPrefixLimit ω y (fun j : ℕ => q (s * j)) (H y) := by
  choose m p hp hdata using representedArm_exists_data ω hω q hinj hbi hq hbb s hs
  refine ⟨fun y => representedArmRep q s (p y), ⟨fun y => ?_, fun y y' => ?_⟩, ?_, fun y => ?_⟩
  · exact representedArmRep_mem_rays q s (p y) (hdata y)
  · exact representedArmRep_coalesce q s (p y) (p y')
  · exact representedArmRep_base hω (representedArm_arm_mem_rays hbi hs) (p (q 0)) (hp (q 0))
  · exact representedArmRep_prefixLimit q s (p y) (hdata y)

end AhlbergHoffman.A2.EndBoundary
