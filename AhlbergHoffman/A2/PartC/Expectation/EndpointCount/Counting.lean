/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Between
public import AhlbergHoffman.A2.PartC.Expectation.Spacing
public import AhlbergHoffman.A2.PartC.Expectation.Mergers

/-! # Counting marked geodesics by their canonical mergers -/

@[expose] public section

open MeasureTheory Filter Set SimpleGraph
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_card_le_thirtysix {ω : Config} (hω : IsMetricConfig ω)
    {M : ℕ} (J : Finset (Fin M)) (x u v : Fin M → ℤ × ℤ)
    (left right : Fin 6 → ℤ × ℤ)
    (hpairs : ∀ i ∈ J, ∃ s t : Fin 6,
      left s ∈ geoSet ω (u i) (v i) ∧ right t ∈ geoSet ω (u i) (v i) ∧
      x i ∈ geoSet ω (left s) (right t))
    (hno : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → x j ∉ geoSet ω (u i) (v i)) :
    J.card ≤ 36 := by
  have hp : ∀ i : Fin M, ∃ st : Fin 6 × Fin 6, i ∈ J →
      left st.1 ∈ geoSet ω (u i) (v i) ∧ right st.2 ∈ geoSet ω (u i) (v i) ∧
      x i ∈ geoSet ω (left st.1) (right st.2) := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨s, t, h⟩ := hpairs i hi
      exact ⟨(s, t), fun _ => h⟩
    · exact ⟨(0, 0), fun h => (hi h).elim⟩
  choose label hlabel using hp
  have hc := expectation_card_le_merger_pairs hω J x u v left right label
    (fun i hi => (hlabel i hi).1) (fun i hi => (hlabel i hi).2.1)
    (fun i hi => (hlabel i hi).2.2) hno
  simpa only [Fintype.card_fin] using hc

theorem expectationEnd_pair_of_prefix_mergers {ω : Config}
    {u v x : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p)
    (hx : x ∈ p.support) {m : ℕ} (left right : Fin 6 → ℤ × ℤ)
    (hl : ∃ s : Fin 6, ∃ a ≤ m, p.getVert a = left s)
    (hr : ∃ t : Fin 6, ∃ b ≤ m, p.reverse.getVert b = right t)
    (hfarU : (m : ℤ) < max |x.1 - u.1| |x.2 - u.2|)
    (hfarV : (m : ℤ) < max |x.1 - v.1| |x.2 - v.2|) :
    ∃ s t : Fin 6, left s ∈ geoSet ω u v ∧ right t ∈ geoSet ω u v ∧
      x ∈ geoSet ω (left s) (right t) := by
  obtain ⟨s, a, ha, heqa⟩ := hl
  obtain ⟨t, b, hb, heqb⟩ := hr
  refine ⟨s, t, ?_, ?_, ?_⟩
  · exact ⟨p, hp, heqa ▸ p.getVert_mem_support a⟩
  · refine ⟨p, hp, ?_⟩
    have hmem := heqb ▸ p.reverse.getVert_mem_support b
    simpa only [Walk.support_reverse, List.mem_reverse] using hmem
  · simpa only [heqa, heqb] using
      expectation_midpoint_between_prefix_vertices hp hx ha hb hfarU hfarV

theorem expectationEnd_merger_translate {ι : Type*}
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} {z : ℤ × ℤ}
    (hcov : ∀ x : ℤ × ℤ, G (latticeShift z ω) x = fun n => G ω (x + z) n - z)
    (x : ι → ℤ × ℤ) {m : ℕ}
    (hm : latticeShift z ω ∈ expectationMergerEvent G x m) :
    ∃ a : ℤ × ℤ, ∀ i, ∃ n ≤ m, G ω (z + x i) n = a := by
  obtain ⟨a, ha⟩ := hm
  refine ⟨a + z, fun i => ?_⟩
  obtain ⟨n, hn, he⟩ := ha i
  refine ⟨n, hn, ?_⟩
  have h := congrFun (hcov (x i)) n
  rw [he] at h
  simpa only [add_comm z (x i)] using (sub_eq_iff_eq_add.mp h.symm)

end AhlbergHoffman.A2.PartC
