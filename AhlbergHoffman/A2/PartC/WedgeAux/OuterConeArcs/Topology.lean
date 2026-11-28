/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Radial
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Winding
public import AhlbergHoffman.A2.PartC.WedgeAux.Sides

/-! # The closing polygon agrees with the line inside its box -/

@[expose] public section

open Set SimpleGraph AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

theorem lineOfRays_swap {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0) (hne : a ≠ b) (n : ℤ) :
    lineOfRays b a n = lineOfRays a b (-n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [lineOfRays_natCast, lineOfRays_neg' h0 hne, splitIndex_comm h0 hne]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have he : n = -(k : ℤ) := by omega
    rw [he, lineOfRays_neg' h0.symm hne.symm, neg_neg, lineOfRays_natCast,
      splitIndex_comm h0 hne]

theorem left_of_right_swap {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0) (hne : a ≠ b)
    {z : ℤ × ℤ} (hz : IsRightOf (lineOfRays a b) z) : IsLeftOf (lineOfRays b a) z := by
  have he : lineOfRays b a = fun n => lineOfRays a b (-n) := funext (lineOfRays_swap h0 hne)
  rw [he, isLeftOf_neg_iff]
  exact hz

theorem boundary_segment_not_mem_planeBox {r : ℤ} {a b : ℤ × ℤ}
    (ha : InClosedBox r a) (hb : InClosedBox r b) (ha' : ¬ InBox r a)
    (hb' : ¬ InBox r b) (hab : squareLattice.Adj a b)
    {p : Plane} (hp : p ∈ segment ℝ (toPlane a) (toPlane b)) : p ∉ planeBox r := by
  have hc : (a.1 = b.1 ∧ (a.1 = r ∨ a.1 = -r)) ∨
      (a.2 = b.2 ∧ (a.2 = r ∨ a.2 = -r)) := by
    rw [squareLattice_adj_iff] at hab
    unfold InClosedBox at ha hb
    unfold InBox at ha' hb'
    rcases hab with hab | hab | hab | hab <;> omega
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  intro hbox
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hi := hbox 0
    simp [toPlane, ← h] at hi
    rcases h' with he | he
    · have hh : (a.1 : ℝ) = r := by exact_mod_cast he
      omega
    · have hh : (a.1 : ℝ) = -r := by exact_mod_cast he
      linarith only [hi.1, hh]
  · have hi := hbox 1
    simp [toPlane, ← h] at hi
    rcases h' with he | he
    · have hh : (a.2 : ℝ) = r := by exact_mod_cast he
      omega
    · have hh : (a.2 : ℝ) = -r := by exact_mod_cast he
      linarith only [hi.1, hh]

theorem line_segment_mem_raySegments {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0)
    (hne : a ≠ b) (n : ℤ) {p : Plane}
    (hp : p ∈ segment ℝ (toPlane (lineOfRays a b n))
      (toPlane (lineOfRays a b (n + 1)))) : p ∈ raySegments a ∪ raySegments b := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    right
    refine mem_iUnion.mpr ⟨splitIndex a b + k, ?_⟩
    simpa only [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
      lineOfRays_natCast, Nat.add_assoc] using hp
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
    have he : n = -((k + 1 : ℕ) : ℤ) := by omega
    have he' : n + 1 = -(k : ℤ) := by omega
    left
    refine mem_iUnion.mpr ⟨splitIndex a b + k, ?_⟩
    rw [he', he] at hp
    simpa only [lineOfRays_neg' h0 hne, Nat.add_assoc, segment_symm] using hp

theorem polygon_curve_subset {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0) (hne : a ≠ b)
    {r s : ℤ} (hr : 0 < r) {L : ℕ} {u : ℤ × ℤ} {c : squareLattice.Walk u u}
    (hlocal : ∀ d ∈ c.darts, (∃ n : ℤ, d.toProd =
      (lineOfRays a b n, lineOfRays a b (n + 1))) ∨
      (∃ j : ℕ, j < L ∧ d.toProd = (sqPt r (s + j), sqPt r (s + j + 1)))) :
    walkCurve c ⊆ (raySegments a ∪ raySegments b) ∪ (planeBox r)ᶜ := by
  intro p hp
  obtain ⟨d, hd, hp⟩ := mem_iUnion₂.mp hp
  rcases hlocal d hd with ⟨n, he⟩ | ⟨j, hj, he⟩
  · left
    rw [show d.fst = lineOfRays a b n from congrArg Prod.fst he,
      show d.snd = lineOfRays a b (n + 1) from congrArg Prod.snd he] at hp
    exact line_segment_mem_raySegments h0 hne n hp
  · right
    rw [show d.fst = sqPt r (s + j) from congrArg Prod.fst he,
      show d.snd = sqPt r (s + j + 1) from congrArg Prod.snd he] at hp
    exact boundary_segment_not_mem_planeBox (sqPt_mem hr _).1 (sqPt_mem hr _).1
      (sqPt_mem hr _).2 (sqPt_mem hr _).2 (sqPt_adj hr _) hp

theorem polygon_support_not_mem {a b : ℕ → ℤ × ℤ} {r s : ℤ} (hr : 0 < r)
    {L : ℕ} {u : ℤ × ℤ} {c : squareLattice.Walk u u} (hc : c.IsCycle)
    (hlocal : ∀ d ∈ c.darts, (∃ n : ℤ, d.toProd =
      (lineOfRays a b n, lineOfRays a b (n + 1))) ∨
      (∃ j : ℕ, j < L ∧ d.toProd = (sqPt r (s + j), sqPt r (s + j + 1))))
    {v : ℤ × ℤ} (hv : InBox r v) (hoff : v ∉ range (lineOfRays a b)) : v ∉ c.support := by
  intro hvc
  have hstart : v ∈ c.darts.map (·.fst) := by
    rw [← Walk.map_fst_darts_append c] at hvc
    simp only [List.mem_append, List.mem_singleton] at hvc
    rcases hvc with hvc | rfl
    · exact hvc
    · cases c with
      | nil => exact absurd hc.not_nil (by simp)
      | cons h p => simp
  obtain ⟨d, hd, he⟩ := List.mem_map.mp hstart
  rcases hlocal d hd with ⟨n, hn⟩ | ⟨j, hj, hjd⟩
  · exact hoff ⟨n, (congrArg Prod.fst hn).symm.trans he⟩
  · have hv' : v = sqPt r (s + j) := he.symm.trans (congrArg Prod.fst hjd)
    exact (sqPt_mem hr _).2 (hv' ▸ hv)

end AhlbergHoffman.A2.PartC.OuterConeArcs
