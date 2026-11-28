/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.PositiveEvents
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Annulus
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Input
public import AhlbergHoffman.A2.PartA.FiniteAncestryAux

/-! # Counting eligible heavy edges of finite low-defect walks -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

private theorem defectX3_eligible_of_prefix {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {v y w : ℤ × ℤ} {t δ : ℝ} (hδ : 0 < δ) {n : ℕ} {e : Edge}
    (hebox : PartB.IsBoxEdge (2 * n) e) (hheavy : t < (ω e : ℝ)) {p : grid.Walk v w}
    (hp : IsGeodesic ω p) (hy : p.getVert 1 = y)
    (hdef : ∀ j ≤ p.length, (passageTime ω v (p.getVert j) : ℝ) -
      R418.familyBusemann G ω v (p.getVert j) ≤ δ / 2)
    {k : ℕ} (hk : k < p.length)
    (he : s(p.getVert k, p.getVert (k + 1)) = (e : Sym2 (ℤ × ℤ))) :
    ω ∈ defectEligible G t δ v y n e := by
  have hlen : (p.take (k + 1)).length = k + 1 := by
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]
  refine ⟨hebox, hheavy, p.getVert (k + 1), p.take (k + 1),
    R418.Trap.isGeodesic_take hp _, by omega, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega), hy]
  · rw [hlen, Nat.add_sub_cancel, SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega), he]
  · have hd := hdef (k + 1) hk
    linarith only [hd, hδ]

/-- A positive-length failure supplies linearly many eligible edges on each good annulus. -/
theorem defectX3_count_eligible_of_positiveFailure {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} (hω : IsMetricConfig ω) {v y : ℤ × ℤ} {t δ γ L₀ : ℝ}
    (hδ : 0 < δ) (hγ : 0 ≤ γ) {n : ℕ} (hn : 0 < n)
    (hv : max |v.1| |v.2| ≤ (n : ℤ))
    (hf : ω ∈ defectX3PositiveFailure G δ v y)
    (hheavy : ω ∈ PartB.Transfer.heavyEvent t γ n)
    (hbox : ω ∈ PartA.BoxLengthEvent L₀ (2 * n)) :
    ∃ F : Finset Edge,
      (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ defectEligible G t δ v y n e) ∧ γ * n ≤ F.card := by
  let N : ℕ := ⌈L₀ * ((2 * n : ℕ) : ℝ)⌉₊ + 1
  have hNpos : 1 ≤ N := by dsimp only [N]; omega
  have hN : L₀ * ((2 * n : ℕ) : ℝ) < N := by
    have hc := Nat.le_ceil (L₀ * ((2 * n : ℕ) : ℝ))
    dsimp only [N]
    push_cast at hc ⊢
    linarith only [hc]
  obtain ⟨w, p, hlen, hp, hy, hdef⟩ := hf.2 N hNpos
  have hpp := Glue.isPath_of_isGeodesic hω.1 hp
  have hw : 2 * (n : ℤ) ≤ max |w.1| |w.2| := by
    by_contra hw
    have hw' : max |w.1| |w.2| ≤ (2 * n : ℕ) := by push_cast; omega
    have hv' : max |v.1| |v.2| ≤ (2 * n : ℕ) := by push_cast; omega
    have hb := hbox v w hv' hw' p hpp hp
    rw [hlen] at hb
    exact (not_lt_of_ge hb) hN
  obtain ⟨i, J, hiJ, hJlen, hiNorm, hJNorm, hsegment⟩ :=
    exists_annular_walk_segment p hn hv hw
  have heqi : (p.take J).getVert i = p.getVert i := by
    rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hiJ.le]
  let q : grid.Walk (p.getVert i) (p.getVert J) := ((p.take J).drop i).copy heqi rfl
  have hqlen : q.length = J - i := by
    simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
      SimpleGraph.Walk.take_length, Nat.min_eq_left hJlen]
  have hqget : ∀ k ≤ J - i, q.getVert k = p.getVert (i + k) := by
    intro k hk
    simp only [q, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
      SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i + k ≤ J)]
  have hq : IsGeodesic ω q := by
    change walkCost ω (((p.take J).drop i).copy heqi rfl) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop (R418.Trap.isGeodesic_take hp J) i, heqi]
  obtain ⟨F, hF, hcard⟩ := PartB.Transfer.heavy_finset_of_annular_geodesic hγ hheavy
    hiNorm hJNorm (Glue.isPath_of_isGeodesic hω.1 hq) hq
  refine ⟨F, fun e heF => ?_, hcard⟩
  obtain ⟨hme, hwe⟩ := (hF e).mp heF
  obtain ⟨l, hl, hedge⟩ := R418.Trap.exists_getVert_of_mem_edges q hme
  rw [hqget l (by omega), hqget (l + 1) (by omega)] at hedge
  have hind : i + (l + 1) = i + l + 1 := by omega
  rw [hind] at hedge
  have hboxes := hsegment (i + l) (by omega) (by omega) e hedge
  refine ⟨hboxes.1, defectX3_eligible_of_prefix hδ hboxes.2 hwe hp hy ?_ (by omega) hedge⟩
  intro j hj
  exact hdef j (by omega)

end AhlbergHoffman.A2.PartD
