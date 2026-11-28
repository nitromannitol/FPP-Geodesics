/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxFrames

/-! # Finite walks at axial and staircase boundaries -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

def fixedFiniteWalk (f : ℕ → Z2) :
    (L : ℕ) → (∀ k < L, Planar.squareLattice.Adj (f k) (f (k + 1))) →
      Planar.squareLattice.Walk (f 0) (f L)
  | 0, _ => .nil
  | L + 1, h => (fixedFiniteWalk f L (fun k hk => h k (by omega))).concat (h L (by omega))

private theorem fixedFiniteWalk_support (f : ℕ → Z2) (L : ℕ)
    (h : ∀ k < L, Planar.squareLattice.Adj (f k) (f (k + 1))) :
    (fixedFiniteWalk f L h).support = (List.range (L + 1)).map f := by
  induction L with
  | zero => simp [fixedFiniteWalk]
  | succ L ih =>
    rw [fixedFiniteWalk, SimpleGraph.Walk.support_concat, ih,
      List.range_succ (n := L + 1), List.map_append]
    simp

/-- Subdivide each edge of a finite walk by the same eight-step staircase used for rays. -/
def fixedDiagonalWalk {x y : Z2} (p : Planar.squareLattice.Walk x y) :
    Planar.squareLattice.Walk (compareDiagonal x) (compareDiagonal y) :=
  match p with
  | .nil => .nil
  | @SimpleGraph.Walk.cons _ _ _ v _ h q =>
      ((fixedFiniteWalk (compareDiagonalEdge x v) 8
        (fun _ hk => compareDiagonalEdge_adj x v hk)).copy
          (compareDiagonalEdge_zero h) (compareDiagonalEdge_eight h)).append (fixedDiagonalWalk q)

private theorem fixedDiagonalWalk_support {x y : Z2} (p : Planar.squareLattice.Walk x y)
    {w : Z2} (hw : w ∈ (fixedDiagonalWalk p).support) :
    w = compareDiagonal x ∨ ∃ u ∈ p.support, ∃ v ∈ p.support,
      ∃ _h : Planar.squareLattice.Adj u v, ∃ k ≤ 8, w = compareDiagonalEdge u v k := by
  induction p with
  | nil => exact Or.inl (by simpa [fixedDiagonalWalk] using hw)
  | @cons x v y h q ih =>
    simp only [fixedDiagonalWalk, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_copy] at hw
    rcases hw with hw | hw
    · rw [fixedFiniteWalk_support, List.mem_map] at hw
      obtain ⟨k, hk, rfl⟩ := hw
      have hk' : k < 9 := List.mem_range.mp hk
      exact Or.inr ⟨x, by simp, v, by simp, h, k, by omega, rfl⟩
    · rcases ih hw with he | ⟨u, hu, v', hv, h', k, hk, he⟩
      · exact Or.inr ⟨x, by simp, v, by simp, h, 8, le_rfl,
          he.trans (compareDiagonalEdge_eight h).symm⟩
      · exact Or.inr ⟨u, by simp [hu], v', by simp [hv], h', k, hk, he⟩

theorem fixedDiagonalWalk_support_edge {x y : Z2} (p : Planar.squareLattice.Walk x y)
    (hp : 0 < p.length) {w : Z2} (hw : w ∈ (fixedDiagonalWalk p).support) :
    ∃ u ∈ p.support, ∃ v ∈ p.support,
      ∃ _h : Planar.squareLattice.Adj u v, ∃ k ≤ 8, w = compareDiagonalEdge u v k := by
  rcases fixedDiagonalWalk_support p hw with he | he
  · cases p with
    | nil => simp at hp
    | @cons x v y h q =>
      exact ⟨x, by simp, v, by simp, h, 0, by omega,
        he.trans (compareDiagonalEdge_zero h).symm⟩
  · exact he

theorem fixedDiagonalWalk_bounds {x y : Z2} (p : Planar.squareLattice.Walk x y)
    {N M : ℤ} (hp : ∀ z ∈ p.support, N ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ M) :
    ∀ w ∈ (fixedDiagonalWalk p).support, 4 * N ≤ w.1 ∧ w.1 ≤ 4 * M := by
  intro w hw
  rcases fixedDiagonalWalk_support p hw with rfl | ⟨u, hu, v, hv, h, k, hk, rfl⟩
  · have hx := hp x p.start_mem_support
    change 4 * N ≤ 4 * (x.1 + x.2) ∧ 4 * (x.1 + x.2) ≤ 4 * M
    omega
  · have hb := fixed_diagonalEdge_fst_bounds h hk
    have hu' := hp u hu
    have hv' := hp v hv
    dsimp only [compareDiagonal] at hb
    omega

theorem fixedDiagonalWalk_meet {x y z t : Z2}
    (p : Planar.squareLattice.Walk x y) (q : Planar.squareLattice.Walk z t)
    (hp : 0 < p.length) (hq : 0 < q.length) {w : Z2}
    (hwp : w ∈ (fixedDiagonalWalk p).support) (hwq : w ∈ (fixedDiagonalWalk q).support) :
    ∃ v, v ∈ p.support ∧ v ∈ q.support := by
  obtain ⟨a, ha, b, hb, hab, k, hk, he⟩ := fixedDiagonalWalk_support_edge p hp hwp
  obtain ⟨c, hc, d, hd, hcd, l, hl, he'⟩ := fixedDiagonalWalk_support_edge q hq hwq
  rcases compareDiagonalEdge_collision hab hcd hk hl (he.symm.trans he') with h | h | h | h
  · exact ⟨a, ha, h ▸ hc⟩
  · exact ⟨a, ha, h ▸ hd⟩
  · exact ⟨b, hb, h ▸ hc⟩
  · exact ⟨b, hb, h ▸ hd⟩

private theorem fixedDiagonalEdge_meets_peak {x y q : Z2}
    (hxy : Planar.squareLattice.Adj x y) (hx : 0 ≤ x.1 + x.2) (hy : 0 ≤ y.1 + y.2)
    (hq : q.1 + q.2 = 1) {k : ℕ} (hk : k ≤ 8)
    (hfst : (compareDiagonalEdge x y k).1 ≤ 4)
    (hsnd : (compareDiagonalEdge x y k).2 = 4 * (q.2 - q.1)) : x = q ∨ y = q := by
  have hcoord : (x.1 = q.1 ∧ x.2 = q.2) ∨ (y.1 = q.1 ∧ y.2 = q.2) := by
    rw [Planar.squareLattice_adj_iff] at hxy
    simp only [compareDiagonalEdge] at hfst hsnd
    split_ifs at hfst hsnd
    all_goals
      interval_cases k <;>
        simp only [compareDiagonal, compareDiagonalEast, compareDiagonalNorth,
          Prod.fst_add, Prod.snd_add, Nat.reduceSub] at hfst hsnd <;> omega
  exact hcoord.imp (fun h => Prod.ext h.1 h.2) (fun h => Prod.ext h.1 h.2)

private theorem fixedDiagonalWalk_meets_peak {x y q : Z2}
    (p : Planar.squareLattice.Walk x y)
    (hH : ∀ z ∈ p.support, 0 ≤ z.1 + z.2) (hq : q.1 + q.2 = 1)
    {w : Z2} (hw : w ∈ (fixedDiagonalWalk p).support)
    (hfst : w.1 ≤ 4) (hsnd : w.2 = (compareDiagonal q).2) : q ∈ p.support := by
  rcases fixedDiagonalWalk_support p hw with rfl | ⟨u, hu, v, hv, h, k, hk, rfl⟩
  · have hxe : x = q := by
      have hx := hH x p.start_mem_support
      dsimp only [compareDiagonal] at hfst hsnd
      apply Prod.ext <;> omega
    exact hxe ▸ p.start_mem_support
  · rcases fixedDiagonalEdge_meets_peak h (hH u hu) (hH v hv) hq hk hfst hsnd with h | h
    · exact h ▸ hu
    · exact h ▸ hv

private theorem fixedDiagonalWalk_lower {x y : Z2} (p : Planar.squareLattice.Walk x y)
    (hH : ∀ z ∈ p.support, 0 ≤ z.1 + z.2) :
    ∀ w ∈ (fixedDiagonalWalk p).support, 0 ≤ w.1 := by
  intro w hw
  rcases fixedDiagonalWalk_support p hw with rfl | ⟨u, hu, v, hv, h, k, hk, rfl⟩
  · have hx := hH x p.start_mem_support
    change 0 ≤ 4 * (x.1 + x.2)
    omega
  · have hb := fixed_diagonalEdge_fst_bounds h hk
    have hu' := hH u hu
    have hv' := hH v hv
    dsimp only [compareDiagonal] at hb
    omega

private def fixedPeakConnector (z : Z2) :
    Planar.squareLattice.Walk (-1, (compareDiagonal z).2) (compareDiagonal z) :=
  Planar.hWalk (compareDiagonal z).2 (-1) (compareDiagonal z).1

private theorem fixedPeakConnector_support {z w : Z2} (hz : z.1 + z.2 = 1)
    (hw : w ∈ (fixedPeakConnector z).support) :
    -1 ≤ w.1 ∧ w.1 ≤ 4 ∧ w.2 = (compareDiagonal z).2 := by
  obtain ⟨h₂, h₁⟩ := Planar.mem_support_hWalk hw
  dsimp only [compareDiagonal] at h₁ ⊢
  exact ⟨by omega, by omega, h₂⟩

/-- A finite connection between diagonal peaks separates intermediate peaks from points beyond
the connection. Both walks use the original nearest-neighbor lattice. -/
theorem fixed_diagonal_finite_boundary_meet {x y z t : Z2}
    (p : Planar.squareLattice.Walk x y) (q : Planar.squareLattice.Walk z t)
    (hp : ∀ v ∈ p.support, 0 ≤ v.1 + v.2)
    (hq : ∀ v ∈ q.support, 0 ≤ v.1 + v.2)
    (hx : x.1 + x.2 = 1) (hy : y.1 + y.2 = 1) (hz : z.1 + z.2 = 1)
    (hxz : x.2 - x.1 < z.2 - z.1) (hzy : z.2 - z.1 < y.2 - y.1)
    (ht : ∀ v ∈ p.support, v.1 + v.2 < t.1 + t.2) :
    ∃ v, v ∈ p.support ∧ v ∈ q.support := by
  have hpLen : 0 < p.length := by
    cases p with
    | nil => omega
    | cons => exact Nat.zero_lt_succ _
  have hxt := ht x p.start_mem_support
  have hqLen : 0 < q.length := by
    cases q with
    | nil => omega
    | cons => exact Nat.zero_lt_succ _
  let D := ((fixedPeakConnector x).append (fixedDiagonalWalk p)).append
    (fixedPeakConnector y).reverse
  let C := (fixedPeakConnector z).append (fixedDiagonalWalk q)
  have hD (v : Z2) (hv : v ∈ D.support) : -1 ≤ v.1 := by
    simp only [D, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with (hv | hv) | hv
    · exact (fixedPeakConnector_support hx hv).1
    · exact le_trans (by omega) (fixedDiagonalWalk_lower p hp v hv)
    · exact (fixedPeakConnector_support hy hv).1
  have hC (v : Z2) (hv : v ∈ C.support) : -1 ≤ v.1 := by
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
    · exact (fixedPeakConnector_support hz hv).1
    · exact le_trans (by omega) (fixedDiagonalWalk_lower q hq v hv)
  have hfar (v : Z2) (hv : v ∈ D.support) : v.1 < (compareDiagonal t).1 := by
    simp only [D, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with (hv | hv) | hv
    · have hb := (fixedPeakConnector_support hx hv).2.1
      change v.1 < 4 * (t.1 + t.2)
      omega
    · have hb := fixedDiagonalWalk_bounds p (N := 0) (M := t.1 + t.2 - 1)
        (fun u hu => ⟨hp u hu, by have := ht u hu; omega⟩) v hv
      change v.1 < 4 * (t.1 + t.2)
      omega
    · have hb := (fixedPeakConnector_support hy hv).2.1
      change v.1 < 4 * (t.1 + t.2)
      omega
  obtain ⟨w, hwD, hwC⟩ := Planar.exists_mem_support_of_halfPlane D C hD hC rfl rfl rfl
    (by change 4 * (x.2 - x.1) < 4 * (z.2 - z.1); omega)
    (by change 4 * (z.2 - z.1) < 4 * (y.2 - y.1); omega) hfar
  simp only [D, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwD
  simp only [C, SimpleGraph.Walk.mem_support_append_iff] at hwC
  rcases hwD with (hwD | hwD) | hwD
  · rcases hwC with hwC | hwC
    · have h₁ := (fixedPeakConnector_support hx hwD).2.2
      have h₂ := (fixedPeakConnector_support hz hwC).2.2
      dsimp only [compareDiagonal] at h₁ h₂
      omega
    · have hxq := fixedDiagonalWalk_meets_peak q hq hx hwC
        (fixedPeakConnector_support hx hwD).2.1 (fixedPeakConnector_support hx hwD).2.2
      exact ⟨x, p.start_mem_support, hxq⟩
  · rcases hwC with hwC | hwC
    · have hzp := fixedDiagonalWalk_meets_peak p hp hz hwD
        (fixedPeakConnector_support hz hwC).2.1 (fixedPeakConnector_support hz hwC).2.2
      exact ⟨z, hzp, q.start_mem_support⟩
    · exact fixedDiagonalWalk_meet p q hpLen hqLen hwD hwC
  · rcases hwC with hwC | hwC
    · have h₁ := (fixedPeakConnector_support hy hwD).2.2
      have h₂ := (fixedPeakConnector_support hz hwC).2.2
      dsimp only [compareDiagonal] at h₁ h₂
      omega
    · have hyq := fixedDiagonalWalk_meets_peak q hq hy hwC
        (fixedPeakConnector_support hy hwD).2.1 (fixedPeakConnector_support hy hwD).2.2
      exact ⟨y, p.end_mem_support, hyq⟩

/-- The finite boundary separation statement in all eight coordinate systems. -/
theorem fixed_finite_boundary_meet (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {x y z t : Z2} (p : grid.Walk x y) (q : grid.Walk z t)
    (hp : ∀ v ∈ p.support, v ∈ fixedHalfPlane n a)
    (hq : ∀ v ∈ q.support, v ∈ fixedHalfPlane n a)
    (hx : normalCoord n x = normalCoord n a + cutThickness n)
    (hy : normalCoord n y = normalCoord n a + cutThickness n)
    (hz : normalCoord n z = normalCoord n a + cutThickness n)
    (hxz : transverseCoord n x < transverseCoord n z)
    (hzy : transverseCoord n z < transverseCoord n y)
    (ht : ∀ v ∈ p.support, normalCoord n v < normalCoord n t) :
    ∃ v, v ∈ p.support ∧ v ∈ q.support := by
  obtain ⟨F, hF⟩ := fixed_cut_frame hn
  let f : grid →g Planar.squareLattice :=
    ⟨fun v => F.R (v - a), fun hvw => F.adj (by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      apply Planar.squareLattice_adj_add_iff.mpr
      exact Glue.grid_eq_squareLattice ▸ hvw)⟩
  have hf : Function.Injective f := fun _ _ he => sub_left_injective (F.injective he)
  have hnsub (v : Z2) : normalCoord n (v - a) = normalCoord n v - normalCoord n a := by
    dsimp only [normalCoord, Prod.fst_sub, Prod.snd_sub]
    ring
  have htsub (v : Z2) : transverseCoord n (v - a) = transverseCoord n v - transverseCoord n a := by
    dsimp only [transverseCoord, Prod.fst_sub, Prod.snd_sub]
    ring
  have hpMap (v : Z2) (hv : v ∈ (p.map f).support) :
      ∃ u ∈ p.support, f u = v := by
    simpa only [SimpleGraph.Walk.support_map, List.mem_map] using hv
  have hqMap (v : Z2) (hv : v ∈ (q.map f).support) :
      ∃ u ∈ q.support, f u = v := by
    simpa only [SimpleGraph.Walk.support_map, List.mem_map] using hv
  have hlift : (∃ v, v ∈ (p.map f).support ∧ v ∈ (q.map f).support) →
      ∃ v, v ∈ p.support ∧ v ∈ q.support := by
    rintro ⟨v, hvp, hvq⟩
    obtain ⟨u, hu, heu⟩ := hpMap v hvp
    obtain ⟨w, hw, hew⟩ := hqMap v hvq
    have he := hf (heu.trans hew.symm)
    exact ⟨u, hu, he ▸ hw⟩
  apply hlift
  rcases hF with ⟨hthick, hF⟩ | ⟨hthick, hF⟩
  · have hnF (v : Z2) : (f v).1 = normalCoord n v - normalCoord n a := by
      exact (hF (v - a)).1.trans (hnsub v)
    have htF (v : Z2) : (f v).2 = transverseCoord n v - transverseCoord n a := by
      exact (hF (v - a)).2.trans (htsub v)
    apply Planar.exists_mem_support_of_halfPlane (p.map f) (q.map f) (N := 0)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hpMap v hv
      rw [hnF]
      exact sub_nonneg.mpr (hp u hu)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hqMap v hv
      rw [hnF]
      exact sub_nonneg.mpr (hq u hu)
    · rw [hnF, hx, hthick]; omega
    · rw [hnF, hy, hthick]; omega
    · rw [hnF, hz, hthick]; omega
    · simp only [htF]; omega
    · simp only [htF]; omega
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hpMap v hv
      simp only [hnF]
      exact sub_lt_sub_right (ht u hu) _
  · have hnF (v : Z2) : (f v).1 + (f v).2 = normalCoord n v - normalCoord n a := by
      exact (hF (v - a)).1.trans (hnsub v)
    have htF (v : Z2) : (f v).2 - (f v).1 = transverseCoord n v - transverseCoord n a := by
      exact (hF (v - a)).2.trans (htsub v)
    apply fixed_diagonal_finite_boundary_meet (p.map f) (q.map f)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hpMap v hv
      rw [hnF]
      exact sub_nonneg.mpr (hp u hu)
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hqMap v hv
      rw [hnF]
      exact sub_nonneg.mpr (hq u hu)
    · rw [hnF, hx, hthick]; omega
    · rw [hnF, hy, hthick]; omega
    · rw [hnF, hz, hthick]; omega
    · simp only [htF]; omega
    · simp only [htF]; omega
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := hpMap v hv
      simp only [hnF]
      exact sub_lt_sub_right (ht u hu) _

end AhlbergHoffman.A2.PartA
