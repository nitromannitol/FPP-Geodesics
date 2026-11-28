/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarDiag
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarCross

/-!
# The crossing property for diagonal normals (DEFL5)

For a diagonal normal the boundary sites `p_i` are the peaks of a staircase, and the vertices `z_i` of
the line `n · x = n · t` between them (the valleys, `p_i = z_i + (n₁, 0)`) have only the two peaks `p_i`
and `p_{i + n₁ n₂}` as neighbours in `H`. The strip lemma is applied to the walks extended by the step
from the valley `z_i`; a spurious common valley is traded for the peak next to it, since a path or an
injective ray through a valley passes through both its neighbouring peaks.
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- The valley `z_i` below the boundary site `p_i` of a diagonal half-plane. -/
def valley (n t : ℤ × ℤ) (i : ℤ) : ℤ × ℤ := (t.1 + i * (-n.2), t.2 + i * n.1)

theorem nCoord_valley (n t : ℤ × ℤ) (i : ℤ) : nCoord n (valley n t i) = n.1 * t.1 + n.2 * t.2 := by
  simp only [nCoord, valley]; ring

theorem tCoord_valley_lt {n : ℤ × ℤ} (hd : IsDiag n) (t : ℤ × ℤ) {i j : ℤ} (h : i < j) :
    tCoord n (valley n t i) < tCoord n (valley n t j) := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [tCoord, valley] <;> omega

theorem adj_valley_bdry {n : ℤ × ℤ} (hd : IsDiag n) (t : ℤ × ℤ) (i : ℤ) :
    grid.Adj (valley n t i) (bdrySite n t i) := by
  rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff]
  rcases hd with rfl | rfl | rfl | rfl <;> simp [bdrySite, valley, tangent] <;> omega

theorem valley_mem_halfPlane (n t : ℤ × ℤ) (i : ℤ) : valley n t i ∈ fwdHalfPlane n t := by
  rw [mem_fwdHalfPlane_iff, nCoord_valley]

/-- The neighbours of a valley inside the half-plane. -/
theorem valley_nbr {n : ℤ × ℤ} (hd : IsDiag n) (t : ℤ × ℤ) (i : ℤ) {y : ℤ × ℤ}
    (hadj : grid.Adj (valley n t i) y) (hy : y ∈ fwdHalfPlane n t) :
    y = bdrySite n t i ∨ y = bdrySite n t (i + n.1 * n.2) := by
  rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff] at hadj
  rw [mem_fwdHalfPlane_iff] at hy
  obtain ⟨y1, y2⟩ := y
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [valley, bdrySite, tangent, nCoord, Prod.ext_iff] at hadj hy ⊢ <;> omega

theorem bdry_mem_of_valley_mem_path {n : ℤ × ℤ} (hd : IsDiag n) (t : ℤ × ℤ) (i : ℤ) {a b : ℤ × ℤ}
    (Q : grid.Walk a b) (hQ : Q.IsPath) (hH : ∀ v ∈ Q.support, v ∈ fwdHalfPlane n t)
    (ha : a ≠ valley n t i) (hb : b ≠ valley n t i) (hz : valley n t i ∈ Q.support) :
    bdrySite n t i ∈ Q.support := by
  obtain ⟨m, hm, hml⟩ := Walk.mem_support_iff_exists_getVert.1 hz
  have hm0 : m ≠ 0 := fun h0 => ha (by rw [← hm, h0, Walk.getVert_zero])
  have hmL : m ≠ Q.length := fun h0 => hb (by rw [← hm, h0, Walk.getVert_length])
  have adj1 := Q.adj_getVert_succ (i := m - 1) (by omega)
  have adj2 := Q.adj_getVert_succ (i := m) (by omega)
  rw [show m - 1 + 1 = m by omega, hm] at adj1
  rw [hm] at adj2
  have hx := hH _ (Q.getVert_mem_support (m - 1))
  have hy := hH _ (Q.getVert_mem_support (m + 1))
  have hne : Q.getVert (m - 1) ≠ Q.getVert (m + 1) := fun h => by
    have := hQ.getVert_injOn (show m - 1 ≤ Q.length by omega) (show m + 1 ≤ Q.length by omega) h
    omega
  rcases valley_nbr hd t i adj1.symm hx with h1 | h1 <;>
    rcases valley_nbr hd t i adj2 hy with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [← h1]; exact Q.getVert_mem_support _
  · rw [← h2]; exact Q.getVert_mem_support _
  · exact absurd (h1.trans h2.symm) hne

theorem bdry_mem_of_valley_mem_ray {n : ℤ × ℤ} (hd : IsDiag n) (t : ℤ × ℤ) (i : ℤ)
    {g : ℕ → ℤ × ℤ} (hg : ∀ m, grid.Adj (g m) (g (m + 1))) (hgi : Function.Injective g) {k : ℕ}
    (hH : ∀ m, k ≤ m → g m ∈ fwdHalfPlane n t) (hk : g k ≠ valley n t i)
    (hz : ∃ m, k ≤ m ∧ g m = valley n t i) : ∃ m, k ≤ m ∧ g m = bdrySite n t i := by
  obtain ⟨m, hkm, hm⟩ := hz
  have hmk : k < m := lt_of_le_of_ne hkm (fun h => hk (by rw [h, hm]))
  have adj1 := hg (m - 1)
  have adj2 := hg m
  rw [show m - 1 + 1 = m by omega, hm] at adj1
  rw [hm] at adj2
  have hx := hH (m - 1) (by omega)
  have hy := hH (m + 1) (by omega)
  have hne : g (m - 1) ≠ g (m + 1) := fun h => by have := hgi h; omega
  rcases valley_nbr hd t i adj1.symm hx with h1 | h1 <;> rcases valley_nbr hd t i adj2 hy with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨m - 1, by omega, h1⟩
  · exact ⟨m + 1, by omega, h2⟩
  · exact absurd (h1.trans h2.symm) hne

/-- The planar facts for a diagonal normal. -/
theorem halfPlanePlanar_diag {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (hd : n.1 ≠ 0 ∧ n.2 ≠ 0)
    (t : ℤ × ℤ) : HalfPlanePlanar n t := by
  have hdg : IsDiag n := IsDiag.of_axialOrDiagonal hn hd
  have D := stripData_diag hdg
  refine ⟨fun f g hf hg hfs hgs hdj => eventuallyBelowG_or D hf hg hfs hgs hdj,
    fun f f' g hf hfs h => eventuallyBelowG_congr_left D hf hfs h,
    fun f g g' hg hgs h => eventuallyBelowG_congr_right D hg hgs h, ?_⟩
  intro i j hij f g l k P Q hPp hQp hfi hgi hNf hNg hf hg hfs hgs hP hQ hfH hgH hbel
  have hNf := hNf hd
  have hNg := hNg hd
  have hP' : ∀ v ∈ (Walk.cons (adj_valley_bdry hdg t i) P).support, v ∈ fwdHalfPlane n t := by
    intro v hv
    rw [Walk.support_cons] at hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact valley_mem_halfPlane n t i
    · exact hP v hv
  have hQ' : ∀ v ∈ (Walk.cons (adj_valley_bdry hdg t j) Q).support, v ∈ fwdHalfPlane n t := by
    intro v hv
    rw [Walk.support_cons] at hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact valley_mem_halfPlane n t j
    · exact hQ v hv
  obtain ⟨v, hvP, hvQ⟩ := cross_generic D (N := n.1 * t.1 + n.2 * t.2) (valley n t)
    (nCoord_valley n t) (fun a b h => tCoord_valley_lt hdg t h) (H := fwdHalfPlane n t)
    (fun v hv => hv) hij (Walk.cons (adj_valley_bdry hdg t i) P)
    (Walk.cons (adj_valley_bdry hdg t j) Q) hf hg hfs hgs hP' hQ' hfH hgH hbel
  have hvP' : v = valley n t i ∨ (v ∈ P.support ∨ ∃ m, l ≤ m ∧ f m = v) := by
    rcases hvP with h | h
    · rw [Walk.support_cons] at h
      rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hvQ' : v = valley n t j ∨ (v ∈ Q.support ∨ ∃ m, k ≤ m ∧ g m = v) := by
    rcases hvQ with h | h
    · rw [Walk.support_cons] at h
      rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hvj : valley n t i ≠ valley n t j := fun h => by
    have := tCoord_valley_lt hdg t hij
    rw [h] at this
    exact lt_irrefl _ this
  have hsite_ne : ∀ a b : ℤ, bdrySite n t a ≠ valley n t b := fun a b h => by
    have h1 := congrArg (nCoord n) h
    rw [nCoord_valley] at h1
    have := nCoord_bdrySite_diag_gt hn hd t a
    omega
  have hgk : g k ≠ valley n t i := fun h => by
    have h1 := congrArg (nCoord n) h
    rw [nCoord_valley] at h1
    omega
  have hfl : f l ≠ valley n t j := fun h => by
    have h1 := congrArg (nCoord n) h
    rw [nCoord_valley] at h1
    omega
  rcases hvP' with hv | hGP <;> rcases hvQ' with hv' | hGQ
  · exact absurd (hv.symm.trans hv') hvj
  · refine ⟨bdrySite n t i, Or.inl P.start_mem_support, ?_⟩
    rw [hv] at hGQ
    rcases hGQ with hz | hz
    · exact Or.inl (bdry_mem_of_valley_mem_path hdg t i Q hQp hQ (hsite_ne j i) hgk hz)
    · exact Or.inr (bdry_mem_of_valley_mem_ray hdg t i hg hgi hgH hgk hz)
  · refine ⟨bdrySite n t j, ?_, Or.inl Q.start_mem_support⟩
    rw [hv'] at hGP
    rcases hGP with hz | hz
    · exact Or.inl (bdry_mem_of_valley_mem_path hdg t j P hPp hP (hsite_ne i j) hfl hz)
    · exact Or.inr (bdry_mem_of_valley_mem_ray hdg t j hf hfi hfH hfl hz)
  · exact ⟨v, hGP, hGQ⟩

end AhlbergHoffman.A2.PartD
