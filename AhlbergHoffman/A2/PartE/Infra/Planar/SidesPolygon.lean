/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.PartE.Infra.Planar.Faces
public import AhlbergHoffman.A2.PartB.LateAux.Curve.LatticePolygon

/-!
# A closed-up window of the pocket line and the winding numbers of the cells

Facts used for the sides of the cells of a level line. Let `Λ = pocketLineOfRays gp gm` run in
along `gp` (a ray in the complement of the high set `H`), across the crossed edge `m` of a level line,
and out along `gm` (a ray in `H`). A crossed edge `(x_j^-, x_j^+)` of another index is not a step of `Λ`,
in either direction (`sidesPolygon_dualEdge_ne`). Hence a simple polygon `c` agreeing with `Λ` on a window
has the same winding number at the cells `ℓ j` and `ℓ (j + 1)` for `j ≠ m` with `x_j^-` in the window's box
(`sidesPolygon_exists`), while the cells `ℓ m` and `ℓ (m + 1)` are the right and the left face of the
dart `(Λ 0, Λ 1)`.
-/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.CornerFlux

variable {gp gm : ℕ → ℤ × ℤ} {ℓ : ℤ → ℤ × ℤ} {ι : ℤ → Fin 4} {H : Set (ℤ × ℤ)}

/-- The two rays of a pocket line at a crossed edge have adjacent roots. -/
theorem sidesPolygon_adj {m : ℤ} (hgp0 : gp 0 = (Separation.dualEdge ℓ ι m).2)
    (hgm0 : gm 0 = (Separation.dualEdge ℓ ι m).1) : squareLattice.Adj (gp 0) (gm 0) := by
  rw [hgp0, hgm0]
  exact (Separation.adj_corner (ℓ m) (ι m)).symm

/-- The rays of a pocket line lie on the two sides of the high set, so they are disjoint. -/
theorem sidesPolygon_disjoint (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H) :
    Disjoint (Set.range gp) (Set.range gm) :=
  Set.disjoint_left.2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => hgpH i (hi ▸ hj ▸ hgmH j)

/-- The vertices of the pocket line in the high set are exactly those with index at least `1`. -/
theorem sidesPolygon_mem_iff (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm) (hadj : squareLattice.Adj (gp 0) (gm 0))
    (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H) (n : ℤ) :
    pocketLineOfRays gp gm n ∈ H ↔ 1 ≤ n := by
  obtain ⟨-, hneg, hpos, -⟩ :=
    pocketLineOfRays_facts hgp hgm hadj (sidesPolygon_disjoint hgpH hgmH)
  by_cases hn : 1 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [hpos]
    exact iff_of_true (hgmH k) hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [hneg]
    exact iff_of_false (hgpH k) hn

/-- Observation T: a crossed edge of index `j ≠ m` is not a step of the pocket line of the crossed edge
`m`, in either direction. -/
theorem sidesPolygon_dualEdge_ne (hL : IsLevelLine ℓ ι H) {m : ℤ}
    (hgp : Planar.IsRay squareLattice gp) (hgm : Planar.IsRay squareLattice gm)
    (hgp0 : gp 0 = (Separation.dualEdge ℓ ι m).2) (hgm0 : gm 0 = (Separation.dualEdge ℓ ι m).1)
    (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H) {j : ℤ} (hjm : j ≠ m) (n : ℤ) :
    Separation.dualEdge ℓ ι j ≠ (pocketLineOfRays gp gm n, pocketLineOfRays gp gm (n + 1)) ∧
      (Separation.dualEdge ℓ ι j).swap ≠
        (pocketLineOfRays gp gm n, pocketLineOfRays gp gm (n + 1)) := by
  have hadj := sidesPolygon_adj hgp0 hgm0
  have hmem := sidesPolygon_mem_iff hgp hgm hadj hgpH hgmH
  obtain ⟨-, hneg, hpos, -⟩ :=
    pocketLineOfRays_facts hgp hgm hadj (sidesPolygon_disjoint hgpH hgmH)
  have hhigh := hL.high j
  have hlow := hL.low j
  constructor
  · intro h
    have h1 : (Separation.dualEdge ℓ ι j).1 = pocketLineOfRays gp gm n := congrArg Prod.fst h
    have h2 : (Separation.dualEdge ℓ ι j).2 = pocketLineOfRays gp gm (n + 1) := congrArg Prod.snd h
    rw [h1, hmem] at hhigh
    rw [h2, hmem] at hlow
    omega
  · intro h
    have h1 : (Separation.dualEdge ℓ ι j).2 = pocketLineOfRays gp gm n := congrArg Prod.fst h
    have h2 : (Separation.dualEdge ℓ ι j).1 = pocketLineOfRays gp gm (n + 1) := congrArg Prod.snd h
    rw [h1, hmem] at hlow
    rw [h2, hmem] at hhigh
    have hn : n = 0 := by omega
    subst hn
    apply hjm
    apply hL.injective
    have e0 : pocketLineOfRays gp gm 0 = gp 0 := by simpa using hneg 0
    have e1 : pocketLineOfRays gp gm (0 + 1) = gm 0 := by simpa using hpos 0
    refine Prod.ext ?_ ?_
    · rw [h2, e1, hgm0]
    · rw [h1, e0, hgp0]

private theorem sidesPolygon_lam_zero (hgp : Planar.IsRay squareLattice gp)
    (hgm : Planar.IsRay squareLattice gm) (hadj : squareLattice.Adj (gp 0) (gm 0))
    (hdisj : Disjoint (Set.range gp) (Set.range gm)) :
    pocketLineOfRays gp gm 0 = gp 0 ∧ pocketLineOfRays gp gm 1 = gm 0 := by
  obtain ⟨-, hneg, hpos, -⟩ := pocketLineOfRays_facts hgp hgm hadj hdisj
  exact ⟨by simpa using hneg 0, by simpa using hpos 0⟩

/-- A simple polygon closing up a window of the pocket line of the crossed edge `m` of a level line.
Every vertex in the box off the line is off the polygon; the neighbours of the line at the indices of the
window, off the polygon, have winding number `κ` on the left and `κ - 1` on the right; the cell `ℓ m` has
winding number `κ - 1` and the cell `ℓ (m + 1)` has winding number `κ`; the winding number of the cells
does not change across a crossed edge of index `j ≠ m` with `x_j^-` in the box. -/
theorem sidesPolygon_exists (hL : IsLevelLine ℓ ι H) {m : ℤ}
    (hgp : Planar.IsRay squareLattice gp) (hgm : Planar.IsRay squareLattice gm)
    (hgp0 : gp 0 = (Separation.dualEdge ℓ ι m).2) (hgm0 : gm 0 = (Separation.dualEdge ℓ ι m).1)
    (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H) (r₀ : ℤ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (u : ℤ × ℤ) (c : squareLattice.Walk u u) (κ : ℤ), c.IsCycle ∧ (κ = 0 ∨ κ = 1) ∧
      (∀ v, InBox r₀ v → v ∉ Set.range (pocketLineOfRays gp gm) → v ∉ c.support) ∧
      (∀ n : ℤ, -(M : ℤ) < n → n < M → ∀ y, y ∉ c.support →
        (IsLeftNeighbor (pocketLineOfRays gp gm) n y → winding c y = κ) ∧
        (IsRightNeighbor (pocketLineOfRays gp gm) n y → winding c y = κ - 1)) ∧
      winding c (ℓ m) = κ - 1 ∧ winding c (ℓ (m + 1)) = κ ∧
      ∀ j, j ≠ m → InBox r₀ (Separation.dualEdge ℓ ι j).1 →
        winding c (ℓ (j + 1)) = winding c (ℓ j) := by
  have hadj := sidesPolygon_adj hgp0 hgm0
  have hdisj := sidesPolygon_disjoint hgpH hgmH
  obtain ⟨hRay, hTree, hne, -, -⟩ := pocketRay_facts hgp hgm hadj hdisj
  have hroot : gp 0 = pocketRay gp gm 0 := by simp [pocketRay]
  obtain ⟨u, c, hc, hwin, hlocal⟩ :=
    AhlbergHoffman.A2.PartB.Late.exists_isCycle_lineOfRays_of_treeLike hgp hRay hroot hTree hne M r₀
  have hΛ : lineOfRays gp (pocketRay gp gm) = pocketLineOfRays gp gm := rfl
  rw [hΛ] at hwin hlocal
  obtain ⟨κ, hκ, hkey, hfaces⟩ := exists_winding_faces_of_isCycle hc
  obtain ⟨e0, e1⟩ := sidesPolygon_lam_zero hgp hgm hadj hdisj
  have hdart0 : (pocketLineOfRays gp gm 0, pocketLineOfRays gp gm 1) ∈ c.darts.map (·.toProd) := by
    simpa using hwin 0 (by omega) (by omega)
  have hq : pocketLineOfRays gp gm 0 = Contour.corner (ℓ m) (ι m + 1) := by
    rw [e0, hgp0]; rfl
  have hq' : pocketLineOfRays gp gm 1 = Contour.corner (ℓ m) (ι m) := by
    rw [e1, hgm0]; rfl
  refine ⟨u, c, κ, hc, hκ, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hvBox hvΛ hv
    exact hvΛ (mem_range_of_mem_support_inBox hc hlocal hvBox hv)
  · intro n hn1 hn2 y hy
    have hd1 : (pocketLineOfRays gp gm (n - 1), pocketLineOfRays gp gm n) ∈
        c.darts.map (·.toProd) := by
      simpa using hwin (n - 1) (by omega) (by omega)
    have hd2 : (pocketLineOfRays gp gm n, pocketLineOfRays gp gm (n + 1)) ∈
        c.darts.map (·.toProd) := by
      simpa using hwin n (by omega) (by omega)
    constructor
    · intro hy'
      have h := hkey _ _ _ y hd1 hd2 hy'.1 hy
      rwa [ite_eq_left hy'.2.2] at h
    · intro hy'
      have h := hkey _ _ _ y hd1 hd2 hy'.1 hy
      have hnot : ¬ CcwSBtw (pocketLineOfRays gp gm (n + 1) - pocketLineOfRays gp gm n)
          (y - pocketLineOfRays gp gm n)
          (pocketLineOfRays gp gm (n - 1) - pocketLineOfRays gp gm n) := fun h' =>
        not_sbtw_and_sbtw_fin4 _ _ _ ⟨h', hy'.2.2⟩
      rwa [ite_eq_right hnot] at h
  · have h := (hfaces _ _ hdart0).2
    rwa [hq, hq', rightFace_corner] at h
  · have h := (hfaces _ _ hdart0).1
    rwa [hq, hq', leftFace_corner, ← hL.step m] at h
  · intro j hjm hbox
    have hP := isWindingPair_winding c
    have hstep := windingPair_step hP (ℓ j) (ι j)
    rw [← hL.step j] at hstep
    rw [hstep]
    have hnet : walkNet c (Contour.corner (ℓ j) (ι j)) (Contour.corner (ℓ j) (ι j + 1)) = 0 := by
      unfold walkNet
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
      have hT := sidesPolygon_dualEdge_ne hL hgp hgm hgp0 hgm0 hgpH hgmH hjm
      have hx : (Separation.dualEdge ℓ ι j).1 = Contour.corner (ℓ j) (ι j) := rfl
      have hy : (Separation.dualEdge ℓ ι j).2 = Contour.corner (ℓ j) (ι j + 1) := rfl
      unfold stepNet
      have hA : ¬ (d.fst = Contour.corner (ℓ j) (ι j) ∧ d.snd = Contour.corner (ℓ j) (ι j + 1)) := by
        rintro ⟨h1, h2⟩
        obtain ⟨n, hn⟩ := hlocal d hd (Or.inl (by rw [h1, ← hx]; exact hbox))
        refine (hT n).1 ?_
        have : d.toProd = (d.fst, d.snd) := rfl
        rw [this, h1, h2] at hn
        rw [← hx, ← hy] at hn
        exact hn
      have hB : ¬ (d.fst = Contour.corner (ℓ j) (ι j + 1) ∧ d.snd = Contour.corner (ℓ j) (ι j)) := by
        rintro ⟨h1, h2⟩
        obtain ⟨n, hn⟩ := hlocal d hd (Or.inr (by rw [h2, ← hx]; exact hbox))
        refine (hT n).2 ?_
        have : d.toProd = (d.fst, d.snd) := rfl
        rw [this, h1, h2] at hn
        rw [← hx, ← hy] at hn
        exact hn
      rw [ite_eq_right hA, ite_eq_right hB]
      rfl
    rw [hnet, sub_zero]

end AhlbergHoffman.A2.PartE
