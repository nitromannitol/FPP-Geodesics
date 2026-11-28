/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Planar.SidesPolygon

/-!
# The sides of the cells of a level line

The key lemma for the pocket argument in the crossing system.

* `pocketLineOfRays_sides`: for the pocket line `Λ` of the crossed edge `m` of a level line, a corner of
  the cell `ℓ k` off `Λ` is on the right of `Λ` if `k ≤ m` and on its left if `m < k`.

The proof closes up a window of `Λ` to a simple polygon (`sidesPolygon_exists`) and compares the winding
number of the polygon at the corner, which is that of the cell `ℓ k`, with its value at a neighbour of `Λ`.
-/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.Planar
open AhlbergHoffman.A2.PartB.CornerFlux

variable {gp gm : ℕ → ℤ × ℤ} {ℓ : ℤ → ℤ × ℤ} {ι : ℤ → Fin 4} {H : Set (ℤ × ℤ)}

/-- Any finite set of vertices lies in a box. -/
private theorem sides_exists_box (S : Finset (ℤ × ℤ)) : ∃ r₀ : ℤ, ∀ v ∈ S, InBox r₀ v := by
  obtain ⟨B₁, hB₁⟩ := exists_bound_list S.toList (fun v => |v.1|)
  obtain ⟨B₂, hB₂⟩ := exists_bound_list S.toList (fun v => |v.2|)
  refine ⟨max B₁ B₂, fun v hv => ?_⟩
  have h₁ := lt_of_lt_of_le (hB₁ v (Finset.mem_toList.2 hv)) (le_max_left B₁ B₂)
  have h₂ := lt_of_lt_of_le (hB₂ v (Finset.mem_toList.2 hv)) (le_max_right B₁ B₂)
  obtain ⟨h₁lo, h₁hi⟩ := abs_lt.mp h₁
  obtain ⟨h₂lo, h₂hi⟩ := abs_lt.mp h₂
  exact ⟨h₁lo, h₁hi, h₂lo, h₂hi⟩

/-- A function on `ℤ` constant across each step of an interval is constant on it. -/
private theorem sides_chain_eq {W : ℤ → ℤ} {a b : ℤ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → W (j + 1) = W j) : W b = W a := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b hab ih =>
    rw [h b hab (by omega)]
    exact ih fun j h1 h2 => h j h1 (by omega)

/-- The common value `w` of the winding number of a closed-up window of `Λ` along a walk from a corner
of a cell `ℓ k` to a neighbour `y` of `Λ`. -/
private theorem sides_values (hL : IsLevelLine ℓ ι H) {m : ℤ}
    (hgp : Planar.IsRay squareLattice gp) (hgm : Planar.IsRay squareLattice gm)
    (hgp0 : gp 0 = (Separation.dualEdge ℓ ι m).2) (hgm0 : gm 0 = (Separation.dualEdge ℓ ι m).1)
    (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H) {k : ℤ} {z y : ℤ × ℤ}
    (hz : z ∈ Set.range (Contour.corner (ℓ k))) (p : squareLattice.Walk z y)
    (hp : ∀ v ∈ p.support, v ∉ Set.range (pocketLineOfRays gp gm)) (n : ℤ) :
    ∃ κ w : ℤ, (IsLeftNeighbor (pocketLineOfRays gp gm) n y → w = κ) ∧
      (IsRightNeighbor (pocketLineOfRays gp gm) n y → w = κ - 1) ∧
      (k ≤ m → w = κ - 1) ∧ (m < k → w = κ) := by
  classical
  obtain ⟨j, rfl⟩ := hz
  obtain ⟨r₀, hr₀⟩ := sides_exists_box (p.support.toFinset ∪
    ((Finset.Icc (min k (m + 1)) (max k (m + 1))).image fun i => (Separation.dualEdge ℓ ι i).1))
  have hpbox : ∀ v ∈ p.support, InBox r₀ v := fun v hv => hr₀ v (by simp [hv])
  have hxbox : ∀ i, min k (m + 1) ≤ i → i ≤ max k (m + 1) →
      InBox r₀ (Separation.dualEdge ℓ ι i).1 := fun i h1 h2 =>
    hr₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩))
  obtain ⟨u, c, κ, hc, -, hA, hB, hm, hm1, hC⟩ :=
    sidesPolygon_exists hL hgp hgm hgp0 hgm0 hgpH hgmH r₀ (n.natAbs + 2) (by omega)
  have hnot : ∀ v ∈ p.support, v ∉ c.support := fun v hv => hA v (hpbox v hv) (hp v hv)
  have hyc : y ∉ c.support := hnot y (Walk.end_mem_support p)
  have hzc : Contour.corner (ℓ k) j ∉ c.support := hnot _ (Walk.start_mem_support p)
  have hwy : winding c y = winding c (Contour.corner (ℓ k) j) := (winding_eq_of_walk c p hnot).symm
  have hcell : winding c (Contour.corner (ℓ k) j) = winding c (ℓ k) := by
    have := (isWindingPair_winding c).face_eq_of_untouched (b := Contour.corner (ℓ k) j)
      (fun i => walkNet_eq_zero_of_notMem hzc _) j
    rw [face_corner] at this
    exact this.symm
  refine ⟨κ, winding c y, fun hy => (hB n (by omega) (by omega) y hyc).1 hy,
    fun hy => (hB n (by omega) (by omega) y hyc).2 hy, fun hkm => ?_, fun hmk => ?_⟩
  · have := sides_chain_eq (W := fun i => winding c (ℓ i)) hkm
      fun i h1 h2 => hC i (by omega) (hxbox i (by omega) (by omega))
    rw [hwy, hcell, ← this, hm]
  · have := sides_chain_eq (W := fun i => winding c (ℓ i)) (show m + 1 ≤ k by omega)
      fun i h1 h2 => hC i (by omega) (hxbox i (by omega) (by omega))
    rw [hwy, hcell, this, hm1]

/-- The sides of the cells of a level line. Let `Λ` be the pocket line of the crossed edge `m`: it runs in
along `gp`, in the complement of the high set `H`, across the crossed edge, and out along `gm`, in `H`.
A corner of a cell `ℓ k` with `k ≤ m`, off `Λ`, is on the right of `Λ`; a corner of a cell `ℓ k` with
`m < k`, off `Λ`, is on its left. -/
theorem pocketLineOfRays_sides (hL : IsLevelLine ℓ ι H) {m : ℤ}
    (hgp : Planar.IsRay squareLattice gp) (hgm : Planar.IsRay squareLattice gm)
    (hgp0 : gp 0 = (Separation.dualEdge ℓ ι m).2) (hgm0 : gm 0 = (Separation.dualEdge ℓ ι m).1)
    (hgpH : ∀ j, gp j ∉ H) (hgmH : ∀ j, gm j ∈ H) {k : ℤ} {z : ℤ × ℤ}
    (hz : z ∈ Set.range (Contour.corner (ℓ k))) (hzΛ : z ∉ Set.range (pocketLineOfRays gp gm)) :
    (k ≤ m → IsRightOf (pocketLineOfRays gp gm) z) ∧ (m < k → IsLeftOf (pocketLineOfRays gp gm) z) := by
  have hadj := sidesPolygon_adj hgp0 hgm0
  have hdisj := sidesPolygon_disjoint hgpH hgmH
  have hor := isLeftOf_or_isRightOf (pocketLineOfRays_facts hgp hgm hadj hdisj).1 hzΛ
  refine ⟨fun hkm => ?_, fun hmk => ?_⟩
  · refine hor.resolve_left fun ⟨n, y, hny, p, hp⟩ => ?_
    obtain ⟨κ, w, h1, -, h3, -⟩ := sides_values hL hgp hgm hgp0 hgm0 hgpH hgmH hz p hp n
    have h1' := h1 hny
    have h3' := h3 hkm
    omega
  · refine hor.resolve_right fun ⟨n, y, hny, p, hp⟩ => ?_
    obtain ⟨κ, w, -, h2, -, h4⟩ := sides_values hL hgp hgm hgp0 hgm0 hgpH hgmH hz p hp n
    have h2' := h2 hny
    have h4' := h4 hmk
    omega

end AhlbergHoffman.A2.PartE
