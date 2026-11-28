/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Curve.LatticePolygon

/-!
# Disjoint sides without a metric assumption

The finite polygon through a window proves disjointness of the two lattice
sides for any line made of two simple tree-like lattice rays.
-/

@[expose] public section

open SimpleGraph

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

private theorem line_mem_of_cycle_support_inBox {u : ℤ × ℤ} {ℓ : ℤ → ℤ × ℤ}
    {c : squareLattice.Walk u u} {r₀ : ℤ}
    (hc : c.IsCycle)
    (hlocal : ∀ d ∈ c.darts, InBox r₀ d.fst ∨ InBox r₀ d.snd →
      ∃ m : ℤ, d.toProd = (ℓ m, ℓ (m + 1)))
    {v : ℤ × ℤ} (hvBox : InBox r₀ v) (hv : v ∈ c.support) : v ∈ Set.range ℓ := by
  have hstart : v ∈ c.darts.map (·.fst) := by
    have heq := Walk.map_fst_darts_append c
    rw [← heq] at hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hv
    · cases c with
      | nil => exact absurd hc.not_nil (by simp)
      | cons hadj p => simp
  obtain ⟨d, hd, hdfst⟩ := List.mem_map.mp hstart
  have hdbox : InBox r₀ d.fst := by simpa [hdfst] using hvBox
  obtain ⟨m, hm⟩ := hlocal d hd (Or.inl hdbox)
  exact ⟨m, (congrArg Prod.fst hm).symm.trans hdfst⟩

/-- A vertex cannot lie on both sides of the line formed by two distinct
simple tree-like rays from a common root.
The proof closes the finite portion of the line between the two side-neighbor indices to a simple
polygon, then compares the winding numbers on its two sides. -/
theorem not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Planar.IsRay squareLattice Rm)
    (hRp : Planar.IsRay squareLattice Rp) (hroot : Rm 0 = Rp 0)
    (hTree : TreeLike Rm Rp) (hne : Rm ≠ Rp)
    (z : ℤ × ℤ) :
    ¬ (IsLeftOf (lineOfRays Rm Rp) z ∧ IsRightOf (lineOfRays Rm Rp) z) := by
  rintro ⟨hleft, hright⟩
  obtain ⟨nL, yL, hNL, pL, hpL⟩ := hleft
  obtain ⟨nR, yR, hNR, pR, hpR⟩ := hright
  obtain ⟨hadjL, hyLline, hccwL⟩ := hNL
  obtain ⟨hadjR, hyRline, hccwR⟩ := hNR
  let ℓ : ℤ → ℤ × ℤ := lineOfRays Rm Rp
  let p : squareLattice.Walk yL yR := pL.reverse.append pR
  have hpAvoid : ∀ v ∈ p.support, v ∉ Set.range ℓ :=
    forall_support_reverse_append pL pR hpL hpR
  let M : ℕ := max nL.natAbs nR.natAbs + 1
  have hnLAbs : abs nL < (M : ℤ) := by
    rw [← Int.natCast_natAbs nL]
    exact_mod_cast (show nL.natAbs < M by dsimp [M]; omega)
  have hnRAbs : abs nR < (M : ℤ) := by
    rw [← Int.natCast_natAbs nR]
    exact_mod_cast (show nR.natAbs < M by dsimp [M]; omega)
  have hnLBounds := abs_lt.mp hnLAbs
  have hnRBounds := abs_lt.mp hnRAbs
  obtain ⟨B₁, hB₁⟩ := exists_bound_list p.support (fun v => abs v.1)
  obtain ⟨B₂, hB₂⟩ := exists_bound_list p.support (fun v => abs v.2)
  let r₀ : ℤ := max B₁ B₂
  have hpBox : ∀ v ∈ p.support, InBox r₀ v := by
    intro v hv
    have h₁ : abs v.1 < r₀ := lt_of_lt_of_le (hB₁ v hv) (le_max_left B₁ B₂)
    have h₂ : abs v.2 < r₀ := lt_of_lt_of_le (hB₂ v hv) (le_max_right B₁ B₂)
    rcases abs_lt.mp h₁ with ⟨h₁lo, h₁hi⟩
    rcases abs_lt.mp h₂ with ⟨h₂lo, h₂hi⟩
    exact ⟨h₁lo, h₁hi, h₂lo, h₂hi⟩
  obtain ⟨u, c, hc, hwindow, hlocal⟩ :=
    exists_isCycle_lineOfRays_of_treeLike hRm hRp hroot hTree hne M r₀
  have hnotCycle : ∀ v ∈ p.support, v ∉ c.support := by
    intro v hv hvc
    exact hpAvoid v hv (line_mem_of_cycle_support_inBox hc hlocal (hpBox v hv) hvc)
  have hleftDart : (ℓ (nL - 1), ℓ nL) ∈ c.darts.map (·.toProd) := by
    have h := hwindow (nL - 1) (by omega) (by omega)
    simpa [ℓ, sub_add_cancel] using h
  have hleftNextDart : (ℓ nL, ℓ (nL + 1)) ∈ c.darts.map (·.toProd) := by
    have h := hwindow nL (by omega) (by omega)
    simpa [ℓ] using h
  have hrightDart : (ℓ (nR - 1), ℓ nR) ∈ c.darts.map (·.toProd) := by
    have h := hwindow (nR - 1) (by omega) (by omega)
    simpa [ℓ, sub_add_cancel] using h
  have hrightNextDart : (ℓ nR, ℓ (nR + 1)) ∈ c.darts.map (·.toProd) := by
    have h := hwindow nR (by omega) (by omega)
    simpa [ℓ] using h
  obtain ⟨k, -, -, hk⟩ := exists_winding_of_isCycle hc
  have hwindL : winding c yL = k := by
    have hccwL' : CcwSBtw (ℓ (nL + 1) - ℓ nL) (yL - ℓ nL)
        (ℓ (nL - 1) - ℓ nL) := by simpa [ℓ] using hccwL
    have h := hk (ℓ (nL - 1)) (ℓ nL) (ℓ (nL + 1)) yL
      hleftDart hleftNextDart hadjL (hnotCycle yL (by
        have : yL ∈ p.support := by
          exact Walk.start_mem_support p
        exact this))
    simpa only [ite_eq_left hccwL'] using h
  have hnotCcwR : ¬ CcwSBtw (ℓ (nR + 1) - ℓ nR) (yR - ℓ nR)
      (ℓ (nR - 1) - ℓ nR) := by
    intro h
    exact not_sbtw_and_sbtw_fin4 _ _ _ ⟨h, hccwR⟩
  have hwindR : winding c yR = k - 1 := by
    have h := hk (ℓ (nR - 1)) (ℓ nR) (ℓ (nR + 1)) yR
      hrightDart hrightNextDart hadjR (hnotCycle yR (by
        have : yR ∈ p.support := by
          exact Walk.end_mem_support p
        exact this))
    simpa only [ite_eq_right hnotCcwR] using h
  have hwindEq : winding c yL = winding c yR := winding_eq_of_walk c p hnotCycle
  rw [hwindL, hwindR] at hwindEq
  omega

end AhlbergHoffman.A2.PartB.Late
