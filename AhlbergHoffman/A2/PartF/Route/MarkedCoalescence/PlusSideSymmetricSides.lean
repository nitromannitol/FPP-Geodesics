/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.PlusSideSymmetricWinding
public import AhlbergHoffman.A2.PartE.Infra.Planar.Sides
public import AhlbergHoffman.A2.PartE.Route.Bridge

/-!
# Sides of the marked pocket line

The reversed cell sequence is a level line.
The deterministic planar cell-side theorem determines the sides of all its corners.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
open MarkedCoalescenceAux

/-- Conditional on distinct crossings and simple phase rays, the level curve
crosses the pocket line from its left into its right. -/
theorem Route.F829 (hF808 : Stmt.F808) (hF807 : Stmt.F807)
    (hF870 : Stmt.F870) : Stmt.F829 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  have hi := hF808 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hp := hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hr := hF870 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  filter_upwards [hi, hp, hr] with ω hi hp hr
  intro ξ hω hξ hl hu m n Λ hΛ
  subst ω
  let ℓ := fun k : ℤ => (markedAt D ξ (-k)).q
  let ι := fun k : ℤ => (markedAt D ξ (-k)).i
  let H := {v : Vertex | ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t v}
  have hedge (k : ℤ) : Separation.dualEdge ℓ ι k =
      (markedXMinus D ξ (-k), markedXPlus D ξ (-k)) := rfl
  have hlevel : PartE.IsLevelLine ℓ ι H := by
    constructor
    · intro k
      have hh := markedTrap_cen_pred ξ (-k)
      have he : -k - 1 = -(k + 1) := by omega
      rw [he] at hh
      change (2 : ℤ) • ℓ (k + 1) + (1, 1) = (2 : ℤ) • ℓ k + (1, 1) + (2 : ℤ) • step (ι k) at hh
      have heq : (2 : ℤ) • ℓ (k + 1) = (2 : ℤ) • (ℓ k + step (ι k)) := by
        calc
          _ = (2 : ℤ) • ℓ k + (2 : ℤ) • step (ι k) := by
            exact add_right_cancel (show (2 : ℤ) • ℓ (k + 1) + (1, 1) =
              ((2 : ℤ) • ℓ k + (2 : ℤ) • step (ι k)) + (1, 1) from by
                rw [hh]; abel)
          _ = _ := (smul_add _ _ _).symm
      exact PartE.trap_two_smul_inj heq
    · intro k
      rw [hedge]
      exact (profile_markedXPlus_lt_lt_markedXMinus ξ (-k)).2
    · intro k
      rw [hedge]
      exact not_lt.mpr (profile_markedXPlus_lt_lt_markedXMinus ξ (-k)).1.le
    · intro j k heq
      rw [hedge, hedge] at heq
      have hh := (hi ξ rfl hξ).2 (-j) (-k) heq
      omega
  let gp := markedRightRay C J O D G ξ m hl
  let gm := markedLeftRay C J O D G ξ m hu
  have hgp : Planar.IsRay Planar.squareLattice gp :=
    ⟨fun k => markedTrap_sideRay_adj (G := G) ξ true m hl k,
      (hr ξ rfl hξ true hl (markedXPlus D ξ m)).2.2⟩
  have hgm : Planar.IsRay Planar.squareLattice gm :=
    ⟨fun k => markedTrap_sideRay_adj (G := G) ξ false m hu k,
      (hr ξ rfl hξ false hu (markedXMinus D ξ m)).2.2⟩
  have hgpH (k : ℕ) : gp k ∉ H :=
    not_lt.mpr ((hp ξ rfl hξ hl hu (markedXPlus D ξ m)).2
      (profile_markedXPlus_lt_lt_markedXMinus ξ m).1 k).le
  have hgmH (k : ℕ) : gm k ∈ H :=
    (hp ξ rfl hξ hl hu (markedXMinus D ξ m)).1
      (profile_markedXPlus_lt_lt_markedXMinus ξ m).2 k
  have hdisj : Disjoint (Set.range gp) (Set.range gm) := by
    rw [Set.disjoint_left]
    rintro y ⟨i, rfl⟩ ⟨j, heq⟩
    exact hgpH i (heq ▸ hgmH j)
  have hadj : Planar.squareLattice.Adj (gp 0) (gm 0) := (markedTrap_xMinus_adj ξ m).symm
  obtain ⟨-, hneg, hpos, -⟩ := PartE.pocketLineOfRays_facts hgp hgm hadj hdisj
  have heqΛ : Λ = fun k : ℤ => PartE.pocketLineOfRays gp gm (k + 1) := by
    funext k
    rw [hΛ]
    split_ifs with hk
    · have he : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      rw [he, hpos]
      simp only [Int.toNat_natCast]
      rfl
    · have he : k + 1 = -(((-k - 1).toNat : ℕ) : ℤ) := by omega
      rw [he, hneg]
  have hleft (z : Vertex) : Planar.IsLeftOf Λ z ↔ Planar.IsLeftOf (PartE.pocketLineOfRays gp gm) z := by
    rw [heqΛ]
    exact PartE.isLeftOf_comp_add_iff _ 1 _
  have hright (z : Vertex) : Planar.IsRightOf Λ z ↔ Planar.IsRightOf (PartE.pocketLineOfRays gp gm) z := by
    rw [heqΛ]
    exact PartE.isRightOf_comp_add_iff _ 1 _
  have hrange : Set.range Λ = Set.range (PartE.pocketLineOfRays gp gm) := by
    rw [heqΛ]
    ext y
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k - 1, by simp only [sub_add_cancel]⟩
  have hcorn (k : Fin 4) :
      (m ≤ n → ¬ Planar.IsLeftOf Λ (corner (markedAt D ξ n).q k)) ∧
      (n < m → ¬ Planar.IsRightOf Λ (corner (markedAt D ξ n).q k)) := by
    let z := corner (markedAt D ξ n).q k
    have hz : z ∈ Set.range (corner (ℓ (-n))) := by
      exact ⟨k, by simp only [ℓ, neg_neg, z]⟩
    have hs (hoff : z ∉ Set.range Λ) := PartE.pocketLineOfRays_sides hlevel
      (m := -m) (k := -n) hgp hgm
      (by rw [hedge, neg_neg]; rfl) (by rw [hedge, neg_neg]; rfl) hgpH hgmH hz
      (by rwa [← hrange])
    have hnot := PartE.not_isLeftOf_and_isRightOf_pocketLineOfRays hgp hgm hadj hdisj z
    constructor
    · intro hmn hL
      exact hnot ⟨(hleft z).mp hL, (hs hL.notMem_range).1 (by omega)⟩
    · intro hnm hR
      exact hnot ⟨(hs hR.notMem_range).2 (by omega), (hright z).mp hR⟩
  refine ⟨hcorn, ?_, ?_⟩
  · intro hmn
    exact ⟨(hcorn (markedAt D ξ n).i).1 hmn.le,
      (hcorn ((markedAt D ξ n).i + 1)).1 hmn.le⟩
  · intro hnm
    exact ⟨(hcorn (markedAt D ξ n).i).2 hnm,
      (hcorn ((markedAt D ξ n).i + 1)).2 hnm⟩

end AhlbergHoffman.A2.PartF
