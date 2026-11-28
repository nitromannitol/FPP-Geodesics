/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord

/-!
# Trapping for both signs

A simple trajectory cannot remain in a finite trap.
The phase and domain inputs are explicit in addition to the finite trap input.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

theorem markedSideRay_succ (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData)
    (G : MarkedArrows) (σ : Bool) (ξ : MarkedState D) (n : ℤ)
    (h : markedSideDomain C J O D σ ξ) (k : ℕ) :
    markedLineSucc C J O D G σ ξ h (markedSideRay C J O D G σ ξ n h k) =
      markedSideRay C J O D G σ ξ n h (k + 1) := by
  cases σ <;>
    exact markedRay_add G ξ.ω ξ.ρ _ _ k 1

end MarkedCoalescenceAux

/-- Conditional on the finite trap and the simple, phase-preserving trajectory inputs,
every intervening ray hits the first common vertex. -/
theorem Route.F826 (hF825 : Stmt.F825) (hF870 : Stmt.F870)
    (hF807 : Stmt.F807) (hF806 : Stmt.F806) : Stmt.F826 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  have ht := hF825 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hi := hF870 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hp := hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hd := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  filter_upwards [ht, hi, hp, hd] with ω ht hi hp hd
  intro ξ hω hξ σ h m₁ n m₂ h₁ h₂ i j hij hfirst
  subst ω
  obtain ⟨hl, hu⟩ := hd ξ rfl hξ.2.1
  have hphase (k : ℕ) :
      if σ then Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G σ ξ n h k) < ξ.s
      else ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G σ ξ n h k) := by
    cases σ with
    | false =>
      exact (hp ξ rfl hξ hl hu (markedXMinus D ξ n)).1
        (profile_markedXPlus_lt_lt_markedXMinus ξ n).2 k
    | true =>
      exact (hp ξ rfl hξ hl hu (markedXPlus D ξ n)).2
        (profile_markedXPlus_lt_lt_markedXMinus ξ n).1 k
  have hinj : Function.Injective (markedSideRay C J O D G σ ξ n h) := by
    cases σ <;> exact (hi ξ rfl hξ _ h _).2.2
  obtain ⟨B, -, hnB, hclosed⟩ := ht ξ rfl hξ σ h m₁ m₂ (h₁.trans h₂) i j hij hfirst
  by_contra hw
  have hall (k : ℕ) : markedSideRay C J O D G σ ξ n h k ∈ B := by
    induction k with
    | zero => exact hnB n h₁ h₂
    | succ k ih =>
      have hne : markedSideRay C J O D G σ ξ n h k ≠
          markedSideRay C J O D G σ ξ m₁ h i := fun he => hw ⟨k, he⟩
      have hs := hclosed _ ih hne (hphase k)
      rwa [MarkedCoalescenceAux.markedSideRay_succ] at hs
  exact Set.infinite_range_of_injective hinj
    (B.finite_toSet.subset (by rintro _ ⟨k, rfl⟩; exact hall k))

end AhlbergHoffman.A2.PartF
