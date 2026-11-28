/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradiction2
public import AhlbergHoffman.A2.PartE.Infra.Coalescence

/-!
# Convex marked coalescence classes

Jordan trapping gives convexity, and two-sided
unboundedness then gives a single class for each side.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

/-- Marked rays in one slice that meet have the same tail. -/
theorem markedSide_coalesce_of_meet {D : MarkedVarData} {C : Canon} {J : Chart}
    {O : OneSided} {G : MarkedArrows} {ξ : MarkedState D} {σ : Bool}
    (h : markedSideDomain C J O D σ ξ) {m n : ℤ} {i j : ℕ}
    (heq : markedSideRay C J O D G σ ξ m h i = markedSideRay C J O D G σ ξ n h j) :
    Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h) := by
  refine ⟨i, j, fun k => ?_⟩
  cases σ
  · exact (markedRay_add G ξ.ω ξ.ρ _ _ i k).symm.trans
      ((congrArg (fun x => markedRay G ξ.ω ξ.ρ _ x k) heq).trans (markedRay_add G ξ.ω ξ.ρ _ _ j k))
  · exact (markedRay_add G ξ.ω ξ.ρ _ _ i k).symm.trans
      ((congrArg (fun x => markedRay G ξ.ω ξ.ρ _ x k) heq).trans (markedRay_add G ξ.ω ξ.ρ _ _ j k))

/-- Convexity of the classes and unboundedness imply coalescence of every pair. -/
theorem markedSide_all_of_trap {D : MarkedVarData} {C : Canon} {J : Chart}
    {O : OneSided} {G : MarkedArrows} {ξ : MarkedState D} {σ : Bool}
    (h : markedSideDomain C J O D σ ξ)
    (htrap : ∀ (m₁ n m₂ : ℤ), m₁ < n → n < m₂ → ∀ (i j : ℕ),
      markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j →
      (∀ i' < i, ∀ j' : ℕ, markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j') →
      markedSideRay C J O D G σ ξ m₁ h i ∈ range (markedSideRay C J O D G σ ξ n h))
    (hunb : ∀ N : ℤ,
      (∃ n : ℤ, N < n ∧ Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)) ∧
      ∃ n : ℤ, n < N ∧ Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)) :
    ∀ m n : ℤ, Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h) := by
  classical
  refine PartE.rel_eq_univ_of_convex_unbounded
    (PartE.coalesce_equivalence.comap (fun m : ℤ => markedSideRay C J O D G σ ξ m h)) ?_ ?_ ?_
  · intro m₁ n m₂ h₁ h₂ hco
    obtain ⟨i, j, hij⟩ := hco
    have hex : ∃ i j : ℕ, markedSideRay C J O D G σ ξ m₁ h i = markedSideRay C J O D G σ ξ m₂ h j :=
      ⟨i, j, by simpa using hij 0⟩
    obtain ⟨j₀, hj₀⟩ := Nat.find_spec hex
    have hfirst : ∀ i' < Nat.find hex, ∀ j' : ℕ,
        markedSideRay C J O D G σ ξ m₁ h i' ≠ markedSideRay C J O D G σ ξ m₂ h j' :=
      fun i' hi' j' he => Nat.find_min hex hi' ⟨j', he⟩
    obtain ⟨k, hk⟩ := htrap m₁ n m₂ h₁ h₂ _ j₀ hj₀ hfirst
    exact markedSide_coalesce_of_meet h hk.symm
  · exact not_bddBelow_iff.2 fun N => by
      obtain ⟨n, hn, hr⟩ := (hunb N).2
      exact ⟨n, hr, hn⟩
  · exact not_bddAbove_iff.2 fun N => by
      obtain ⟨n, hn, hr⟩ := (hunb N).1
      exact ⟨n, hr, hn⟩

end MarkedCoalescenceAux
open MarkedCoalescenceAux

theorem Route.F827 (hF821 : Stmt.F821) (hF826 : Stmt.F826)
    (hF802 : Stmt.F802) (hF801 : Stmt.F801) : Stmt.F827 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have hbound := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hac₀ : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
    (Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _)
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P :=
    ((cond_absolutelyContinuous (μ := markedMeasure P μ J O Ms Xb D M)
      (s := markedSigmaPlus P μ J O Ms Xb D)).map (MarkedCrossingAux.measurable_marked_env D)).trans hac₀
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hs : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ markedSigma P μ J O Ms Xb D :=
    cond_absolutelyContinuous.ae_le (ae_restrict_mem₀ hsigma)
  have htrap := ae_marked_environment hac
    (hF826 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  filter_upwards [hs, htrap,
    hF821 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM]
    with ξ hξ ht hu
  intro σ h
  refine markedSide_all_of_trap h (ht ξ rfl hξ σ h) (fun N => ?_)
  obtain ⟨⟨n, hn, hnmem⟩, n', hn', hnmem'⟩ := hu σ 0 N
  obtain ⟨h', hco⟩ := hnmem
  obtain ⟨h'', hco'⟩ := hnmem'
  exact ⟨⟨n, hn, hco⟩, n', hn', hco'⟩

end AhlbergHoffman.A2.PartF
