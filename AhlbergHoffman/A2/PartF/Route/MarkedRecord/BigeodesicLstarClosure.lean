/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarDictionary
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarMeasure

/-!
# Trapping closure of `Λ_*^σ`, entry neighbours and the unique predecessor

* `Route.F851`: for `ξ ∈ Σ_good^+` over the environments of the trapping statement, the successor `markedLineSucc` is trapping at the
  roots, hence the vertex sets of the rays are convex (a); `Λ_*^σ` is the liminf of the trajectories, hence closed
  under the successor (b) and a segment of a trajectory between two of its points stays in it (c).
* `Route.F852`: the roots eventually avoid any vertex (finitely many `N` have root `v`), so `g_{-N}^σ` enters
  `v` from a neighbour for large `N` (a); convexity and the simplicity of the rays give the predecessor
  statement (a); `PartE.existsUnique_pred_mem_liminfTrajSet` gives the unique predecessor (b).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

section Roots

variable {D : MarkedVarData}

/-- The four vectors from the endpoint `x̃^+` to the endpoint `x̃^-` of a crossed edge. -/
def edgeDiff : Fin 4 → Vertex := ![(-1, 0), (0, -1), (1, 0), (0, 1)]

theorem corner_sub_corner_succ (q : Vertex) (i : Fin 4) :
    ∃ k : Fin 4, corner q i - corner q (i + 1) = edgeDiff k := by
  fin_cases i
  · exact ⟨0, by simp [corner, edgeDiff]⟩
  · exact ⟨1, by simp [corner, edgeDiff]⟩
  · exact ⟨2, by simp [corner, edgeDiff]⟩
  · exact ⟨3, by simp [corner, edgeDiff]⟩

theorem markedXMinus_sub_markedXPlus (ξ : MarkedState D) (n : ℤ) :
    ∃ k : Fin 4, markedXMinus D ξ n - markedXPlus D ξ n = edgeDiff k :=
  corner_sub_corner_succ _ _

/-- The roots `x̃_{-N}^σ` eventually avoid every vertex, when the crossed edges are pairwise different. -/
theorem eventually_markedSideStart_ne (σ : Bool) (ξ : MarkedState D)
    (hinj : ∀ m n : ℤ, (markedXMinus D ξ m, markedXPlus D ξ m) = (markedXMinus D ξ n, markedXPlus D ξ n) →
      m = n) (v : Vertex) :
    ∀ᶠ N : ℕ in atTop, markedSideStart D σ ξ (-(N : ℤ)) ≠ v := by
  let φ : ℤ → Vertex × Vertex := fun n => (markedXMinus D ξ n, markedXPlus D ξ n)
  let A : Set (Vertex × Vertex) :=
    Set.range (fun k : Fin 4 => (v + edgeDiff k, v)) ∪ Set.range (fun k : Fin 4 => (v, v - edgeDiff k))
  have hA : A.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hφ : Set.InjOn φ (φ ⁻¹' A) := fun m _ n _ h => hinj m n h
  have hS : (φ ⁻¹' A).Finite := hA.preimage hφ
  have hsub : ∀ n : ℤ, markedSideStart D σ ξ n = v → n ∈ φ ⁻¹' A := by
    intro n hn
    obtain ⟨k, hk⟩ := markedXMinus_sub_markedXPlus ξ n
    cases σ with
    | true =>
      have h2 : markedXPlus D ξ n = v := hn
      refine Or.inl ⟨k, ?_⟩
      show (v + edgeDiff k, v) = (markedXMinus D ξ n, markedXPlus D ξ n)
      rw [h2, ← hk, ← h2]
      simp
    | false =>
      have h2 : markedXMinus D ξ n = v := hn
      refine Or.inr ⟨k, ?_⟩
      show (v, v - edgeDiff k) = (markedXMinus D ξ n, markedXPlus D ξ n)
      rw [h2] at hk ⊢
      rw [← hk]
      simp
  obtain ⟨b, hb⟩ := hS.bddBelow
  refine eventually_atTop.2 ⟨b.natAbs + 1, fun N hN hNv => ?_⟩
  have := hb (hsub _ hNv)
  omega

end Roots

end MarkedRecordAux

theorem Route.F851 (hF826 : Stmt.F826) (hF834 : Stmt.F834) : Stmt.F851 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have h834 := hF834 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h826 := hF826 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  filter_upwards [h834.1, MarkedRecordAux.ae_markedPlusMeasure_env hM h826] with ξ hξG hE σ h
  have hsig := MarkedRecordAux.markedGood_subset_markedSigma P μ C J O Ms Xb D G hξG
  have htrap := MarkedRecordAux.isTrapping_of_firstCommon σ ξ h fun m₁ n m₂ h₁ h₂ i j hij hf =>
    hE ξ rfl hsig σ h m₁ n m₂ h₁ h₂ i j hij hf
  refine ⟨fun m₁ n m₂ z h₁ h₂ hz₁ hz₂ =>
    MarkedRecordAux.mem_range_markedSideRay_of_trapping htrap h₁ h₂ hz₁ hz₂, fun v hv => ?_, ?_⟩
  · exact (MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).2
      (PartE.succ_mem_liminfTrajSet ((MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).1 hv))
  · intro v₁ hv₁ v₂ hv₂
    rcases MarkedRecordAux.liminfTrajSet_segment (markedLineSucc C J O D G σ ξ h)
      (MarkedRecordAux.markedSideStart D σ ξ) ((MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).1 hv₁)
      ((MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).1 hv₂) with ⟨k, hk, hseg⟩ | ⟨k, hk, hseg⟩
    · exact Or.inl ⟨k, hk, fun i hi => (MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).2 (hseg i hi)⟩
    · exact Or.inr ⟨k, hk, fun i hi => (MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).2 (hseg i hi)⟩

theorem Route.F852 (hF826 : Stmt.F826) (hF870 : Stmt.F870) (hF808 : Stmt.F808) (hF834 : Stmt.F834) :
    Stmt.F852 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have h834 := hF834 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h826 := hF826 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have h870 := hF870 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have h808 := hF808 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  filter_upwards [h834.1, MarkedRecordAux.ae_markedPlusMeasure_env hM h826,
    MarkedRecordAux.ae_markedPlusMeasure_env hM h870, MarkedRecordAux.ae_markedPlusMeasure_env hM h808] with
    ξ hξG hE826 hE870 hE808 σ h v hv
  have hsig := MarkedRecordAux.markedGood_subset_markedSigma P μ C J O Ms Xb D G hξG
  have htrap := MarkedRecordAux.isTrapping_of_firstCommon σ ξ h fun m₁ n m₂ h₁ h₂ i j hij hf =>
    hE826 ξ rfl hsig σ h m₁ n m₂ h₁ h₂ i j hij hf
  have hinjRay : ∀ x : Vertex, Function.Injective
      (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x) := fun x => (hE870 ξ rfl hsig σ h x).2.2
  have hinjSide : ∀ n : ℤ, Function.Injective (markedSideRay C J O D G σ ξ n h) := by
    intro n a b hab
    rw [MarkedRecordAux.markedSideRay_eq] at hab
    exact hinjRay _ hab
  have hesc : ∀ w : Vertex, ∀ᶠ N : ℕ in atTop, MarkedRecordAux.markedSideStart D σ ξ (-(N : ℤ)) ≠ w :=
    fun w => MarkedRecordAux.eventually_markedSideStart_ne σ ξ (hE808 ξ rfl hsig).2 w
  have hvL := (MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).1 hv
  have hsucc : ∀ (n : ℤ) (k : ℕ), markedSideRay C J O D G σ ξ n h (k + 1) =
      markedLineSucc C J O D G σ ξ h (markedSideRay C J O D G σ ξ n h k) := by
    intro n k
    rw [MarkedRecordAux.markedSideRay_eq_iterate, MarkedRecordAux.markedSideRay_eq_iterate,
      Function.iterate_succ_apply']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 : ∀ᶠ N : ℕ in atTop, v ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h) ∧
        MarkedRecordAux.markedSideStart D σ ξ (-(N : ℤ)) ≠ v := by
      refine Filter.Eventually.and ?_ (hesc v)
      filter_upwards [PartE.mem_liminfTrajSet_iff.1 hvL] with N hN
      rwa [MarkedRecordAux.range_markedSideRay_eq_trajSet]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 h1
    refine ⟨N₁, fun N hN => ?_⟩
    obtain ⟨⟨k', hk'⟩, hne⟩ := hN₁ N hN
    cases k' with
    | zero => exact (hne (by rw [MarkedRecordAux.markedSideRay_eq] at hk'; exact hk')).elim
    | succ k => exact ⟨k, hk'⟩
  · intro Na Nb Nc hab hbc ka kb kc hka hkb hkc hkac
    have hu₁ : markedSideRay C J O D G σ ξ (-(Nc : ℤ)) h kc ∈
        Set.range (markedSideRay C J O D G σ ξ (-(Nc : ℤ)) h) := ⟨kc, rfl⟩
    have hu₂ : markedSideRay C J O D G σ ξ (-(Nc : ℤ)) h kc ∈
        Set.range (markedSideRay C J O D G σ ξ (-(Na : ℤ)) h) := ⟨ka, hkac⟩
    obtain ⟨j, hj⟩ := MarkedRecordAux.mem_range_markedSideRay_of_trapping htrap
      (m₁ := -(Nc : ℤ)) (n := -(Nb : ℤ)) (m₂ := -(Na : ℤ)) (by omega) (by omega) hu₁ hu₂
    have h1 : markedSideRay C J O D G σ ξ (-(Nb : ℤ)) h (j + 1) = v := by
      rw [hsucc, hj, ← hkac, ← hsucc]
      exact hka
    have h2 : j + 1 = kb + 1 := hinjSide _ (h1.trans hkb.symm)
    have h3 : j = kb := by omega
    rw [← h3]
    exact hj.trans hkac.symm
  · obtain ⟨u, ⟨hu1, hu2⟩, huniq⟩ := PartE.existsUnique_pred_mem_liminfTrajSet
      (succ := markedLineSucc C J O D G σ ξ h) (x := MarkedRecordAux.markedSideStart D σ ξ)
      (fun n => hinjRay (MarkedRecordAux.markedSideStart D σ ξ n)) htrap
      (MarkedRecordAux.finite_markedLineSucc_preimage σ ξ h) hesc hvL
    exact ⟨u, ⟨(MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).2 hu1, hu2⟩, fun u' hu' =>
      huniq u' ⟨(MarkedRecordAux.mem_markedLimInf_iff_liminf σ ξ h).1 hu'.1, hu'.2⟩⟩

end AhlbergHoffman.A2.PartF
