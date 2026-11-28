/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Events
public import AhlbergHoffman.A2.PartC.Expectation.Brackets
public import AhlbergHoffman.A2.PartC.Expectation.Probability
public import AhlbergHoffman.A2.PartC.BracketAux.Geometry
public import Mathlib.Data.Fintype.Prod

/-! # The nine endpoint pairs containing a main cone

The consecutive forward wedges have indices `0, …, 4`; the main cone has
index `2`. The events use the measurable finite-walk characterization of
wedge membership. All probability assertions concern fixed deterministic rays.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

def expectationEnd_mainPairs : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun ab => ab.1 = 2 ∨ ab.2 = 2

def expectationEnd_mainEvent
    (R S : Fin 6 → Config → ℕ → ℤ × ℤ) (x u v : ℤ × ℤ) : Set Config :=
  ⋃ ab : {ab // ab ∈ expectationEnd_mainPairs},
    expectationEnd_pairEvent (R ab.1.1.castSucc) (R ab.1.1.succ)
      (S ab.1.2.castSucc) (S ab.1.2.succ) x u v

theorem expectationEnd_mem_mainEvent
    (R S : Fin 6 → Config → ℕ → ℤ × ℤ) {x u v : ℤ × ℤ} {ω : Config}
    {α β : Fin 5} (hmain : α = 2 ∨ β = 2)
    (hgeo : x ∈ geoSet ω (u + x) (v + x))
    (hR : ω ∈ expectationEnd_wedgeEvent (R α.castSucc) (R α.succ) (u + x) (v - u))
    (hS : ω ∈ expectationEnd_wedgeEvent (S β.castSucc) (S β.succ) (v + x) (u - v)) :
    ω ∈ expectationEnd_mainEvent R S x u v := by
  apply mem_iUnion.mpr
  refine ⟨⟨(α, β), ?_⟩, ⟨⟨hgeo, hR⟩, hS⟩⟩
  simpa only [expectationEnd_mainPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hmain

theorem expectationEnd_measurableSet_mainEvent
    (R S : Fin 6 → Config → ℕ → ℤ × ℤ)
    (hR : ∀ j n, Measurable fun ω => R j ω n)
    (hS : ∀ j n, Measurable fun ω => S j ω n) (x u v : ℤ × ℤ) :
    MeasurableSet (expectationEnd_mainEvent R S x u v) :=
  MeasurableSet.iUnion fun _ => expectationEnd_measurableSet_pairEvent _ _ _ _
    (hR _) (hR _) (hS _) (hS _) x u v

theorem expectationEnd_tendsto_arc_pair (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (a b E c d F : Config → ℕ → ℤ × ℤ)
    (hmeas : ∀ n, Measurable (fun ω => a ω n) ∧ Measurable (fun ω => b ω n) ∧
      Measurable (fun ω => E ω n) ∧ Measurable (fun ω => c ω n) ∧
      Measurable (fun ω => d ω n) ∧ Measurable (fun ω => F ω n))
    {w : Plane}
    (hgood : ∀ᵐ ω ∂P,
      (a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
        EndsCCW (b ω) (E ω) (a ω)) ∧
      (c ω ∈ rays ω 0 ∧ d ω ∈ rays ω 0 ∧ F ω ∈ rays ω 0 ∧
        EndsCCW (d ω) (F ω) (c ω)))
    (hmain : ∀ᵐ ω ∂P, dir (E ω) = {-w} ∧ dir (c ω) = {-w} ∧
      dir (d ω) = {-w} ∧ dir (F ω) = {w})
    (harc : ∃ A : Set Plane, w ∈ A ∧ A ⊆ Metric.sphere (0 : Plane) 1 ∧
      IsCompact A ∧ IsConnected A ∧ ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
        (∀ z ∈ A, 0 < bracketPairing ξ z) ∧
        ∀ᵐ ω ∂P, dir (a ω) ⊆ A ∧ dir (b ω) ⊆ A)
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) (x : ℤ × ℤ) :
    Tendsto (fun k => P (expectationEnd_pairEvent a b c d x (u k) (v k)))
      atTop (𝓝 0) := by
  obtain ⟨A, hwA, hAs, hAc, hAk, ξ, hξ, hpos, hdirs⟩ := harc
  have hrays : ∀ᵐ ω ∂P, a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
      c ω ∈ rays ω 0 ∧ d ω ∈ rays ω 0 ∧ F ω ∈ rays ω 0 :=
    hgood.mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hext : ∀ᵐ ω ∂P, (a ω = b ω ∨ EndsCCW (b ω) (E ω) (a ω)) ∧
      (c ω = d ω ∨ EndsCCW (d ω) (F ω) (c ω)) :=
    hgood.mono fun _ h => ⟨Or.inr h.1.2.2.2, Or.inr h.2.2.2.2⟩
  have hdir : ∀ᵐ ω ∂P, dir (a ω) ⊆ A ∧ dir (b ω) ⊆ A ∧
      dir (E ω) = {-w} ∧ dir (c ω) = {-w} ∧ dir (d ω) = {-w} ∧ dir (F ω) = {w} := by
    filter_upwards [hdirs, hmain] with ω hd hm
    exact ⟨hd.1, hd.2, hm⟩
  have hlim := expectation_tendsto_arc_main_bracket P hP hξ a b E c d F hmeas
    hwA hAs hAc hAk hpos hrays hext hdir u v huv
  apply hlim.congr
  intro k
  rw [expectationEnd_measure_pairEvent_shift P hP]
  exact (expectationEnd_measure_pairEvent_eq_bracket P hP a b E c d F hgood _ _).symm

theorem expectationEnd_tendsto_mainEvent (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (R S : Fin 6 → Config → ℕ → ℤ × ℤ) (E F : Config → ℕ → ℤ × ℤ)
    (hR : ∀ j n, Measurable fun ω => R j ω n)
    (hS : ∀ j n, Measurable fun ω => S j ω n)
    (hE : ∀ n, Measurable fun ω => E ω n)
    (hF : ∀ n, Measurable fun ω => F ω n)
    (hgood : ∀ᵐ ω ∂P,
      (∀ j, R j ω ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
      (∀ i j : Fin 6, i < j → EndsCCW (R j ω) (E ω) (R i ω)) ∧
      (∀ j, S j ω ∈ rays ω 0) ∧ F ω ∈ rays ω 0 ∧
      (∀ i j : Fin 6, i < j → EndsCCW (S j ω) (F ω) (S i ω)))
    {w : Plane}
    (hmain : ∀ᵐ ω ∂P, dir (R 2 ω) = {w} ∧ dir (R 3 ω) = {w} ∧
      dir (S 2 ω) = {-w} ∧ dir (S 3 ω) = {-w} ∧
      dir (E ω) = {-w} ∧ dir (F ω) = {w})
    (hRa : ∀ α : Fin 5, ∃ A : Set Plane, w ∈ A ∧ A ⊆ Metric.sphere (0 : Plane) 1 ∧
      IsCompact A ∧ IsConnected A ∧ ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
        (∀ z ∈ A, 0 < bracketPairing ξ z) ∧
        ∀ᵐ ω ∂P, dir (R α.castSucc ω) ⊆ A ∧ dir (R α.succ ω) ⊆ A)
    (hSa : ∀ α : Fin 5, ∃ A : Set Plane, -w ∈ A ∧ A ⊆ Metric.sphere (0 : Plane) 1 ∧
      IsCompact A ∧ IsConnected A ∧ ∃ ξ : ℤ × ℤ, IsPrimitiveVec ξ ∧
        (∀ z ∈ A, 0 < bracketPairing ξ z) ∧
        ∀ᵐ ω ∂P, dir (S α.castSucc ω) ⊆ A ∧ dir (S α.succ ω) ⊆ A)
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) (x : ℤ × ℤ) :
    Tendsto (fun k => P (expectationEnd_mainEvent R S x (u k) (v k)))
      atTop (𝓝 0) := by
  apply expectation_tendsto_measure_iUnion_zero
  intro ab
  let α := ab.1.1
  let β := ab.1.2
  have hpair : α = 2 ∨ β = 2 := (Finset.mem_filter.mp ab.2).2
  have hpairs : ∀ᵐ ω ∂P,
      (R α.castSucc ω ∈ rays ω 0 ∧ R α.succ ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
        EndsCCW (R α.succ ω) (E ω) (R α.castSucc ω)) ∧
      (S β.castSucc ω ∈ rays ω 0 ∧ S β.succ ω ∈ rays ω 0 ∧ F ω ∈ rays ω 0 ∧
        EndsCCW (S β.succ ω) (F ω) (S β.castSucc ω)) := by
    filter_upwards [hgood] with ω h
    exact ⟨⟨h.1 _, h.1 _, h.2.1, h.2.2.1 _ _ α.castSucc_lt_succ⟩,
      h.2.2.2.1 _, h.2.2.2.1 _, h.2.2.2.2.1, h.2.2.2.2.2 _ _ β.castSucc_lt_succ⟩
  rcases hpair with hα | hβ
  · have hm : ∀ᵐ ω ∂P, dir (F ω) = {-(-w)} ∧ dir (R α.castSucc ω) = {-(-w)} ∧
        dir (R α.succ ω) = {-(-w)} ∧ dir (E ω) = {-w} := by
      filter_upwards [hmain] with ω hm
      simpa only [hα, show (2 : Fin 5).castSucc = (2 : Fin 6) from rfl,
        show (2 : Fin 5).succ = (3 : Fin 6) from rfl, neg_neg] using
        And.intro hm.2.2.2.2.2 (And.intro hm.1 (And.intro hm.2.1 hm.2.2.2.2.1))
    have hlim := expectationEnd_tendsto_arc_pair P hP
      (S β.castSucc) (S β.succ) F (R α.castSucc) (R α.succ) E
      (fun n => ⟨hS _ n, hS _ n, hF n, hR _ n, hR _ n, hE n⟩)
      (hpairs.mono fun _ h => h.symm) hm (hSa β) v u
      (by simpa only [min_comm] using huv) x
    exact hlim.congr fun k => congrArg P (expectationEnd_pairEvent_comm _ _ _ _ x (v k) (u k))
  · have hm : ∀ᵐ ω ∂P, dir (E ω) = {-w} ∧ dir (S β.castSucc ω) = {-w} ∧
        dir (S β.succ ω) = {-w} ∧ dir (F ω) = {w} := by
      filter_upwards [hmain] with ω hm
      simpa only [hβ, show (2 : Fin 5).castSucc = (2 : Fin 6) from rfl,
        show (2 : Fin 5).succ = (3 : Fin 6) from rfl] using
        And.intro hm.2.2.2.2.1
          (And.intro hm.2.2.1 (And.intro hm.2.2.2.1 hm.2.2.2.2.2))
    exact expectationEnd_tendsto_arc_pair P hP
      (R α.castSucc) (R α.succ) E (S β.castSucc) (S β.succ) F
      (fun n => ⟨hR _ n, hR _ n, hE n, hS _ n, hS _ n, hF n⟩)
      hpairs hm (hRa α) u v huv x

end AhlbergHoffman.A2.PartC
