/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.ShiftMeasurable

/-!
# Pairing the pieces of the crossing shift

For the preservation of the crossing measure: the piece indexed by a starting edge and its
successor edge is carried to the piece indexed by the predecessor edge.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

variable {A : Config → Vertex → ℝ}

theorem crossing_translateState_iff {ξ : State} (z : Vertex)
    (hc : ∀ x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    IsCrossing A (translateState A z ξ) ↔ IsCrossing A ξ := by
  have hcorner (q : Vertex) (i : Fin 4) : corner (q - z) i + z = corner q i := by
    simp only [corner]
    abel
  have hr : (ξ.s - A ξ.ω z ∉ range (A (latticeShift z ξ.ω))) ↔ ξ.s ∉ range (A ξ.ω) := by
    constructor
    · intro h ⟨x, hx⟩
      apply h
      refine ⟨x - z, ?_⟩
      rw [hc, sub_add_cancel, hx]
    · intro h ⟨x, hx⟩
      apply h
      refine ⟨x + z, ?_⟩
      rw [hc] at hx
      linarith only [hx]
  change ((ξ.s - A ξ.ω z ∉ range (A (latticeShift z ξ.ω))) ∧
    ξ.s - A ξ.ω z < A (latticeShift z ξ.ω) (corner (ξ.q - z) ξ.i) ∧
    A (latticeShift z ξ.ω) (corner (ξ.q - z) (ξ.i + 1)) < ξ.s - A ξ.ω z) ↔ _
  simp only [hr, hc, hcorner, sub_lt_sub_iff_right]
  rfl

theorem predData_first (f : Vertex → ℝ) (s : ℝ) (q : Vertex) (j : Fin 4) :
    (predData f s (q, j)).1 = q - step (predData f s (q, j)).2 := by
  simp only [predData, step_add_two, sub_neg_eq_add]

theorem reference_pairing {p : Config × ℝ}
    (hc : ∀ z x, A (latticeShift z p.1) x = A p.1 (x + z) - A p.1 z) (i j : Fin 4) :
    (IsCrossing A (referenceState i p) ∧ (succData (A p.1) p.2 (0, i)).2 = j) ↔
      (IsCrossing A (referenceState j (levelShift A (step i) p)) ∧
        (predData (A (latticeShift (step i) p.1)) (p.2 - A p.1 (step i)) (0, j)).2 = i) := by
  let ζ : State := ⟨p.1, p.2, step i, j⟩
  have ht : translateState A (step i) ζ = referenceState j (levelShift A (step i) p) := by
    simp only [translateState, referenceState, levelShift, ζ, sub_self]
  have hreg (h : IsCrossing A ζ) : ∀ x, A p.1 x ≠ p.2 := regular_of_crossing h
  have hd := predData_cov (f := A p.1) (f' := A (latticeShift (step i) p.1))
    (s := p.2) (s' := p.2 - A p.1 (step i)) (φ := fun t => t - A p.1 (step i))
    (fun a b hab => sub_lt_sub_right hab _) (step i) (hc (step i)) rfl 0 j
  simp only [zero_add] at hd
  constructor
  · rintro ⟨h, hj⟩
    have he : crossPrev A (referenceState i p) = ζ := by
      simp only [crossPrev, referenceState, succData, zero_add, ζ]
      exact congrArg (fun k => (⟨p.1, p.2, step i, k⟩ : State)) hj
    have hζ : IsCrossing A ζ := he ▸ crossing_prev h
    refine ⟨?_, ?_⟩
    · rw [← ht]
      exact (crossing_translateState_iff (step i) (hc (step i))).mpr hζ
    · have hinv := predData_succData (regular_of_crossing h) h.2
      have hsucc : succData (A p.1) p.2 (0, i) = (step i, j) := by
        simp only [succData, zero_add]
        exact congrArg (Prod.mk (step i)) hj
      change predData (A p.1) p.2 (succData (A p.1) p.2 (0, i)) = (0, i) at hinv
      rw [hsucc] at hinv
      rw [hd, hinv]
  · rintro ⟨h, hi⟩
    have hζ : IsCrossing A ζ := by
      rw [← ht] at h
      exact (crossing_translateState_iff (step i) (hc (step i))).mp h
    have hsecond : (predData (A p.1) p.2 (step i, j)).2 = i := by
      simpa only [hd] using hi
    have hfirst : (predData (A p.1) p.2 (step i, j)).1 = 0 := by
      rw [predData_first, hsecond, sub_self]
    have he : predData (A p.1) p.2 (step i, j) = (0, i) := Prod.ext hfirst hsecond
    have hout := isOutgoing_predData (hreg hζ) hζ.2
    rw [he] at hout
    have hinv := succData_predData (hreg hζ) hζ.2
    rw [he] at hinv
    exact ⟨⟨hζ.1, hout⟩, congrArg Prod.snd hinv⟩

end OneCornerCrossingAux
end AhlbergHoffman.A2.PartF
