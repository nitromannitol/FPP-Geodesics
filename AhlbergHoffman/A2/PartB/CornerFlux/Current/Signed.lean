/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Strip

/-!
# The signed edge flux
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

theorem isIncoming_cov {f f' : Vertex → ℝ} {s s' : ℝ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (z : Vertex) (hf : ∀ x, f' x = φ (f (x + z))) (hs : s' = φ s) (q : Vertex) (i : Fin 4) :
    IsIncoming f' s' q i ↔ IsIncoming f s (q + z) i := by
  have hc : ∀ k, corner (q + z) k = corner q k + z := fun k => by
    simp only [corner]; abel
  simp only [IsIncoming, hc, hf, hs, hφ.lt_iff_lt]

/-- Leaving through the edge `i + 2` is entering through the edge `i` of the neighbour; the marked
shift moves the neighbour to the reference cell. -/
theorem mem_outSet_iff_markedShift {i : Fin 4} {p : LevelBase} (hw : p ∈ levelWindow L)
    (h : TransAt L B (step (i + 2)) p.1 p.2.1) :
    p ∈ OutSet L B (i + 2) ↔ markedShift L B (step (i + 2)) p ∈ InSet L B i := by
  have hφ := strictMono_affinePhase (a := Profile B p.1 p.2.1 (step (i + 2))) h.1
  have hreg_iff : (∀ x, Profile B p.1 p.2.1 x ≠ p.2.2) ↔
      ∀ x, Profile B (markedShift L B (step (i + 2)) p).1
        (markedShift L B (step (i + 2)) p).2.1 x ≠ (markedShift L B (step (i + 2)) p).2.2 := by
    constructor
    · intro hr x hx
      change Profile B (latticeShift (step (i + 2)) p.1) (rParam L B p.1 (step (i + 2)) p.2.1) x =
        (p.2.2 - Profile B p.1 p.2.1 (step (i + 2))) /
          mShift B p.1 (step (i + 2)) p.2.1 at hx
      rw [h.2.2.2 x] at hx
      exact hr (x + step (i + 2)) (by have := (div_left_inj' h.1.ne').1 hx; linarith)
    · exact reg_of_shifted h
  have hio : IsOutgoing (Profile B p.1 p.2.1) p.2.2 0 (i + 2) ↔
      IsIncoming (Profile B (markedShift L B (step (i + 2)) p).1
        (markedShift L B (step (i + 2)) p).2.1) (markedShift L B (step (i + 2)) p).2.2 0 i := by
    have hc : IsIncoming (Profile B (markedShift L B (step (i + 2)) p).1
        (markedShift L B (step (i + 2)) p).2.1) (markedShift L B (step (i + 2)) p).2.2 0 i ↔
        IsIncoming (Profile B p.1 p.2.1) p.2.2 (0 + step (i + 2)) i :=
      isIncoming_cov hφ (step (i + 2)) h.2.2.2 rfl 0 i
    rw [hc, isOutgoing_iff_isIncoming, add_two_add_two]
  constructor
  · rintro ⟨_, hr, ho⟩
    exact ⟨⟨h.2.1, h.2.2.1⟩, hreg_iff.1 hr, hio.1 ho⟩
  · rintro ⟨_, hr, ho⟩
    exact ⟨hw, hreg_iff.2 hr, hio.2 ho⟩

theorem levelMeasure_outSet_add_two (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L))
    (i : Fin 4) :
    levelMeasure P L (OutSet L B (i + 2)) = levelMeasure P L (InSet L B i) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hae := ae_levelMeasure_transAt P hP hfam hpath (step (i + 2))
  have hw : ∀ᵐ p ∂levelMeasure P L, p ∈ levelWindow L :=
    ae_restrict_mem (Marked.measurableSet_levelWindow hL)
  have he : OutSet L B (i + 2) =ᵐ[levelMeasure P L] markedShift L B (step (i + 2)) ⁻¹' InSet L B i := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hae, hw] with p h1 h2 using mem_outSet_iff_markedShift h2 h1
  rw [measure_congr he]
  exact (hshift (step (i + 2))).measure_preimage (measurableSet_inSet hd hL i).nullMeasurableSet

end AhlbergHoffman.A2.PartB.CornerFlux
