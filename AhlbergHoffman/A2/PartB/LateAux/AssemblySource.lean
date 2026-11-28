/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyEvent
public import AhlbergHoffman.A2.PartB.LateAux.Sector

/-!
# Unpacking a good source

A translate of the good-source event provides a class ray with the property from the source
vertex whose sector is confined near the translated cone.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- Covariance and sector data of the class and the property at one environment. -/
structure CovData (ω : Config) (FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (C Pr : Config → Set (ℕ → ℤ × ℤ)) : Prop where
  covL : ∀ z x, FL (latticeShift z ω) x = fun k => FL ω (x + z) k - z
  covU : ∀ z x, FU (latticeShift z ω) x = fun k => FU ω (x + z) k - z
  covC : ∀ z (g : ℕ → ℤ × ℤ), g ∈ C (latticeShift z ω) ↔ (fun k => g k + z) ∈ C ω
  covPr : ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔ (fun k => g k + z) ∈ Pr ω
  sect : ∀ g ∈ C ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g

theorem source_unpack {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {C Pr : Config → Set (ℕ → ℤ × ℤ)} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hS : Setup ω (FL ω) (FU ω) A) (hc : CovData ω FL FU C Pr) {κ : ℝ}
    (hκ : -1 < κ ∧ κ < 1) {m : ℕ} {v : ℤ × ℤ}
    (hv : latticeShift v ω ∈ sourceEvent C Pr FL FU A κ m) :
    ∃ g : ℕ → ℤ × ℤ, g ∈ rays ω v ∧ g 0 = v ∧ g ∈ C ω ∧ g ∈ Pr ω ∧
      EndsIcc (FL ω 0) (FU ω 0) g ∧
      ∀ i, ∃ p : Plane, κ * |(A p) 1| ≤ (A p) 0 ∧ ‖toPlane (g i - v) - p‖ ≤ (m : ℝ) + 1 := by
  obtain ⟨⟨⟨g₀, hg₀C, hg₀0, hg₀P⟩, hL⟩, hU⟩ := hv
  set g : ℕ → ℤ × ℤ := fun k => g₀ k + v with hg
  have hgC : g ∈ C ω := (hc.covC v g₀).1 hg₀C
  have hgP : g ∈ Pr ω := (hc.covPr v g₀).1 hg₀P
  have hg0 : g 0 = v := by simp [hg, hg₀0]
  obtain ⟨hgr, hgs⟩ := hc.sect g hgC
  rw [hg0] at hgr hgs
  have hgs0 : EndsIcc (FL ω 0) (FU ω 0) g :=
    endsIcc_at_root (L := FL ω) (U := FU ω) hS.coalL hS.coalU (g := g) (by rw [hg0]; exact hgs) 0
  have hLe : FL (latticeShift v ω) 0 = fun k => FL ω v k - v := by
    rw [hc.covL v 0, zero_add]
  have hUe : FU (latticeShift v ω) 0 = fun k => FU ω v k - v := by
    rw [hc.covU v 0, zero_add]
  have hbL : badSet A κ (FL (latticeShift v ω) 0) =
      {i : ℕ | (A (toPlane (FL ω v i - v))) 0 < κ * |(A (toPlane (FL ω v i - v))) 1|} := by
    rw [hLe]; rfl
  have hbU : badSet A κ (FU (latticeShift v ω) 0) =
      {i : ℕ | (A (toPlane (FU ω v i - v))) 0 < κ * |(A (toPlane (FU ω v i - v))) 1|} := by
    rw [hUe]; rfl
  refine ⟨g, hgr, hg0, hgC, hgP, hgs0, ?_⟩
  exact hS.confine hgr hgs hκ (m := m) (by rw [← hbL]; exact hL.2) (by rw [← hbL]; exact hL.1)
    (by rw [← hbU]; exact hU.2) (by rw [← hbU]; exact hU.1)

theorem exists_goodCut_pos (P : Measure Config) [IsProbabilityMeasure P]
    (C Pr : Config → Set (ℕ → ℤ × ℤ)) (FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (κ : ℝ)
    (hfin : ∀ᵐ ω ∂P, (badSet A κ (FL ω 0)).Finite ∧ (badSet A κ (FU ω 0)).Finite)
    (hpos : 0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω}) :
    ∃ m : ℕ, 0 < P (sourceEvent C Pr FL FU A κ m) := by
  obtain ⟨m, hm⟩ := exists_pos_measure_inter_of_ae_cover (P := P)
    (A := {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω})
    (B := fun n => {ω | GoodCut A κ n (FL ω 0)} ∩ {ω | GoodCut A κ n (FU ω 0)}) hpos (by
      filter_upwards [hfin] with ω h _
      refine ⟨max (badSet A κ (FL ω 0)).ncard (badSet A κ (FU ω 0)).ncard, ⟨h.1, le_max_left _ _⟩,
        h.2, le_max_right _ _⟩)
  refine ⟨m, ?_⟩
  convert hm using 1
  simp only [sourceEvent, inter_assoc]

end AhlbergHoffman.A2.PartB.Late
