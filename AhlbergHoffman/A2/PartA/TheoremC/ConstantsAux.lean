/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.A2.Statements.TranslationErgodic

/-!
# Deterministic line values of interior rays

Either there is no interior ray, or the four line values are the same constants for all interior rays.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- If the sublevel event at the origin is null, then a.s. there is no sublevel ray at all. -/
theorem theoremC_sublevel_null_ae
    (P : Measure Config) (hinv : IsTranslationInvariant P)
    (Ga Gb : Config → Z2 → ℕ → Z2) (w : Z2) (positive upper : Bool) (q : ℚ)
    (hcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → Z2),
      g ∈ theoremCSublevel Ga Gb w positive upper q (latticeShift z ω) ↔
        (fun k => g k + z) ∈ theoremCSublevel Ga Gb w positive upper q ω)
    (h0 : P {ω | ∃ g ∈ theoremCSublevel Ga Gb w positive upper q ω, g 0 = 0} = 0) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → Z2, g ∉ theoremCSublevel Ga Gb w positive upper q ω := by
  have hz : ∀ x : Z2, ∀ᵐ ω ∂P, latticeShift x ω ∉
      {ω | ∃ g ∈ theoremCSublevel Ga Gb w positive upper q ω, g 0 = 0} := by
    intro x
    have h1 : ∀ᵐ ω ∂P, ω ∉
        {ω | ∃ g ∈ theoremCSublevel Ga Gb w positive upper q ω, g 0 = 0} :=
      measure_eq_zero_iff_ae_notMem.mp h0
    exact (hinv x).quasiMeasurePreserving.ae h1
  have hall : ∀ᵐ ω ∂P, ∀ x : Z2, latticeShift x ω ∉
      {ω | ∃ g ∈ theoremCSublevel Ga Gb w positive upper q ω, g 0 = 0} :=
    ae_all_iff.mpr hz
  filter_upwards [hcov, hall] with ω hc ha g hg
  apply ha (g 0)
  refine ⟨fun k => g k - g 0, ?_, by simp⟩
  rw [hc]
  simpa using hg

theorem theoremC_empty_or_deterministic_line_values
    (P : Measure Config) [IsProbabilityMeasure P] (hinv : IsTranslationInvariant P)
    (Ga Gb : Config → Z2 → ℕ → Z2) (w : Z2) (α β : ℝ)
    (hbound : ∀ᵐ ω ∂P, ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g →
      ∀ positive upper : Bool, α ≤ theoremCLineValue ω g w positive upper ∧
        theoremCLineValue ω g w positive upper ≤ β)
    (hcov : ∀ (positive upper : Bool) (q : ℚ), ∀ᵐ ω ∂P, ∀ z (g : ℕ → Z2),
      g ∈ theoremCSublevel Ga Gb w positive upper q (latticeShift z ω) ↔
        (fun k => g k + z) ∈ theoremCSublevel Ga Gb w positive upper q ω)
    (hsat : ∀ (positive upper : Bool) (q : ℚ),
      0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w positive upper q ω, g 0 = 0} →
        ∀ᵐ ω ∂P, ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g →
          g ∈ theoremCSublevel Ga Gb w positive upper q ω) :
    (∀ᵐ ω ∂P, ∀ g : ℕ → Z2, ¬ theoremCInterior Ga Gb ω g) ∨
      (0 < P {ω | ∃ g : ℕ → Z2, theoremCInterior Ga Gb ω g ∧ g 0 = 0}) ∧
      ∃ C : Bool → Bool → ℝ,
        (∀ positive upper, α ≤ C positive upper ∧ C positive upper ≤ β) ∧
        ∀ᵐ ω ∂P, ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g →
          ∀ positive upper : Bool, theoremCLineValue ω g w positive upper = C positive upper := by
  -- the dichotomy event
  have hF : ∀ᵐ ω ∂P, ∀ (p u : Bool) (q : ℚ),
      (0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} →
        ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g → g ∈ theoremCSublevel Ga Gb w p u q ω) ∧
      (P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} = 0 →
        ∀ g : ℕ → Z2, g ∉ theoremCSublevel Ga Gb w p u q ω) := by
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro u
    rw [ae_all_iff]; intro q
    by_cases hpos : 0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0}
    · filter_upwards [hsat p u q hpos] with ω h
      exact ⟨fun _ => h, fun h0 => absurd h0 hpos.ne'⟩
    · have h0 : P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      filter_upwards [theoremC_sublevel_null_ae P hinv Ga Gb w p u q (hcov p u q) h0] with ω h
      exact ⟨fun h' => absurd h' hpos, fun _ => h⟩
  obtain ⟨q0, hq0⟩ := exists_rat_gt β
  by_cases hE : 0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w true true q0 ω, g 0 = 0}
  · right
    have hOpos : 0 < P {ω | ∃ g : ℕ → Z2, theoremCInterior Ga Gb ω g ∧ g 0 = 0} :=
      lt_of_lt_of_le hE (measure_mono (fun ω ⟨g, hg, h0⟩ => ⟨g, hg.1, h0⟩))
    refine ⟨hOpos, ?_⟩
    -- choose a witness
    have hconull : ∀ᵐ ω ∂P, ω ∈ {ω | (∀ (p u : Bool) (q : ℚ),
      (0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} →
        ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g → g ∈ theoremCSublevel Ga Gb w p u q ω) ∧
      (P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} = 0 →
        ∀ g : ℕ → Z2, g ∉ theoremCSublevel Ga Gb w p u q ω)) ∧
      ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g →
      ∀ positive upper : Bool, α ≤ theoremCLineValue ω g w positive upper ∧
        theoremCLineValue ω g w positive upper ≤ β} := by
      filter_upwards [hF, hbound] with ω h1 h2 using ⟨h1, h2⟩
    set O := {ω | ∃ g : ℕ → Z2, theoremCInterior Ga Gb ω g ∧ g 0 = 0} with hO
    have hne : (O ∩ {ω | (∀ (p u : Bool) (q : ℚ),
      (0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} →
        ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g → g ∈ theoremCSublevel Ga Gb w p u q ω) ∧
      (P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} = 0 →
        ∀ g : ℕ → Z2, g ∉ theoremCSublevel Ga Gb w p u q ω)) ∧
      ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g →
      ∀ positive upper : Bool, α ≤ theoremCLineValue ω g w positive upper ∧
        theoremCLineValue ω g w positive upper ≤ β}).Nonempty := by
      apply nonempty_of_measure_ne_zero
      have : P (O ∩ _) = P O := measure_inter_conull (ae_iff.mp hconull)
      rw [this]; exact hOpos.ne'
    obtain ⟨ω0, ⟨g0, hg0, -⟩, hF0, hB0⟩ := hne
    refine ⟨fun p u => theoremCLineValue ω0 g0 w p u, fun p u => hB0 g0 hg0 p u, ?_⟩
    filter_upwards [hF] with ω hω g hg p u
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hgS : g ∈ theoremCSublevel Ga Gb w p u q ω := ⟨hg, hq1⟩
      have hpos : 0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} := by
        by_contra h
        exact (hω p u q).2 (nonpos_iff_eq_zero.mp (not_lt.mp h)) g hgS
      have := ((hF0 p u q).1 hpos g0 hg0).2
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hgS : g0 ∈ theoremCSublevel Ga Gb w p u q ω0 := ⟨hg0, hq1⟩
      have hpos : 0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w p u q ω, g 0 = 0} := by
        by_contra h
        exact (hF0 p u q).2 (nonpos_iff_eq_zero.mp (not_lt.mp h)) g0 hgS
      have := ((hω p u q).1 hpos g hg).2
      linarith
  · left
    have h0 : P {ω | ∃ g ∈ theoremCSublevel Ga Gb w true true q0 ω, g 0 = 0} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hE)
    filter_upwards [hF, hbound] with ω h1 h2 g hg
    have := (h1 true true q0).2 h0 g
    exact this ⟨hg, lt_of_le_of_lt (h2 g hg true true).2 (by exact_mod_cast hq0)⟩

end AhlbergHoffman.A2.PartA
