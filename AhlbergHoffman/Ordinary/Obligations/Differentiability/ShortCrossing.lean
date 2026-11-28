/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingTrim
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ShortCrossingAuxWide

/-!
# Short crossings are likely

Source: Part I, Section 4 (inf over 1 <= n <= C s of P(E(s,n)) tends to 1).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Short crossings are likely** (Part I, Section 4). For i.i.d. weights and a shape norm, for every `C` the probability of
the narrow crossing event `E(s, n)` tends to one, jointly in `s → ∞` and `1 ≤ n ≤ C s`. -/
theorem exists_forall_measure_compl_crossingEvent_le (P : Measure Config) [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (b : ℝ) (hb : |b| ≤ 1) (C : ℝ) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ s₀ : ℕ, ∀ s n : ℕ, s₀ ≤ s → 1 ≤ n → (n : ℝ) ≤ C * s →
      P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n)ᶜ ≤ δ := by
  obtain ⟨s₀, hs₀⟩ := ShortCrossingAux.measure_compl_crossEvent_le hP hμ hb C hδ
  exact ⟨s₀, fun s n hs hn hnC =>
    (measure_mono (compl_subset_compl.2 (crossEvent_subset_crossingEvent _ _ _ s n))).trans (hs₀ s n hs hn hnC)⟩

end AhlbergHoffman.Ordinary
