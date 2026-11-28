/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.CocycleTightness

/-!
# A weakly convergent subsequence of marked square averages

Each coordinate has a compact set with uniformly small complement. Prokhorov's theorem on the
countable Polish product therefore supplies a weakly convergent subsequence.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The finite-target square averages have a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_averagedFiniteTargetLaw
    {P : Measure Config} [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex) (hG : Measurable G)
    (hcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hP : IsTranslationInvariant P) (N : ℕ → ℕ) :
    ∃ (ν : ProbabilityMeasure WeakState) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => averagedFiniteTargetLaw P G (N (φ n)) (φ n)) atTop (𝓝 ν) := by
  have htight (i : WeakIndex) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ K : Set WeakCoord, IsCompact K ∧ ∀ n,
        (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
          ((weakStateCoordinate i) ⁻¹' Kᶜ) ≤ ε := by
    cases i with
    | inl e =>
        exact averagedFiniteTargetLaw_weightCoordinate_tight hG hcov hP e hε
    | inr q =>
      cases q with
      | inl p =>
        obtain ⟨x, k⟩ := p
        exact averagedFiniteTargetLaw_pathCoordinate_tight hG hcov hP x k hε
      | inr q =>
        cases q with
        | inl x =>
            refine ⟨weakArrowCoordinateSupport, compact_weakArrowCoordinateSupport, ?_⟩
            intro n
            rw [averagedFiniteTargetLaw_arrowCoordinate_tight
              (P := P) (G := G) hG x (N := N) n]
            exact hε.le
        | inr p =>
            obtain ⟨x, y⟩ := p
            exact averagedFiniteTargetLaw_cocycleCoordinate_tight hG hP x y hε
  exact AhlbergHoffman.WeakLimit.exists_subseq_tendsto_pi
    (fun n => averagedFiniteTargetLaw P G (N n) n) htight

end AhlbergHoffman.A2.PartB.Ideal
