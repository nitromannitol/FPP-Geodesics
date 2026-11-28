/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core

/-!
# Absence of forks, helpers 2: canonical data containing a given chart

From canonical data `S₀` and a canonical tree at every supporting functional, canonical data `S`
whose chart family contains a given chart `J`. Adding one chart keeps the chart family countable and
adds the labels of its partitions to `S.Qall`; the canonical trees supply `(Ω_γ, G_γ)` for them.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem exists_data_with_chart {P : Measure Config}
    (h42 : ∃ S : CanonicalData μ D₀, IsCanonicalData P μ D₀ S)
    (h18 : ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ →
      ∃ (Ωρ : Set Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ), IsCanonicalTree P μ ρ Ωρ G)
    (J : Chart μ D₀) :
    ∃ S : CanonicalData μ D₀, IsCanonicalData P μ D₀ S ∧ J ∈ S.C := by
  classical
  obtain ⟨S₀, hS₀⟩ := h42
  let Ωn : (Plane →L[ℝ] ℝ) → Set Config := fun γ =>
    if h : IsSupporting μ γ then (h18 γ h).choose else ∅
  let Gn : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun γ =>
    if h : IsSupporting μ γ then (h18 γ h).choose_spec.choose else fun _ _ _ => 0
  let S : CanonicalData μ D₀ :=
    { S₀ with
      C := insert J S₀.C
      Ωγ := fun γ => if γ ∈ S₀.Qall then S₀.Ωγ γ else Ωn γ
      G := fun γ => if γ ∈ S₀.Qall then S₀.G γ else Gn γ }
  have hsupp : ∀ γ ∈ S.Qall, IsSupporting μ γ := by
    intro γ hγ
    rcases hγ with (hγ | hγ) | hγ
    · exact hS₀.2.1.2.1 γ hγ
    · exact hS₀.1.2.1 γ hγ
    · obtain ⟨J', hJ', hγJ⟩ := mem_iUnion₂.1 hγ
      rcases hγJ with hγJ | hγJ
      · exact J'.isSupporting_of_mem_arc ((S₀.DJ J').all_subset_arc hγJ)
      · exact isSupporting_neg_iff.1 (J'.isSupporting_of_mem_arc ((S₀.DJ J').all_subset_arc hγJ))
  refine ⟨S, ⟨hS₀.1, hS₀.2.1, ⟨hS₀.cover.1.insert J, ?_⟩, hS₀.rayEvent, ?_⟩, Set.mem_insert _ _⟩
  · intro ρ hρ hρD
    obtain ⟨J', hJ', hρJ'⟩ := hS₀.cover.2 ρ hρ hρD
    exact ⟨J', Set.mem_insert_of_mem _ hJ', hρJ'⟩
  · intro γ hγ
    by_cases h0 : γ ∈ S₀.Qall
    · have := hS₀.canonicalTree h0
      simp only [S, ite_eq_left h0]
      exact this
    · have hs := hsupp γ hγ
      simp only [S, ite_eq_right h0, Ωn, Gn, dite_eq_left hs]
      exact (h18 γ hs).choose_spec.choose_spec

end AhlbergHoffman.Bigeo.Part2
