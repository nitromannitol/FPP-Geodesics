/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.OuterSlopes

/-! # Outer supporting slopes at a differentiability point -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem singleton_clockwise_outer_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    {r : Plane →L[ℝ] ℝ} (hI : supportSet μ p = {r})
    {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ s ∈ D, IsSupporting μ s) (hrD : r ∈ D) (hnD : -r ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∧ s n ∉ supportSet μ p ∧ SlopeCCW r (-r) (s n)) ∧
      (∀ n, SlopeCCW (s n) (s (n + 1)) r) ∧ Tendsto s atTop (𝓝 r)) ∨
    ∃ a : Plane →L[ℝ] ℝ, IsGap D a r ∧ a ∉ supportSet μ p := by
  rcases exists_clockwise_slopes_or_isGap μ hDc hDs hrD hnD with
    ⟨s, hs, hmono, hlim, -, hext⟩ | ⟨a, hgap, -⟩
  · refine Or.inl ⟨fun n => s (n + 1), ?_, fun n => hmono (n + 1), ?_⟩
    · intro n
      refine ⟨hs (n + 1), ?_, hext n⟩
      rw [hI, mem_singleton_iff]
      intro he
      change s (n + 1) = r at he
      have h := hext n
      rw [he] at h
      exact h.not_swap h.rotate.rotate
    · simpa only [Function.comp_def] using hlim.comp (tendsto_add_atTop_nat 1)
  · refine Or.inr ⟨a, hgap, ?_⟩
    rw [hI, mem_singleton_iff]
    exact hgap.2.2.1

theorem singleton_counterclockwise_outer_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    {r : Plane →L[ℝ] ℝ} (hI : supportSet μ p = {r})
    {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ s ∈ D, IsSupporting μ s) (hrD : r ∈ D) (hnD : -r ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∧ s n ∉ supportSet μ p ∧ SlopeCCW (s n) (-r) r) ∧
      (∀ n, SlopeCCW r (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 r)) ∨
    ∃ b : Plane →L[ℝ] ℝ, IsGap D r b ∧ b ∉ supportSet μ p := by
  rcases exists_counterclockwise_slopes_or_isGap μ hDc hDs hrD hnD with
    ⟨s, hs, hmono, hlim, -, hext⟩ | ⟨b, hgap, -⟩
  · refine Or.inl ⟨fun n => s (n + 1), ?_, fun n => hmono (n + 1), ?_⟩
    · intro n
      refine ⟨hs (n + 1), ?_, hext n⟩
      rw [hI, mem_singleton_iff]
      intro he
      change s (n + 1) = r at he
      have h := hext n
      rw [he] at h
      exact h.not_swap h.rotate.rotate
    · simpa only [Function.comp_def] using hlim.comp (tendsto_add_atTop_nat 1)
  · refine Or.inr ⟨b, hgap, ?_⟩
    rw [hI, mem_singleton_iff]
    exact hgap.2.2.1.symm


theorem regular_clockwise_outer_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ r ∈ D, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hcases : (rm = rp ∧ supportSet μ p = {rm}) ∨
      (rm ≠ rp ∧ ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp))
    (hmD : rm ∈ D) (hrD : rp ∈ D) (hnD : -rm ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∧ s n ∉ supportSet μ p ∧ SlopeCCW rm (-rm) (s n)) ∧
      (∀ n, SlopeCCW (s n) (s (n + 1)) rm) ∧ Tendsto s atTop (𝓝 rm)) ∨
    ∃ a : Plane →L[ℝ] ℝ, IsGap D a rm ∧ a ∉ supportSet μ p := by
  rcases hcases with ⟨heq, hI⟩ | ⟨hne, ho⟩
  · exact singleton_clockwise_outer_slopes_or_gap hI hDc hDs hmD hnD
  · rcases exists_clockwise_outer_slopes_or_gap hp hDc hDs hm hr hne ho hmD hrD hnD with
      ⟨s, hs, hmono, hlim⟩ | ⟨a, ha, hnot, -⟩
    · exact Or.inl ⟨s, fun n => ⟨(hs n).1, (hs n).2.1, (hs n).2.2.1⟩, hmono, hlim⟩
    · exact Or.inr ⟨a, ha, hnot⟩

theorem regular_counterclockwise_outer_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ r ∈ D, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hcases : (rm = rp ∧ supportSet μ p = {rm}) ∨
      (rm ≠ rp ∧ ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp))
    (hmD : rm ∈ D) (hrD : rp ∈ D) (hnmD : -rm ∈ D) (hnrD : -rp ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∧ s n ∉ supportSet μ p ∧ SlopeCCW (s n) (-rp) rp ∧
        SlopeCCW rp (s n) (-rm)) ∧
      (∀ n, SlopeCCW rp (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 rp)) ∨
    ∃ b : Plane →L[ℝ] ℝ, IsGap D rp b ∧ b ∉ supportSet μ p ∧
      (rm = rp ∨ b = -rm ∨ SlopeCCW rp b (-rm)) := by
  rcases hcases with ⟨heq, hI⟩ | ⟨hne, ho⟩
  · subst rp
    rcases singleton_counterclockwise_outer_slopes_or_gap hI hDc hDs hmD hnmD with
      ⟨s, hs, hmono, hlim⟩ | ⟨b, hb, hnot⟩
    · exact Or.inl ⟨s, fun n => ⟨(hs n).1, (hs n).2.1, (hs n).2.2,
        (hs n).2.2.rotate.rotate⟩, hmono, hlim⟩
    · exact Or.inr ⟨b, hb, hnot, Or.inl rfl⟩
  · rcases exists_counterclockwise_outer_slopes_or_gap hp hDc hDs hm hr hne ho
      hmD hrD hnmD hnrD with ⟨s, hs, hmono, hlim⟩ | ⟨b, hb, hnot, -, hrel⟩
    · exact Or.inl ⟨s, fun n => ⟨(hs n).1, (hs n).2.1, (hs n).2.2.1,
        (hs n).2.2.2.2⟩, hmono, hlim⟩
    · exact Or.inr ⟨b, hb, hnot, Or.inr hrel⟩

end AhlbergHoffman.A2.PartC.Barrier
