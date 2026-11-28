/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.SlopeLimits
public import AhlbergHoffman.A2.PartC.Barrier.SupportLine

/-! # Supporting normals for the outer barriers at a corner -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem exists_clockwise_outer_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ r ∈ D, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hmD : rm ∈ D) (hrD : rp ∈ D) (hnD : -rm ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∧ s n ∉ supportSet μ p ∧ SlopeCCW rm (-rm) (s n) ∧
        SlopeCCW (s n) rm rp) ∧
      (∀ n, SlopeCCW (s n) (s (n + 1)) rm) ∧ Tendsto s atTop (𝓝 rm)) ∨
    ∃ a : Plane →L[ℝ] ℝ, IsGap D a rm ∧ a ∉ supportSet μ p ∧ SlopeCCW a rm rp := by
  have hmS := extremePoints_subset hm
  have hrS := extremePoints_subset hr
  have hforward : SlopeCCW rm rp (-rm) :=
    (slopeCCW_neg_of_supportInterior_orientation hp hmS hrS hne horient : ArgCCW _ _ _).rotate.rotate
  rcases exists_clockwise_slopes_or_isGap μ hDc hDs hmD hnD with
    ⟨s, hs, hmono, hlim, hside, hext⟩ | ⟨a, hgap, hside⟩
  · refine Or.inl ⟨fun n => s (n + 1), ?_, fun n => hmono (n + 1), ?_⟩
    · intro n
      have ho := hside (n + 1) rp hrD hforward
      exact ⟨hs (n + 1), not_mem_supportSet_of_reverse_order hp hm hr hne horient ho,
        hext n, (ho : ArgCCW _ _ _).rotate⟩
    · simpa only [Function.comp_def] using hlim.comp (tendsto_add_atTop_nat 1)
  · have ho := hside rp hrD hforward
    exact Or.inr ⟨a, hgap, not_mem_supportSet_of_reverse_order hp hm hr hne horient ho,
      (ho : ArgCCW _ _ _).rotate⟩

theorem exists_counterclockwise_outer_slopes_or_gap {μ : PlaneNorm} {p : Plane}
    (hp : μ.1 p = 1) {D : Set (Plane →L[ℝ] ℝ)} (hDc : IsClosed D)
    (hDs : ∀ r ∈ D, IsSupporting μ r) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hr : rp ∈ (supportSet μ p).extremePoints ℝ) (hne : rm ≠ rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hmD : rm ∈ D) (hrD : rp ∈ D) (hnmD : -rm ∈ D) (hnrD : -rp ∈ D) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ D ∧ s n ∉ supportSet μ p ∧ SlopeCCW (s n) (-rp) rp ∧
        SlopeCCW rm rp (s n) ∧ SlopeCCW rp (s n) (-rm)) ∧
      (∀ n, SlopeCCW rp (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 rp)) ∨
    ∃ b : Plane →L[ℝ] ℝ, IsGap D rp b ∧ b ∉ supportSet μ p ∧ SlopeCCW rm rp b ∧
      (b = -rm ∨ SlopeCCW rp b (-rm)) := by
  have hmS := extremePoints_subset hm
  have hrS := extremePoints_subset hr
  have hforward : SlopeCCW (-rp) rm rp :=
    (slopeCCW_neg_right_of_supportInterior_orientation hp hmS hrS hne horient :
      ArgCCW _ _ _).rotate
  have hnegne : -rm ≠ rp := by
    intro he
    have hh := hrS.2
    rw [← he, neg_apply, hmS.2] at hh
    norm_num at hh
  rcases exists_counterclockwise_slopes_or_isGap μ hDc hDs hrD hnrD with
    ⟨s, hs, hmono, hlim, hside, hext⟩ | ⟨b, hgap, hside⟩
  · let t : ℕ → Plane →L[ℝ] ℝ := fun n => s (n + 1)
    have htlim : Tendsto t atTop (𝓝 rp) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have htfar := eventually_slopeCCW_of_counterclockwise_tendsto hrS.1
      (isSupporting_neg hmS.1) (fun n => hDs _ (hs (n + 1))) hext htlim hnegne
    obtain ⟨N, hN⟩ := eventually_atTop.mp htfar
    refine Or.inl ⟨fun n => t (n + N), ?_, ?_, ?_⟩
    · intro n
      have ho := hside (n + N + 1) rm hmD hforward
      exact ⟨hs (n + N + 1), not_mem_supportSet_of_reverse_order hp hm hr hne horient ho,
        hext (n + N), (ho : ArgCCW _ _ _).rotate.rotate, hN (n + N) (by omega)⟩
    · intro n
      simpa only [t, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmono (n + N + 1)
    · exact htlim.comp (tendsto_add_atTop_nat N)
  · have ho := hside rm hmD hforward
    refine Or.inr ⟨b, hgap, not_mem_supportSet_of_reverse_order hp hm hr hne horient ho,
      (ho : ArgCCW _ _ _).rotate.rotate, ?_⟩
    by_cases he : b = -rm
    · exact Or.inl he
    · rcases slopeCCW_or_swap hrS.1 (hDs b hgap.2.1) (isSupporting_neg hmS.1)
          hgap.2.2.1 he hnegne.symm with h | h
      · exact Or.inr h
      · exact False.elim (hgap.2.2.2 (-rm) hnmD h)

end AhlbergHoffman.A2.PartC.Barrier
