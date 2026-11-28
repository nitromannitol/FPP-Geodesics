/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.LocalUniquenessAuxOrder
public import AhlbergHoffman.A2.PartA.LocalUniquenessAuxPrefixes

/-!
# Deterministic barriers for uniqueness at a fixed retained label

On each side the skeleton either accumulates at the label or has an adjacent gap.
Prefix convergence handles accumulation; retention handles the gap.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- A clockwise approximating sequence, or the gap immediately clockwise of `r`. -/
theorem exists_left_sequence_or_gap {μ : PlaneNorm} {D Q : Set (Plane →L[ℝ] ℝ)}
    (hD : IsCompact D) (hsupp : ∀ a ∈ D, IsSupporting μ a)
    (hQ : IsLabelSkeleton D Q) {q r : Plane →L[ℝ] ℝ}
    (hq : q ∈ Q) (hr : r ∈ D) (hqr : q ≠ r) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ, (∀ n, s n ∈ Q ∧ SlopeCCW q (s n) r) ∧
      (∀ n, SlopeCCW (s n) (s (n + 1)) r) ∧ Tendsto s atTop (𝓝 r)) ∨
    ∃ a, IsGap D a r ∧ (a = q ∨ SlopeCCW q a r) := by
  rcases exists_sequence_or_empty_arc SlopeCCW (fun h => h.rotate)
      (fun h₁ h₂ => slopeCCW_trans h₁ h₂)
      (fun a _ h => (slopeCCW_pairwise_ne h).2.2 rfl) isOpen_slopeCCW
      hD hQ.1 hQ.2.2.1
      (fun a ha b hb c hc => slopeCCW_or_slopeCCW_of_supporting
        (hsupp a ha) (hsupp b hb) (hsupp c hc)) hq hr hqr with hs | ⟨a, ha, har, hqa, hempty⟩
  · exact Or.inl hs
  · exact Or.inr ⟨a, ⟨ha, hr, har, hempty⟩, hqa⟩

/-- A counterclockwise approximating sequence, or the gap immediately after `r`. -/
theorem exists_right_sequence_or_gap {μ : PlaneNorm} {D Q : Set (Plane →L[ℝ] ℝ)}
    (hD : IsCompact D) (hsupp : ∀ a ∈ D, IsSupporting μ a)
    (hQ : IsLabelSkeleton D Q) {q r : Plane →L[ℝ] ℝ}
    (hq : q ∈ Q) (hr : r ∈ D) (hqr : q ≠ r) :
    (∃ s : ℕ → Plane →L[ℝ] ℝ, (∀ n, s n ∈ Q ∧ SlopeCCW r (s n) q) ∧
      (∀ n, SlopeCCW r (s (n + 1)) (s n)) ∧ Tendsto s atTop (𝓝 r)) ∨
    ∃ b, IsGap D r b ∧ (b = q ∨ SlopeCCW r b q) := by
  have htotal : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → a ≠ c →
      SlopeCCW c b a ∨ SlopeCCW b c a := by
    intro a ha b hb c hc hab hbc hac
    rcases slopeCCW_or_slopeCCW_of_supporting (hsupp a ha) (hsupp b hb)
        (hsupp c hc) hab hbc hac with ho | ho
    · exact Or.inr ho.rotate
    · exact Or.inl ho.rotate
  rcases exists_sequence_or_empty_arc (fun a b c => SlopeCCW c b a)
      (fun h => h.rotate.rotate)
      (fun h₁ h₂ => (slopeCCW_trans h₂.rotate.rotate h₁.rotate.rotate).rotate)
      (fun a _ h => (slopeCCW_pairwise_ne h).2.2 rfl)
      (fun a b => isOpen_slopeCCW b a) hD hQ.1 hQ.2.2.1 htotal hq hr hqr
      with hs | ⟨b, hb, hbr, hrb, hempty⟩
  · exact Or.inl hs
  · exact Or.inr ⟨b, ⟨hr, hb, hbr.symm, hempty⟩, hrb⟩

/-- Converging clockwise barriers exclude a ray strictly before the limit. -/
theorem not_endsCCW_of_left_sequence {ω : Config} (hω : IsMetricConfig ω)
    {D Q : Set (Plane →L[ℝ] ℝ)}
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {q r : Plane →L[ℝ] ℝ} {H g : ℕ → ℤ × ℤ} {s : ℕ → Plane →L[ℝ] ℝ}
    (hg : g ∈ rays ω (g 0)) (hq : G q ω (g 0) ∈ rays ω (g 0))
    (hH : H ∈ rays ω (g 0)) (hs : ∀ n, s n ∈ Q ∧ SlopeCCW q (s n) r)
    (hqs : q ∈ Q) (hrays : ∀ n, G (s n) ω (g 0) ∈ rays ω (g 0))
    (hlim : Tendsto (fun n => G (s n) ω (g 0)) atTop (𝓝 H))
    (hlabel : IsLabel D Q G ω g r) : ¬ EndsCCW (G q ω (g 0)) g H := by
  intro ho
  have he := eventually_endsCCW_of_tendsto hω hq hg hH hrays hlim ho
  obtain ⟨n, hn⟩ := he.exists
  have hc := hlabel.2 (s n) (hs n).1 q hqs (hs n).2.rotate
  exact hn.not_swap hc.rotate.rotate

/-- Converging counterclockwise barriers exclude a ray strictly after the limit. -/
theorem not_endsCCW_of_right_sequence {ω : Config} (hω : IsMetricConfig ω)
    {D Q : Set (Plane →L[ℝ] ℝ)}
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {q r : Plane →L[ℝ] ℝ} {H g : ℕ → ℤ × ℤ} {s : ℕ → Plane →L[ℝ] ℝ}
    (hg : g ∈ rays ω (g 0)) (hq : G q ω (g 0) ∈ rays ω (g 0))
    (hH : H ∈ rays ω (g 0)) (hs : ∀ n, s n ∈ Q ∧ SlopeCCW r (s n) q)
    (hqs : q ∈ Q) (hrays : ∀ n, G (s n) ω (g 0) ∈ rays ω (g 0))
    (hlim : Tendsto (fun n => G (s n) ω (g 0)) atTop (𝓝 H))
    (hlabel : IsLabel D Q G ω g r) : ¬ EndsCCW (G q ω (g 0)) H g := by
  intro ho
  have he := eventually_endsCCW_of_tendsto hω hg hq hH hrays hlim ho.rotate.rotate
  obtain ⟨n, hn⟩ := he.exists
  have hc := hlabel.2 q hqs (s n) (hs n).1 (hs n).2.rotate.rotate
  exact hn.not_swap hc.rotate

/-- The removed clockwise interval excludes a ray strictly before its retained endpoint. -/
theorem not_endsCCW_of_left_gap {D Q : Set (Plane →L[ℝ] ℝ)}
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {g : ℕ → ℤ × ℤ} {q r a : Plane →L[ℝ] ℝ}
    (hQ : IsLabelSkeleton D Q) (hq : q ∈ Q) (hgap : IsGap D a r)
    (hqa : a = q ∨ SlopeCCW q a r) (hret : IsRetained D G ω g)
    (hlabel : IsLabel D Q G ω g r) : ¬ EndsCCW (G q ω (g 0)) g (G r ω (g 0)) := by
  intro ho
  apply hret a r hgap
  rcases hqa with rfl | hqa
  · exact ho
  · have hc := hlabel.2 a (hQ.2.2.2.1 a r hgap).1 q hq hqa.rotate
    exact (endsCCW_trans ho.rotate hc.rotate).rotate.rotate

/-- The removed counterclockwise interval excludes a ray after its retained endpoint. -/
theorem not_endsCCW_of_right_gap {D Q : Set (Plane →L[ℝ] ℝ)}
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {g : ℕ → ℤ × ℤ} {q r b : Plane →L[ℝ] ℝ}
    (hQ : IsLabelSkeleton D Q) (hq : q ∈ Q) (hgap : IsGap D r b)
    (hrb : b = q ∨ SlopeCCW r b q) (hret : IsRetained D G ω g)
    (hlabel : IsLabel D Q G ω g r) : ¬ EndsCCW (G q ω (g 0)) (G r ω (g 0)) g := by
  intro ho
  apply hret r b hgap
  rcases hrb with rfl | hrb
  · exact ho.rotate
  · have hc := hlabel.2 q hq b (hQ.2.2.2.1 r b hgap).2 hrb.rotate.rotate
    exact (endsCCW_trans hc.rotate ho.rotate.rotate).rotate.rotate

end AhlbergHoffman.A2.PartA
