/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Large defects at both gap endpoints

Along a ray strictly between the two canonical rays of a gap, the defects against both Busemann
functions eventually exceed any bound, given the almost sure defect statement for each canonical
family.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

private theorem gapDefect_lastVisit_unique {g : ℕ → ℤ × ℤ} {n k k' : ℕ} (h : IsLastVisit g n k)
    (h' : IsLastVisit g n k') : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd (h.2 k' hk) (not_lt.2 h'.1)
  · exact hk
  · exact absurd (h'.2 k hk) (not_lt.2 h.1)

private theorem gapDefect_ne_left {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h : EndsCCW g₁ g₂ g₃) : g₂ ≠ g₁ := by
  intro he
  subst he
  obtain ⟨n, k₁, k₂, k₃, h1, h2, h3, -, -, -, ha⟩ := h.exists
  obtain rfl := gapDefect_lastVisit_unique h1 h2
  rcases ha with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact lt_irrefl (0 : ℝ) (by linarith)

private theorem gapDefect_ne_right {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h : EndsCCW g₁ g₂ g₃) : g₂ ≠ g₃ := by
  intro he
  subst he
  obtain ⟨n, k₁, k₂, k₃, h1, h2, h3, -, -, -, ha⟩ := h.exists
  obtain rfl := gapDefect_lastVisit_unique h2 h3
  rcases ha with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact lt_irrefl (0 : ℝ) (by linarith)

theorem ae_defect_eventually_large_of_defect (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hdef : ∀ {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, IsCanonicalFamily P G r →
      ∀ᵐ ω ∂P, ∃ B, IsBusemann ω (G ω 0) B ∧ ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, g ≠ G ω v →
        Monotone (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) ∧
          Tendsto (fun j => (passageTime ω v (g j) : ℝ) - B v (g j)) atTop atTop)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ Ba Bb : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (G a ω 0) Ba → IsBusemann ω (G b ω 0) Bb →
      ∀ h ∈ rays ω 0, EndsCCW (G a ω 0) h (G b ω 0) → ∀ M : ℝ, ∀ᶠ j in atTop,
        3 * M < (passageTime ω 0 (h j) : ℝ) - Ba 0 (h j) ∧
        3 * M < (passageTime ω 0 (h j) : ℝ) - Bb 0 (h j) := by
  have hcnt := PartA.countable_isGap P hP
  have : Countable {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) // IsGap (slopeSet P) p.1 p.2} :=
    hcnt.to_subtype
  have hall := (ae_all_iff (μ := P) (ι := {p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) //
      IsGap (slopeSet P) p.1 p.2})).2 (fun p => (hdef (hG p.1.1 p.1.2 p.2).1).and
        (hdef (hG p.1.1 p.1.2 p.2).2))
  filter_upwards [hall] with ω hω a b hab Ba Bb hBa hBb h hh hend M
  obtain ⟨⟨B, hB, hB'⟩, ⟨B2, hB2, hB2'⟩⟩ := hω ⟨(a, b), hab⟩
  obtain rfl := R418.isBusemann_unique hB hBa
  obtain rfl := R418.isBusemann_unique hB2 hBb
  have h1 := (hB' 0 h hh (gapDefect_ne_left hend)).2
  have h2 := (hB2' 0 h hh (gapDefect_ne_right hend)).2
  exact (h1.eventually_gt_atTop (3 * M)).and (h2.eventually_gt_atTop (3 * M))

end AhlbergHoffman.A2.PartD
