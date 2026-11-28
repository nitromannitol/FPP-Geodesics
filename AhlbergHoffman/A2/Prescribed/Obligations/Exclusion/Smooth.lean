/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.Exists
public import AhlbergHoffman.A2.Faces.Obligations.Collection.Interleave
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SmoothZeroArea
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CollectionAncestry
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SingleEndFamily
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SmoothAux

/-!
# Theorem `thm:exclusion`, smooth case
Part III, Theorem 4.1 and Section 4.2 (thm:exclusion, smooth case; subsec:finite).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Theorem `thm:exclusion`, smooth case** (Part III, Theorem 4.1, proof Part III, Section 4.2).
Let `U` be a nonempty compact set of smooth directions with one common supporting form `r`. Then there is a
covariant coalescing family of slope `r` such that, almost surely, at every root `x` the set `D_x(U)` of
subsequential prefix limits of the geodesics from `x` to terminals `z → U` is exactly `{G ω x}`, and the family
has finite ancestor sets. -/
theorem exclusion_smooth (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (U : Set Plane) (hUc : IsCompact U) (hUne : U.Nonempty)
    (r : Plane →L[ℝ] ℝ)
    (hU : ∀ u ∈ U, IsSmoothDirection μ u ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {r}) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r ∧
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, prefixLimitSet ω x U = {G ω x}) ∧
        ∀ y : ℤ × ℤ, (ancestors (G ω) y).Finite := by
  have hU1 : ∀ u ∈ U, ‖u‖ = 1 := fun u hu => (hU u hu).1.1
  -- the reflected set `-U`
  have hU'c : IsCompact ((fun u : Plane => -u) '' U) := hUc.image continuous_neg
  have hU'ne : ((fun u : Plane => -u) '' U).Nonempty := hUne.image _
  have hU'1 : ∀ u ∈ (fun u : Plane => -u) '' U, ‖u‖ = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    simpa using hU1 u hu
  -- the form `r` is a nonzero supporting form
  obtain ⟨u₀, hu₀⟩ := hUne
  have hr0 : r ≠ 0 := by
    have hmem : r ∈ supportSet μ ((μ.1 u₀)⁻¹ • u₀) := by rw [(hU u₀ hu₀).2]; exact rfl
    intro h0
    have h1 := hmem.2
    rw [h0] at h1
    simp at h1
  have hr : IsSupporting μ r := by
    have hmem : r ∈ supportSet μ ((μ.1 u₀)⁻¹ • u₀) := by rw [(hU u₀ hu₀).2]; exact rfl
    exact hmem.1
  -- the collections for `U` and `-U`, interleaved
  obtain ⟨H₁, B₁, hHB₁, hev₁⟩ := exists_endCollection P hP U hUc ⟨u₀, hu₀⟩ hU1
  obtain ⟨H₂, B₂, hHB₂, hev₂⟩ := exists_endCollection P hP _ hU'c hU'ne hU'1
  obtain ⟨H, B, hHB, hHe, hHo⟩ : ∃ (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
      (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ), IsEndCollection P H B ∧
      (∀ i, i % 2 = 0 → H i = H₁ (i / 2)) ∧ (∀ i, i % 2 = 1 → H i = H₂ (i / 2)) := by
    refine ⟨_, _, Faces.isEndCollection_interleave P H₁ H₂ B₁ B₂ hHB₁ hHB₂, ?_, ?_⟩
    · intro i hi
      simp [hi]
    · intro i hi
      simp [hi]
  have happrox : ∀ᵐ ω ∂P, ∀ i : ℕ,
      (i % 2 = 0 → ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter U) ∧
        ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l) ∧
      (i % 2 = 1 → ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter ((fun u => -u) '' U)) ∧
        ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l) := by
    filter_upwards [hev₁, hev₂] with ω h1 h2 i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rw [hHe i hi]
      exact h1.1 (i / 2)
    · rw [hHo i hi]
      exact h2.1 (i / 2)
  obtain ⟨hlin, hzero⟩ := ae_faceSup_eq_zero_of_smooth P hP μ hμ U hUc ⟨u₀, hu₀⟩ r hU H B hHB happrox
  have hrep := hHB.2.2.1
  -- at most four pairwise non-coalescing members
  have hm : ∀ᵐ ω ∂P, ∀ s : Finset ℕ,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Coalesce (H i ω 0) (H j ω 0)) → s.card ≤ 4 := by
    filter_upwards [ae_isShapeConfig P hP hμ, hrep, hlin, hzero] with ω hshape hrepω hlinω hzeroω s hs
    exact smooth_card_le_four (fun i j => ¬ Coalesce (H i ω 0) (H j ω 0))
      (fun i j k hij hjk h1 h2 h3 => smooth_false_of_three_same_parity μ ω hshape (fun i => H i ω)
        (fun i => B i ω) (fun i => (hrepω i).1) (fun i => (hrepω i).2) hzeroω r hr hlinω i j k hij hjk
        h1 h2 h3) s hs
  have hfin := ae_finite_ancestors_of_endCollection P hP H B hHB 4 hm
  -- all even members coalesce
  have hco : ∀ᵐ ω ∂P, ∀ i j : ℕ, Coalesce (H₁ i ω 0) (H₁ j ω 0) := by
    filter_upwards [ae_isShapeConfig P hP hμ, hrep, hlin, hzero, hfin] with ω hshape hrepω hlinω
      hzeroω hfinω i j
    have h := smooth_coalesce_of_parity_eq μ ω hshape (fun i => H i ω) (fun i => B i ω)
      (fun i => (hrepω i).1) (fun i => (hrepω i).2) hzeroω r hr0 hlinω hfinω (2 * i) (2 * j)
      (by omega)
    have hi : H (2 * i) = H₁ i := by
      rw [hHe (2 * i) (by omega)]
      congr 1
      omega
    have hj : H (2 * j) = H₁ j := by
      rw [hHe (2 * j) (by omega)]
      congr 1
      omega
    simpa only [hi, hj] using h
  obtain ⟨hcoal, hsingle⟩ := isCoalescingFamily_of_endCollection_coalesce P hP H₁ B₁ hHB₁ hco
  have hH0 : H 0 = H₁ 0 := hHe 0 rfl
  refine ⟨H₁ 0, ⟨hcoal, ?_⟩, ?_⟩
  · filter_upwards [hlin] with ω h
    have h0 := (h 0).1 rfl
    rwa [hH0] at h0
  · filter_upwards [hsingle, hev₁, hfin] with ω hsingleω hevω hfinω
    refine ⟨fun x => ?_, fun y => ?_⟩
    · ext g
      rw [Set.mem_singleton_iff]
      constructor
      · intro hg
        funext l
        obtain ⟨i, hi⟩ := hevω.2 x g hg l
        rw [← hi l le_rfl, hsingleω i x]
      · rintro rfl
        obtain ⟨z, hz, hzp⟩ := hevω.1 0
        intro m
        exact hz.frequently (hzp x m).frequently
    · have h := hfinω 0 y
      rwa [hH0] at h

end AhlbergHoffman.A2.Prescribed
