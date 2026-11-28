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
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CornerEndpoints
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.EndpointLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.Exists
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.FamiliesCollection
public import AhlbergHoffman.A2.Faces.Obligations.Collection.Interleave
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CornerZeroArea
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CornerAux

/-!
# Theorem `thm:exclusion`, corner case
Part III, Theorem 4.1 and Section 4.3 (thm:exclusion, corner case; subsec:means).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Theorem `thm:exclusion`, corner case** (Part III, Theorem 4.1, proof Part III, Section 4.3).
For a corner direction `u`, the supporting segment `I_{u/μ(u)}` has exactly two endpoints `r₁ ≠ r₂`; there are
covariant coalescing families of slopes `r₁` and `r₂` such that, almost surely, at every root `x`,
`D_x({u}) = {G₁ ω x, G₂ ω x}`, and both families have finite ancestor sets. -/
theorem exclusion_corner (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : IsCornerDirection μ u) :
    ∃ (r₁ r₂ : Plane →L[ℝ] ℝ) (G₁ G₂ : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      r₁ ≠ r₂ ∧ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ = {r₁, r₂} ∧
      IsCanonicalFamily P G₁ r₁ ∧ IsCanonicalFamily P G₂ r₂ ∧
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, prefixLimitSet ω x {u} = {G₁ ω x, G₂ ω x}) ∧
        (∀ y : ℤ × ℤ, (ancestors (G₁ ω) y).Finite) ∧ ∀ y : ℤ × ℤ, (ancestors (G₂ ω) y).Finite := by
  obtain ⟨r₁, r₂, hne, hext⟩ := exists_two_extremePoints_supportSet μ _ hu.2.1 hu.2.2
  have hr₁ : r₁ ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ := by rw [hext]; simp
  have hr₂ : r₂ ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ := by rw [hext]; simp
  obtain ⟨G₁, ζ₁, hG₁, hζ₁, hev₁⟩ := exists_endpoint_limit_family P hP μ hμ u hu r₁ hr₁
  obtain ⟨G₂, ζ₂, hG₂, hζ₂, hev₂⟩ := exists_endpoint_limit_family P hP μ hμ u hu r₂ hr₂
  obtain ⟨H₀, B₀, hcol₀, hev₀⟩ := exists_endCollection P hP {u} isCompact_singleton
    (singleton_nonempty u) (by simpa using hu.1)
  obtain ⟨BK, hcolK⟩ := exists_endCollection_of_coalescingFamilies P hP G₁ G₂ hG₁.1 hG₂.1
  obtain ⟨H, B, hcol, hspec, ⟨a, ha⟩, ⟨b, hb⟩, hidx⟩ : ∃ (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
      (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ), IsEndCollection P H B ∧
      (∀ i, (∃ j, H i = H₀ j) ∨ H i = G₁ ∨ H i = G₂) ∧ (∃ a, H a = G₁) ∧ (∃ b, H b = G₂) ∧
        ∀ j, ∃ c, H c = H₀ j := by
    refine ⟨_, _, Faces.isEndCollection_interleave P H₀ _ B₀ BK hcol₀ hcolK, ?_, ⟨1, ?_⟩, ⟨3, ?_⟩,
      fun j => ⟨2 * j, ?_⟩⟩
    · intro i
      by_cases hi : i % 2 = 0
      · exact Or.inl ⟨i / 2, by simp [hi]⟩
      · by_cases hi' : (i / 2) % 2 = 0 <;> simp [hi, hi']
    · simp
    · simp
    · simp
  have hmem : ∀ᵐ ω ∂P, ∀ i : ℕ,
      (∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter {u}) ∧
        ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l) ∨
      H i ω = G₁ ω ∨ H i ω = G₂ ω := by
    filter_upwards [hev₀.mono fun ω h => h.1] with ω h0 i
    rcases hspec i with ⟨j, hj⟩ | hj | hj
    · rw [hj]; exact Or.inl (h0 j)
    · exact Or.inr (Or.inl (congrFun hj ω))
    · exact Or.inr (Or.inr (congrFun hj ω))
  have hzero := ae_faceSup_eq_zero_of_corner P hP μ hμ u hu H B hcol G₁ G₂
    (hG₁.2.mono fun ω h => ⟨r₁, extremePoints_subset hr₁, h⟩)
    (hG₂.2.mono fun ω h => ⟨r₂, extremePoints_subset hr₂, h⟩) hmem
  refine ⟨r₁, r₂, G₁, G₂, hne, hext, hG₁, hG₂, ?_⟩
  filter_upwards [ae_isShapeConfig P hP hμ, hcol.2.2.1, hzero, hev₀, PartA.ae_finite_ancestors P hP hG₁.1,
    PartA.ae_finite_ancestors P hP hG₂.1, hG₁.1.2.1, hG₁.1.2.2.2, hG₂.1.2.1, hG₂.1.2.2.2, hG₁.2,
    hG₂.2, hev₁, hev₂] with ω hshape hrep hz h0 hfin₁ hfin₂ hray₁ hcoal₁ hray₂ hcoal₂ hlin₁ hlin₂ hl₁ hl₂
  refine ⟨fun x => ?_, hfin₁, hfin₂⟩
  have hnc : ¬ Coalesce (G₁ ω 0) (G₂ ω 0) := cornerAux_not_coalesce_of_slope_ne hne hlin₁ hlin₂
  have hmemb : ∀ j (y : ℤ × ℤ), H₀ j ω y = G₁ ω y ∨ H₀ j ω y = G₂ ω y := by
    intro j y
    obtain ⟨c, hc⟩ := hidx j
    have hrepc : IsRepresentedEnd ω (H₀ j ω) := by simpa [hc] using (hrep c).1
    have key := cornerAux_coalesce_or_of_zeroArea hshape (fun i => H i ω) (fun i => B i ω)
      (fun i => (hrep i).1) (fun i => (hrep i).2) (fun c => hz c) a b c
      (by simpa [ha, hb] using hnc) (by simpa [ha] using hfin₁)
    simp only [hc, ha, hb] at key
    rcases key with k | k
    · exact Or.inl (cornerAux_eq_of_coalesce_zero hshape.1 hrepc hray₁ hcoal₁ k y)
    · exact Or.inr (cornerAux_eq_of_coalesce_zero hshape.1 hrepc hray₂ hcoal₂ k y)
  ext g
  constructor
  · intro hg
    have hg' := fun m => (h0.2 x g hg m)
    rcases cornerAux_eq_or_of_prefix (a := G₁ ω x) (b := G₂ ω x) (g := g) (fun m => by
      obtain ⟨j, hj⟩ := hg' m
      rcases hmemb j x with e | e
      · exact Or.inl fun l hl => by rw [← e]; exact hj l hl
      · exact Or.inr fun l hl => by rw [← e]; exact hj l hl) with e | e
    · simp [e]
    · simp [e]
  · rintro (rfl | rfl)
    · exact cornerAux_mem_prefixLimitSet hζ₁ (hl₁ x)
    · exact cornerAux_mem_prefixLimitSet hζ₂ (hl₂ x)

end AhlbergHoffman.A2.Prescribed
