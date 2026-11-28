/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CollectionCofinal
public import AhlbergHoffman.A2.Faces.Obligations.Collection.Strip
public import AhlbergHoffman.A2.Faces.Obligations.Area.ZeroArea
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SmoothZeroAreaAux

/-!
# Zero face area for the collections of a smooth compact set
Part III, Section 4.2 (subsec:finite: spatial linearity of every end in H(U) from eq:cofinal-bounds; test H(U) union H(-U) on a vector parallel to ker r; the forms r, -r agree there, so eq:strip holds and all triples have zero area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Zero face area for the collections of a smooth compact set** (Part III, Section 4.2). Let `U` be
a nonempty compact set of smooth directions with the common supporting form `r`, and let `(H, B)` be a measurably
enumerated covariant collection of represented ends in which every even member is the joint prefix limit of geodesics to
terminals tending to `U`, and every odd member to terminals tending to `-U`. Then almost surely the Busemann function of
every even member is linear to `r` and of every odd member linear to `-r`, and the face supremum vanishes on every unit
face. -/
theorem ae_faceSup_eq_zero_of_smooth (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (U : Set Plane) (hUc : IsCompact U)
    (hUne : U.Nonempty) (r : Plane →L[ℝ] ℝ)
    (hU : ∀ u ∈ U, IsSmoothDirection μ u ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {r})
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B)
    (happrox : ∀ᵐ ω ∂P, ∀ i : ℕ,
      (i % 2 = 0 → ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter U) ∧
        ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l) ∧
      (i % 2 = 1 → ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter ((fun u => -u) '' U)) ∧
        ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
          m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l)) :
    (∀ᵐ ω ∂P, ∀ i : ℕ, (i % 2 = 0 → BusemannLinearTo ω (H i ω 0) r) ∧
      (i % 2 = 1 → BusemannLinearTo ω (H i ω 0) (-r))) ∧
    ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ, faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c) = 0 := by
  have hU1 : ∀ u ∈ U, ‖u‖ = 1 := fun u hu => (hU u hu).1.1
  have hsupp : ∀ u ∈ U, supportSet μ ((μ.1 u)⁻¹ • u) = {r} := fun u hu => (hU u hu).2
  set V : Set Plane := (fun u => -u) '' U with hV
  have hVc : IsCompact V := hUc.image continuous_neg
  have hVne : V.Nonempty := hUne.image _
  have hV1 : ∀ u ∈ V, ‖u‖ = 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [norm_neg]
    exact hU1 u hu
  have hVsupp : ∀ u ∈ V, supportSet μ ((μ.1 u)⁻¹ • u) = {-r} := by
    rintro _ ⟨u, hu, rfl⟩
    exact smoothZeroAux_supportSet_neg_dir (hsupp u hu)
  have hWc : IsCompact (U ∪ V) := hUc.union hVc
  have hWne : (U ∪ V).Nonempty := hUne.mono Set.subset_union_left
  have hW1 : ∀ u ∈ U ∪ V, ‖u‖ = 1 := fun u hu => hu.elim (hU1 u) (hV1 u)
  have hcofU := ae_collection_cofinal_bounds P hP μ hμ U hUc hUne hU1 H B hHB
  have hcofV := ae_collection_cofinal_bounds P hP μ hμ V hVc hVne hV1 H B hHB
  have hcofW := ae_collection_cofinal_bounds P hP μ hμ (U ∪ V) hWc hWne hW1 H B hHB
  have hx0 : ∀ (R : ℕ → ℝ), ∃ C : ℝ, ∀ n, ‖toPlane ((fun _ : ℕ => (0 : ℤ × ℤ)) n)‖ ≤ C * R n :=
    fun R => ⟨0, fun n => by simp [terminalAux_toPlane_zero]⟩
  have hy0 : ∀ (R : ℕ → ℝ) (y : ℕ → ℤ × ℤ) (v : Plane),
      Tendsto (fun n => (R n)⁻¹ • toPlane (y n)) atTop (𝓝 v) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane ((fun _ : ℕ => (0 : ℤ × ℤ)) n))) atTop
        (𝓝 v) := fun R y v hv => by simpa [terminalAux_toPlane_zero] using hv
  refine ⟨?_, ?_⟩
  · filter_upwards [hcofU, hcofV, happrox, hHB.2.2.1] with ω hU' hV' hap hrep
    intro i
    constructor
    · intro hi
      refine ⟨B i ω, (hrep i).2, smoothZeroAux_tendsto_of_cofinal _ r ?_⟩
      intro v R y hR hv ε hε
      have h := hU' v R (fun _ => 0) y (fun _ => i) (fun _ => (hap i).1 hi) hR (hx0 R)
        (hy0 R y v hv) ε hε
      filter_upwards [h] with n hn
      obtain ⟨⟨u₁, hu₁, r₁, hr₁, h₁⟩, u₂, hu₂, r₂, hr₂, h₂⟩ := hn
      rw [hsupp u₁ hu₁, Set.mem_singleton_iff] at hr₁
      rw [hsupp u₂ hu₂, Set.mem_singleton_iff] at hr₂
      subst hr₁ hr₂
      rw [abs_le]
      constructor <;> linarith
    · intro hi
      refine ⟨B i ω, (hrep i).2, smoothZeroAux_tendsto_of_cofinal _ (-r) ?_⟩
      intro v R y hR hv ε hε
      have h := hV' v R (fun _ => 0) y (fun _ => i) (fun _ => (hap i).2 hi) hR (hx0 R)
        (hy0 R y v hv) ε hε
      filter_upwards [h] with n hn
      obtain ⟨⟨u₁, hu₁, r₁, hr₁, h₁⟩, u₂, hu₂, r₂, hr₂, h₂⟩ := hn
      rw [hVsupp u₁ hu₁, Set.mem_singleton_iff] at hr₁
      rw [hVsupp u₂ hu₂, Set.mem_singleton_iff] at hr₂
      subst hr₁ hr₂
      rw [abs_le]
      constructor <;> linarith
  · obtain ⟨u₀, hu₀⟩ := hUne
    have hr0 : r ≠ 0 := smoothZeroAux_ne_zero (p := (μ.1 u₀)⁻¹ • u₀) (by
      rw [hsupp u₀ hu₀]; exact Set.mem_singleton r)
    obtain ⟨a, ha, β, hβ, hrv⟩ := smoothZeroAux_exists_axis r hr0
    have hWsupp : ∀ u ∈ U ∪ V, ∀ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), ρ (toPlane a +
        β • toPlane (rotZ a)) = 0 := by
      intro u hu ρ hρ
      rcases hu with hu | hu
      · rw [hsupp u hu, Set.mem_singleton_iff] at hρ
        rw [hρ]; exact hrv
      · rw [hVsupp u hu, Set.mem_singleton_iff] at hρ
        rw [hρ, neg_apply, hrv, neg_zero]
    have hstrip := Faces.ae_strip_of_uniform_linear P B a ha β hβ 0 (by
      filter_upwards [hcofW, happrox] with ω hW hap
      intro R x y i l hl hR hx hy
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hmem : ∀ n, ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter (U ∪ V)) ∧
          ∀ (x' : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x' (z k), IsGeodesic ω p ∧
            m < p.length ∧ ∀ l ≤ m, p.getVert l = H (i n) ω x' l := by
        intro n
        rcases Nat.mod_two_eq_zero_or_one (i n) with h | h
        · obtain ⟨z, hz, hz2⟩ := (hap (i n)).1 h
          exact ⟨z, hz.mono_right (smoothZeroAux_terminalFilter_mono Set.subset_union_left
            ⟨u₀, hu₀⟩), hz2⟩
        · obtain ⟨z, hz, hz2⟩ := (hap (i n)).2 h
          exact ⟨z, hz.mono_right (smoothZeroAux_terminalFilter_mono Set.subset_union_right
            hVne), hz2⟩
      have h := hW _ R x y i hmem hR hx hy (ε / 2) (by positivity)
      filter_upwards [h] with n hn
      obtain ⟨⟨u₁, hu₁, r₁, hr₁, h₁⟩, u₂, hu₂, r₂, hr₂, h₂⟩ := hn
      have e₁ := hWsupp u₁ hu₁ r₁ hr₁
      have e₂ := hWsupp u₂ hu₂ r₂ hr₂
      have e₃ : r₁ (l • (toPlane a + β • toPlane (rotZ a))) = 0 := by rw [map_smul, e₁, smul_zero]
      have e₄ : r₂ (l • (toPlane a + β • toPlane (rotZ a))) = 0 := by rw [map_smul, e₂, smul_zero]
      rw [Real.dist_eq, mul_zero, sub_zero, abs_lt]
      constructor <;> linarith)
    exact Faces.faceSup_eq_zero_of_strip P hP H B hHB a ha β hβ hstrip

end AhlbergHoffman.A2.Prescribed
