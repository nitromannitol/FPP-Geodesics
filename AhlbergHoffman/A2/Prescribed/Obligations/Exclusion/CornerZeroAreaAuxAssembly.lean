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
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.CornerZeroAreaAux

/-!
# Zero face area at a corner, for finitely many Busemann functions of the second kind

Assembly of `ae_faceSup_eq_zero_of_corner` (Part III, Section 4.3) from the helpers of
`CornerZeroAreaAux`, under the additional almost-sure hypothesis that the members not of the first kind carry only
finitely many distinct Busemann functions (`cornerZeroAreaAux_ae_faceSup_eq_zero_of_finite_nonfirst_kind`; the variant
`cornerZeroAreaAux_ae_faceSup_eq_zero_of_finite_second_kind` is stated with all members that have a linear asymptote,
first-kind ones included). The statement of `ae_faceSup_eq_zero_of_corner` supplies it, since those members are `G₁` or `G₂`
(Part III, Sections 4.2 and 4.3).

The uniform linear asymptote required by `ae_strip_of_uniform_linear` along a different member at each scale
follows for first-kind members from `ae_collection_cofinal_bounds` for `U = {u}`, and for each of finitely many
other Busemann functions from its own linear asymptote at `0`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The first kind of member at a corner `u`: the joint prefix limit at all sites of geodesics to terminals tending
to `{u}`. -/
@[expose] def CornerZeroAreaAuxFirstKind (ω : Config) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (u : Plane)
    (i : ℕ) : Prop :=
  ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter {u}) ∧
    ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
      m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l

/-- **Zero face area at a corner, with finitely many Busemann functions among the members that are not of the
first kind.** The statement of `ae_faceSup_eq_zero_of_corner`, with `hmem` in the form "first kind or linear to a
supporting form", and the extra hypothesis `hfin`: almost surely only finitely many distinct Busemann functions occur among the members that are not of the
first kind (each of which is linear to a supporting form in `I_{u / μ u}`, by `hmem`). -/
theorem cornerZeroAreaAux_ae_faceSup_eq_zero_of_finite_nonfirst_kind (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane)
    (hu : IsCornerDirection μ u) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B)
    (hmem : ∀ᵐ ω ∂P, ∀ i : ℕ, CornerZeroAreaAuxFirstKind ω H u i ∨
      ∃ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), BusemannLinearTo ω (H i ω 0) ρ)
    (hfin : ∀ᵐ ω ∂P, {b : ℤ × ℤ → ℤ × ℤ → ℝ | ∃ i : ℕ,
      ¬ CornerZeroAreaAuxFirstKind ω H u i ∧ b = B i ω}.Finite) :
    ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ, faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c) = 0 := by
  classical
  obtain ⟨a, ha, β, hβ, c, hc, hV⟩ := cornerZeroAreaAux_exists_axis u hu.1
  set V : Plane := toPlane a + β • toPlane (rotZ a) with hVdef
  set κ : ℝ := μ.1 V with hκ
  have hρV : ∀ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), ρ V = κ := by
    intro ρ hρ
    rw [hV, cornerZeroAreaAux_apply_support hu hρ hc, hκ, hV]
  have hU1 : ∀ u' ∈ ({u} : Set Plane), ‖u'‖ = 1 := fun u' hu' => by
    rw [Set.mem_singleton_iff.1 hu']
    exact hu.1
  have hcof := ae_collection_cofinal_bounds P hP μ hμ {u} isCompact_singleton (singleton_nonempty u) hU1
    H B hHB
  have hstrip := Faces.ae_strip_of_uniform_linear P B a ha β hβ κ (by
    filter_upwards [hcof, hmem, hHB.2.2.1, hfin] with ω hc' hm hrep hfinω
    intro R x y i l hl hR hC hv
    obtain ⟨C, hC⟩ := hC
    -- label: `none` for a first-kind member, the Busemann function otherwise
    let lab : ℕ → Option (ℤ × ℤ → ℤ × ℤ → ℝ) := fun n =>
      if CornerZeroAreaAuxFirstKind ω H u (i n) then none else some (B (i n) ω)
    have hlabfin : (Set.range lab).Finite := by
      refine ((hfinω.image some).insert none).subset ?_
      rintro _ ⟨n, rfl⟩
      by_cases hn : CornerZeroAreaAuxFirstKind ω H u (i n)
      · simp [lab, hn]
      · simp only [lab, hn, ite_false]
        exact Or.inr ⟨B (i n) ω, ⟨i n, hn, rfl⟩, rfl⟩
    refine cornerZeroAreaAux_tendsto_of_finite_labels lab hlabfin ?_
    intro φ hφ hlab
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hRφ : Tendsto (R ∘ φ) atTop atTop := hR.comp hφt
    have hvφ : Tendsto (fun k => ((R ∘ φ) k)⁻¹ • (toPlane ((y ∘ φ) k) - toPlane ((x ∘ φ) k))) atTop
        (𝓝 (l • V)) := hv.comp hφt
    by_cases h0 : CornerZeroAreaAuxFirstKind ω H u (i (φ 0))
    · -- every member along `φ` is of the first kind
      have hall : ∀ k, CornerZeroAreaAuxFirstKind ω H u (i (φ k)) := by
        intro k
        by_contra hk
        have h1 := hlab k
        simp only [lab, hk, h0, ite_false, ite_true] at h1
        exact Option.some_ne_none _ h1
      have hz : ∀ k, ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter {u}) ∧
          ∀ (x' : ℤ × ℤ) (m : ℕ), ∀ᶠ k' in atTop, ∃ p : grid.Walk x' (z k'), IsGeodesic ω p ∧
            m < p.length ∧ ∀ l ≤ m, p.getVert l = H ((i ∘ φ) k) ω x' l := hall
      refine cornerZeroAreaAux_tendsto_of_support_bounds (S := supportSet μ ((μ.1 u)⁻¹ • u))
        (w := l • V) (L := l * κ) ?_ ?_
      · intro r hr
        rw [map_smul, hρV r hr, smul_eq_mul]
      · intro ε hε
        have h := hc' (l • V) (R ∘ φ) (x ∘ φ) (y ∘ φ) (i ∘ φ) hz hRφ ⟨C, fun k => hC (φ k)⟩ hvφ ε hε
        filter_upwards [h] with k hk
        obtain ⟨⟨u₁, hu₁, r₁, hr₁, h₁⟩, u₂, hu₂, r₂, hr₂, h₂⟩ := hk
        rw [Set.mem_singleton_iff] at hu₁ hu₂
        subst hu₁ hu₂
        exact ⟨⟨r₁, hr₁, h₁⟩, r₂, hr₂, h₂⟩
    · -- every member along `φ` has the same Busemann function `b`, linear to a form in `I`
      have hb : ∀ k, B (i (φ k)) ω = B (i (φ 0)) ω := by
        intro k
        have h1 := hlab k
        by_cases hk : CornerZeroAreaAuxFirstKind ω H u (i (φ k))
        · simp only [lab, hk, h0, ite_false, ite_true] at h1
          exact (Option.some_ne_none _ h1.symm).elim
        · simp only [lab, hk, h0, ite_false] at h1
          exact Option.some.inj h1
      obtain ⟨ρ, hρ, B', hB', hasy⟩ := (hm (i (φ 0))).resolve_left h0
      have hBB : B' = B (i (φ 0)) ω := R418.isBusemann_unique hB' (hrep (i (φ 0))).2
      rw [hBB] at hasy
      have hd := cornerZeroAreaAux_tendsto_diff (f := B (i (φ 0)) ω 0) (ρ := ρ) hasy hRφ
        (x := x ∘ φ) (y := y ∘ φ) ⟨C, fun k => hC (φ k)⟩ hvφ
      have hlim : ρ (l • V) = l * κ := by rw [map_smul, hρV ρ hρ, smul_eq_mul]
      rw [hlim] at hd
      refine hd.congr fun k => ?_
      have hadd := R418.isBusemann_add (hrep (i (φ 0))).2 0 (x (φ k)) (y (φ k))
      simp only [Function.comp_apply]
      rw [hb k, hadd]
      ring_nf)
  exact Faces.faceSup_eq_zero_of_strip P hP H B hHB a ha β hβ hstrip

/-- **Zero face area at a corner, with finitely many Busemann functions of the second kind.** The statement of
`ae_faceSup_eq_zero_of_corner`, with `hmem` in the form "first kind or linear to a supporting form", and the extra
hypothesis `hfin`: almost surely only finitely many distinct Busemann functions occur among the members that are linear to a supporting form in
`I_{u / μ u}`. -/
theorem cornerZeroAreaAux_ae_faceSup_eq_zero_of_finite_second_kind (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane)
    (hu : IsCornerDirection μ u) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B)
    (hmem : ∀ᵐ ω ∂P, ∀ i : ℕ, CornerZeroAreaAuxFirstKind ω H u i ∨
      ∃ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), BusemannLinearTo ω (H i ω 0) ρ)
    (hfin : ∀ᵐ ω ∂P, {b : ℤ × ℤ → ℤ × ℤ → ℝ | ∃ i : ℕ,
      (∃ ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u), BusemannLinearTo ω (H i ω 0) ρ) ∧ b = B i ω}.Finite) :
    ∀ᵐ ω ∂P, ∀ c : ℤ × ℤ, faceSup ω (fun i => H i ω) (fun i => B i ω) (unitFace c) = 0 := by
  refine cornerZeroAreaAux_ae_faceSup_eq_zero_of_finite_nonfirst_kind P hP μ hμ u hu H B hHB hmem ?_
  filter_upwards [hmem, hfin] with ω hm hf
  refine hf.subset ?_
  rintro b ⟨i, hi, rfl⟩
  exact ⟨i, (hm i).resolve_left hi, rfl⟩

end AhlbergHoffman.A2.Prescribed
