/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.Obligations.FixedSlope
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartA.TheoremC.GeometryAux
public import AhlbergHoffman.A2.PartA.TheoremC.MonotonicityAux
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAux
public import AhlbergHoffman.A2.PartA.TheoremC.ConstantsAux
public import AhlbergHoffman.A2.PartA.TheoremC.LinearityAux
public import AhlbergHoffman.A2.PartA.TheoremC.EndpointsAux
public import AhlbergHoffman.A2.PartA.TheoremC.SlopeAux
public import AhlbergHoffman.A2.PartA.TheoremC.VersionsAux
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartB.Obligations.Corner
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain

/-!
# Realized linear slopes

The realized slope theorem and its proof: the four line constants, their monotonicity and determinism by the convex-class
argument, the slope `r_J` and its uniform asymptote, exclusion of the endpoints by
the fixed-slope uniqueness theorem, the set `C`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartA

/-- **Gap dichotomy**: under A2, for each component `J = (a, b)`
of `𝒮 \ D`, either no ray of `𝒪_J` is Busemann-linear, or every ray of `𝒪_J` is Busemann-linear to one
deterministic supporting `r_J` strictly between `a` and `b`. -/
theorem gap_linear_dichotomy (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) :
    (∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
          ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r) ∨
      ∃ rJ : Plane →L[ℝ] ℝ, IsSupporting μ rJ ∧ SlopeCCW a rJ b ∧
        ∀ G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ,
          IsCanonicalFamily P (G a) a → IsCanonicalFamily P (G b) b →
          ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (G a ω x) g (G b ω x) →
            BusemannLinearTo ω g rJ := by
  obtain ⟨Ga, hGa⟩ := hab.1
  obtain ⟨Gb, hGb⟩ := hab.2.1
  have ha := isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hb := isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  have hna : -a ∈ slopeSet P := by
    obtain ⟨r1, hr1, h1⟩ := exists_mem_slopeSet_planeRot P hP hab.1
    obtain ⟨r2, hr2, h2⟩ := exists_mem_slopeSet_planeRot P hP hr1
    have : r2 = -a := by
      ext x
      simp [h2, h1, planeRot_planeRot]
    rwa [this] at hr2
  obtain ⟨⟨w, hw⟩, -⟩ := theoremC_test_vector_and_segment_order hab ha hb hna
  have hsegB : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ x₀ : ℤ × ℤ, ∀ g ∈ rays ω x₀, EndsCCW (Ga ω x₀) g (Gb ω x₀) →
        ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
          ∀ x y : ℤ × ℤ, (|(x.1 : ℝ)| ≤ (R : ℝ) * n ∧ |(x.2 : ℝ)| ≤ (R : ℝ) * n) →
            (|(y.1 : ℝ)| ≤ (R : ℝ) * n ∧ |(y.2 : ℝ)| ≤ (R : ℝ) * n) →
              min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
                B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n :=
    ae_all_iff.2 fun R => PartB.ae_gap_segment P hP hab hGa hGb (R : ℝ)
  have hseg : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g →
      theoremCSegment ω a b g := by
    filter_upwards [hsegB] with ω h g hg R ε hε
    filter_upwards [h R ε hε] with n hn B hB x y hx hy
    exact hn (g 0) g hg.1 hg.2 B hB x y hx hy
  have h3 := theoremC_ae_line_bounds_and_order P hP hGa hGb w hw hseg
  have hbound := h3.mono fun ω h => h.1
  have hcert := fun (positive upper : Bool) (q : ℚ) =>
    theoremC_sublevel_certificates P hP μ hμ hGa hGb w positive upper q
      (h3.mono fun ω h x g k hg hk hgk => h.2 x g k hg hk hgk positive upper)
  have hcov := fun (positive upper : Bool) (q : ℚ) => (hcert positive upper q).2.1
  have hsat : ∀ (positive upper : Bool) (q : ℚ),
      0 < P {ω | ∃ g ∈ theoremCSublevel Ga Gb w positive upper q ω, g 0 = 0} →
        ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g →
          g ∈ theoremCSublevel Ga Gb w positive upper q ω := by
    intro positive upper q hp
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcert positive upper q
    exact (PartB.ae_gap_convex_class P hP hab hGa hGb _ c1 c2 c3 c4 c5 hp).mono
      fun ω h g hg => h (g 0) g hg.1 hg.2
  have hA := ae_fixed_slope_unique P hP hGa
  have hB := ae_fixed_slope_unique P hP hGb
  have hexcl := theoremC_ae_exclude_endpoint_slopes P
    (hA.mono fun ω h v g hg hl => (h v).2 g hg hl)
    (hB.mono fun ω h v g hg hl => (h v).2 g hg hl)
  rcases theoremC_empty_or_deterministic_line_values P hP.ergodic.1 Ga Gb w (a (toPlane w))
      (b (toPlane w)) hbound hcov hsat with hempty | ⟨hposO, C, hCb, hCconst⟩
  · left
    intro G hGa' hGb'
    refine (theoremC_ae_property_of_versions P hP hGa hGb hGa' hGb'
      (fun ω g => ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r)).1 ?_
    filter_upwards [hempty] with ω h x g hg hend
    have h0 := hg.1
    subst h0
    exact absurd ⟨hg, hend⟩ (h g)
  · by_cases hconst : ∀ positive upper : Bool, C positive upper = C true false
    · right
      have hlin : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g →
          BusemannLinearTo ω g (theoremCSlope a b w (C true false)) := by
        filter_upwards [hseg, hCconst] with ω hs hC g hint
        have := (theoremC_linearity_criterion hw hint.1.2 (hs g hint)).2
          (fun p u => by linarith [hC g hint p u, hC g hint true false, hconst p u])
        rwa [hC g hint true false] at this
      have hL := theoremC_supporting_interior_slope P hP μ hμ hab hna hGa hGb w hw (C true false)
        (hCb true false) hposO hexcl hlin
      refine ⟨_, hL.1, hL.2, ?_⟩
      intro G hGa' hGb'
      refine (theoremC_ae_property_of_versions P hP hGa hGb hGa' hGb'
        (fun ω g => BusemannLinearTo ω g (theoremCSlope a b w (C true false)))).1 ?_
      filter_upwards [hlin] with ω h x g hg hend
      have h0 := hg.1
      subst h0
      exact h g ⟨hg, hend⟩
    · left
      intro G hGa' hGb'
      refine (theoremC_ae_property_of_versions P hP hGa hGb hGa' hGb'
        (fun ω g => ∀ r : Plane →L[ℝ] ℝ, ¬ BusemannLinearTo ω g r)).1 ?_
      filter_upwards [hseg, hCconst] with ω hs hC x g hg hend r hr
      have h0 := hg.1
      subst h0
      have hint : theoremCInterior Ga Gb ω g := ⟨hg, hend⟩
      have := (theoremC_linearity_criterion hw hg.2 (hs g hint)).1 r hr
      apply hconst
      intro p u
      linarith [hC g hint p u, hC g hint true false, this p u, this true false]

/-- **Every linear slope is supporting**: under A2, almost surely the
slope of every Busemann-linear ray is a supporting functional (domination and calibration along an escaping
ray). -/
theorem ae_isSupporting_of_busemannLinearTo (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω g r →
      IsSupporting μ r := by
  filter_upwards [R418.rayb_supporting_direction_ae P μ hμ, ae_isMetricConfig P hP] with ω h hω x g hg r hr
  exact (h hω.1 g r hg.2 hr).1

/-- **The set `C` of linear slopes**: under A2 there is a deterministic compact
`C ⊇ D` of supporting functionals which is, almost surely, the set of slopes of Busemann-linear rays at every
root, and each point of `C \ D` lies in a component `J` of `𝒮 \ D`, is the only point of `C` there, and is
isolated in `C`. -/
theorem exists_realized_slope_set (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∃ C : Set (Plane →L[ℝ] ℝ), slopeSet P ⊆ C ∧ C ⊆ {r | IsSupporting μ r} ∧ IsCompact C ∧
      (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {r | ∃ g ∈ rays ω x, BusemannLinearTo ω g r} = C) ∧
      ∀ r ∈ C, r ∉ slopeSet P → ∃ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b ∧
        SlopeCCW a r b ∧ (∀ r' ∈ C, SlopeCCW a r' b → r' = r) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ r' ∈ C, ‖r' - r‖ < ε → r' = r := by
  exact exists_realized_slope_set_of_inputs P hP μ hμ
    (fun a b hab => gap_linear_dichotomy P hP μ hμ hab)
    (fun a b hab Ga Gb hGa hGb => PartB.ae_gap_empty_or_infinite P hP hab hGa hGb)

end AhlbergHoffman.A2.PartA
