/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.PartB.Obligations.Transfer
public import AhlbergHoffman.A2.PartB.Obligations.LateIdeal
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartB.GapSetAux.Prefix
public import AhlbergHoffman.A2.PartB.GapSetAux.Reference
public import AhlbergHoffman.A2.PartB.GapSetAux.SlopeSector
public import AhlbergHoffman.A2.PartB.GapSetAux.EndsOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.EndMin
public import AhlbergHoffman.A2.PartB.GapSetAux.CutOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.SectorCompact
public import AhlbergHoffman.A2.PartB.GapSetAux.Measurability
public import AhlbergHoffman.A2.PartB.GapSetAux.GeneratedIdeal
public import AhlbergHoffman.A2.PartB.GapSetAux.Translation
public import AhlbergHoffman.A2.PartB.GapSetAux.InfiniteApproach
public import AhlbergHoffman.A2.PartB.GapSetAux.Reflection
public import AhlbergHoffman.A2.PartB.GapSetAux.GapRayClass
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Main
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Reflect
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Final
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.Obligations.Retained
public import AhlbergHoffman.A2.PartA.Obligations.References
public import AhlbergHoffman.A2.PartB.EnvelopeAuxB11Core
public import AhlbergHoffman.A2.PartB.GapSetAux.B07Final
public import AhlbergHoffman.A2.PartB.GapSetAux.B07HMain
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# Common direction set and inward cofinality

For one component `J = (a, b)` of `𝒮 \ D` with versions `G_a`, `G_b` of the canonical
families. The interior rays of `𝒪_J` from `x` are the rays `g` from `x` with `EndsCCW (G_a(x), g, G_b(x))`.
The convex-class statement is used in the proof of the realized slope theorem.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

/-- **Empty or infinite**: under A2, almost surely
`𝒪_J` is empty at every root or infinite at every root. -/
theorem ae_gap_empty_or_infinite (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp : slopeSet P ⊆ {r | IsSupporting μ r} := by
    rintro r ⟨G, hG⟩
    exact PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x) :=
    fun s hs => PartA.exists_mem_slopeSet_planeRot P hP hs
  have hB05 : GapSetAux.IdealCutStmt P := exists_ideal_cut P hP
  have hA21 : GapSetAux.CompareStmt P := PartA.ae_endsCCW_iff_slopeCCW P hP
  have hL := GapSetAux.ae_gap_approach_left P hP hB05 hA21 hrot μ hsupp PartA.isCompact_rays
    hab hGa hGb
  filter_upwards [hL] with ω h1
  by_cases hex : ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)
  · right
    intro x
    refine GapSetAux.infinite_of_approaches_not_mem (L := Ga ω x) ?_ ?_
    · rintro ⟨-, h⟩
      exact h.not_swap h.rotate
    · intro m
      obtain ⟨g, hg, hc, hag⟩ := h1 hex x m
      exact ⟨g, ⟨hg, hc⟩, hag⟩
  · left
    intro x g hg hc
    exact hex ⟨x, g, hg, hc⟩

/-- **Common direction set**: under A2, all rays of `𝒪_J` have, almost
surely, one deterministic nonempty compact connected direction set `K_J`. -/
theorem exists_gap_common_dir (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∃ K : Set Plane, IsCompact K ∧ IsConnected K ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → dir g = K := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp : slopeSet P ⊆ {r | IsSupporting μ r} := by
    rintro r ⟨G, hG⟩
    exact PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x) :=
    fun s hs => PartA.exists_mem_slopeSet_planeRot P hP hs
  have hB05 : GapSetAux.IdealCutStmt P := exists_ideal_cut P hP
  have hA21 : GapSetAux.CompareStmt P := PartA.ae_endsCCW_iff_slopeCCW P hP
  have hB12 := ae_gap_dir_subset_core P hP
    (fun μ hμ _ _ hG => PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG) μ hμ hGa hGb
    (ae_gap_segment_core P hP (fun h₁ h₂ h₃ => PartA.ae_endsCCW_iff_slopeCCW P hP h₁ h₂ h₃)
      (fun μ hμ p hp => PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp)
      (fun μ hμ _ _ hG => PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG)
      (fun {_} hω S h hh B hB {a b} ha hb hout {g} hg hbt {Bg} hBg x y =>
        PartA.busemann_between_le hω S h hh B hB ha hb hout hg hbt hBg x y) hab hGa hGb (2 : ℝ))
  have hplan := B07H.planarHitConv_of P hP μ hab hGa hGb hrot
    (fun h₁ h₂ h₃ => PartA.ae_endsCCW_iff_slopeCCW P hP h₁ h₂ h₃)
    (fun hG => PartA.ae_dir_subset_contactArc P hP μ hμ hG)
    (fun hG => PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG) hB12
  exact B07.exists_common_dir_of P hP hB05 hA21 hrot μ hsupp hab hGa hGb hplan

/-- **Inward prefix density**: under A2, almost surely, if `𝒪_J` is
nonempty then at every root `x` and every depth `m` there are interior rays from `x` sharing the first `m + 1`
vertices of `G_a(x)`, and interior rays sharing those of `G_b(x)`. -/
theorem ae_gap_approach (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (x : ℤ × ℤ) (m : ℕ),
        (∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Ga ω x) m) ∧
        ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Gb ω x) m := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp : slopeSet P ⊆ {r | IsSupporting μ r} := by
    rintro r ⟨G, hG⟩
    exact PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x) :=
    fun s hs => PartA.exists_mem_slopeSet_planeRot P hP hs
  have hB05 : GapSetAux.IdealCutStmt P := exists_ideal_cut P hP
  have hA21 : GapSetAux.CompareStmt P := PartA.ae_endsCCW_iff_slopeCCW P hP
  have hL := GapSetAux.ae_gap_approach_left P hP hB05 hA21 hrot μ hsupp PartA.isCompact_rays
    hab hGa hGb
  have hR := GapSetAux.ae_gap_approach_right P hP hB05 hA21 hrot μ hsupp PartA.isCompact_rays
    hab hGa hGb
  filter_upwards [hL, hR] with ω h1 h2 hex x m
  exact ⟨h1 hex x m, h2 hex x m⟩

/-- **Cofinality**: under A2, almost surely, a sequence of interior
rays from one root converging in finite prefixes to `G_a(x)` (to `G_b(x)`) is cofinal in the global order of
ends: it eventually lies below (above) every interior end. -/
theorem ae_gap_cofinal (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (gs : ℕ → ℕ → ℤ × ℤ),
      (∀ n, gs n ∈ rays ω x ∧ EndsCCW (Ga ω x) (gs n) (Gb ω x)) →
      ∀ g' : ℕ → ℤ × ℤ, g' ∈ rays ω (g' 0) → EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
        (Tendsto gs atTop (𝓝 (Ga ω x)) → ∀ᶠ n in atTop, EndsCCW (Ga ω x) (gs n) g') ∧
        (Tendsto gs atTop (𝓝 (Gb ω x)) → ∀ᶠ n in atTop, EndsCCW g' (gs n) (Gb ω x)) := by
  classical
  obtain ⟨μ, hμ, -, -⟩ := A2.exists_isShapeNorm_of_assumptionA2 P hP
  have haS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hbS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  obtain ⟨qU, rE, FU0, FE, hFU0, hFE, hqU, hrE⟩ := exists_rotated_reference_families P
    (show a ∈ slopeSet P from hab.1)
    (fun s hs => PartA.exists_mem_slopeSet_planeRot P hP hs)
  have hqUD : qU ∈ slopeSet P := ⟨FU0, hFU0⟩
  have hqUS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hFU0
  have hqUeq : qU = quarterRotateSlope (quarterRotateSlope (quarterRotateSlope a)) := by
    ext x
    simp [quarterRotateSlope, hqU, PartA.planeRotL_apply]
  have hrEeq : rE = quarterRotateSlope (quarterRotateSlope a) := by
    ext x
    simp [quarterRotateSlope, hrE, PartA.planeRotL_apply]
  have hsect : SlopeCCW qU rE a := by
    rw [hqUeq, hrEeq]
    exact slopeCCW_rot3_rot2_self_of_supporting haS
  have hsect' : SlopeCCW a qU rE := ArgCCW.rotate (ArgCCW.rotate (show ArgCCW _ _ _ from hsect))
  have hau : a ≠ qU := by
    intro h
    have hz := PartA.slopeNormal_ne_zero_of_supporting haS
    have h3 : PartA.slopeNormal qU = (-Complex.I) * ((-Complex.I) * ((-Complex.I) *
        PartA.slopeNormal a)) := by
      rw [hqUeq, slopeNormal_quarterRotate, slopeNormal_quarterRotate, slopeNormal_quarterRotate]
    rw [← h] at h3
    have h4 : (1 - Complex.I) * PartA.slopeNormal a = 0 := by
      linear_combination h3 + (-(Complex.I * PartA.slopeNormal a)) * Complex.I_sq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have := congrArg Complex.im h5
      simp at this
    · exact hz h5
  have hend := gap_endpoint_before_reference hab hqUD haS hbS hqUS hau
  have hmetric := A2.ae_isMetricConfig P hP
  have hB8 := ae_gap_approach P hP hab hGa hGb
  have main : ∀ FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P FU qU →
      (∀ᵐ ω ∂P, ∀ y, EndsCCW (Ga ω y) (Gb ω y) (FU ω y) ∨ Gb ω y = FU ω y) →
      ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (gs : ℕ → ℕ → ℤ × ℤ),
        (∀ n, gs n ∈ rays ω x ∧ EndsCCW (Ga ω x) (gs n) (Gb ω x)) →
        ∀ g' : ℕ → ℤ × ℤ, g' ∈ rays ω (g' 0) → EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
          (Tendsto gs atTop (𝓝 (Ga ω x)) → ∀ᶠ n in atTop, EndsCCW (Ga ω x) (gs n) g') ∧
          (Tendsto gs atTop (𝓝 (Gb ω x)) → ∀ᶠ n in atTop, EndsCCW g' (gs n) (Gb ω x)) := by
    intro FU hFU hLHU
    have hLUE := PartA.ae_endsCCW_iff_slopeCCW P hP hGa hFU hFE
    refine B09.ae_cofinal_of_ingredients P hmetric
      (fun ω hω => PartA.endsCCW_or_endsCCW hω)
      hGa.1.2.1 hGb.1.2.1 hFU.1.2.1 hFE.1.2.1 hGa.1.2.2.2 hGb.1.2.2.2
      (by filter_upwards [hLUE] with ω h y using (h y).2 hsect')
      hLHU
      (ae_transfer_max P hP hqU hGa hFU hFE hsect)
      (ae_transfer_min P hP hqU hGa hFU hFE hsect) hB8
  rcases hend with hbq | hsl
  · have hGbU : IsCanonicalFamily P Gb qU := hbq ▸ hGb
    exact main Gb hGbU (Filter.Eventually.of_forall fun ω y => Or.inr rfl)
  · have hLHU := PartA.ae_endsCCW_iff_slopeCCW P hP hGa hGb hFU0
    exact main FU0 hFU0 (by filter_upwards [hLHU] with ω h y using Or.inl ((h y).2 hsl))

/-- **Convex classes**: under A2, every measurable covariant
tail-invariant order-convex class `V` of interior rays of `𝒪_J` with positive probability of a ray from `0`
contains, almost surely, every interior ray at every root. -/
theorem ae_gap_convex_class (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (V : Config → Set (ℕ → ℤ × ℤ))
    (hVm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ V p.1})
    (hVcov : ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ V (latticeShift z ω) ↔ (fun k => g k + z) ∈ V ω)
    (hVtail : ∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ V ω ↔ g' ∈ V ω))
    (hVsub : ∀ᵐ ω ∂P, ∀ g ∈ V ω, g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0)))
    (hVconv : ∀ᵐ ω ∂P, ∀ g₁ ∈ V ω, ∀ g₂ ∈ V ω, ∀ g : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) →
      EndsCCW (Ga ω (g 0)) g₁ g → EndsCCW (Ga ω (g 0)) g g₂ → g ∈ V ω)
    (hpos : 0 < P {ω | ∃ g ∈ V ω, g 0 = 0}) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) → g ∈ V ω := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp : slopeSet P ⊆ {r | IsSupporting μ r} := by
    rintro r ⟨G, hG⟩
    exact PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x) :=
    fun s hs => PartA.exists_mem_slopeSet_planeRot P hP hs
  exact B10.ae_gap_convex_class_of P hP (exists_ideal_cut P hP) (PartA.ae_endsCCW_iff_slopeCCW P hP)
    hrot μ hsupp hab hGa hGb ⟨hVm, hVcov, hVtail, hVsub, hVconv, hpos⟩

end AhlbergHoffman.A2.PartB
