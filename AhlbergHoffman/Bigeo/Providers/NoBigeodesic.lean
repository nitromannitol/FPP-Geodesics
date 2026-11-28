/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
public import AhlbergHoffman.R418.Allrays.Setup
public import AhlbergHoffman.Bigeo.Part1
public import AhlbergHoffman.Bigeo.Part2

/-!
# Proof of `AhlbergHoffman.Bigeo.no_bigeodesic`

* The event is Borel (`Part2.measurableSet_bigeodesicEvent`).
* Fix the shape norm `μ` (`exists_isShapeNorm`), a base label set `D₀` (a countable dense
  symmetric family containing every label with a nondegenerate sector,
  `R418.Allrays.exists_family`) and the data `S` of `Part1.exists_canonicalData`: the event
  `Ω₀ = S.Ω₀` (Borel, probability one, shift-invariant), the countable chart family `S.C` covering
  `𝒮 \ D₀` and the partitions `S.DJ J`.
* Almost surely `ω ∈ Ω₀`, every bigeodesic `g` has labels `ρ`, `-ρ` on its arms, `ρ` avoids the
  countable set `D₀ ∪ ⋃_{J ∈ S.C} D_J`, so `ρ ∈ J° \ D_J` for some `J ∈ S.C`, and the vertex `g₀` is
  confined with a finite integer offset `H`. So `g` is a confined bigeodesic through `g₀`, and `ω`
  lies in the event `B_J(g₀)` with offset `H + 1`.
* `P(B_J(z)) = P(B_J(0))` by shift invariance, and `P(B_J(0)) = 0`; a countable union of null
  events is null.
-/

public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Providers.NoBigeodesic

/-- **No bigeodesics under A1**: the event that a bigeodesic exists is measurable and has
probability `0`. -/
theorem no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 := by
  refine ⟨Part2.measurableSet_bigeodesicEvent, ?_⟩
  obtain ⟨μ, hμ⟩ := exists_isShapeNorm P hP
  obtain ⟨D₀, hD₀c, hD₀S, hD₀neg, hD₀nt, hD₀d⟩ := R418.Allrays.exists_family μ
  have hD₀ : IsChartBase μ D₀ := ⟨hD₀c, hD₀S, hD₀neg, hD₀nt, hD₀d⟩
  -- the canonical data: `Ω₀`, the chart family and its partitions
  obtain ⟨S, hS⟩ := Part1.exists_canonicalData P hP μ hμ D₀ hD₀
  obtain ⟨hCc, hC⟩ := hS.cover
  -- the countable deterministic label set to exclude: `D₀ ∪ ⋃_{J ∈ C} D_J`
  set D : Set (Plane →L[ℝ] ℝ) := D₀ ∪ ⋃ J ∈ S.C, (S.DJ J).all with hD
  have hDc : D.Countable := hD₀c.union (hCc.biUnion fun J _ => (S.DJ J).all_countable)
  have hDS : ∀ ρ ∈ D, IsSupporting μ ρ := by
    rintro ρ (hρ | hρ)
    · exact hD₀S ρ hρ
    · obtain ⟨J, -, hρJ⟩ := mem_iUnion₂.1 hρ
      exact J.isSupporting_of_mem_arc ((S.DJ J).all_subset_arc hρJ)
  -- the countable union of the events `B_J(z)` (offsets `H + 1 ≥ 1`) covers the bigeodesic event a.s.
  set U : Set Config := ⋃ J ∈ S.C, ⋃ H : ℕ, ⋃ z : ℤ × ℤ, bigeoEvent S.Ω₀ J (S.DJ J) (H + 1) z with hU
  have hlab := Part1.ae_bigeodesic_labels P hP μ hμ
  have hexcl := Part1.ae_no_bigeodesic_end_in P hP μ hμ D hDc hDS
  have hconf : ∀ᵐ ω ∂P, ∀ J ∈ S.C, ∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H :=
    (ae_ball_iff hCc).2 fun J _ => (Part1.ae_confined_sublinear P hP μ hμ D₀ J).mono fun _ h => h.1
  have hsub : ∀ᵐ ω ∂P, ω ∈ bigeodesicEvent → ω ∈ U := by
    filter_upwards [hlab, hexcl, hconf, hS.ae_mem_Ω₀] with ω hlab hexcl hconf hΩ
    rintro ⟨g, hinj, hg⟩
    obtain ⟨ρ, hρS, hρp, hρm⟩ := hlab g hinj hg
    have hρD₀ : ρ ∉ D₀ := fun h => (hexcl g hinj hg ρ (Or.inl h)).1 hρp
    obtain ⟨J, hJC, hρJ⟩ := hC ρ hρS hρD₀
    have hρDJ : ρ ∉ (S.DJ J).all := fun h =>
      (hexcl g hinj hg ρ (Or.inr (mem_biUnion hJC h))).1 hρp
    obtain ⟨H, hH⟩ := hconf J hJC (g 0)
    have hH1 : Confined J ω (g 0) ((H + 1 : ℕ) : ℝ) := hH.mono (by push_cast; linarith)
    refine mem_biUnion hJC (mem_iUnion.2 ⟨H, mem_iUnion.2 ⟨g 0, ?_⟩⟩)
    refine ⟨hΩ, g, hinj, hg, rfl, ?_, ?_, ρ, ⟨hρJ.1, hρDJ⟩, hρp⟩
    · exact hH1.1 (upperArm g) (upperArm_mem_rays hg)
        ⟨injective_upperArm hinj, isRay_upperArm hg, ρ, hρJ.1, hρp⟩
    · exact hH1.2 (lowerArm g) (lowerArm_mem_rays hg)
        ⟨injective_lowerArm hinj, isRay_lowerArm hg, ρ, hρJ.1, hρm⟩
  have hUnull : P U = 0 := by
    refine (measure_biUnion_null_iff hCc).2 fun J hJ => measure_iUnion_null fun H =>
      measure_iUnion_null fun z => ?_
    rw [(Part2.bigeoEvent_shift P hP S hS J hJ (H + 1) z).2.2]
    exact Part2.measure_bigeoEvent_eq_zero P hP μ hμ D₀ S hS J hJ (H + 1) (Nat.le_add_left 1 H)
  have hN : P {ω | ¬ (ω ∈ bigeodesicEvent → ω ∈ U)} = 0 := ae_iff.1 hsub
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null hUnull hN)
  by_cases h : ω ∈ U
  · exact Or.inl h
  · exact Or.inr fun himp => h (himp hω)

end AhlbergHoffman.Bigeo.Providers.NoBigeodesic
