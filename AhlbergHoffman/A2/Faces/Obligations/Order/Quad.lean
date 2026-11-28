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
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.Faces.Obligations.Order.SlopeTotal
public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadQuartet
public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadPropagation

/-!
# Lemma `lem:quad`
Part III, Lemma 3.1 and Section 3 (lem:quad, first two assertions).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Lemma `lem:quad`** (Part III, Lemma 3.1 and Section 3). On a configuration with rooted shape `μ`, for a
family of rays whose Busemann functions are linear to pairwise distinct extreme points of the dual ball, the
counterclockwise order of their ends and the counterclockwise order of their slopes agree, or agree after one common
reversal. -/
theorem quad_orientation (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω) {ι : Type*}
    (g : ι → ℕ → ℤ × ℤ) (r : ι → Plane →L[ℝ] ℝ) (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hr : ∀ i, r i ∈ extremeSlopes μ) (hlin : ∀ i, BusemannLinearTo ω (g i) (r i))
    (hinj : Function.Injective r) :
    (∀ i j k, EndsCCW (g i) (g j) (g k) ↔ SlopeCCW (r i) (r j) (r k)) ∨
      ∀ i j k, EndsCCW (g i) (g j) (g k) ↔ SlopeCCW (r k) (r j) (r i) := by
  have hmet : IsMetricConfig ω := hω.isMetricConfig
  have hne : ∀ {i j : ι}, i ≠ j → r i ≠ r j := fun h => hinj.ne h
  have hnc : ∀ {i j : ι}, i ≠ j → ¬ Coalesce (g i) (g j) := fun {i j} h hc =>
    h (hinj (PartA.slope_eq_of_busemannLinearTo_coalesce (hlin i) (hlin j) hc))
  have edist : ∀ i j k : ι, EndsCCW (g i) (g j) (g k) → i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    intro i j k h
    obtain ⟨h₁, h₂, h₃⟩ := PartA.endsCCW_pairwise_ne h
    exact ⟨fun e => h₁ (by rw [e]), fun e => h₂ (by rw [e]), fun e => h₃ (by rw [e])⟩
  have sdist : ∀ i j k : ι, SlopeCCW (r i) (r j) (r k) → i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    intro i j k h
    obtain ⟨h₁, h₂, h₃⟩ := PartA.slopeCCW_pairwise_ne h
    exact ⟨fun e => h₁ (by rw [e]), fun e => h₂ (by rw [e]), fun e => h₃ (by rw [e])⟩
  have hquartet : ∀ i j k l : ι, EndsCCW (g i) (g j) (g k) → EndsCCW (g i) (g k) (g l) →
      (SlopeCCW (r i) (r j) (r k) ∧ SlopeCCW (r i) (r k) (r l)) ∨
        (SlopeCCW (r i) (r l) (r k) ∧ SlopeCCW (r i) (r k) (r j)) := by
    intro i j k l h₁ h₂
    obtain ⟨hij, hjk, hik⟩ := edist i j k h₁
    obtain ⟨-, hkl, hil⟩ := edist i k l h₂
    obtain ⟨-, hjl, -⟩ := edist i j l (PartA.endsCCW_trans h₁ h₂)
    have hinj4 : Function.Injective ![r i, r j, r k, r l] := by
      have h₀₁ := hne hij
      have h₁₂ := hne hjk
      have h₀₂ := hne hik
      have h₂₃ := hne hkl
      have h₀₃ := hne hil
      have h₁₃ := hne hjl
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | (exfalso; simp at hab; simp_all)
    exact slopeCCW_quartet_of_endsCCW μ ω hmet ![g i, g j, g k, g l] ![r i, r j, r k, r l]
      (fun a => by fin_cases a <;> simpa using hg _) (fun a => by fin_cases a <;> simpa using hr _)
      (fun a => by fin_cases a <;> simpa using hlin _) hinj4 (by simpa using h₁) (by simpa using h₂)
  exact eq_or_reverse_of_cyclic_quartets (fun i j k => EndsCCW (g i) (g j) (g k))
    (fun i j k => SlopeCCW (r i) (r j) (r k)) (fun _ _ _ h => h.rotate) (fun _ _ _ h => h.not_swap)
    (fun i j k hij hjk hik =>
      PartA.endsCCW_or_endsCCW hmet (hg i) (hg j) (hg k) (hnc hij) (hnc hjk) (hnc hik))
    (fun _ _ _ _ h₁ h₂ => PartA.endsCCW_trans h₁ h₂) edist (fun _ _ _ h => h.rotate)
    (fun _ _ _ h => h.not_swap)
    (fun i j k hij hjk hik =>
      slopeCCW_or_slopeCCW_of_extreme μ (r i) (r j) (r k) (hr i) (hr j) (hr k) (hne hij) (hne hjk)
        (hne hik))
    (fun _ _ _ _ h₁ h₂ => PartA.slopeCCW_trans h₁ h₂) sdist hquartet

end AhlbergHoffman.A2.Faces
