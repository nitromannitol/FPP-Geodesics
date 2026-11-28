/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaClassesAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxGeometry
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterWeights
public import AhlbergHoffman.A2.EndBoundary.Obligations.Directions.BoxUniform

public section

open MeasureTheory Filter Set Topology
open AhlbergHoffman.A2.Prescribed

namespace AhlbergHoffman.A2.EndBoundary

@[expose] def zeroClassesSteps (N : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1)

@[expose] noncomputable def zeroClassesWeight (p : (ℤ × ℤ) × (ℤ × ℤ)) (ω : Config) : ENNReal :=
  ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
    (passageTime ω (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2) : ℝ))

@[expose] noncomputable def zeroClassesMax (N : ℕ) (ω : Config) : ENNReal :=
  ⨆ p ∈ zeroClassesSteps N, zeroClassesWeight p ω

@[expose] noncomputable def zeroClassesTotal (N : ℕ) (ω : Config) : ENNReal :=
  ((zeroClassesSteps N).map fun p => zeroClassesWeight p ω).sum

theorem zeroClassesWeight_measurable (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    Measurable (zeroClassesWeight p) :=
  ENNReal.measurable_ofReal.comp ((Shape.measurable_passageTime_real _ _).add
    (Shape.measurable_passageTime_real _ _))

theorem zeroClassesMax_measurable (N : ℕ) : Measurable (zeroClassesMax N) :=
  Measurable.iSup fun p => Measurable.iSup fun _ => zeroClassesWeight_measurable p

theorem zeroClassesTotal_measurable (N : ℕ) : Measurable (zeroClassesTotal N) := by
  unfold zeroClassesTotal
  induction zeroClassesSteps N with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (zeroClassesWeight_measurable p).fun_add ih

theorem zeroClasses_box {N : ℕ} {x : ℤ × ℤ} (hx : OrientInBox N x) :
    max |x.1| |x.2| ≤ (1 * N : ℕ) ∧
      max |(columnProj (1, 0) 0 x).1| |(columnProj (1, 0) 0 x).2| ≤ (1 * N : ℕ) := by
  rcases hx with ⟨hx0, hxN, hy0, hyN⟩
  simp only [columnProj_one_zero, zero_mul, Int.floor_zero, sub_zero, abs_zero, one_mul,
    abs_of_nonneg hx0, abs_of_nonneg hy0, max_le_iff]
  exact ⟨⟨hxN, hyN⟩, ⟨by positivity, hyN⟩⟩

theorem zeroClasses_projected_step {x y : ℤ × ℤ} (h : OrientUnitStep x y) :
    columnProj (1, 0) 0 x = columnProj (1, 0) 0 y ∨
      grid.Adj (columnProj (1, 0) 0 x) (columnProj (1, 0) 0 y) := by
  simp only [columnProj_one_zero, zero_mul, Int.floor_zero, sub_zero]
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl (Prod.ext rfl h.symm)
  · exact Or.inl (Prod.ext rfl h.symm)
  · exact Or.inr (OrientUnitStep.adj (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
  · exact Or.inr (OrientUnitStep.adj (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))

theorem zeroClassesMax_small (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      zeroClassesMax N ω ≤ ENNReal.ofReal (2 * ε * N) := by
  filter_upwards [(Faces.perimeter_passageTimes P hP).2] with ω hω
  intro ε hε
  filter_upwards [hω 1 ε hε] with N hN
  refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hx, hy, hstep⟩ := squarePerimeter_step hp
  have h1 := hN p.1 p.2 hstep.adj (zeroClasses_box hx).1 (zeroClasses_box hy).1
  have h2 : (passageTime ω (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2) : ℝ) ≤ ε * N := by
    rcases zeroClasses_projected_step hstep with heq | hadj
    · rw [heq, passageTime_self_eq_zero]
      positivity
    · exact hN _ _ hadj (zeroClasses_box hx).2 (zeroClasses_box hy).2
  linarith

theorem zeroClassesRange_small (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hHB : IsEndCollection P H B) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      zeroClassesRange B N ω ≤ ENNReal.ofReal (2 * ε * N) := by
  classical
  filter_upwards [ae_rays_busemann_box_uniform P hP μ hμ,
    Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ, hHB.2.2.1] with ω hbox hlin hHBω
  have hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω) := fun i => (hHBω i).2
  have hl : ∀ i, ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r := by
    intro i
    obtain ⟨r, _, hr, _⟩ := hlin 0 _ ((hHBω i).1.mem_rays 0)
    exact ⟨r, hr⟩
  intro ε hε
  filter_upwards [hbox 1 ε hε] with N hN
  refine iSup₂_le fun x hx => iSup₂_le fun i j => ?_
  split_ifs with hij
  · obtain ⟨r, hi, hj⟩ := (zeroClassesSame_iff_common hB hl i j).mp hij
    have hxbox := zeroClasses_box (squarePerimeter_mem_box hx)
    have h1 := hN 0 _ ((hHBω i).1.mem_rays 0) _ (hB i) r hi _ _ hxbox.2 hxbox.1
    have h2 := hN 0 _ ((hHBω j).1.mem_rays 0) _ (hB j) r hj _ _ hxbox.2 hxbox.1
    apply ENNReal.ofReal_le_ofReal
    have h1' := (abs_le.mp h1).2
    have h2' := (abs_le.mp h2).1
    linarith
  · exact zero_le

end AhlbergHoffman.A2.EndBoundary
