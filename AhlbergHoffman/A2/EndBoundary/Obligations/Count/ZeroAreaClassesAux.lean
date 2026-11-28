/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.R418.Rayb.Busemann
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- A countable spatial test for equality of the linear asymptotes. -/
@[expose] def zeroClassesSame (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (i j : ℕ) (ω : Config) : Prop :=
  Tendsto (fun y : ℤ × ℤ => (B i ω 0 y - B j ω 0 y) / ‖toPlane y‖) cofinite (𝓝 0)

theorem zeroClassesSame_measurable (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : ∀ i x y, Measurable fun ω => B i ω x y) (i j : ℕ) :
    MeasurableSet {ω | zeroClassesSame B i j ω} := by
  let : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated :=
    (show (cofinite : Filter (ℤ × ℤ)).HasCountableBasis (fun s => s.Finite) compl from
      ⟨hasBasis_cofinite, Set.Countable.ofPred_finite⟩).isCountablyGenerated
  exact measurableSet_tendsto (𝓝 (0 : ℝ)) fun y =>
    ((hB i 0 y).sub (hB j 0 y)).div_const _

theorem zeroClasses_signed_linear {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (r : Plane →L[ℝ] ℝ) :
    BusemannLinearTo ω g r ↔
      Tendsto (fun y : ℤ × ℤ => (B 0 y - r (toPlane y)) / ‖toPlane y‖) cofinite (𝓝 0) := by
  have heq : (fun y : ℤ × ℤ => |B 0 y - r (toPlane y)| / ‖toPlane y‖) =
      (fun y : ℤ × ℤ => ‖(B 0 y - r (toPlane y)) / ‖toPlane y‖‖) := by
    funext y
    simp only [Real.norm_eq_abs, abs_div, abs_norm]
  constructor
  · rintro ⟨B', hB', hlim⟩
    have h := R418.isBusemann_unique hB hB'
    subst B'
    rw [heq] at hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  · intro hlim
    refine ⟨B, hB, ?_⟩
    rw [heq]
    exact tendsto_zero_iff_norm_tendsto_zero.mp hlim

theorem zeroClassesSame_of_common {ω : Config}
    {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω)) {i j : ℕ}
    (h : ∃ r : Plane →L[ℝ] ℝ,
      BusemannLinearTo ω (H i ω 0) r ∧ BusemannLinearTo ω (H j ω 0) r) :
    zeroClassesSame B i j ω := by
  obtain ⟨r, hi, hj⟩ := h
  have hlim := ((zeroClasses_signed_linear (hB i) r).mp hi).sub
    ((zeroClasses_signed_linear (hB j) r).mp hj)
  simpa only [zeroClassesSame, sub_self, ← sub_div, sub_sub_sub_cancel_right] using hlim

theorem zeroClassesSame_iff_common {ω : Config}
    {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : ∀ i, IsBusemann ω (H i ω 0) (B i ω))
    (hlin : ∀ i, ∃ r : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H i ω 0) r) (i j : ℕ) :
    zeroClassesSame B i j ω ↔ ∃ r : Plane →L[ℝ] ℝ,
      BusemannLinearTo ω (H i ω 0) r ∧ BusemannLinearTo ω (H j ω 0) r := by
  refine ⟨?_, zeroClassesSame_of_common hB⟩
  intro h
  obtain ⟨r, hr⟩ := hlin i
  refine ⟨r, hr, (zeroClasses_signed_linear (hB j) r).mpr ?_⟩
  have hlim := ((zeroClasses_signed_linear (hB i) r).mp hr).sub h
  convert hlim using 1 <;> try simp only [sub_zero]
  funext y
  ring

theorem zeroClassesSame_between {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    {ω : Config} {i j k : ℕ} (hj : zeroClassesSame B i j ω) (hk : zeroClassesSame B i k ω) :
    zeroClassesSame B j k ω := by
  have h := hk.sub hj
  unfold zeroClassesSame
  convert h using 1 <;> try simp only [sub_self]
  funext y
  ring

/-- Largest class range at the chords used on the perimeter, using a measurable class test. -/
@[expose] noncomputable def zeroClassesRange
    (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (N : ℕ) (ω : Config) : ENNReal :=
  by
  classical
  exact ⨆ x ∈ squarePerimeter (1, 0) N, ⨆ i : ℕ, ⨆ j : ℕ,
    if zeroClassesSame B i j ω then
      ENNReal.ofReal (B i ω (columnProj (1, 0) 0 x) x - B j ω (columnProj (1, 0) 0 x) x)
    else 0

theorem zeroClassesRange_measurable (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : ∀ i x y, Measurable fun ω => B i ω x y) (N : ℕ) :
    Measurable (zeroClassesRange B N) := by
  classical
  unfold zeroClassesRange
  refine Measurable.iSup fun x => Measurable.iSup fun _ =>
    Measurable.iSup fun i => Measurable.iSup fun j => ?_
  exact Measurable.ite (zeroClassesSame_measurable B hB i j)
    (ENNReal.measurable_ofReal.comp ((hB i _ _).sub (hB j _ _))) measurable_const

end AhlbergHoffman.A2.EndBoundary
