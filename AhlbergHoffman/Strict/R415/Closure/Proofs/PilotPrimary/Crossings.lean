/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Recipes.Output.CrossingExistence

/-! # Every used link class is nonempty

`Output.nonempty_crossing` (`CrossingExistence.lean`) gives a crossing at every row of a
world once the two walls `j, j+1` track vertical lines in the link coordinates
(`Output.CoordinateTracking`) and the lattice padding is below the class's margins. Here: in every
world of orientation `o` with start `i' • period` (the primary worlds and all transition worlds),
the wall tracking of `Tracking.lean` (error `s/1000` in the plan frame) gives `CoordinateTracking`
with positions `(j - i')(1 - s²)` and error `ρ = (1 + s) s/1000`; the padding is
`E = 2 (1 + s) s/1000`, since `‖frame‖/n ≤ s/1000` (`Side.fine`) bounds both link coordinate
maps. With `s < 1/4` every margin of `Links.Crossing` holds.

The statement spells out `UsedLink` of `Closure/Improvement/Transitions.lean` ; it agrees with it definitionally.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Link coordinates in the frame of a direction -/

/-- The plan frame read in the frame of direction `o` (the two coordinates exchanged for
`o = 1`). -/
theorem geometry_frame_apply (I : Run P p S) (o : Fin 2) (x : Plane) :
    I.plan.g.frame x o = (Recipes.Primary.geometry I o).frame x 0 ∧
      I.plan.g.frame x (Gauges.transverse o) = (Recipes.Primary.geometry I o).frame x 1 := by
  fin_cases o
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The link coordinates of a world of orientation `o` with start `i' • period`. -/
theorem coordinates_worldKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) (x : Plane) :
    (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) x).1 =
        ((Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • x) 0 - i') -
          (I.plan.g.s : ℝ) * ((Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • x) 1 -
            i' * (I.plan.g.s : ℝ)) ∧
      (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) x).2 =
        (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • x) 1 - i' * (I.plan.g.s : ℝ) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hA : (1 / (I.n : ℝ)) • (x - toPlane (i' • I.periods o)) =
      (1 / (I.n : ℝ)) • x - (i' : ℝ) • Roads.directionA (Recipes.Primary.geometry I o) := by
    rw [R418.toPlane_zsmul]
    change (1 / (I.n : ℝ)) • (x - (i' : ℝ) • toPlane (Recipes.Primary.improvedPeriod I o)) = _
    rw [Recipes.Primary.toPlane_improvedPeriod, smul_sub, smul_smul, smul_smul]
    congr 2
    field_simp
  have hs : ((Recipes.Primary.geometry I o).s : ℝ) = (I.plan.g.s : ℝ) := by
    rw [Recipes.Primary.geometry_s]
  have hlin : (Recipes.Primary.geometry I o).frame
      ((1 / (I.n : ℝ)) • x - (i' : ℝ) • Roads.directionA (Recipes.Primary.geometry I o)) =
      (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • x) -
        (i' : ℝ) • (Pi.single 0 1 + (I.plan.g.s : ℝ) • Pi.single 1 1) := by
    rw [map_sub, map_smul, map_smul, Roads.frame_directionA, hs]
  obtain ⟨h0, h1⟩ := geometry_frame_apply I o
    ((1 / (I.n : ℝ)) • x - (i' : ℝ) • Roads.directionA (Recipes.Primary.geometry I o))
  have e0 : (Recipes.Primary.geometry I o).frame
      ((1 / (I.n : ℝ)) • x - (i' : ℝ) • Roads.directionA (Recipes.Primary.geometry I o)) 0 =
      (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • x) 0 - i' := by
    rw [hlin]
    simp
  have e1 : (Recipes.Primary.geometry I o).frame
      ((1 / (I.n : ℝ)) • x - (i' : ℝ) • Roads.directionA (Recipes.Primary.geometry I o)) 1 =
      (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • x) 1 - i' * (I.plan.g.s : ℝ) := by
    rw [hlin]
    simp
  have hc1 : (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) x).1 =
      I.plan.g.frame ((1 / (I.n : ℝ)) • x - (i' : ℝ) •
          Roads.directionA (Recipes.Primary.geometry I o)) o -
        (I.plan.g.s : ℝ) * I.plan.g.frame ((1 / (I.n : ℝ)) • x - (i' : ℝ) •
          Roads.directionA (Recipes.Primary.geometry I o)) (Gauges.transverse o) := by
    simp only [Links.coordinates, Gauges.origin_worldKey, Gauges.orientation_worldKey, hA]
  have hc2 : (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) x).2 =
      I.plan.g.frame ((1 / (I.n : ℝ)) • x - (i' : ℝ) •
          Roads.directionA (Recipes.Primary.geometry I o)) (Gauges.transverse o) := by
    simp only [Links.coordinates, Gauges.origin_worldKey, Gauges.orientation_worldKey, hA]
  refine ⟨?_, ?_⟩
  · rw [hc1, h0, h1, e0, e1]
  · rw [hc2, h1, e1]

/-- Wall tracking in the plan frame gives tracking in the link coordinates: the wall stays within
`(1 + s) s/1000` of the vertical line at `(j - i')(1 - s²)`, and its height is the wall height
plus the clock. -/
theorem coordinateTracking_of_tracking (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (ω : I.Ω) (j : ℤ)
    (hW : ∀ u : ℝ,
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω :
              ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000) :
    Output.CoordinateTracking I (Gauges.worldKey kind o (i' • I.periods o)) j ω
      (((j : ℝ) - i') * (1 - (I.plan.g.s : ℝ) ^ 2))
      ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000)) := by
  intro u
  have hs0 := slope_pos I
  have hs' : ((Recipes.Primary.geometry I o).s : ℝ) = (I.plan.g.s : ℝ) := by
    rw [Recipes.Primary.geometry_s]
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  set g' := Recipes.Primary.geometry I o with hg'
  set W := Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω with hWdef
  set θ : ℝ := (j : ℝ) * Recipes.Primary.slope I +
    ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω :
      ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) with hθ
  set X : Plane := (1 / (I.n : ℝ)) • walkPoint W u with hX
  set T : Plane := (j : ℝ) • (slopedFrame g').symm (Pi.single 0 1) +
    θ • Roads.directionB g' + W.1.2 u • Roads.directionB g' with hT
  have hE : ‖g'.frame (X - T)‖ ≤ (I.plan.g.s : ℝ) / 1000 := hW u
  have he0 : |g'.frame (X - T) 0| ≤ (I.plan.g.s : ℝ) / 1000 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ 0).trans hE
  have he1 : |g'.frame (X - T) 1| ≤ (I.plan.g.s : ℝ) / 1000 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ 1).trans hE
  have hA := slopedFrame_symm_baseline g'
  have hB := slopedFrame_symm_vertical g'
  rw [hB] at hA
  have hsym : (slopedFrame g').symm (Pi.single 0 1) =
      Roads.directionA g' - (g'.s : ℝ) • Roads.directionB g' := by
    rw [← hA]
    abel
  have hfT : g'.frame T = (j : ℝ) • ((Pi.single 0 1 + (I.plan.g.s : ℝ) • Pi.single 1 1) -
      (I.plan.g.s : ℝ) • (Pi.single 1 1 + (I.plan.g.s : ℝ) • Pi.single 0 1)) +
      (θ + W.1.2 u) • (Pi.single 1 1 + (I.plan.g.s : ℝ) • Pi.single 0 1) := by
    rw [hT, hsym]
    simp only [map_add, map_sub, map_smul, Roads.frame_directionA, Roads.frame_directionB, hs']
    module
  have hT0 : g'.frame T 0 = (j : ℝ) * (1 - (I.plan.g.s : ℝ) ^ 2) +
      (θ + W.1.2 u) * (I.plan.g.s : ℝ) := by
    rw [hfT]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    ring
  have hT1 : g'.frame T 1 = θ + W.1.2 u := by
    rw [hfT]
    simp
  have hX0 : g'.frame X 0 = g'.frame T 0 + g'.frame (X - T) 0 := by
    rw [← Pi.add_apply, ← map_add, add_sub_cancel]
  have hX1 : g'.frame X 1 = g'.frame T 1 + g'.frame (X - T) 1 := by
    rw [← Pi.add_apply, ← map_add, add_sub_cancel]
  obtain ⟨c1, c2⟩ := coordinates_worldKey I kind o i' (walkPoint W u)
  have hh : Output.wallHeight I (Gauges.worldKey kind o (i' • I.periods o)) j ω =
      θ - i' * (I.plan.g.s : ℝ) := wallHeight_eq I kind o i' j h ω
  refine ⟨?_, ?_⟩
  · rw [c1, hX0, hX1, hT0, hT1]
    have hre : (j : ℝ) * (1 - (I.plan.g.s : ℝ) ^ 2) + (θ + W.1.2 u) * (I.plan.g.s : ℝ) +
        g'.frame (X - T) 0 - i' - (I.plan.g.s : ℝ) * (θ + W.1.2 u + g'.frame (X - T) 1 -
          i' * (I.plan.g.s : ℝ)) - ((j : ℝ) - i') * (1 - (I.plan.g.s : ℝ) ^ 2) =
        g'.frame (X - T) 0 - (I.plan.g.s : ℝ) * g'.frame (X - T) 1 := by ring
    rw [hre]
    calc |g'.frame (X - T) 0 - (I.plan.g.s : ℝ) * g'.frame (X - T) 1|
        ≤ |g'.frame (X - T) 0| + |(I.plan.g.s : ℝ) * g'.frame (X - T) 1| := abs_sub _ _
      _ = |g'.frame (X - T) 0| + (I.plan.g.s : ℝ) * |g'.frame (X - T) 1| := by
          rw [abs_mul, abs_of_pos hs0]
      _ ≤ (I.plan.g.s : ℝ) / 1000 + (I.plan.g.s : ℝ) * ((I.plan.g.s : ℝ) / 1000) :=
          add_le_add he0 (mul_le_mul_of_nonneg_left he1 hs0.le)
      _ = (1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000) := by ring
  · rw [c2, hX1, hT1, hh]
    have hre : θ + W.1.2 u + g'.frame (X - T) 1 - i' * (I.plan.g.s : ℝ) -
        (θ - i' * (I.plan.g.s : ℝ) + W.1.2 u) = g'.frame (X - T) 1 := by ring
    rw [hre]
    refine he1.trans ?_
    nlinarith

/-! ### The padding of the link coordinate maps -/

theorem norm_heightMap_le (I : Run P p S) (w : WorldKey) :
    ‖Output.heightMap I w‖ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have hx : ‖I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖ ≤
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖ :=
    (norm_le_pi_norm (I.plan.g.frame x) _).trans
      ((I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm x)
  have he : Output.heightMap I w x =
      (1 / (I.n : ℝ)) * I.plan.g.frame x (Gauges.transverse (Gauges.orientation w)) := rfl
  rw [he, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (I.n : ℝ))]
  calc 1 / (I.n : ℝ) * ‖I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖
      ≤ 1 / (I.n : ℝ) * (‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) * ‖x‖ := by ring

theorem norm_positionMap_le (I : Run P p S) (w : WorldKey) :
    ‖Output.positionMap I w‖ ≤
      (1 + (I.plan.g.s : ℝ)) * (‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ)) := by
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 := slope_pos I
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have hL := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm x
  have hx0 : ‖I.plan.g.frame x (Gauges.orientation w)‖ ≤
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖ :=
    (norm_le_pi_norm (I.plan.g.frame x) _).trans hL
  have hx1 : ‖I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖ ≤
      ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖ :=
    (norm_le_pi_norm (I.plan.g.frame x) _).trans hL
  have he : Output.positionMap I w x =
      (1 / (I.n : ℝ)) * (I.plan.g.frame x (Gauges.orientation w) -
        (I.plan.g.s : ℝ) * I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))) := rfl
  rw [he, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (I.n : ℝ))]
  have hsub : ‖I.plan.g.frame x (Gauges.orientation w) -
      (I.plan.g.s : ℝ) * I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖ ≤
      (1 + (I.plan.g.s : ℝ)) * (‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖) := by
    calc _ ≤ ‖I.plan.g.frame x (Gauges.orientation w)‖ +
          ‖(I.plan.g.s : ℝ) * I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖ :=
          norm_sub_le _ _
      _ = ‖I.plan.g.frame x (Gauges.orientation w)‖ +
          (I.plan.g.s : ℝ) * ‖I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖ := by
          rw [norm_mul, Real.norm_of_nonneg hs0.le]
      _ ≤ _ := by nlinarith [norm_nonneg (I.plan.g.frame x (Gauges.orientation w))]
  calc 1 / (I.n : ℝ) * ‖I.plan.g.frame x (Gauges.orientation w) -
        (I.plan.g.s : ℝ) * I.plan.g.frame x (Gauges.transverse (Gauges.orientation w))‖
      ≤ 1 / (I.n : ℝ) * ((1 + (I.plan.g.s : ℝ)) *
          (‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = _ := by ring

/-! ### Nonempty crossing classes -/

/-- In a world of orientation `o` with start `i' • period` whose walls all track, every link
class (any column `j`, any row) is nonempty. -/
theorem nonempty_crossing_of_tracking (I : Run P p S) (hI : Closure.Improvement.Side I)
    (kind : WorldKind) (o : Fin 2) (i' : ℤ) (h : Recipes.Primary.PhaseExact I o) (ω : I.Ω)
    (hW : ∀ (j : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω :
              ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (j : ℤ) (row : ℝ) :
    Nonempty (Links.Crossing I (Gauges.worldKey kind o (i' • I.periods o)) j row ω) := by
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hfine := hI.fine
  have hH := norm_heightMap_le I (Gauges.worldKey kind o (i' • I.periods o))
  have hP := norm_positionMap_le I (Gauges.worldKey kind o (i' • I.periods o))
  have hH0 := norm_nonneg (Output.heightMap I (Gauges.worldKey kind o (i' • I.periods o)))
  have hL0 : 0 ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) := by positivity
  have hPL : (1 + (I.plan.g.s : ℝ)) *
      (‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ)) ≤
      (1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000) :=
    mul_le_mul_of_nonneg_left hfine (by linarith)
  have hcol : Links.columnCoordinate I (Gauges.worldKey kind o (i' • I.periods o)) j =
      (j : ℝ) - i' := by
    rw [Links.columnCoordinate, Gauges.originColumn_worldKey_period]
  have h₀ := coordinateTracking_of_tracking I kind o i' h ω j (hW j)
  have h₁ := coordinateTracking_of_tracking I kind o i' h ω (j + 1) (hW (j + 1))
  push_cast at h₁
  refine Output.nonempty_crossing I _ j row ω
    (E := 2 * ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000))) h₀ h₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [hcol]
    nlinarith
  · rw [hcol]
    nlinarith
  · nlinarith

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **Almost surely every used link class is nonempty** (`UsedLink`, spelled out). -/
theorem ae_nonempty_crossings (I : Run P p S) (hPF : IsIIDWeights P F)
    (hI : Closure.Improvement.Side I) :
    ∀ᵐ ω ∂I.Q F, ∀ w j row,
      ((∃ o : Fin 2, ∃ i : ℤ, w = primaryKey o ∧ j = i ∧
          row = Recipes.Primary.primaryRow I i) ∨
        ∃ o side : Fin 2, ∃ i : ℤ, ∃ t : Fin 62, w = transitionKey I o side i ∧
          j = transitionStart side i + 1 + (t : ℕ) ∧
          row = transitionRow I side i j) →
      Nonempty (Links.Crossing I w j row ω) := by
  have hall : ∀ᵐ ω ∂I.Q F, ∀ (o : Fin 2) (kind : WorldKind) (i' : ℤ) (j : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω :
              ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey kind o (i' • I.periods o)) j ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
    rw [ae_all_iff]
    intro o
    rw [ae_all_iff]
    intro kind
    rw [ae_all_iff]
    intro i'
    exact ae_wall_tracking I hPF o kind (i' • I.periods o)
      (Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o)
  filter_upwards [hall] with ω hω w j row hused
  rcases hused with ⟨o, i, rfl, rfl, rfl⟩ | ⟨o, side, i, t, rfl, rfl, rfl⟩
  · have hk : primaryKey o = Gauges.worldKey WorldKind.primary o ((0 : ℤ) • I.periods o) := by
      rw [zero_smul]
      rfl
    rw [hk]
    exact nonempty_crossing_of_tracking I hI WorldKind.primary o 0
      (Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o) ω (hω o WorldKind.primary 0) _ _
  · rw [transitionKey_eq]
    exact nonempty_crossing_of_tracking I hI _ o i
      (Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o) ω (hω o _ i) _ _

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
