/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.PartB.CornerFlux.Assembly.Means

/-!
# Mean canonical cocycles

Replace each coordinate by a Borel version and
apply the stationary canonical cocycle mean theorem.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F110 (hF101 : Stmt.F101) : Stmt.F110 := by
  intro P _ hP C hC r hr z
  have hm := OneCornerCrossingAux.aemeasurable_canon_coordinate hC hr
  let B : Config → Cocycle := fun ω x y => (hm x y).mk (fun ω => C.B r ω x y) ω
  have hmeas : ∀ x y, Measurable (fun ω => B ω x y) :=
    fun x y => (hm x y).measurable_mk
  have heq : ∀ᵐ ω ∂P, ∀ x y, C.B r ω x y = B ω x y :=
    ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => (hm x y).ae_eq_mk
  have hdom : ∀ᵐ ω ∂P, ∀ x y, |B ω x y| ≤ (passageTime ω x y : ℝ) := by
    filter_upwards [heq, hF101 P hP hC hr] with ω he hc x y
    rw [← he x y]
    exact hc.2.1 x y
  have hB : ∀ᵐ ω ∂P, IsBusemann ω (C.G r ω 0) (B ω) := by
    filter_upwards [heq, (hC r hr).2] with ω he hb
    have he' : C.B r ω = B ω := funext fun x => funext fun y => he x y
    rw [← he']
    exact hb 0
  have hcov : ∀ w, ∀ᵐ ω ∂P, ∀ x y,
      B (latticeShift w ω) x y = B ω (x + w) (y + w) := by
    intro w
    filter_upwards [heq, (hP.ergodic.1 w).quasiMeasurePreserving.ae heq,
      hF101 P hP hC hr] with ω he hs hc x y
    rw [← hs x y, ← he (x + w) (y + w)]
    exact hc.2.2.2 w x y
  have hi := integrable_boundary_cocycle P hP B hdom hmeas 0 z
  have he : (fun ω => C.B r ω 0 z) =ᵐ[P] (fun ω => B ω 0 z) :=
    heq.mono fun ω h => h 0 z
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact integral_boundary_cocycle P hP (hC r hr).1 B hB hdom hmeas hcov z

end AhlbergHoffman.A2.PartF
