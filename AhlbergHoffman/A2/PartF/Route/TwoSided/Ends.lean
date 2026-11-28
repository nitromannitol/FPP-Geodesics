/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Basic
public import AhlbergHoffman.A2.PartF.Route.TwoSided.BasicSlopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# The reflected canonical families

Proof of `isCanonicalFamily_reflected`. With `H = gridHRefl` the grid
automorphism `(x₁, x₂) ↦ (-x₁, x₂)` and `Hc = PartA.configMap H` (`Basic`), the reflected family
`C'.G r ω x = H (C.G (Hs r) (Hc ω) (H x))` is the transport of the canonical family `C.G (Hs r)`
(slope `Hs r ∈ D`, closure of `D`) by the existing `PartA.isCanonicalFamily_map_configMap`; the
slope of the transported family is `(Hs r) ∘ H = r`. This file also holds the elementary lemmas on
the horizontal reflection used by the other files of `Ends*`: the reduction of the defining
equations of the exactness statement to `gridHRefl`, the measure preserving property of `Hc`, and the continuous
linear map `planeHL`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace TwoSidedAux

theorem gridHRefl_symm_apply (x : Vertex) : gridHRefl.symm x = (-x.1, x.2) := rfl

theorem gridHRefl_symm_eq (x : Vertex) : gridHRefl.symm x = gridHRefl x := rfl

theorem gridHRefl_add (x y : Vertex) : gridHRefl (x + y) = gridHRefl x + gridHRefl y := by
  refine Prod.ext ?_ ?_
  · simp [gridHRefl_apply]
    ring
  · simp [gridHRefl_apply]

theorem gridHRefl_sub (x y : Vertex) : gridHRefl (x - y) = gridHRefl x - gridHRefl y := by
  refine Prod.ext ?_ ?_
  · simp [gridHRefl_apply]
    ring
  · simp [gridHRefl_apply]

/-- The defining equations of `Hv`, `Hr`, `Hc` identify them with the horizontal reflection
of the grid. -/
theorem reflData_eq {Hv : Vertex → Vertex} (hHv : ∀ x, Hv x = (-x.1, x.2))
    {Hr : Ray → Ray} (hHr : ∀ g n, Hr g n = Hv (g n))
    {Hc : Config → Config}
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω))) :
    Hv = ⇑gridHRefl ∧ Hr = (fun g n => gridHRefl (g n)) ∧ Hc = PartA.configMap gridHRefl := by
  have hv : Hv = ⇑gridHRefl := funext fun x => hHv x
  refine ⟨hv, ?_, ?_⟩
  · funext g n
    rw [hHr, hv]
  · funext ω
    rw [hHc]
    exact reflectConfig_rotateConfig_rotateConfig ω

theorem measurePreserving_configMap_gridHRefl {P : Measure Config} (hP : AssumptionA2 P) :
    MeasurePreserving (PartA.configMap gridHRefl) P P := by
  have h : PartA.configMap gridHRefl = fun ω => AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)) :=
    funext fun ω => (reflectConfig_rotateConfig_rotateConfig ω).symm
  rw [h]
  exact hP.symmetric.2.comp (hP.symmetric.1.comp hP.symmetric.1)

/-- The horizontal reflection `planeH` of the plane as a continuous linear map. -/
noncomputable def planeHL : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := planeH
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp [planeH_apply_zero]
          ring
        · simp [planeH_apply_one]
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp [planeH_apply_zero]
        · simp [planeH_apply_one] }

theorem planeHL_apply (u : Plane) : planeHL u = planeH u := rfl

theorem toPlane_gridHRefl (z : Vertex) : toPlane (gridHRefl z) = planeH (toPlane z) :=
  (planeRefl_planeRot_planeRot_toPlane z).symm

theorem norm_planeH (u : Plane) : ‖planeH u‖ = ‖u‖ := by
  rw [planeH, ← reflL_eq_planeRefl, norm_reflL, PartA.norm_planeRot, PartA.norm_planeRot]

theorem comp_planeHL_Hs {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (r : Slope) :
    (Hs r).comp planeHL = r :=
  ContinuousLinearMap.ext fun u => by
    rw [ContinuousLinearMap.comp_apply, planeHL_apply, hHs, planeH_planeH]

end TwoSidedAux

open TwoSidedAux in
/-- **The reflected canonical families** are
canonical families. -/
theorem Route.F461 : Stmt.F461 := by
  intro P _ hP C hC Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G r hr
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  obtain ⟨hv, hr', hc⟩ := reflData_eq hHv hHr hHc
  have hD := (hC (Hs r) (Hs_mem_slopeSet hHs' P hP hr)).1
  have key := PartA.isCanonicalFamily_map_configMap gridHRefl gridHRefl_zero gridHRefl_add
    planeHL (fun z => by rw [planeHL_apply, ← toPlane_gridHRefl]; rfl)
    (fun z => by rw [gridHRefl_symm_eq, norm_toPlane_gridHRefl])
    (measurePreserving_configMap_gridHRefl hP) hD
  have e1 : C'.G r = fun ω x k =>
      gridHRefl (C.G (Hs r) (PartA.configMap gridHRefl ω) (gridHRefl.symm x) k) := by
    funext ω x k
    rw [hC'G, hr', hc, hv, gridHRefl_symm_eq]
  have key' : IsCanonicalFamily P (C'.G r) ((Hs r).comp planeHL) := by
    rw [e1]
    exact key
  rwa [comp_planeHL_Hs hHs'] at key'

end AhlbergHoffman.A2.PartF
