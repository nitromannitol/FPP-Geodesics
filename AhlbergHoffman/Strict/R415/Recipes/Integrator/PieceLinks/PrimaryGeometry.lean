module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.WallPartition
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Unmarked
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.WallGeometry
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseSteps

/-! # Both primary worlds in the (A,B) frame

These identities use the
actual wall labels and exact lattice phases; translated worlds are excluded.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open AhlbergHoffman.Strict.R415.Integrator Roads
open LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def primaryWorld (o : Fin 2) : WorldKey := Gauges.worldKey .primary o 0

/-- The two orientations use the same (A,B) frame, interchanging its axes. -/
def primaryFrame (I : Run P p S) (o : Fin 2) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  if o = 0 then networkFrame I.plan.g else (networkFrame I.plan.g).trans Primary.swapCoordinates

theorem primaryFrame_apply (I : Run P p S) (o : Fin 2) (x : Plane) :
    primaryFrame I o x = fun i => networkFrame I.plan.g x (if i = 0 then o else Gauges.transverse o) := by
  fin_cases o <;> ext i <;> fin_cases i <;> simp [primaryFrame, Primary.swapCoordinates, Gauges.transverse]

theorem primaryFrame_norm (I : Run P p S) (o : Fin 2) (x : Plane) :
    ‖primaryFrame I o x‖ ≤ 2 * ‖I.plan.g.frame x‖ := by
  rw [primaryFrame_apply]
  have he : ‖(fun i : Fin 2 => networkFrame I.plan.g x (if i = 0 then o else Gauges.transverse o))‖ =
      ‖networkFrame I.plan.g x‖ := by
    rw [Geometry.fin_two_norm, Geometry.fin_two_norm]
    fin_cases o <;> simp [Gauges.transverse, max_comm]
  rw [he]
  exact norm_networkFrame_le_two I.plan.g x

theorem primaryFrame_direction (I : Run P p S) (o : Fin 2) :
    primaryFrame I o (direction I o) = Pi.single 0 1 ∧
    primaryFrame I o (direction I (Gauges.transverse o)) = Pi.single 1 1 := by
  have h0 : direction I 0 = directionA I.plan.g := rfl
  have h1 : direction I 1 = directionB I.plan.g := rfl
  fin_cases o <;> constructor <;> rw [primaryFrame_apply] <;>
    ext i <;> fin_cases i <;>
    simp [Gauges.transverse, h0, h1, networkFrame_directionA, networkFrame_directionB]

theorem primary_coordinates (I : Run P p S) (o : Fin 2) (x : Plane) :
    Links.coordinates I (primaryWorld o) x =
      ((1 - (I.plan.g.s : ℝ)^2) * primaryFrame I o ((1 / (I.n : ℝ)) • x) 0,
        (I.plan.g.s : ℝ) * primaryFrame I o ((1 / (I.n : ℝ)) • x) 0 +
          primaryFrame I o ((1 / (I.n : ℝ)) • x) 1) := by
  have hd := (geometry_d_pos I).ne'
  let y := (1 / (I.n : ℝ)) • x
  have hz : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]
  simp only [primaryWorld, Links.coordinates, Gauges.origin_worldKey,
    Gauges.orientation_worldKey, hz, sub_zero, primaryFrame_apply]
  fin_cases o
  · change (I.plan.g.frame y 0 - (I.plan.g.s : ℝ) * I.plan.g.frame y 1, I.plan.g.frame y 1) =
      ((1 - (I.plan.g.s : ℝ)^2) * networkFrame I.plan.g y 0,
        (I.plan.g.s : ℝ) * networkFrame I.plan.g y 0 + networkFrame I.plan.g y 1)
    rw [networkFrame_zero I y, networkFrame_one I y]
    apply Prod.ext <;> dsimp only <;> field_simp
    ring
  · change (I.plan.g.frame y 1 - (I.plan.g.s : ℝ) * I.plan.g.frame y 0, I.plan.g.frame y 0) =
      ((1 - (I.plan.g.s : ℝ)^2) * networkFrame I.plan.g y 1,
        (I.plan.g.s : ℝ) * networkFrame I.plan.g y 1 + networkFrame I.plan.g y 0)
    rw [networkFrame_zero I y, networkFrame_one I y]
    apply Prod.ext <;> dsimp only <;> field_simp
    ring

theorem primary_displacement (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    primaryFrame I o ((1 / (I.n : ℝ)) • toPlane
      (Gauges.displacement I (Gauges.wallCopy I (primaryWorld o) j) ω)) =
        (j : ℝ) • Pi.single 0 1 +
          Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I (primaryWorld o) j) ω) • Pi.single 1 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by positivity
  rw [Gauges.displacement, R418.toPlane_add, nominalOrigin_wallCopy,
    copyOrientation_wallCopy]
  simp only [primaryWorld, Gauges.orientation_worldKey]
  rw [
    R418.toPlane_zsmul, LocalComparison.offsetVector_toPlane I hdiv,
    periods_toPlane, periods_toPlane]
  simp only [smul_add, smul_smul, map_add, map_smul, primaryFrame_direction,
    one_div]
  congr 1 <;> congr 1 <;> field_simp

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
