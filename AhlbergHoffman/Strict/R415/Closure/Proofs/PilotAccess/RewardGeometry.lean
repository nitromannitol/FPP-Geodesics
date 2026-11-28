/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardTransport
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardLocal
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.CostBoxes
import Mathlib.Tactic

/-! # The test polygon and the test cells

The polygon's source frame is the mesh frame of the access world (`sourceFrame_eq_comparisonFrame`:
the shear is symmetric, so it commutes with the axis swap of orientation one). A point within mesh
distance `ρ` of the polygon, with `ρ + 1 ≤ margin`, has its cell among the test cells
(`mem_testCells_of_near`). Hence, under `hmargin`, two samples agreeing on all phases and on the spatial
coordinates of the test cells agree near the window of a tracking road that attaches to the polygon
(`agreeNear_of_attachment`), and on the weights of the edges of any metric-graph path inside the polygon
(`env_agree_polygon`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The polygon's source frame is the mesh frame of the access world. -/
theorem sourceFrame_eq_comparisonFrame (I : Run P p S) (o : Fin 2) (v : Plane) :
    Closure.sourceFrame I o v = comparisonFrame I o v := by
  rcases Fin.exists_fin_two.mp ⟨o, rfl⟩ with rfl | rfl
  · rfl
  · funext i
    change Primary.swapCoordinates (Deterministic.Slots.networkFrame I.plan.g v) i =
      Deterministic.Slots.networkFrame (Primary.swapGeometry I.plan.g) v i
    have hs : 0 < 1 - (I.plan.g.s : ℝ) ^ 2 :=
      Deterministic.Slots.shear_den_pos _ (by exact_mod_cast I.plan.g.s_pos.le)
        (Deterministic.Slots.geometry_s_lt_real I.plan.g)
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change (1 - (I.plan.g.s : ℝ) ^ 2)⁻¹ * ((-(I.plan.g.s : ℝ)) * I.plan.g.frame v 0 +
          I.plan.g.frame v 1) =
        (1 - (I.plan.g.s : ℝ) ^ 2)⁻¹ * (I.plan.g.frame v 1 +
          (-(I.plan.g.s : ℝ)) * I.plan.g.frame v 0)
      ring
    · change (1 - (I.plan.g.s : ℝ) ^ 2)⁻¹ * (I.plan.g.frame v 0 +
          (-(I.plan.g.s : ℝ)) * I.plan.g.frame v 1) =
        (1 - (I.plan.g.s : ℝ) ^ 2)⁻¹ * ((-(I.plan.g.s : ℝ)) * I.plan.g.frame v 1 +
          I.plan.g.frame v 0)
      ring

/-- **Points near the polygon have test cells.** -/
theorem mem_testCells_of_near (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site)
    (ty : TestType) {X Y : Plane} (hX : X ∈ RealizedAccess.polygon I o ty z) {ρ : ℝ}
    (hρ : ρ + 1 ≤ D.margin) (hY : ∀ i, |meshV I o Y i - meshV I o X i| ≤ ρ) :
    (⌊meshV I o Y 0⌋, ⌊meshV I o Y 1⌋) ∈ RealizedAccess.testCells D I o ty z := by
  obtain ⟨hu, hv, hs1, hs2⟩ := hX
  have hξ : Closure.sourceFrame I o ((1 / (I.n : ℝ)) • X) = meshV I o X :=
    sourceFrame_eq_comparisonFrame I o _
  rw [hξ] at hu hv hs1 hs2
  set a := I.f.h (Output.outputDirection I.plan.g o)
  set b := I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o))
  have hY0 := abs_le.mp (hY 0)
  have hY1 := abs_le.mp (hY 1)
  have f0 := Int.floor_le (meshV I o Y 0)
  have f1 := Int.lt_floor_add_one (meshV I o Y 0)
  have f2 := Int.floor_le (meshV I o Y 1)
  have f3 := Int.lt_floor_add_one (meshV I o Y 1)
  set c0 := ⌊meshV I o Y 0⌋
  set c1 := ⌊meshV I o Y 1⌋
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hd0 : |(c0 : ℝ) - meshV I o X 0| ≤ ρ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 : |(c1 : ℝ) - meshV I o X 1| ≤ ρ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : (ρ + 1 : ℝ) ≤ (D.margin : ℝ) := hρ
  have hp0 := abs_le.mp (show |((c0 : ℝ) - meshV I o X 0) * a| ≤ (ρ + 1) * |a| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd0 (abs_nonneg a))
  have hp1 := abs_le.mp (show |((c1 : ℝ) - meshV I o X 1) * b| ≤ (ρ + 1) * |b| by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg b))
  have hma := mul_le_mul_of_nonneg_right (show ρ + 1 ≤ (D.margin : ℝ) + 2 by linarith)
    (abs_nonneg a)
  have hmb := mul_le_mul_of_nonneg_right (show ρ + 1 ≤ (D.margin : ℝ) + 2 by linarith)
    (abs_nonneg b)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_cellBox]
    have e0 : |(c0 : ℝ) - ((siteVec z).1 : ℝ)| ≤ ((ty.box + D.margin : ℕ) : ℝ) := by
      push_cast
      rw [abs_le]; constructor <;> linarith
    have e1 : |(c1 : ℝ) - ((siteVec z).2 : ℝ)| ≤ ((ty.box + D.margin : ℕ) : ℝ) := by
      push_cast
      rw [abs_le]; constructor <;> linarith
    constructor
    · exact_mod_cast e0
    · exact_mod_cast e1
  · show (ty.slabLow : ℝ) - ((D.margin : ℝ) + 2) * (|a| + |b|) ≤
      (((c0 - (siteVec z).1 : ℤ)) : ℝ) * a + (((c1 - (siteVec z).2 : ℤ)) : ℝ) * b
    push_cast
    nlinarith
  · show (((c0 - (siteVec z).1 : ℤ)) : ℝ) * a + (((c1 - (siteVec z).2 : ℤ)) : ℝ) * b ≤
      (ty.slabHigh : ℝ) + ((D.margin : ℝ) + 2) * (|a| + |b|)
    push_cast
    nlinarith

/-- Two samples agreeing on all phases and the spatial coordinates of the test cells. -/
def AgreeTest (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (ty : TestType)
    (x x' : I.Ω) : Prop :=
  (∀ k, x (phaseCoord I k) = x' (phaseCoord I k)) ∧
    ∀ q ∈ spatialSet I, RealizedAccess.cell I o q ∈ RealizedAccess.testCells D I o ty z →
      x q = x' q

theorem AgreeTest.symm {D : AccessDesign} {I : Run P p S} {o : Fin 2} {z : Site} {ty : TestType}
    {x x' : I.Ω} (h : AgreeTest D I o z ty x x') : AgreeTest D I o z ty x' x :=
  ⟨fun k => (h.1 k).symm, fun q hq hc => (h.2 q hq hc).symm⟩

theorem single_mem_unit (ℓ : RoadLabel) (i : Fin 2) :
    0 ≤ (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i ∧
      (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- **Agreement near the window of a road attaching to the polygon.** Under the margin, two samples
agreeing on all phases and on the test cells agree near the window of a tracking road which has a
point of its window in the polygon. -/
theorem agreeNear_of_attachment (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site)
    (ty : TestType) (hmargin : 8 * I.plan.H + 2 * ty.window + 100 ≤ D.margin) {ℓ : RoadLabel}
    {c : ℤ × ℤ} {x x' : I.Ω} (hag : AgreeTest D I o z ty x x')
    (htr : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (RealizedAccess.road I o ℓ x) u -
      toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) -
        (RealizedAccess.road I o ℓ x).1.2 u •
          Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ))‖ ≤ (I.plan.g.s : ℝ) / 1000)
    {u₀ : ℝ} (hu₀ : |(RealizedAccess.road I o ℓ x).1.2 u₀ - RealizedAccess.centerLevel I o ℓ c x| ≤
      ty.window)
    (hin : walkPoint (RealizedAccess.road I o ℓ x) u₀ ∈ RealizedAccess.polygon I o ty z) :
    AgreeNear I o ℓ c ((ty.window : ℝ) + 3) ((phasedRadius I : ℝ) + 21) x x' := by
  refine ⟨hag.1, fun q hq τ hτ hloc => hag.2 q hq ?_⟩
  rw [cell_eq_floor]
  refine mem_testCells_of_near D I o z ty hin (ρ := (phasedRadius I : ℝ) + 2 * ty.window + 25)
    ?_ fun i => ?_
  · have h : phasedRadius I + 2 * ty.window + 26 ≤ D.margin := by
      unfold phasedRadius
      omega
    have h' : ((phasedRadius I + 2 * ty.window + 26 : ℕ) : ℝ) ≤ D.margin := by exact_mod_cast h
    push_cast at h'
    linarith
  · have htc := (tracking_components I o (RealizedAccess.road I o ℓ x)
      (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)
      (Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ)) (labAxis ℓ)
      (comparisonFrame_copyDirection I o ℓ) _ htr u₀ i).trans (twice_tracking_radius_le I)
    have h1 := abs_le.mp (hloc i)
    have h2 := abs_le.mp htc
    have h3 := abs_le.mp hu₀
    have h4 := abs_le.mp hτ
    obtain ⟨e0, e1⟩ := single_mem_unit ℓ i
    have hd : |τ - (RealizedAccess.road I o ℓ x).1.2 u₀| ≤ 2 * ty.window + 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd' := abs_le.mp (show |(τ - (RealizedAccess.road I o ℓ x).1.2 u₀) *
        (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ 2 * ty.window + 3 by
      rw [abs_mul, abs_of_nonneg e0]
      calc |τ - (RealizedAccess.road I o ℓ x).1.2 u₀| *
            (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i
          ≤ (2 * ty.window + 3) * 1 := mul_le_mul hd e1 e0 (by positivity)
        _ = 2 * ty.window + 3 := mul_one _)
    change |meshV I o (Gauges.primitiveLocation I q) i -
      meshV I o (walkPoint (RealizedAccess.road I o ℓ x) u₀) i| ≤ _
    change |meshV I o (walkPoint (RealizedAccess.road I o ℓ x) u₀) i -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) i -
        (RealizedAccess.road I o ℓ x).1.2 u₀ *
          (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ 1 / 10 at htc
    rw [abs_le]
    constructor <;> nlinarith

/-- **The weights on the edges of a path inside the polygon agree.** -/
theorem env_agree_polygon (D : AccessDesign) (I : Run P p S) (hfine : Fine I) (o : Fin 2)
    (z : Site) (ty : TestType) (hmargin : 2 ≤ D.margin) {x x' : I.Ω}
    (hag : AgreeTest D I o z ty x x') {X Y : MetricGraphPoint} (path : MetricGraphWalk X Y)
    (hin : ∀ (i : Fin (Links.segments path).length) (θ : unitInterval),
      Links.segmentPoint ((Links.segments path).get i) θ ∈ RealizedAccess.polygon I o ty z) :
    ∀ e ∈ Closure.crossingEdges path,
      RealizedAccess.environment I o x e = RealizedAccess.environment I o x' e := by
  intro e he
  obtain ⟨a, b, hab, i, ha, hb⟩ := PilotGeometry.crossingEdge_endpoints path e he
  set X₀ := Links.segmentPoint ((Links.segments path).get i) 0
  have hmid : ‖Output.edgeMidpoint e - X₀‖ ≤ 1 := by
    rw [PilotReplacement.edgeMidpoint_eq e hab]
    have : (1 / 2 : ℝ) • (toPlane a + toPlane b) - X₀ =
        (1 / 2 : ℝ) • (toPlane a - X₀) + (1 / 2 : ℝ) • (toPlane b - X₀) := by
      rw [smul_sub, smul_sub, smul_add]
      module
    rw [this]
    calc ‖(1 / 2 : ℝ) • (toPlane a - X₀) + (1 / 2 : ℝ) • (toPlane b - X₀)‖
        ≤ ‖(1 / 2 : ℝ) • (toPlane a - X₀)‖ + ‖(1 / 2 : ℝ) • (toPlane b - X₀)‖ := norm_add_le _ _
      _ = (1 / 2) * ‖toPlane a - X₀‖ + (1 / 2) * ‖toPlane b - X₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 := by linarith
  apply hag.2 _ (envCoord_spatial I _ _ _)
  rw [cell_eq_floor, location_envCoord]
  refine mem_testCells_of_near D I o z ty (hin i 0) (ρ := 1 / 50) ?_ fun j => ?_
  · have : (2 : ℝ) ≤ D.margin := by exact_mod_cast hmargin
    linarith
  · have h := abs_meshV_le_fine I hfine o (Output.edgeMidpoint e - X₀) j
    rw [meshV_sub] at h
    exact h.trans (by linarith)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
