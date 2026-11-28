/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.GaugeCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowCrossing
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourCoordinates
import Mathlib.Tactic

/-! # The raw tunnel improvement under the completed coarse shift

* **Tunnel infima of translated roads** (`tunnelInfimum_shift_eq`). If two roads are the
  translates by `z` of two others, reindexed by `k₋, k₊` with clocks raised by `c₋, c₊`, then the
  tunnel class moves with them: occurrences shift by `k₋, k₊`, clock windows by `c₋, c₊`, the
  domain by `z`, and walks are translated. The center-label costs agree in environments differing
  by `Shape.shift z`, so the infima are equal.
* **The test data.** For `z' = z + relativeSite o d`, the labels of the test at `z'` are the
  shifted labels of the test at `z`. Center levels rise by `m₀` (`centerLevel_shiftLabel`), centers
  move by the road index shift, the center gauges agree (`interpolatedGauge_reindex`), and
  the polygon moves by `Δ` (`polygon_add_relativeSite`). With the covariance of the two roads and of
  the environment this gives the covariance of the improvement.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Tunnel infima of translated roads -/

section Tunnel

variable {Rm Rp Sm Sp : ParametrizedWalk} (z : ℤ × ℤ) {km kp cm cp : ℤ}
  (hvm : ∀ j, Rm.1.1 (j + km) = Sm.1.1 j + z) (hcm : ∀ t : ℝ, Rm.1.2 (t + km) = Sm.1.2 t + cm)
  (hvp : ∀ j, Rp.1.1 (j + kp) = Sp.1.1 j + z) (hcp : ∀ t : ℝ, Rp.1.2 (t + kp) = Sp.1.2 t + cp)

include hvm hcm hvp hcp in
/-- The translated tunnel path. -/
def shiftTunnelPath {a b c d : ℝ} {D : Set Plane} (q : TunnelPath Sm Sp a b c d D) :
    TunnelPath Rm Rp (a + cm) (b + cm) (c + cp) (d + cp) {x | x - toPlane z ∈ D} where
  leftOccurrence := q.leftOccurrence + km
  rightOccurrence := q.rightOccurrence + kp
  left_mem := by
    rw [hcm]
    exact ⟨by linarith [q.left_mem.1], by linarith [q.left_mem.2]⟩
  right_mem := by
    rw [hcp]
    exact ⟨by linarith [q.right_mem.1], by linarith [q.right_mem.2]⟩
  path := PilotReplacement.copyWalk (PilotReplacement.translateWalk z q.path)
    (Subtype.ext (by
      change walkPoint Sm q.leftOccurrence + toPlane z = walkPoint Rm (q.leftOccurrence + km)
      exact (Roads.walkPoint_reindex km z hvm _).symm))
    (Subtype.ext (by
      change walkPoint Sp q.rightOccurrence + toPlane z = walkPoint Rp (q.rightOccurrence + kp)
      exact (Roads.walkPoint_reindex kp z hvp _).symm))
  left_in := by
    change walkPoint Rm (q.leftOccurrence + km) - toPlane z ∈ D
    rw [Roads.walkPoint_reindex km z hvm, add_sub_cancel_right]
    exact q.left_in
  right_in := by
    change walkPoint Rp (q.rightOccurrence + kp) - toPlane z ∈ D
    rw [Roads.walkPoint_reindex kp z hvp, add_sub_cancel_right]
    exact q.right_in
  contained := fun i θ => by
    obtain ⟨i₀, -, hget⟩ := PilotReplacement.segments_get_translate z q.path _ _ i
    change Links.segmentPoint _ θ - toPlane z ∈ D
    rw [hget, PilotReplacement.segmentPoint_translate, add_sub_cancel_right]
    exact q.contained i₀ θ

include hvm hcm hvp hcp in
theorem centerLabelCost_shiftTunnelPath (h : Plane →L[ℝ] ℝ) (env : Config) (gm gp u₀ v₀ : ℝ)
    {a b c d : ℝ} {D : Set Plane} (q : TunnelPath Sm Sp a b c d D) :
    centerLabelCost h env Rm Rp gm gp (u₀ + km) (v₀ + kp)
        (shiftTunnelPath z hvm hcm hvp hcp q) =
      centerLabelCost h (Shape.shift z env) Sm Sp gm gp u₀ v₀ q := by
  have hpath : metricGraphWalkCost env (shiftTunnelPath z hvm hcm hvp hcp q).path =
      metricGraphWalkCost (Shape.shift z env) q.path :=
    (PilotReplacement.walkCost_copy env _ _ _).trans (PilotReplacement.walkCost_translate env z q.path)
  unfold centerLabelCost
  rw [hpath]
  change P2.rawOccurrenceCost h env Rm (u₀ + km) (q.leftOccurrence + km) +
      ((metricGraphWalkCost (Shape.shift z env) q.path : ℝ) -
        h (walkPoint Rp (q.rightOccurrence + kp) - walkPoint Rm (q.leftOccurrence + km))) +
      P2.rawOccurrenceCost h env Rp (q.rightOccurrence + kp) (v₀ + kp) + gm - gp = _
  rw [PilotReplacement.rawOccurrenceCost_reindex' h env km z hvm,
    PilotReplacement.rawOccurrenceCost_reindex' h env kp z hvp,
    Roads.walkPoint_reindex km z hvm, Roads.walkPoint_reindex kp z hvp]
  congr 2
  congr 1
  rw [show walkPoint Sp q.rightOccurrence + toPlane z - (walkPoint Sm q.leftOccurrence + toPlane z) =
    walkPoint Sp q.rightOccurrence - walkPoint Sm q.leftOccurrence by abel]

include hvm hcm hvp hcp in
theorem tunnelInfimum_shift_le (h : Plane →L[ℝ] ℝ) (env : Config) (gm gp u₀ v₀ a b c d : ℝ)
    (D : Set Plane) :
    tunnelInfimum h env Rm Rp gm gp (u₀ + km) (v₀ + kp) (a + cm) (b + cm) (c + cp) (d + cp)
        {x | x - toPlane z ∈ D} ≤
      tunnelInfimum h (Shape.shift z env) Sm Sp gm gp u₀ v₀ a b c d D :=
  le_iInf fun q => (tunnelInfimum_le h env Rm Rp gm gp _ _ (shiftTunnelPath z hvm hcm hvp hcp q)).trans
    (le_of_eq (by rw [centerLabelCost_shiftTunnelPath z hvm hcm hvp hcp]))

include hvm hcm hvp hcp in
/-- The path back. -/
def unshiftTunnelPath {a b c d : ℝ} {D : Set Plane}
    (q : TunnelPath Rm Rp (a + cm) (b + cm) (c + cp) (d + cp) {x | x - toPlane z ∈ D}) :
    TunnelPath Sm Sp a b c d D where
  leftOccurrence := q.leftOccurrence - km
  rightOccurrence := q.rightOccurrence - kp
  left_mem := by
    have h := hcm (q.leftOccurrence - km)
    rw [sub_add_cancel] at h
    have h1 := q.left_mem
    rw [h, Set.mem_Icc] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  right_mem := by
    have h := hcp (q.rightOccurrence - kp)
    rw [sub_add_cancel] at h
    have h1 := q.right_mem
    rw [h, Set.mem_Icc] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  path := PilotReplacement.copyWalk (PilotReplacement.translateWalk (-z) q.path)
    (Subtype.ext (by
      change walkPoint Rm q.leftOccurrence + toPlane (-z) = walkPoint Sm (q.leftOccurrence - km)
      have h := Roads.walkPoint_reindex km z hvm (q.leftOccurrence - km)
      rw [sub_add_cancel] at h
      rw [h, R418.toPlane_neg]
      abel))
    (Subtype.ext (by
      change walkPoint Rp q.rightOccurrence + toPlane (-z) = walkPoint Sp (q.rightOccurrence - kp)
      have h := Roads.walkPoint_reindex kp z hvp (q.rightOccurrence - kp)
      rw [sub_add_cancel] at h
      rw [h, R418.toPlane_neg]
      abel))
  left_in := by
    have h := Roads.walkPoint_reindex km z hvm (q.leftOccurrence - km)
    rw [sub_add_cancel] at h
    have h1 : walkPoint Rm q.leftOccurrence - toPlane z ∈ D := q.left_in
    rw [h, add_sub_cancel_right] at h1
    exact h1
  right_in := by
    have h := Roads.walkPoint_reindex kp z hvp (q.rightOccurrence - kp)
    rw [sub_add_cancel] at h
    have h1 : walkPoint Rp q.rightOccurrence - toPlane z ∈ D := q.right_in
    rw [h, add_sub_cancel_right] at h1
    exact h1
  contained := fun i θ => by
    obtain ⟨i₀, -, hget⟩ := PilotReplacement.segments_get_translate (-z) q.path _ _ i
    rw [hget, PilotReplacement.segmentPoint_translate, R418.toPlane_neg, ← sub_eq_add_neg]
    exact q.contained i₀ θ

include hvm hcm hvp hcp in
theorem centerLabelCost_unshiftTunnelPath (h : Plane →L[ℝ] ℝ) (env : Config) (gm gp u₀ v₀ : ℝ)
    {a b c d : ℝ} {D : Set Plane}
    (q : TunnelPath Rm Rp (a + cm) (b + cm) (c + cp) (d + cp) {x | x - toPlane z ∈ D}) :
    centerLabelCost h (Shape.shift z env) Sm Sp gm gp u₀ v₀ (unshiftTunnelPath z hvm hcm hvp hcp q) =
      centerLabelCost h env Rm Rp gm gp (u₀ + km) (v₀ + kp) q := by
  have hpath : metricGraphWalkCost (Shape.shift z env) (unshiftTunnelPath z hvm hcm hvp hcp q).path =
      metricGraphWalkCost env q.path := by
    refine (PilotReplacement.walkCost_copy _ _ _ _).trans
      ((PilotReplacement.walkCost_translate _ (-z) q.path).trans ?_)
    rw [Shape.shift_shift, add_neg_cancel, show Shape.shift 0 env = env by
      funext e; rw [Shape.shift_apply_apply, Bridge.edgeShift_zero]; rfl]
  unfold centerLabelCost
  rw [hpath]
  change P2.rawOccurrenceCost h (Shape.shift z env) Sm u₀ (q.leftOccurrence - km) +
      ((metricGraphWalkCost env q.path : ℝ) -
        h (walkPoint Sp (q.rightOccurrence - kp) - walkPoint Sm (q.leftOccurrence - km))) +
      P2.rawOccurrenceCost h (Shape.shift z env) Sp (q.rightOccurrence - kp) v₀ + gm - gp = _
  have hm := PilotReplacement.rawOccurrenceCost_reindex' h env km z hvm u₀ (q.leftOccurrence - km)
  have hp' := PilotReplacement.rawOccurrenceCost_reindex' h env kp z hvp (q.rightOccurrence - kp) v₀
  rw [sub_add_cancel] at hm hp'
  have hwm := Roads.walkPoint_reindex km z hvm (q.leftOccurrence - km)
  have hwp := Roads.walkPoint_reindex kp z hvp (q.rightOccurrence - kp)
  rw [sub_add_cancel] at hwm hwp
  rw [← hm, ← hp', hwm, hwp]
  congr 2
  congr 1
  rw [show walkPoint Sp (q.rightOccurrence - kp) + toPlane z - (walkPoint Sm (q.leftOccurrence - km) +
      toPlane z) = walkPoint Sp (q.rightOccurrence - kp) - walkPoint Sm (q.leftOccurrence - km) by abel]

include hvm hcm hvp hcp in
/-- **Tunnel infima of translated roads are equal.** -/
theorem tunnelInfimum_shift_eq (h : Plane →L[ℝ] ℝ) (env : Config) (gm gp u₀ v₀ a b c d : ℝ)
    (D : Set Plane) :
    tunnelInfimum h env Rm Rp gm gp (u₀ + km) (v₀ + kp) (a + cm) (b + cm) (c + cp) (d + cp)
        {x | x - toPlane z ∈ D} =
      tunnelInfimum h (Shape.shift z env) Sm Sp gm gp u₀ v₀ a b c d D :=
  le_antisymm (tunnelInfimum_shift_le z hvm hcm hvp hcp h env gm gp u₀ v₀ a b c d D)
    (le_iInf fun q => (tunnelInfimum_le h (Shape.shift z env) Sm Sp gm gp u₀ v₀
      (unshiftTunnelPath z hvm hcm hvp hcp q)).trans
      (le_of_eq (by rw [centerLabelCost_unshiftTunnelPath z hvm hcm hvp hcp])))

end Tunnel

/-! ### The test data under the shift -/

section TestData

variable (I : Run P p S) (o : Fin 2) (d : Site)

theorem siteVec_add (z z' : Site) : siteVec (z + z') = siteVec z + siteVec z' := by
  simp only [siteVec, siteCoord_add, Prod.mk_add_mk]

theorem shiftLabel_add (l : RoadLabel) (z z' : Site) :
    shiftLabel l (z + z') = shiftLabel (shiftLabel l z) z' := by
  by_cases h : l.family = 0
  · simp only [shiftLabel, siteVec_add, Prod.fst_add, Prod.snd_add, h, ite_true]
    congr 1
    ring
  · simp only [shiftLabel, siteVec_add, Prod.fst_add, Prod.snd_add, h, ite_false]
    congr 1
    ring

theorem siteVec_relativeSite :
    siteVec (RealizedAccess.relativeSite o d) = (siteCoord d o, siteCoord d (Gauges.transverse o)) := by
  simp only [siteVec, siteCoord_relativeSite, ite_true, one_ne_zero, ite_false]

theorem abFrame_siteDisplacement :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) =
      (siteCoord d 0 : ℝ) • Pi.single 0 1 + (siteCoord d 1 : ℝ) • Pi.single 1 1 := by
  unfold siteDisplacement
  rw [R418.toPlane_add, smul_add, map_add, PilotOutput.abFrame_zsmul_period,
    PilotOutput.abFrame_zsmul_period]

theorem abFrame_siteDisplacement_apply (o' : Fin 2) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) o' = siteCoord d o' := by
  rw [abFrame_siteDisplacement]
  fin_cases o' <;> simp

/-- **The polygon of the shifted test is the translated polygon.** -/
theorem polygon_add_relativeSite (ty : TestType) (z : Site) :
    RealizedAccess.polygon I o ty (z + RealizedAccess.relativeSite o d) =
      {x | x - toPlane (siteDisplacement I d) ∈ RealizedAccess.polygon I o ty z} := by
  have hξ : ∀ (x : Plane) (i : Fin 2),
      sourceFrame I o ((1 / (I.n : ℝ)) • (x - toPlane (siteDisplacement I d))) i =
        sourceFrame I o ((1 / (I.n : ℝ)) • x) i -
          sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) i := by
    intro x i
    rw [smul_sub, map_sub, Pi.sub_apply]
  have h0 : sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) 0 = siteCoord d o := by
    rw [PilotCorridors2.sourceFrame_eq_oriented, orientedFrame_zero, abFrame_siteDisplacement_apply]
  have h1 : sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (siteDisplacement I d)) 1 =
      siteCoord d (Gauges.transverse o) := by
    rw [PilotCorridors2.sourceFrame_eq_oriented, orientedFrame_one, abFrame_siteDisplacement_apply]
  ext x
  simp only [RealizedAccess.polygon, Set.mem_ofPred_eq, hξ, h0, h1, siteVec_add,
    siteVec_relativeSite, Prod.fst_add, Prod.snd_add]
  push_cast
  ring_nf

/-- **Center levels of the shifted label rise by `m₀`.** -/
theorem meshPoint_add_zsmul_world (x : Plane) (k : ℤ) (o' : Fin 2) :
    Gauges.meshPoint I (RealizedAccess.world o) (x + toPlane (k • I.periods o')) =
      Gauges.meshPoint I (RealizedAccess.world o) x +
        (if o' = o then ((k : ℝ), (0 : ℝ)) else ((0 : ℝ), (k : ℝ))) := by
  rw [meshPoint_add_zsmul_period,
    show Gauges.orientation (RealizedAccess.world o) = o from Gauges.orientation_worldKey _ _ _]
  fin_cases o <;> fin_cases o' <;> simp [Gauges.transverse]

/-- **Center levels of the shifted label rise by `m₀`.** -/
theorem centerLevel_shiftLabel (l : RoadLabel) (c : ℤ × ℤ) (ξ : I.Ω) :
    RealizedAccess.centerLevel I o (shiftLabel l (RealizedAccess.relativeSite o d))
        (c + siteVec (RealizedAccess.relativeSite o d)) ξ =
      RealizedAccess.centerLevel I o l c (completedCoarseShift I (RealizedAccess.world o) d ξ) +
        siteCoord (RealizedAccess.relativeSite o d) l.family := by
  have hdisp := displacement_shiftLabel I o d l ξ
  have hD : Gauges.displacement I (RealizedAccess.copy I o (shiftLabel l
      (RealizedAccess.relativeSite o d))) ξ =
      Gauges.displacement I (RealizedAccess.copy I o l)
        (completedCoarseShift I (RealizedAccess.world o) d ξ) + siteDisplacement I d +
        (-siteCoord (RealizedAccess.relativeSite o d) l.family) •
          I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o l)) := hdisp
  have how : Gauges.orientation (RealizedAccess.world o) = o := Gauges.orientation_worldKey _ _ _
  have hne : Gauges.transverse o ≠ o := PilotOutput.transverse_ne o
  have hfam : (shiftLabel l (RealizedAccess.relativeSite o d)).family = l.family := rfl
  unfold RealizedAccess.centerLevel
  simp only
  rw [hfam, hD, R418.toPlane_add, meshPoint_add_zsmul_world, R418.toPlane_add,
    meshPoint_add_siteDisplacement, how, copyOrientation_copy, siteVec_relativeSite,
    siteCoord_relativeSite]
  rcases l with ⟨fam, J⟩
  have hf : fam = 0 ∨ fam = 1 := by fin_cases fam <;> simp
  rcases hf with rfl | rfl
  · simp only [show ((0 : Fin 2) = 1) = False from by decide, ite_false, ite_true, Prod.fst_add]
    push_cast
    ring
  · simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false, ite_true, hne,
      Prod.snd_add]
    push_cast
    ring

end TestData

/-! ### The improvement -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The improvement of the test at `z + relativeSite o d` is the improvement of the test
at `z` after the shift**, almost surely at fixed phases, from the covariance of the roads, of the
marked gauges and of the environment. -/
theorem ae_improvement_ccs (I : Run P p S) (o : Fin 2) (d z : Site) (ty : TestType)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (h077 : ∀ ω : I.Ω, Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (h001 : ∀ l : RoadLabel, ∀ᵐ ω ∂I.Q F, PilotReplacement.RoadShiftRel
      (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) (withPhases I π ω))
      (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)))
      (siteDisplacement I d) (siteCoord (RealizedAccess.relativeSite o d) l.family))
    (h002 : ∀ (l : RoadLabel) (k : ℤ),
      (fun ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o l
        (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)) k) =ᵐ[I.Q F]
      fun ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o
        (shiftLabel l (RealizedAccess.relativeSite o d)) (withPhases I π ω)
        (k + siteCoord (RealizedAccess.relativeSite o d) l.family)) :
    (fun ω => RealizedAccess.improvement hPF hp hMoment hμ I o ty
        (z + RealizedAccess.relativeSite o d) (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.improvement hPF hp hMoment hμ I o ty z
        (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)) := by
  set w := RealizedAccess.world o with hw
  set Δ := siteDisplacement I d with hΔ
  set rd := RealizedAccess.relativeSite o d with hrd
  set lm := shiftLabel ty.incoming z with hlm
  set lp := shiftLabel ty.outgoing z with hlp
  have hlm' : shiftLabel ty.incoming (z + rd) = shiftLabel lm rd := shiftLabel_add _ _ _
  have hlp' : shiftLabel ty.outgoing (z + rd) = shiftLabel lp rd := shiftLabel_add _ _ _
  have hg : ∀ l : RoadLabel, ∀ᵐ ω ∂I.Q F, ∀ k : ℤ,
      RealizedAccess.markedGauge hPF hp hMoment hμ I o l (completedCoarseShift I w d (withPhases I π ω)) k =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel l rd) (withPhases I π ω)
          (k + siteCoord rd l.family) :=
    fun l => ae_all_iff.mpr fun k => h002 l k
  filter_upwards [h001 lm, h001 lp, hg lm, hg lp] with ω hrm hrp hgm hgp
  set ξ := withPhases I π ω with hξ
  obtain ⟨km, hvm, hcm⟩ := hrm
  obtain ⟨kp, hvp, hcp⟩ := hrp
  have henv : Gauges.environment I w (completedCoarseShift I w d ξ) =
      Shape.shift Δ (Gauges.environment I w ξ) := by
    rw [Shape.shift_apply]
    exact h077 ξ
  -- center levels, centers and center gauges
  have hinc : ty.inCell + siteVec (z + rd) = (ty.inCell + siteVec z) + siteVec rd := by
    rw [siteVec_add]; abel
  have houtc : ty.outCell + siteVec (z + rd) = (ty.outCell + siteVec z) + siteVec rd := by
    rw [siteVec_add]; abel
  have hlevm := centerLevel_shiftLabel I o d lm (ty.inCell + siteVec z) ξ
  have hlevp := centerLevel_shiftLabel I o d lp (ty.outCell + siteVec z) ξ
  have hcenm : RealizedAccess.center I o (shiftLabel lm rd) ((ty.inCell + siteVec z) + siteVec rd) ξ =
      RealizedAccess.center I o lm (ty.inCell + siteVec z) (completedCoarseShift I w d ξ) + km := by
    unfold RealizedAccess.center
    rw [hlevm]
    exact PilotReplacement.cutParameter_reindex km _ hcm _
  have hcenp : RealizedAccess.center I o (shiftLabel lp rd) ((ty.outCell + siteVec z) + siteVec rd) ξ =
      RealizedAccess.center I o lp (ty.outCell + siteVec z) (completedCoarseShift I w d ξ) + kp := by
    unfold RealizedAccess.center
    rw [hlevp]
    exact PilotReplacement.cutParameter_reindex kp _ hcp _
  have hgauge : ∀ (l : RoadLabel) (k : ℤ),
      (∀ j, (RealizedAccess.road I o (shiftLabel l rd) ξ).1.1 (j + k) =
        (RealizedAccess.road I o l (completedCoarseShift I w d ξ)).1.1 j + Δ) →
      (∀ t : ℝ, (RealizedAccess.road I o (shiftLabel l rd) ξ).1.2 (t + k) =
        (RealizedAccess.road I o l (completedCoarseShift I w d ξ)).1.2 t + siteCoord rd l.family) →
      (∀ K, RealizedAccess.markedGauge hPF hp hMoment hμ I o l (completedCoarseShift I w d ξ) K =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel l rd) ξ (K + siteCoord rd l.family)) →
      ∀ u : ℝ, RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel l rd) ξ (u + k) =
        RealizedAccess.gauge hPF hp hMoment hμ I o l (completedCoarseShift I w d ξ) u := by
    intro l k hv hc hmk u
    unfold RealizedAccess.gauge
    rw [PilotCoupling.interpolatedGauge_reindex I.f.h _ k Δ _ hv hc]
    change P2.interpolatedGauge I.f.h (Shape.shift Δ (Gauges.environment I w ξ)) _ _ u = _
    rw [← henv]
    congr 1
    funext K
    exact (hmk K).symm
  unfold RealizedAccess.improvement RealizedAccess.infimum
  dsimp only
  rw [hlm', hlp', hinc, houtc, hlevm, hlevp, hcenm, hcenp,
    hgauge lm km hvm hcm hgm, hgauge lp kp hvp hcp hgp, polygon_add_relativeSite I o d ty z]
  change -(tunnelInfimum I.f.h (Gauges.environment I w ξ) (RealizedAccess.road I o (shiftLabel lm rd) ξ)
      (RealizedAccess.road I o (shiftLabel lp rd) ξ) _ _ _ _ _ _ _ _ _).toReal / I.β = _
  rw [show RealizedAccess.centerLevel I o lm (ty.inCell + siteVec z) (completedCoarseShift I w d ξ) +
      (siteCoord rd lm.family : ℝ) - (ty.window : ℝ) =
      (RealizedAccess.centerLevel I o lm (ty.inCell + siteVec z) (completedCoarseShift I w d ξ) -
        ty.window) + (siteCoord rd lm.family : ℝ) by ring,
    show RealizedAccess.centerLevel I o lm (ty.inCell + siteVec z) (completedCoarseShift I w d ξ) +
      (siteCoord rd lm.family : ℝ) + (ty.window : ℝ) =
      (RealizedAccess.centerLevel I o lm (ty.inCell + siteVec z) (completedCoarseShift I w d ξ) +
        ty.window) + (siteCoord rd lm.family : ℝ) by ring,
    show RealizedAccess.centerLevel I o lp (ty.outCell + siteVec z) (completedCoarseShift I w d ξ) +
      (siteCoord rd lp.family : ℝ) - (ty.window : ℝ) =
      (RealizedAccess.centerLevel I o lp (ty.outCell + siteVec z) (completedCoarseShift I w d ξ) -
        ty.window) + (siteCoord rd lp.family : ℝ) by ring,
    show RealizedAccess.centerLevel I o lp (ty.outCell + siteVec z) (completedCoarseShift I w d ξ) +
      (siteCoord rd lp.family : ℝ) + (ty.window : ℝ) =
      (RealizedAccess.centerLevel I o lp (ty.outCell + siteVec z) (completedCoarseShift I w d ξ) +
        ty.window) + (siteCoord rd lp.family : ℝ) by ring,
    tunnelInfimum_shift_eq Δ hvm hcm hvp hcp, ← henv]
  rfl

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
