/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Family
import Mathlib.Tactic

/-! # Countable coding of the tunnel infimum

A tunnel path is described by its two attachment occurrences and its finite list of edge
traversals; the code (integer parts and oriented edges) is countable and the fractions form a
compact space (`LinkCoding.Code`, `LinkCoding.Fractions`). With the window conditions written as
`|clock − center| ≤ W` the admissibility of the finite data is a closed condition that does not
depend on the sample (`isClosed_admissibleTunnel`), so the tunnel infimum is the infimum over codes
of a constrained minimum of a continuous cost on a compact set (`tunnelInfimum_eq_iInf_codes`: every
eligible code's optimum is an actual path, `pathOfCode`; every path is dominated by its own code,
`codeOfPath`). Each constrained minimum is measurable (`LinkCoding.measurable_constrainedMinimum_family`),
hence `measurable_infimum`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

/-! ### The closed admissibility condition -/

/-- Tunnel admissibility of finite data: two window clock deviations, the attachment points and
the ordered segment endpoints. -/
def AdmissibleTunnel (W : ℝ) (D : Set Plane) {n : ℕ} (d : RouteState n) : Prop :=
  |d.1.1| ≤ W ∧ |d.1.2| ≤ W ∧ Joined d.2.1.1 d.2.1.2 (stateSegments d) ∧
    d.2.1.1 ∈ D ∧ d.2.1.2 ∈ D ∧
    ∀ (i : Fin n) (θ : unitInterval), Links.segmentPoint (d.2.2 i) θ ∈ D

theorem isClosed_admissibleTunnel (W : ℝ) {D : Set Plane} (hD : IsClosed D) (n : ℕ) :
    IsClosed {d : RouteState n | AdmissibleTunnel W D d} := by
  have hp (i : Fin n) (θ : unitInterval) :
      Continuous (fun d : RouteState n => Links.segmentPoint (d.2.2 i) θ) := by
    unfold Links.segmentPoint
    fun_prop
  have hwL : IsClosed {d : RouteState n | |d.1.1| ≤ W} := isClosed_le (by fun_prop) continuous_const
  have hwR : IsClosed {d : RouteState n | |d.1.2| ≤ W} := isClosed_le (by fun_prop) continuous_const
  have hj : IsClosed {d : RouteState n | Joined d.2.1.1 d.2.1.2 (stateSegments d)} :=
    isClosed_joined.preimage (show Continuous (fun d : RouteState n => (d.2.1, d.2.2)) by fun_prop)
  have hl : IsClosed {d : RouteState n | d.2.1.1 ∈ D} :=
    hD.preimage (show Continuous (fun d : RouteState n => d.2.1.1) by fun_prop)
  have hr : IsClosed {d : RouteState n | d.2.1.2 ∈ D} :=
    hD.preimage (show Continuous (fun d : RouteState n => d.2.1.2) by fun_prop)
  have hc : IsClosed {d : RouteState n | ∀ (i : Fin n) (θ : unitInterval),
      Links.segmentPoint (d.2.2 i) θ ∈ D} :=
    isClosed_setOf_forall _ fun i => isClosed_setOf_forall _ fun θ => hD.preimage (hp i θ)
  exact hwL.inter (hwR.inter (hj.inter (hl.inter (hr.inter hc))))

/-- The finite data of a code and fractions. -/
def tunnelState (Rm Rp : ParametrizedWalk) (am ap : ℝ) (q : Code) (t : Fractions q) :
    RouteState q.2.2.1 :=
  ((Rm.1.2 (leftOccurrence q t) - am, Rp.1.2 (rightOccurrence q t) - ap),
    (walkPoint Rm (leftOccurrence q t), walkPoint Rp (rightOccurrence q t)),
    fun i => ((StepDescription.start (q.2.2.2 i, t.2.2 i)).val,
      (StepDescription.finish (q.2.2.2 i, t.2.2 i)).val))

theorem continuous_tunnelState (Rm Rp : ParametrizedWalk) (am ap : ℝ) (q : Code) :
    Continuous (tunnelState Rm Rp am ap q) := by
  have hl : Continuous (leftOccurrence q) := by unfold leftOccurrence; fun_prop
  have hr : Continuous (rightOccurrence q) := by unfold rightOccurrence; fun_prop
  have hcL := (Rm.1.2.continuous.comp hl).sub (continuous_const (y := am))
  have hcR := (Rp.1.2.continuous.comp hr).sub (continuous_const (y := ap))
  have hx := (continuous_walkPoint Rm).comp hl
  have hy := (continuous_walkPoint Rp).comp hr
  have hs : Continuous (fun t : Fractions q => fun i =>
      ((StepDescription.start (q.2.2.2 i, t.2.2 i)).val,
        (StepDescription.finish (q.2.2.2 i, t.2.2 i)).val)) := by
    apply continuous_pi
    intro i
    unfold StepDescription.start StepDescription.finish edgePoint
    fun_prop
  exact (hcL.prodMk hcR).prodMk ((hx.prodMk hy).prodMk hs)

theorem stateSegments_tunnelState (Rm Rp : ParametrizedWalk) (am ap : ℝ) (q : Code)
    (t : Fractions q) :
    stateSegments (tunnelState Rm Rp am ap q t) =
      (steps q t).map (fun s => (s.start.val, s.finish.val)) := by
  rw [steps, List.map_ofFn]
  rfl

/-- One continuous constraint function for a fixed code. -/
def tunnelConstraint (W : ℝ) (D : Set Plane) (Rm Rp : ParametrizedWalk) (am ap : ℝ) (q : Code) :
    C(Fractions q, ℝ) :=
  ⟨fun t => closedSetTest {d : RouteState q.2.2.1 | AdmissibleTunnel W D d}
      (tunnelState Rm Rp am ap q t),
    (continuous_closedSetTest _).comp (continuous_tunnelState Rm Rp am ap q)⟩

theorem tunnelConstraint_eq_zero_iff (W : ℝ) {D : Set Plane} (hD : IsClosed D)
    (Rm Rp : ParametrizedWalk) (am ap : ℝ) (q : Code) (t : Fractions q) :
    tunnelConstraint W D Rm Rp am ap q t = 0 ↔ AdmissibleTunnel W D (tunnelState Rm Rp am ap q t) :=
  closedSetTest_eq_zero_iff _ (isClosed_admissibleTunnel W hD _) _

/-! ### The cost of a code -/

/-- The center-label cost of a code and fractions. -/
def tunnelObjective (h : Plane →L[ℝ] ℝ) (env : Config) (Rm Rp : ParametrizedWalk)
    (gm gp u₀ v₀ : ℝ) (q : Code) (t : Fractions q) : ℝ :=
  P2.rawOccurrenceCost h env Rm u₀ (leftOccurrence q t) +
    (((((steps q t).map (fun s => s.cost env)).sum : ℝ≥0) : ℝ) -
      h (walkPoint Rp (rightOccurrence q t) - walkPoint Rm (leftOccurrence q t))) +
    P2.rawOccurrenceCost h env Rp (rightOccurrence q t) v₀ + gm - gp

theorem continuous_tunnelObjective (h : Plane →L[ℝ] ℝ) (env : Config) (Rm Rp : ParametrizedWalk)
    (gm gp u₀ v₀ : ℝ) (q : Code) :
    Continuous (tunnelObjective h env Rm Rp gm gp u₀ v₀ q) := by
  have hl : Continuous (leftOccurrence q) := by unfold leftOccurrence; fun_prop
  have hr : Continuous (rightOccurrence q) := by unfold rightOccurrence; fun_prop
  have hsum : Continuous (fun t : Fractions q =>
      ((((steps q t).map (fun s => s.cost env)).sum : ℝ≥0) : ℝ)) := by
    simp_rw [steps_cost_eq]
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hcL := continuous_signedOccurrencePrimitive h env Rm
  have hcR := continuous_signedOccurrencePrimitive h env Rp
  have hlin := h.continuous.comp
    (((continuous_walkPoint Rp).comp hr).sub ((continuous_walkPoint Rm).comp hl))
  unfold tunnelObjective P2.rawOccurrenceCost
  exact ((((((hcL.comp hl).sub continuous_const).add (hsum.sub hlin)).add
    (continuous_const.sub (hcR.comp hr))).add continuous_const).sub continuous_const)

/-- The continuous cost of a code. -/
def tunnelCostMap (h : Plane →L[ℝ] ℝ) (env : Config) (Rm Rp : ParametrizedWalk)
    (gm gp u₀ v₀ : ℝ) (q : Code) : C(Fractions q, ℝ) :=
  ⟨tunnelObjective h env Rm Rp gm gp u₀ v₀ q, continuous_tunnelObjective h env Rm Rp gm gp u₀ v₀ q⟩

/-! ### Codes and paths -/

section Paths

variable {W : ℝ} {D : Set Plane} {Rm Rp : ParametrizedWalk} {am ap : ℝ}

/-- An eligible code with admissible fractions is an actual tunnel path. -/
def pathOfCode (q : Code) (t : Fractions q)
    (hadm : AdmissibleTunnel W D (tunnelState Rm Rp am ap q t)) :
    TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D where
  leftOccurrence := leftOccurrence q t
  rightOccurrence := rightOccurrence q t
  left_mem := by
    have h : -W ≤ Rm.1.2 (leftOccurrence q t) - am ∧ Rm.1.2 (leftOccurrence q t) - am ≤ W :=
      abs_le.mp hadm.1
    constructor <;> linarith [h.1, h.2]
  right_mem := by
    have h : -W ≤ Rp.1.2 (rightOccurrence q t) - ap ∧ Rp.1.2 (rightOccurrence q t) - ap ≤ W :=
      abs_le.mp hadm.2.1
    constructor <;> linarith [h.1, h.2]
  path := realize (steps q t) ((joined_iff_compatible (x := Roads.walkPointGraph Rm _)
    (y := Roads.walkPointGraph Rp _) (steps q t)).mp
      (by rw [← stateSegments_tunnelState Rm Rp am ap q t]; exact hadm.2.2.1))
  left_in := hadm.2.2.2.1
  right_in := hadm.2.2.2.2.1
  contained := by
    intro i θ
    have hseg : Links.segments (realize (steps q t) ((joined_iff_compatible
        (x := Roads.walkPointGraph Rm (leftOccurrence q t))
        (y := Roads.walkPointGraph Rp (rightOccurrence q t)) (steps q t)).mp
          (by rw [← stateSegments_tunnelState Rm Rp am ap q t]; exact hadm.2.2.1))) =
        List.ofFn (tunnelState Rm Rp am ap q t).2.2 := by
      rw [segments_realize, ← stateSegments_tunnelState Rm Rp am ap q t]
      rfl
    rw [get_eq_ofFn hseg i]
    exact hadm.2.2.2.2.2 _ θ

theorem centerLabelCost_pathOfCode (h : Plane →L[ℝ] ℝ) (env : Config) (gm gp u₀ v₀ : ℝ)
    (q : Code) (t : Fractions q) (hadm : AdmissibleTunnel W D (tunnelState Rm Rp am ap q t)) :
    centerLabelCost h env Rm Rp gm gp u₀ v₀ (pathOfCode q t hadm) =
      tunnelObjective h env Rm Rp gm gp u₀ v₀ q t := by
  simp only [centerLabelCost, pathOfCode, cost_realize, tunnelObjective]

/-- The code of a tunnel path. -/
def codeOfPath (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) : Code :=
  (⌊π.leftOccurrence⌋, ⌊π.rightOccurrence⌋,
    ⟨(describe π.path).length, fun i => ((describe π.path).get i).1⟩)

/-- The fractions of a tunnel path. -/
def fractionsOfPath (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) :
    Fractions (codeOfPath π) :=
  (⟨π.leftOccurrence - (⌊π.leftOccurrence⌋ : ℤ), Roads.occurrenceFraction_nonneg _,
      Roads.occurrenceFraction_le_one _⟩,
    ⟨π.rightOccurrence - (⌊π.rightOccurrence⌋ : ℤ), Roads.occurrenceFraction_nonneg _,
      Roads.occurrenceFraction_le_one _⟩,
    fun i => ((describe π.path).get i).2)

theorem leftOccurrence_codeOfPath (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) :
    leftOccurrence (codeOfPath π) (fractionsOfPath π) = π.leftOccurrence := by
  dsimp only [leftOccurrence, codeOfPath, fractionsOfPath]
  ring

theorem rightOccurrence_codeOfPath (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) :
    rightOccurrence (codeOfPath π) (fractionsOfPath π) = π.rightOccurrence := by
  dsimp only [rightOccurrence, codeOfPath, fractionsOfPath]
  ring

theorem steps_codeOfPath (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) :
    steps (codeOfPath π) (fractionsOfPath π) = describe π.path :=
  List.ofFn_get (describe π.path)

theorem admissible_codeOfPath (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) :
    AdmissibleTunnel W D (tunnelState Rm Rp am ap (codeOfPath π) (fractionsOfPath π)) := by
  have he : List.ofFn (tunnelState Rm Rp am ap (codeOfPath π) (fractionsOfPath π)).2.2 =
      Links.segments π.path := by
    rw [← stateSegments, stateSegments_tunnelState, steps_codeOfPath, segments_describe]
  have hn : (codeOfPath π).2.2.1 = (Links.segments π.path).length := by
    simpa only [List.length_ofFn] using congrArg List.length he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change |Rm.1.2 (leftOccurrence (codeOfPath π) (fractionsOfPath π)) - am| ≤ W
    rw [leftOccurrence_codeOfPath, abs_le]
    constructor <;> linarith [π.left_mem.1, π.left_mem.2]
  · change |Rp.1.2 (rightOccurrence (codeOfPath π) (fractionsOfPath π)) - ap| ≤ W
    rw [rightOccurrence_codeOfPath, abs_le]
    constructor <;> linarith [π.right_mem.1, π.right_mem.2]
  · change Joined (walkPoint Rm (leftOccurrence (codeOfPath π) (fractionsOfPath π)))
      (walkPoint Rp (rightOccurrence (codeOfPath π) (fractionsOfPath π)))
      (List.ofFn (tunnelState Rm Rp am ap (codeOfPath π) (fractionsOfPath π)).2.2)
    rw [he, leftOccurrence_codeOfPath, rightOccurrence_codeOfPath, ← segments_describe π.path]
    exact (joined_iff_compatible _).mpr (compatible_describe π.path)
  · change walkPoint Rm (leftOccurrence (codeOfPath π) (fractionsOfPath π)) ∈ D
    rw [leftOccurrence_codeOfPath]
    exact π.left_in
  · change walkPoint Rp (rightOccurrence (codeOfPath π) (fractionsOfPath π)) ∈ D
    rw [rightOccurrence_codeOfPath]
    exact π.right_in
  · intro i θ
    have hv : (tunnelState Rm Rp am ap (codeOfPath π) (fractionsOfPath π)).2.2 i =
        (Links.segments π.path).get (Fin.cast hn i) :=
      (get_eq_ofFn he.symm (Fin.cast hn i)).symm
    rw [hv]
    exact π.contained (Fin.cast hn i) θ

theorem objective_codeOfPath (h : Plane →L[ℝ] ℝ) (env : Config) (gm gp u₀ v₀ : ℝ)
    (π : TunnelPath Rm Rp (am - W) (am + W) (ap - W) (ap + W) D) :
    tunnelObjective h env Rm Rp gm gp u₀ v₀ (codeOfPath π) (fractionsOfPath π) =
      centerLabelCost h env Rm Rp gm gp u₀ v₀ π := by
  simp only [tunnelObjective, centerLabelCost, leftOccurrence_codeOfPath,
    rightOccurrence_codeOfPath, steps_codeOfPath, cost_describe]

end Paths

/-- **The tunnel infimum is the infimum over codes of constrained minima.** -/
theorem tunnelInfimum_eq_iInf_codes (h : Plane →L[ℝ] ℝ) (env : Config) (Rm Rp : ParametrizedWalk)
    (gm gp u₀ v₀ am ap W : ℝ) {D : Set Plane} (hD : IsClosed D) :
    tunnelInfimum h env Rm Rp gm gp u₀ v₀ (am - W) (am + W) (ap - W) (ap + W) D =
      ⨅ q : Code, constrainedMinimum (tunnelConstraint W D Rm Rp am ap q)
        (tunnelCostMap h env Rm Rp gm gp u₀ v₀ q) := by
  apply le_antisymm
  · refine le_iInf fun q => ?_
    by_cases hq : ∃ t, tunnelConstraint W D Rm Rp am ap q t = 0
    · obtain ⟨t, ht, heq, _⟩ := constrainedMinimum_attained _ _ hq
      rw [heq]
      have hadm := (tunnelConstraint_eq_zero_iff W hD Rm Rp am ap q t).mp ht
      refine (tunnelInfimum_le h env Rm Rp gm gp u₀ v₀ (pathOfCode q t hadm)).trans_eq ?_
      rw [centerLabelCost_pathOfCode]
      rfl
    · rw [constrainedMinimum_empty _ _ hq]
      exact le_top
  · refine le_iInf fun π => ?_
    have hc : tunnelConstraint W D Rm Rp am ap (codeOfPath π) (fractionsOfPath π) = 0 :=
      (tunnelConstraint_eq_zero_iff W hD Rm Rp am ap _ _).mpr (admissible_codeOfPath π)
    refine (iInf_le _ (codeOfPath π)).trans ?_
    refine (iInf_le (fun y : {x : Fractions (codeOfPath π) //
        tunnelConstraint W D Rm Rp am ap (codeOfPath π) x = 0} =>
      ((tunnelCostMap h env Rm Rp gm gp u₀ v₀ (codeOfPath π) y : ℝ) : EReal))
      ⟨fractionsOfPath π, hc⟩).trans_eq ?_
    change ((tunnelObjective h env Rm Rp gm gp u₀ v₀ (codeOfPath π) (fractionsOfPath π) : ℝ) :
      EReal) = _
    rw [objective_codeOfPath]

/-! ### Measurability -/

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem isClosed_polygon (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) :
    IsClosed (RealizedAccess.polygon I o ty z) := by
  have hξ : Continuous (fun x : Plane => sourceFrame I o ((1 / (I.n : ℝ)) • x)) :=
    (sourceFrame I o).continuous.comp (continuous_const_smul _)
  have hu : Continuous (fun x : Plane => sourceFrame I o ((1 / (I.n : ℝ)) • x) 0 - (siteVec z).1) :=
    ((continuous_apply 0).comp hξ).sub continuous_const
  have hv : Continuous (fun x : Plane => sourceFrame I o ((1 / (I.n : ℝ)) • x) 1 - (siteVec z).2) :=
    ((continuous_apply 1).comp hξ).sub continuous_const
  have hs : Continuous (fun x : Plane =>
      (sourceFrame I o ((1 / (I.n : ℝ)) • x) 0 - (siteVec z).1) *
          I.f.h (Output.outputDirection I.plan.g o) +
        (sourceFrame I o ((1 / (I.n : ℝ)) • x) 1 - (siteVec z).2) *
          I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o))) :=
    (hu.mul continuous_const).add (hv.mul continuous_const)
  exact (isClosed_le hu.abs continuous_const).inter ((isClosed_le hv.abs continuous_const).inter
    ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const)))

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_center' (I : Run P p S) (o : Fin 2) (l : RoadLabel) (c : ℤ × ℤ) :
    Measurable (RealizedAccess.center I o l c) :=
  P1.measurable_cutParameter.comp ((measurable_road' I o l).prodMk (measurable_centerLevel I o l c))

/-- **The tunnel infimum is measurable.** -/
theorem measurable_infimum (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site) :
    Measurable (RealizedAccess.infimum hPF hp hMoment hμ I o ty z) := by
  set lm := shiftLabel ty.incoming z
  set lp := shiftLabel ty.outgoing z
  set cIn := ty.inCell + siteVec z
  set cOut := ty.outCell + siteVec z
  have hRm := measurable_road' I o lm
  have hRp := measurable_road' I o lp
  have hcm := measurable_center' I o lm cIn
  have hcp := measurable_center' I o lp cOut
  have ham := measurable_centerLevel I o lm cIn
  have hap := measurable_centerLevel I o lp cOut
  have henv : Measurable (RealizedAccess.environment I o) := PilotPrimary.measurable_env I _
  have heq : RealizedAccess.infimum hPF hp hMoment hμ I o ty z = fun ω =>
      ⨅ q : Code, constrainedMinimum
        (tunnelConstraint (ty.window : ℝ) (RealizedAccess.polygon I o ty z)
          (RealizedAccess.road I o lm ω) (RealizedAccess.road I o lp ω)
          (RealizedAccess.centerLevel I o lm cIn ω) (RealizedAccess.centerLevel I o lp cOut ω) q)
        (tunnelCostMap I.f.h (RealizedAccess.environment I o ω) (RealizedAccess.road I o lm ω)
          (RealizedAccess.road I o lp ω)
          (RealizedAccess.gauge hPF hp hMoment hμ I o lm ω (RealizedAccess.center I o lm cIn ω))
          (RealizedAccess.gauge hPF hp hMoment hμ I o lp ω (RealizedAccess.center I o lp cOut ω))
          (RealizedAccess.center I o lm cIn ω) (RealizedAccess.center I o lp cOut ω) q) := by
    funext ω
    exact tunnelInfimum_eq_iInf_codes _ _ _ _ _ _ _ _ _ _ _ (isClosed_polygon I o ty z)
  rw [heq]
  refine Measurable.iInf fun q => measurable_constrainedMinimum_family _ _ (fun t => ?_) (fun t => ?_)
  · -- the constraint at fixed fractions
    have hst : Measurable (fun ω => tunnelState (RealizedAccess.road I o lm ω)
        (RealizedAccess.road I o lp ω) (RealizedAccess.centerLevel I o lm cIn ω)
        (RealizedAccess.centerLevel I o lp cOut ω) q t) := by
      have hcL := (Primary.measurable_clock hRm (measurable_const (a := leftOccurrence q t))).sub ham
      have hcR := (Primary.measurable_clock hRp (measurable_const (a := rightOccurrence q t))).sub hap
      have hx := P1.measurable_walkPoint.comp (hRm.prodMk (measurable_const (a := leftOccurrence q t)))
      have hy := P1.measurable_walkPoint.comp (hRp.prodMk (measurable_const (a := rightOccurrence q t)))
      exact (hcL.prodMk hcR).prodMk ((hx.prodMk hy).prodMk measurable_const)
    exact (continuous_closedSetTest _).measurable.comp hst
  · -- the cost at fixed fractions
    have hl : Measurable (fun _ : I.Ω => leftOccurrence q t) := measurable_const
    have hr : Measurable (fun _ : I.Ω => rightOccurrence q t) := measurable_const
    have hsum : Measurable (fun ω : I.Ω =>
        ((((steps q t).map (fun s => s.cost (RealizedAccess.environment I o ω))).sum : ℝ≥0) : ℝ)) := by
      simp_rw [steps_cost_eq]
      apply Finset.measurable_sum
      intro i _
      exact measurable_const.mul (measurable_coe_nnreal_real.comp ((measurable_pi_apply _).comp henv))
    have hlin : Measurable (fun ω : I.Ω => I.f.h
        (walkPoint (RealizedAccess.road I o lp ω) (rightOccurrence q t) -
          walkPoint (RealizedAccess.road I o lm ω) (leftOccurrence q t))) := by
      simp only [map_sub]
      exact (Primary.measurable_form_walkPoint I.f.h hRp hr).sub
        (Primary.measurable_form_walkPoint I.f.h hRm hl)
    change Measurable (fun ω => tunnelObjective I.f.h (RealizedAccess.environment I o ω)
      (RealizedAccess.road I o lm ω) (RealizedAccess.road I o lp ω)
      (RealizedAccess.gauge hPF hp hMoment hμ I o lm ω (RealizedAccess.center I o lm cIn ω))
      (RealizedAccess.gauge hPF hp hMoment hμ I o lp ω (RealizedAccess.center I o lp cOut ω))
      (RealizedAccess.center I o lm cIn ω) (RealizedAccess.center I o lp cOut ω) q t)
    unfold tunnelObjective
    exact (((((Primary.measurable_rawOccurrenceCost I.f.h henv hRm hcm hl).add (hsum.sub hlin)).add
      (Primary.measurable_rawOccurrenceCost I.f.h henv hRp hr hcp)).add
        (measurable_gauge' hPF hp hMoment hμ I o lm hcm)).sub
          (measurable_gauge' hPF hp hMoment hμ I o lp hcp))

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
