/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingE0
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExist
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Borel coordinates and Busemann observables for the noncoalescence event -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- The numerical path limit; it is used only where a Busemann limit exists. -/
noncomputable def pathBusemann (ω : Config) (g : Ray) (x y : Vertex) : ℝ :=
  limUnder atTop fun k => (passageTime ω x (g k) : ℝ) - passageTime ω y (g k)

/-- The numerical limit agrees with every Busemann function of the path. -/
theorem pathBusemann_eq {ω : Config} {g : Ray} {B : Vertex → Vertex → ℝ}
    (hB : IsBusemann ω g B) : pathBusemann ω g = B := by
  funext x y
  exact (hB x y).limUnder_eq

/-- The limit observable is measurable even before restricting to convergent paths. -/
theorem measurable_pathBusemann {α : Type*} [MeasurableSpace α]
    {w : α → Config} {g : α → Ray} (hw : Measurable w) (hg : Measurable g) (x y : Vertex) :
    Measurable (fun a => pathBusemann (w a) (g a) x y) := by
  have hT (x : Vertex) : Measurable (fun v : Config × Vertex => (passageTime v.1 x v.2 : ℝ)) :=
    measurable_from_prod_countable_left fun z => Shape.measurable_passageTime_real x z
  exact (StronglyMeasurable.limUnder (l := atTop) (fun k =>
    ((hT x |>.comp (hw.prodMk ((measurable_pi_apply k).comp hg))).sub
      (hT y |>.comp (hw.prodMk ((measurable_pi_apply k).comp hg)))).stronglyMeasurable)).measurable

/-- The supremum of defects along a second path. -/
noncomputable def pathExcess (ω : Config) (g h : Ray) (x : Vertex) : EReal :=
  ⨆ k : ℕ, (((passageTime ω x (g k) : ℝ) - pathBusemann ω h x (g k) : ℝ) : EReal)

theorem measurable_pathExcess {α : Type*} [MeasurableSpace α]
    {w : α → Config} {g h : α → Ray} (hw : Measurable w) (hg : Measurable g)
    (hh : Measurable h) (x : Vertex) : Measurable (fun a => pathExcess (w a) (g a) (h a) x) := by
  have hT : Measurable (fun v : Config × Vertex => (passageTime v.1 x v.2 : ℝ)) :=
    measurable_from_prod_countable_left fun z => Shape.measurable_passageTime_real x z
  have hB : Measurable (fun v : α × Vertex => pathBusemann (w v.1) (h v.1) x v.2) :=
    measurable_from_prod_countable_left fun z => measurable_pathBusemann hw hh x z
  refine Measurable.iSup fun k => ?_
  have hk := (measurable_pi_apply k).comp hg
  exact ((hT.comp (hw.prodMk hk)).sub (hB.comp (measurable_id.prodMk hk))).coe_real_ereal

/-- The clauses of the noncoalescence event other than its unique selected slope. -/
def enclCoordinates (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (x₁ x₂ w : Vertex) (p : List Vertex) (ω : Config) (ρ : Slope) : Prop :=
  PartD.pathPrefix (O.Gm ρ ω w) p.length = p ∧
    p ≠ PartD.pathPrefix (O.Gp ρ ω w) p.length ∧
    p ≠ PartD.pathPrefix (C.G J.ρl ω w) p.length ∧
    2 * Ms < O.Bp ρ ω w x₁ - O.Bm ρ ω w x₁ ∧
    cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁)

/-- All coordinate clauses are jointly Borel on the one-sided measurability domain. -/
theorem measurableSet_enclCoordinates {C : Canon} {J : Chart} {O : OneSided}
    {M : Set Config} {I : Set Slope}
    (hGp : ∀ x, Measurable (fun v : M × I => O.Gp v.2 v.1 x))
    (hGm : ∀ x, Measurable (fun v : M × I => O.Gm v.2 v.1 x))
    (hBp : ∀ x y, Measurable (fun v : M × I => O.Bp v.2 v.1 x y))
    (hBm : ∀ x y, Measurable (fun v : M × I => O.Bm v.2 v.1 x y))
    (hC : Measurable (C.G J.ρl)) (hStar : Measurable (C.G J.rStar))
    (Ms : ℝ) (x₁ x₂ w : Vertex) (p : List Vertex) :
    MeasurableSet {v : M × I | enclCoordinates C J O Ms x₁ x₂ w p v.1 v.2} := by
  have hpreP := PartD.codedRays_measurableSet_pathPrefix_eq
    (fun k => (measurable_pi_apply k).comp (hGp w)) p
  have hpreM := PartD.codedRays_measurableSet_pathPrefix_eq
    (fun k => (measurable_pi_apply k).comp (hGm w)) p
  have hw : Measurable (fun v : M × I => (v.1 : Config)) :=
    measurable_subtype_coe.comp measurable_fst
  have hpreC := PartD.codedRays_measurableSet_pathPrefix_eq (fun k =>
    (measurable_pi_apply k).comp (((measurable_pi_apply w).comp hC).comp hw)) p
  have hneP : MeasurableSet {v : M × I | p ≠ PartD.pathPrefix (O.Gp v.2 v.1 w) p.length} := by
    convert hpreP.compl using 1
    ext v
    exact ne_comm
  have hneC : MeasurableSet {v : M × I | p ≠ PartD.pathPrefix (C.G J.ρl v.1 w) p.length} := by
    convert hpreC.compl using 1
    ext v
    exact ne_comm
  have he : Measurable (fun v : M × I => C.G J.rStar v.1 x₂) :=
    ((measurable_pi_apply x₂).comp hStar).comp hw
  have hcut : MeasurableSet {v : M × I | cutLT C J v.1 x₂ (O.Gp v.2 v.1 x₂) (O.Gp v.2 v.1 x₁)} :=
    ((PartD.measurableSet_coalesce_comp (hGp x₂) he).inter
      (PartD.measurableSet_coalesce_comp (hGp x₁) he).compl).union
        (PartA.measurableSet_endsCCW he (hGp x₂) (hGp x₁))
  exact hpreM.inter (hneP.inter (hneC.inter
    ((measurableSet_lt measurable_const ((hBp w x₁).sub (hBm w x₁))).inter hcut)))

end GlobalCoalescenceAux
end AhlbergHoffman.A2.PartF
