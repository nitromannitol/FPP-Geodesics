/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingEvents
public import AhlbergHoffman.A2.PartD.Route.CodedRays
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# The anchored event and its excess are Borel

The finite-prefix and cocycle clauses are jointly
Borel; the excess is a countable supremum. Substitute the measurable unique
slope selector, whose existence is an additional input.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

/-- The coordinate clauses of E₀, after selecting its slope. -/
def e0Coordinates (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ) (w : Vertex)
    (p pp pm : List Vertex) (ω : Config) (ρ : Slope) : Prop :=
  PartD.pathPrefix (O.Gm ρ ω w) p.length = p ∧
  p ≠ PartD.pathPrefix (O.Gp ρ ω w) p.length ∧
  p ≠ PartD.pathPrefix (C.G J.ρl ω w) p.length ∧
  2 * Ms < O.Bp ρ ω w 0 - O.Bm ρ ω w 0 ∧
  PartD.pathPrefix (O.Gp ρ ω 0) pp.length = pp ∧
  PartD.pathPrefix (O.Gm ρ ω 0) pm.length = pm

/-- The excess along the selected plus ray is a supremum over its coordinates. -/
noncomputable def plusExcess (O : OneSided) (ω : Config) (ρ : Slope) : EReal :=
  ⨆ k : ℕ, (((passageTime ω 0 (O.Gp ρ ω 0 k) : ℝ) - O.Bm ρ ω 0 (O.Gp ρ ω 0 k) : ℝ) : EReal)

/-- Measurability of E₀'s coordinate clauses on the product domain. -/
theorem measurableSet_e0Coordinates {C : Canon} {J : Chart} {O : OneSided}
    {M : Set Config} {I : Set Slope}
    (hGp : ∀ x, Measurable (fun v : M × I => O.Gp v.2 v.1 x))
    (hGm : ∀ x, Measurable (fun v : M × I => O.Gm v.2 v.1 x))
    (hBp : ∀ x y, Measurable (fun v : M × I => O.Bp v.2 v.1 x y))
    (hBm : ∀ x y, Measurable (fun v : M × I => O.Bm v.2 v.1 x y))
    (hC : Measurable (C.G J.ρl)) (Ms : ℝ) (w : Vertex) (p pp pm : List Vertex) :
    MeasurableSet {v : M × I | e0Coordinates C J O Ms w p pp pm v.1 v.2} := by
  have hpreP x q := PartD.codedRays_measurableSet_pathPrefix_eq
    (fun k => (measurable_pi_apply k).comp (hGp x)) q
  have hpreM x q := PartD.codedRays_measurableSet_pathPrefix_eq
    (fun k => (measurable_pi_apply k).comp (hGm x)) q
  have hpreC := PartD.codedRays_measurableSet_pathPrefix_eq (fun k =>
    (measurable_pi_apply k).comp (((measurable_pi_apply w).comp hC).comp
      (measurable_subtype_coe.comp (measurable_fst : Measurable (fun v : M × I => v.1))))) p
  have hneP : MeasurableSet {v : M × I | p ≠ PartD.pathPrefix (O.Gp v.2 v.1 w) p.length} := by
    convert (hpreP w p).compl using 1
    ext v
    exact ne_comm
  have hneC : MeasurableSet {v : M × I | p ≠ PartD.pathPrefix (C.G J.ρl v.1 w) p.length} := by
    convert hpreC.compl using 1
    ext v
    exact ne_comm
  exact (hpreM w p).inter (hneP.inter (hneC.inter
    ((measurableSet_lt measurable_const ((hBp w 0).sub (hBm w 0))).inter
      ((hpreP 0 pp).inter (hpreM 0 pm)))))

/-- Countable supremum measurability for the excess. -/
theorem measurable_plusExcess {O : OneSided} {M : Set Config} {I : Set Slope}
    (hGp : Measurable (fun v : M × I => O.Gp v.2 v.1 0))
    (hBm : ∀ y, Measurable (fun v : M × I => O.Bm v.2 v.1 0 y)) :
    Measurable (fun v : M × I => plusExcess O v.1 v.2) := by
  have hT : Measurable (fun v : Config × Vertex => (passageTime v.1 0 v.2 : ℝ)) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real 0 y
  have hB : Measurable (fun v : (M × I) × Vertex => O.Bm v.1.2 v.1.1 0 v.2) :=
    measurable_from_prod_countable_left hBm
  refine Measurable.iSup fun k => ?_
  have hk := (measurable_pi_apply k).comp hGp
  exact ((hT.comp ((measurable_subtype_coe.comp measurable_fst).prodMk hk)).sub
    (hB.comp (measurable_id.prodMk hk))).coe_real_ereal

end AnchoredExcessRedrawAux

theorem Route.F636 (hF605 : Stmt.F605) (hF214 : Stmt.F214) (hF222 : Stmt.F222)
    (hF213 : Stmt.F213) (hF604 : Stmt.F604) : Stmt.F636 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs w p pp pm _ _ E₀cl hE₀cl
  have hI := AnchoredExcessRedrawAux.measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  obtain ⟨E, hE, hPE, D, hD, _, hdom, r, hr, hmr⟩ :=
    AnchoredExcessRedrawAux.exists_measurable_selection_on_domain hF604 hF605 P hP hμ hQ hC hJ hO w p
  obtain ⟨M, hM, hPM, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  have hCmeas := (hC J.ρl (hQ.1 hJ.1)).1.1.1
  have hcoords := AnchoredExcessRedrawAux.measurableSet_e0Coordinates
    (fun x => (hjoint x x).1) (fun x => (hjoint x x).2.1)
    (fun x y => (hjoint x y).2.2.1) (fun x y => (hjoint x y).2.2.2.1)
    hCmeas Ms w p pp pm
  have hPhi := AnchoredExcessRedrawAux.measurable_plusExcess (hjoint 0 0).1
    (fun y => (hjoint 0 y).2.2.2.1)
  have hfull : P (E ∩ M) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hM)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE, ae_iff.2 hPM] with ω he hm
    exact ⟨he, hm⟩)
  refine ⟨E ∩ M, hE.inter hM, hfull, ?_, ?_⟩
  · have hm := AnchoredExcessRedrawAux.measurableSet_selected_event hD hM hI hdom hr hmr
      (f := AnchoredExcessRedrawAux.e0Coordinates C J O Ms w p pp pm) hcoords
    convert hm using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, hE₀cl, AnchoredExcessRedrawAux.e0Coordinates]
  · intro T hT
    have hm := AnchoredExcessRedrawAux.measurableSet_selected_event hD hM hI hdom hr hmr
      (f := fun ω ρ => AnchoredExcessRedrawAux.e0Coordinates C J O Ms w p pp pm ω ρ ∧
        AnchoredExcessRedrawAux.plusExcess O ω ρ ∈ T) (hcoords.inter (hT.preimage hPhi))
    convert hm using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, hE₀cl, AnchoredExcessRedrawAux.e0Coordinates,
      AnchoredExcessRedrawAux.plusExcess, iSup_range]
    constructor
    · rintro ⟨hEM, ρ, ⟨hrho, hρI, hrest⟩, hphi⟩
      exact ⟨hEM, ρ, hrho, hρI, hrest, hphi⟩
    · rintro ⟨hEM, ρ, hrho, hρI, hrest, hphi⟩
      exact ⟨hEM, ρ, ⟨hrho, hρI, hrest⟩, hphi⟩

end AhlbergHoffman.A2.PartF
