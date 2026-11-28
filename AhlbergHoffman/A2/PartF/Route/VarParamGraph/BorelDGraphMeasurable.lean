/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDGraphLevels
public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDEvent

/-!
# The graphs `𝒢_{ρ,u}` and their trajectories are jointly Borel

On `{u ∈ K_ρ}` the arrow at `x` is, according to `u = 0`,
`u = 𝔏_ρ` or `0 < u < 𝔏_ρ`, the first step of the measurable ray `G_{ρ+}(x)`, of `G_{ρ-}(x)`, or the
first neighbour starting a `b_{ρ,u}`-tight ray, a Borel function by the compactness argument of
`BorelDGraphLevels`. The coordinates of a trajectory are iterates of the arrow field.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- The domain `{(ω, ρ, u) : ω ∈ E, ρ ∈ 𝒥(ω), u ∈ K_ρ(ω)}`. -/
abbrev NDom (E : Set Config) (Jset : Config → Set Slope) (Nset : Config → Slope → Set ℝ) : Type :=
  {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ Jset q.1 ∧ q.2.2 ∈ Nset q.1 q.2.1}

end VarParamGraphAux

open scoped Classical in
theorem Route.F748 (hF222 : Stmt.F222) (hF708 : Stmt.F708) (hF711 : Stmt.F711)
    (hF738 : Stmt.F738) (hF739 : Stmt.F739) : Stmt.F748 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm D hD G hG
  obtain ⟨E₂, hm₂, hf₂, hOm⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨E₈, hm₈, hf₈, -, hN₈, -, -, -⟩ := hF738 P hP hμ hQ hC hJ hO Ms Xint hXm
  obtain ⟨E, hmE, hfE, -, hS, hgood, hSx, hb⟩ :=
    VarParamGraphAux.exists_marked_dom hF711 hF739
      (fun ω => ω ∈ E₂ ∧ ω ∈ E₈ ∧
        (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
          varNodes C J O ω ρ ⊆ Icc 0 (D.L ω ρ)) ∧
        (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x : Vertex,
          x + PartE.unitStep (G ω ρ 0 x) = O.Gp ρ ω x 1) ∧
        (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x : Vertex,
          x + PartE.unitStep (G ω ρ (D.L ω ρ) x) = O.Gm ρ ω x 1) ∧
        (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ ∩ Ioo 0 (D.L ω ρ),
          ∀ x : Vertex, IsFirstNeighbour (tightRaysFrom ω (D.b ω ρ u) x) x (G ω ρ u x)))
      P hP hμ hQ hC hJ hO Ms Xint hXm D hD (by
        filter_upwards [mem_ae_iff.2 hf₂, mem_ae_iff.2 hf₈,
          hF708 P hP hμ hQ hC hJ hO Ms Xint D hD, hG.left_end, hG.right_end, hG.interior] with
          ω h2 h8 h708 hl hr hi
        exact ⟨h2, h8, fun ρ hρ => (h708 ρ hρ).2.1, hl, hr, hi⟩)
  have hL0 : ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, 0 ≤ D.L ω ρ :=
    fun ω hω ρ hρ => (hgood ω hω ρ hρ).1
  have hL := VarParamGraphAux.measurable_length_of_dom hS hL0
  have hNmeas : MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} :=
    VarParamGraphAux.measurableSet_dom_mono (R := fun q : Config × Slope × ℝ =>
      q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1) hmE
      (fun ω hω => (hSx ω hω).2.1) hN₈
  refine ⟨E, hmE, hfE, hNmeas, ?_⟩
  -- the domain and its maps
  let ψ : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O) →
      VarParamGraphAux.KDom E (jumpSetIntPlus P μ J O Ms Xint) D := fun a =>
    ⟨a.1, a.2.1, a.2.2.1, (hSx a.1.1 a.2.1).2.2.1 a.1.2.1 a.2.2.1 a.2.2.2⟩
  have hψ : Measurable ψ := measurable_subtype_coe.subtype_mk
  have hωN : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
      (varNodes C J O) => a.1.1) := measurable_fst.comp measurable_subtype_coe
  have huN : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
      (varNodes C J O) => a.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
  have hLN : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
      (varNodes C J O) => D.L a.1.1 a.1.2.1) :=
    hL.comp (VarParamGraphAux.measurable_KDom_proj.comp hψ)
  have hbN (v w : Vertex) : Measurable (fun a : VarParamGraphAux.NDom E
      (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O) => D.b a.1.1 a.1.2.1 a.1.2.2 v w) :=
    (hb v w).comp hψ
  let f₂ : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O) →
      ↥E₂ × ↥(slopeSet P ∩ J.int μ) := fun a =>
    (⟨a.1.1, (hSx a.1.1 a.2.1).1⟩, ⟨a.1.2.1, a.2.2.1.1.1, a.2.2.1.1.2.1⟩)
  have hf₂m : Measurable f₂ := hωN.subtype_mk.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).subtype_mk
  have hIcc (a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O)) :
      a.1.2.2 ∈ Icc 0 (D.L a.1.1 a.1.2.1) :=
    (hSx a.1.1 a.2.1).2.2.1 a.1.2.1 a.2.2.1 a.2.2.2
  have hGall : ∀ x : Vertex, Measurable (fun a : VarParamGraphAux.NDom E
      (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O) => G a.1.1 a.1.2.1 a.1.2.2 x) := by
    intro x
    have hGp : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
        (varNodes C J O) => O.Gp a.1.2.1 a.1.1 x 1) :=
      (measurable_pi_apply 1).comp ((hOm x x).1.comp hf₂m)
    have hGm : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
        (varNodes C J O) => O.Gm a.1.2.1 a.1.1 x 1) :=
      (measurable_pi_apply 1).comp ((hOm x x).2.1.comp hf₂m)
    let A : Set (VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O)) :=
      {a | a.1.2.2 ≠ 0 ∧ a.1.2.2 ≠ D.L a.1.1 a.1.2.1}
    have hA : MeasurableSet A :=
      (measurableSet_eq_fun huN measurable_const).compl.inter
        (measurableSet_eq_fun huN hLN).compl
    have hP3 := VarParamGraphAux.measurable_firstNeighbour_tight hA x
      (ωf := fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O) =>
        a.1.1) (Bf := fun a => D.b a.1.1 a.1.2.1 a.1.2.2) hωN (fun v w => hbN v w)
      (fun a _ => ⟨((hgood a.1.1 a.2.1 a.1.2.1 a.2.2.1).2 a.1.2.2 (hIcc a)).1,
        ((hgood a.1.1 a.2.1 a.1.2.1 a.2.2.1).2 a.1.2.2 (hIcc a)).2.1⟩)
    have hfun : (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
        (varNodes C J O) => G a.1.1 a.1.2.1 a.1.2.2 x) = fun a =>
        if a.1.2.2 = 0 then VarParamGraphAux.stepIndex x (O.Gp a.1.2.1 a.1.1 x 1)
        else if a.1.2.2 = D.L a.1.1 a.1.2.1 then
          VarParamGraphAux.stepIndex x (O.Gm a.1.2.1 a.1.1 x 1)
        else if a ∈ A then PartE.firstNeighbour (tightRaysFrom a.1.1 (D.b a.1.1 a.1.2.1 a.1.2.2) x) x
        else 0 := by
      funext a
      obtain ⟨-, -, -, hl, hr, hi⟩ := hSx a.1.1 a.2.1
      by_cases h0 : a.1.2.2 = 0
      · rw [ite_eq_left h0, h0]
        exact VarParamGraphAux.eq_stepIndex_of_add_unitStep (hl a.1.2.1 a.2.2.1 x)
      · rw [ite_eq_right h0]
        by_cases hL' : a.1.2.2 = D.L a.1.1 a.1.2.1
        · rw [ite_eq_left hL', hL']
          exact VarParamGraphAux.eq_stepIndex_of_add_unitStep (hr a.1.2.1 a.2.2.1 x)
        · rw [ite_eq_right hL', ite_eq_left (show a ∈ A from ⟨h0, hL'⟩)]
          exact VarParamGraphAux.eq_firstNeighbour_of_isFirstNeighbour
            (hi a.1.2.1 a.2.2.1 a.1.2.2 ⟨a.2.2.2, lt_of_le_of_ne (hIcc a).1 (Ne.symm h0),
              lt_of_le_of_ne (hIcc a).2 hL'⟩ x)
    have hP3' : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
        (varNodes C J O) => if a ∈ A then
          PartE.firstNeighbour (tightRaysFrom a.1.1 (D.b a.1.1 a.1.2.1 a.1.2.2) x) x else 0) := by
      convert hP3
    rw [hfun]
    exact Measurable.ite (measurableSet_eq_fun huN measurable_const)
      ((VarParamGraphAux.measurable_stepIndex x).comp hGp)
      (Measurable.ite (measurableSet_eq_fun huN hLN)
        ((VarParamGraphAux.measurable_stepIndex x).comp hGm) hP3')
  have hRay : ∀ (x : Vertex) (n : ℕ), Measurable (fun a : VarParamGraphAux.NDom E
      (jumpSetIntPlus P μ J O Ms Xint) (varNodes C J O) =>
      markedRay G a.1.1 a.1.2.1 a.1.2.2 x n) := by
    intro x n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have h1 : (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
          (varNodes C J O) => markedRay G a.1.1 a.1.2.1 a.1.2.2 x (n + 1)) = fun a =>
          markedRay G a.1.1 a.1.2.1 a.1.2.2 x n +
            PartE.unitStep (G a.1.1 a.1.2.1 a.1.2.2 (markedRay G a.1.1 a.1.2.1 a.1.2.2 x n)) := by
        funext a
        exact AhlbergHoffman.A2.arrowPath_succ _ _ _
      have hGv : Measurable (fun a : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
          (varNodes C J O) => G a.1.1 a.1.2.1 a.1.2.2 (markedRay G a.1.1 a.1.2.1 a.1.2.2 x n)) :=
        (measurable_from_prod_countable_left
          (f := fun p : VarParamGraphAux.NDom E (jumpSetIntPlus P μ J O Ms Xint)
            (varNodes C J O) × Vertex => G p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2) fun v => hGall v).comp
          (measurable_id.prodMk ih)
      rw [h1]
      exact (measurable_of_countable (fun p : Vertex × Vertex => p.1 + p.2)).comp
        (ih.prodMk ((measurable_of_countable PartE.unitStep).comp hGv))
  exact fun x => ⟨hGall x, hRay x⟩

end AhlbergHoffman.A2.PartF
