/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

/-!
# Null measurability of the marked section and its crossing sequence

Use the full Borel domains of the variation data;
the fixed-environment crossing permutation preserves those domains.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
open MarkedCrossingAux

theorem Route.F801 (hF742 : Stmt.F742) (hF743 : Stmt.F743) : Stmt.F801 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb hXb D hD M hM
  classical
  obtain ⟨E₁, hm₁, hz₁, hW₁, _, hprof, _⟩ := hF742 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  obtain ⟨E₂, hm₂, hz₂, _, _, _, hgood⟩ := hF743 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD
  let U : Set (MarkedState D) := {ξ | ξ.ω ∈ E₁ ∧ ξ.ω ∈ E₂ ∧
    ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω}
  have hcD := measurable_marked_coord D
  have hb : Measurable (fun ξ : MarkedState D => (ξ.ω, ξ.ρ, ξ.t)) :=
    hcD.fst.prodMk (hcD.snd.fst.prodMk hcD.snd.snd.fst)
  have hU : MeasurableSet U := by
    convert (hW₁.preimage hb).inter (hm₂.preimage hcD.fst) using 1
    ext ξ
    simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨⟨h.1, h.2.2, ξ.time_window.1, ξ.time_window.2⟩, h.2.1⟩,
      fun h => ⟨h.1.1, h.2, h.1.2.1⟩⟩
  have hfull : ∀ᵐ ξ ∂M, ξ ∈ U := by
    apply ae_mem_of_markedCurrent hM hU
    filter_upwards [mem_ae_iff.mpr hz₁, mem_ae_iff.mpr hz₂] with ω h₁ h₂
    intro ξ hξ hρ
    exact ⟨hξ ▸ h₁, hξ ▸ h₂, hξ ▸ hρ⟩
  have hSigma : NullMeasurableSet (markedSigma P μ J O Ms Xb D) M := by
    have hB : MeasurableSet {ξ : MarkedState D | ξ.ω ∈ E₁ ∧ ξ.q = 0 ∧
        ξ.ω ∈ E₂ ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω ∧ ξ.t ∈ D.goodTimes ξ.ω ξ.ρ} := by
      convert (hm₁.preimage hcD.fst).inter
        ((measurableSet_eq_fun hcD.snd.snd.snd.snd.fst measurable_const).inter (hgood.preimage hb)) using 1
      ext ξ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h₁, hq, h₂, hρ, ht⟩
        exact ⟨h₁, hq, h₂, hρ, ξ.time_window.1, ξ.time_window.2, ht⟩
      · rintro ⟨h₁, hq, h₂, hρ, _, _, ht⟩
        exact ⟨h₁, hq, h₂, hρ, ht⟩
    apply hB.nullMeasurableSet.congr
    filter_upwards [hfull] with ξ hξ
    apply propext
    change (ξ.ω ∈ E₁ ∧ ξ.q = 0 ∧ ξ.ω ∈ E₂ ∧
      ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω ∧ ξ.t ∈ D.goodTimes ξ.ω ξ.ρ) ↔
      ξ.q = 0 ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω ∧ ξ.t ∈ D.goodTimes ξ.ω ξ.ρ
    rcases hξ with ⟨h₁, h₂, hρ⟩
    tauto
  have hpr : ∀ x, Measurable (fun ξ : U => Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t x) := by
    intro x
    let f : U → {q : Config × Slope × ℝ // q.1 ∈ E₁ ∧
        q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} :=
      fun ξ => ⟨(ξ.1.ω, ξ.1.ρ, ξ.1.t), ξ.2.1, ξ.2.2.2, ξ.1.time_window⟩
    have hfm : Measurable f := (hb.comp measurable_subtype_coe).subtype_mk
    exact (hprof x).comp hfm
  have hcoord := hcD.comp (measurable_subtype_coe (p := fun ξ => ξ ∈ U))
  have hdata := measurable_profile_crossing_data
    (fun ξ : U => Profile (D.bAt ξ.1.ρ) ξ.1.ω ξ.1.t)
    (fun ξ : U => ξ.1.s) (fun ξ : U => (ξ.1.q, ξ.1.i)) hpr
    hcoord.snd.snd.snd.fst hcoord.snd.snd.snd.snd
  have hpm : Measurable (fun ξ : U => markedPerm D ξ) := by
    apply measurable_comap_iff.mpr
    exact hcoord.fst.prodMk (hcoord.snd.fst.prodMk
      (hcoord.snd.snd.fst.prodMk (hcoord.snd.snd.snd.fst.prodMk hdata.1)))
  have him : Measurable (fun ξ : U => (markedPerm D).symm ξ) := by
    apply measurable_comap_iff.mpr
    exact hcoord.fst.prodMk (hcoord.snd.fst.prodMk
      (hcoord.snd.snd.fst.prodMk (hcoord.snd.snd.snd.fst.prodMk hdata.2)))
  have hforward : ∀ ξ ∈ U, markedPerm D ξ ∈ U := fun ξ hξ => hξ
  have hbackward : ∀ ξ ∈ U, (markedPerm D).symm ξ ∈ U := fun ξ hξ => hξ
  refine ⟨hSigma, ?_⟩
  intro n
  have hn : Measurable (fun ξ : U => markedAt D ξ n) :=
    measurable_perm_power_subtype (markedPerm D) hforward hbackward hpm him n
  have hcn := hcD.comp hn
  have hz : Measurable (fun ξ : U => markedZ D ξ n) :=
    (hcn.snd.snd.snd.snd.fst.sub hcoord.snd.snd.snd.snd.fst)
  have hxm : Measurable (fun ξ : U => markedXMinus D ξ n) :=
    (measurable_of_countable (fun p : Vertex × Fin 4 => corner p.1 p.2)).comp hcn.snd.snd.snd.snd
  have hxp : Measurable (fun ξ : U => markedXPlus D ξ n) :=
    (measurable_of_countable (fun p : Vertex × Fin 4 => corner p.1 (p.2 + 1))).comp hcn.snd.snd.snd.snd
  exact ⟨(aemeasurable_of_full_subtype hU hfull hz).mono_measure Measure.restrict_le_self,
    (aemeasurable_of_full_subtype hU hfull hxm).mono_measure Measure.restrict_le_self,
    (aemeasurable_of_full_subtype hU hfull hxp).mono_measure Measure.restrict_le_self⟩

end AhlbergHoffman.A2.PartF
