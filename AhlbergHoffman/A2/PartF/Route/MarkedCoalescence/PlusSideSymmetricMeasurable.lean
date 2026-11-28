/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.PlusSideSymmetric
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events

/-!
# Null measurability of marked side rays

Joint Borel versions of the node parameters and arrow
trajectories, evaluated at almost everywhere measurable roots, give measurable
versions of the side rays. Range membership and coalescence are countable events.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

/-- Evaluation at an almost everywhere measurable lattice root preserves the
existence of a measurable version on a full measurable subspace. -/
theorem exists_measurable_full_evaluation {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {U : Set α} (hU : MeasurableSet U) (hfull : ∀ᵐ a ∂ν, a ∈ U)
    (f : U → Vertex → Ray) (hf : ∀ x, Measurable (fun a : U => f a x))
    (x : α → Vertex) (hx : AEMeasurable x ν) :
    ∃ g : α → Ray, Measurable g ∧ ∀ᵐ a ∂ν, ∃ ha : a ∈ U, g a = f ⟨a, ha⟩ (x a) := by
  classical
  have hex (v : Vertex) := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend (hf v)
    (fun _ => inferInstance)
  choose g hgm heq using hex
  have hm : Measurable (fun p : Vertex × α => g p.1 p.2) :=
    measurable_from_prod_countable_right (fun v => hgm v)
  refine ⟨fun a => g (hx.mk x a) a, hm.comp (hx.measurable_mk.prodMk measurable_id), ?_⟩
  filter_upwards [hfull, hx.ae_eq_mk] with a ha hxa
  refine ⟨ha, ?_⟩
  rw [← hxa]
  exact congrFun (heq (x a)) ⟨a, ha⟩

/-- Membership of a fixed vertex in the range of a measurable ray is measurable. -/
theorem measurableSet_ray_range {α : Type*} [MeasurableSpace α]
    {f : α → Ray} (hf : Measurable f) (v : Vertex) :
    MeasurableSet {a | v ∈ Set.range (f a)} := by
  exact PartB.Transfer.measurableSet_some fun k : ℕ =>
    measurableSet_eq_fun ((measurable_pi_apply k).comp hf) measurable_const

/-- Joint measurability of the extremal nodes gives measurable side times
on a subspace where the parameter domains and length identification hold. -/
theorem measurable_side_time {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData}
    {U : Set (MarkedState D)} {S : Set (Config × Slope × ℝ)}
    (hm : Measurable (fun ξ : U => (ξ.1.ω, ξ.1.ρ, ξ.1.t)))
    (hdom : ∀ σ (ξ : U), markedSideDomain C J O D σ ξ.1)
    (hlen : ∀ ξ : U, D.L ξ.1.ω ξ.1.ρ = (varLength C J O ξ.1.ω ξ.1.ρ).toReal)
    (hminus : Measurable (fun q : S => sSup (varNodes C J O q.1.1 q.1.2.1 ∩ Icc 0 q.1.2.2)))
    (hplus : Measurable (fun q : S => sInf (varNodes C J O q.1.1 q.1.2.1 ∩
      Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal)))
    (hS : ∀ ξ : U, (ξ.1.ω, ξ.1.ρ, ξ.1.t) ∈ S) (σ : Bool) :
    Measurable (fun ξ : U => markedSideTime C J O D σ ξ.1 (hdom σ ξ)) := by
  let tq : U → S := fun ξ => ⟨(ξ.1.ω, ξ.1.ρ, ξ.1.t), hS ξ⟩
  have htq : Measurable tq := hm.subtype_mk
  cases σ
  · have hh := hplus.comp htq
    change Measurable (fun ξ : U => sInf (varNodes C J O ξ.1.ω ξ.1.ρ ∩
      Icc ξ.1.t (varLength C J O ξ.1.ω ξ.1.ρ).toReal)) at hh
    have he : (fun ξ : U => markedSideTime C J O D false ξ.1 (hdom false ξ)) =
        (fun ξ : U => sInf (varNodes C J O ξ.1.ω ξ.1.ρ ∩
          Icc ξ.1.t (varLength C J O ξ.1.ω ξ.1.ρ).toReal)) := by
      funext ξ
      change sInf (varNodes C J O ξ.1.ω ξ.1.ρ ∩ Icc ξ.1.t (D.L ξ.1.ω ξ.1.ρ)) = _
      rw [hlen ξ]
    rw [he]
    exact hh
  · have hh := hminus.comp htq
    change Measurable (fun ξ : U => sSup (varNodes C J O ξ.1.ω ξ.1.ρ ∩ Icc 0 ξ.1.t)) at hh ⊢
    exact hh

end MarkedCoalescenceAux

/-- Conditional on joint measurable parameters and trajectories and measurable
crossing roots, both range membership and coalescence are null measurable. -/
theorem Route.F815 (hF801 : Stmt.F801) (hF806 : Stmt.F806)
    (hF738 : Stmt.F738) (hF748 : Stmt.F748) : Stmt.F815 := by
  classical
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  obtain ⟨E₁, hm₁, hz₁, hpair, -, -, htminus, htplus⟩ :=
    hF738 P hP hμ hQ hC hJ hO Ms Xb hXb.1
  obtain ⟨E₂, hm₂, hz₂, -, hgraph⟩ :=
    hF748 P hP hμ hQ hC hJ hO Ms Xb hXb.1 D hD G hG
  have hd := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have hgood : ∀ᵐ ω ∂P,
      (∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω, D.L ω ρ = (varLength C J O ω ρ).toReal) ∧
      ∀ ξ : MarkedState D, ξ.ω = ω → ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω →
        markedSideDomain C J O D true ξ ∧ markedSideDomain C J O D false ξ := by
    filter_upwards [hD.length, hd] with ω hlen hd
    refine ⟨?_, hd⟩
    intro ρ hρ
    rw [← (hlen ρ hρ).2, ENNReal.toReal_ofReal (hlen ρ hρ).1]
  obtain ⟨E₃, hf₃, hm₃, hgood₃⟩ := hgood.exists_measurable_mem
  let U := {ξ : MarkedState D | ξ.ω ∈ E₁ ∧ ξ.ω ∈ E₂ ∧ ξ.ω ∈ E₃ ∧
    ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω}
  have hcoord := MarkedCrossingAux.measurable_marked_coord D
  have hU : MeasurableSet U := by
    convert (hpair.preimage (hcoord.fst.prodMk hcoord.snd.fst)).inter
      (((hm₂.inter hm₃).preimage hcoord.fst)) using 1
    ext ξ
    simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  have hfullM : ∀ᵐ ξ ∂M, ξ ∈ U := by
    apply MarkedCrossingAux.ae_mem_of_markedCurrent hM hU
    filter_upwards [mem_ae_iff.mpr hz₁, mem_ae_iff.mpr hz₂, hf₃] with ω h₁ h₂ h₃
    intro ξ hω hρ
    subst ω
    exact ⟨h₁, h₂, h₃, hρ⟩
  have hfull : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ U := ae_restrict_of_ae hfullM
  have hlen (ξ : U) : D.L ξ.1.ω ξ.1.ρ = (varLength C J O ξ.1.ω ξ.1.ρ).toReal :=
    (hgood₃ _ ξ.2.2.2.1).1 _ ξ.2.2.2.2
  have hdom (σ : Bool) (ξ : U) : markedSideDomain C J O D σ ξ.1 := by
    have hh := (hgood₃ _ ξ.2.2.2.1).2 ξ.1 rfl ξ.2.2.2.2
    cases σ
    · exact hh.2
    · exact hh.1
  have hcm := hcoord.comp (measurable_subtype_coe (p := fun ξ => ξ ∈ U))
  have htime := MarkedCoalescenceAux.measurable_side_time
    (hcm.fst.prodMk (hcm.snd.fst.prodMk hcm.snd.snd.fst)) hdom hlen htminus htplus
    (fun ξ => ⟨ξ.2.1, ξ.2.2.2.2, by
      rw [← hlen ξ]
      exact ⟨ξ.1.time_window.1.le, ξ.1.time_window.2.le⟩⟩)
  have hray (σ : Bool) (x : Vertex) : Measurable
      (fun ξ : U => markedRay G ξ.1.ω ξ.1.ρ (markedSideTime C J O D σ ξ.1 (hdom σ ξ)) x) := by
    let q : U → {q : Config × Slope × ℝ // q.1 ∈ E₂ ∧
        q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} :=
      fun ξ => ⟨(ξ.1.ω, ξ.1.ρ, markedSideTime C J O D σ ξ.1 (hdom σ ξ)),
        ξ.2.2.1, ξ.2.2.2.2, by
          cases σ
          · exact (tPlus_mem D C J O _ _ _ (hdom false ξ)).1
          · exact (tMinus_mem C J O _ _ _ (hdom true ξ)).1⟩
    have hq : Measurable q := (hcm.fst.prodMk (hcm.snd.fst.prodMk (htime σ))).subtype_mk
    exact measurable_pi_iff.mpr fun k => (hgraph x).2 k |>.comp hq
  have hroots := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).2
  have hversion (σ : Bool) (n : ℤ) : ∃ f : MarkedState D → Ray, Measurable f ∧
      ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ∃ h : markedSideDomain C J O D σ ξ,
        f ξ = markedSideRay C J O D G σ ξ n h := by
    let x := fun ξ : MarkedState D => if σ then markedXPlus D ξ n else markedXMinus D ξ n
    have hx : AEMeasurable x (markedMeasure P μ J O Ms Xb D M) := by
      cases σ
      · exact (hroots n).2.1
      · exact (hroots n).2.2
    obtain ⟨f, hfm, hfeq⟩ := MarkedCoalescenceAux.exists_measurable_full_evaluation hU hfull
      (fun ξ x => markedRay G ξ.1.ω ξ.1.ρ (markedSideTime C J O D σ ξ.1 (hdom σ ξ)) x)
      (hray σ) x hx
    refine ⟨f, hfm, hfeq.mono ?_⟩
    rintro ξ ⟨hξU, heq⟩
    refine ⟨hdom σ ⟨ξ, hξU⟩, ?_⟩
    cases σ <;> exact heq
  constructor
  · intro σ n v
    obtain ⟨f, hfm, hfeq⟩ := hversion σ n
    apply (MarkedCoalescenceAux.measurableSet_ray_range hfm v).nullMeasurableSet.congr
    filter_upwards [hfeq] with ξ hξ
    obtain ⟨h, heq⟩ := hξ
    apply propext
    rw [heq]
    exact ⟨fun hv => ⟨h, hv⟩, fun ⟨_, hv⟩ => hv⟩
  · intro σ m n
    obtain ⟨f, hfm, hfeq⟩ := hversion σ m
    obtain ⟨g, hgm, hgeq⟩ := hversion σ n
    apply (PartB.Transfer.measurableSet_coalesce hfm hgm).nullMeasurableSet.congr
    filter_upwards [hfeq, hgeq] with ξ hξ hξ'
    obtain ⟨h, heq⟩ := hξ
    obtain ⟨h', heq'⟩ := hξ'
    apply propext
    rw [heq, heq']
    exact ⟨fun hv => ⟨h, hv⟩, fun ⟨_, hv⟩ => hv⟩

end AhlbergHoffman.A2.PartF
