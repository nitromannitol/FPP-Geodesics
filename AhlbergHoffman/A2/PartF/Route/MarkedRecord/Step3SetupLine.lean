/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.PlusSideSymmetricMeasurable
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3Setup
public import AhlbergHoffman.A2.PartE.Infra.SignedDist
public import AhlbergHoffman.A2.PartE.Route.Bridge

/-!
# The step cocycle `K_U^{(m)}` along the oriented line: deterministic and measurability facts

* `stepDist_line_eq`, `stepDist_translate_line`, `stepDist_add_line`: along an injective oriented line the signed step
  distance is the index difference, a translate of the line by `-z` with corresponding arrows has the same distances,
  and the distances add (the deterministic core of the cocycle identity);
* `aemeasurable_apply_countable`: `ξ ↦ f (N ξ) ξ` is a.e. measurable for a.e. measurable `f n` and `ℤ`-valued `N`;
* `measLineSucc`: the successor `v ↦ markedLineSucc` is `M_var`-a.e. equal to a family of Borel maps (the joint
  Borel measurability of the arrow field and of the side times, as in the measurability of the side rays).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

theorem stepDist_line_eq {d : Vertex → Vertex} {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ)
    (hs : ∀ k : ℤ, ℓ (k + 1) = ℓ k + d (ℓ k)) (i j : ℤ) : PartE.stepDist d (ℓ i) (ℓ j) = j - i := by
  rw [PartE.stepDist_eq_signedDist]
  exact PartE.signedDist_line hℓ (fun k => (hs k).symm) i j

theorem stepDist_translate_line {d d' : Vertex → Vertex} {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ)
    (hs : ∀ k : ℤ, ℓ (k + 1) = ℓ k + d (ℓ k)) (z : Vertex) (hcov : ∀ k : ℤ, d' (ℓ k - z) = d (ℓ k))
    (i j : ℤ) : PartE.stepDist d' (ℓ i - z) (ℓ j - z) = PartE.stepDist d (ℓ i) (ℓ j) := by
  have hℓ' : Function.Injective fun k => ℓ k - z := fun a b h => hℓ (sub_left_injective h)
  have hs' : ∀ k : ℤ, (fun k => ℓ k - z) (k + 1) = (fun k => ℓ k - z) k + d' ((fun k => ℓ k - z) k) := by
    intro k
    simp only
    rw [hcov k, hs k]
    abel
  rw [stepDist_line_eq hℓ' hs' i j, stepDist_line_eq hℓ hs i j]

theorem stepDist_add_line {d d' : Vertex → Vertex} {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ)
    (hs : ∀ k : ℤ, ℓ (k + 1) = ℓ k + d (ℓ k)) (z : Vertex) (hcov : ∀ k : ℤ, d' (ℓ k - z) = d (ℓ k))
    (a₀ b c : ℤ) :
    PartE.stepDist d (ℓ a₀) (ℓ c) =
      PartE.stepDist d (ℓ a₀) (ℓ b) + PartE.stepDist d' (ℓ b - z) (ℓ c - z) := by
  rw [stepDist_translate_line hℓ hs z hcov b c, stepDist_line_eq hℓ hs a₀ c, stepDist_line_eq hℓ hs a₀ b,
    stepDist_line_eq hℓ hs b c]
  ring

/-- `ξ ↦ f (N ξ) ξ` is a.e. measurable for a.e. measurable `f n` and an a.e. measurable `ℤ`-valued `N`. -/
theorem aemeasurable_apply_countable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : ℤ → α → β} (hf : ∀ n, AEMeasurable (f n) μ) {N : α → ℤ} (hN : AEMeasurable N μ) :
    AEMeasurable (fun a => f (N a) a) μ := by
  have hF : Measurable fun p : α × ℤ => (hf p.2).mk (f p.2) p.1 :=
    measurable_from_prod_countable_left fun n => (hf n).measurable_mk
  refine (hF.comp (measurable_id.prodMk hN.measurable_mk)).aemeasurable.congr ?_
  filter_upwards [hN.ae_eq_mk, ae_all_iff.2 fun n => (hf n).ae_eq_mk] with a h1 h2
  show (hf (hN.mk N a)).mk (f (hN.mk N a)) a = f (N a) a
  rw [← h1]
  exact (h2 (N a)).symm

/-- Statement of the existence of Borel versions of the successors along the sides. -/
abbrev MeasLineSuccStmt : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
    {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
    (_ : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (_ : Ms = Mstar A₀ t₀ γ hc.2.2.1) (_ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (_ : 1 ≤ H₀) (_ : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (_ : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (_ : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (_ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (_ : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (_ : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (_ : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (_ : IsMarkedCurrent P μ J O Ms Xb D M),
    ∃ ψ : Bool → Vertex → MarkedState D → Vertex, (∀ σ v, Measurable (ψ σ v)) ∧
      ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ) (v : Vertex),
        ψ σ v ξ = markedLineSucc C J O D G σ ξ h v

theorem measLineSucc (hF738 : Stmt.F738) (hF748 : Stmt.F748) (hF806 : Stmt.F806) : MeasLineSuccStmt := by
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
  have hψ : ∀ (σ : Bool) (v : Vertex), ∃ g : MarkedState D → Vertex, Measurable g ∧
      ∀ (ξ : MarkedState D) (hξ : ξ ∈ U), g ξ = markedLineSucc C J O D G σ ξ (hdom σ ⟨ξ, hξ⟩) v := by
    intro σ v
    have hm : Measurable (fun ξ : U => markedRay G ξ.1.ω ξ.1.ρ (markedSideTime C J O D σ ξ.1 (hdom σ ξ)) v 1) :=
      (measurable_pi_apply 1).comp (hray σ v)
    obtain ⟨g, hgm, hg⟩ := (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hm
      (fun _ => inferInstance)
    exact ⟨g, hgm, fun ξ hξ => congrFun hg ⟨ξ, hξ⟩⟩
  choose g hgm hg using hψ
  refine ⟨g, hgm, ?_⟩
  filter_upwards [hfull] with ξ hξ σ h v
  exact hg σ v ξ hξ

end MarkedRecordAux

end AhlbergHoffman.A2.PartF
