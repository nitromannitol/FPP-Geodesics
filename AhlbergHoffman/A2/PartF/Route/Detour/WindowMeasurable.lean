/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Measurability of the detour windows

Borel detour level relations on a full event
have null measurable projections. The strict upper level sets of the
supremum of finite detours give measurability in the completed space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace DetourAux

/-- Restrict the measurable detour function to a Borel family of bigeodesics. -/
theorem measurableSet_detour_level (hF404 : Stmt.F404)
    {Ω : Set Config} {x : Vertex} {I : Set Slope} {Pstar : List Vertex}
    (hG : MeasurableSet {p : Config × (ℤ → Vertex) | p.1 ∈ Ω ∧ p.2 ∈ Qbi p.1 x I Pstar})
    {S : Set EReal} (hS : MeasurableSet S) :
    MeasurableSet {p : Config × (ℤ → Vertex) | p.1 ∈ Ω ∧
      ∃ h : p.2 ∈ Qbi p.1 x I Pstar,
        detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈ S} := by
  let G := {p : Config × (ℤ → Vertex) | p.1 ∈ Ω ∧ p.2 ∈ Qbi p.1 x I Pstar}
  let f : G → {p : Config × (ℤ → Vertex) //
      p.2 0 = x ∧ Function.Injective p.2 ∧ IsBigeodesic p.1 p.2} :=
    fun p => ⟨p.1, Qbi.zero p.2.2, Qbi.injective p.2.2, Qbi.isBigeodesic p.2.2⟩
  have hf : Measurable f := measurable_subtype_coe.subtype_mk
  have hm := hG.subtype_image (((hF404 x Pstar.length).2.comp hf) hS)
  convert hm using 1
  ext p
  constructor
  · rintro ⟨hΩ, hq, hd⟩
    exact ⟨⟨p, hΩ, hq⟩, hd, rfl⟩
  · rintro ⟨p', hd, rfl⟩
    exact ⟨p'.2.1, p'.2.2, hd⟩

/-- Removing a full-event restriction from a projection preserves null measurability. -/
theorem nullMeasurableSet_projection_of_full (P : Measure Config) [SFinite P]
    {Ω : Set Config} (hΩ : ∀ᵐ ω ∂P, ω ∈ Ω)
    {E : Set (Config × (ℤ → Vertex))} (hE : MeasurableSet (E ∩ Prod.fst ⁻¹' Ω)) :
    NullMeasurableSet (Prod.fst '' E) P := by
  have hm := nullMeasurableSet_image_fst hE P
  apply hm.congr
  filter_upwards [hΩ] with ω hω
  apply propext
  constructor
  · rintro ⟨p, hp, heq⟩
    exact ⟨p, hp.1, heq⟩
  · rintro ⟨p, hp, heq⟩
    exact ⟨p, ⟨hp, show p.1 ∈ Ω from heq.symm ▸ hω⟩, heq⟩

end DetourAux

/-- The detour window relations and the finite-detour supremum window are null measurable. -/
theorem Route.F410 (hF404 : Stmt.F404) (hF302 : Stmt.F302)
    (hF202 : Stmt.F202) : Stmt.F410 := by
  intro P _ hP μ hμ Q hQ J hJ α β hI Pstar hPstar t₀ δ₀ γ hc M _ E₁ E₂ hE₁ hE₂
  obtain ⟨C, hC⟩ := hF202 P hP
  obtain ⟨Ω, hΩ, hΩae, hgraph⟩ := hF302 P hP hμ hQ hC hJ.isChartArc
  have hG := hgraph 0 α β hI Pstar hPstar
  have hlevel (S : Set EReal) (hS : MeasurableSet S) :
      MeasurableSet ({p : Config × (ℤ → Vertex) | ∃ h : p.2 ∈ Qbi p.1 0
        (J.openBin μ α β) Pstar, detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈ S} ∩
          Prod.fst ⁻¹' Ω) := by
    convert DetourAux.measurableSet_detour_level hF404 hG hS using 1
    ext p
    exact and_comm
  have hm1 : MeasurableSet (E₁ ∩ Prod.fst ⁻¹' Ω) := by
    rw [hE₁]
    exact hlevel _ measurableSet_Ioo
  have hm2 : MeasurableSet (E₂ ∩ Prod.fst ⁻¹' Ω) := by
    rw [hE₂]
    exact hlevel _ measurableSet_Ioo
  have hproj (S : Set EReal) (hS : MeasurableSet S) :
      NullMeasurableSet (Prod.fst '' {p : Config × (ℤ → Vertex) |
        ∃ h : p.2 ∈ Qbi p.1 0 (J.openBin μ α β) Pstar,
          detourInfty p.1 p.2 (Qbi.isBigeodesic h) Pstar.length ∈ S}) P :=
    DetourAux.nullMeasurableSet_projection_of_full P hΩae (hlevel S hS)
  have hupper (a : EReal) : NullMeasurableSet
      {ω | a < detourMax ω 0 (J.openBin μ α β) Pstar} P := by
    convert hproj (Ioo a ⊤) measurableSet_Ioo using 1
    ext ω
    simp only [mem_ofPred_eq, mem_image, Prod.exists,
      exists_and_right, exists_eq_right, mem_Ioo]
    change (a < sSup _) ↔ _
    rw [lt_sSup_iff]
    constructor
    · rintro ⟨d, ⟨q, hq, rfl, hfin⟩, hd⟩
      exact ⟨q, hq, hd, hfin⟩
    · rintro ⟨q, hq, hd, hfin⟩
      exact ⟨_, ⟨q, hq, rfl, hfin⟩, hd⟩
  have hmeas : @Measurable (NullMeasurableSpace Config P) EReal _ _
      (fun ω => detourMax ω 0 (J.openBin μ α β) Pstar) :=
    measurable_of_Ioi hupper
  refine ⟨⟨Ω, hΩ, (mem_ae_iff_prob_eq_one hΩ).1 hΩae, hm1, hm2⟩,
    DetourAux.nullMeasurableSet_projection_of_full P hΩae hm1,
    DetourAux.nullMeasurableSet_projection_of_full P hΩae hm2,
    hmeas measurableSet_Ico, ?_⟩
  intro ω hω
  have hδ : M - δ₀ / 4 < M := by linarith [hc.2.1]
  have hlt : ((M - δ₀ / 4 : ℝ) : EReal) < detourMax ω 0 (J.openBin μ α β) Pstar :=
    (EReal.coe_lt_coe_iff.mpr hδ).trans_le hω.1
  unfold detourMax at hlt
  obtain ⟨d, ⟨q, hq, rfl, hfin⟩, hd⟩ := lt_sSup_iff.mp hlt
  refine ⟨(ω, q), ?_, rfl⟩
  rw [hE₁]
  have hbound : detourInfty ω q (Qbi.isBigeodesic hq) Pstar.length ≤
      detourMax ω 0 (J.openBin μ α β) Pstar := le_sSup ⟨q, hq, rfl, hfin⟩
  exact ⟨hq, hd, hbound.trans_lt hω.2⟩

end AhlbergHoffman.A2.PartF
