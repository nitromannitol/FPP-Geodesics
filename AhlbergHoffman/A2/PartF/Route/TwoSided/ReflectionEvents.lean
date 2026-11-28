/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionShift
public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents

/-!
# Measurable invariant restriction of the heavy-bin events

The covariance and measurability of the cone height and of the edge-bin event give an exactly covariant measurable family
agreeing almost surely, at every vertex, with the original heavy-bin family.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

theorem heavyBigeoSlopes_subset_bigeoSlopes (μ : PlaneNorm) (J : Chart) (t₀ : ℝ)
    (ω : Config) (x : Vertex) :
    heavyBigeoSlopes μ J t₀ ω x ⊆ bigeoSlopes ω x := by
  rintro ρ ⟨_, _, _, _, q, hq, hlin, _⟩
  exact ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hlin⟩

/-- A rational open bin is contained in the chart interior. -/
theorem openBin_subset_int_of_homeomorph (hF231 : Stmt.F231)
    {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChart P μ Q J) {α β : Slope} (hI : IsRationalBin μ Q J α β) :
    J.openBin μ α β ⊆ J.int μ := by
  obtain ⟨e, he⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hb (a : Slope) (ha : a ∈ J.arc μ) :
      Chart.r J.ρl ≤ Chart.r a ∧ Chart.r a ≤ Chart.r J.ρr := by
    have h := (e ⟨a, ha⟩).property
    change Chart.r J.ρl ≤ (e ⟨a, ha⟩ : ℝ) ∧ (e ⟨a, ha⟩ : ℝ) ≤ Chart.r J.ρr at h
    rwa [he] at h
  intro ρ hρ
  refine ⟨hρ.1.1, ?_⟩
  rcases hρ.1.2 with hl | hr | h
  · rw [hl] at hρ
    exact False.elim ((not_lt_of_ge (hb α hI.2.1).1) hρ.2.1)
  · rw [hr] at hρ
    exact False.elim ((not_lt_of_ge (hb β hI.2.2.2.1).2) hρ.2.2)
  · exact h

/-- The heavy-bin event at the origin is a union over incident heavy edges. -/
theorem heavy_bin_eq_iUnion_edgeBinEvent (μ : PlaneNorm) (C : Canon) (J : Chart)
    (t₀ H₀ : ℝ) (I : Set Slope) :
    {ω | ω ∈ heavyEventA μ C J t₀ H₀ 0 ∧ (heavyBigeoSlopes μ J t₀ ω 0 ∩ I).Nonempty} =
      ⋃ e : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
        edgeBinEvent C J t₀ H₀ e.1 (I ∩ J.int μ) := by
  ext ω
  constructor
  · rintro ⟨hA, ρ, ⟨hρJ, e, he, hwt, q, hq, hlin, huse⟩, hρI⟩
    refine mem_iUnion.mpr ⟨⟨e, he⟩, ⟨hwt, hA.1⟩, q, ?_, huse⟩
    exact ⟨hq.1, hq.2.1, hq.2.2.1, ⟨ρ, ⟨hρI, hρJ⟩, hlin⟩, hq.2.2.2.2⟩
  · intro h
    obtain ⟨e, ⟨hwt, hheight⟩, q, hq, huse⟩ := mem_iUnion.mp h
    obtain ⟨ρ, ⟨hρI, hρJ⟩, hlin⟩ := hq.2.2.2.1
    have hρ : ρ ∈ heavyBigeoSlopes μ J t₀ ω 0 :=
      ⟨hρJ, e.1, e.2, hwt, q, Qbi_mono inter_subset_right hq, hlin, huse⟩
    exact ⟨⟨hheight, ⟨ρ, hρ⟩⟩, ρ, hρ, hρI⟩

/-- Bins can be intersected with the chart interior without changing the heavy-bin event. -/
theorem edgeBinEvent_inter_int {μ : PlaneNorm} {C : Canon} {J : Chart} {α β : Slope}
    (hsub : J.openBin μ α β ⊆ J.int μ) (t₀ H₀ : ℝ) (e : Edge) :
    edgeBinEvent C J t₀ H₀ e (J.openBin μ α β ∩ J.int μ) =
      edgeBinEvent C J t₀ H₀ e (J.openBin μ α β) := by
  rw [inter_eq_left.mpr hsub]

/-- An invariant full set supplies an exactly measurable and covariant restriction. -/
theorem exists_binEventFamily_ae_eq (hF233 : Stmt.F233) (hF330 : Stmt.F330)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    {α β : Slope} (hI : IsRationalBin μ Q J α β) {H₀ : ℝ} (hH₀ : 1 ≤ H₀)
    (hsub : J.openBin μ α β ⊆ J.int μ) :
    ∃ B : Vertex → Set Config, IsBinEventFamily C J H₀ (J.openBin μ α β) B ∧
      ∀ᵐ ω ∂P, ∀ y : Vertex, ω ∈ B y ↔
        ω ∈ heavyEventA μ C J t₀ H₀ y ∧ (heavyBigeoSlopes μ J t₀ ω y ∩ J.openBin μ α β).Nonempty := by
  obtain ⟨Ω, hΩ, hΩae, hΩbins⟩ := hF330 P hP hμ hQ hC hJ hc
  have hcov := (hF233 P hP hμ hQ hC hJ).1
  have hall : ∀ᵐ ω ∂P, ω ∈ Ω ∧ ∀ z u : Vertex,
      coneHeight C J (latticeShift z ω) u = coneHeight C J ω (u + z) := by
    have hs : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ u : Vertex,
        coneHeight C J (latticeShift z ω) u =
          coneHeight C J (latticeShift u (latticeShift z ω)) 0 :=
      ae_all_iff.mpr fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae hcov
    filter_upwards [hΩae, hcov, hs] with ω hΩω hω hs
    exact ⟨hΩω, fun z u => by
      rw [hs z u, hω (u + z), latticeShift_latticeShift, add_comm z u]⟩
  obtain ⟨E, hE, hEnull, hEinv, hgood⟩ :=
    PartD.exists_invariant_measurableSet_of_ae hP.ergodic.1 hall
  let A : Vertex → Set Config := fun y =>
    {ω | ω ∈ heavyEventA μ C J t₀ H₀ y ∧ (heavyBigeoSlopes μ J t₀ ω y ∩ J.openBin μ α β).Nonempty}
  have hA0 : MeasurableSet (E ∩ A 0) := by
    have heq : E ∩ A 0 = E ∩ (Ω ∩ ⋃ e : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
        edgeBinEvent C J t₀ H₀ e.1 (J.openBin μ α β)) := by
      rw [show A 0 = ⋃ e : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)},
        edgeBinEvent C J t₀ H₀ e.1 (J.openBin μ α β) from by
          dsimp only [A]
          rw [heavy_bin_eq_iUnion_edgeBinEvent]
          simp_rw [edgeBinEvent_inter_int hsub]]
      ext ω
      exact ⟨fun h => ⟨h.1, (hgood ω h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [heq, inter_iUnion]
    exact hE.inter (MeasurableSet.iUnion fun e => hΩbins H₀ hH₀ e.1 e.2 α β hI)
  let B : Vertex → Set Config := fun y => latticeShift y ⁻¹' (E ∩ A 0)
  have heq : ∀ y, B y = E ∩ A y := by
    intro y
    ext ω
    change (latticeShift y ω ∈ E ∧ latticeShift y ω ∈ A 0) ↔ ω ∈ E ∧ ω ∈ A y
    have hEy : latticeShift y ω ∈ E ↔ ω ∈ E := by
      change ω ∈ latticeShift y ⁻¹' E ↔ ω ∈ E
      rw [hEinv]
    rw [hEy]
    apply and_congr_right
    intro hω
    have ha := heavyEventA_translate (μ := μ) ((hgood ω hω).2 y) t₀ H₀ 0
    have hh := heavyBigeoSlopes_translate μ J t₀ ω y 0
    simp only [zero_add] at ha hh
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [ha, hh]
  refine ⟨B, ?_, ?_⟩
  · intro y _
    refine ⟨hA0.preimage (measurable_latticeShift y), ?_, ?_⟩
    · intro ω hω
      rw [heq] at hω
      obtain ⟨_, hA, ρ, hρ, hρbin⟩ := hω
      refine ⟨hA.1 y ?_, ρ, heavyBigeoSlopes_subset_bigeoSlopes μ J t₀ ω y hρ, hρbin⟩
      simp only [mem_boxK, mem_cubeK, sub_self, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
      norm_num
    · change latticeShift y ⁻¹' (E ∩ A 0) = latticeShift y ⁻¹' B 0
      congr 1
      change E ∩ A 0 = latticeShift 0 ⁻¹' (E ∩ A 0)
      ext ω
      change ω ∈ E ∩ A 0 ↔ latticeShift 0 ω ∈ E ∩ A 0
      rw [latticeShift_zero]
  · have hEae : ∀ᵐ ω ∂P, ω ∈ E := hEnull
    filter_upwards [hEae] with ω hω y
    rw [heq]
    exact and_iff_right hω

/-- First return depends only on the pointwise membership of the family. -/
theorem isFirstReturn_congr {H₀ : ℝ} {B B' : Vertex → Set Config} {ω : Config}
    (h : ∀ y, ω ∈ B y ↔ ω ∈ B' y) (x y : Vertex) :
    IsFirstReturn H₀ B x ω y ↔ IsFirstReturn H₀ B' x ω y := by
  simp only [IsFirstReturn, h]

/-- The crossing-excess relation has the same pointwise invariance. -/
theorem isCrossingExcess_congr {H₀ : ℝ} {C : Canon} {α β : Slope}
    {B B' : Vertex → Set Config} {ω : Config}
    (h : ∀ y, ω ∈ B y ↔ ω ∈ B' y) (x : Vertex) (v : ℝ) :
    IsCrossingExcess H₀ C α β B x ω v ↔ IsCrossingExcess H₀ C α β B' x ω v := by
  simp only [IsCrossingExcess, h, isFirstReturn_congr h]

end TwoSidedAux
end AhlbergHoffman.A2.PartF
