/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsBlocks
/-!
# Positions of successive marked record blocks

Every record step is positive. Covariance and
induction concatenate the blocks into the forward trajectory of the line.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem marked_record_blocks (hF862 : Stmt.F862) (hF855 : Stmt.F855) (hF809 : Stmt.F809)
    (hF859 : Stmt.F859) (hF856 : Stmt.F856)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (hXb : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (hG : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M)
    (ι σ : Bool)
    (hσ : 0 < markedSplitMeasure P μ C J O Ms Xb D G M ι (markedSigmaSide P μ C J O Ms Xb D G ι σ))
    (R₀ : ℕ)
    (hR₀ : 0 < markedSideMeasure P μ C J O Ms Xb D G M ι σ (markedBase P μ C J O Ms Xb D G ι σ R₀)) :
    ∀ᵐ (ξ : MarkedState D) ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ),
      ξ ∈ markedRecordSet P μ C J O Ms Xb D G ι σ R₀ →
    ∀ q : ℕ, (q : ℤ) ≤ (∑ i ∈ Finset.range q, (if h' : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) then markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) h' else 0)) ∧
        ∀ (h : markedSideDomain C J O D σ ξ) (hq : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[q] ξ)) (k : ℕ),
          markedLineVertex C J O D G σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[q] ξ) hq k + markedZ D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ)) = markedLineVertex C J O D G σ ξ h ((∑ i ∈ Finset.range q, (if h' : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) then markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) h' else 0)).toNat + k) := by
  let ν := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let U := markedRecordSet P μ C J O Ms Xb D G ι σ R₀
  let I := PartE.inducedMap (markedStep D) U
  let K := fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
    markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h else 0
  let g := fun (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) => markedLineVertex C J O D G σ ξ h
  let N := fun (ξ : MarkedState D) (q : ℕ) => PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ)
  have hside := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  let := hside.1
  have hret := hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hUm := (hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2.1
  have hpoints : ∀ᵐ ξ ∂ν, ξ ∈ U → ∀ h : markedSideDomain C J O D σ ξ,
      1 ≤ markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h ∧
      markedW C J O D G σ ξ (PartE.returnTime (markedStep D) U ξ : ℤ) =
        g ξ h (markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h).toNat := by
    filter_upwards [hret.2.2.2.2] with ξ hx hξ h
    exact (hx hξ).2.2.2 h
  have hall := ae_cond_iterates hUm hret.1.1 hret.1.2 hpoints
  have hac := markedSideMeasure_absolutelyContinuous P μ C J O Ms Xb D G M ι σ
  have hW := hac.ae_le (hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ).2.2
  have hcov := hac.ae_le (hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM)
  filter_upwards [hall, hW, hcov] with ξ hallξ hw hcξ hξ
  have hsig : ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ := hξ.1.1.1
  have hall' := hallξ hξ
  let H := fun q : ℕ => (hall' q).1.2.choose
  have hpos (q : ℕ) : 1 ≤ K (I^[q] ξ) := by
    rw [show K (I^[q] ξ) = markedRecordStep P μ C J O Ms Xb D G ι σ R₀ (I^[q] ξ) (H q) from dite_eq_left (H q)]
    exact ((hall' q).2 (H q)).1
  have hstep (q : ℕ) : markedW C J O D G σ (I^[q] ξ)
      (PartE.returnTime (markedStep D) U (I^[q] ξ) : ℤ) = g (I^[q] ξ) (H q) (K (I^[q] ξ)).toNat := by
    change markedW C J O D G σ (I^[q] ξ) _ = g (I^[q] ξ) (H q)
      (if h : markedSideDomain C J O D σ (I^[q] ξ) then
        markedRecordStep P μ C J O Ms Xb D G ι σ R₀ (I^[q] ξ) h else 0).toNat
    rw [dite_eq_left (H q)]
    exact ((hall' q).2 (H q)).2
  have hit (q : ℕ) : I^[q] ξ = markedIter D (N ξ q) ξ := marked_induced_iterate D U ξ q
  have hN (q : ℕ) : N ξ (q + 1) = N ξ q + (PartE.returnTime (markedStep D) U (I^[q] ξ) : ℤ) :=
    Finset.sum_range_succ _ _
  have hroot (q : ℕ) : g (I^[q] ξ) (H q) 0 + markedZ D ξ (N ξ q) = markedW C J O D G σ ξ (N ξ q) := by
    have he := (hw hsig (N ξ q) 0).2
    rw [add_zero, ← hit q] at he
    exact (add_comm _ _).trans he.symm
  have hmem (k : ℕ) : g ξ (H 0) k ∈ markedLimInf C J O D G σ ξ :=
    markedLineVertex_mem_liminf σ ξ (H 0) (hw hsig 0 0).1 k
  have hblocks : ∀ q : ℕ, (q : ℤ) ≤ ∑ i ∈ Finset.range q, K (I^[i] ξ) ∧
      ∀ k : ℕ, g (I^[q] ξ) (H q) k + markedZ D ξ (N ξ q) =
        g ξ (H 0) ((∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat + k) := by
    intro q
    induction q with
    | zero =>
      refine ⟨by simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, le_refl], fun k => ?_⟩
      simp only [Function.iterate_zero_apply, N, Nat.cast_zero, PartE.returnIndex_zero, markedZ_zero, add_zero,
        Finset.range_zero, Finset.sum_empty, Int.toNat_zero, zero_add]
    | succ q ih =>
      have hKn := hpos q
      have he := (hw hsig (N ξ q) (PartE.returnTime (markedStep D) U (I^[q] ξ))).2
      rw [← hit q, hstep q] at he
      have he' := ih.2 (K (I^[q] ξ)).toNat
      have hnat : (∑ i ∈ Finset.range (q + 1), K (I^[i] ξ)).toNat =
          (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat + (K (I^[q] ξ)).toNat := by
        rw [Finset.sum_range_succ]
        exact Int.toNat_add (by omega) (by omega)
      have hend : markedW C J O D G σ ξ (N ξ (q + 1)) =
          g ξ (H 0) (∑ i ∈ Finset.range (q + 1), K (I^[i] ξ)).toNat := by
        rw [hN q, he, hnat, ← he']
        exact add_comm _ _
      have h0 : g (I^[q + 1] ξ) (H (q + 1)) 0 + markedZ D ξ (N ξ (q + 1)) =
          g ξ (H 0) (∑ i ∈ Finset.range (q + 1), K (I^[i] ξ)).toNat := (hroot (q + 1)).trans hend
      have hscov : ∀ v ∈ markedLimInf C J O D G σ ξ,
          markedLineSucc C J O D G σ (I^[q + 1] ξ) (H (q + 1)) (v - markedZ D ξ (N ξ (q + 1))) =
            markedLineSucc C J O D G σ ξ (H 0) v - markedZ D ξ (N ξ (q + 1)) := by
        intro v hv
        apply markedLineSucc_cov_of_sideRay σ ξ (I^[q + 1] ξ) (H 0) (H (q + 1)) (N ξ (q + 1)) _ _ hv
        intro m k
        have hcq := ((hcξ (N ξ (q + 1))).2.2.2 m).2.2.2 σ (H 0)
        rw [← hit (q + 1)] at hcq
        exact hcq (H (q + 1)) k
      refine ⟨?_, fun k => markedLineVertex_shift σ ξ (I^[q + 1] ξ) (H 0) (H (q + 1))
        _ _ hmem hscov h0 k⟩
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      omega
  intro q
  exact ⟨(hblocks q).1, fun h hq k => (hblocks q).2 k⟩

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
