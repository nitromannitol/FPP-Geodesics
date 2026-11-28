/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsBlockPositions
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
/-!
# Telescoping the marked record defect

The translated blocks concatenate along one tight
trajectory. Their edge-defect sums telescope to passage time minus the
reference cocycle.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem marked_record_defect_sum (hF862 : Stmt.F862) (hF855 : Stmt.F855) (hF809 : Stmt.F809)
    (hF859 : Stmt.F859) (hF856 : Stmt.F856) (hF854 : Stmt.F854)
    (hF711 : Stmt.F711) (hF712 : Stmt.F712) (hF502 : Stmt.F502)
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
    ∀ q : ℕ, ∑ i ∈ Finset.range q, (if h : markedSideDomain C J O D σ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) then markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ((PartE.inducedMap (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀))^[i] ξ) h else 0) = (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))) : ℝ) - refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ (q : ℤ))) := by
  let ν := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let U := markedRecordSet P μ C J O Ms Xb D G ι σ R₀
  let I := PartE.inducedMap (markedStep D) U
  let K := fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
    markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h else 0
  let F := fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
    markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0
  let g := fun (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) => markedLineVertex C J O D G σ ξ h
  let N := fun (ξ : MarkedState D) (q : ℕ) => PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ)
  have hblocks := marked_record_blocks hF862 hF855 hF809 hF859 hF856
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hside := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  let := hside.1
  have hret := hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hUm := (hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2.1
  have hpoints : ∀ᵐ ξ ∂ν, ξ ∈ U → ∀ h : markedSideDomain C J O D σ ξ,
      1 ≤ markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h :=
    hret.2.2.2.2.mono fun ξ hx hξ h => ((hx hξ).2.2.2 h).1
  have hall := ae_cond_iterates hUm hret.1.1 hret.1.2 hpoints
  have hac := markedSideMeasure_absolutelyContinuous P μ C J O Ms Xb D G M ι σ
  have hW := hac.ae_le (hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ).2.2
  have hcov := hac.ae_le (hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM)
  have htight := (hF854 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).1
  have hvar := hF711 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hend := hF712 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hshift := hF502 P hP hμ hQ hC hJ hO
  obtain ⟨E, _, hE, hEM⟩ := exists_measurable_env hM (htight.and (hvar.and (hend.and hshift)))
  have henv := hac.ae_le (ae_markedMeasure_of_ae hEM)
  filter_upwards [hblocks, hall, hW, hcov, henv] with ξ hbl hallξ hw hcξ hξE hξ
  have hsig : ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ := hξ.1.1.1
  have hs : ξ ∈ markedSigma P μ J O Ms Xb D := markedGood_subset_markedSigma P μ C J O Ms Xb D G
    (markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hsig.1)
  have hall' := hallξ hξ
  let H := fun q : ℕ => (hall' q).1.2.choose
  let h : markedSideDomain C J O D σ ξ := hξ.2.choose
  have hpos (q : ℕ) : 1 ≤ K (I^[q] ξ) := by
    change 1 ≤ if h : markedSideDomain C J O D σ (I^[q] ξ) then
      markedRecordStep P μ C J O Ms Xb D G ι σ R₀ (I^[q] ξ) h else 0
    rw [dite_eq_left (H q)]
    exact (hall' q).2 (H q)
  have hit (q : ℕ) : I^[q] ξ = markedIter D (N ξ q) ξ := marked_induced_iterate D U ξ q
  have hωq (q : ℕ) : (I^[q] ξ).ω = latticeShift (markedZ D ξ (N ξ q)) ξ.ω := by
    rw [hit q]
    exact (hcξ _).1
  have hρq (q : ℕ) : (I^[q] ξ).ρ = ξ.ρ := by rw [hit q]; exact (hcξ _).2.1
  obtain ⟨ht, hv, he, hsh⟩ := hE ξ.ω hξE
  have hρ := hs.2.1
  have ha := (hv ξ.ρ hρ _ (markedSideTime_mem σ ξ h).2).1
  have hL : 0 ≤ D.L ξ.ω ξ.ρ := ξ.time_window.1.le.trans ξ.time_window.2.le
  have hb : Additive (refCocycle O ι ξ.ρ ξ.ω) := by
    have hp := (hv ξ.ρ hρ 0 ⟨le_rfl, hL⟩).1
    have hm := (hv ξ.ρ hρ _ ⟨hL, le_rfl⟩).1
    cases ι
    · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hρ).2] using hm
    · simpa only [refCocycle, ite_true, ← (he ξ.ρ hρ).1] using hp
  have htline := ht ξ rfl hs σ h (markedW C J O D G σ ξ 0)
  have hrcov (z x y : Vertex) : refCocycle O ι ξ.ρ (latticeShift z ξ.ω) x y =
      refCocycle O ι ξ.ρ ξ.ω (x + z) (y + z) := by
    have heq := hsh z ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ x y
    cases ι
    · exact heq.2.2.2.2.2.1
    · exact heq.2.2.2.2.1
  let f := fun k : ℕ => refDefect O ι ξ.ρ ξ.ω (g ξ h k) (g ξ h (k + 1))
    (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k)
  have hblock (q : ℕ) : F (I^[q] ξ) = ∑ k ∈ Finset.range (K (I^[q] ξ)).toNat,
      f ((∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat + k) := by
    change (if h : markedSideDomain C J O D σ (I^[q] ξ) then
      markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ (I^[q] ξ) h else 0) = _
    rw [dite_eq_left (H q)]
    change (∑ k ∈ Finset.range (markedRecordStep P μ C J O Ms Xb D G ι σ R₀ (I^[q] ξ) (H q)).toNat, _) = _
    have hKeq : K (I^[q] ξ) = markedRecordStep P μ C J O Ms Xb D G ι σ R₀ (I^[q] ξ) (H q) := dite_eq_left (H q)
    rw [hKeq]
    apply Finset.sum_congr rfl
    intro k hk
    have hx := (hbl hξ q).2 h (H q) k
    have hy := (hbl hξ q).2 h (H q) (k + 1)
    have hz := refDefect_shift ι (markedZ D ξ (N ξ q)) (hrcov _) hx hy
      (markedRay_adj G (I^[q] ξ).ω (I^[q] ξ).ρ (markedSideTime C J O D σ (I^[q] ξ) (H q))
        (markedW C J O D G σ (I^[q] ξ) 0) k)
      (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0)
        ((∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat + k))
    change refDefect O ι (I^[q] ξ).ρ (I^[q] ξ).ω _ _ _ = _
    rw [hωq q, hρq q]
    exact hz
  have hA : ∀ q : ℕ, (∑ i ∈ Finset.range q, F (I^[i] ξ)) =
      ∑ k ∈ Finset.range (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat, f k := by
    intro q
    induction q with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Int.toNat_zero]
    | succ q ih =>
      have hnat : (∑ i ∈ Finset.range (q + 1), K (I^[i] ξ)).toNat =
          (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat + (K (I^[q] ξ)).toNat := by
        rw [Finset.sum_range_succ]
        exact Int.toNat_add ((Int.natCast_nonneg q).trans (hbl hξ q).1) ((by norm_num : (0 : ℤ) ≤ 1).trans (hpos q))
      rw [Finset.sum_range_succ, ih, hblock q, hnat, Finset.sum_range_add]
  intro q
  have hendpt : markedW C J O D G σ ξ (N ξ q) =
      g ξ h (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat := by
    have heq := (hw hsig (N ξ q) 0).2
    rw [add_zero, ← hit q] at heq
    have hv := (hbl hξ q).2 h (H q) 0
    rw [Nat.add_zero] at hv
    exact heq.trans ((add_comm _ _).trans hv)
  have hsumm := sum_refDefect_markedLine σ ι ξ h ha hb htline.1 htline.2.1
    (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat
  change (∑ i ∈ Finset.range q, F (I^[i] ξ)) = _
  rw [hA q]
  change (∑ k ∈ Finset.range _, f k) =
    (passageTime ξ.ω (markedW C J O D G σ ξ 0) (g ξ h (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat) : ℝ) -
    refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (g ξ h (∑ i ∈ Finset.range q, K (I^[i] ξ)).toNat) at hsumm
  rw [← hendpt] at hsumm
  exact hsumm

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
