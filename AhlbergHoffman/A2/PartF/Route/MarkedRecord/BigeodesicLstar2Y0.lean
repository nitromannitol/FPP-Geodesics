/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstar2
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradiction2Unbounded
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Recurrence
public import AhlbergHoffman.A2.PartE.Route.VertexKey

/-!
# The first limiting vertex and its translates

Countable Boolean operations give null measurability
of limiting vertex membership. The first-vertex choice is measurable in the
completed space. Covariance of the limiting sets gives membership and the
cocycle of the chosen translates.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

theorem aemeasurable_firstVertex {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A : α → Set Vertex} (hA : ∀ v, NullMeasurableSet {x | v ∈ A x} ν) :
    AEMeasurable (fun x => PartE.firstVertex (A x)) ν := by
  apply NullMeasurable.aemeasurable
  exact PartE.measurable_firstVertex (α := NullMeasurableSpace α ν) hA

theorem aemeasurable_iterate_map_eq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → α} (hf : AEMeasurable f ν) (hm : ν.map f = ν) (n : ℕ) :
    AEMeasurable f^[n] ν ∧ ν.map f^[n] = ν := by
  have hmk : MeasurePreserving (hf.mk f) ν ν :=
    ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk).symm.trans hm⟩
  have he : f^[n] =ᵐ[ν] (hf.mk f)^[n] :=
    (JumpDivergeAux.ae_iterate_eq_mk hf hm).mono fun _ h => h n
  exact ⟨(hmk.iterate n).measurable.aemeasurable.congr he.symm,
    (Measure.map_congr he).trans (hmk.iterate n).map_eq⟩

theorem ae_iterate_mem_iff {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → α} (hf : AEMeasurable f ν) (hm : ν.map f = ν) {B : Set α}
    (hB : ∀ᵐ x ∂ν, f x ∈ B ↔ x ∈ B) :
    ∀ᵐ x ∂ν, ∀ n : ℕ, f^[n] x ∈ B ↔ x ∈ B := by
  apply ae_all_iff.2
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => Iff.rfl
  | succ n ih =>
    filter_upwards [hB, ae_of_ae_map hf (hm.symm ▸ ih)] with x h0 hn
    simpa only [Function.iterate_succ_apply] using hn.trans h0

end MarkedRecordAux

theorem Route.F855 (hF848 : Stmt.F848) (hF849 : Stmt.F849)
    (hF815 : Stmt.F815) (hF809 : Stmt.F809) (hF801 : Stmt.F801)
    (hF802 : Stmt.F802) (hF805 : Stmt.F805) : Stmt.F855 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ
  let ν := markedMeasure P μ J O Ms Xb D M
  let B := markedSigmaSide P μ C J O Ms Xb D G ι σ
  have hside := (hF815 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).1
  have hlim (v : Vertex) : NullMeasurableSet {ξ : MarkedState D | v ∈ markedLimInf C J O D G σ ξ} ν := by
    have he : {ξ : MarkedState D | v ∈ markedLimInf C J O D G σ ξ} =
        ⋃ N₀ : ℕ, ⋂ N : ℕ, ⋂ (_ : N₀ ≤ N),
          {ξ : MarkedState D | ∃ h : markedSideDomain C J O D σ ξ,
            v ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)} := by
      ext ξ
      simp only [mem_ofPred_eq, markedLimInf, mem_iUnion, mem_iInter, eventually_atTop]
      constructor
      · rintro ⟨h, N₀, hh⟩
        exact ⟨N₀, fun N hN => ⟨h, hh N hN⟩⟩
      · rintro ⟨N₀, hh⟩
        obtain ⟨h, -⟩ := hh N₀ le_rfl
        exact ⟨h, N₀, fun N hN => (hh N hN).choose_spec⟩
    rw [he]
    exact NullMeasurableSet.iUnion fun N₀ => NullMeasurableSet.iInter fun N =>
      NullMeasurableSet.iInter fun _ => hside σ (-(N : ℤ)) v
  have hy : AEMeasurable (markedY0 C J O D G σ) ν := MarkedRecordAux.aemeasurable_firstVertex hlim
  obtain ⟨hf, hg, hfm, hgm⟩ := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hit (n : ℤ) : AEMeasurable (markedIter D n) ν ∧ ν.map (markedIter D n) = ν := by
    unfold markedIter
    split
    · exact MarkedRecordAux.aemeasurable_iterate_map_eq hf hfm _
    · exact MarkedRecordAux.aemeasurable_iterate_map_eq hg hgm _
  have hz := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).2
  refine ⟨hy, fun n => (hz n).1.add (( (hit n).2.symm ▸ hy).comp_aemeasurable (hit n).1), ?_⟩
  have hB := hF849 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have hBm : NullMeasurableSet B ν := hB.1.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hb := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hfin : ν (markedSigmaPlus P μ J O Ms Xb D) ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_mono (subset_univ _)).trans_lt
      (hb.2.2.trans_lt (ENNReal.mul_lt_top (by norm_num) hb.2.1))
  have hsub : B ⊆ markedSigmaPlus P μ J O Ms Xb D := by
    intro ξ hξ
    cases ι
    · exact hξ.1.1.1
    · exact hξ.1.1.1
  have hac : ν.restrict B ≪ markedPlusMeasure P μ J O Ms Xb D M :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl)).trans
      (Measure.absolutelyContinuous_smul (by simpa only [ne_eq, ENNReal.inv_eq_zero] using hfin))
  have hcov : ∀ᵐ ξ ∂ν, ξ ∈ B → ∀ n : ℤ,
      markedLimInf C J O D G σ (markedIter D n ξ) =
        (fun v => v - markedZ D ξ n) '' markedLimInf C J O D G σ ξ :=
    (ae_restrict_iff'₀ hBm).1 (hac.ae_le
      ((hF848 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).mono fun _ h => h.2 σ))
  have hmem : ∀ᵐ ξ ∂ν, ∀ n : ℤ, markedIter D n ξ ∈ B ↔ ξ ∈ B := by
    have hforward := MarkedRecordAux.ae_iterate_mem_iff hf hfm (hB.2.mono fun _ h => h.1)
    have hbackward := MarkedRecordAux.ae_iterate_mem_iff hg hgm (hB.2.mono fun _ h => h.2)
    filter_upwards [hforward, hbackward] with ξ h1 h2 n
    unfold markedIter
    split
    · exact h1 _
    · exact h2 _
  filter_upwards [hcov, hmem, MarkedCoalescenceAux.ae_markedIter_of_ae hf hg hfm hgm hcov,
    hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM]
    with ξ hcovξ hmemξ hcovit hZ hξ n m
  have h1 := hcovξ hξ
  have h2 := hcovit n ((hmemξ n).2 hξ)
  have h3 (n m : ℤ) := (hZ n).2.2.2 m |>.1
  have hne (j : ℤ) : (markedLimInf C J O D G σ (markedIter D j ξ)).Nonempty := by
    rw [h1 j]
    exact hξ.2.image _
  constructor
  · obtain ⟨w, hw, hwe⟩ := (h1 n ▸ PartE.firstVertex_mem (hne n) :
      markedY0 C J O D G σ (markedIter D n ξ) ∈
        (fun v => v - markedZ D ξ n) '' markedLimInf C J O D G σ ξ)
    have he : markedW C J O D G σ ξ n = w := by
      rw [markedW, ← hwe]
      exact add_sub_cancel _ _
    rwa [he]
  · have hset : markedLimInf C J O D G σ (markedIter D (n + m) ξ) =
        markedLimInf C J O D G σ (markedIter D m (markedIter D n ξ)) := by
      rw [h1 (n + m), h2 m, h1 n, Set.image_image, h3 n m]
      congr 1
      funext v
      rw [add_comm m n]
      abel
    have hy' : markedY0 C J O D G σ (markedIter D (n + m) ξ) =
        markedY0 C J O D G σ (markedIter D m (markedIter D n ξ)) := by
      unfold markedY0
      rw [hset]
    unfold markedW
    rw [hy', h3 n m, add_comm m n]
    abel

end AhlbergHoffman.A2.PartF
