/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarCovariance

/-!
# Null-measurability and invariance of `Σ_σ`

`Σ_σ = Σ_var^{(ι)} ∩ ⋃_{v ∈ ℤ²} {v ∈ Λ_*^σ}`, with
`{v ∈ Λ_*^σ} = ⋃_{N₀} ⋂_{N ≥ N₀} {v ∈ V(g_{-N}^σ)}` a countable combination of the null-measurable sets of the side rays.
`Σ_var^{(ι)}` is null-measurable for `M` and contained in `Σ_var`, so the intersection with a set that is
null-measurable for `M_var = M|_{Σ_var}` is null-measurable for `M` (`nullMeasurableSet_inter_of_subset`).
Invariance: `M_var`-almost every state of `Σ_var^{(ι)}` has `Λ_*^σ(S^{±1} χ) = Λ_*^σ(χ) - z_{±1}(χ)`
(`ae_markedLimInf_iter`, the `M_var`-a.e. form of the covariance of `Λ_*^σ`) and `Σ_var^{(ι)}` is invariant.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

/-- A subset of `T` which is null-measurable for `M`, intersected with a set null-measurable for the restriction
of `M` to `T`, is null-measurable for `M`. -/
theorem nullMeasurableSet_inter_of_subset {α : Type*} [MeasurableSpace α] {M : Measure α} {T S₀ A : Set α}
    (hS₀ : S₀ ⊆ T) (hS : NullMeasurableSet S₀ M) (hA : NullMeasurableSet A (M.restrict T)) :
    NullMeasurableSet (S₀ ∩ A) M := by
  obtain ⟨t, hAt, ht, htae⟩ := hA.exists_measurable_superset_ae_eq
  have hts := ae_eq_set.1 htae
  have h1 : M ((t \ A) ∩ T) = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply T (t \ A)).trans hts.1.le)
  have hae : (S₀ ∩ A : Set α) =ᵐ[M] (S₀ ∩ t : Set α) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · have : (S₀ ∩ A) \ (S₀ ∩ t) = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact h3 ⟨h1, hAt h2⟩
      rw [this, measure_empty]
    · refine measure_mono_null ?_ h1
      intro x hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      exact ⟨⟨h2, fun hxA => h3 ⟨h1, hxA⟩⟩, hS₀ h1⟩
  exact (hS.inter ht.nullMeasurableSet).congr hae.symm

section Sets

variable {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows}

theorem markedLimInf_mem_set_eq (σ : Bool) (v : Vertex) :
    {ξ : MarkedState D | v ∈ markedLimInf C J O D G σ ξ} =
      ⋃ N₀ : ℕ, ⋂ N ∈ {N : ℕ | N₀ ≤ N},
        {ξ : MarkedState D | ∃ h : markedSideDomain C J O D σ ξ,
          v ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)} := by
  ext ξ
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨h, hev⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    exact ⟨N₀, fun N hN => ⟨h, hN₀ N hN⟩⟩
  · rintro ⟨N₀, hN₀⟩
    obtain ⟨h, _⟩ := hN₀ N₀ le_rfl
    refine ⟨h, eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩⟩
    obtain ⟨_, hh⟩ := hN₀ N hN
    exact hh

/-- The sets `{v ∈ Λ_*^σ}` and `{Λ_*^σ ≠ ∅}` are null-measurable when the sets `{v ∈ V(g_n^σ)}` are. -/
theorem nullMeasurableSet_markedLimInf_nonempty {ν : Measure (MarkedState D)}
    (h815 : ∀ (σ : Bool) (n : ℤ) (v : Vertex), NullMeasurableSet
      {ξ : MarkedState D | ∃ h : markedSideDomain C J O D σ ξ, v ∈ Set.range (markedSideRay C J O D G σ ξ n h)}
      ν) (σ : Bool) :
    NullMeasurableSet {ξ : MarkedState D | (markedLimInf C J O D G σ ξ).Nonempty} ν := by
  have : {ξ : MarkedState D | (markedLimInf C J O D G σ ξ).Nonempty} =
      ⋃ v : Vertex, {ξ : MarkedState D | v ∈ markedLimInf C J O D G σ ξ} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iUnion]
    rfl
  rw [this]
  refine NullMeasurableSet.iUnion fun v => ?_
  rw [markedLimInf_mem_set_eq]
  exact NullMeasurableSet.iUnion fun N₀ =>
    NullMeasurableSet.biInter (Set.to_countable _) fun N _ => h815 σ (-(N : ℤ)) v

theorem markedSplit_subset_markedGood (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι : Bool) :
    markedSplit P μ C J O Ms Xint D G ι ⊆ markedGood P μ C J O Ms Xint D G := by
  cases ι
  · exact markedSplitMinus_subset_markedGood P μ C J O Ms Xint D G
  · exact markedSplitPlus_subset_markedGood P μ C J O Ms Xint D G

theorem mem_markedSigmaSide_iff_of_cov {P : Measure Config} {μ : PlaneNorm} {Ms : ℝ}
    {Xb : Set (Config × Slope)} {ξ ξ' : MarkedState D} {ι σ : Bool} {z : Vertex}
    (hsplit : ξ' ∈ markedSplit P μ C J O Ms Xb D G ι ↔ ξ ∈ markedSplit P μ C J O Ms Xb D G ι)
    (hcov : ξ ∈ markedSplit P μ C J O Ms Xb D G ι →
      markedLimInf C J O D G σ ξ' = (fun v => v - z) '' markedLimInf C J O D G σ ξ) :
    ξ' ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ ↔ ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ := by
  constructor
  · rintro ⟨h1, h2⟩
    have hξ := hsplit.1 h1
    refine ⟨hξ, ?_⟩
    rw [hcov hξ] at h2
    exact Set.image_nonempty.1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨hsplit.2 h1, ?_⟩
    rw [hcov h1]
    exact h2.image _

end Sets

theorem markedIter_one {D : MarkedVarData} (ξ : MarkedState D) : markedIter D 1 ξ = markedStep D ξ := by
  have := markedIter_natCast ξ 1
  simpa using this

theorem markedIter_neg_one {D : MarkedVarData} (ξ : MarkedState D) : markedIter D (-1) ξ = markedBack D ξ := by
  have := markedIter_neg_natCast ξ 1
  simpa using this

end MarkedRecordAux

theorem Route.F849 (hF815 : Stmt.F815) (hF835 : Stmt.F835) (hF834 : Stmt.F834) (hF805 : Stmt.F805)
    (hF806 : Stmt.F806) (hF809 : Stmt.F809) : Stmt.F849 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ
  have h815 := hF815 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h835 := hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h834 := hF834 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h805 := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have h806 := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have hcov : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ∀ (j n : ℤ) (σ : Bool)
      (h : markedSideDomain C J O D σ ξ) (h' : markedSideDomain C J O D σ (markedIter D j ξ)) (k : ℕ),
      markedSideRay C J O D G σ (markedIter D j ξ) n h' k =
        markedSideRay C J O D G σ ξ (n + j) h k - markedZ D ξ j := by
    filter_upwards [hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM] with
      ξ hξ j n σ h h' k
    exact ((hξ j).2.2.2 n).2.2.2 σ h h' k
  have hlim := MarkedRecordAux.ae_markedLimInf_iter hM h805.1 h805.2.1 h805.2.2.1 h805.2.2.2 h806 hcov h834.2.2
  refine ⟨?_, ?_⟩
  · have hA' := MarkedRecordAux.nullMeasurableSet_markedLimInf_nonempty (h815.1) σ
    exact MarkedRecordAux.nullMeasurableSet_inter_of_subset
      (MarkedRecordAux.markedSplit_subset_markedGood P μ C J O Ms Xb D G ι |>.trans
        (MarkedRecordAux.markedGood_subset_markedSigma P μ C J O Ms Xb D G)) (h835.1 ι).1 hA'
  · filter_upwards [(h835.1 ι).2, hlim] with ξ hsplit hl
    refine ⟨MarkedRecordAux.mem_markedSigmaSide_iff_of_cov (z := markedZ D ξ 1) hsplit.1 fun hξ => ?_,
      MarkedRecordAux.mem_markedSigmaSide_iff_of_cov (z := markedZ D ξ (-1)) hsplit.2 fun hξ => ?_⟩
    · have := hl (MarkedRecordAux.markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hξ) σ 1
      rwa [MarkedRecordAux.markedIter_one] at this
    · have := hl (MarkedRecordAux.markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hξ) σ (-1)
      rwa [MarkedRecordAux.markedIter_neg_one] at this

end AhlbergHoffman.A2.PartF
