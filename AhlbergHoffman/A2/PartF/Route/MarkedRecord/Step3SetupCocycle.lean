/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3Setup
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3SetupLine

/-!
# The step cocycle `K_U^{(m)}`

`K_U^{(m)}(χ)` is the signed step distance along `L_*(χ)` from `w_0(χ)` to `w_{n_m(χ)}(χ)`.

* Measurability: for `P_σ`-almost every `χ` it is the signed distance for the Borel successor family `ψ` of
  `measLineSucc` between the a.e. measurable vertices `w_0` and `w_{n_m}` (`n_m` is a.e. measurable
  by the first-return theory through Borel versions); `Ũ = U ∩ ⋂_{m ≥ 1} {K_U^{(m)} ≥ 1}`.
* Cocycle: for `χ ∈ U`, `w_{n_{i+j}}(χ) = z_{n_i}(χ) + w_{n_j(S^{n_i} χ)}(S^{n_i} χ)`, the
  oriented line `ℓ` through the vertices of `Λ_*^σ(χ)` and its covariance give the identity.
* The `P_+`-almost sure facts about the limiting line pass to `P_σ` since `P_σ ≪ P_+` (`M_var(Σ_var^+) < ∞`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

section Cocycle

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ}
  {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows} {M : Measure (MarkedState D)}

/-- If `M_var(Σ_var^+) < ∞`, then `P_σ ≪ P_+`. -/
theorem markedSideMeasure_ac_plus (hfin : markedMeasure P μ J O Ms Xb D M Set.univ ≠ ∞) (ι σ : Bool) :
    markedSideMeasure P μ C J O Ms Xb D G M ι σ ≪ markedPlusMeasure P μ J O Ms Xb D M := by
  have h1 : markedSideMeasure P μ C J O Ms Xb D G M ι σ ≪ markedSplitMeasure P μ C J O Ms Xb D G M ι :=
    ProbabilityTheory.cond_absolutelyContinuous
  have h2 : markedSplitMeasure P μ C J O Ms Xb D G M ι ≪
      (markedMeasure P μ J O Ms Xb D M).restrict (markedSplit P μ C J O Ms Xb D G ι) := by
    unfold markedSplitMeasure ProbabilityTheory.cond
    exact Measure.smul_absolutelyContinuous
  have hsub : markedSplit P μ C J O Ms Xb D G ι ⊆ markedSigmaPlus P μ J O Ms Xb D :=
    (markedSplit_subset_markedGood P μ C J O Ms Xb D G ι).trans
      (markedGood_subset_markedSigmaPlus P μ C J O Ms Xb D G)
  have h3 : (markedMeasure P μ J O Ms Xb D M).restrict (markedSplit P μ C J O Ms Xb D G ι) ≪
      (markedMeasure P μ J O Ms Xb D M).restrict (markedSigmaPlus P μ J O Ms Xb D) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl)
  have h4 : (markedMeasure P μ J O Ms Xb D M).restrict (markedSigmaPlus P μ J O Ms Xb D) ≪
      markedPlusMeasure P μ J O Ms Xb D M := by
    unfold markedPlusMeasure ProbabilityTheory.cond
    exact Measure.absolutelyContinuous_smul
      (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))))
  exact h1.trans (h2.trans (h3.trans h4))

/-- `M_var` has finite total mass. -/
theorem markedMeasure_univ_ne_top
    (h802 : markedMeasure P μ J O Ms Xb D M Set.univ ≤ 24 * ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ∂P)
    (hfin : ∫⁻ ω, ENNReal.ofReal (PartE.boxWeight ω 2) ∂P < ⊤) :
    markedMeasure P μ J O Ms Xb D M Set.univ ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hfin.ne) h802

theorem markedSideDomain_of_mem_sigmaSide {ι σ : Bool} {ξ : MarkedState D}
    (h : ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ) : markedSideDomain C J O D σ ξ := by
  obtain ⟨v, hv⟩ := h.2
  exact hv.1

theorem markedStepCocycle_eq_signedDist (ι σ : Bool) (R₀ : ℕ) (ξ : MarkedState D)
    (h : markedSideDomain C J O D σ ξ) (m : ℤ) :
    markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h m =
      PartE.signedDist (markedLineSucc C J O D G σ ξ h) (markedW C J O D G σ ξ 0)
        (markedW C J O D G σ ξ
          (PartE.returnIndex (markedStep D) (markedBack D)
            (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ m)) := by
  unfold markedStepCocycle
  rw [PartE.stepDist_eq_signedDist]
  rfl

/-- The record set is the set where the (zero off the domain) step cocycle is `≥ 1` for all `m ≥ 1`, inside `U`. -/
theorem markedRecordSet_eq (ι σ : Bool) (R₀ : ℕ) :
    markedRecordSet P μ C J O Ms Xb D G ι σ R₀ = markedCrossSection P μ C J O Ms Xb D G ι σ R₀ ∩
      ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), {ξ : MarkedState D | 1 ≤ (if h : markedSideDomain C J O D σ ξ then
        markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h (m : ℤ) else 0)} := by
  ext ξ
  simp only [markedRecordSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hU, h, hall⟩
    exact ⟨hU, fun m hm => by rw [dite_eq_left h]; exact hall m hm⟩
  · rintro ⟨hU, hall⟩
    by_cases hd : markedSideDomain C J O D σ ξ
    · exact ⟨hU, hd, fun m hm => by simpa [dite_eq_left hd] using hall m hm⟩
    · exfalso
      have := hall 1 le_rfl
      simp [dite_eq_right hd] at this

end Cocycle

end MarkedRecordAux

theorem Route.F859 (hF853 : Stmt.F853) (hF855 : Stmt.F855) (hF858 : Stmt.F858) (hF857 : Stmt.F857)
    (hF849 : Stmt.F849) (hF856 : Stmt.F856) (hF802 : Stmt.F802) (hF738 : Stmt.F738) (hF748 : Stmt.F748)
    (hF806 : Stmt.F806) : Stmt.F859 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ
    R₀ hR₀
  have h856 := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  have h857 := (hF857 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ).2 R₀ hR₀
  have h855 := hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have h849 := hF849 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have h858 := hF858 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have h853 := hF853 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h802 := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hψ := MarkedRecordAux.measLineSucc hF738 hF748 hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR
    hQ₀ Xb hXb hD hG hM
  obtain ⟨hprob, hSigae, ⟨hSm, hBm, hSmap, hBmap⟩, hinv, -⟩ := h856
  have := hprob
  have hac := MarkedRecordAux.markedSideMeasure_ac (P := P) (μ := μ) (C := C) (J := J) (O := O) (Ms := Ms)
    (Xb := Xb) (D := D) (G := G) (M := M) ι σ
  have hbase := MarkedRecordAux.nullMeasurableSet_markedBase ι σ R₀ h849.1 h855.1
  have hU := MarkedRecordAux.nullMeasurableSet_markedCrossSection ι σ R₀ hbase h857.2.1
  have hKm : ∀ m : ℤ, AEMeasurable (fun ξ : MarkedState D =>
      if h : markedSideDomain C J O D σ ξ then markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h m else 0)
      (markedSideMeasure P μ C J O Ms Xb D G M ι σ) := by
    intro m
    obtain ⟨ψ, hψm, hψe⟩ := hψ
    have hw : ∀ n : ℤ, AEMeasurable (fun ξ : MarkedState D => markedW C J O D G σ ξ n)
        (markedSideMeasure P μ C J O Ms Xb D G M ι σ) := fun n => (h855.2.1 n).mono_ac hac
    have hN := MarkedRecordAux.aemeasurable_returnIndex (U := markedCrossSection P μ C J O Ms Xb D G ι σ R₀)
      hSm hBm hSmap hBmap hinv hU m
    have hy := MarkedRecordAux.aemeasurable_apply_countable hw hN
    have hx := hw 0
    have hmeas := PartE.measurable_signedDist (f := fun (a : MarkedState D) (v : Vertex) => ψ σ v a)
      (fun v => hψm σ v) hx.measurable_mk hy.measurable_mk
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [hSigae, hac.ae_le hψe, hx.ae_eq_mk, hy.ae_eq_mk] with ξ hξS hξψ hξx hξy
    have hd := MarkedRecordAux.markedSideDomain_of_mem_sigmaSide hξS
    rw [dite_eq_left hd, MarkedRecordAux.markedStepCocycle_eq_signedDist]
    have hs : (fun v => ψ σ v ξ) = markedLineSucc C J O D G σ ξ hd := funext fun v => hξψ σ hd v
    rw [hs, ← hξx, ← hξy]
  refine ⟨hKm, hU, ?_, ?_, ?_⟩
  · rw [MarkedRecordAux.markedRecordSet_eq]
    refine hU.inter (NullMeasurableSet.iInter fun m => NullMeasurableSet.iInter fun _ => ?_)
    exact ((hKm m).nullMeasurable (MeasurableSet.of_discrete (s := {k : ℤ | 1 ≤ k})))
  · exact Filter.Eventually.of_forall fun ξ h ℓ hℓ hs i j =>
      MarkedRecordAux.stepDist_line_eq hℓ (fun k => (hs k).trans rfl) i j
  · have hfin := MarkedRecordAux.markedMeasure_univ_ne_top h802.2.2 h802.2.1
    filter_upwards [(MarkedRecordAux.markedSideMeasure_ac_plus (G := G) hfin ι σ).ae_le h853,
      hac.ae_le h855.2.2, h858.2.2] with ξ h3 h5 h8 hξU h i j h'
    have hξS : ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ :=
      markedBase_subset_markedSigmaSide P μ Ms Xb ι σ R₀
        (markedCrossSection_subset_markedBase P μ Ms Xb ι σ R₀ hξU)
    obtain ⟨ℓ, hinj, hs, hrange⟩ := (h3 σ h).1 hξS.2
    have hw : ∀ n : ℤ, ∃ c : ℤ, ℓ c = markedW C J O D G σ ξ n := fun n => by
      have := (h5 hξS n 0).1
      rw [← hrange] at this
      exact this
    obtain ⟨a₀, ha₀⟩ := hw 0
    obtain ⟨b, hb⟩ := hw (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i)
    obtain ⟨c, hc⟩ := hw (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (i + j))
    have hcoc := (h8 hξU).2.2.2.2.2 i j
    have e1 := (h5 hξS (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) 0).2
    rw [add_zero] at e1
    have e2 := (h5 hξS (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) j)).2
    rw [← hcoc] at e2
    have hw0 : markedW C J O D G σ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) 0 = ℓ b - markedZ D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) := by
      rw [hb, e1]
      abel
    have hwj : markedW C J O D G σ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) j) =
        ℓ c - markedZ D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) := by
      rw [hc, e2]
      abel
    have hcov : ∀ k : ℤ, (fun v => PartE.unitStep (G (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ).ω (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ).ρ
        (markedSideTime C J O D σ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) h') v)) (ℓ k - markedZ D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i)) =
        (fun v => PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v)) (ℓ k) := fun k =>
      congrArg PartE.unitStep ((h3 σ h).2 (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) h' (ℓ k) (by rw [← hrange]; exact ⟨k, rfl⟩))
    have hs' : ∀ k : ℤ, ℓ (k + 1) = ℓ k +
        (fun v => PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v)) (ℓ k) :=
      fun k => (hs k).trans rfl
    have key := MarkedRecordAux.stepDist_add_line
      (d := fun v => PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v))
      (d' := fun v => PartE.unitStep (G (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ).ω
        (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ).ρ
        (markedSideTime C J O D σ (markedIter D (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i) ξ) h') v))
      hinj hs' (markedZ D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ i)) hcov a₀ b c
    unfold markedStepCocycle
    rw [hw0, hwj, ← ha₀, ← hb, ← hc]
    exact key

end AhlbergHoffman.A2.PartF
