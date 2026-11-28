/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Core
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityMeasure

/-!
# Zero conditional marked drift

Identify the zero Birkhoff limit on the normalized split.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

/-- A measurable representative preserves the conditioning on an invariant null-measurable set. -/
theorem measurePreserving_cond_of_ae {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {S T : α → α} {A : Set α}
    (hS : AEMeasurable S ν) (hmap : ν.map S = ν)
    (hA : NullMeasurableSet A ν) (hinv : ∀ᵐ x ∂ν, S x ∈ A ↔ x ∈ A)
    (hT : Measurable T) (he : T =ᵐ[ν[|A]] S) :
    MeasurePreserving T ν[|A] ν[|A] := by
  let B := hS.mk S
  have hb : Measurable B := hS.measurable_mk
  have hbe : B =ᵐ[ν] S := hS.ae_eq_mk.symm
  have hB : MeasurePreserving B ν ν := ⟨hb, (Measure.map_congr hbe).trans hmap⟩
  let E := toMeasurable ν A
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hEA : E =ᵐ[ν] A := hA.toMeasurable_ae_eq
  have hi : B ⁻¹' E =ᵐ[ν] E := by
    filter_upwards [hB.quasiMeasurePreserving.ae hEA, hEA, hbe, hinv] with x hx hy heq hz
    change (B x ∈ E) = (x ∈ E)
    rw [hx, hy, heq]
    exact propext hz
  have hBr := hB.restrict_preimage hE
  rw [Measure.restrict_congr_set hi] at hBr
  have hcond : MeasurePreserving B ν[|A] ν[|A] := by
    have hr : ν.restrict E = ν.restrict A := Measure.restrict_congr_set hEA
    rw [hr] at hBr
    exact ⟨hb, by rw [ProbabilityTheory.cond, Measure.map_smul _ hBr.aemeasurable, hBr.map_eq]⟩
  have hbec : B =ᵐ[ν[|A]] S := (cond_absolutelyContinuous : ν[|A] ≪ ν).ae_le hbe
  exact ⟨hT, (Measure.map_congr (he.trans hbec.symm)).trans hcond.map_eq⟩

/-- Conditioning preserves integrability. -/
theorem integrable_cond {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A : Set α} {f : α → ℝ} (hf : Integrable f ν) : Integrable f ν[|A] := by
  by_cases hz : ν A = 0
  · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hz, smul_zero]
    exact integrable_zero_measure
  · exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hz)

end MarkedDriftAux
theorem Route.F842 (hF839 : Stmt.F839) (hF840 : Stmt.F840) (hF841 : Stmt.F841)
    (hF835 : Stmt.F835) (hF805 : Stmt.F805) : Stmt.F842 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι T hT he
  let ν := markedMeasure P μ J O Ms Xb D M
  let A := markedSplit P μ C J O Ms Xb D G ι
  have hs := (hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM).1 ι
  have hAn : NullMeasurableSet A ν := hs.1.mono Measure.restrict_le_self
  have hm := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hM
  have hpres : MeasurePreserving T ν[|A] ν[|A] :=
    MarkedDriftAux.measurePreserving_cond_of_ae hm.2.1 hm.2.2.2 hAn
      (hs.2.mono fun ξ h => h.2) hT he
  have hi := OneCornerCrossingAux.ae_iterates_eq hpres.quasiMeasurePreserving he
  have hf := (hF839 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι).2.1
  have hfcond := MarkedDriftAux.integrable_cond (A := A) hf
  apply PartE.condExp_invariants_ae_eq_zero_of_tendsto hpres hfcond
  have ht := hF840 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι
  have hz := hF841 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι
  have hac : ν[|A] ≪ ν := cond_absolutelyContinuous
  filter_upwards [hi, ae_cond_mem₀ hAn, hac.ae_le ht, hac.ae_le hz] with ξ hi hξ ht hz
  have hg : ξ ∈ markedGood P μ C J O Ms Xb D G := by
    cases ι <;> exact hξ.1
  obtain ⟨hl, hu, -⟩ := hg.2
  refine (hz hu).congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [← ht hu n]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hi j]

end AhlbergHoffman.A2.PartF
