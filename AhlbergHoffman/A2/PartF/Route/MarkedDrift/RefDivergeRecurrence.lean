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

public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.RefDivergeMean
public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Inverse

/-!
# Recurrence of the marked drift on bounded chords

Induced Atkinson recurrence for the countable chord bounds.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

/-- The passage time across the current crossed edge is measurable. -/
theorem measurable_marked_chord (D : MarkedVarData) :
    Measurable (fun ξ : MarkedState D =>
      (passageTime ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ 0) : ℝ)) := by
  have hc := MarkedCrossingAux.measurable_marked_coord D
  have hm : Measurable (fun z : Config × (Vertex × Vertex) =>
      (passageTime z.1 z.2.1 z.2.2 : ℝ)) :=
    measurable_from_prod_countable_left fun p => Shape.measurable_passageTime_real p.1 p.2
  have hx : Measurable (fun ξ : MarkedState D => markedXMinus D ξ 0) := by
    change Measurable (fun ξ : MarkedState D => corner ξ.q ξ.i)
    exact (measurable_of_countable fun qi : Vertex × Fin 4 => corner qi.1 qi.2).comp
      (hc.snd.snd.snd.snd.fst.prodMk hc.snd.snd.snd.snd.snd)
  have hy : Measurable (fun ξ : MarkedState D => markedXPlus D ξ 0) := by
    change Measurable (fun ξ : MarkedState D => corner ξ.q (ξ.i + 1))
    exact (measurable_of_countable fun qi : Vertex × Fin 4 => corner qi.1 (qi.2 + 1)).comp
      (hc.snd.snd.snd.snd.fst.prodMk hc.snd.snd.snd.snd.snd)
  exact hm.comp (hc.fst.prodMk (hx.prodMk hy))

/-- The original almost-everywhere measurable map also preserves the conditioned measure. -/
theorem map_cond_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} {S : α → α}
    {A : Set α} (hS : AEMeasurable S ν) (hmap : ν.map S = ν)
    (hA : NullMeasurableSet A ν) (hinv : ∀ᵐ x ∂ν, S x ∈ A ↔ x ∈ A) :
    ν[|A].map S = ν[|A] := by
  have he : hS.mk S =ᵐ[ν[|A]] S :=
    (cond_absolutelyContinuous : ν[|A] ≪ ν).ae_le hS.ae_eq_mk.symm
  exact (Measure.map_congr he).symm.trans
    (measurePreserving_cond_of_ae hS hmap hA hinv hS.measurable_mk he).map_eq

end MarkedDriftAux
theorem Route.F843 (hF842 : Stmt.F842) (hF839 : Stmt.F839) (hF840 : Stmt.F840)
    (hF809 : Stmt.F809) (hF805 : Stmt.F805) (hF835 : Stmt.F835)
    (hF804 : Stmt.F804) : Stmt.F843 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι
  classical
  let ν := markedMeasure P μ J O Ms Xb D M
  let A := markedSplit P μ C J O Ms Xb D G ι
  let νc := markedSplitMeasure P μ C J O Ms Xb D G M ι
  have : IsZeroOrProbabilityMeasure νc := by
    change IsZeroOrProbabilityMeasure ν[|A]
    infer_instance
  rcases eq_zero_or_isProbabilityMeasure νc with hz | hprob
  · have hz' : markedSplitMeasure P μ C J O Ms Xb D G M ι = 0 := hz
    simp only [hz', ae_zero, Filter.eventually_bot]
  have : IsProbabilityMeasure νc := hprob
  have hac : νc ≪ ν := cond_absolutelyContinuous
  have hs := (hF835 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM).1 ι
  have hAn : NullMeasurableSet A ν := hs.1.mono Measure.restrict_le_self
  have hm := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hM
  have hstep : νc.map (markedStep D) = νc :=
    MarkedDriftAux.map_cond_of_ae hm.1 hm.2.2.1 hAn (hs.2.mono fun ξ h => h.1)
  have hback : νc.map (markedBack D) = νc :=
    MarkedDriftAux.map_cond_of_ae hm.2.1 hm.2.2.2 hAn (hs.2.mono fun ξ h => h.2)
  have hinv := hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hM
  obtain ⟨T, hT, he, -⟩ := OneCornerCrossingAux.exists_equiv_of_ae_inverse
    (hm.2.1.mono_ac hac) (hm.1.mono_ac hac) hback hstep
    (hac.ae_le (hinv.mono fun ξ h => ⟨h.2.2.2, h.2.2.1⟩))
  have hi := OneCornerCrossingAux.ae_iterates_eq hT.quasiMeasurePreserving he
  let f : MarkedState D → ℝ := fun η => if h : markedSideDomain C J O D false η
    then markedDrift C J O D ι η h else 0
  have hf : Integrable f νc := MarkedDriftAux.integrable_cond
    ((hF839 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
      hX hR hQ₀ Xb hXb hD hG hM ι).2.1)
  have hfzero : νc[f | MeasurableSpace.invariants (T : MarkedState D → MarkedState D)] =ᵐ[νc] 0 :=
    hF842 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
      hX hR hQ₀ Xb hXb hD hG hM ι T T.measurable he
  let U (B : ℕ) : Set (MarkedState D) := {ξ |
    (passageTime ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ 0) : ℝ) ≤ B}
  have hU (B : ℕ) : MeasurableSet (U B) :=
    measurableSet_le (MarkedDriftAux.measurable_marked_chord D) measurable_const
  have hrec (B : ℕ) : ∀ᵐ ξ ∂νc, ξ ∈ U B → ∃ᶠ n : ℕ in atTop,
      T^[n] ξ ∈ U B ∧ |∑ j ∈ Finset.range n, f (T^[j] ξ)| < 1 :=
    PartE.induced_atkinson_of_inverse hT (hT.symm T) T.left_inv T.right_inv hf hfzero (hU B) one_pos
  have hsum := hF840 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM ι
  have hcov := hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM
  filter_upwards [ae_all_iff.mpr hrec, hi, hac.ae_le hsum, hac.ae_le hcov]
      with ξ hrec hi hsum hcov
  intro h
  obtain ⟨B, hB⟩ := exists_nat_ge
    (passageTime ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ 0) : ℝ)
  refine ⟨B, ((hrec B hB).and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  intro n hn
  refine ⟨hn.2, hB, ?_, ?_⟩
  · have hb := hn.1.1
    rw [hi n] at hb
    have hit : (markedBack D)^[n] ξ = markedIter D (-(n : ℤ)) ξ := by
      rw [markedIter_of_neg (by omega)]
      simp only [neg_neg, Int.toNat_natCast]
    rw [hit] at hb
    obtain ⟨hω, -, -, hx⟩ := hcov (-(n : ℤ))
    obtain ⟨-, hm, hp, -⟩ := hx 0
    change (passageTime _ _ _ : ℝ) ≤ _ at hb
    rw [hω, hm, hp, zero_add, passageTime_latticeShift, sub_add_cancel, sub_add_cancel] at hb
    exact hb
  · have hb := hn.1.2
    have hseq : ∑ j ∈ Finset.range n, f (T^[j] ξ) =
        ∑ j ∈ Finset.range n, f ((markedBack D)^[j] ξ) :=
      Finset.sum_congr rfl fun j _ => congrArg f (hi j)
    rw [hseq, hsum h n, abs_sub_comm] at hb
    exact hb

end AhlbergHoffman.A2.PartF
