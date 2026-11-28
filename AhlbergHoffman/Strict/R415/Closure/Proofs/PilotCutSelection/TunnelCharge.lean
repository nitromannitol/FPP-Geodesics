/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.ReferenceBound
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CutIndependence
import Mathlib.Tactic

/-! # The charge of a source tunnel

* The access envelope is finite, and every corrected cost of a near label between two window
  points is at most `U_c / mult` (`mult_abs_correctedCost_le`).
* `U_c` reads only its support cells and the phases (`localU_dependsOn`), so the kernel keeping
  all of them is `U_c` itself (`spatialKernel_eq_self`).
* When some support cell is not observed, the observed kernel and `U_c` are two different
  summands of the conditioning envelope: `K_𝒟 U_c + U_c ≤ W_c` (`add_le_cellEnvelope`).
* The far corners of the two endpoint support boxes lie outside the slab of the test cells
  (`inCorner_not_mem_testCells`, `outCorner_not_mem_testCells`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

/-- A kernel keeping every coordinate its integrand reads is the integrand. -/
theorem spatialKernel_eq_self {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (Q : Measure ((i : ι) → X i)) [IsProbabilityMeasure Q] {A : Set ι}
    {f : ((i : ι) → X i) → ℝ≥0∞} (hf : ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y)
    (x : (i : ι) → X i) : spatialKernel Q A f x = f x := by
  unfold spatialKernel
  have h : ∀ y, f (merge A x y) = f x := fun y => hf _ _ fun i hi => by simp [merge, hi]
  simp only [h, lintegral_const, measure_univ, mul_one]

/-- **Two different summands of the conditioning envelope.** -/
theorem add_le_cellEnvelope {ι κ : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (Q : Measure ((i : ι) → X i)) [IsProbabilityMeasure Q] (cellOf : ι → κ) (Φ : Set ι)
    (N : Finset κ) {f : ((i : ι) → X i) → ℝ≥0∞}
    (hf : ∀ x y, (∀ i ∈ (cellOf ⁻¹' ↑N ∪ Φ : Set ι), x i = y i) → f x = f y)
    (T : Set κ) {c' : κ} (hc' : c' ∈ N) (hT : c' ∉ T) (x : (i : ι) → X i) :
    (spatialKernel Q (cellOf ⁻¹' T ∪ Φ) f x).toNNReal + (f x).toNNReal ≤
      cellEnvelope Q cellOf Φ N f x := by
  have hB : N.filter (· ∈ T) ∈ N.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hN : N ∈ N.powerset := Finset.mem_powerset_self N
  have hne : N.filter (· ∈ T) ≠ N := by
    intro h
    have hm : c' ∈ N.filter (· ∈ T) := by rw [h]; exact hc'
    exact hT (Finset.mem_filter.1 hm).2
  have heq1 : spatialKernel Q (cellOf ⁻¹' T ∪ Φ) f x =
      spatialKernel Q (cellOf ⁻¹' ↑(N.filter (· ∈ T)) ∪ Φ) f x := by
    refine spatialKernel_congr Q ?_ hf x
    ext i
    simp only [mem_inter_iff, mem_union, mem_preimage, Finset.coe_filter, mem_ofPred_eq,
      Finset.mem_coe]
    tauto
  have heq2 : spatialKernel Q (cellOf ⁻¹' ↑N ∪ Φ) f x = f x := spatialKernel_eq_self Q hf x
  rw [heq1, ← heq2]
  unfold cellEnvelope
  have hsub : ({N.filter (· ∈ T), N} : Finset (Finset κ)) ⊆ N.powerset := by
    intro B hB'
    rcases Finset.mem_insert.1 hB' with h | h
    · exact h ▸ hB
    · exact (Finset.mem_singleton.1 h) ▸ hN
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun B : Finset κ => (spatialKernel Q (cellOf ⁻¹' ↑B ∪ Φ) f x).toNNReal)
    (fun _ _ _ => bot_le)
  rw [Finset.sum_pair hne] at h
  exact h

section Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The access envelope is finite.** -/
theorem accessEnvelope_lt_top (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (ω : I.Ω) : RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω < ⊤ := by
  unfold RealizedAccess.accessEnvelope
  refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr fun ℓ _ => ?_,
      ENNReal.sum_lt_top.mpr fun ℓ _ => ENNReal.sum_lt_top.mpr fun ℓ' _ => ?_⟩)
  · have hK : IsCompact (Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω) ×ˢ Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω)) := isCompact_Icc.prod isCompact_Icc
    have hf : Continuous fun x : ℝ × ℝ =>
        |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω x.1 x.2| :=
      (PilotAccess.continuous_correctedCost hPF hp hMoment hμ I o ℓ ω).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    refine lt_of_le_of_lt (iSup_le fun u => iSup_le fun t => iSup_le fun hut => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM ⟨(u, t),
      ⟨(PilotAccess.inWindow_iff I o D.window ℓ c ω u).mp hut.1,
        (PilotAccess.inWindow_iff I o D.window ℓ c ω t).mp hut.2⟩, rfl⟩)
  · have hK : IsCompact (Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω) ×ˢ Icc (PilotAccess.winLo I o D.window ℓ' c ω)
        (PilotAccess.winHi I o D.window ℓ' c ω)) := isCompact_Icc.prod isCompact_Icc
    have hf : Continuous fun x : ℝ × ℝ =>
        |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω x.1 -
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω x.2| :=
      (((PilotAccess.continuous_gauge hPF hp hMoment hμ I o ℓ ω).comp continuous_fst).sub
        ((PilotAccess.continuous_gauge hPF hp hMoment hμ I o ℓ' ω).comp continuous_snd)).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    refine lt_of_le_of_lt (iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM ⟨(u, v),
      ⟨(PilotAccess.inWindow_iff I o D.window ℓ c ω u).mp huv.1,
        (PilotAccess.inWindow_iff I o D.window ℓ' c ω v).mp huv.2.1⟩, rfl⟩)

/-- **A window corrected cost is at most `U_c / mult`.** -/
theorem mult_abs_correctedCost_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (ω : I.Ω) {l : RoadLabel} (hl : l ∈ nearLabels D.labelRadius c) {u v : ℝ}
    (hu : RealizedAccess.InWindow I o D.window l c ω u)
    (hv : RealizedAccess.InWindow I o D.window l c ω v) :
    (D.mult : ℝ) * |RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω u v| ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω).toReal := by
  have hterm : (D.mult : ℝ≥0∞) *
      ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω u v| ≤
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω := by
    unfold RealizedAccess.accessEnvelope
    refine mul_le_mul_right ?_ _
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ => ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
        RealizedAccess.InWindow I o D.window ℓ c ω t),
      ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t|)
      (fun _ _ => bot_le) hl)
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le ⟨hu, hv⟩ le_rfl))
  have hfin := accessEnvelope_lt_top hPF hp hMoment hμ D I o c ω
  have h := ENNReal.toReal_mono hfin.ne hterm
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)] at h

/-- **`U_c` reads only its support cells and the phases.** -/
theorem localU_dependsOn (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (hR : RealizedAccess.envelopeRadius D I.plan.H ≤ D.supportRadius) (x y : I.Ω)
    (hxy : ∀ i ∈ (RealizedAccess.cell I o ⁻¹' ↑(cellBox c D.supportRadius) ∪ phaseSet I :
      Set I.Coord), x i = y i) :
    RealizedAccess.localU hPF hp hMoment hμ D I o c x =
      RealizedAccess.localU hPF hp hMoment hμ D I o c y := by
  unfold RealizedAccess.localU
  refine PilotAccess.spatialKernel_dependsOn I (I.Q F) _ _ x y fun i hi => hxy i ?_
  rcases hi with ⟨hi, -⟩ | ⟨k, -, rfl⟩
  · left
    simp only [Set.mem_preimage, Finset.mem_coe] at hi ⊢
    rw [mem_cellBox] at hi ⊢
    exact ⟨hi.1.trans (by exact_mod_cast hR), hi.2.trans (by exact_mod_cast hR)⟩
  · right
    exact ⟨k.1, k.2, rfl⟩

/-- **`K_𝒟 U_c + U_c ≤ W_c`** when a support cell of `c` is not observed. -/
theorem kernel_add_le_envelope (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (hR : RealizedAccess.envelopeRadius D I.plan.H ≤ D.supportRadius) (T : Set (ℤ × ℤ))
    {c' : ℤ × ℤ} (hc' : c' ∈ cellBox c D.supportRadius) (hT : c' ∉ T) (ω : I.Ω) :
    (spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹' T ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ D I o c) ω).toNNReal +
      (RealizedAccess.localU hPF hp hMoment hμ D I o c ω).toNNReal ≤
      cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I) (cellBox c D.supportRadius)
        (RealizedAccess.localU hPF hp hMoment hμ D I o c) ω :=
  add_le_cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I) (cellBox c D.supportRadius)
    (localU_dependsOn hPF hp hMoment hμ D I o c hR) T hc' hT ω

/-- The low corner of the in-cell's support box is below the slab of the test cells. -/
theorem inCorner_not_mem_testCells (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (ty : TestType) (z : Site)
    (ha : 0 < I.f.h (Output.outputDirection I.plan.g o))
    (hb : 0 < I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)))
    (hab : 1 / 2 ≤ I.f.h (Output.outputDirection I.plan.g o) +
      I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)))
    (hlow : (ty.inCell.1 : ℝ) * I.f.h (Output.outputDirection I.plan.g o) +
      (ty.inCell.2 : ℝ) * I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)) - 11 ≤
      (ty.slabLow : ℝ))
    (hS : (D.margin : ℝ) + 100 ≤ D.supportRadius) :
    ty.inCell + siteVec z - ((D.supportRadius : ℤ), (D.supportRadius : ℤ)) ∉
      RealizedAccess.testCells D I o ty z := by
  intro hc
  have h2 := hc.2
  dsimp only at h2
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h2
  have e1 : ty.inCell.1 + (siteVec z).1 - (D.supportRadius : ℤ) - (siteVec z).1 =
      ty.inCell.1 - (D.supportRadius : ℤ) := by ring
  have e2 : ty.inCell.2 + (siteVec z).2 - (D.supportRadius : ℤ) - (siteVec z).2 =
      ty.inCell.2 - (D.supportRadius : ℤ) := by ring
  rw [e1, e2, abs_of_pos ha, abs_of_pos hb] at h2
  push_cast at h2
  set A := I.f.h (Output.outputDirection I.plan.g o)
  set B := I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o))
  have hm := mul_le_mul_of_nonneg_right (show (98 : ℝ) ≤ D.supportRadius - (D.margin + 2) by
    linarith) (by linarith : (0 : ℝ) ≤ A + B)
  nlinarith [h2.1]

/-- The high corner of the out-cell's support box is above the slab of the test cells. -/
theorem outCorner_not_mem_testCells (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (ty : TestType) (z : Site)
    (ha : 0 < I.f.h (Output.outputDirection I.plan.g o))
    (hb : 0 < I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)))
    (hab : 1 / 2 ≤ I.f.h (Output.outputDirection I.plan.g o) +
      I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)))
    (hhigh : (ty.slabHigh : ℝ) ≤ (ty.outCell.1 : ℝ) * I.f.h (Output.outputDirection I.plan.g o) +
      (ty.outCell.2 : ℝ) * I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)) + 11)
    (hS : (D.margin : ℝ) + 100 ≤ D.supportRadius) :
    ty.outCell + siteVec z + ((D.supportRadius : ℤ), (D.supportRadius : ℤ)) ∉
      RealizedAccess.testCells D I o ty z := by
  intro hc
  have h2 := hc.2
  dsimp only at h2
  simp only [Prod.fst_add, Prod.snd_add] at h2
  have e1 : ty.outCell.1 + (siteVec z).1 + (D.supportRadius : ℤ) - (siteVec z).1 =
      ty.outCell.1 + (D.supportRadius : ℤ) := by ring
  have e2 : ty.outCell.2 + (siteVec z).2 + (D.supportRadius : ℤ) - (siteVec z).2 =
      ty.outCell.2 + (D.supportRadius : ℤ) := by ring
  rw [e1, e2, abs_of_pos ha, abs_of_pos hb] at h2
  push_cast at h2
  set A := I.f.h (Output.outputDirection I.plan.g o)
  set B := I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o))
  have hm := mul_le_mul_of_nonneg_right (show (98 : ℝ) ≤ D.supportRadius - (D.margin + 2) by
    linarith) (by linarith : (0 : ℝ) ≤ A + B)
  nlinarith [h2.2]

end Generic

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
