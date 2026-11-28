/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionDetour
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# The crossing sum bounds the finite detour cost

Use the two hitting statements on the measurable invariant restriction,
confine the two canonical rays by the cone containment, and apply the finite detour lemma.
The nonnegative defects in the pathwise crossing identity bound the triangle excess by the crossing sum.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- A sufficiently distant first return provides a competitor for the detour cost. -/
theorem Route.F437 (hF238 : Stmt.F238) (hF239 : Stmt.F239)
    (hF311 : Stmt.F311) (hF312 : Stmt.F312) (hF313 : Stmt.F313)
    (hF233 : Stmt.F233) (hF330 : Stmt.F330) (hF231 : Stmt.F231) : Stmt.F437 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Bfam hBfam H₀ hH₀ α β hI m hm
  have hH : (1 : ℝ) ≤ H₀ := by exact_mod_cast hH₀
  obtain ⟨B, hB, heq⟩ := TwoSidedAux.exists_binEventFamily_ae_eq hF233 hF330
    P hP hμ hQ hC hJ hc hI hH (TwoSidedAux.openBin_subset_int_of_homeomorph hF231 hJ hI)
  have hα : α ∈ slopeSet P := hQ.1 hI.1
  have hnβ : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hI.2.2.1)
  have hGα := (hC α hα).1
  have hGnβ := (hC (-β) hnβ).1
  filter_upwards [heq, hF311 P hP hμ hQ hC hJ hI hH hB,
    hF312 P hP hμ hQ hC hJ hI hH hB, hF313 P hP hC hα hnβ,
    hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ,
    hGα.1.2.1, hGnβ.1.2.1,
    PartA.ae_busemannLinearTo_all_roots hGα, PartA.ae_busemannLinearTo_all_roots hGnβ]
    with ω heq hp hm' hcross hplus hminus hαray hnβray hαlin hnβlin y h0 hret hfar q hq
  have hmem : ∀ v, ω ∈ B v ↔ ω ∈ Bfam (H₀ : ℝ) (J.openBin μ α β) v := by
    intro v
    rw [hBfam]
    exact heq v
  have h0' := (hmem 0).mpr h0
  have hret' := (TwoSidedAux.isFirstReturn_congr hmem 0 y).mpr hret
  have hz := TelescopingAux.zero_mem_horizLattice (H₀ : ℝ)
  obtain ⟨wp, hwp, hwqp, _⟩ := hp 0 hz h0' y hret' q hq
  obtain ⟨wm, hwm, hwqm, _⟩ := hm' 0 hz h0' y hret' q hq
  have hheight := ((hB y hret'.1).2.1 hret'.2.2.1).1
  have hy : y.2 = 0 := by
    obtain ⟨k, hk⟩ := hret'.1
    exact congrArg Prod.snd hk
  have hpcone : range (C.G α ω y) ⊆ Qplus y (H₀ : ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact hplus y (H₀ : ℝ) hheight _ (hαray y) α ⟨hα, hI.2.1⟩ (hαlin y) n
  have hmcone : range (C.G (-β) ω y) ⊆ Qminus y (H₀ : ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact hminus y (H₀ : ℝ) hheight _ (hnβray y) (-β) hnβ
      (by simpa only [neg_neg] using hI.2.2.2.1) (hnβlin y) n
  have havoid : Disjoint (range (C.G α ω y) ∪ range (C.G (-β) ω y)) (boxK (m : ℝ) 0) :=
    (TwoSidedAux.cones_disjoint_boxK hH hy hfar).mono_left
      (union_subset_union hpcone hmcone)
  have hdet := TwoSidedAux.detourCost_le_triExcess (Qbi.isBigeodesic hq) (Qbi.zero hq)
    hm (hαray y) (hnβray y) havoid hwp hwqp hwm hwqm
  have hsum := hcross 0 y q (Qbi.zero hq) (Qbi.isBigeodesic hq) wp wm hwp hwqp hwm hwqm
  apply hdet.trans
  apply EReal.coe_le_coe_iff.mpr
  linarith only [hsum.1, hsum.2.2.1, hsum.2.2.2]

end AhlbergHoffman.A2.PartF
