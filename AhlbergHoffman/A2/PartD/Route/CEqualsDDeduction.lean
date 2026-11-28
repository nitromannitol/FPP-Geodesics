/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.GapAffine
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxZeroOne
public import AhlbergHoffman.A2.PartB.Obligations.GapSet

/-!
# The deduction of `C = D` on a gap

The non-affinity statement and the existence of the all-root family in a gap are hypotheses of the variant
`gap_empty_of_forall_busemannLinearTo_of`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

theorem gap_empty_of_forall_busemannLinearTo_of (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hD13 : (∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ), (∀ x k, Measurable fun ω => H ω x k) →
      (∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) →
      ∀ (L : ℕ → ℕ), Tendsto L atTop atTop →
      P {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
        Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
          |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)} = 0)
    (hD34 : ∃ H : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x k, Measurable fun ω => H ω x k) ∧
      ∀ᵐ ω ∂P, (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) →
        IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (harb : SlopeCCW a r b)
    (hlin : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      BusemannLinearTo ω g r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) := by
  have hB := PartB.ae_gap_empty_or_infinite P hP hab hGa hGb
  rcases PartA.zero_one_gap_nonempty P hP hGa.1 hGb.1 hB with h | hne
  · exact h
  exfalso
  obtain ⟨t, ht, hrt⟩ := exists_mem_Ioo_eq_lineMap_of_isGap_proof P hP μ hμ hab hr harb
  obtain ⟨H, hHm, hH⟩ := hD34
  have hH' : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0) := by
    filter_upwards [hH, hne] with ω h1 h2
    exact h1 (h2 0)
  have h0 := hD13 hne H hHm hH' (fun m => m) tendsto_id
  have hin : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ,
      IsBusemann ω (H ω 0) B ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * (fun m : ℕ => m) m) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / ((fun m : ℕ => m) m : ℝ))
        atTop (𝓝 0)} := by
    filter_upwards [hH', hlin] with ω ⟨h1, h2⟩ h3
    obtain ⟨B, hB1, hB2⟩ := h3 0 (H ω 0) (h1.mem_rays 0) h2
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, B, hB1, ?_⟩
    have := tendsto_sup_box_div_of_isLittleO_proof hB2 (fun m => m) tendsto_id
    have e : ∀ z : ℤ × ℤ, B 0 z - r (toPlane z) =
        B 0 z - a (toPlane z) - t * (b - a) (toPlane z) := by
      intro z; rw [hrt]; simp only [add_apply, smul_apply,
        smul_eq_mul]; ring
    simp only [e] at this
    exact this

  have h2 := ae_iff.1 hin
  have h3 := measure_union_null h0 h2
  have h4 : ({ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * (fun m : ℕ => m) m) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / ((fun m : ℕ => m) m : ℝ))
        atTop (𝓝 0)} ∪ {ω | ¬ ω ∈ {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ,
      IsBusemann ω (H ω 0) B ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * (fun m : ℕ => m) m) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / ((fun m : ℕ => m) m : ℝ))
        atTop (𝓝 0)}}) = univ := by
    ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; tauto
  rw [h4] at h3
  simp at h3

end AhlbergHoffman.A2.PartD
