/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.BusemannEq
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.GoodPairsProof

/-!
# Coalescence on the joining

Crossing, the good pair, the strict comparison and the equality of the restricted Busemann functions
contradict a non-coalescing pair of canonical ends.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **Coalescence on the joining**, with its inputs as hypotheses: the crossing step, the strict comparison and
the existence of the restricted Busemann functions on the joining, together with the inputs of the equality of
the restricted Busemann functions (the ordering and the restricted drift); the existence of a good pair is proved. -/
theorem ae_coalesce_on_joining_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ)
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) {κ : Kernel Config Config}
    (hκ : IsRedrawKernel P n t κ)
    (hD57 : ∀ᵐ q ∂(P.compProd κ), ¬ Coalesce (G q.1 0) (G q.2 0) → ∃ σ : Bool, ∀ i j : ℤ,
      (if σ then i < j else j < i) → ∃ a b, R q.1 i a = R q.2 j b)
    (hD58 : ∀ᵐ q ∂(P.compProd κ), ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
      IsSiteBusemann q.2 n t (G q.2 0) b' → ∀ i j : ℤ, (∃ a c, R q.1 i a = R q.2 j c) →
      0 < b i j - b' i j ∨
        ∃ z, z ∈ range (R q.1 i) ∧ z ∈ range (R q.1 j) ∧ z ∈ range (R q.2 i) ∧ z ∈ range (R q.2 j))
    (hD53 : ∀ᵐ ω ∂P, ∃ b : ℤ → ℤ → ℝ, IsSiteBusemann ω n t (G ω 0) b)
    (hD56 : ∀ᵐ q ∂(P.compProd κ), ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
      IsSiteBusemann q.2 n t (G q.2 0) b' →
      (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j))
    (hD51 : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
        |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
            (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
          r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C) :
    ∀ᵐ q ∂(P.compProd κ), Coalesce (G q.1 0) (G q.2 0) := by
  have hκm : IsMarkovKernel κ := hκ.1
  have hb1 : ∀ᵐ q ∂(P.compProd κ), ∃ b : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [dl_fst_compProd_map P κ]; exact hD53)
  have hb2 : ∀ᵐ q ∂(P.compProd κ), ∃ b : ℤ → ℤ → ℝ, IsSiteBusemann q.2 n t (G q.2 0) b :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hκ.2.2.2.1]; exact hD53)
  have h59 := ae_good_site_pairs_proof P hP hn t hR hκ
  have h60 := ae_restricted_busemann_eq_on_joining_of P hG t hκ hD56 hD51
  filter_upwards [hD57, hD58, h59, h60, hb1, hb2] with q h57 h58 h59 h60 ⟨b, hb⟩ ⟨b', hb'⟩
  by_contra hnc
  obtain ⟨σ, hσ⟩ := h57 hnc
  obtain ⟨i, j, hij, hno⟩ := h59 hnc σ
  rcases h58 b b' hb hb' i j (hσ i j hij) with h | h
  · rw [h60 b b' hb hb', sub_self] at h
    exact lt_irrefl _ h
  · exact hno h
end AhlbergHoffman.A2.PartD
