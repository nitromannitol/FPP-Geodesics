/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerSlopes
public import AhlbergHoffman.A2.PartC.Expectation.GapOrder

/-! # Choosing the lower inner barriers at an active corner

There are three alternatives: convergence
of canonical slopes, approximation inside a nonempty gap, or the fixed
canonical endpoint of an empty gap. In the last case activity puts that
endpoint strictly inside the supporting interval.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_exists_lower_inner_barriers (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA31 : ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
      ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
        ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
      Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hDc : IsClosed (slopeSet P)) (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    {p : Plane} (hact : IsActiveCorner P μ p) {rm rp : Plane →L[ℝ] ℝ}
    (hm : rm ∈ (supportSet μ p).extremePoints ℝ)
    (hp : rp ∈ (supportSet μ p).extremePoints ℝ)
    (hparam : cornerSupportParam p rm < cornerSupportParam p rp)
    (horient : ∀ r ∈ supportInterior μ p, SlopeCCW rm r rp)
    (hnD : -rm ∈ slopeSet P)
    {Gm Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (hGp : IsCanonicalFamily P Gp rp) :
    ∃ K : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n k, Measurable fun ω => K n ω k) ∧
      (∀ᵐ ω ∂P, ∀ n, K n ω ∈ rays ω 0 ∧ dir (K n ω) = {‖p‖⁻¹ • p} ∧
        EndsCCW (Gm ω 0) (K n ω) (Gp ω 0)) ∧
      ((∀ᵐ ω ∂P, Tendsto (fun n => K n ω) atTop (𝓝 (Gm ω 0))) ∨
        ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
          IsGap (slopeSet P) rm b ∧ b ∈ supportInterior μ p ∧
          IsCanonicalFamily P F b ∧ GapEmpty P rm b ∧
          ∀ n ω, K n ω = F ω 0) := by
  classical
  have hne : rm ≠ rp := fun he => (ne_of_lt hparam) (congrArg (cornerSupportParam p) he)
  rcases expectation_exists_lower_inner_slopes_or_gap hact.1.1 hDc hDs hm hp hparam
      ⟨Gm, hGm⟩ hnD ⟨Gp, hGp⟩ with ⟨s, hs, hmono, hlim⟩ | ⟨b, hgap, hb, hside, hscope⟩
  · obtain ⟨K, hKm, hK, hconv⟩ := expectation_canonical_inner_approximation P hP μ
      hA15 hA21 hA31 hact.1 hGm hGp hGm s hs
      (Or.inr fun n => Or.inr (Or.inr (hmono n))) hlim
    exact ⟨K, hKm, hK, Or.inl hconv⟩
  · obtain ⟨F, hF⟩ := hgap.2.1
    by_cases he : GapEmpty P rm b
    · have hbi := expectation_inner_endpoint_of_active_empty_gap P hact hDs hm hp hne
        horient hgap hb he
      refine ⟨fun _ ω => F ω 0,
        fun _ k => (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hF.1.1), ?_,
        Or.inr ⟨b, F, hgap, hbi, hF, he, fun _ _ => rfl⟩⟩
      filter_upwards [ae_isMetricConfig P hP, hF.1.2.1, hA15 hF, hA21 hGm hF hGp]
        with ω hω hf hd ho n
      have hsingle := Barrier.contactArc_eq_singleton_of_supportInterior_corner hact.1 hbi
      have hdir : dir (F ω 0) = {‖p‖⁻¹ • p} := by
        apply (R418.Sector.dir_nonempty
          (Glue.isRay_planar hω.1 (hf 0).2).tendsto_cofinite).subset_singleton_iff.mp
        rw [← hsingle]
        exact hd 0
      exact ⟨hf 0, hdir, (ho 0).mpr (horient b hbi)⟩
    · obtain ⟨Km, Kp, hKm, _, hgood⟩ := expectation_gap_inner_full_order P hP μ hμ
        hgap hGm hF hact.1.1 (fun r hr ho => (hscope r hr ho).2) (hB06 hgap hGm hF) he
      have hcompare : ∀ᵐ ω ∂P, F ω 0 = Gp ω 0 ∨ EndsCCW (Gm ω 0) (F ω 0) (Gp ω 0) := by
        rcases hside with heq | hi
        · subst b
          exact (hA20 hF hGp).mono fun _ h => Or.inl (h 0)
        · exact (hA21 hGm hF hGp).mono fun _ h => Or.inr ((h 0).mpr (horient b hi))
      refine ⟨Km, hKm, ?_, Or.inl (hgood.mono fun _ h => h.2.1)⟩
      filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGp.1.2.1, hF.1.2.1,
        hgood, hcompare] with ω hω hgm hgp hf hg hc n
      have hn := hg.1 n
      refine ⟨hn.1, hn.2.2.1, ?_⟩
      rcases hc with heq | ho
      · simpa only [heq] using hn.2.2.2.2.2.1
      · exact Barrier.endsCCW_trans_left hω (hgm 0) hn.1 (hf 0) (hgp 0)
          hn.2.2.2.2.2.1 ho

end AhlbergHoffman.A2.PartC
