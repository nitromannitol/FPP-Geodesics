/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux11
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic

/-!
# Selector helpers 12: the almost sure facts (topic `Selector`, P2-13)

`ae_selFacts`: the almost sure facts `SelFacts` at the reference rays `S.G ρ_ℓ ω 0`, `S.G ρ_r ω 0` from the
canonical data, P1-19, P1-23, P1-29, P1-31 and the extended order lemma (all explicit hypotheses).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem ae_selFacts {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀)
    (h19 : ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∀ ρ ∈ D₀ ∪ (S.DJ J).all, ¬ BusemannLinearTo ω (upperArm g) ρ ∧ ¬ BusemannLinearTo ω (lowerArm g) ρ)
    (h23 : Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ J.F.e₁) (upperDual μ J.F))
    (h29 : ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc,
      BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → J.r ρp < J.r ρq →
        DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N)
    (h31 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H)
    (hext : ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc,
      ∀ ρq : Plane →L[ℝ] ℝ, IsSupporting μ ρq → (∀ d ∈ contactArc μ ρq, 0 < inner ℝ J.F.e₂ d) →
      BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq →
        (J.r ρp < J.r ρq → DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N) ∧
        (J.r ρq < J.r ρp → DisjointTails q p ∧ ∀ᶠ N in atTop, J.ArrivesLeft q p N)) :
    ∀ᵐ ω ∂P, SelFacts J (S.DJ J) ω (S.G J.ρl ω 0) (S.G J.ρr ω 0) := by
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP, hS.ae_mem_Ω₀, h19, h29, h31, hext] with
    ω hpu hΩ h19ω h29ω h31ω hextω
  have tl := (hS.canonicalTree (CanonicalData.mem_Qall_of_mem_D₀ J.ρl_mem)).2.2.2.2.2 ω
    (S.Ω₀_subset_Ωγ (CanonicalData.mem_Qall_of_mem_D₀ J.ρl_mem) hΩ)
  have tr := (hS.canonicalTree (CanonicalData.mem_Qall_of_mem_D₀ J.ρr_mem)).2.2.2.2.2 ω
    (S.Ω₀_subset_Ωγ (CanonicalData.mem_Qall_of_mem_D₀ J.ρr_mem) hΩ)
  obtain ⟨hra, hla, hua, -⟩ := tl.1 0
  obtain ⟨hrb, hlb, hub, -⟩ := tr.1 0
  have hray := hS.rayEvent.2.2.2 ω (S.Ω₀_subset_Ωray hΩ)
  have hplan : ∀ g ∈ rays ω 0, Planar.IsRay Planar.squareLattice g := fun g hg =>
    Glue.isRay_planar hpu.1 hg.2
  refine ⟨hS.chartBase, h23, hpu.2, hpu.1, hra, hrb, hla, hlb, hua, hub, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨-, ⟨ρ, ⟨hs, hl⟩, -⟩, hd⟩ := hray.2.1 0 g hg
    exact ⟨ρ, hs, hl, hd ρ hs hl⟩
  · obtain ⟨H, hH⟩ := h31ω 0
    refine ⟨H, fun n => hH.1 _ hra ⟨(hplan _ hra).injective, hra.2, J.ρl, J.ρl_mem_arc, hla⟩ n,
      fun n => hH.1 _ hrb ⟨(hplan _ hrb).injective, hrb.2, J.ρr, J.ρr_mem_arc, hlb⟩ n⟩
  · intro p hp q hq ρp hρp ρq hρq hl1 hl2 hlt
    exact h29ω 0 0 p hp q hq ρp hρp ρq hρq hl1 hl2 hlt
  · intro p hp q hq ρp hρp ρq hs hc hl1 hl2
    exact hextω 0 0 p hp q hq ρp hρp ρq hs hc hl1 hl2
  · intro g hg hb ρ hm
    exact (h19ω g hg hb ρ hm).1

end AhlbergHoffman.Bigeo.Part2
