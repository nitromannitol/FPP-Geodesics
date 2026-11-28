/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasureNoCompulsoryEdgeEqZero
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsFamilyOfCompulsoryEdges
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsGetVertEqOfForallIsGeodesicMemEdges
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.AeBusemannLinearToOfPrefixLimit
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.AeTendstoToContactOfBusemannLinearTo
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedFamilyAuxGeometry

/-!
# The prescribed coalescing family

Source: Part I, Section 9 (paths to a prescribed contact; compulsory common edges; coalescence; fixed-slope uniqueness at all roots).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The prescribed coalescing family** (Part I, Section 9). Under A1, for each deterministic supporting form `f`,
almost surely there is a family of injective rays `G x` from every root `x`, all Busemann-linear to `f`, such that
every ray from `x` Busemann-linear to `f` equals `G x`, any two family rays coalesce, and for every depth `i` all
geodesic walks from `x` to sufficiently late terminals `z → S_f` begin with the first `i` steps of `G x`. -/
theorem ae_prescribed_coalescing_family (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f) :
    ∀ᵐ ω ∂P, ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ,
      (∀ x, G x ∈ rays ω x ∧ Function.Injective (G x) ∧ BusemannLinearTo ω (G x) f) ∧
      (∀ x, ∀ g ∈ rays ω x, BusemannLinearTo ω g f → g = G x) ∧
      (∀ x y, ∃ m n : ℕ, ∀ k : ℕ, G x (m + k) = G y (n + k)) ∧
      ∀ x (i : ℕ), ∀ᶠ z in toContact (contactArc μ f), ∀ p : grid.Walk x z, IsGeodesic ω p →
        ∀ j ≤ i, p.getVert j = G x j := by
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  have hne : (toContact (contactArc μ f)).NeBot := toContact_neBot hu hu.1
  -- the null events of `measure_noCompulsoryEdge_eq_zero`, over all finite sets of excluded sites and roots
  have hnull : ∀ᵐ ω ∂P, ∀ Q X : Finset (ℤ × ℤ), X.Nonempty →
      ω ∉ {ω : Config | ∀ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) →
        ¬ ∀ᶠ z in toContact (contactArc μ f), ∀ b ∈ X, (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
          ∀ p : grid.Walk b z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges} := by
    rw [ae_all_iff]
    intro Q
    rw [ae_all_iff]
    intro X
    by_cases hX : X.Nonempty
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (measure_noCompulsoryEdge_eq_zero P hP μ hμ f hf Q X hX)] with ω h _ using h
    · exact Eventually.of_forall fun ω h => absurd h hX
  filter_upwards [ae_forall_pos_and_existsUnique_isGeodesic P hP, hnull,
    ae_busemannLinearTo_of_prefix_limit P hP μ hμ f hf,
    ae_tendsto_toContact_of_busemannLinearTo P hP μ hμ f hf] with ω ⟨hpos, huniq⟩ hn hlin htend
  -- compulsory common edges outside every finite set, for every finite set of roots
  have hcomp : ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact (contactArc μ f), ∀ b ∈ X, ∀ p : grid.Walk b z, IsGeodesic ω p →
        (e : Sym2 (ℤ × ℤ)) ∈ p.edges := by
    intro X Q
    have h := hn Q (insert 0 X) (Finset.insert_nonempty _ _)
    simp only [not_forall, not_not] at h
    obtain ⟨e, he, hev⟩ := h
    refine ⟨e, he, ?_⟩
    filter_upwards [hev] with z hz b hb p hp
    exact (hz b (Finset.mem_insert_of_mem hb)).2 p hp
  obtain ⟨G, hGray, hGpre⟩ := exists_family_of_compulsoryEdges ω (contactArc μ f) hpos huniq hcomp
  refine ⟨G, fun x => ⟨(hGray x).1, (hGray x).2, hlin x (G x) (hGray x).1 (hGray x).2 (hGpre x)⟩, ?_, ?_, hGpre⟩
  · -- fixed-slope uniqueness: test the ray at its own vertices
    intro x g hg hgB
    funext j
    have hev := (htend x g hg hgB).eventually (hGpre x j)
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop j)).exists
    obtain ⟨p, hp, hpv⟩ := PrescribedFamilyAux.exists_isGeodesic_getVert_eq hg n
    rw [← hpv j hn2, hn1 p hp j le_rfl]
  · -- coalescence
    intro x y
    obtain ⟨e, -, hev⟩ := hcomp {x, y} ∅
    obtain ⟨z₀, hz₀⟩ := hev.exists
    obtain ⟨m, n, hmn⟩ := exists_getVert_eq_of_forall_isGeodesic_mem_edges ω hpos huniq x y e
      {z | ∀ b ∈ ({x, y} : Finset (ℤ × ℤ)), ∀ p : grid.Walk b z, IsGeodesic ω p →
        (e : Sym2 (ℤ × ℤ)) ∈ p.edges} ⟨z₀, hz₀⟩
      (fun z hz => hz x (by simp)) (fun z hz => hz y (by simp))
    refine ⟨m, n, fun k => ?_⟩
    obtain ⟨z, hz, hzx, hzy⟩ := (hev.and ((hGpre x (m + k)).and (hGpre y (n + k)))).exists
    obtain ⟨p, hp⟩ := (huniq x z).exists
    obtain ⟨q, hq⟩ := (huniq y z).exists
    rw [← hzx p hp (m + k) le_rfl, ← hzy q hq (n + k) le_rfl]
    exact hmn z hz p q hp hq k

end AhlbergHoffman.Ordinary
