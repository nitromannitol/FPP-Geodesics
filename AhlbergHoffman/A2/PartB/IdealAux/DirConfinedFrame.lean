/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblySetup
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyDir
public import AhlbergHoffman.A2.PartB.LateAux.Frame.ExistsFrame
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.R418.Rayb.Supporting

/-! # A deterministic reference frame from the canonical-family conclusions (common direction set, end order) -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Ideal

open Late

/-- The frame used by the late-witness lemma, with exactly its inputs on the common direction set and the end order. -/
theorem exists_setup_of_A17_A21 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {q qU : Plane →L[ℝ] ℝ} (hqU : ∀ x : Plane, qU x = q (planeRot (planeRot (planeRot x))))
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hL : IsCanonicalFamily P FL q)
    (hU : IsCanonicalFamily P FU qU)
    (hA17 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r →
      ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃) :
    ∃ A : Plane ≃ₗᵢ[ℝ] Plane, ∀ᵐ ω ∂P, Setup ω (FL ω) (FU ω) A := by
  obtain ⟨μ, hμ, -, hsymm⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hrotμ : ∀ x, μ.1 (planeRot x) = μ.1 x := fun x => (hsymm x).1
  have hsupp : IsSupporting μ q := by
    obtain ⟨-, hrays, -, -⟩ := hL.1
    obtain ⟨ω, ⟨h, hω⟩, hr, hlin⟩ := (((R418.rayb_supporting_direction_ae P μ hμ).and
      (ae_isMetricConfig P hP)).and (hrays.and hL.2)).exists
    exact (h hω.1 (FL ω 0) q (hr 0).2 hlin).1
  have hq0 : q ≠ 0 := by
    obtain ⟨p, -, hp, -⟩ := hsupp
    intro h
    rw [h] at hp
    simp at hp
  obtain ⟨K, hKsub, hKc, hKconn, hK⟩ := hA17 μ hμ hL
  obtain ⟨A, hdet, hKq, hKr, -⟩ :=
    exists_frame_of_rotated_contact_sets μ hrotμ hsupp hKc hKconn hKsub
  have hKU := ae_dir_upper_eq P hP hA21 hq0 hqU hL hU hK
  have hnc := PartA.ae_not_coalesce_of_slopes_ne hL hU (ne_rot_slope hq0 hqU)
  refine ⟨A, ?_⟩
  filter_upwards [ae_isMetricConfig P hP, hL.1.2.1, hU.1.2.1, hL.1.2.2.2, hU.1.2.2.2, hnc, hK,
    hKU] with ω hω rL rU cL cU nc hK' hKU'
  exact ⟨hω, rL, rU, cL, cU, fun x => nc x x, hdet,
    fun x u hu => hKq u (by rw [← hK' x]; exact hu),
    fun x u hu => by
      rw [hKU' x] at hu
      exact hKr u hu,
    fun x => by rw [hKU' x, hK' x]⟩

end AhlbergHoffman.A2.PartB.Ideal
