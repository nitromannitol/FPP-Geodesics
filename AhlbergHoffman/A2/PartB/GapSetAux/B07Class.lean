/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07Dir
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Final

/-!
# Interior rays hitting an open set form a class satisfying the hypotheses of the convex-class lemma

Conditional on the planar order-convexity step `PlanarHitConv`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.B07

open GapSetAux

/-- The interior rays whose direction set meets `O`. -/
def hitClass (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (O : Set Plane) (ω : Config) :
    Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ gapRayClass Ga Gb ω ∧ g ∈ hitSet O}

/-- An open ball of radius below one. -/
def IsSmallBall (O : Set Plane) : Prop := ∃ (q : Plane) (r : ℝ), 0 < r ∧ r < 1 ∧ O = Metric.ball q r

/-- The planar step: for balls of radius below one the class of interior rays whose direction set
meets the ball is order convex in the cut order at `G_a`. -/
def PlanarHitConv (P : Measure Config) (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  ∀ᵐ ω ∂P, ∀ O : Set Plane, IsSmallBall O → ∀ g₁ g₂ g : ℕ → ℤ × ℤ,
    g₁ ∈ gapRayClass Ga Gb ω → g₂ ∈ gapRayClass Ga Gb ω → g ∈ rays ω (g 0) →
    EndsCCW (Ga ω (g 0)) g₁ g → EndsCCW (Ga ω (g 0)) g g₂ →
    g₁ ∈ hitSet O → g₂ ∈ hitSet O → g ∈ hitSet O

theorem coalesce_refl (g : ℕ → ℤ × ℤ) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩

theorem ae_hitClass_cov (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (O : Set Plane) :
    ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ hitClass Ga Gb O (latticeShift z ω) ↔
      (fun k => g k + z) ∈ hitClass Ga Gb O ω := by
  have hmetric : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) := by
    simp only [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  filter_upwards [hmetric, ae_gapRayClass_covariant P hP hGa hGb] with ω hm hc z g
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hc z g).1 h1, (hitSet_add (hm z) h1.1 z O).2 h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := (hc z g).2 h1
    exact ⟨h1', (hitSet_add (hm z) h1'.1 z O).1 h2⟩

theorem vhyp_hitClass (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hplan : PlanarHitConv P Ga Gb) {O : Set Plane} (hOo : IsOpen O) (hO : IsSmallBall O)
    (hpos : 0 < P {ω | ∃ g ∈ hitClass Ga Gb O ω, g 0 = 0}) :
    B10.VHyp P Ga Gb (hitClass Ga Gb O) := by
  refine ⟨?_, ae_hitClass_cov P hP hGa hGb O, ?_, ?_, ?_, hpos⟩
  · exact (measurableSet_mem_gapRayClass_at_start hGa hGb).inter
      ((measurableSet_hitSet hOo).preimage measurable_snd)
  · filter_upwards [hGa.1.2.2.2, hGb.1.2.2.2] with ω hgac hgbc g g' hg hg' hco
    have e := endsCCW_congr_coalesce_all (hgac (g 0) (g' 0)) hco (hgbc (g 0) (g' 0))
    have e2 := hitSet_congr (O := O) hco
    constructor
    · rintro ⟨⟨-, h⟩, h2⟩
      exact ⟨⟨hg', e.1 h⟩, e2.1 h2⟩
    · rintro ⟨⟨-, h⟩, h2⟩
      exact ⟨⟨hg, e.2 h⟩, e2.2 h2⟩
  · filter_upwards with ω g hg using hg.1
  · filter_upwards [hplan, hGa.1.2.2.2, hGb.1.2.2.2] with ω hpl hgac hgbc g₁ h₁ g₂ h₂ g hg c₁ c₂
    have i₂ : EndsCCW (Ga ω (g 0)) g₂ (Gb ω (g 0)) :=
      (endsCCW_congr_coalesce_all (hgac _ _) (coalesce_refl g₂) (hgbc _ _)).1 h₂.1.2
    exact ⟨⟨hg, B10.trans c₂ i₂⟩, hpl O hO g₁ g₂ g h₁.1 h₂.1 hg c₁ c₂ h₁.2 h₂.2⟩

end AhlbergHoffman.A2.PartB.B07
