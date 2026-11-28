/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Infimum.Approximation
public import AhlbergHoffman.Strict.Roads.Geometry
public import AhlbergHoffman.Strict.Statements.Roads.RoadInfimum

/-! # The road-pair mean set

Both roads use the same actual private field. This is an adapter to the
infimum, with no surrogate admissible class or chosen minimizer.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.R415.P10

variable (P : Measure Config) [IsProbabilityMeasure P] {μ : PlaneNorm}
variable (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+)

def RoadPair := Σ U : PrivateField,
  AdmissibleRoad P n g.frame (Roads.directionA g) ((g.s : ℝ) / 1000) U ×
  AdmissibleRoad P n g.frame (Roads.directionB g) ((g.s : ℝ) / 1000) U

def pairMean (r : RoadPair P f g n) : ℝ :=
  letI := r.1.sampleMeasurable
  let mean := fun R : Config × (r.1.Index → r.1.Sample) → ParametrizedWalk =>
    ∫ q, roadPeriodCost q.1 (R q) 0 -
      f.h (walkPoint (R q) (cutParameter (R q) 1) -
        walkPoint (R q) (cutParameter (R q) 0)) ∂(P.prod (Measure.infinitePi r.1.law))
  max (mean r.2.1.rule) (mean r.2.2.rule)

def roadMeanSet : Set ℝ := Set.range (pairMean P f g n)

theorem roadInfimum_eq_meanSet :
    roadInfimum P f g n = sInf (realMeanImage (roadMeanSet P f g n)) := by
  unfold roadInfimum
  dsimp only
  apply congrArg sInf
  ext β
  constructor
  · rintro ⟨U, RA, RB, rfl⟩
    exact ⟨pairMean P f g n ⟨U, RA, RB⟩, ⟨⟨U, RA, RB⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨U, RA, RB⟩, rfl⟩, rfl⟩
    exact ⟨U, RA, RB, rfl⟩

theorem roadInfimum_le_pairMean (r : RoadPair P f g n) :
    roadInfimum P f g n ≤ (pairMean P f g n r : EReal) := by
  rw [roadInfimum_eq_meanSet]
  exact sInf_le ⟨_, ⟨r, rfl⟩, rfl⟩

theorem roadInfimum_finite_of_bounds {l U : ℝ}
    (hl : (l : EReal) ≤ roadInfimum P f g n)
    (hu : roadInfimum P f g n ≤ (U : EReal)) :
    (roadMeanSet P f g n).Nonempty ∧ BddBelow (roadMeanSet P f g n) ∧
      roadInfimum P f g n = ((sInf (roadMeanSet P f g n) : ℝ) : EReal) ∧
      l ≤ sInf (roadMeanSet P f g n) ∧ sInf (roadMeanSet P f g n) ≤ U := by
  rw [roadInfimum_eq_meanSet] at hl hu ⊢
  exact finite_real_infimum_of_bounds _ l U hl hu

theorem roadInfimum_contraction_of_improvement (D : ℕ+) {l U lOut κ : ℝ}
    (hl : (l : EReal) ≤ roadInfimum P f g n)
    (hu : roadInfimum P f g n ≤ (U : EReal)) (hU : 0 < U)
    (hlOut : (lOut : EReal) ≤ roadInfimum P f g (D * n)) (hκ : 0 ≤ κ)
    (himprove : ∀ r : RoadPair P f g n, pairMean P f g n r ≤ 2 * U →
      ∃ rOut : RoadPair P f g (D * n),
        pairMean P f g (D * n) rOut ≤ κ * pairMean P f g n r) :
    roadInfimum P f g (D * n) ≤ (κ : EReal) * roadInfimum P f g n := by
  simp only [roadInfimum_eq_meanSet] at hl hu hlOut ⊢
  have hbOut : BddBelow (roadMeanSet P f g (D * n)) := by
    refine ⟨lOut, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hlOut.trans (sInf_le ⟨_, ⟨r, rfl⟩, rfl⟩))
  apply infimum_contraction_of_doubled_bound hl hu hU hbOut hκ
  rintro _ ⟨r, rfl⟩ hr
  obtain ⟨rOut, hOut⟩ := himprove r hr
  exact ⟨_, ⟨rOut, rfl⟩, hOut⟩

end AhlbergHoffman.Strict.R415.P10
