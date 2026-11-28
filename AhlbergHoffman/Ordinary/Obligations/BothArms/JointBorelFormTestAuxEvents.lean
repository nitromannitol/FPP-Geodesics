/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.JointBorelFormTestAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.EventuallyToContactIff
public import AhlbergHoffman.Infra.Shape.Cylinder

/-! Countable measurable tests for finite geodesics and terminal tails. -/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.JointBorelFormTestAux

/-- Existence and compulsory edge membership are measurable finite-walk tests. -/
theorem measurable_walk_test (X : Finset (ℤ × ℤ)) (e : Edge) (z : ℤ × ℤ) :
    Measurable fun ω : Config => ∀ b ∈ X,
      (∃ w : grid.Walk b z, IsGeodesic ω w) ∧
      ∀ w : grid.Walk b z, IsGeodesic ω w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges := by
  apply Measurable.forall
  intro b
  let : Countable (grid.Walk b z) := SimpleGraph.Walk.support_injective.countable
  have hw (w : grid.Walk b z) : Measurable fun ω : Config => IsGeodesic ω w :=
    measurableSet_setOfPred.mp
      (measurableSet_eq_fun (Shape.measurable_walkCost w) (Shape.measurable_passageTime b z))
  exact measurable_const.imp ((Measurable.exists hw).and
    (Measurable.forall fun w => (hw w).imp measurable_const))

/-- A terminal eventuality is measurable on the supporting interval. -/
theorem measurable_gated_eventually (μ : PlaneNorm) (lo hi : ℝ)
    (φ : ℝ → Plane →L[ℝ] ℝ) (hφ : ContinuousOn φ (Icc lo hi))
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s))
    (P : (ℤ × ℤ) → Config → Prop) (hP : ∀ z, Measurable (P z)) :
    Measurable fun p : Config × ℝ => p.2 ∈ Icc lo hi →
      ∀ᶠ z in toContact (contactArc μ (-φ p.2)), P z p.1 := by
  have hne (s : ℝ) (hs : s ∈ Icc lo hi) : (contactArc μ (-φ s)).Nonempty :=
    Convex.IsSupporting.contactArc_nonempty (supporting_neg (hφs s hs))
  have hdist (z : ℤ × ℤ) (j : ℕ) : Measurable fun p : Config × ℝ =>
      p.2 ∈ Icc lo hi ∧
      Metric.infDist (unitDir z) (contactArc μ (-φ p.2)) < 1 / ((j : ℝ) + 1) :=
    (measurable_contact_distance μ lo hi (fun s => -φ s) hφ.neg hne
      (unitDir z) (1 / ((j : ℝ) + 1))).comp measurable_snd
  have hm : Measurable fun p : Config × ℝ => ∃ j : ℕ, ∀ z : ℤ × ℤ,
      (j : ℝ) ≤ ‖toPlane z‖ →
      (p.2 ∈ Icc lo hi ∧
        Metric.infDist (unitDir z) (contactArc μ (-φ p.2)) < 1 / ((j : ℝ) + 1)) →
      P z p.1 :=
    Measurable.exists fun j => Measurable.forall fun z =>
      measurable_const.imp ((hdist z j).imp ((hP z).comp measurable_fst))
  convert hm using 1
  funext p
  apply propext
  constructor
  · intro hp
    by_cases hs : p.2 ∈ Icc lo hi
    · obtain ⟨j, hj⟩ := (eventually_toContact_iff
        (Convex.isCompact_contactArc (μ := μ.1) (-φ p.2)) (hne p.2 hs) _).mp (hp hs)
      exact ⟨j, fun z hz hd => hj z hz hd.2⟩
    · exact ⟨0, fun _ _ hd => False.elim (hs hd.1)⟩
  · rintro ⟨j, hj⟩ hs
    apply (eventually_toContact_iff
      (Convex.isCompact_contactArc (μ := μ.1) (-φ p.2)) (hne p.2 hs) _).mpr
    exact ⟨j, fun z hz hd => hj z hz ⟨hs, hd⟩⟩

end AhlbergHoffman.Ordinary.JointBorelFormTestAux
