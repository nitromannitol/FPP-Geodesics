/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.GoodExist
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Good boundary indices are unbounded in both directions

The good set is `θ_τ`-stationary by covariance of the canonical family; the Poincare recurrence theorem for the
measure preserving shift `θ_{±τ}` makes it unbounded in both directions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2

/-- Index `j` is good for `ω`. -/
def dl3Good (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (n t : ℤ × ℤ) (ω : Config) (j : ℤ) : Prop :=
  ∀ k, G ω (bdrySite n t j) k ∈ fwdHalfPlane n t

theorem dl3_good_shift {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {n t : ℤ × ℤ} {ω : Config}
    (hcov : ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) (j m : ℤ) :
    dl3Good G n t (latticeShift (m • tangent n) ω) j ↔ dl3Good G n t ω (j + m) := by
  unfold dl3Good
  refine forall_congr' fun k => ?_
  rw [hcov, dl3_mem_fwdHalfPlane_iff, dl3_mem_fwdHalfPlane_iff, dl3_bdrySite_add_tangent]
  show _ ≤ dl3Level n (G ω (bdrySite n t (j + m)) k - m • tangent n) ↔ _
  rw [dl3_level_sub, dl3_level_smul_tangent, sub_zero]

theorem dl3_iterate_shift (z : ℤ × ℤ) (m : ℕ) (ω : Config) :
    (latticeShift z)^[m] ω = latticeShift (m • z) ω := by
  induction m with
  | zero => simp [latticeShift_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, latticeShift_latticeShift, succ_nsmul]

theorem dl3_measurableSet_good {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (n t : ℤ × ℤ)
    (j : ℤ) : MeasurableSet {ω | dl3Good G n t ω j} := by
  have : {ω | dl3Good G n t ω j} =
      ⋂ k : ℕ, (fun ω => G ω (bdrySite n t j) k) ⁻¹' (fwdHalfPlane n t) := by
    ext ω; simp [dl3Good]
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  exact (measurable_pi_apply k |>.comp ((measurable_pi_apply _).comp hG))
    (Set.to_countable _).measurableSet

/-- Recurrence in one direction, `z = ±τ`. -/
theorem dl3_ae_recur (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    {n t : ℤ × ℤ} (z : ℤ × ℤ) (j : ℤ) :
    ∀ᵐ ω ∂P, dl3Good G n t (latticeShift (j • tangent n) ω) 0 →
      ∃ᶠ m : ℕ in atTop, dl3Good G n t (latticeShift (j • tangent n + m • z) ω) 0 := by
  have hmp := hP.ergodic.1 z
  have hcons := hmp.conservative
  have hE : MeasurableSet {ω | dl3Good G n t ω 0} := dl3_measurableSet_good hG n t 0
  have h1 := hcons.ae_mem_imp_frequently_image_mem hE.nullMeasurableSet
  have h2 := (hP.ergodic.1 (j • tangent n)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with ω hω hgood
  have := hω hgood
  refine this.mono fun m hm => ?_
  rwa [dl3_iterate_shift, latticeShift_latticeShift] at hm

/-- **Good indices**, recurrence part: given a.e. existence of a good index. -/
theorem dl3_ae_good_unbounded (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : Measurable G)
    (hcovAe : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    {n t : ℤ × ℤ} (hex : ∀ᵐ ω ∂P, ∃ j : ℤ, dl3Good G n t ω j) :
    ∀ᵐ ω ∂P, ∀ N : ℕ,
      (∃ j : ℤ, (N : ℤ) ≤ j ∧ dl3Good G n t ω j) ∧ ∃ j : ℤ, j ≤ -(N : ℤ) ∧ dl3Good G n t ω j := by
  have rp : ∀ᵐ ω ∂P, ∀ j : ℤ, dl3Good G n t (latticeShift (j • tangent n) ω) 0 →
      ∃ᶠ m : ℕ in atTop, dl3Good G n t (latticeShift (j • tangent n + m • tangent n) ω) 0 :=
    ae_all_iff.2 fun j => dl3_ae_recur P hP hGm (n := n) (t := t) (tangent n) j
  have rn : ∀ᵐ ω ∂P, ∀ j : ℤ, dl3Good G n t (latticeShift (j • tangent n) ω) 0 →
      ∃ᶠ m : ℕ in atTop, dl3Good G n t (latticeShift (j • tangent n + m • (-tangent n)) ω) 0 :=
    ae_all_iff.2 fun j => dl3_ae_recur P hP hGm (n := n) (t := t) (-tangent n) j
  filter_upwards [hcovAe, hex, rp, rn] with ω hcov ⟨j0, hj0⟩ hp hn N
  have h0 : dl3Good G n t (latticeShift (j0 • tangent n) ω) 0 :=
    (dl3_good_shift hcov 0 j0).2 (by simpa using hj0)
  constructor
  · obtain ⟨m, hm, hgood⟩ := (hp j0 h0).forall_exists_of_atTop (N - j0).toNat
    refine ⟨j0 + m, by omega, ?_⟩
    have : j0 • tangent n + m • tangent n = ((j0 + (m : ℤ)) • tangent n) := by
      rw [add_smul, natCast_zsmul]
    rw [this, dl3_good_shift hcov] at hgood
    simpa using hgood
  · obtain ⟨m, hm, hgood⟩ := (hn j0 h0).forall_exists_of_atTop (N + j0).toNat
    refine ⟨j0 - m, by omega, ?_⟩
    have : j0 • tangent n + m • (-tangent n) = ((j0 - (m : ℤ)) • tangent n) := by
      rw [sub_smul, natCast_zsmul, smul_neg, sub_eq_add_neg]
    rw [this, dl3_good_shift hcov] at hgood
    simpa using hgood

/-- **Good boundary indices are unbounded in both directions.** -/
theorem ae_good_indices_unbounded_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ N : ℕ,
      (∃ j : ℤ, (N : ℤ) ≤ j ∧ ∀ k, G ω (bdrySite n t j) k ∈ fwdHalfPlane n t) ∧
      ∃ j : ℤ, j ≤ -(N : ℤ) ∧ ∀ k, G ω (bdrySite n t j) k ∈ fwdHalfPlane n t :=
  dl3_ae_good_unbounded P hP hG.1.1 hG.1.2.2.1 (dl3_ae_exists_good P hP hG hμ hn hpos t)

end AhlbergHoffman.A2.PartD
