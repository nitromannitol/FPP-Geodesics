/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.EqualityAuxShift

/-!
# Fixed-slope uniqueness: iterating the boundary covariance of the reference cocycle
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_latticeShift_succ (n : Z2) (l : ℤ) (ω : Config) :
    latticeShift (fixedTau n) (latticeShift (l • fixedTau n) ω) =
      latticeShift ((l + 1) • fixedTau n) ω := by
  rw [latticeShift_latticeShift, add_smul, one_smul, add_comm]

theorem fixed_B_cov_zpow {P : Measure Config}
    (hmp : ∀ z : Z2, MeasurePreserving (latticeShift z) P P) (n a : Z2)
    (p : ℤ → fixedHalfPlane n a)
    {B : Config → fixedHalfPlane n a → fixedHalfPlane n a → ℝ}
    (hBcov : ∀ᵐ ω ∂P, ∀ i j : ℤ,
      B (latticeShift (fixedTau n) ω) (p i) (p j) = B ω (p (i + 1)) (p (j + 1))) :
    ∀ᵐ ω ∂P, ∀ (l x y : ℤ),
      B (latticeShift (l • fixedTau n) ω) (p x) (p y) = B ω (p (x + l)) (p (y + l)) := by
  have hall : ∀ᵐ ω ∂P, ∀ l : ℤ, ∀ i j : ℤ,
      B (latticeShift (fixedTau n) (latticeShift (l • fixedTau n) ω)) (p i) (p j) =
        B (latticeShift (l • fixedTau n) ω) (p (i + 1)) (p (j + 1)) := by
    rw [ae_all_iff]
    intro l
    exact (hmp (l • fixedTau n)).quasiMeasurePreserving.ae hBcov
  filter_upwards [hall] with ω hω
  have hsucc : ∀ l : ℤ, (∀ x y : ℤ, B (latticeShift (l • fixedTau n) ω) (p x) (p y) =
      B ω (p (x + l)) (p (y + l))) → ∀ x y : ℤ,
      B (latticeShift ((l + 1) • fixedTau n) ω) (p x) (p y) =
        B ω (p (x + (l + 1))) (p (y + (l + 1))) := by
    intro l ih x y
    rw [← fixed_latticeShift_succ, hω l x y, ih (x + 1) (y + 1),
      show x + 1 + l = x + (l + 1) by ring, show y + 1 + l = y + (l + 1) by ring]
  have hpred : ∀ l : ℤ, (∀ x y : ℤ, B (latticeShift (l • fixedTau n) ω) (p x) (p y) =
      B ω (p (x + l)) (p (y + l))) → ∀ x y : ℤ,
      B (latticeShift ((l - 1) • fixedTau n) ω) (p x) (p y) =
        B ω (p (x + (l - 1))) (p (y + (l - 1))) := by
    intro l ih x y
    have h1 := hω (l - 1) (x - 1) (y - 1)
    rw [fixed_latticeShift_succ, sub_add_cancel] at h1
    rw [ih (x - 1) (y - 1)] at h1
    simp only [sub_add_cancel] at h1
    rw [← h1, show x - 1 + l = x + (l - 1) by ring, show y - 1 + l = y + (l - 1) by ring]
  intro l
  induction l using Int.induction_on with
  | zero => intro x y; simp [latticeShift_zero]
  | succ i ih => exact hsucc _ ih
  | pred i ih => exact hpred _ ih

end AhlbergHoffman.A2.PartA
