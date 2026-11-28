/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CutIndependence
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessCopies
import Mathlib.Tactic

/-! # The kept set of the local tunnel reward

The reward kernel keeps the spatial coordinates of the test cells and the wall phase keys of radius
`testRadius` (`rewardSet`). A spatial kernel of a function reading the coordinates in `M` reads only
the kept coordinates in `M` (`spatialKernel_dependsOn_inter`). The local `U` of an endpoint cell reads
its neighbourhood, whose phase keys are among those of the test (`keys_subset`), so the charge reads only
the reward's kept set (`charge_dependsOn`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A spatial kernel of a function reading the coordinates in `M` reads only the kept ones. -/
theorem spatialKernel_dependsOn_inter (I : Run P p S) (Q : Measure I.Ω) (K M : Set I.Coord)
    {f : I.Ω → ℝ≥0∞} (hf : DependsOn I f M) : DependsOn I (spatialKernel Q K f) (K ∩ M) := by
  intro x y hxy
  unfold spatialKernel
  congr 1
  funext w
  apply hf
  intro i hi
  simp only [merge]
  split_ifs with hK
  · exact hxy i ⟨hK, hi⟩
  · rfl

/-- Phase keys of radius `R` around `c` are among those of radius `R'` around `c'` when the column
intervals nest. -/
theorem keys_subset (I : Run P p S) (o : Fin 2) {R R' : ℕ} {c c' : ℤ × ℤ}
    (h : |c.1 - c'.1| + R ≤ R') :
    phaseCoord I '' range (RealizedAccess.keys I o R c) ⊆
      phaseCoord I '' range (RealizedAccess.keys I o R' c') := by
  rintro q ⟨k, ⟨i, rfl⟩, rfl⟩
  have hi := i.isLt
  have habs := abs_le.mp (show |c.1 - c'.1| ≤ |c.1 - c'.1| from le_rfl)
  refine ⟨RealizedAccess.keys I o R' c' ⟨(c.1 + (i : ℕ) - R - c'.1 + R').toNat, by
    have := abs_le.mp (show |c.1 - c'.1| ≤ (R' : ℤ) - R by omega)
    omega⟩, ⟨_, rfl⟩, ?_⟩
  have hidx : c'.1 + (((c.1 + (i : ℕ) - R - c'.1 + R').toNat : ℕ) : ℤ) - R' =
      c.1 + (i : ℕ) - R := by
    have := abs_le.mp (show |c.1 - c'.1| ≤ (R' : ℤ) - R by omega)
    omega
  simp only [RealizedAccess.keys, hidx]

/-- The kept set of the reward kernel: the spatial coordinates of the test cells and the wall phase
keys of radius `testRadius`. -/
def rewardSet (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (t : Fin D.τ) :
    Set I.Coord :=
  (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t) z ∩ spatialSet I) ∪
    phaseCoord I '' range (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H) (siteVec z))

theorem envelopeRadius_add_le_testRadius (D : AccessDesign) (I : Run P p S) (t : Fin D.τ) :
    (D.type t).inCell.1.natAbs + RealizedAccess.envelopeRadius D I.plan.H ≤
        RealizedAccess.testRadius D I.plan.H ∧
      (D.type t).outCell.1.natAbs + RealizedAccess.envelopeRadius D I.plan.H ≤
        RealizedAccess.testRadius D I.plan.H := by
  have hs := Finset.le_sup (f := fun t : Fin D.τ =>
      (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  unfold RealizedAccess.testRadius
  constructor <;> omega

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The kernel of the local `U` of an endpoint cell over the test cells and the phases reads only the
reward's kept set. -/
theorem endpointKernel_dependsOn (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site)
    (t : Fin D.τ) {c : ℤ × ℤ} (hc : c.1 - (siteVec z).1 = (D.type t).inCell.1 ∨
      c.1 - (siteVec z).1 = (D.type t).outCell.1) :
    DependsOn I (spatialKernel (I.Q F)
        (RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t) z ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ D I o c)) (rewardSet D I o z t) := by
  refine dependsOn_mono I (spatialKernel_dependsOn_inter I _ _ _
    (spatialKernel_dependsOn I (I.Q F) _ _)) ?_
  rintro q ⟨hK, hN⟩
  rcases hN with ⟨-, hsp⟩ | hph
  · rcases hK with hK | ⟨w, y, rfl⟩
    · exact Or.inl ⟨hK, hsp⟩
    · exact absurd rfl (hsp (w, y))
  · right
    refine keys_subset I o ?_ hph
    obtain ⟨h1, h2⟩ := envelopeRadius_add_le_testRadius D I t
    rcases hc with hc | hc
    · rw [hc]
      have : |(D.type t).inCell.1| = ((D.type t).inCell.1.natAbs : ℤ) := Int.abs_eq_natAbs _
      omega
    · rw [hc]
      have : |(D.type t).outCell.1| = ((D.type t).outCell.1.natAbs : ℤ) := Int.abs_eq_natAbs _
      omega

/-- **The charge reads only the reward's kept set.** -/
theorem charge_dependsOn (D : AccessDesign) (I : Run P p S) (o : Fin 2) (z : Site) (t : Fin D.τ) :
    DependsOn I (RealizedAccess.charge hPF hp hMoment hμ D I o (D.type t) z)
      (rewardSet D I o z t) := by
  intro x y hxy
  have h1 := endpointKernel_dependsOn hPF hp hMoment hμ D I o z t
    (c := (D.type t).inCell + siteVec z) (Or.inl (by simp)) x y hxy
  have h2 := endpointKernel_dependsOn hPF hp hMoment hμ D I o z t
    (c := (D.type t).outCell + siteVec z) (Or.inr (by simp)) x y hxy
  unfold RealizedAccess.charge
  rw [h1, h2]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
