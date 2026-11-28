/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Core.Crossing
import AhlbergHoffman.Ordinary.Obligations.Differentiability.Exposure
import AhlbergHoffman.Ordinary.Obligations.Differentiability.FirstLevelAuxGeometry

/-!
# The first-level estimate (5.1)

Source: Part I, Section 5, (5.1) (stop at a maximum of F; first level with a witness; concatenation with the continuation).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The first-level estimate (5.1)** (Part I, Section 5). Let `F = linZ m₀ a b`, and suppose that from every site `v` and
every column `J ∈ [x(v) + h*, x(v) + 2h*]` a continuation (a path to column `J`, within `2h* + C w` longitudinally and `C w`
transversally of `v`, with defect at most `C w`, using only bonds with an end strictly above the level `F(v)`) has
probability at least `p`. Then for every start set `S₀` and every `d`, `p` times the probability of a path from `S₀`
in `{|x| ≤ X, |r| ≤ Y}` of defect `< -d` is at most the probability of a path from `S₀` in the enlarged region
ending in a mesh column (`h* ∣ x`) of defect `< -d + C w`. -/
theorem mul_measure_defect_lt_le_measure_continuation (P : Measure Config) [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (m₀ a b : ℝ) (w hstar : ℕ)
    (hh : 1 ≤ hstar) (C X Y d : ℝ) (p : ℝ≥0∞) (S₀ : Set (ℤ × ℤ))
    (hcont : ∀ (v : ℤ × ℤ) (J : ℤ), v.1 + hstar ≤ J → J ≤ v.1 + 2 * hstar →
      p ≤ P ({ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = v ∧ (z l).1 = J ∧
        (∀ k < l, R413.linZ m₀ a b v < R413.linZ m₀ a b (z k) ∨
          R413.linZ m₀ a b v < R413.linZ m₀ a b (z (k + 1))) ∧
        (∀ k ≤ l, |(((z k).1 - v.1 : ℤ) : ℝ)| ≤ 2 * hstar + C * w ∧
          |R413.rc b (z k) - R413.rc b v| ≤ C * w) ∧
        R413.segCost ω z 0 l ≤ R413.linZ m₀ a b (z l) - R413.linZ m₀ a b v + C * w})) :
    p * P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S₀ ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X ∧ |R413.rc b (z k)| ≤ Y) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - d} ≤
      P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 ∈ S₀ ∧ (hstar : ℤ) ∣ (z l).1 ∧
        (∀ k ≤ l, |((z k).1 : ℝ)| ≤ X + 2 * hstar + C * w ∧ |R413.rc b (z k)| ≤ Y + C * w) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - (d - C * w)} := by
  classical
  have hfin := FirstLevelAux.finite_box b X Y
  have hmul := mul_le_mul' (le_refl p) (measure_mono (μ := P)
    (FirstLevelAux.subset_biUnion_witnessEv m₀ a b X Y d S₀ hfin.toFinset
      fun y h1 h2 => hfin.mem_toFinset.2 ⟨h1, h2⟩))
  refine hmul.trans ((mul_measure_iUnion_le_measure_iUnion_inter P hP (R413.linZ m₀ a b) hfin.toFinset
    (FirstLevelAux.witnessEv m₀ a b X Y d S₀)
    (fun v => FirstLevelAux.contEv m₀ a b w hstar C v ((hstar : ℤ) * (v.1 / hstar + 2))) p
    (fun v _ => FirstLevelAux.measurableSet_witnessEv m₀ a b X Y d S₀ v)
    (fun v _ => FirstLevelAux.measurableSet_contEv m₀ a b w hstar C v _)
    (fun v _ => hcont v _ (FirstLevelAux.mesh_column_bounds hh v.1).1
      (FirstLevelAux.mesh_column_bounds hh v.1).2)).trans (measure_mono ?_))
  exact Set.iUnion₂_subset fun v _ => FirstLevelAux.inter_subset_target m₀ a b X Y d S₀ w hstar C v

end AhlbergHoffman.Ordinary
