/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassVariationAuxFinite

/-!
# Equation `eq:class-variation`
Part II, Section 5.2 (eq:class-variation), proof Part IV, (5.1); lem:variation, Part II, (4.1) and Lemma 4.1.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Equation `eq:class-variation`** (Part IV, (5.1)). On a metric configuration, for
countably many represented ends with Busemann functions asymptotically linear to some forms, the sum over the classes
of ends with a common asymptote (counted at their first member) of the cyclic variations `V_C(x, y)` of the Busemann
values is at most `8 T(x, y)`. -/
theorem tsum_cyclicVariation_slopeClass_le (μ : PlaneNorm) (ω : Config) (hω : IsMetricConfig ω)
    (H : ℕ → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hlin : ∀ i, ∃ r ∈ extremeSlopes μ, BusemannLinearTo ω (H i 0) r) (x y : ℤ × ℤ) :
    ∑' i : ℕ, Set.indicator {i : ℕ | ∀ m < i, ¬ ∃ r : Plane →L[ℝ] ℝ,
        BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H m 0) r}
      (fun i => cyclicVariation (fun l : {l : ℕ // ∃ r : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω (H i 0) r ∧ BusemannLinearTo ω (H l 0) r} => H l.1) (fun l => B l.1) x y) i ≤
      8 * ENNReal.ofReal (passageTime ω x y : ℝ) := by
  classical
  choose r hr hrl using hlin
  let C (i : ℕ) := {l : ℕ // ∃ s : Plane →L[ℝ] ℝ,
    BusemannLinearTo ω (H i 0) s ∧ BusemannLinearTo ω (H l 0) s}
  let P (i : ℕ) := ∀ m < i, ¬ ∃ s : Plane →L[ℝ] ℝ,
    BusemannLinearTo ω (H i 0) s ∧ BusemannLinearTo ω (H m 0) s
  have hc (i : ℕ) (l : C i) : BusemannLinearTo ω (H l.val 0) (r i) := by
    obtain ⟨s, hi, hl⟩ := l.property
    have he : s = r i := PartA.slope_eq_of_busemannLinearTo_coalesce hi (hrl i)
      ⟨0, 0, fun _ => rfl⟩
    exact he ▸ hl
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let t : Finset ℕ := s.filter P
  have hfirst (i : t) : P i.val := (Finset.mem_filter.mp i.property).2
  have hinj : Function.Injective (fun i : t => r i.val) := by
    intro i j he
    change r i.val = r j.val at he
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hfirst j i.val hij ⟨r i.val, he.symm ▸ hrl j.val, hrl i.val⟩
    · exact hfirst i j.val hji ⟨r j.val, he ▸ hrl i.val, hrl j.val⟩
  have : ∀ i : t, Nonempty (C i.val) := fun i =>
    ⟨⟨i.val, r i.val, hrl i.val, hrl i.val⟩⟩
  have hs := classVariation_sum_variations_le (α := fun i : t => C i.val) hω
    (fun _ l => H l.val) (fun _ l => B l.val) (fun i => r i.val)
    (fun _ l => hH l.val) (fun _ l => hB l.val) (fun i => hr i.val)
    (fun i l => hc i.val l) hinj x y
  calc
    ∑ i ∈ s, Set.indicator {i : ℕ | P i}
        (fun i => cyclicVariation (fun l : C i => H l.val) (fun l => B l.val) x y) i =
        ∑ i ∈ t, cyclicVariation (fun l : C i => H l.val) (fun l => B l.val) x y := by
      simp only [t, Finset.sum_filter, Set.indicator_apply, Set.mem_ofPred_eq]
    _ = ∑ i : t, cyclicVariation (fun l : C i.val => H l.val) (fun l => B l.val) x y :=
      (Finset.sum_attach t _).symm
    _ ≤ 8 * ENNReal.ofReal (passageTime ω x y : ℝ) := hs

end AhlbergHoffman.A2.EndBoundary
