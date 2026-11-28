/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.CoareaAreaAux

/-!
# The bond transition area
Part II, Section 5.1 and (5.3) (eq:face-area: crossing count, cutoff, integration in t, then in s).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The bond transition area** (Part II, Section 5.1 and (5.3)). Let `I(s, t)` be the number of `0 → 1`
transitions minus the number of `1 → 0` transitions of the strict winning colour along the bond `xy` at the
offset `(s, t)`. For `t₀` below `φ_a - φ_d` at both ends, the integral of `I` over the half plane `t ≥ t₀` is the
integral over `s` between `φ_b - φ_a` at `x` and at `y` of the height `min` (lower of the two bounds on `t`) `- t₀`. -/
theorem integral_bondTransition_eq (φa φb φd : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) (t₀ : ℝ)
    (hx : t₀ ≤ φa x - φd x) (hy : t₀ ≤ φa y - φd y) (I : ℝ × ℝ → ℝ)
    (hI : ∀ p, I p =
      Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd q.1 q.2) 0 x ∧
        IsStrictColor (offsetScores φa φb φd q.1 q.2) 1 y} (fun _ => (1 : ℝ)) p -
      Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores φa φb φd q.1 q.2) 1 x ∧
        IsStrictColor (offsetScores φa φb φd q.1 q.2) 0 y} (fun _ => (1 : ℝ)) p) :
    IntegrableOn I {p : ℝ × ℝ | t₀ ≤ p.2} ∧
      ∫ p in {p : ℝ × ℝ | t₀ ≤ p.2}, I p =
        ∫ s in (φb x - φa x)..(φb y - φa y),
          ((if φb x - φa x ≤ φb y - φa y then min (φa x - φd x) (φb y - φd y - s)
            else min (φb x - φd x - s) (φa y - φd y)) - t₀) := by
  classical
  rcases le_or_gt (φb x - φa x) (φb y - φa y) with hle | hlt
  · have hI' : I = indicator {p : ℝ × ℝ | p.1 ∈ Ioo (φb x - φa x) (φb y - φa y) ∧
        p.2 < (fun s : ℝ => min (φa x - φd x) (φb y - φd y - s)) p.1} (fun _ => (1 : ℝ)) := by
      funext ⟨s, t⟩
      rw [hI]
      simp only [indicator_apply, mem_ofPred_eq, coareaArea_isStrictColor_zero_iff,
        coareaArea_isStrictColor_one_iff, mem_Ioo, lt_min_iff]
      have hB : ¬ ((s < φb x - φa x ∧ t < φb x - φd x - s) ∧ (φb y - φa y < s ∧ t < φa y - φd y)) := by
        rintro ⟨⟨h2, -⟩, ⟨h3, -⟩⟩
        linarith
      have hPQ : ((φb x - φa x < s ∧ t < φa x - φd x) ∧ (s < φb y - φa y ∧ t < φb y - φd y - s)) ↔
          ((φb x - φa x < s ∧ s < φb y - φa y) ∧ t < φa x - φd x ∧ t < φb y - φd y - s) := by
        tauto
      simp only [hB, hPQ, ite_false, sub_zero]
    have key := coareaArea_indicator_region (φb x - φa x) (φb y - φa y) t₀ hle
      (fun s : ℝ => min (φa x - φd x) (φb y - φd y - s)) (by fun_prop) (by
        intro s hs
        refine le_min hx ?_
        linarith [hs.2, hy])
    rw [hI']
    refine ⟨key.1, ?_⟩
    rw [key.2]
    simp only [hle, ite_true]
  · have hI' : I = fun p => -indicator {p : ℝ × ℝ | p.1 ∈ Ioo (φb y - φa y) (φb x - φa x) ∧
        p.2 < (fun s : ℝ => min (φb x - φd x - s) (φa y - φd y)) p.1} (fun _ => (1 : ℝ)) p := by
      funext ⟨s, t⟩
      rw [hI]
      simp only [indicator_apply, mem_ofPred_eq, coareaArea_isStrictColor_zero_iff,
        coareaArea_isStrictColor_one_iff, mem_Ioo, lt_min_iff]
      have hA : ¬ ((φb x - φa x < s ∧ t < φa x - φd x) ∧ (s < φb y - φa y ∧ t < φb y - φd y - s)) := by
        rintro ⟨⟨h2, -⟩, ⟨h3, -⟩⟩
        linarith
      have hPQ : ((s < φb x - φa x ∧ t < φb x - φd x - s) ∧ (φb y - φa y < s ∧ t < φa y - φd y)) ↔
          ((φb y - φa y < s ∧ s < φb x - φa x) ∧ t < φb x - φd x - s ∧ t < φa y - φd y) := by
        tauto
      simp only [hA, hPQ, ite_false, zero_sub]
    have key := coareaArea_indicator_region (φb y - φa y) (φb x - φa x) t₀ hlt.le
      (fun s : ℝ => min (φb x - φd x - s) (φa y - φd y)) (by fun_prop) (by
        intro s hs
        refine le_min ?_ hy
        linarith [hs.2, hx])
    rw [hI']
    refine ⟨key.1.neg, ?_⟩
    rw [integral_neg, key.2, intervalIntegral.integral_symm (φb y - φa y) (φb x - φa x)]
    simp only [not_le.mpr hlt, ite_false]

end AhlbergHoffman.A2.Faces
