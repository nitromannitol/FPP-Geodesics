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
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceIndex
public import AhlbergHoffman.A2.Faces.Obligations.Colors.TieNull
public import AhlbergHoffman.A2.Faces.Obligations.Area.AreaAsCountAux

/-!
# The three-colour area is the integrated bond count
Part II, Section 5.1 and (5.3) (eq:face-index integrated over the offsets; the null offsets of eq:face-area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The three-colour area is the integrated bond count** (Part II, Section 5.1 and (5.3)). On a
metric configuration, for three represented ends in counterclockwise order and `t₀` below `φ_a - φ_d` at the
corners of the face, the area of offsets giving three strict colours is finite and equals the integral over
`{t ≥ t₀}` of the signed number of `0 → 1` transitions along the four bonds of the face. -/
theorem faceArea_toReal_eq_integral_transitions (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hccw : EndsCCW (H 0 0) (H 1 0) (H 2 0)) (z : ℤ × ℤ) (t₀ : ℝ)
    (ht₀ : ∀ w ∈ unitFace z, t₀ ≤ B 0 0 w - B 2 0 w)
    (I : ℤ × ℤ → ℤ × ℤ → ℝ × ℝ → ℝ)
    (hI : ∀ x y p, I x y p =
      Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 0 x ∧
        IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 1 y} (fun _ => (1 : ℝ)) p -
      Set.indicator {q : ℝ × ℝ | IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 1 x ∧
        IsStrictColor (offsetScores (B 0 0) (B 1 0) (B 2 0) q.1 q.2) 0 y} (fun _ => (1 : ℝ)) p) :
    faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace z) ≠ ⊤ ∧
      (faceArea (B 0 0) (B 1 0) (B 2 0) (unitFace z)).toReal =
        ∫ p in {p : ℝ × ℝ | t₀ ≤ p.2},
          (((unitFace z).zip ((unitFace z).rotate 1)).map fun q => I q.1 q.2 p).sum := by
  classical
  have hmeas := areaCount_measurableSet_hasThreeStrictColors (B 0 0) (B 1 0) (B 2 0) (unitFace z)
  have hsub := areaCount_subset_halfPlane (B 0 0) (B 1 0) (B 2 0) (unitFace z) t₀
    (fun w hw => ht₀ w hw)
  have hlt := areaCount_volume_lt_top (B 0 0) (B 1 0) (B 2 0) (unitFace z)
  have hnull := volume_offsetTies_eq_zero (B 0 0) (B 1 0) (B 2 0) (unitFace z)
  have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      (((unitFace z).zip ((unitFace z).rotate 1)).map fun q => I q.1 q.2 p).sum =
        Set.indicator {p : ℝ × ℝ | HasThreeStrictColors
          (offsetScores (B 0 0) (B 1 0) (B 2 0) p.1 p.2) (unitFace z)} (fun _ => (1 : ℝ)) p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with p hp
    push Not at hp
    set S := offsetScores (B 0 0) (B 1 0) (B 2 0) p.1 p.2 with hSdef
    let col : ℤ × ℤ → Fin 3 := fun w => if h : ∃ i, IsStrictColor S i w then h.choose else 0
    have hcol : ∀ w ∈ unitFace z, IsStrictColor S (col w) w := fun w hw => by
      have h := hp w hw
      simp only [col, h, ↓reduceDIte]
      exact h.choose_spec
    rw [areaCount_bondSum_eq_signedTransitions (B 0 0) (B 1 0) (B 2 0) p (unitFace z) col hcol I hI]
    have hS : ∀ i w, S i w = B i 0 w + ![(0 : ℝ), -p.1, p.2] i := by
      intro i w
      fin_cases i
      · simp [hSdef, offsetScores]
      · simp [hSdef, offsetScores, sub_eq_add_neg]
      · simp [hSdef, offsetScores]
    obtain ⟨h1, h0⟩ := signedTransitions_unitFace_eq ω hω H B hH hB hccw S _ hS col z hcol
    by_cases h3 : HasThreeStrictColors S (unitFace z)
    · rw [h1 h3, Set.indicator_of_mem (show p ∈ _ from h3)]
      norm_num
    · rw [h0 h3, Set.indicator_of_notMem (show p ∉ _ from h3)]
      norm_num
  refine ⟨hlt.ne, ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae hae), setIntegral_indicator hmeas,
    Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rfl

end AhlbergHoffman.A2.Faces
