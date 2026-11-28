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
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Positive.JoinedLineAux

/-!
# The joined line
Part II, Section 5.3 (prop:positive-area#proper-line, #line-d-vertices-finite: the two rays joined by xy make a proper simple line; the d-tail meets it only finitely often); Part IV, Section 4.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The joined line** (Part II, Section 5.3). Let `a, b, d` be represented ends with Busemann
functions, `xy` an edge that is a tight step for the Busemann function of `b`, whose first step differs from that of the `a`-ray from `x`, and suppose the
`a`-ray from `x` and the `b`-ray from `y` are disjoint. Then `x` followed by the `b`-ray from `y` is a geodesic ray
from `x`, it meets the `a`-ray from `x` only at `x`, they are different rays splitting at the root, and the `d`-ray
from the origin meets the line they form only finitely often. -/
theorem joinedLine_rays (ω : Config) (hω : IsMetricConfig ω)
    (H : Fin 3 → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (h12 : ¬ Coalesce (H 1 0) (H 2 0)) (h02 : ¬ Coalesce (H 0 0) (H 2 0)) (x y : ℤ × ℤ)
    (hxy : IsTightSuccessor ω (B 1) x y) (hy : H 0 x 1 ≠ y)
    (_hdisj : Disjoint (range (H 0 x)) (range (H 1 y))) :
    (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) ∈ rays ω x ∧
      H 0 x ≠ (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) ∧
      Planar.splitIndex (H 0 x) (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) = 0 ∧
      (range (H 2 0) ∩ range (Planar.lineOfRays (H 0 x)
        (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)))).Finite := by
  classical
  have hy0 : H 1 y 0 = y := (hH 1).apply_zero y
  have hBy : IsBusemann ω (H 1 y) (B 1) :=
    joinedLineAux_isBusemann_of_coalesce (hB 1) ((hH 1).coalesce 0 y)
  have hRp : (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) ∈ rays ω x :=
    joinedLineAux_cat_mem_rays hBy ((hH 1).mem_rays y) hxy
  have hne : H 0 x ≠ (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) := by
    intro h
    exact hy (by simpa [hy0] using congrFun h 1)
  have hsplit : Planar.splitIndex (H 0 x)
      (fun k : ℕ => if k = 0 then x else H 1 y (k - 1)) = 0 := by
    refine Planar.splitIndex_eq (fun k hk => ?_) (by simpa [hy0] using hy)
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [(hH 0).apply_zero x]
  refine ⟨hRp, hne, hsplit, ?_⟩
  have hd : H 2 0 ∈ rays ω (H 2 0 0) := by
    rw [(hH 2).apply_zero 0]; exact (hH 2).mem_rays 0
  refine joinedLineAux_finite_inter hω ((hH 0).mem_rays x) ((hH 1).mem_rays y) hd ?_ ?_
  · intro hc
    exact h02 (joinedLineAux_coalesce_trans ((hH 0).coalesce 0 x) (joinedLineAux_coalesce_symm hc))
  · intro hc
    exact h12 (joinedLineAux_coalesce_trans ((hH 1).coalesce 0 y) (joinedLineAux_coalesce_symm hc))

end AhlbergHoffman.A2.Faces
