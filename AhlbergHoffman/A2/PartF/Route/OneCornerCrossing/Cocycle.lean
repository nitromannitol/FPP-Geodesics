/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Canonical cocycles and monotonicity

The defining Busemann limits give
additivity, domination, calibration and covariance; their difference is monotone
along the two calibrated ray families.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F101 : Stmt.F101 := by
  intro P _ hP C hC r hr
  have hB := (hC r hr).2
  have hG := (hC r hr).1.1
  have hshift : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ x : Vertex,
      IsBusemann (latticeShift z ω) (C.G r (latticeShift z ω) x)
        (C.B r (latticeShift z ω)) :=
    ae_all_iff.mpr fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae hB
  filter_upwards [hB, hG.2.1, hG.2.2.1, hshift] with ω hb hg hcov hs
  refine ⟨R418.isBusemann_add (hb 0), R418.isBusemann_abs_le (hb 0), ?_, ?_⟩
  · intro x k
    exact R418.isBusemann_calibration (hb x) (hg x).2 (Nat.le_succ k)
  · intro z x y
    apply tendsto_nhds_unique (hs z 0 x y)
    have h := hb z (x + z) (y + z)
    convert h using 1
    funext k
    simp only [hcov, zero_add, passageTime_latticeShift, sub_add_cancel]

theorem Route.F102 (hF101 : Stmt.F101) : Stmt.F102 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF101 P hP hC hr₁, hF101 P hP hC hr₂,
    (hC r₁ hr₁).1.1.2.1, (hC r₂ hr₂).1.1.2.1] with ω h₁ h₂ hg₁ hg₂ x
  have hinc : ∀ k : ℕ, level C r₁ r₂ ω (C.G r₂ ω x k) ≤
      level C r₁ r₂ ω (C.G r₂ ω x (k + 1)) := by
    intro k
    have ha := h₁.1 0 (C.G r₂ ω x k) (C.G r₂ ω x (k + 1))
    have hb := h₂.1 0 (C.G r₂ ω x k) (C.G r₂ ω x (k + 1))
    have hc := (abs_le.mp (h₁.2.1 (C.G r₂ ω x k) (C.G r₂ ω x (k + 1)))).2
    have hd := h₂.2.2.1 x k
    unfold level
    linarith only [ha, hb, hc, hd]
  have hdec : ∀ k : ℕ, level C r₁ r₂ ω (C.G r₁ ω x (k + 1)) ≤
      level C r₁ r₂ ω (C.G r₁ ω x k) := by
    intro k
    have ha := h₁.1 0 (C.G r₁ ω x k) (C.G r₁ ω x (k + 1))
    have hb := h₂.1 0 (C.G r₁ ω x k) (C.G r₁ ω x (k + 1))
    have hc := (abs_le.mp (h₂.2.1 (C.G r₁ ω x k) (C.G r₁ ω x (k + 1)))).2
    have hd := h₁.2.2.1 x k
    unfold level
    linarith only [ha, hb, hc, hd]
  refine ⟨hinc, hdec, ?_, ?_⟩
  · intro s hs k
    induction k with
    | zero => simpa only [(hg₂ x).1] using hs
    | succ k ih => exact ih.trans_le (hinc k)
  · intro s hs k
    induction k with
    | zero => simpa only [(hg₁ x).1] using hs
    | succ k ih => exact (hdec k).trans_lt ih

end AhlbergHoffman.A2.PartF
