/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.PocketSides
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityParallel

/-!
# Sides at every orbit cell

The reversed crossing sequence is a level line of the
high phase. The planar cell-side lemma and disjointness of the two sides
then give the assertion for every corner, including corners on the line.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem reversed_crossing_isLevelLine {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ)
    (hinj : ∀ m n : ℤ, (xMinus A ξ m, xPlus A ξ m) =
      (xMinus A ξ n, xPlus A ξ n) → m = n) :
    PartE.IsLevelLine (fun n => (crossAt A ξ (-n)).q) (fun n => (crossAt A ξ (-n)).i)
      {v | ξ.s < A ξ.ω v} where
  step := OneCornerCrossingAux.velocity_reversed_step hξ
  high k := (OneCornerCrossingAux.velocity_crossing_phase hξ (-k)).1
  low k := not_lt.mpr (OneCornerCrossingAux.velocity_crossing_phase hξ (-k)).2.le
  injective := by
    intro j k h
    have he := hinj (-j) (-k) h
    omega

end OneCornerPocketAux

theorem Route.F123 (hF102 : Stmt.F102) (hF103 : Stmt.F103) (hF122 : Stmt.F122) :
    Stmt.F123 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF102 P hP hC hr₁ hr₂, hF103 P hP hC hr₁ hr₂,
    hF122 P hP hC hr₁ hr₂, ae_isMetricConfig P hP,
    (hC r₁ hr₁).1.1.2.1, (hC r₂ hr₂).1.1.2.1] with ω hphase hinj hline hmet hg₁ hg₂
  intro ξ hω hξ m n k
  subst ω
  have hL := OneCornerPocketAux.reversed_crossing_isLevelLine hξ (hinj ξ rfl hξ).2
  have hgp := Glue.isRay_planar hmet.1 (hg₁ (xPlus (level C r₁ r₂) ξ m)).2
  have hgm := Glue.isRay_planar hmet.1 (hg₂ (xMinus (level C r₁ r₂) ξ m)).2
  have hp0 : rightRay C r₁ r₂ ξ m 0 = xPlus (level C r₁ r₂) ξ m := (hg₁ _).1
  have hm0 : leftRay C r₁ r₂ ξ m 0 = xMinus (level C r₁ r₂) ξ m := (hg₂ _).1
  have hd := ((hline ξ rfl hξ).1 m m).symm
  have hadj : Planar.squareLattice.Adj (rightRay C r₁ r₂ ξ m 0) (leftRay C r₁ r₂ ξ m 0) := by
    rw [hp0, hm0]
    exact (Separation.adj_corner _ _).symm
  have hph := OneCornerCrossingAux.velocity_crossing_phase hξ m
  have hhigh := (hphase (xMinus (level C r₁ r₂) ξ m)).2.2.1 ξ.s hph.1
  have hlow := (hphase (xPlus (level C r₁ r₂) ξ m)).2.2.2 ξ.s hph.2
  rw [OneCornerPocketAux.pocketLine_eq_shifted_line ξ m hd,
    PartE.isLeftOf_comp_add_iff, PartE.isRightOf_comp_add_iff]
  have hnot := PartE.not_isLeftOf_and_isRightOf_pocketLineOfRays hgp hgm hadj hd
  have hs (hz : corner (crossAt (level C r₁ r₂) ξ n).q k ∉ Set.range
      (PartE.pocketLineOfRays (rightRay C r₁ r₂ ξ m) (leftRay C r₁ r₂ ξ m))) :
      (m ≤ n → Planar.IsRightOf
        (PartE.pocketLineOfRays (rightRay C r₁ r₂ ξ m) (leftRay C r₁ r₂ ξ m))
        (corner (crossAt (level C r₁ r₂) ξ n).q k)) ∧
      (n < m → Planar.IsLeftOf
        (PartE.pocketLineOfRays (rightRay C r₁ r₂ ξ m) (leftRay C r₁ r₂ ξ m))
        (corner (crossAt (level C r₁ r₂) ξ n).q k)) := by
    have h := PartE.pocketLineOfRays_sides hL (m := -m) (k := -n) hgp hgm
      (by simpa only [Separation.dualEdge, neg_neg, rightRay, xPlus] using hp0)
      (by simpa only [Separation.dualEdge, neg_neg, leftRay, xMinus] using hm0)
      (fun j hj => (not_lt_of_ge (le_of_lt hj)) (hlow j)) hhigh
      (z := corner (crossAt (level C r₁ r₂) ξ n).q k)
      (by simpa only [neg_neg] using (show corner (crossAt (level C r₁ r₂) ξ n).q k ∈
        Set.range (corner (crossAt (level C r₁ r₂) ξ n).q) from ⟨k, rfl⟩))
      hz
    exact ⟨fun hmn => h.1 (by omega), fun hnm => h.2 (by omega)⟩
  exact ⟨fun hmn hl => hnot _ ⟨hl, (hs hl.notMem_range).1 hmn⟩,
    fun hnm hr => hnot _ ⟨(hs hr.notMem_range).2 hnm, hr⟩⟩

end AhlbergHoffman.A2.PartF
