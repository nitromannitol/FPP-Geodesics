/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CocycleOrbit
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Infra.Planar.Pocket
public import AhlbergHoffman.A2.Core.Metric

/-!
# Proper pocket lines

The two ray families stay on opposite sides of the
regular level. Joining the disjoint simple rays across the crossed edge gives
a lattice line, whose injectivity implies properness.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace OneCornerPocketAux

theorem pocketLine_eq_shifted_line {C : Canon} {r₁ r₂ : Slope} (ξ : State) (m : ℤ)
    (hd : Disjoint (Set.range (rightRay C r₁ r₂ ξ m)) (Set.range (leftRay C r₁ r₂ ξ m))) :
    pocketLine C r₁ r₂ ξ m = fun k =>
      PartE.pocketLineOfRays (rightRay C r₁ r₂ ξ m) (leftRay C r₁ r₂ ξ m) (k + 1) := by
  have hne : rightRay C r₁ r₂ ξ m 1 ≠ leftRay C r₁ r₂ ξ m 0 :=
    fun h => Set.disjoint_left.mp hd ⟨1, rfl⟩ ⟨0, h.symm⟩
  funext k
  rw [PartE.pocketLineOfRays_comp_succ_of_ne hne k]
  rfl

end OneCornerPocketAux

theorem Route.F122 (hF102 : Stmt.F102) : Stmt.F122 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF102 P hP hC hr₁ hr₂, (hC r₁ hr₁).1.1.2.1,
    (hC r₂ hr₂).1.1.2.1, ae_isMetricConfig P hP] with ω hphase hg₁ hg₂ hmetric
  intro ξ hω hξ
  subst ω
  have hc (n : ℤ) := OneCornerCrossingAux.at_structure hξ n
  have hhigh (n : ℤ) : ξ.s < level C r₁ r₂ ξ.ω (xMinus (level C r₁ r₂) ξ n) := by
    have h := (hc n).1.2.1
    simpa only [xMinus, xPlus, (hc n).2.1, (hc n).2.2] using h
  have hlow (n : ℤ) : level C r₁ r₂ ξ.ω (xPlus (level C r₁ r₂) ξ n) < ξ.s := by
    have h := (hc n).1.2.2
    simpa only [xMinus, xPlus, (hc n).2.1, (hc n).2.2] using h
  have hd (m n : ℤ) : Disjoint (Set.range (leftRay C r₁ r₂ ξ m))
      (Set.range (rightRay C r₁ r₂ ξ n)) := by
    rw [Set.disjoint_left]
    rintro z ⟨i, rfl⟩ ⟨j, hj⟩
    have hh := (hphase (xMinus (level C r₁ r₂) ξ m)).2.2.1 ξ.s (hhigh m) i
    have hl := (hphase (xPlus (level C r₁ r₂) ξ n)).2.2.2 ξ.s (hlow n) j
    change rightRay C r₁ r₂ ξ n j = leftRay C r₁ r₂ ξ m i at hj
    change level C r₁ r₂ ξ.ω (rightRay C r₁ r₂ ξ n j) < ξ.s at hl
    rw [hj] at hl
    exact (not_lt_of_ge hh.le) hl
  refine ⟨hd, ?_, ?_⟩
  · intro m n hco
    obtain ⟨i, j, hij⟩ := hco
    have he : leftRay C r₁ r₂ ξ m i = rightRay C r₁ r₂ ξ n j := by
      simpa only [add_zero] using hij 0
    exact Set.disjoint_left.mp (hd m n) ⟨i, rfl⟩ ⟨j, he.symm⟩
  · intro m
    have hgp := Glue.isRay_planar hmetric.1 (hg₁ (xPlus (level C r₁ r₂) ξ m)).2
    have hgm := Glue.isRay_planar hmetric.1 (hg₂ (xMinus (level C r₁ r₂) ξ m)).2
    have hadj : Planar.squareLattice.Adj (rightRay C r₁ r₂ ξ m 0)
        (leftRay C r₁ r₂ ξ m 0) := by
      change Planar.squareLattice.Adj (C.G r₁ ξ.ω _ 0) (C.G r₂ ξ.ω _ 0)
      rw [(hg₁ _).1, (hg₂ _).1]
      exact (Separation.adj_corner _ _).symm
    have hline := (PartE.pocketLineOfRays_facts hgp hgm hadj (hd m m).symm).1
    have hl : Planar.IsLine Planar.squareLattice (pocketLine C r₁ r₂ ξ m) := by
      rw [OneCornerPocketAux.pocketLine_eq_shifted_line ξ m (hd m m).symm]
      exact ⟨fun n => hline.adj (n + 1), fun a b h => by
        have := hline.injective h
        omega⟩
    refine ⟨hl, ?_⟩
    have ht : Tendsto (pocketLine C r₁ r₂ ξ m) (cocompact ℤ) cofinite := by
      rw [cocompact_eq_cofinite]
      exact hl.injective.tendsto_cofinite
    exact Shape.tendsto_norm_toPlane_cofinite.comp ht

end AhlbergHoffman.A2.PartF
