/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Root independence of marked divergence

Coalescence identifies tails, and
additivity changes the excess by a constant when the root changes.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamCovarianceAux

/-- Additive differences diverge along every coalescing representative. -/
theorem divergesAlong_of_coalesce {g h : Ray} {B b : Cocycle}
    (hc : Coalesce g h) (hB : Additive B) (hb : Additive b) (x y : Vertex)
    (hd : divergesAlong h (fun w => B y w - b y w)) :
    divergesAlong g (fun w => B x w - b x w) := by
  rcases hc with ⟨i, j, hij⟩
  apply (tendsto_add_atTop_iff_nat i).mp
  have ht := (tendsto_add_atTop_iff_nat j).mpr hd
  have hs := tendsto_atTop_add_const_left atTop (B x y - b x y) ht
  convert hs using 1
  funext n
  rw [show g (n + i) = h (n + j) by simpa [Nat.add_comm] using hij n]
  linarith only [hB x y (h (n + j)), hb x y (h (n + j))]

end VarParamCovarianceAux

/-- The root-zero definition is equivalent to divergence at every root. -/
theorem Route.F727 (hF701 : Stmt.F701) (hF708 : Stmt.F708)
    (hF711 : Stmt.F711) : Stmt.F727 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint,
    hF708 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF711 P hP hμ hQ hC hJ hO Ms Xint D hD] with ω hcoal hnodes hadd
  intro ρ hρ u hu
  have hb := (hadd ρ hρ u ((hnodes ρ hρ).2.1 hu)).1
  have hp : Additive (O.Bp ρ ω) := R418.isBusemann_add ((hcoal ρ hρ).2.2 0).2.2.1
  have hm : Additive (O.Bm ρ ω) := R418.isBusemann_add ((hcoal ρ hρ).2.2 0).2.2.2
  constructor
  · constructor
    · intro hd x
      exact VarParamCovarianceAux.divergesAlong_of_coalesce ((hcoal ρ hρ).1 x 0)
        hp hb x 0 hd.2
    · intro hd
      exact ⟨hu, hd 0⟩
  · constructor
    · intro hd x
      exact VarParamCovarianceAux.divergesAlong_of_coalesce ((hcoal ρ hρ).2.1 x 0)
        hm hb x 0 hd.2
    · intro hd
      exact ⟨hu, hd 0⟩

end AhlbergHoffman.A2.PartF
