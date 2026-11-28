/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Monotonicity of the positive canonical excess

Pass to the limit in the four-end inequality.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace AnchoredExcessAux

theorem rayDefect_on_ray_eq_zero {ω : Config} {x : Vertex} {g : Ray}
    (hg : g ∈ rays ω x) (n : ℕ) : rayDefect ω g x (g n) hg = 0 := by
  have hl := PartE.le_rayBusemann (z := g n) hg n
  have hu := PartE.rayBusemann_le (z := g n) hg
  simp only [Shape.passageTime_self, NNReal.coe_zero, sub_zero] at hl
  exact sub_eq_zero.mpr (le_antisymm hl hu)

theorem canonExcessPlus_self {O : OneSided} {ω : Config} {x : Vertex} {ρ : Slope}
    (hg : O.Gp ρ ω x ∈ rays ω x) : canonExcessPlus O ω x ρ (O.Gp ρ ω x) hg = 0 := by
  rw [canonExcessPlus_eq_iSup_nat]
  simp only [rayDefect_on_ray_eq_zero hg, EReal.coe_zero, iSup_const]

end AnchoredExcessAux

theorem Route.F622 (hF620 : Stmt.F620) (hF621 : Stmt.F621) (hF618 : Stmt.F618) : Stmt.F622 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF620 P hP hμ hQ hC hJ hO, hF621 P hP hμ hQ hC hJ hO,
    hF618 P hP hμ hQ hC hJ hO] with ω hfour hdiv hlim
  intro ρ hρ hρJ x g g' hg hg' hle
  have hρD := smoothSlopes_subset μ (slopeSet P) Q hρ
  by_cases heq : g = g'
  · subst g'; exact le_rfl
  by_cases hself : g = O.Gp ρ ω x
  · subst g
    rw [AnchoredExcessAux.canonExcessPlus_self hg.1]
    exact (hlim ρ hρD hρJ x g' hg').1
  have h1 := (hlim ρ hρD hρJ x g hg).2.1
  have h2 := (hlim ρ hρD hρJ x g' hg').2.1
  have h3 := EReal.tendsto_coe_nhds_top_iff.mpr (hdiv ρ hρ hρJ x).1
  have hmin := h1.min h3
  rw [min_top_right] at hmin
  apply le_of_tendsto_of_tendsto hmin h2
  exact Eventually.of_forall fun n => by
    have hi := hfour ρ hρD hρJ x g g' hg hg' hle heq hself (O.Gp ρ ω x n) ⟨n, rfl⟩
    rcases le_total (O.Bp ρ ω x (O.Gp ρ ω x n) -
      PartE.rayBusemann ω g x (O.Gp ρ ω x n) hg.1)
      (O.Bp ρ ω x (O.Gp ρ ω x n) - C.B J.rStar ω x (O.Gp ρ ω x n)) with hab | hba
    · rw [min_eq_left hab] at hi
      exact (min_le_left _ _).trans (EReal.coe_le_coe hi)
    · rw [min_eq_right hba] at hi
      exact (min_le_right _ _).trans (EReal.coe_le_coe hi)

end AhlbergHoffman.A2.PartF
