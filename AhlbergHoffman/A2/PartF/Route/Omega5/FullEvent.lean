/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxCocycle
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Busemann identification on the full event

Edge calibration telescopes along each geodesic ray;
global coalescence identifies the calibrated cocycle with its Busemann function.
The extremal order is strict because coalescing
rays have identical Busemann functions, whereas a jump has distinct cocycles.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace Omega5Aux

/-- Edge calibration extends to every finite segment of a ray. -/
theorem calibration_of_tightFor {ω : Config} {b : Cocycle} (hb : IsCocycle b)
    {g : Ray} (hg : TightFor ω b g) (i j : ℕ) (hij : i ≤ j) :
    b (g i) (g j) = (passageTime ω (g i) (g j) : ℝ) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hzero := hb (g i) (g i) (g i)
    have hT : (passageTime ω (g i) (g i) : ℝ) = 0 := by exact_mod_cast Shape.passageTime_self ω (g i)
    linarith
  | succ j hij ih =>
    rw [hb (g i) (g j) (g (j + 1)), ih, hg.2 j,
      R418.passageTime_ray_add hg.1 hij (Nat.le_succ j)]

end Omega5Aux

theorem Route.F701 (hF219 : Stmt.F219) : Stmt.F701 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω hcal
  intro ρ hρ
  have hr : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hp := hcal ρ hr (O.Gp ρ ω, O.Bp ρ ω) (by simp)
  have hm := hcal ρ hr (O.Gm ρ ω, O.Bm ρ ω) (by simp)
  have hbp := PartA.isBusemann_of_calibrated_coalescing hp.2.2.1 hρ.2.2.2.1 hp.1
    (fun x i j hij => Omega5Aux.calibration_of_tightFor hp.1 (hp.2.2.2.1 x) i j hij)
  have hbm := PartA.isBusemann_of_calibrated_coalescing hm.2.2.1 hρ.2.2.2.2 hm.1
    (fun x i j hij => Omega5Aux.calibration_of_tightFor hm.1 (hm.2.2.2.1 x) i j hij)
  exact ⟨hρ.2.2.2.1, hρ.2.2.2.2, fun x => ⟨hp.2.2.1 x, hm.2.2.1 x, hbp x, hbm x⟩⟩

/-- The jump cocycles are distinct, so the ordered boundary rays have distinct ends. -/
theorem Route.F702 (hF701 : Stmt.F701) (hF220 : Stmt.F220) : Stmt.F702 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint,
    hF220 P hP hμ hQ hC hJ hO] with ω hb horder
  intro ρ hρ x
  have hr : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hne : ¬ Coalesce (O.Gp ρ ω x) (O.Gm ρ ω x) := by
    intro hc
    exact hρ.1.2.2 (R418.isBusemann_eq_of_coalesce
      ((hb ρ hρ).2.2 x).2.2.1 ((hb ρ hρ).2.2 x).2.2.2 hc)
  have hle := (horder ρ hr x).1.2 _ (horder ρ hr x).2.1
  rcases hle with hc | hc | hccw
  · exact (hne hc).elim
  · exact Or.inl ⟨hc, fun hm => hne (PartA.coalesce_trans hc
      (PartA.coalesce_symmetric hm))⟩
  · exact Or.inr hccw

end AhlbergHoffman.A2.PartF
