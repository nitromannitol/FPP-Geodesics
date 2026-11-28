/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Sides
public import AhlbergHoffman.A2.PartE.Route.ExcessBorel

/-!
# Canonical excess as a monotone limit

Calibration identifies passage time
on the endpoint ray; domination bounds its Busemann function by the cocycle.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace AnchoredExcessAux

theorem calibrated_value {ω : Config} {x : Vertex} {g : Ray} {b : Vertex → Vertex → ℝ}
    (hg : g ∈ rays ω x) (hb : IsCocycle b) (ht : TightFor ω b g) (n : ℕ) :
    b x (g n) = (passageTime ω x (g n) : ℝ) := by
  simpa only [hg.1] using NonCoalescenceAux.cocycle_eq_passageTime_of_tightFor hb ht n

theorem defect_limit {ω : Config} {x : Vertex} {g γ : Ray} {b : Vertex → Vertex → ℝ}
    (hg : g ∈ rays ω x) (hγ : γ ∈ rays ω x) (hb : IsCocycle b) (ht : TightFor ω b g) :
    0 ≤ (⨆ n : ℕ, (rayDefect ω γ x (g n) hγ : EReal)) ∧
    Tendsto (fun n : ℕ => ((b x (g n) - PartE.rayBusemann ω γ x (g n) hγ : ℝ) : EReal))
      atTop (𝓝 (⨆ n : ℕ, (rayDefect ω γ x (g n) hγ : EReal))) := by
  have heq (n : ℕ) : b x (g n) - PartE.rayBusemann ω γ x (g n) hγ =
      rayDefect ω γ x (g n) hγ := by rw [calibrated_value hg hb ht]; rfl
  simp_rw [heq]
  refine ⟨le_trans ?_ (le_iSup (fun n : ℕ => (rayDefect ω γ x (g n) hγ : EReal)) 0), ?_⟩
  · exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (PartE.rayBusemann_le hγ))
  · apply tendsto_atTop_iSup
    intro a c hac
    exact EReal.coe_le_coe_iff.mpr
      ((PartE.excess_monotone_along_ray_route hg []).1 γ hγ hac)

theorem rayBusemann_le_calibrated {ω : Config} {x z : Vertex} {g : Ray}
    {b : Vertex → Vertex → ℝ} (hg : g ∈ rays ω x) (hb : IsCocycle b)
    (hd : IsDominated ω b) (ht : TightFor ω b g) :
    PartE.rayBusemann ω g x z hg ≤ b x z := by
  apply le_of_tendsto (PartE.tendsto_rayBusemann hg)
  filter_upwards [] with n
  have hc := calibrated_value hg hb ht n
  have ha := hb x z (g n)
  have hdom := (abs_le.mp (hd z (g n))).2
  linarith

end AnchoredExcessAux

theorem Route.F618 (hF219 : Stmt.F219) : Stmt.F618 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω h219
  intro ρ hρ hJρ x γ hγ
  have hp := h219 ρ ⟨hρ, hJρ⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)
  have hm := h219 ρ ⟨hρ, hJρ⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)
  have hplus := AnchoredExcessAux.defect_limit (hp.2.2.1 x) hγ.1 hp.1 (hp.2.2.2.1 x)
  have hminus := AnchoredExcessAux.defect_limit (hm.2.2.1 x) hγ.1 hm.1 (hm.2.2.2.1 x)
  rw [← canonExcessPlus_eq_iSup_nat] at hplus
  rw [← canonExcessMinus_eq_iSup_nat] at hminus
  exact ⟨hplus.1, hplus.2, hminus.1, hminus.2⟩

theorem Route.F619 (hF219 : Stmt.F219) : Stmt.F619 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω h219
  intro ρ hρ hJρ x h
  have hm := h219 ρ ⟨hρ, hJρ⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)
  apply iSup₂_mono
  intro z hz
  apply EReal.coe_le_coe_iff.mpr
  exact sub_le_sub_left
    (AnchoredExcessAux.rayBusemann_le_calibrated h hm.1 hm.2.1 (hm.2.2.2.1 x)) _

end AhlbergHoffman.A2.PartF
