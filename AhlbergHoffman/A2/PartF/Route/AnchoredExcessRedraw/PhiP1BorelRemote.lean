/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMaxOrder

/-!
# The remote excess drop

Pass the canonical comparison to the left limit,
then combine it with the passage-time identity. Geodesicity of the canonical rays is an input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F662 (hF660 : Stmt.F660) (hF661 : Stmt.F661)
    (hF530 : Stmt.F530) (hF219 : Stmt.F219) : Stmt.F662 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  obtain ⟨E, hE, hPE, hcomp⟩ := hF661 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  obtain ⟨D, hD, hPD, htime⟩ := hF660 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hgood := hO.and ((hF530 P hP hμ hQ hC hJ hO).and (hF219 P hP hμ hQ hC hJ hO))
  obtain ⟨H, hH, hPH, hHgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  have hfull : P (E ∩ D ∩ H) = 1 := (mem_ae_iff_prob_eq_one ((hE.inter hD).inter hH)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hD).2 hPD, (mem_ae_iff_prob_eq_one hH).2 hPH] with ω he hd hh
    exact ⟨⟨he, hd⟩, hh⟩)
  refine ⟨E ∩ D ∩ H, (hE.inter hD).inter hH, hfull, ?_⟩
  intro ω hω ω' hω' x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd j hj c m hsup hremote
  have hMspos : 0 < Ms := by
    rw [hMs, Mstar]
    linarith [le_max_left t₀ (4 * A₀ / γ), hc.1]
  have hne : O.Bp ρ ω ≠ O.Bm ρ ω := by
    intro h
    have hv := congrFun (congrFun h w) x
    rw [hv] at hjump
    linarith
  have hacc := ((hHgood ω hω.2).2.1 ⟨hρ.1, hρ.2, hne⟩).1.2
  have := OneSidedLimitsAux.minMax_leftFilter_neBot hacc
  have hb y := (((hHgood ω hω.2).1 ρ hρ x y).2.1 hacc).2.1
  have hb' y := (((hHgood ω' hω'.2).1 ρ hρ x y).2.1 hacc).2.1
  have hbound (k : ℕ) : (passageTime ω x (O.Gp ρ ω x k) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x k) ≤ c := by
    apply EReal.coe_le_coe_iff.mp
    have hs' := hsup
    rw [iSup_range] at hs'
    exact (le_iSup (fun k : ℕ => (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x k) : ℝ) : EReal)) k).trans hs'
  have hcpos : 0 ≤ c := by
    have hcal := (hHgood ω hω.2).2.2 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)
    have hdom := hcal.2.1 x (O.Gp ρ ω x 0)
    have h := hbound 0
    linarith [le_abs_self (O.Bm ρ ω x (O.Gp ρ ω x 0))]
  have hgray := ((hHgood ω hω.2).2.2 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 x
  have hjm : j + 1 ≤ m := by
    by_contra h
    have hle : m ≤ j + 1 := by omega
    have hadd := R418.passageTime_ray_add hgray (Nat.zero_le m) hle
    rw [hgray.1] at hadd
    have hnon := (passageTime ω (O.Gp ρ ω x m) (O.Gp ρ ω x (j + 1))).coe_nonneg
    change (passageTime ω x (O.Gp ρ ω x (j + 1)) : ℝ) =
      (passageTime ω x (O.Gp ρ ω x m) : ℝ) +
      (passageTime ω (O.Gp ρ ω x m) (O.Gp ρ ω x (j + 1)) : ℝ) at hadd
    linarith
  have hT := htime ω hω.1.2 ω' hω'.1.2 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd j hj m hjm
  have hlim := (tendsto_const_nhds.sub (hb (O.Gp ρ ω x m))).eventually
    (gt_mem_nhds (show (passageTime ω x (O.Gp ρ ω x m) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x m) < c + 1 by linarith [hbound m]))
  have hQev : ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q ∩ J.arc μ :=
    mem_inf_of_right (mem_principal_self _)
  have hineq : ∀ᶠ q in leftFilter μ Q J ρ,
      min 0 ((passageTime ω x (O.Gp ρ ω x (j + 1)) : ℝ) - C.B q ω x (O.Gp ρ ω x (j + 1)) -
        ((ω e : ℝ) - (s : ℝ))) ≤ C.B q ω' x (O.Gp ρ ω x m) - C.B q ω x (O.Gp ρ ω x m) := by
    filter_upwards [hQev, hlim] with q hq hqc
    exact hcomp ω hω.1.1 ω' hω'.1.1 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd j hj c m hremote q hq.1 hqc
  have hle := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.min ((tendsto_const_nhds.sub (hb (O.Gp ρ ω x (j + 1)))).sub tendsto_const_nhds))
    ((hb' (O.Gp ρ ω x m)).sub (hb (O.Gp ρ ω x m))) hineq
  rw [hT]
  rcases le_total ((ω e : ℝ) - (s : ℝ))
    ((passageTime ω x (O.Gp ρ ω x (j + 1)) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x (j + 1))) with h | h
  · rw [min_eq_left h]
    rw [min_eq_left (by linarith)] at hle
    linarith
  · rw [min_eq_right h]
    rw [min_eq_right (by linarith)] at hle
    linarith

end AhlbergHoffman.A2.PartF
