/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingComparison
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.R418.Rayb.Cocycle

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartE.Infra.Excess.Lowering

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.PhiP1BorelDrop
public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence

/-!
# Drop of the supremum of defects

Compare defects at remote vertices, then use monotonicity
along the unchanged first ray to bound every vertex.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F648 (hF647 : Stmt.F647) (hF646 : Stmt.F646) (hF452 : Stmt.F452)
    (hF616 : Stmt.F616) (hF219 : Stmt.F219) : Stmt.F648 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  obtain ⟨E, hE, hPE, hshift⟩ := hF647 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  obtain ⟨D, hD, hPD, hsame⟩ := hF616 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  obtain ⟨K, hK, hPK, hstable⟩ := hF646 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hgood := (ae_isMetricConfig P hP).and
    ((hF219 P hP hμ hQ hC hJ hO).and (hF452 P hP hμ hQ hC hJ hO))
  obtain ⟨H, hH, hPH, hHgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  have hfull : P (E ∩ D ∩ K ∩ H) = 1 := (mem_ae_iff_prob_eq_one (((hE.inter hD).inter hK).inter hH)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hD).2 hPD, (mem_ae_iff_prob_eq_one hK).2 hPK,
      (mem_ae_iff_prob_eq_one hH).2 hPH] with ω he hd hk hh
    exact ⟨⟨⟨he, hd⟩, hk⟩, hh⟩)
  refine ⟨E ∩ D ∩ K ∩ H, ((hE.inter hD).inter hK).inter hH, hfull, ?_⟩
  intro ω hω ω' hω' x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd
    y hcut hseq B B' hB hB' j hj
  have hG := (hsame ω hω.1.1.2 ω' hω'.1.1.2 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd).1
  have hst := hstable ω hω.1.2 ω' hω'.1.2 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd y hcut hseq
  have hpsi := (hshift ω hω.1.1.1 ω' hω'.1.1.1 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd y hcut hseq B B' hB hB' j hj).1
  have hgray : O.Gp ρ ω x ∈ rays ω x :=
    ((hHgood ω hω.2).2.1 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 x
  have hgray' : O.Gp ρ ω x ∈ rays ω' x := by
    rw [← hG]
    exact ((hHgood ω' hω'.2).2.1 ρ hρ (O.Gp ρ ω', O.Bp ρ ω') (by simp)).2.2.1 x
  have hmono := AnchoredExcessRedrawAux.defect_mono_of_dominated_cocycle hgray'
    (R418.isBusemann_add hB') (R418.isBusemann_abs_le hB')
  let Φ : EReal := ⨆ k : ℕ, (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - B x (O.Gp ρ ω x k) : ℝ) : EReal)
  have hbound : Φ ≤ ((2 * (passageTime ω x y : ℝ) : ℝ) : EReal) := by
    refine iSup_le fun k => EReal.coe_le_coe_iff.mpr ?_
    exact ((hHgood ω hω.2).2.2 ρ hρ x y hcut B hB _ (mem_range_self k)).1.trans
      ((hHgood ω hω.2).2.2 ρ hρ x y hcut B hB _ (mem_range_self k)).2
  have hfin : Φ ≠ ⊤ := ne_of_lt (hbound.trans_lt (EReal.coe_lt_top _))
  have hbot : Φ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le
    (le_iSup (fun k : ℕ => (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - B x (O.Gp ρ ω x k) : ℝ) : EReal)) 0))
  have hPhi : (Φ.toReal : EReal) = Φ := EReal.coe_toReal hfin hbot
  let a : ℝ := min ((ω e : ℝ) - (s : ℝ)) (bDefect ω B x (O.Gp ρ ω x (j + 1)))
  have hpoint (i : ℕ) : (passageTime ω' x (O.Gp ρ ω x i) : ℝ) - B' x (O.Gp ρ ω x i) ≤ Φ.toReal - a := by
    obtain ⟨k, hk⟩ := NonCoalescenceAux.exists_lt_passageTime_of_mem_rays (hHgood ω hω.2).1 hgray
      ((passageTime ω x (O.Gp ρ ω x (j + 1)) : ℝ) + passageTime ω x y + Φ.toReal / 2 + 1)
    let m := max (max i k) (j + 1)
    have hTmono : Monotone (fun k => (passageTime ω x (O.Gp ρ ω x k) : ℝ)) := by
      intro u v huv
      have hh := R418.passageTime_ray_add hgray (Nat.zero_le u) huv
      rw [hgray.1] at hh
      linarith [(passageTime ω (O.Gp ρ ω x u) (O.Gp ρ ω x v)).coe_nonneg]
    have hkm : k ≤ m := (le_max_right i k).trans (le_max_left (max i k) (j + 1))
    have hremote := hk.trans_le (hTmono hkm)
    have hbnd : (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - B x z : ℝ) : EReal)) ≤ (Φ.toReal : EReal) := by
      rw [iSup_range, hPhi]
    have hbEq := hst.2.2.2 B B' hB hB' Φ.toReal j m hbnd hj hremote
    have htEq : (passageTime ω' x (O.Gp ρ ω x m) : ℝ) = passageTime ω x (O.Gp ρ ω x m) - ((ω e : ℝ) - s) := by
      rw [heq, PartD.fusLow_lowerEdge_eq]
      exact PartE.passageTime_update_ray_of_edge (hHgood ω hω.2).1 hs hgray hj (le_max_right _ _)
    have hb : (passageTime ω x (O.Gp ρ ω x m) : ℝ) - B x (O.Gp ρ ω x m) ≤ Φ.toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [hPhi]
      exact le_iSup (fun k : ℕ => (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - B x (O.Gp ρ ω x k) : ℝ) : EReal)) m
    have hm := hmono ((le_max_left i k).trans (le_max_left (max i k) (j + 1)))
    have bc := R418.isBusemann_add hB x y (O.Gp ρ ω x m)
    have bc' := R418.isBusemann_add hB' x y (O.Gp ρ ω x m)
    have halg : ((ω e : ℝ) - s) + min 0 (bDefect ω B x (O.Gp ρ ω x (j + 1)) - ((ω e : ℝ) - s)) = a := by
      dsimp [a]
      rw [add_min]
      congr 1 <;> ring
    linarith only [hm, hb, bc, bc', hbEq, htEq, hpsi, halg]
  rw [hG, iSup_range, iSup_range]
  calc
    (⨆ k : ℕ, (((passageTime ω' x (O.Gp ρ ω x k) : ℝ) - B' x (O.Gp ρ ω x k) : ℝ) : EReal)) + (a : EReal)
        ≤ ((Φ.toReal - a : ℝ) : EReal) + (a : EReal) :=
      add_le_add (iSup_le fun i => EReal.coe_le_coe_iff.mpr (hpoint i)) le_rfl
    _ = Φ := by rw [← EReal.coe_add, sub_add_cancel, hPhi]

end AhlbergHoffman.A2.PartF
