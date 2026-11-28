/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final

/-!
# Taking the supremum in the remote excess drop

A dominated cocycle has nondecreasing defect
along a geodesic ray. Every vertex is dominated by a remote vertex.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

theorem defect_mono_of_dominated_cocycle {ω : Config} {x : Vertex} {g : Ray}
    {B : Vertex → Vertex → ℝ} (hg : g ∈ rays ω x) (hB : IsCocycle B) (hd : IsDominated ω B) :
    Monotone (fun k => (passageTime ω x (g k) : ℝ) - B x (g k)) := by
  intro i j hij
  have ha := R418.passageTime_ray_add hg (Nat.zero_le i) hij
  rw [hg.1] at ha
  have hb := hB x (g i) (g j)
  have hh := (le_abs_self _).trans (hd (g i) (g j))
  linarith

end AnchoredExcessRedrawAux

theorem Route.F637 (hF662 : Stmt.F662) (hF616 : Stmt.F616) (hF219 : Stmt.F219) : Stmt.F637 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  obtain ⟨E, hE, hPE, hdrop⟩ := hF662 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  obtain ⟨D, hD, hPD, hsame⟩ := hF616 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hgood := (ae_isMetricConfig P hP).and (hF219 P hP hμ hQ hC hJ hO)
  obtain ⟨H, hH, hPH, hHgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  have hfull : P (E ∩ D ∩ H) = 1 := (mem_ae_iff_prob_eq_one ((hE.inter hD).inter hH)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hD).2 hPD, (mem_ae_iff_prob_eq_one hH).2 hPH] with ω he hd hh
    exact ⟨⟨he, hd⟩, hh⟩)
  refine ⟨E ∩ D ∩ H, (hE.inter hD).inter hH, hfull, ?_⟩
  intro ω hω ω' hω' x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd j hj hfinite
  have hG := (hsame ω hω.1.2 ω' hω'.1.2 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd).1
  have hgray : O.Gp ρ ω x ∈ rays ω x :=
    ((hHgood ω hω.2).2 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 x
  have hgray' : O.Gp ρ ω x ∈ rays ω' x := by
    rw [← hG]
    exact ((hHgood ω' hω'.2).2 ρ hρ (O.Gp ρ ω', O.Bp ρ ω') (by simp)).2.2.1 x
  have hcal := (hHgood ω' hω'.2).2 ρ hρ (O.Gm ρ ω', O.Bm ρ ω') (by simp)
  have hmono := AnchoredExcessRedrawAux.defect_mono_of_dominated_cocycle hgray' hcal.1 hcal.2.1
  let Φ : EReal := ⨆ k : ℕ, (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x k) : ℝ) : EReal)
  have hfin : Φ ≠ ⊤ := by simpa only [iSup_range] using hfinite
  have hbot : Φ ≠ ⊥ := by
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_iSup (fun k : ℕ =>
      (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x k) : ℝ) : EReal)) 0))
  have hPhi : (Φ.toReal : EReal) = Φ := EReal.coe_toReal hfin hbot
  let a : ℝ := min ((ω e : ℝ) - (s : ℝ))
    ((passageTime ω x (O.Gp ρ ω x (j + 1)) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x (j + 1)))
  have hpoint (i : ℕ) : (passageTime ω' x (O.Gp ρ ω x i) : ℝ) - O.Bm ρ ω' x (O.Gp ρ ω x i) ≤ Φ.toReal - a := by
    obtain ⟨k, hk⟩ := NonCoalescenceAux.exists_lt_passageTime_of_mem_rays (hHgood ω hω.2).1 hgray
      ((passageTime ω x (O.Gp ρ ω x (j + 1)) : ℝ) + (Φ.toReal + 3) / 2)
    let m := max i k
    have hTmono : Monotone (fun k => (passageTime ω x (O.Gp ρ ω x k) : ℝ)) := by
      intro u v huv
      have hh := R418.passageTime_ray_add hgray (Nat.zero_le u) huv
      rw [hgray.1] at hh
      linarith [(passageTime ω (O.Gp ρ ω x u) (O.Gp ρ ω x v)).coe_nonneg]
    have hremote := hk.trans_le (hTmono (le_max_right i k))
    have hbound : (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - O.Bm ρ ω x z : ℝ) : EReal)) ≤ (Φ.toReal : EReal) := by
      rw [iSup_range, hPhi]
    have hd' := hdrop ω hω.1.1 ω' hω'.1.1 x w p ρ n e s hρ hp hpm hpp hpl hpr hjump hn heq he hbox hs hd j hj Φ.toReal m hbound hremote
    have hb : (passageTime ω x (O.Gp ρ ω x m) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x m) ≤ Φ.toReal := by
      apply EReal.coe_le_coe_iff.mp
      rw [hPhi]
      exact le_iSup (fun k : ℕ =>
        (((passageTime ω x (O.Gp ρ ω x k) : ℝ) - O.Bm ρ ω x (O.Gp ρ ω x k) : ℝ) : EReal)) m
    have hm := hmono (le_max_left i k)
    change _ + a ≤ _ at hd'
    linarith
  rw [hG, iSup_range, iSup_range]
  calc
    (⨆ k : ℕ, (((passageTime ω' x (O.Gp ρ ω x k) : ℝ) - O.Bm ρ ω' x (O.Gp ρ ω x k) : ℝ) : EReal)) + (a : EReal)
        ≤ ((Φ.toReal - a : ℝ) : EReal) + (a : EReal) :=
      add_le_add (iSup_le fun i => EReal.coe_le_coe_iff.mpr (hpoint i)) le_rfl
    _ = Φ := by rw [← EReal.coe_add, sub_add_cancel, hPhi]

end AhlbergHoffman.A2.PartF
