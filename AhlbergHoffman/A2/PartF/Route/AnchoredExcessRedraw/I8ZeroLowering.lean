/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartE.Route.ExcessLowered
public import AhlbergHoffman.A2.PartE.Route.ExcessRedrawAe

/-!
# Cylinder inclusion and excess under lowering

Apply the deterministic cylinder and
per-ray excess comparisons of `PartE` to the unchanged one-sided ray.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace AnchoredExcessRedrawAux

/-- An edge outside the box occurs after every prefix that fits inside it. -/
theorem prefix_length_le_edge_index {ω : Config} {x : Vertex} {g : Ray}
    (hg : g ∈ rays ω x) {n j m : ℕ} {e : Edge}
    (he : s(g j, g (j + 1)) = (e : Sym2 Vertex))
    (hout : ¬ PartB.IsBoxEdge n e)
    (hm : max |x.1| |x.2| + (m : ℤ) < (n : ℤ)) : m ≤ j := by
  by_contra h
  have hj : j + 1 ≤ m := by omega
  have hbox := R418.Trap.mem_pathBox hg.1 (fun k => Or.inr (hg.2.1 k))
  apply hout
  intro z hz
  rw [← he, Sym2.mem_iff] at hz
  have bound (k : ℕ) (hk : k ≤ m) : max |(g k).1| |(g k).2| ≤ (n : ℤ) := by
    obtain ⟨h1, h2⟩ := hbox k (mem_univ k)
    have h3 := abs_add_le ((g k).1 - x.1) x.1
    have h4 := abs_add_le ((g k).2 - x.2) x.2
    have h5 := le_max_left |x.1| |x.2|
    have h6 := le_max_right |x.1| |x.2|
    rw [sub_add_cancel] at h3 h4
    exact max_le (by omega) (by omega)
  rcases hz with rfl | rfl
  · exact bound j (by omega)
  · exact bound (j + 1) hj

end AnchoredExcessRedrawAux

theorem Route.F663 (hF219 : Stmt.F219) : Stmt.F663 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
    filter_upwards [ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJ hO] with ω hmet hcal
    refine ⟨hmet, fun ρ hρ => ?_⟩
    exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
      (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1
  obtain ⟨E, hE, hEP, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  refine ⟨E, hE, hEP, ?_⟩
  intro ω hω ω' _ x w P₂ ρ n e s hρ _ _ _ _ _ _ _ heq he hb hs _ P₁ r hm hne _ _
  have hg := (hgoodE ω hω).2 ρ hρ x
  obtain ⟨j, hj⟩ := he
  have hlen := AnchoredExcessRedrawAux.prefix_length_le_edge_index hg hj hb hm
  subst ω'
  have hh := PartE.excess_lowered_cyl_subset_route (hgoodE ω hω).1 hg hj hs hlen (Ne.symm hne)
  exact ⟨fun ρ hρ => (hh ρ hρ).2.1, fun ρ hρ => (hh ρ hρ).1⟩

theorem Route.F664 (hF616 : Stmt.F616) (hF219 : Stmt.F219) : Stmt.F664 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
    filter_upwards [ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJ hO] with ω hmet hcal
    refine ⟨hmet, fun ρ hρ => ?_⟩
    exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
      (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1
  obtain ⟨E, hE, hEP, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  obtain ⟨F, hF, hFP, hstable⟩ := hF616 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hEP,
      (mem_ae_iff_prob_eq_one hF).2 hFP] with ω hωE hωF
    exact ⟨hωE, hωF⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x w P₂ ρ n e s hρ hlen hp hm hl hr hj hn heq he hb hs hd P₁ r ha hne hδ hphi
  have hG := (hstable ω hω.2 ω' hω'.2 x w P₂ ρ n e s
    hρ hlen hp hm hl hr hj hn heq he hb hs hd).1
  have hg := (hgoodE ω hω.1).2 ρ hρ x
  obtain ⟨j, hje⟩ := he
  have hle := AnchoredExcessRedrawAux.prefix_length_le_edge_index hg hje hb ha
  have hmet' : IsMetricConfig (Function.update ω e s) := by
    simpa only [heq, PartD.fusLow_lowerEdge_eq] using (hgoodE ω' hω'.1).1
  have hbound : ∀ η ∈ PartD.cyl ω x P₁, ∀ m,
      PartE.rayExcess ω x (O.Gp ρ ω x m) η ≤ r + δ₀ / 2 := by
    intro η hη m
    have h1 : ((PartE.rayExcess ω x (O.Gp ρ ω x m) η : ℝ) : EReal) ≤
        PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω x P₁ := by
      rw [PartE.excessPhi_eq_iSup_rayExcess]
      exact le_iSup_of_le m (le_iSup_of_le η (le_iSup_of_le hη le_rfl))
    exact EReal.coe_le_coe_iff.1 (h1.trans hphi)
  have hdrop := PartE.excessLoweredRayExcess_le (hgoodE ω hω.1).1 hmet' hs hg hje hle
    (Ne.symm hne) hbound
  have hphi' : PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω' x P₁ ≤
      ((r + δ₀ / 2 - ((ω e : ℝ) - s) : ℝ) : EReal) := by
    rw [PartE.excessPhi_eq_iSup_rayExcess, hG]
    refine iSup_le fun m => iSup_le fun η => iSup_le fun hη => ?_
    have hη' : η ∈ PartD.cyl (Function.update ω e s) x P₁ := by
      simpa only [heq, PartD.fusLow_lowerEdge_eq] using hη
    have hh := hdrop η hη' m
    simpa only [heq, PartD.fusLow_lowerEdge_eq] using EReal.coe_le_coe_iff.2 hh
  apply hphi'.trans_lt
  apply EReal.coe_lt_coe_iff.2
  linarith only [hδ, hc.2.1]

end AhlbergHoffman.A2.PartF
