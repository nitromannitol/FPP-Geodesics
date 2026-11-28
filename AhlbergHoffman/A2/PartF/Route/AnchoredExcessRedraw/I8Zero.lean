/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw

/-!
# Assembly of the cylinder lowering conclusions

Intersect the Borel full events of the cylinder-inclusion and excess-comparison statements.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

 theorem Route.F642 (hF663 : Stmt.F663) (hF664 : Stmt.F664) : Stmt.F642 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  obtain ⟨E, hE, hEP, hsub⟩ := hF663 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  obtain ⟨F, hF, hFP, hlt⟩ := hF664 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hEP,
      (mem_ae_iff_prob_eq_one hF).2 hFP] with ω hωE hωF
    exact ⟨hωE, hωF⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x w P₂ ρ n e s hρ hlen hp hm hl hr hj hn heq he hb hs hd P₁ r ha hne hδ hphi
  obtain ⟨hsub', hav⟩ := hsub ω hω.1 ω' hω'.1 x w P₂ ρ n e s
    hρ hlen hp hm hl hr hj hn heq he hb hs hd P₁ r ha hne hδ hphi
  exact ⟨hsub', hav, hlt ω hω.2 ω' hω'.2 x w P₂ ρ n e s
    hρ hlen hp hm hl hr hj hn heq he hb hs hd P₁ r ha hne hδ hphi⟩

end AhlbergHoffman.A2.PartF
