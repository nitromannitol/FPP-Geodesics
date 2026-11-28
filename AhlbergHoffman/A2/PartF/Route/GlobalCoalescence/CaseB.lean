/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBShared
public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBBusemann
public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBEvent

/-!
# Global coalescence: Cases A and B and the noncoalescence event

This module exports the noncoalescence event, the Case A and Case B statements and assembles the
global coalescence statement on the intersection of the two Case A full events.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

/-- Assemble the ray and Busemann conclusions of Case A. -/
theorem Route.F646 (hF665 : Stmt.F665) (hF666 : Stmt.F666) : Stmt.F646 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  obtain ⟨E, hE, hPE, h₁⟩ := hF665 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  obtain ⟨F, hF, hPF, h₂⟩ := hF666 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hF).2 hPF] with ω he hf
    exact ⟨he, hf⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr hgap hn he he₁ hen hs hd
    x₂ hcut hseq
  obtain ⟨heq, hdisj, htime⟩ := h₁ ω hω.1 ω' hω'.1 x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr
    hgap hn he he₁ hen hs hd x₂ hcut hseq
  exact ⟨heq, hdisj, htime, h₂ ω hω.2 ω' hω'.2 x₁ w₀ P₂ ρ n e s hρ hlen hm hp hl hr
    hgap hn he he₁ hen hs hd x₂ hcut hseq⟩

end AhlbergHoffman.A2.PartF
