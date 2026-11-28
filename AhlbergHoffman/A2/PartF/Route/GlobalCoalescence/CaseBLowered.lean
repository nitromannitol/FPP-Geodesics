/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.CaseBLimits
public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw
public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.Core.Wedge

/-!
# Case A: equality of the lowered ray

Canonical rays avoiding the lowered edge remain
old geodesics; the canonical-tail statement and uniqueness identify them with the old canonical rays.
Their prefix limits agree, avoid the edge, and have equal passage times.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open GlobalCoalescenceAux

theorem Route.F665 (hF634 : Stmt.F634) (hF445 : Stmt.F445) : Stmt.F665 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs
  have hnet : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x, C.G q ω x ∈ rays ω x :=
    (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).1.1.2.1
  have hgood := (ae_isMetricConfig P hP).and (hnet.and (hO.and (hF445 P hP hμ hQ hC hJ hO)))
  obtain ⟨E, hE, hPE, hgoodE⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  obtain ⟨F, hF, hPF, htail⟩ := hF634 P hP hμ hQ hC hJ hO
  have hfull : P (E ∩ F) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hF)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE,
      (mem_ae_iff_prob_eq_one hF).2 hPF] with ω he hf
    exact ⟨he, hf⟩)
  refine ⟨E ∩ F, hE.inter hF, hfull, ?_⟩
  intro ω hω ω' hω' x₁ w₀ P₂ ρ n e s hρ _ _ _ _ _ _ _ heq _ _ hs _ x₂ hcut hseq
  obtain ⟨sj, hsj, hlt, ht, hav⟩ := hseq
  have ha := accRight_of_sequence hρ hsj hlt ht
  have hsF := tendsto_rightFilter hsj hlt ht
  have hm := hgoodE ω hω.1
  have hm' := hgoodE ω' hω'.1
  have hequal (i : ℕ) : C.G (sj i) ω' x₂ = C.G (sj i) ω x₂ := by
    have hr := hm'.2.1 (sj i) (hsj i).1 x₂
    have hrOld : C.G (sj i) ω' x₂ ∈ rays ω x₂ := by
      have hrNew : C.G (sj i) ω' x₂ ∈ rays (PartD.lowerEdge ω e s) x₂ := by
        simpa only [← heq] using hr
      exact PartD.fusLow_mem_rays_of_avoid hs hrNew (hav i)
    exact eq_of_coalesce_of_mem_rays hm.1 hrOld (hm.2.1 (sj i) (hsj i).1 x₂)
      (htail ω hω.2 ω' hω'.2 e s heq hs (sj i) (hsj i).1 x₂)
  have hlim := (((hm.2.2.1 ρ hρ x₂ 0).1).1 ha).1.comp hsF
  have hlim' := (((hm'.2.2.1 ρ hρ x₂ 0).1).1 ha).1.comp hsF
  have heqG : O.Gp ρ ω' x₂ = O.Gp ρ ω x₂ :=
    tendsto_nhds_unique hlim' (hlim.congr (fun i => (hequal i).symm))
  have hr' : O.Gp ρ ω' x₂ ∈ rays ω' x₂ :=
    (PartA.isCompact_rays ω' x₂).isClosed.mem_of_tendsto hlim'
      (Eventually.of_forall fun i => hm'.2.1 _ (hsj i).1 x₂)
  have havoid : ¬ PartD.RayUsesEdge (O.Gp ρ ω x₂) e := by
    rw [← heqG]
    exact avoids_edge_of_tendsto hlim' (Eventually.of_forall hav)
  refine ⟨heqG, (hm.2.2.2 ρ hρ x₁ x₂ hcut).1, ?_⟩
  intro k
  rw [heqG, heq] at hr'
  rw [heq]
  exact passageTime_eq_of_avoids hs hr' havoid k

end AhlbergHoffman.A2.PartF
