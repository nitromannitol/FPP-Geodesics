/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final
public import AhlbergHoffman.A2.PartE.Infra.Excess.Divergence
public import AhlbergHoffman.A2.PartE.Route.Bridge

/-!
# The four-end inequality at the minus ray

The extremal order and four-end
nonalternation bound the intermediate Busemann value by the maximum of
the other two values. Subtraction gives the required minimum inequality.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F699 (hF220 : Stmt.F220) : Stmt.F699 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO
  have hcutQ := NonCoalescenceAux.rStar_mem_net hQ hJ.1
  filter_upwards [hF220 P hP hμ hQ hC hJ hO, ae_isMetricConfig P hP,
    NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    NonCoalescenceAux.ae_canon_net_isBusemann hQ hC] with ω hext hω hrays hbus
  intro ρ hρ hρJ x g g' hg hg' hle hne hneM z hz
  have hM := (hext ρ ⟨hρ, hρJ⟩ x).2
  have hE := hrays _ hcutQ x
  have hBE := hbus _ hcutQ x
  have heqE : PartE.rayBusemann ω (C.G J.rStar ω x) x z hE = C.B J.rStar ω x z := by
    rw [PartE.rayBusemann_eq_limBusemann, PartE.limBusemann_eq_of_isBusemann hBE]
  by_cases hge : g = C.G J.rStar ω x
  · subst g
    rw [heqE]
    exact min_le_right _ _
  have hncE : ¬ Coalesce g (C.G J.rStar ω x) := fun hc =>
    hge (eq_of_coalesce_of_mem_rays hω hg.1 hE hc)
  have hncgg' : ¬ Coalesce g g' := fun hc =>
    hne (eq_of_coalesce_of_mem_rays hω hg.1 hg'.1 hc)
  have hncg'M : ¬ Coalesce g' (O.Gm ρ ω x) := fun hc =>
    hneM (eq_of_coalesce_of_mem_rays hω hg'.1 hM.1.1 hc)
  have hEg : EndsCCW (C.G J.rStar ω x) g g' :=
    NonCoalescenceAux.endsCCW_of_endsLE hle hncgg' hncE
  have hEg' : EndsCCW (C.G J.rStar ω x) g' (O.Gm ρ ω x) :=
    NonCoalescenceAux.endsCCW_of_endsLE (hM.2 g' hg') hncg'M
      (NonCoalescenceAux.not_coalesce_of_endsLE hle hncE)
  have hEM := PartB.B10.trans hEg hEg'
  have hgg'M := PartB.B10.inner hEg hEg'
  obtain ⟨n, rfl⟩ := hz
  have hM0 : O.Gm ρ ω x ∈ rays ω (O.Gm ρ ω x 0) := by
    rw [hM.1.1.1]; exact hM.1.1
  have hg0 : g ∈ rays ω (g 0) := by rw [hg.1.1]; exact hg.1
  have hg'0 : g' ∈ rays ω (g' 0) := by rw [hg'.1.1]; exact hg'.1
  have hE0 : C.G J.rStar ω x ∈ rays ω (C.G J.rStar ω x 0) := by rw [hE.1]; exact hE
  have hbound : PartE.rayBusemann ω g x (O.Gm ρ ω x n) hg.1 ≤
      max (PartE.rayBusemann ω g' x (O.Gm ρ ω x n) hg'.1)
        (C.B J.rStar ω x (O.Gm ρ ω x n)) := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hglt := (le_max_left _ _).trans_lt hlt
    have hElt := (le_max_right _ _).trans_lt hlt
    have hK := sub_nonneg.mpr (PartE.rayBusemann_le (z := O.Gm ρ ω x n) hg.1)
    rw [← PartE.limBusemann_self_ray hM.1.1 n,
      PartE.rayBusemann_eq_limBusemann] at hK
    have hfour := PartE.limBusemann_lt_of_endsCCW_four hω hM0 hE0 hg0 hg'0
      hEM.rotate.rotate hgg'M.rotate.rotate x (O.Gm ρ ω x n) hK
      (by rw [PartE.limBusemann_eq_of_isBusemann hBE];
          rw [PartE.rayBusemann_eq_limBusemann] at hElt; linarith only [hElt])
      (by rw [PartE.rayBusemann_eq_limBusemann] at hglt;
          rw [PartE.rayBusemann_eq_limBusemann] at hglt; linarith only [hglt])
    linarith only [hfour]
  rcases le_total (PartE.rayBusemann ω g' x (O.Gm ρ ω x n) hg'.1)
      (C.B J.rStar ω x (O.Gm ρ ω x n)) with hb | hb
  · rw [max_eq_right hb] at hbound
    exact (min_le_right _ _).trans (sub_le_sub_left hbound _)
  · rw [max_eq_left hb] at hbound
    exact (min_le_left _ _).trans (sub_le_sub_left hbound _)

end AhlbergHoffman.A2.PartF
