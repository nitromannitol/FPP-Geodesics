/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.ExcessSupEqLim
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMax
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartE.Infra.Excess.Divergence

/-!
# The four-end defect comparison

Strict cyclic order and four-ray
nonalternation bound the intermediate Busemann value by its neighbours.
The same deterministic comparison is used at the minus endpoint.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA
namespace AnchoredExcessAux

theorem four_end_ray_defect {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {p g h e : Ray} (hp : p ∈ rays ω x) (hg : g ∈ rays ω x)
    (hh : h ∈ rays ω x) (he : e ∈ rays ω x)
    (hpg : EndsCCW p g h) (hpe : EndsCCW p h e) {z : Vertex} (hz : z ∈ range p)
    (b : ℝ) :
    min (b - PartE.rayBusemann ω g x z hg) (b - PartE.rayBusemann ω e x z he) ≤
      b - PartE.rayBusemann ω h x z hh := by
  have root_ray : ∀ (r : Ray), r ∈ rays ω x → r ∈ rays ω (r 0) := by
    intro r hr
    simpa only [hr.1] using hr
  obtain ⟨n, rfl⟩ := hz
  simp_rw [PartE.rayBusemann_eq_limBusemann]
  have hcal := PartE.limBusemann_self_ray hp n
  have hle : PartE.limBusemann ω h x (p n) ≤ (passageTime ω x (p n) : ℝ) := by
    rw [← PartE.rayBusemann_eq_limBusemann _ hh]
    exact PartE.rayBusemann_le hh
  by_contra hcon
  have hlt := lt_of_not_ge hcon
  have h1 : PartE.limBusemann ω g x (p n) < PartE.limBusemann ω h x (p n) := by
    have := hlt.trans_le (min_le_left _ _)
    linarith only [this]
  have h3 : PartE.limBusemann ω e x (p n) < PartE.limBusemann ω h x (p n) := by
    have := hlt.trans_le (min_le_right _ _)
    linarith only [this]
  have hx := PartE.limBusemann_lt_of_endsCCW_four hω (root_ray p hp) (root_ray g hg)
    (root_ray h hh) (root_ray e he) hpg hpe x (p n)
    (K := (passageTime ω x (p n) : ℝ) - PartE.limBusemann ω h x (p n))
    (sub_nonneg.mpr hle) (by linarith only [hcal, h1]) (by linarith only [hcal, h3])
  linarith only [hcal, hx]

theorem cyclic_of_cut_chain {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {e p g h : Ray} (hp : p ∈ rays ω x) (hg : g ∈ rays ω x) (hh : h ∈ rays ω x)
    (hpe : ¬ Coalesce p e) (hpg : PartD.EndsLE e p g) (hgh : PartD.EndsLE e g h)
    (hgp : g ≠ p) (hgh' : g ≠ h) : EndsCCW p g h ∧ EndsCCW p h e := by
  have hncpg : ¬ Coalesce p g := by
    intro hc
    exact hgp ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hp hg).mp hc).symm
  have hncgh : ¬ Coalesce g h := by
    intro hc
    exact hgh' ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hg hh).mp hc)
  have h1 := NonCoalescenceAux.endsCCW_of_endsLE hpg hncpg hpe
  have hge := NonCoalescenceAux.not_coalesce_of_endsLE hpg hpe
  have h2 := NonCoalescenceAux.endsCCW_of_endsLE hgh hncgh hge
  exact ⟨PartB.B10.inner h1 h2, (PartA.endsCCW_trans h1 h2).rotate⟩

theorem labelled_not_coalesce_reference {μ : PlaneNorm} {J : Chart}
    (hout : J.rStar ∉ J.arc μ) {ω : Config} {p e : Ray} {ρ : Slope}
    (hρJ : ρ ∈ J.int μ) (hp : BusemannLinearTo ω p ρ)
    (he : BusemannLinearTo ω e J.rStar) : ¬ Coalesce p e := by
  intro hc
  have heq := PartA.slope_eq_of_busemannLinearTo_coalesce hp he hc
  exact hout (heq ▸ J.int_subset_arc μ hρJ)

end AnchoredExcessAux

 theorem Route.F620 (hF220 : Stmt.F220) (hF208 : Stmt.F208) : Stmt.F620 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ.isChartArc
  have heC := hC J.rStar (hQ.1 heQ)
  have heS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ heC.1
  have hout := (OneSidedLimitsAux.reference_outside_chart heS hsep).1
  filter_upwards [hF220 P hP hμ hQ hC hJ hO, heC.2,
    OneSidedLimitsAux.ae_minMax_net hQ hC, ae_isMetricConfig P hP]
    with ω h220 heB hnet hmetric
  intro ρ hρ hρJ x γ γ' hγ hγ' hle hne hnp z hz
  have hp := (h220 ρ ⟨hρ, hρJ⟩ x).1
  have he := hnet J.rStar heQ x
  have hnc := AnchoredExcessAux.labelled_not_coalesce_reference hout hρJ hp.1.2 he.2
  obtain ⟨hcyc, hcyc'⟩ := AnchoredExcessAux.cyclic_of_cut_chain hmetric hp.1.1 hγ.1 hγ'.1
    hnc (hp.2 γ hγ) hle hnp hne
  have h := AnchoredExcessAux.four_end_ray_defect hmetric hp.1.1 hγ.1 hγ'.1 he.1
    hcyc hcyc' hz (O.Bp ρ ω x z)
  have heq : PartE.rayBusemann ω (C.G J.rStar ω x) x z he.1 = C.B J.rStar ω x z := by
    rw [PartE.rayBusemann_eq_limBusemann, PartE.limBusemann_eq_of_isBusemann (heB x)]
  rwa [heq] at h

end AhlbergHoffman.A2.PartF
