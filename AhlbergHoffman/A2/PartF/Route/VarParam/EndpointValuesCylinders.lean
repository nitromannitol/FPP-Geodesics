/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesInterior
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Route.Selector.SingleEdgePrefixes
public import AhlbergHoffman.A2.PartD.Route.CutCylinder.Convex

/-!
# Extremal rays of cylinders inside a label interval

Past the three forks, order convexity keeps
the entire cylinder in the label interval. Its extrema belong to `varFamily`.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem pathPrefix_eq_of_mem_cyl {ω : Config} {v : Vertex} {p : List Vertex} {g : Ray}
    (hg : g ∈ PartD.cyl ω v p) : PartD.pathPrefix g p.length = p := by
  apply List.ext_getElem (by simp only [PartD.length_pathPrefix])
  intro i h1 h2
  rw [PartD.getElem_pathPrefix, hg.2 i h2]

theorem cyl_subset_endInterval {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {v : Vertex} {p : List Vertex} {g : Ray}
    (hmet : IsMetricConfig ω) (hE : C.G J.rStar ω v ∈ rays ω v)
    (hp : p ≠ PartD.pathPrefix (C.G J.rStar ω v) p.length)
    (hg : g ∈ PartD.cyl ω v p)
    (hlo : cutLE C J ω v (O.Gp ρ ω v) g)
    (hhi : cutLE C J ω v g (O.Gm ρ ω v))
    (hrp : O.Gp ρ ω v ∈ rays ω v) (hrm : O.Gm ρ ω v ∈ rays ω v)
    (hnp : O.Gp ρ ω v ∉ PartD.cyl ω v p)
    (hnm : O.Gm ρ ω v ∉ PartD.cyl ω v p) :
    PartD.cyl ω v p ⊆ endInterval C J O ω v ρ := by
  intro f hf
  have selfray : ∀ a ∈ rays ω v, a ∈ rays ω (a 0) := by
    intro a ha
    rw [ha.1]
    exact ha
  refine ⟨hf.1, ?_, ?_⟩
  · rcases PartD.endsLE_or_endsLT hmet (selfray _ hE) (selfray _ hrp) (selfray _ hf.1) with h | h
    · exact h
    · exact (hnp (PartD.mem_cyl_of_endsLE_proof hmet hE hp hf hg hrp h.endsLE hlo)).elim
  · rcases PartD.endsLE_or_endsLT hmet (selfray _ hE) (selfray _ hf.1) (selfray _ hrm) with h | h
    · exact h
    · exact (hnm (PartD.mem_cyl_of_endsLE_proof hmet hE hp hg hf hrm hhi h.endsLE)).elim

end VarParamAux

theorem Route.F750 (hF617 : Stmt.F617) (hF220 : Stmt.F220) (hF208 : Stmt.F208) : Stmt.F750 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  filter_upwards [hF617 P hP hμ hQ hC hJ hO,
    hF220 P hP hμ hQ hC hJ hO, ae_isMetricConfig P hP, hstar.1.2.1]
    with ω hinterval hext hmet hEr
  intro ρ hρ v q hq0 _ hbi _ hlo hhi
  have hρJ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  let g : Ray := fun n => q n
  have hgr : g ∈ rays ω v := by
    rw [← hq0]
    exact ⟨rfl, by simpa [g] using hbi 0⟩
  obtain ⟨hp, hm⟩ := hext ρ hρJ v
  have hnep : g ≠ O.Gp ρ ω v := by
    intro he
    exact hlo.not_endsLE (he ▸ Or.inl ⟨0, 0, fun _ => rfl⟩)
  have hnem : g ≠ O.Gm ρ ω v := by
    intro he
    exact hhi.not_endsLE (he ▸ Or.inl ⟨0, 0, fun _ => rfl⟩)
  have hnes : g ≠ C.G J.rStar ω v := by
    intro he
    apply hlo.not_endsLE
    rw [show (fun n : ℕ => q n) = C.G J.rStar ω v from he]
    exact Or.inr (Or.inl ⟨0, 0, fun _ => rfl⟩)
  obtain ⟨a, ha⟩ := SelectorAux.exists_prefix_ne (hgr.1.trans hp.1.1.1.symm) hnep
  obtain ⟨b, hb⟩ := SelectorAux.exists_prefix_ne (hgr.1.trans hm.1.1.1.symm) hnem
  obtain ⟨c, hc⟩ := SelectorAux.exists_prefix_ne (hgr.1.trans (hEr v).1.symm) hnes
  refine ⟨max 1 (max a (max b c)), le_max_left _ _, ?_⟩
  intro m hm0
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm0
  have hma : a ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm0)
  have hmb : b ≤ m := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm0))
  have hmc : c ≤ m := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm0))
  let p := PartD.pathPrefix g m
  have hlen : p.length = m := by simp only [p, PartD.pathPrefix, List.length_map, List.length_range]
  have hpn : p ≠ PartD.pathPrefix (O.Gp ρ ω v) p.length := by rw [hlen]; exact ha m hma
  have hmn : p ≠ PartD.pathPrefix (O.Gm ρ ω v) p.length := by rw [hlen]; exact hb m hmb
  have hsn : p ≠ PartD.pathPrefix (C.G J.rStar ω v) p.length := by rw [hlen]; exact hc m hmc
  have hgc : g ∈ PartD.cyl ω v p := PartD.mem_cyl_pathPrefix hgr m
  have hsub := VarParamAux.cyl_subset_endInterval hmet (hEr v) hsn hgc hlo.endsLE hhi.endsLE
    hp.1.1 hm.1.1 (fun hh => hpn (VarParamAux.pathPrefix_eq_of_mem_cyl hh).symm)
    (fun hh => hmn (VarParamAux.pathPrefix_eq_of_mem_cyl hh).symm)
  have hinter : PartD.cyl ω v p ∩ endInterval C J O ω v ρ = PartD.cyl ω v p :=
    inter_eq_left.mpr hsub
  have hadm : IsAdmissibleCyl C J O ω v ρ p := by
    refine ⟨by rwa [hlen], ⟨g, hgc⟩, ?_, ?_⟩
    · rw [hinterval ρ hρJ.1 hρJ.2 v]
      exact hsub
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun hh => hh.elim hpn (fun hh => hh.elim hmn hsn)
  obtain ⟨⟨gmax, hmax, hmaxle⟩, gmin, hmin, hminle⟩ :=
    PartD.exists_max_min_cyl_proof hmet (hEr v) hsn ⟨g, hgc⟩
  have hfamily : ∀ f ∈ PartD.cyl ω v p,
      (IsCutMin C J ω v (PartD.cyl ω v p) f ∨ IsCutMax C J ω v (PartD.cyl ω v p) f) →
      f ∈ varFamily C J O ω ρ := by
    intro f hf hextrema
    have hfr : f ∈ rays ω (f 0) := by rw [hf.1.1]; exact hf.1
    refine ⟨hfr, Or.inr ⟨v, p, hsn, ?_, ?_, ?_⟩⟩
    · rw [hinter]; exact PartD.cutCylinder_isCompact ω v p
    · rw [hinter]; exact ⟨g, hgc⟩
    · rw [hinter]; exact hextrema
  exact ⟨hadm, ⟨gmax, hfamily gmax hmax (Or.inr ⟨hmax, hmaxle⟩), hmax, hmaxle⟩,
    gmin, hfamily gmin hmin (Or.inl ⟨hmin, hminle⟩), hmin, hminle⟩

end AhlbergHoffman.A2.PartF
