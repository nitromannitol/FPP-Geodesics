/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE2
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux

/-!
# The left case of the divergence dichotomy

Recovery above the finite-excess ray supplies an
interior cylinder. Its minimum has infinite excess at both ends.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem cylinder_extreme_mem_family {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {x : Vertex} {p : List Vertex} {v : Ray}
    (hPE : p ≠ PartD.pathPrefix (C.G J.rStar ω x) p.length)
    (hsub : PartD.cyl ω x p ⊆ endInterval C J O ω x ρ)
    (hv : v ∈ PartD.cyl ω x p)
    (hext : IsCutMin C J ω x (PartD.cyl ω x p) v ∨
      IsCutMax C J ω x (PartD.cyl ω x p) v) : v ∈ varFamily C J O ω ρ := by
  have hinter : PartD.cyl ω x p ∩ endInterval C J O ω x ρ = PartD.cyl ω x p :=
    inter_eq_left.mpr hsub
  refine ⟨AnchoredExcessAux.ray_self_mem hv.1, Or.inr ⟨x, p, hPE, ?_, ?_, ?_⟩⟩
  · rw [hinter]; exact PartD.cutCylinder_isCompact ω x p
  · rw [hinter]; exact ⟨v, hv⟩
  · rw [hinter]; exact hext

theorem finite_family_value {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {L : ℝ} {g : Ray}
    (hL : ENNReal.ofReal L = varLength C J O ω ρ)
    (hbound : varValue C J O ω ρ g ≤ varLength C J O ω ρ) :
    ∃ t : ℝ, 0 ≤ t ∧ varValue C J O ω ρ g = ENNReal.ofReal t := by
  refine ⟨(varValue C J O ω ρ g).toReal, ENNReal.toReal_nonneg, ?_⟩
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL ▸ hbound))).symm

end VarParamCovarianceAux

 theorem Route.F732 (hF702 : Stmt.F702) (hF704 : Stmt.F704)
    (hF728 : Stmt.F728) (hF627 : Stmt.F627) (hF624 : Stmt.F624)
    (hF617 : Stmt.F617) (hF530 : Stmt.F530) (hF220 : Stmt.F220) : Stmt.F732 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ Xint D hD
  filter_upwards [hF702 P hP hμ hQ hC hJ hO Ms Xint,
    hF704 P hP hμ hQ hC hJ hO Ms Xint,
    hF728 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF627 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF624 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF617 P hP hμ hQ hC hJ hO, hF530 P hP hμ hQ hC hJ hO,
    hF220 P hP hμ hQ hC hJ hO, hD.length,
    ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    (hC _ (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))).1.1.2.2.2]
    with ω h702 h704 h728 h627 h624 h617 h530 h220 hL hω hnet hcoal
  intro ρ hρ g hg t ht htL hval hnot
  have hρD := hρ.1.1
  have hρJ := hρ.1.2.1
  have hsmooth := (h530 hρ.1).1.1.1
  have hp := fun x => (h220 ρ ⟨hρD, hρJ⟩ x).1.1.1
  have hm := fun x => (h220 ρ ⟨hρD, hρJ⟩ x).2.1.1
  have hE := hnet _ (NonCoalescenceAux.rStar_mem_net hQ hJ.1) (g 0)
  have hlen := hL ρ hρ
  have hpm := fun x => (h702 ρ hρ x).endsLE
  have hi := VarParamCovarianceAux.family_mem_interval hp hm hpm hg
  have hlabel : g ∈ labelRays ω (g 0) ρ := (h617 ρ hρD hρJ (g 0)) ▸ hi
  have hstrict := VarParamCovarianceAux.interior_family_strict hω hp hm hpm
    (h704 ρ hρ (g 0)).1 ((h704 ρ hρ (g 0)).2.trans hlen.2.symm) hg ht htL hval
  have hfin : canonExcessPlus O ω (g 0) ρ g hg.1 ≠ ⊤ :=
    fun hh => hnot (((h728 ρ hρ g hg t ht.le hval).1).mpr hh)
  obtain ⟨p, hplen, hgp, _, hpbetween⟩ := VarParamCovarianceAux.exists_cylinder_between
    hω hE (hp (g 0)) (hm (g 0)) hg.1 hstrict.1 hstrict.2
  have hpprefix : PartD.pathPrefix g p.length = p := VarParamAux.pathPrefix_eq_of_mem_cyl hgp
  obtain ⟨w, hw, hgw⟩ := (h627 (g 0) ρ hsmooth hρJ (hρ.2.2.1 (g 0)).1 g hlabel
    hstrict.1 hstrict.2 hfin).2 p.length hplen
  have hwC : w ∈ PartD.cyl ω (g 0) p := hpprefix ▸ hw.1
  have hwm := (hpbetween w hwC).2
  obtain ⟨q, hqlen, hwq, hqE, hqbetween⟩ := VarParamCovarianceAux.exists_cylinder_between
    hω hE hg.1 (hm (g 0)) hw.2.1 hgw hwm
  have hsub : PartD.cyl ω (g 0) q ⊆ endInterval C J O ω (g 0) ρ := by
    intro v hv
    exact ⟨hv.1, (hstrict.1.endsLE.trans_endsLT (hqbetween v hv).1).endsLE,
      (hqbetween v hv).2.endsLE⟩
  have hadm : IsAdmissibleCyl C J O ω (g 0) ρ q := by
    refine ⟨hqlen, ⟨w, hwq⟩, ?_, ?_⟩
    · intro v hv; rw [h617 ρ hρD hρJ (g 0)]; exact hsub hv
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (he | he | he)
      · have hh : O.Gp ρ ω (g 0) ∈ PartD.cyl ω (g 0) q := he ▸ PartD.mem_cyl_pathPrefix (hp (g 0)) q.length
        exact (hstrict.1.endsLE.trans_endsLT (hqbetween _ hh).1).not_endsLE (Or.inl ⟨0, 0, fun _ => rfl⟩)
      · have hh : O.Gm ρ ω (g 0) ∈ PartD.cyl ω (g 0) q := he ▸ PartD.mem_cyl_pathPrefix (hm (g 0)) q.length
        exact (hqbetween _ hh).2.not_endsLE (Or.inl ⟨0, 0, fun _ => rfl⟩)
      · exact hqE he
  obtain ⟨v, hv, hvmin⟩ := (PartD.exists_max_min_cyl_proof hω hE hqE ⟨w, hwq⟩).2
  have hvfam := VarParamCovarianceAux.cylinder_extreme_mem_family hqE hsub hv (Or.inl ⟨hv, hvmin⟩)
  have hvlabel := hadm.2.2.1 hv
  have hpv := hstrict.1.endsLE.trans_endsLT (hqbetween v hv).1
  have hvm := (hqbetween v hv).2
  have hvminus := ((h624 ρ hsmooth hρJ (g 0)).2 q hadm).2
    (hρ.2.2.1 (g 0)).2 v ⟨hv, hvmin⟩ hv.1
  have hvplus : canonExcessPlus O ω (g 0) ρ v hv.1 = ⊤ := by
    by_contra hn
    exact (h627 (g 0) ρ hsmooth hρJ (hρ.2.2.1 (g 0)).1 v hvlabel hpv hvm hn).1
      g hg.1 ⟨hstrict.1, (hqbetween v hv).1⟩
  have hvi : v ∈ endInterval C J O ω (v 0) ρ := by rw [hv.1.1]; exact hsub hv
  obtain ⟨u, hu, hvu⟩ := VarParamCovarianceAux.finite_family_value hlen.2
    (VarParamCovarianceAux.family_value_le_length (hcoal (v 0) 0) (hρ.2.2.2.2 (v 0) 0) hvi)
  have hh := h728 ρ hρ v hvfam u hu hvu
  refine ⟨u, hh.1.mpr ?_, hh.2.mpr ?_⟩
  · simpa only [hv.1.1] using hvplus
  · simpa only [hv.1.1] using hvminus

end AhlbergHoffman.A2.PartF
