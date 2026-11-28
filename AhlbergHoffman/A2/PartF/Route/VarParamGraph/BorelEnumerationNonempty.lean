/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelEnumerationEvent
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableBorel

/-! # Borel nonemptiness of cylinder intersections

Use the measurable extrema of the whole cylinder and order convexity. The
intersection is nonempty precisely when the two endpoint intervals overlap.
-/

@[expose] public section
open MeasureTheory Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

theorem Route.F753 (hF735 : Stmt.F735) (hF222 : Stmt.F222) (hF219 : Stmt.F219) :
    Stmt.F753 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint hXm
  obtain ⟨E, hmE, hfE, hU, hgood, hmeas⟩ :=
    VarParamGraphAux.exists_borel_domain_with_rays hF735 hF222 hF219
      P hP hμ hQ hC hJ hO Ms Xint hXm
  refine ⟨E, hmE, hfE, hU, ?_⟩
  intro y pfx
  obtain ⟨a, b, ham, hbm, hext⟩ := VarParamGraphAux.exists_measurable_cylExtrema y pfx
  let U := {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}
  have hωm : Measurable (fun p : U => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hpfx : MeasurableSet {p : U | pfx ≠ PartD.pathPrefix (C.G J.rStar p.1.1 y) pfx.length} :=
    (PartD.flowB_measurableSet_ne_prefix ((measurable_pi_apply y).comp
      (hC _ (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))).1.1.1) pfx).preimage hωm
  have hnon : MeasurableSet {p : U | (PartD.cyl p.1.1 y pfx).Nonempty} :=
    (PartD.measurableSet_cyl_nonempty_proof y pfx).preimage hωm
  have hE := (hmeas y).1
  have hL := (hmeas y).2.1
  have hR := (hmeas y).2.2.1
  have htest : MeasurableSet {p : U | pfx ≠ PartD.pathPrefix (C.G J.rStar p.1.1 y) pfx.length ∧
      (PartD.cyl p.1.1 y pfx ∩ endInterval C J O p.1.1 y p.1.2).Nonempty} := by
    have heq : {p : U | pfx ≠ PartD.pathPrefix (C.G J.rStar p.1.1 y) pfx.length ∧
        (PartD.cyl p.1.1 y pfx ∩ endInterval C J O p.1.1 y p.1.2).Nonempty} =
        {p : U | pfx ≠ PartD.pathPrefix (C.G J.rStar p.1.1 y) pfx.length} ∩
        {p : U | (PartD.cyl p.1.1 y pfx).Nonempty} ∩
        {p : U | cutLE C J p.1.1 y (O.Gp p.1.2 p.1.1 y) (O.Gm p.1.2 p.1.1 y)} ∩
        {p : U | cutLE C J p.1.1 y (a p.1.1) (O.Gm p.1.2 p.1.1 y)} ∩
        {p : U | cutLE C J p.1.1 y (O.Gp p.1.2 p.1.1 y) (b p.1.1)} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      by_cases hn : pfx ≠ PartD.pathPrefix (C.G J.rStar p.1.1 y) pfx.length
      · by_cases hc : (PartD.cyl p.1.1 y pfx).Nonempty
        · obtain ⟨ha, hb, hmin, hmax⟩ := hext p.1.1 (hgood _ p.2.1).1 _
            ((hgood _ p.2.1).2 y) hn hc
          have hi := VarParamGraphAux.cyl_interval_nonempty_iff (U := O.Gm p.1.2 p.1.1 y) (hgood _ p.2.1).1
            ((hgood _ p.2.1).2 y) ((hmeas y).2.2.2 _ p.2.1 _ p.2.2).1 hn ha hb hmin hmax
          constructor
          · rintro ⟨hn', hh⟩
            obtain ⟨hlu, hau, hlb⟩ := hi.mp hh
            exact ⟨⟨⟨⟨hn', hc⟩, hlu⟩, hau⟩, hlb⟩
          · rintro ⟨⟨⟨⟨hn', hc'⟩, hlu⟩, hau⟩, hlb⟩
            exact ⟨hn', hi.mpr ⟨hlu, hau, hlb⟩⟩
        · constructor
          · rintro ⟨hn', g, hg⟩
            exact (hc ⟨g, hg.1⟩).elim
          · rintro ⟨⟨⟨⟨hn', hc'⟩, hlu⟩, hau⟩, hlb⟩
            exact (hc hc').elim
      · constructor
        · rintro ⟨hn', hh⟩
          exact (hn hn').elim
        · rintro ⟨⟨⟨⟨hn', hc'⟩, hlu⟩, hau⟩, hlb⟩
          exact (hn hn').elim
    rw [heq]
    exact ((((hpfx.inter hnon).inter (VarParamGraphAux.measurableSet_endsLE hE hL hR)).inter
      (VarParamGraphAux.measurableSet_endsLE hE (ham.comp hωm) hR)).inter (VarParamGraphAux.measurableSet_endsLE hE hL (hbm.comp hωm)))
  have himg := (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr htest
  convert himg using 1
  ext p
  constructor
  · rintro ⟨he, hj, hn, hc⟩
    exact ⟨⟨p, he, hj⟩, ⟨hn, hc⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2.1, q.2.2, hq⟩

end AhlbergHoffman.A2.PartF
