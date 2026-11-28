/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValuesCountable
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4

/-!
# Lattice covariance of the variation family

Translation transports the cylinder and the
closed end interval, their compact intersection, and its extremal rays.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem cutLE_translate_iff {C : Canon} {J : Chart} {ω : Config} {z v : Vertex}
    (hmet : IsMetricConfig (latticeShift z ω))
    (hE : C.G J.rStar (latticeShift z ω) v ∈ rays (latticeShift z ω) v)
    (hcov : (fun n => C.G J.rStar (latticeShift z ω) v n + z) = C.G J.rStar ω (v + z))
    {g h : Ray} (hg : g ∈ rays (latticeShift z ω) (g 0))
    (hh : h ∈ rays (latticeShift z ω) (h 0)) :
    cutLE C J (latticeShift z ω) v g h ↔
      cutLE C J ω (v + z) (fun n => g n + z) (fun n => h n + z) := by
  have hEr : C.G J.rStar (latticeShift z ω) v ∈
      rays (latticeShift z ω) (C.G J.rStar (latticeShift z ω) v 0) := by
    rw [hE.1]; exact hE
  unfold cutLE PartD.EndsLE
  rw [← hcov, PartB.B10.coalesce_add_iff, PartB.B10.coalesce_add_iff,
    PartB.B10.endsCCW_shift_iff hmet hEr hg hh]

theorem varFamily_translate {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} (z : Vertex)
    (hmet : IsMetricConfig (latticeShift z ω))
    (hE : ∀ v, C.G J.rStar (latticeShift z ω) v ∈ rays (latticeShift z ω) v)
    (hEc : ∀ v, (fun n => C.G J.rStar (latticeShift z ω) v n + z) = C.G J.rStar ω (v + z))
    (hp : ∀ v, O.Gp ρ (latticeShift z ω) v ∈ rays (latticeShift z ω) v)
    (hm : ∀ v, O.Gm ρ (latticeShift z ω) v ∈ rays (latticeShift z ω) v)
    (hpc : ∀ v, (fun n => O.Gp ρ (latticeShift z ω) v n + z) = O.Gp ρ ω (v + z))
    (hmc : ∀ v, (fun n => O.Gm ρ (latticeShift z ω) v n + z) = O.Gm ρ ω (v + z))
    {g : Ray} (hg : g ∈ varFamily C J O (latticeShift z ω) ρ) :
    (fun n => g n + z) ∈ varFamily C J O ω ρ := by
  have selfray : ∀ v a, a ∈ rays (latticeShift z ω) v →
      a ∈ rays (latticeShift z ω) (a 0) := by
    intro v a ha
    rw [ha.1]; exact ha
  have horder := fun v {a b : Ray} (ha : a ∈ rays (latticeShift z ω) (a 0))
      (hb : b ∈ rays (latticeShift z ω) (b 0)) =>
    cutLE_translate_iff hmet (hE v) (hEc v) ha hb
  have hinterval : ∀ v a, a ∈ endInterval C J O (latticeShift z ω) v ρ ↔
      (fun n => a n + z) ∈ endInterval C J O ω (v + z) ρ := by
    intro v a
    constructor
    · rintro ⟨ha, hlo, hhi⟩
      refine ⟨PartA.theoremC_mem_rays_latticeShift_iff.1 ha, ?_, ?_⟩
      · rw [← hpc v]
        exact (horder v (selfray _ _ (hp v)) (selfray _ _ ha)).1 hlo
      · rw [← hmc v]
        exact (horder v (selfray _ _ ha) (selfray _ _ (hm v))).1 hhi
    · rintro ⟨ha, hlo, hhi⟩
      have har := PartA.theoremC_mem_rays_latticeShift_iff.2 ha
      refine ⟨har, ?_, ?_⟩
      · apply (horder v (selfray _ _ (hp v)) (selfray _ _ har)).2
        rwa [hpc v]
      · apply (horder v (selfray _ _ har) (selfray _ _ (hm v))).2
        rwa [hmc v]
  have hgr : (fun n => g n + z) ∈ rays ω ((fun n => g n + z) 0) :=
    PartA.theoremC_mem_rays_latticeShift_iff.1 hg.1
  refine ⟨hgr, ?_⟩
  rcases hg.2 with ⟨v, hv | hv⟩ | ⟨v, p, hpn, hcompact, hnonempty, hext⟩
  · exact Or.inl ⟨v + z, Or.inl (by rw [hv, hpc v])⟩
  · exact Or.inl ⟨v + z, Or.inr (by rw [hv, hmc v])⟩
  · let p' := p.map (· + z)
    let S := PartD.cyl (latticeShift z ω) v p ∩ endInterval C J O (latticeShift z ω) v ρ
    let S' := PartD.cyl ω (v + z) p' ∩ endInterval C J O ω (v + z) ρ
    have hmem : ∀ a, a ∈ S ↔ (fun n => a n + z) ∈ S' := by
      intro a
      exact and_congr (PartD.mem_cyl_latticeShift_iff z ω v p a) (hinterval v a)
    have himage : S' = (fun a : Ray => fun n => a n + z) '' S := by
      ext a
      constructor
      · intro ha
        refine ⟨fun n => a n - z, (hmem _).2 ?_, ?_⟩
        · simpa only [sub_add_cancel] using ha
        · funext n; exact sub_add_cancel _ _
      · rintro ⟨a, ha, rfl⟩; exact (hmem a).1 ha
    have hpn' : p' ≠ PartD.pathPrefix (C.G J.rStar ω (v + z)) p'.length := by
      intro heq
      apply hpn
      have hmap : PartD.pathPrefix (fun n => C.G J.rStar (latticeShift z ω) v n + z) p.length =
          (PartD.pathPrefix (C.G J.rStar (latticeShift z ω) v) p.length).map (· + z) := by
        simp only [PartD.pathPrefix, List.map_map, Function.comp_def]
      have heq' : p.map (· + z) =
          (PartD.pathPrefix (C.G J.rStar (latticeShift z ω) v) p.length).map (· + z) := by
        rw [← hmap, hEc v]
        simpa only [p', List.length_map] using heq
      exact (List.map_inj_right (fun _ _ h => add_right_cancel h)).1 heq'
    have hc' : IsCompact S' := by
      rw [himage]
      exact hcompact.image (by fun_prop)
    have hn' : S'.Nonempty := by
      obtain ⟨a, ha⟩ := hnonempty
      exact ⟨fun n => a n + z, (hmem _).1 ha⟩
    refine Or.inr ⟨v + z, p', hpn', hc', hn', ?_⟩
    have htransport : ∀ a ∈ S', ∃ b ∈ S, (fun n => b n + z) = a := by
      intro a ha
      rw [himage] at ha
      exact ha
    rcases hext with hmin | hmax
    · refine Or.inl ⟨(hmem g).1 hmin.1, ?_⟩
      intro a ha
      obtain ⟨b, hb, rfl⟩ := htransport a ha
      exact (horder v hg.1 (selfray _ _ hb.1.1)).1 (hmin.2 b hb)
    · refine Or.inr ⟨(hmem g).1 hmax.1, ?_⟩
      intro a ha
      obtain ⟨b, hb, rfl⟩ := htransport a ha
      exact (horder v (selfray _ _ hb.1.1) hg.1).1 (hmax.2 b hb)

end VarParamAux
theorem Route.F703 (hF502 : Stmt.F502) (hF208 : Stmt.F208) (hF220 : Stmt.F220) : Stmt.F703 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint
  have hs := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hstar := (hC J.rStar (hQ.1 hs)).1
  have hrall : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ v, C.G J.rStar (latticeShift z ω) v ∈
      rays (latticeShift z ω) v :=
    ae_all_iff.2 fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae hstar.1.2.1
  have hextall : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ v,
      O.Gp ρ (latticeShift z ω) v ∈ labelRays (latticeShift z ω) v ρ ∧
      O.Gm ρ (latticeShift z ω) v ∈ labelRays (latticeShift z ω) v ρ := by
    apply ae_all_iff.2
    intro z
    filter_upwards [(hP.ergodic.1 z).quasiMeasurePreserving.ae
      (hF220 P hP hμ hQ hC hJ hO)] with ω hω ρ hρ v
    exact ⟨(hω ρ hρ v).1.1, (hω ρ hρ v).2.1⟩
  have hfwd : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ g : Ray,
      g ∈ varFamily C J O (latticeShift z ω) ρ →
      (fun n => g n + z) ∈ varFamily C J O ω ρ := by
    filter_upwards [hF502 P hP hμ hQ hC hJ hO, hrall, hextall,
      hstar.1.2.2.1, ae_isMetricConfig P hP] with ω hcov hr hext hEc hmet
    intro z ρ hρ g hg
    apply VarParamAux.varFamily_translate z (PartC.isMetricConfig_latticeShift hmet z) (hr z)
      (fun v => ?_) (fun v => (hext z ρ hρ v).1.1) (fun v => (hext z ρ hρ v).2.1)
      (fun v => ?_) (fun v => ?_) hg
    · rw [hEc v z]; funext n; exact sub_add_cancel _ _
    · rw [(hcov z ρ hρ 0 v).1]; funext n; exact sub_add_cancel _ _
    · rw [(hcov z ρ hρ 0 v).2.1]; funext n; exact sub_add_cancel _ _
  constructor
  · filter_upwards [ae_isMetricConfig P hP] with ω hmet ρ _
    exact VarParamAux.countable_varFamily hmet ρ
  · intro z
    filter_upwards [hfwd, (hP.ergodic.1 z).quasiMeasurePreserving.ae hfwd] with ω hf hfz
    intro ρ hρ g
    have hρJ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
    constructor
    · exact hf z ρ hρJ g
    · intro hg
      have hh := hfz (-z) ρ hρJ (fun n => g n + z) (by
        simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero] using hg)
      simpa only [add_neg_cancel_right] using hh

end AhlbergHoffman.A2.PartF
