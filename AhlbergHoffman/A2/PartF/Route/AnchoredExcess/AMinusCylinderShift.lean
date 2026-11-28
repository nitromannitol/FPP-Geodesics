/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusCylinderZero
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartE.Route.ExcessCount
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim

/-!
# Transport of the cylinder divergence to every root

Shift to the origin, use its countable
null-event argument, then transport the cylinder excess back.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessAux

theorem cyl_shift_iff (x : Vertex) (ω : Config) (P₁ : List Vertex) (g : Ray) :
    g ∈ PartD.cyl (latticeShift x ω) 0 (P₁.map (· - x)) ↔
      (fun n => g n + x) ∈ PartD.cyl ω x P₁ := by
  unfold PartD.cyl
  simp only [mem_ofPred_eq, PartA.theoremC_mem_rays_latticeShift_iff, zero_add,
    List.length_map, List.getElem_map]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  exact eq_sub_iff_add_eq

theorem labelRays_shift_iff (x : Vertex) (ω : Config) (ρ : Slope) (g : Ray) :
    g ∈ labelRays (latticeShift x ω) 0 ρ ↔ (fun n => g n + x) ∈ labelRays ω x ρ := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [PartA.theoremC_mem_rays_latticeShift_iff]
  exact and_congr (by rw [zero_add]) (by
    simpa only [R418.envAct, latticeShift_eq_shift] using
      Bigeo.Part1.busemannLinearTo_envAct_iff ω x g ρ)

theorem pathPrefix_sub (g : Ray) (x : Vertex) (n : ℕ) :
    PartD.pathPrefix (fun k => g k - x) n = (PartD.pathPrefix g n).map (· - x) := by
  simp only [PartD.pathPrefix, List.map_map, Function.comp_def]

theorem admissibleCyl_shift {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {x : Vertex} {ρ : Slope} {P₁ : List Vertex}
    (hp : O.Gp ρ (latticeShift x ω) 0 = fun n => O.Gp ρ ω x n - x)
    (hm : O.Gm ρ (latticeShift x ω) 0 = fun n => O.Gm ρ ω x n - x)
    (he : C.G J.rStar (latticeShift x ω) 0 = fun n => C.G J.rStar ω x n - x)
    (hAdm : IsAdmissibleCyl C J O ω x ρ P₁) :
    IsAdmissibleCyl C J O (latticeShift x ω) 0 ρ (P₁.map (· - x)) := by
  refine ⟨by simpa only [List.length_map] using hAdm.1, ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hAdm.2.1
    refine ⟨fun n => g n - x, (cyl_shift_iff x ω P₁ _).mpr ?_⟩
    simpa only [sub_add_cancel] using hg
  · intro g hg
    exact (labelRays_shift_iff x ω ρ g).mpr (hAdm.2.2.1 ((cyl_shift_iff x ω P₁ g).mp hg))
  · have hinj : Function.Injective (fun l : List Vertex => l.map (· - x)) :=
      List.map_injective_iff.mpr (fun _ _ h => (sub_left_inj).mp h)
    simpa only [List.length_map, hp, hm, he, pathPrefix_sub, List.mem_cons, List.not_mem_nil,
      or_false, hinj.eq_iff] using hAdm.2.2.2

end AnchoredExcessAux

theorem Route.F631 (hF643 : Stmt.F643) (hF607 : Stmt.F607) (hF608 : Stmt.F608)
    (hF502 : Stmt.F502) (hF617 : Stmt.F617) : Stmt.F631 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  have hzero := AnchoredExcessAux.ae_cylinder_divergence_zero hF643 hF607 hF608 hF617
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
  have hshift : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ ρ,
      IsAnchoredLeft P μ J O Ms (latticeShift x ω) 0 ρ → ∀ P₁,
      IsAdmissibleCyl C J O (latticeShift x ω) 0 ρ P₁ →
      (⨆ (g : Ray) (hg : g ∈ PartD.cyl (latticeShift x ω) 0 P₁),
        canonExcessPlus O (latticeShift x ω) 0 ρ g hg.1) = ⊤ :=
    ae_all_iff.mpr fun x => (hP.ergodic.1 x).quasiMeasurePreserving.ae hzero
  have hcut := (hC _ (hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1))).1.1.2.2.1
  filter_upwards [hshift, hF502 P hP hμ hQ hC hJ hO, hcut] with ω hz hcov he
  intro x ρ ha P₁ hAdm
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨ha.1, ha.2.1⟩
  have hp : O.Gp ρ (latticeShift x ω) 0 = fun n => O.Gp ρ ω x n - x := by
    simpa only [zero_add] using (hcov x ρ hρ 0 0).1
  have hm : O.Gm ρ (latticeShift x ω) 0 = fun n => O.Gm ρ ω x n - x := by
    simpa only [zero_add] using (hcov x ρ hρ 0 0).2.1
  have hE : C.G J.rStar (latticeShift x ω) 0 = fun n => C.G J.rStar ω x n - x := by
    simpa only [zero_add] using he 0 x
  have ha' : IsAnchoredLeft P μ J O Ms (latticeShift x ω) 0 ρ := by
    obtain ⟨w, hne, hj⟩ := ha.2.2
    refine ⟨ha.1, ha.2.1, w - x, ?_, ?_⟩
    · have hcp := (hcov x ρ hρ 0 (w - x)).1
      have hcm := (hcov x ρ hρ 0 (w - x)).2.1
      simp only [sub_add_cancel] at hcp hcm
      rw [hcp, hcm]
      intro heq
      apply hne
      funext n
      exact (sub_left_inj).mp (congrFun heq n)
    · have hbp := (hcov x ρ hρ (w - x) 0).2.2.2.2.1
      have hbm := (hcov x ρ hρ (w - x) 0).2.2.2.2.2.1
      simpa only [sub_add_cancel, zero_add, hbp, hbm] using hj
  have htop := hz x ρ ha' (P₁.map (· - x))
    (AnchoredExcessAux.admissibleCyl_shift hp hm hE hAdm)
  rw [← AnchoredExcessAux.excessPhi_eq_cylinder_iSup] at htop ⊢
  rw [PartE.excessPhi_latticeShift_route hp P₁] at htop
  exact htop

end AhlbergHoffman.A2.PartF
