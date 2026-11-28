/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Route.TwoSided.EndsChart
public import AhlbergHoffman.A2.PartF.Route.Chart.BasicSeparation
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final

/-!
# Reflection of admissible cylinders and canonical excess

Deterministic transport used for right anchoring. The cut
prefix is excluded because the reflected cut slope lies outside the chart.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF.AnchoredExcessAux
open PartB.CornerFlux TwoSidedAux

abbrev horizontalRay (g : Ray) : Ray := fun n => gridHRefl (g n)

noncomputable def horizontalSlope (ρ : Slope) : Slope := ρ.comp planeHL

theorem horizontalSlope_apply (ρ : Slope) (u : Plane) :
    horizontalSlope ρ u = ρ (planeH u) := rfl

theorem horizontalRay_involutive (g : Ray) : horizontalRay (horizontalRay g) = g := by
  funext n
  exact gridHRefl_gridHRefl (g n)

theorem horizontalSlope_involutive (ρ : Slope) : horizontalSlope (horizontalSlope ρ) = ρ :=
  Hs_Hs horizontalSlope_apply ρ

theorem cyl_reflect_iff (ω : Config) (x : Vertex) (P₁ : List Vertex) (g : Ray) :
    horizontalRay g ∈ PartD.cyl (PartA.configMap gridHRefl ω) (gridHRefl x) (P₁.map gridHRefl) ↔
      g ∈ PartD.cyl ω x P₁ := by
  unfold PartD.cyl
  simp only [mem_ofPred_eq, mem_rays_configMap_gridHRefl_iff, List.length_map, List.getElem_map]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => ?_
  exact gridHRefl.injective.eq_iff

theorem labelRays_reflect_iff (ω : Config) (x : Vertex) (ρ : Slope) (g : Ray) :
    horizontalRay g ∈ labelRays (PartA.configMap gridHRefl ω) (gridHRefl x) (horizontalSlope ρ) ↔
      g ∈ labelRays ω x ρ := by
  exact and_congr (mem_rays_configMap_gridHRefl_iff ω x g)
    (busemannLinearTo_Hs_iff horizontalSlope_apply ω g ρ)

theorem pathPrefix_horizontalRay (g : Ray) (n : ℕ) :
    PartD.pathPrefix (horizontalRay g) n = (PartD.pathPrefix g n).map gridHRefl := by
  simp only [PartD.pathPrefix, horizontalRay, List.map_map, Function.comp_def]

theorem rayDefect_reflect (ω : Config) (x z : Vertex) (g : Ray) (hg : g ∈ rays ω x) :
    rayDefect (PartA.configMap gridHRefl ω) (horizontalRay g) (gridHRefl x) (gridHRefl z)
      ((mem_rays_configMap_gridHRefl_iff ω x g).mpr hg) = rayDefect ω g x z hg := by
  simp only [rayDefect, PartE.rayBusemann, horizontalRay, passageTime_configMap_gridHRefl]

theorem canonExcess_reflect {O O' : OneSided} {ω : Config} {x : Vertex} {ρ ρ' : Slope}
    (hp : O'.Gp ρ' (PartA.configMap gridHRefl ω) (gridHRefl x) = horizontalRay (O.Gm ρ ω x))
    (g : Ray) (hg : g ∈ rays ω x) :
    canonExcessPlus O' (PartA.configMap gridHRefl ω) (gridHRefl x) ρ' (horizontalRay g)
      ((mem_rays_configMap_gridHRefl_iff ω x g).mpr hg) = canonExcessMinus O ω x ρ g hg := by
  rw [canonExcessPlus_eq_iSup_nat, canonExcessMinus_eq_iSup_nat]
  refine iSup_congr fun n => ?_
  rw [hp]
  exact congrArg (fun r : ℝ => (r : EReal)) (rayDefect_reflect ω x (O.Gm ρ ω x n) g hg)

theorem reference_not_mem_chart {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    {J : Chart} (hJ : IsChart P μ Q J) (hcut : IsSupporting μ J.rStar) : J.rStar ∉ J.arc μ := by
  intro hmem
  obtain ⟨d, hd⟩ := Convex.IsSupporting.contactArc_nonempty hcut
  have hrot : planeRot d ∈ contactArc μ J.ρl := by
    refine ⟨by rw [PartA.norm_planeRot]; exact hd.1, ?_⟩
    calc
      μ.1 (planeRot d) = μ.1 d := (isShapeNorm_symmetric P hP.symmetric hμ d).1
      _ = J.ρl (planeRot d) := hd.2
  obtain ⟨c, _, w, hw, harc, _⟩ := hJ.2.2.2.2.2.1
  have hdc := harc _ (show J.ρl ∈ J.arc μ from ⟨hJ.2.2.2.1, Or.inl rfl⟩) _ hrot
  have hdc' := harc _ hmem _ hd
  have ht := InnerProductGeometry.angle_le_angle_add_angle d c (planeRot d)
  rw [InnerProductGeometry.angle_comm c (planeRot d), ChartAux.angle_self_planeRot] at ht
  linarith only [ht, hdc, hdc', hw, Real.pi_pos]

theorem admissibleCyl_reflect {C C' : Canon} {J J' : Chart} {O O' : OneSided}
    {ω : Config} {x : Vertex} {ρ : Slope} {P₁ : List Vertex}
    (hp : O'.Gp (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) =
      horizontalRay (O.Gm ρ ω x))
    (hm : O'.Gm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) =
      horizontalRay (O.Gp ρ ω x))
    (hcut : C'.G J'.rStar (PartA.configMap gridHRefl ω) (gridHRefl x) ∈
      labelRays (PartA.configMap gridHRefl ω) (gridHRefl x) J'.rStar)
    (hne : J'.rStar ≠ horizontalSlope ρ)
    (hAdm : IsAdmissibleCyl C J O ω x ρ P₁) :
    IsAdmissibleCyl C' J' O' (PartA.configMap gridHRefl ω) (gridHRefl x) (horizontalSlope ρ)
      (P₁.map gridHRefl) := by
  have hcyl : ∀ g ∈ PartD.cyl (PartA.configMap gridHRefl ω) (gridHRefl x) (P₁.map gridHRefl),
      g ∈ labelRays (PartA.configMap gridHRefl ω) (gridHRefl x) (horizontalSlope ρ) := by
    intro g hg
    have hg' : horizontalRay g ∈ PartD.cyl ω x P₁ :=
      (cyl_reflect_iff ω x P₁ (horizontalRay g)).mp (by rw [horizontalRay_involutive]; exact hg)
    have hlabel := (labelRays_reflect_iff ω x ρ (horizontalRay g)).mpr (hAdm.2.2.1 hg')
    rwa [horizontalRay_involutive] at hlabel
  refine ⟨by simpa only [List.length_map] using hAdm.1, ?_, hcyl, ?_⟩
  · obtain ⟨g, hg⟩ := hAdm.2.1
    exact ⟨horizontalRay g, (cyl_reflect_iff ω x P₁ g).mpr hg⟩
  · have hpre : P₁ ≠ PartD.pathPrefix (O.Gp ρ ω x) P₁.length ∧
        P₁ ≠ PartD.pathPrefix (O.Gm ρ ω x) P₁.length := by
      have hn := hAdm.2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact ⟨hn.1, hn.2.1⟩
    have hinj : Function.Injective (fun l : List Vertex => l.map gridHRefl) :=
      List.map_injective_iff.mpr gridHRefl.injective
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.length_map, hp, pathPrefix_horizontalRay, hinj.eq_iff] using hpre.2
    · simpa only [List.length_map, hm, pathPrefix_horizontalRay, hinj.eq_iff] using hpre.1
    · intro heq
      have hg := PartD.mem_cyl_pathPrefix hcut.1 (P₁.map gridHRefl).length
      rw [← heq] at hg
      have hlin := hcyl _ hg
      exact hne (PartA.slope_eq_of_busemannLinearTo_coalesce hcut.2 hlin.2
        ⟨0, 0, fun _ => rfl⟩)

end AhlbergHoffman.A2.PartF.AnchoredExcessAux
