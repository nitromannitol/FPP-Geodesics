/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Infra.Excess.NodeLimit
public import AhlbergHoffman.A2.PartE.Infra.Excess.CylOrder
public import AhlbergHoffman.A2.PartE.Route.GapSetGlobal
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents

/-!
# The first limit, the bridges and the divergence at a good configuration

Facts for the proof of the divergence of the canonical rays, using the definitions of `PartE.Core`.

* `tendsto_limBusemann_sub_of_excess_top`: if the excess of the cylinders past the forks is `+∞`, then
  `limBusemann ga - limBusemann h` tends to `+∞` along `ga` (the first limit);
* `excessPhi_eq_iSup_rayExcess`, `limBusemann_left_eq`, `nodes_eq_closure_range`: the bridges from the
  definitions `excessPhi`, `D.b ω 0`, `D.nodes` to the infrastructure;
* `canonicalDiverge_of_good`: the divergence at a configuration with the good properties;
* `ae_canonicalDiverge_of_excess`: the almost sure form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

theorem tendsto_limBusemann_sub_of_excess_top {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {gm ga gb h w : ℕ → ℤ × ℤ} (hga : ga ∈ rays ω x) (hgb : gb ∈ rays ω x)
    (hgm : gm ∈ rays ω x) (hh : h ∈ rays ω x) (hw : w ∈ rays ω x)
    (hcyc : EndsCCW ga gb gm) (hhb : EndsCCW ga h gb) (hwh : EndsCCW ga w h)
    (hgrow : Tendsto (fun m => limBusemann ω ga x (ga m) - limBusemann ω gm x (ga m)) atTop atTop)
    (htop : ∀ P₁ : List (ℤ × ℤ),
      [pathPrefix gm P₁.length, pathPrefix ga P₁.length, pathPrefix gb P₁.length,
        P₁].Pairwise (· ≠ ·) → (cyl ω x P₁).Nonempty → (∀ ρ ∈ cyl ω x P₁, EndsCCW ga ρ gb) →
      ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁),
        ((rayExcess ω x (ga m) ρ : ℝ) : EReal) = ⊤) :
    Tendsto (fun m => limBusemann ω ga x (ga m) - limBusemann ω h x (ga m)) atTop atTop := by
  obtain ⟨m₀, hfork⟩ := exists_prefix_past_forks hgm.1 hga.1 hgb.1 hh.1 hw.1 hcyc hhb hwh
  obtain ⟨hpair, hne, hord⟩ := cyl_prefix_past_forks hω hga hh hw hhb hwh hfork
  have htop' := htop _ hpair hne (fun ρ hρ => (hord ρ hρ).2)
  have hga0 : ga ∈ rays ω (ga 0) := by rw [hga.1]; exact hga
  have hgm0 : gm ∈ rays ω (gm 0) := by rw [hgm.1]; exact hgm
  have hh0 : h ∈ rays ω (h 0) := by rw [hh.1]; exact hh
  have hhm : EndsCCW ga h gm := PartA.endsCCW_trans hhb hcyc
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨ρ, hρ, M, hM⟩ := exists_ray_gt_of_iSup_rayExcess_eq_top hga htop' (max K 0)
  have hρ0 : ρ ∈ rays ω (ρ 0) := by rw [hρ.1.1]; exact hρ.1
  filter_upwards [hgrow.eventually_gt_atTop (max K 0), eventually_ge_atTop M] with m h1 hm
  have h2 := hM m hm
  rw [rayExcess_eq_limBusemann_sub hga] at h2
  have := limBusemann_lt_of_endsCCW_four hω hga0 hρ0 hh0 hgm0 (hord ρ hρ).1 hhm x (ga m)
    (le_max_right K 0) (by linarith) (by linarith)
  linarith [le_max_left K 0]

theorem excessPhi_eq_iSup_rayExcess (Ga : Config → Vertex → Ray) (ω : Config) (x : Vertex)
    (P₁ : List Vertex) :
    excessPhi Ga ω x P₁ =
      ⨆ (m : ℕ) (ρ : Ray) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x (Ga ω x m) ρ : ℝ) : EReal) := by
  unfold excessPhi
  exact iSup_congr fun m => excessPsi_eq_iSup_rayExcess ω x P₁ (Ga ω x m)

theorem limBusemann_left_eq {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle}
    {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle} (hpath : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (hcoalA : ∀ y z, Coalesce (Ga ω y) (Ga ω z)) (x z : Vertex) :
    limBusemann ω (Ga ω x) x z = Ba x z := by
  have hB : IsBusemann ω (Ga ω x) Ba := R418.IsBusemann.of_coalesce hpath.left_busemann (hcoalA 0 x)
  exact (hB x z).limUnder_eq

theorem nodes_eq_closure_range {D : VarData} {ω : Config} {Ga Gb : Config → Vertex → Ray}
    (hpath : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))) :
    D.nodes ω = closure (range (D.τ ω)) := by
  unfold VarData.nodes
  refine le_antisymm ?_ (closure_mono (subset_trans (subset_insert _ _) (subset_insert _ _)))
  refine closure_minimal ?_ isClosed_closure
  intro y hy
  rcases hy with rfl | rfl | hy
  · exact hpath.lower_param_mem
  · exact hpath.upper_param_mem
  · exact subset_closure hy

theorem canonicalDiverge_of_good {Ga Gb Gm : Config → Vertex → Ray} {D : VarData} {μ : PlaneNorm}
    {a : Plane →L[ℝ] ℝ} {Ωs : Set Config} {ω : Config}
    (hω : IsMetricConfig ω) (hΩs : ω ∈ Ωs) (ha : IsSupporting μ a)
    (hGa : ∀ y, Ga ω y ∈ rays ω y) (hGb : ∀ y, Gb ω y ∈ rays ω y) (hGm : ∀ y, Gm ω y ∈ rays ω y)
    (hcoalA : ∀ y z, Coalesce (Ga ω y) (Ga ω z)) (hcoalB : ∀ y z, Coalesce (Gb ω y) (Gb ω z))
    (hcoalM : ∀ y z, Coalesce (Gm ω y) (Gm ω z))
    (hlinA : BusemannLinearTo ω (Ga ω 0) a) (hlinM : BusemannLinearTo ω (Gm ω 0) (-a))
    (hdir : ∀ y, dir (Ga ω y) ⊆ contactArc μ a)
    (hcyc : ∀ y, EndsCCW (Gm ω y) (Ga ω y) (Gb ω y))
    (hglob : ∀ x : Vertex, ∀ g' : Ray, g' ∈ rays ω (g' 0) →
      EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
      ∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧ EndsCCW (Ga ω x) w g')
    (hexc : ∀ (x : Vertex) (P₁ : List Vertex),
      ω ∈ excessEvent Ωs Gm Ga Gb x P₁ → excessPhi Ga ω x P₁ = ⊤)
    (hpath : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))) :
    CanonicalDiverge Ga Gb D ω := by
  have hcyc' : ∀ y, EndsCCW (Ga ω y) (Gb ω y) (Gm ω y) := fun y => (hcyc y).rotate
  have hnodes := nodes_eq_closure_range hpath
  intro x
  have hlinAx : BusemannLinearTo ω (Ga ω x) a := busemannLinearTo_of_coalesce hlinA (hcoalA 0 x)
  have hlinMx : BusemannLinearTo ω (Gm ω x) (-a) := busemannLinearTo_of_coalesce hlinM (hcoalM 0 x)
  have hgrow := tendsto_limBusemann_sub_neg_atTop hω ha (hGa x) hlinAx hlinMx (hdir x)
  have hinj : Function.Injective (Ga ω x) :=
    R418.isRay_injective_of_pos hω.1 (hGa x).2
  have hfirst : ∀ h : Ray, h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
      Tendsto (fun m => limBusemann ω (Ga ω x) x (Ga ω x m) - limBusemann ω h x (Ga ω x m))
        atTop atTop := by
    intro h hh hhb
    have hh0 : h ∈ rays ω (h 0) := by rw [hh.1]; exact hh
    have hhb0 : EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) := by rw [hh.1]; exact hhb
    obtain ⟨w, hw, -, hwh⟩ := hglob x h hh0 hhb0
    refine tendsto_limBusemann_sub_of_excess_top hω (hGa x) (hGb x) (hGm x) hh hw (hcyc' x)
      hhb hwh hgrow ?_
    intro P₁ hpair hne hsub
    rw [← excessPhi_eq_iSup_rayExcess Ga ω x P₁]
    exact hexc x P₁ ⟨hΩs, hpair, hne, fun ρ hρ => ⟨hρ.1, hsub ρ hρ⟩⟩
  refine ⟨fun h hh => ?_, fun u hu => ?_⟩
  · rw [tendsto_cofinite_inf_principal_range_iff hinj]
    refine (hfirst h hh.1 hh.2).congr fun m => ?_
    rw [rayBusemann_eq_limBusemann (Ga ω x m) hh.1, ← limBusemann_left_eq hpath hcoalA x]
  · rw [tendsto_cofinite_inf_principal_range_iff hinj]
    have hu' : u ∈ closure (range (D.τ ω)) := hnodes ▸ hu.1
    refine (tendsto_limBusemann_sub_node hω hpath hGa hGb hGm hcoalA hcoalB hcyc' hglob x hfirst
      hgrow hu' hu.2.1).congr fun m => ?_
    rw [← limBusemann_left_eq hpath hcoalA x]

theorem ae_canonicalDiverge_of_excess (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hGm : IsCanonicalFamily P Gm (-a)) {D : VarData} (hD : IsVarParam P Ga Gb D)
    {Ωs : Set Config} (hΩs : ∀ᵐ ω ∂P, ω ∈ Ωs)
    (hexc : ∀ᵐ ω ∂P, ∀ (x : Vertex) (P₁ : List Vertex),
      ω ∈ excessEvent Ωs Gm Ga Gb x P₁ → excessPhi Ga ω x P₁ = ⊤) :
    ∀ᵐ ω ∂P, ω ∈ Ωs ∧ IsMetricConfig ω ∧
      VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)) ∧
      CanonicalDiverge Ga Gb D ω := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have ha := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  obtain ⟨-, hrayA, -, hcoalA⟩ := hGa.1
  obtain ⟨-, hrayB, -, hcoalB⟩ := hGb.1
  obtain ⟨-, hrayM, -, hcoalM⟩ := hGm.1
  filter_upwards [hΩs, ae_isMetricConfig P hP, hrayA, hrayB, hrayM, hcoalA, hcoalB, hcoalM, hGa.2,
    hGm.2, PartA.ae_dir_subset_contactArc P hP μ hμ hGa,
    PartD.ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm,
    ae_gap_exists_interior_global P hP hab hGa hGb, hexc, hD.path]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h1, h2, h15, canonicalDiverge_of_good h2 h1 ha h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    h15⟩

end AhlbergHoffman.A2.PartE
