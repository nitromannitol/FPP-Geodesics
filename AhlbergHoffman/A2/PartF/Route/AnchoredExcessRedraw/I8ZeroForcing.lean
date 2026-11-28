/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.I8ZeroLowering
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMaxOrder

/-!
# Forcing a common prefix by lowering an edge

The deterministic step for the zero-defect regime. A positive saving relative
to a canonical Busemann function forces the lowered ray through the edge.
Uniqueness of finite geodesics then identifies its prefix.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

/-- An edge-avoiding lowered ray has unchanged passage times along its prefixes. -/
theorem passageTime_lowered_eq_of_avoids {ω : Config} {e : Edge} {s : ℝ≥0}
    (hs : s ≤ ω e) {x : Vertex} {h : Ray} (hh : h ∈ rays (PartD.lowerEdge ω e s) x)
    (havoid : ¬ PartD.RayUsesEdge h e) (k : ℕ) :
    passageTime (PartD.lowerEdge ω e s) x (h k) = passageTime ω x (h k) := by
  obtain ⟨π, hπ, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hh k
  have hnot : (e : Sym2 Vertex) ∉ π.edges := by
    intro hmem
    obtain ⟨i, hi, hie⟩ := R418.Trap.exists_getVert_of_mem_edges π hmem
    rw [hagree i (by omega), hagree (i + 1) (by omega)] at hie
    exact havoid ⟨i, hie⟩
  have hπ' : IsGeodesic (Function.update ω e s) π := hπ
  have hπold := PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs hπ' hnot
  rw [← hπ, ← hπold]
  exact PartB.Transfer.walkCost_update_eq_of_not_mem_edges π hnot

/-- A saving relative to the old cocycle forces the lowered coalescing ray through the edge. -/
theorem lowered_ray_uses_of_defect_lt {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω : IsMetricConfig ω) (hs : s ≤ ω e) {x : Vertex} {g h h' : Ray}
    (hg : g ∈ rays ω x) (hh' : h' ∈ rays (PartD.lowerEdge ω e s) x)
    {j : ℕ} (he : s(g j, g (j + 1)) = (e : Sym2 Vertex))
    {B : Vertex → Vertex → ℝ} (hB : IsBusemann ω h B) (hcoal : Coalesce h' h)
    (hsmall : (passageTime ω x (g (j + 1)) : ℝ) - B x (g (j + 1)) < (ω e : ℝ) - s) :
    PartD.RayUsesEdge h' e := by
  by_contra hav
  have hT := PartE.passageTime_update_ray_of_edge hω hs hg he (le_refl (j + 1))
  have hB' : IsBusemann ω h' B := by
    obtain ⟨a, b, hab⟩ := hcoal
    exact R418.IsBusemann.of_coalesce hB ⟨b, a, fun k => (hab k).symm⟩
  have hle : B x (g (j + 1)) ≤ (passageTime ω x (g (j + 1)) : ℝ) - ((ω e : ℝ) - s) := by
    apply le_of_tendsto (hB' x (g (j + 1)))
    exact Eventually.of_forall fun k => by
      have htri := R418.passageTime_tri (PartD.lowerEdge ω e s) x (g (j + 1)) (h' k)
      have hroot := passageTime_lowered_eq_of_avoids hs hh' hav k
      have hlow : (passageTime (PartD.lowerEdge ω e s) (g (j + 1)) (h' k) : ℝ) ≤
          passageTime ω (g (j + 1)) (h' k) := by exact_mod_cast PartD.fusLow_T_le hs _ _
      change (passageTime (PartD.lowerEdge ω e s) x (g (j + 1)) : ℝ) = _ at hT
      rw [hroot] at htri
      linarith only [htri, hT, hlow]
  linarith only [hsmall, hle]

/-- The left-sided ray after lowering has the plus prefix when the old defect vanishes. -/
theorem left_prefix_eq_of_zero_defect {μ : PlaneNorm} {D Q : Set Slope}
    {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω : IsMetricConfig ω) (hω' : IsMetricConfig (PartD.lowerEdge ω e s)) (hs : s ≤ ω e)
    {ρ : Slope} (hacc : ρ ∈ accLeft μ D Q J) (hg : O.Gp ρ ω 0 ∈ rays ω 0)
    (hnet : ∀ q ∈ Q, C.G q (PartD.lowerEdge ω e s) 0 ∈ rays (PartD.lowerEdge ω e s) 0 ∧
      IsBusemann ω (C.G q ω 0) (C.B q ω) ∧
      Coalesce (C.G q (PartD.lowerEdge ω e s) 0) (C.G q ω 0))
    {j m : ℕ} (he : s(O.Gp ρ ω 0 j, O.Gp ρ ω 0 (j + 1)) = (e : Sym2 Vertex))
    (hm : m ≤ j) (hd : 0 < (ω e : ℝ) - s)
    (hzero : (passageTime ω 0 (O.Gp ρ ω 0 (j + 1)) : ℝ) -
      O.Bm ρ ω 0 (O.Gp ρ ω 0 (j + 1)) ≤ 0)
    (hlimB : Tendsto (fun q => C.B q ω 0 (O.Gp ρ ω 0 (j + 1)))
      (leftFilter μ Q J ρ) (𝓝 (O.Bm ρ ω 0 (O.Gp ρ ω 0 (j + 1)))))
    (hlimG : Tendsto (fun q => C.G q (PartD.lowerEdge ω e s) 0)
      (leftFilter μ Q J ρ) (𝓝 (O.Gm ρ (PartD.lowerEdge ω e s) 0))) :
    PartD.pathPrefix (O.Gm ρ (PartD.lowerEdge ω e s) 0) m =
      PartD.pathPrefix (O.Gp ρ ω 0) m := by
  have : (leftFilter μ Q J ρ).NeBot := OneSidedLimitsAux.minMax_leftFilter_neBot hacc
  have hsmall := (tendsto_const_nhds.sub hlimB).eventually
    (gt_mem_nhds (show (passageTime ω 0 (O.Gp ρ ω 0 (j + 1)) : ℝ) -
      O.Bm ρ ω 0 (O.Gp ρ ω 0 (j + 1)) < (ω e : ℝ) - s from hzero.trans_lt hd))
  have hQevent : ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q := by
    exact (eventually_principal.mpr (fun q (hq : q ∈ Q ∩ J.arc μ) => hq.1)).filter_mono inf_le_right
  have hagree : ∀ᶠ q in leftFilter μ Q J ρ, ∀ k ≤ j + 1,
      C.G q (PartD.lowerEdge ω e s) 0 k = O.Gp ρ ω 0 k := by
    filter_upwards [hsmall, hQevent] with q hsmall hq
    obtain ⟨hray, hB, hcoal⟩ := hnet q hq
    have huse := lowered_ray_uses_of_defect_lt hω hs hg hray he hB hcoal hsmall
    exact PartB.Transfer.agreeUpTo_of_update_uses_edge hω hs hω' hg hray he huse
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [PartD.getElem_pathPrefix]
  have hlim := (continuous_apply (i + 1)).tendsto _ |>.comp hlimG
  have hconst : Tendsto (fun q => C.G q (PartD.lowerEdge ω e s) 0 (i + 1))
      (leftFilter μ Q J ρ) (𝓝 (O.Gp ρ ω 0 (i + 1))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hagree] with q hq
    exact (hq (i + 1) (by simp at hi; omega)).symm
  exact tendsto_nhds_unique hlim hconst

end AnchoredExcessRedrawAux
end AhlbergHoffman.A2.PartF
