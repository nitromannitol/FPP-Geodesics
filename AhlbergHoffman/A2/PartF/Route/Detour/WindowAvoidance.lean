/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Detour.CutLowering

/-!
# Pulling back a detour that avoids the lowered edge

An avoiding bigeodesic and its slope survive raising
the edge back. Simple competitors change cost by at most the weight drop.
-/
@[expose] public section
open Set Filter
open scoped NNReal Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartD
namespace DetourAux

/-- Linearity survives restoring a lowered edge when the ray remains geodesic. -/
theorem busemannLinearTo_restore {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    {g : ℕ → Vertex} {ρ : Slope} (hg : IsRay ω g)
    (hlin : BusemannLinearTo (lowerEdge ω e s) g ρ) : BusemannLinearTo ω g ρ := by
  obtain ⟨B, hB, hlim⟩ := hlin
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann ω hg
  refine ⟨B', hB', ?_⟩
  let d : ℝ := (ω e : ℝ) - s
  have hdiff : ∀ y, |B' 0 y - B 0 y| ≤ d := by
    intro y
    have hbd : ∀ k, |((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k)) -
        ((passageTime (lowerEdge ω e s) 0 (g k) : ℝ) -
          passageTime (lowerEdge ω e s) y (g k))| ≤ d := by
      intro k
      have h1 : (passageTime (lowerEdge ω e s) 0 (g k) : ℝ) ≤ passageTime ω 0 (g k) :=
        NNReal.coe_le_coe.mpr (fusLow_T_le hs 0 (g k))
      have h2 : (passageTime (lowerEdge ω e s) y (g k) : ℝ) ≤ passageTime ω y (g k) :=
        NNReal.coe_le_coe.mpr (fusLow_T_le hs y (g k))
      have h3 := fusLow_T_ge hs 0 (g k)
      have h4 := fusLow_T_ge hs y (g k)
      dsimp [d]
      rw [abs_le]
      constructor <;> linarith only [h1, h2, h3, h4]
    exact le_of_tendsto ((continuous_abs.tendsto _).comp ((hB' 0 y).sub (hB 0 y)))
      (Eventually.of_forall fun k => hbd k)
  have hnorm := Shape.tendsto_norm_toPlane_cofinite
  have hsmall : Tendsto (fun y : Vertex => d / ‖toPlane y‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  have hup : Tendsto (fun y : Vertex => |B 0 y - ρ (toPlane y)| / ‖toPlane y‖ +
      d / ‖toPlane y‖) cofinite (𝓝 0) := by simpa only [add_zero] using hlim.add hsmall
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hup
  filter_upwards [tendsto_atTop.1 hnorm 1] with y hy
  have hpos : 0 < ‖toPlane y‖ := by linarith
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  have htri := abs_sub_le (B' 0 y) (B 0 y) (ρ (toPlane y))
  linarith only [htri, hdiff y]

/-- A bigeodesic avoiding the changed edge is a bigeodesic before the lowering. -/
theorem bigeodesic_restore_of_avoid {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    {q : ℤ → Vertex} (hq : IsBigeodesic (lowerEdge ω e s) q) (havoid : ¬ UsesEdge q e) :
    IsBigeodesic ω q := by
  intro a
  have hr : (fun k : ℕ => q (a + k)) ∈ rays (lowerEdge ω e s) (q a) := ⟨by simp, hq a⟩
  exact (fusLow_mem_rays_of_avoid hs hr (by
    rintro ⟨k, hk⟩
    exact havoid ⟨a + k, by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hk⟩)).2

/-- All segment costs agree when the bigeodesic avoids the changed edge. -/
theorem segmentTime_restore_of_avoid {ω : Config} {e : Edge} {s : ℝ≥0}
    {q : ℤ → Vertex} (hq : IsBigeodesic ω q) (hq' : IsBigeodesic (lowerEdge ω e s) q)
    (havoid : ¬ UsesEdge q e) (r t : ℕ) :
    segmentTime (lowerEdge ω e s) q hq' r t = segmentTime ω q hq r t := by
  unfold segmentTime
  apply Finset.sum_congr rfl
  intro i hi
  have hne : (⟨s(q i, q (i + 1)), adj_of_isBigeodesic hq' i⟩ : Edge) ≠ e :=
    fun he => havoid ⟨i, congrArg Subtype.val he⟩
  simp only [fusLow_lowerEdge_eq, Function.update_of_ne hne]

/-- Bounds for a detour infimum when its reference path avoids the changed edge. -/
theorem detourCost_restore_bounds {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    {q : ℤ → Vertex} (hq : IsBigeodesic ω q) (hq' : IsBigeodesic (lowerEdge ω e s) q)
    (havoid : ¬ UsesEdge q e) {k m : ℕ} (hm : k < m) :
    detourCost (lowerEdge ω e s) q hq' k m hm ≤ detourCost ω q hq k m hm ∧
    detourCost ω q hq k m hm ≤ detourCost (lowerEdge ω e s) q hq' k m hm +
      (((ω e : ℝ) - s : ℝ) : EReal) := by
  constructor
  · unfold detourCost
    apply iInf_mono
    intro r
    apply iInf_mono
    intro t
    apply iInf_mono
    intro ht
    apply iInf_mono
    intro π
    apply iInf_mono
    intro hp
    apply iInf_mono
    intro hd
    rw [segmentTime_restore_of_avoid hq hq' havoid]
    apply EReal.coe_le_coe_iff.mpr
    have hcost := R418.Trap.walkCost_mono (fusLow_mono hs) π
    exact sub_le_sub_right (NNReal.coe_le_coe.mpr hcost) _
  · unfold detourCost
    simp only [← ereal_iInf_add_real]
    apply iInf_mono
    intro r
    apply iInf_mono
    intro t
    apply iInf_mono
    intro ht
    apply iInf_mono
    intro π
    apply iInf_mono
    intro hp
    apply iInf_mono
    intro hd
    rw [segmentTime_restore_of_avoid hq hq' havoid, ← EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    have hcost := PartB.Transfer.walkCost_le_update_add hs hp
    change (walkCost ω π : ℝ) ≤ walkCost (lowerEdge ω e s) π + ((ω e : ℝ) - s) at hcost
    linarith only [hcost]

/-- The same bounded perturbation estimate holds for the supremum over lengths. -/
theorem detourInfty_restore_bounds {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    {q : ℤ → Vertex} (hq : IsBigeodesic ω q) (hq' : IsBigeodesic (lowerEdge ω e s) q)
    (havoid : ¬ UsesEdge q e) (k : ℕ) :
    detourInfty (lowerEdge ω e s) q hq' k ≤ detourInfty ω q hq k ∧
    detourInfty ω q hq k ≤ detourInfty (lowerEdge ω e s) q hq' k +
      (((ω e : ℝ) - s : ℝ) : EReal) := by
  constructor
  · exact iSup₂_mono fun m hm => (detourCost_restore_bounds hs hq hq' havoid hm).1
  · apply iSup₂_le
    intro m hm
    exact (detourCost_restore_bounds hs hq hq' havoid hm).2.trans
      (add_le_add (detourCost_le_detourInfty hm) le_rfl)

end DetourAux

/-- An out-selection above the original finite-detour supremum uses the lowered edge. -/
theorem Route.F418 : Stmt.F418 := by
  intro I Pstar M δ₀ ω e s hs hD q hq h1 h2
  by_contra havoid
  have hbi' := Qbi.isBigeodesic hq
  have hbi := DetourAux.bigeodesic_restore_of_avoid hs hbi' havoid
  have hqold : q ∈ Qbi ω 0 I Pstar := by
    refine ⟨hq.1, hq.2.1, hbi, ?_, hq.2.2.2.2⟩
    obtain ⟨ρ, hρ, hlin⟩ := hq.2.2.2.1
    refine ⟨ρ, hρ, DetourAux.busemannLinearTo_restore hs ?_ hlin⟩
    simpa only [zero_add] using hbi 0
  obtain ⟨hle, hbound⟩ := DetourAux.detourInfty_restore_bounds hs hbi hbi' havoid Pstar.length
  have hfinite : detourInfty ω q hbi Pstar.length < ⊤ := by
    apply hbound.trans_lt
    exact EReal.add_lt_top (ne_of_lt h2) (EReal.coe_ne_top _)
  have hmax : detourInfty ω q hbi Pstar.length ≤ detourMax ω 0 I Pstar :=
    le_sSup ⟨q, hqold, rfl, hfinite⟩
  exact (not_lt_of_ge (hle.trans hmax)) (hD.trans h1)

end AhlbergHoffman.A2.PartF
