/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.NonCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost
public import AhlbergHoffman.A2.Core.Metric

/-!
# The finite maximal detour bound

Increasing the initial index enlarges the competitor class.
The bound on the maximal detour therefore applies at the length of the prescribed prefix.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace NoExtremalAux

/-- Increasing the initial index can only decrease a finite detour cost. -/
theorem detourCost_antitone_start {ω : Config} {q : ℤ → Vertex}
    (hq : IsBigeodesic ω q) {k l m : ℕ} (hkl : k ≤ l) (hlm : l < m) :
    detourCost ω q hq l m hlm ≤ detourCost ω q hq k m (hkl.trans_lt hlm) := by
  unfold detourCost
  refine le_iInf fun r => le_iInf fun s => le_iInf fun hs =>
    le_iInf fun π => le_iInf fun hπ => le_iInf fun hd => ?_
  have hsub : segEdges (fun n : ℕ => q n) l m ⊆ segEdges (fun n : ℕ => q n) k m := by
    rintro e ⟨i, hi, him, he⟩
    exact ⟨i, hkl.trans hi, him, he⟩
  have hd' : Disjoint {e | e ∈ π.edges} (segEdges (fun n : ℕ => q n) l m) :=
    hd.mono_right hsub
  exact (iInf_le _ r).trans ((iInf_le _ s).trans ((iInf_le _ hs).trans
    ((iInf_le _ π).trans ((iInf_le _ hπ).trans (iInf_le _ hd')))))

/-- The limiting detour cost is also nonincreasing in the initial index. -/
theorem detourInfty_antitone_start {ω : Config} {q : ℤ → Vertex}
    (hq : IsBigeodesic ω q) {k l : ℕ} (hkl : k ≤ l) :
    detourInfty ω q hq l ≤ detourInfty ω q hq k := by
  refine iSup₂_le fun m hm => ?_
  exact (detourCost_antitone_start hq hkl hm).trans
    (detourCost_le_detourInfty (hkl.trans_lt hm))

end NoExtremalAux

/-- The nonempty family has a nonnegative, uniformly finite maximal detour cost. -/
theorem Route.F527 (hF457 : Stmt.F457) (hF401 : Stmt.F401) : Stmt.F527 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF457 P hP hμ hQ hC hJ hO, ae_isMetricConfig P hP] with ω h457 hω
  intro ρ hρ x₁ x₂ hlt α β Ps _ _ hne hforward hlast
  obtain ⟨G, hG, -⟩ := hω.2.2 x₂ x₁
  have hGp := Glue.isPath_of_isGeodesic hω.1 hG
  obtain ⟨i, hi, hia, hiPs⟩ := hlast G hGp hG
  have hbound : ∀ q (hq : q ∈ Qbi ω x₂ (J.openBin μ α β) Ps),
      detourInfty ω q (Qbi.isBigeodesic hq) Ps.length ≤
        ((4 * (passageTime ω x₁ x₂ : ℝ) : ℝ) : EReal) := by
    intro q hq
    exact (NoExtremalAux.detourInfty_antitone_start (Qbi.isBigeodesic hq) hiPs.le).trans
      (h457 ρ hρ x₁ x₂ hlt G hGp hG (i + 1) i rfl hi hia q
        (Qbi.isBigeodesic hq) hq.2.1 hq.1 (hforward q hq))
  have hfinite : ∀ q (hq : q ∈ Qbi ω x₂ (J.openBin μ α β) Ps),
      detourInfty ω q (Qbi.isBigeodesic hq) Ps.length < ⊤ :=
    fun q hq => (hbound q hq).trans_lt (EReal.coe_lt_top _)
  constructor
  · obtain ⟨q, hq⟩ := hne
    exact (hF401 ω).1 q (Qbi.isBigeodesic hq) Ps.length |>.trans
      (le_sSup ⟨q, hq, rfl, hfinite q hq⟩)
  · refine sSup_le fun d hd => ?_
    obtain ⟨q, hq, rfl, -⟩ := hd
    exact hbound q hq

end AhlbergHoffman.A2.PartF
