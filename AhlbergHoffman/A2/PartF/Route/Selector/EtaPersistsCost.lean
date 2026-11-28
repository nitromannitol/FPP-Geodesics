/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Selector.EtaPersists
public import AhlbergHoffman.A2.PartE.Infra.Excess.FixedSlope

/-!
# A cocycle gap excludes competitors through a lowered edge

Deterministic ingredients for the persistence of the minimum.
Any walk from `w` to a point `z` calibrated by `b` which visits a point `u`
calibrated from `x` by `a` has excess at least `a(w,x) − b(w,x)`.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace SelectorAux

theorem walkCost_gap_of_mem_support {ω : Config} {a b : Vertex → Vertex → ℝ}
    (ha : IsCocycle a) (hb : IsCocycle b) (hda : IsDominated ω a) (hdb : IsDominated ω b)
    {x w u z : Vertex} (hu : a x u = (passageTime ω x u : ℝ))
    (hz : b w z = (passageTime ω w z : ℝ)) (p : grid.Walk w z) (hup : u ∈ p.support) :
    (passageTime ω w z : ℝ) + (a w x - b w x) ≤ walkCost ω p := by
  have hsplit : (walkCost ω p : ℝ) = walkCost ω (p.takeUntil u hup) +
      walkCost ω (p.dropUntil u hup) := by
    conv_lhs => rw [← SimpleGraph.Walk.take_spec p hup]
    rw [Glue.walkCost_append]
    rfl
  have hleft : (passageTime ω w u : ℝ) ≤ walkCost ω (p.takeUntil u hup) :=
    NNReal.coe_le_coe.mpr (Glue.passageTime_le ω _)
  have hright : (passageTime ω u z : ℝ) ≤ walkCost ω (p.dropUntil u hup) :=
    NNReal.coe_le_coe.mpr (Glue.passageTime_le ω _)
  have h1 := (abs_le.mp (hda w u)).2
  have h2 := (abs_le.mp (hdb u z)).2
  have h3 := (abs_le.mp (hdb x u)).2
  have h4 := ha w x u
  have h5 := hb w x u
  have h6 := hb w u z
  linarith only [hsplit, hleft, hright, h1, h2, h3, h4, h5, h6, hu, hz]

theorem passageTime_lower_eq_of_gap {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (PartD.lowerEdge ω e s)) (hs : s ≤ ω e)
    {a b : Vertex → Vertex → ℝ} (ha : IsCocycle a) (hb : IsCocycle b)
    (hda : IsDominated ω a) (hdb : IsDominated ω b)
    {x w : Vertex} {g η : Ray} (hg : g ∈ rays ω x) (hη : η ∈ rays ω w)
    (htg : TightFor ω a g) (htη : TightFor ω b η)
    (he : PartD.RayUsesEdge g e)
    (hgap : (ω e : ℝ) - s < a w x - b w x) (k : ℕ) :
    passageTime (PartD.lowerEdge ω e s) w (η k) = passageTime ω w (η k) := by
  obtain ⟨i, hi⟩ := he
  have hu : a x (g i) = (passageTime ω x (g i) : ℝ) := by
    simpa only [hg.1] using NonCoalescenceAux.cocycle_eq_passageTime_of_tightFor ha htg i
  have hz : b w (η k) = (passageTime ω w (η k) : ℝ) := by
    simpa only [hη.1] using NonCoalescenceAux.cocycle_eq_passageTime_of_tightFor hb htη k
  obtain ⟨p, hp, _⟩ := hω'.2.2 w (η k)
  have hpath := Glue.isPath_of_isGeodesic hω'.1 hp
  have hmono := PartD.fusLow_T_le hs w (η k)
  by_cases hpe : (e : Sym2 Vertex) ∈ p.edges
  · have hup : g i ∈ p.support := by
      rw [← hi] at hpe
      exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p hpe
    have hcost := walkCost_gap_of_mem_support ha hb hda hdb hu hz p hup
    have hdrop := PartB.Transfer.walkCost_le_update_add hs hpath
    have hp' : (walkCost (Function.update ω e s) p : ℝ) =
        passageTime (PartD.lowerEdge ω e s) w (η k) := congrArg ((↑) : ℝ≥0 → ℝ) hp
    have hmono' := NNReal.coe_le_coe.mpr hmono
    exfalso
    linarith only [hcost, hdrop, hp', hmono', hgap]
  · apply le_antisymm hmono
    have hc := PartB.Transfer.walkCost_update_eq_of_not_mem_edges (ω := ω) (s := s) p hpe
    have hbound := Glue.passageTime_le ω p
    change walkCost (Function.update ω e s) p = _ at hp
    rw [hc] at hp
    exact hbound.trans_eq hp

theorem mem_rays_lower_of_gap {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (PartD.lowerEdge ω e s)) (hs : s ≤ ω e)
    {a b : Vertex → Vertex → ℝ} (ha : IsCocycle a) (hb : IsCocycle b)
    (hda : IsDominated ω a) (hdb : IsDominated ω b)
    {x w : Vertex} {g η : Ray} (hg : g ∈ rays ω x) (hη : η ∈ rays ω w)
    (htg : TightFor ω a g) (htη : TightFor ω b η)
    (he : PartD.RayUsesEdge g e) (hgap : (ω e : ℝ) - s < a w x - b w x) :
    η ∈ rays (PartD.lowerEdge ω e s) w := by
  apply R418.Trap.mem_rays_of_approx
  intro k
  obtain ⟨p, hp, hlen, hagree⟩ := R418.Trap.exists_walk_of_ray hη k
  have hcost : walkCost (PartD.lowerEdge ω e s) p ≤ walkCost ω p :=
    R418.Trap.walkCost_mono (PartD.fusLow_mono hs) p
  have hT := passageTime_lower_eq_of_gap hω' hs ha hb hda hdb hg hη htg htη he hgap k
  have hp' : IsGeodesic (PartD.lowerEdge ω e s) p := by
    apply le_antisymm
    · rw [hT, ← hp]
      exact hcost
    · exact Glue.passageTime_le _ p
  exact ⟨η k, p, hp', hlen.ge, hagree⟩

end SelectorAux

theorem Route.F611 (hF219 : Stmt.F219) (hF220 : Stmt.F220) : Stmt.F611 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ _ _ Ms _
  have hgood := (ae_isMetricConfig P hP).and
    ((hF219 P hP hμ hQ hC hJ hO).and (hF220 P hP hμ hQ hC hJ hO))
  obtain ⟨E, hEae, hE, hgoodE⟩ := hgood.exists_measurable_mem
  refine ⟨E, hE, (mem_ae_iff_prob_eq_one hE).1 hEae, ?_⟩
  intro ω hω ω' hω' x w p ρ n e s hρ _ hprefix _ _ _ hjump _ heq he _ hs hd
  have hcal := (hgoodE ω hω).2.1
  have hgp := hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
    (by simp only [mem_insert_iff, mem_singleton_iff, true_or])
  have hgm := hcal ρ hρ (O.Gm ρ ω, O.Bm ρ ω)
    (by simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true])
  have hgap : (ω e : ℝ) - s < O.Bp ρ ω w x - O.Bm ρ ω w x := by
    have hnonneg : 0 ≤ (ω e : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)
    linarith only [hnonneg, hd, hjump]
  subst ω'
  have hray := SelectorAux.mem_rays_lower_of_gap (hgoodE _ hω').1 hs
    hgp.1 hgm.1 hgp.2.1 hgm.2.1 (hgp.2.2.1 x) (hgm.2.2.1 w)
    (hgp.2.2.2.1 x) (hgm.2.2.2.1 w) he hgap
  have hlabel := ((hgoodE ω hω).2.2 ρ hρ w).2.1.2
  have hlin := PartE.busemannLinearTo_update_of_isRay hs hray.2 hlabel
  refine ⟨hray, hlin, ?_⟩
  rw [← hprefix]
  exact PartD.mem_cyl_pathPrefix hray p.length

end AhlbergHoffman.A2.PartF
