/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Ordered

/-!
# Crossing of restricted rays
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- Basic properties of a restricted ray from a boundary site. -/
theorem restricted_ray_props {ω : Config} {n t : ℤ × ℤ} {Gω : ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : ℤ → ℕ → ℤ × ℤ} (hr : IsRestrictedRays ω n t Gω R)
    (ns : Tendsto (fun k => nCoord n (Gω 0 k)) atTop atTop) (i : ℤ) :
    (∀ k, grid.Adj (R i k) (R i (k + 1))) ∧ Tendsto (fun k => nCoord n (R i k)) atTop atTop ∧
      (∀ k, R i k ∈ fwdHalfPlane n t) ∧ R i 0 = bdrySite n t i ∧ Coalesce (Gω 0) (R i) := by
  obtain ⟨h0, hray, hc, -⟩ := hr i
  exact ⟨hray.adj, tendsto_comp_of_coalesce hc ns, hray.mem, h0, PartA.coalesce_symmetric hc⟩

/-- **Crossing step (conditional on the planar facts).** -/
theorem ae_restricted_rays_cross_of
    (hpl : ∀ {n t : ℤ × ℤ}, IsAxialOrDiagonal n → HalfPlanePlanar n t)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCanonicalFamily P G r) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) (t : ℤ × ℤ)
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ¬ Coalesce (G p.1 0) (G p.2 0) → ∃ σ : Bool, ∀ i j : ℤ, (if σ then i < j else j < i) →
      ∃ a b, R p.1 i a = R p.2 j b := by
  have hmet := ae_fst_of_map h1 (ae_isMetricConfig P hP)
  have hmet2 := ae_snd_of_map h2 (ae_isMetricConfig P hP)
  have hties := ae_fst_of_map h1 (ae_walkCost_ne_of_hasNoTies hP.noTies)
  have hnf1 := ae_fst_of_map h1 (ae_nCoord_tendsto_of_canonical P hP hG hμ hpos)
  have hnf2 := ae_snd_of_map h2 (ae_nCoord_tendsto_of_canonical P hP hG hμ hpos)
  have hray1 := ae_fst_of_map h1 hG.1.2.1
  have hray2 := ae_snd_of_map h2 hG.1.2.1
  have hR1 := ae_fst_of_map h1 hR.2.1
  have hR2 := ae_snd_of_map h2 hR.2.1
  filter_upwards [hmet, hmet2, hties, hnf1, hnf2, hray1, hray2, hR1, hR2, hagree] with p hm hm2 ht ns1 ns2
    hr1 hr2 hRR1 hRR2 hag hnc
  have hHP := hpl (t := t) hn
  obtain ⟨hgadj, -⟩ := (hr1 0).2
  obtain ⟨hhadj, -⟩ := (hr2 0).2
  have hHc : ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → G p.1 0 i ≠ G p.2 0 j := by
    obtain ⟨Ng, hNg⟩ := eventually_atTop.1 (ns1.eventually (eventually_ge_atTop (n.1 * t.1 + n.2 * t.2)))
    obtain ⟨Nh, hNh⟩ := eventually_atTop.1 (ns2.eventually (eventually_ge_atTop (n.1 * t.1 + n.2 * t.2)))
    exact restricted_eventually_disjoint_of_not_coalesce hag hm.1 ht (hr1 0).2 (hr2 0).2 hNg hNh hnc
  -- the walk consisting of the boundary site only
  have hnil : ∀ (m : ℤ → ℕ → ℤ × ℤ) (i : ℤ), m i 0 = bdrySite n t i →
      ∃ P : grid.Walk (bdrySite n t i) (m i 0), P.support = [bdrySite n t i] ∧ P.IsPath :=
    fun m i h0 => ⟨(SimpleGraph.Walk.nil : grid.Walk (bdrySite n t i) (bdrySite n t i)).copy rfl
      h0.symm, by simp, by
        rw [SimpleGraph.Walk.isPath_def]; simp⟩
  have hdiagN : ∀ i : ℤ, (n.1 ≠ 0 ∧ n.2 ≠ 0) → n.1 * t.1 + n.2 * t.2 < nCoord n (bdrySite n t i) :=
    fun i hd => nCoord_bdrySite_diag_gt hn hd t i
  rcases hHP.total _ _ hgadj hhadj ns1 ns2 hHc with hbel | hbel
  · -- the end of `G p.1 0` lies below that of `G p.2 0`: use the side `j < i`
    refine ⟨false, fun i j hji => ?_⟩
    simp only [Bool.false_eq_true, ite_false] at hji
    obtain ⟨af, tf, mf, z0f, cf⟩ := restricted_ray_props hRR2 ns2 j
    obtain ⟨ag, tg, mg, z0g, cg⟩ := restricted_ray_props hRR1 ns1 i
    have injf : Function.Injective (R p.2 j) :=
      (hRR2 j).2.1.injective hm2.1
    have injg : Function.Injective (R p.1 i) := (hRR1 i).2.1.injective hm.1
    obtain ⟨Pw, hPw, hPwp⟩ := hnil (R p.2) j z0f
    obtain ⟨Qw, hQw, hQwp⟩ := hnil (R p.1) i z0g
    have hbel' : EndBelow n (R p.1 i) (R p.2 j) :=
      (hHP.congr_right _ _ _ hhadj ns2 cf).1
        ((hHP.congr_left _ _ _ hgadj ns1 cg).1 hbel)
    obtain ⟨v, hvP, hvQ⟩ := hHP.cross j i hji (R p.2 j) (R p.1 i) 0 0 Pw Qw hPwp hQwp injf injg
      (fun hd => by rw [z0f]; exact hdiagN j hd) (fun hd => by rw [z0g]; exact hdiagN i hd) af ag tf tg
      (by rw [hPw]; intro w hw; rw [List.mem_singleton.1 hw, ← z0f]; exact mf 0)
      (by rw [hQw]; intro w hw; rw [List.mem_singleton.1 hw, ← z0g]; exact mg 0)
      (fun m _ => mf m) (fun m _ => mg m) hbel'
    have e1 : ∃ a, R p.2 j a = v := by
      rcases hvP with hvP | ⟨m, -, hm'⟩
      · rw [hPw, List.mem_singleton] at hvP; exact ⟨0, by rw [z0f, hvP]⟩
      · exact ⟨m, hm'⟩
    have e2 : ∃ b, R p.1 i b = v := by
      rcases hvQ with hvQ | ⟨m, -, hm'⟩
      · rw [hQw, List.mem_singleton] at hvQ; exact ⟨0, by rw [z0g, hvQ]⟩
      · exact ⟨m, hm'⟩
    obtain ⟨a, ha⟩ := e1
    obtain ⟨b, hb⟩ := e2
    exact ⟨b, a, hb.trans ha.symm⟩
  · -- the end of `G p.2 0` lies below that of `G p.1 0`: use the side `i < j`
    refine ⟨true, fun i j hij => ?_⟩
    simp only [ite_true] at hij
    obtain ⟨af, tf, mf, z0f, cf⟩ := restricted_ray_props hRR1 ns1 i
    obtain ⟨ag, tg, mg, z0g, cg⟩ := restricted_ray_props hRR2 ns2 j
    have injf : Function.Injective (R p.1 i) := (hRR1 i).2.1.injective hm.1
    have injg : Function.Injective (R p.2 j) :=
      (hRR2 j).2.1.injective hm2.1
    obtain ⟨Pw, hPw, hPwp⟩ := hnil (R p.1) i z0f
    obtain ⟨Qw, hQw, hQwp⟩ := hnil (R p.2) j z0g
    have hbel' : EndBelow n (R p.2 j) (R p.1 i) :=
      (hHP.congr_right _ _ _ hgadj ns1 cf).1
        ((hHP.congr_left _ _ _ hhadj ns2 cg).1 hbel)
    obtain ⟨v, hvP, hvQ⟩ := hHP.cross i j hij (R p.1 i) (R p.2 j) 0 0 Pw Qw hPwp hQwp injf injg
      (fun hd => by rw [z0f]; exact hdiagN i hd) (fun hd => by rw [z0g]; exact hdiagN j hd) af ag tf tg
      (by rw [hPw]; intro w hw; rw [List.mem_singleton.1 hw, ← z0f]; exact mf 0)
      (by rw [hQw]; intro w hw; rw [List.mem_singleton.1 hw, ← z0g]; exact mg 0)
      (fun m _ => mf m) (fun m _ => mg m) hbel'
    have e1 : ∃ a, R p.1 i a = v := by
      rcases hvP with hvP | ⟨m, -, hm'⟩
      · rw [hPw, List.mem_singleton] at hvP; exact ⟨0, by rw [z0f, hvP]⟩
      · exact ⟨m, hm'⟩
    have e2 : ∃ b, R p.2 j b = v := by
      rcases hvQ with hvQ | ⟨m, -, hm'⟩
      · rw [hQw, List.mem_singleton] at hvQ; exact ⟨0, by rw [z0g, hvQ]⟩
      · exact ⟨m, hm'⟩
    obtain ⟨a, ha⟩ := e1
    obtain ⟨b, hb⟩ := e2
    exact ⟨a, b, ha.trans hb.symm⟩

end AhlbergHoffman.A2.PartD
