/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.OrderCore
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.RayFacts
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Strict

/-!
# Ordering of the restricted Busemann increments
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The restricted Busemann function of a site with itself vanishes. -/
theorem IsSiteBusemann.self_eq_zero {ω : Config} {n t : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {b : ℤ → ℤ → ℝ}
    (hb : IsSiteBusemann ω n t g b) (i : ℤ) : b i i = 0 := by
  have := hb.2 i i
  simp only [sub_self] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

/-- If the end of `g` lies below that of `h`, then `b ≤ b'` for `i ≤ j`. -/
theorem busemann_order_aux {ω ω' : Config} {n t : ℤ × ℤ} (hpl : HalfPlanePlanar n t)
    (hag : ∀ e ∈ edgesIn (fwdHalfPlane n t), ω e = ω' e) (hpos : ∀ e : Edge, 0 < ω e)
    {g h : ℕ → ℤ × ℤ} (hgi : Function.Injective g) (hhi : Function.Injective h)
    {b b' : ℤ → ℤ → ℝ}
    (hgadj : ∀ k, grid.Adj (g k) (g (k + 1))) (hhadj : ∀ k, grid.Adj (h k) (h (k + 1)))
    (ns1 : Tendsto (fun k => nCoord n (g k)) atTop atTop)
    (ns2 : Tendsto (fun k => nCoord n (h k)) atTop atTop)
    (hdisj : ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → g i ≠ h j)
    (hb : IsSiteBusemann ω n t g b) (hb' : IsSiteBusemann ω' n t h b')
    (hbel : EndBelow n g h) : ∀ i j : ℤ, i ≤ j → b i j ≤ b' i j := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · rw [hb.self_eq_zero, hb'.self_eq_zero]
  have hcongr : ∀ x y : ℤ × ℤ, passageTimeIn ω' (fwdHalfPlane n t) x y =
      passageTimeIn ω (fwdHalfPlane n t) x y :=
    fun x y => (passageTimeIn_congr (fun e he => (hag e he).symm) x y)
  obtain ⟨N, hN⟩ := hdisj
  refine busemann_le_of_below hpl hpos (f := h) (g := g) hhi hgi hhadj hgadj ns2 ns1
    ⟨N, fun a c ha hc => (hN c a hc ha).symm⟩ hbel hlt ?_ ?_ (hb.2 i j) ?_
  · filter_upwards [hb'.1 i, hb'.1 j] with k h1 h2
    exact ⟨by simpa only [hcongr] using h1, by simpa only [hcongr] using h2⟩
  · filter_upwards [hb.1 i, hb.1 j] with k h1 h2
    exact ⟨h1, h2⟩
  · simpa only [hcongr] using hb'.2 i j

/-- **Ordering of the restricted Busemann increments (conditional on the planar facts).** -/
theorem ae_restricted_busemann_weakly_ordered_of
    (hpl : ∀ {n t : ℤ × ℤ}, IsAxialOrDiagonal n → HalfPlanePlanar n t)
    (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {n : ℤ × ℤ}
    (hn : IsAxialOrDiagonal n) (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (t : ℤ × ℤ) (π : Measure (Config × Config)) (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann p.1 n t (G p.1 0) b →
      IsSiteBusemann p.2 n t (G p.2 0) b' →
      (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j) := by
  have hmet := ae_fst_of_map h1 (ae_isMetricConfig P hP)
  have hmet2 := ae_snd_of_map h2 (ae_isMetricConfig P hP)
  have hties := ae_fst_of_map h1 (ae_walkCost_ne_of_hasNoTies hP.noTies)
  have hnf1 := ae_fst_of_map h1 (ae_nCoord_tendsto_of_canonical P hP hG hμ hpos)
  have hnf2 := ae_snd_of_map h2 (ae_nCoord_tendsto_of_canonical P hP hG hμ hpos)
  have hray1 := ae_fst_of_map h1 hG.1.2.1
  have hray2 := ae_snd_of_map h2 hG.1.2.1
  filter_upwards [hmet, hmet2, hties, hnf1, hnf2, hray1, hray2, hagree] with p hm hm2 ht ns1 ns2 hr1 hr2 hag
    b b' hb hb'
  have hHP := hpl (t := t) hn
  obtain ⟨hgadj, -⟩ := (hr1 0).2
  obtain ⟨hhadj, -⟩ := (hr2 0).2
  have hgi : Function.Injective (G p.1 0) := (Glue.isRay_planar hm.1 (hr1 0).2).injective
  have hhi : Function.Injective (G p.2 0) := (Glue.isRay_planar hm2.1 (hr2 0).2).injective
  by_cases hc : Coalesce (G p.1 0) (G p.2 0)
  · left
    have hcongr : ∀ x y : ℤ × ℤ, passageTimeIn p.2 (fwdHalfPlane n t) x y =
        passageTimeIn p.1 (fwdHalfPlane n t) x y :=
      fun x y => (passageTimeIn_congr (fun e he => (hag e he).symm) x y)
    intro i j _
    have hh : Tendsto (fun k => (passageTimeIn p.1 (fwdHalfPlane n t) (bdrySite n t i)
        (G p.2 0 k)).toReal - (passageTimeIn p.1 (fwdHalfPlane n t) (bdrySite n t j)
        (G p.2 0 k)).toReal) atTop (𝓝 (b' i j)) := by
      simpa only [hcongr] using hb'.2 i j
    have := tendsto_comp_of_coalesce (F := fun v => (passageTimeIn p.1 (fwdHalfPlane n t)
      (bdrySite n t i) v).toReal - (passageTimeIn p.1 (fwdHalfPlane n t) (bdrySite n t j) v).toReal)
      hc hh
    rw [tendsto_nhds_unique (hb.2 i j) this]
  · have hHc : ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → G p.1 0 i ≠ G p.2 0 j := by
      obtain ⟨Ng, hNg⟩ := eventually_atTop.1 (ns1.eventually (eventually_ge_atTop (n.1 * t.1 + n.2 * t.2)))
      obtain ⟨Nh, hNh⟩ := eventually_atTop.1 (ns2.eventually (eventually_ge_atTop (n.1 * t.1 + n.2 * t.2)))
      exact restricted_eventually_disjoint_of_not_coalesce hag hm.1 ht (hr1 0).2 (hr2 0).2 hNg hNh hc
    rcases hHP.total _ _ hgadj hhadj ns1 ns2 hHc with hbel | hbel
    · exact Or.inl (busemann_order_aux hHP hag hm.1 hgi hhi hgadj hhadj ns1 ns2 hHc hb hb' hbel)
    · refine Or.inr (busemann_order_aux hHP (fun e he => (hag e he).symm) hm2.1 hhi hgi hhadj hgadj ns2 ns1
        ?_ hb' hb hbel)
      obtain ⟨N, hN⟩ := hHc
      exact ⟨N, fun a c ha hc' => (hN c a hc' ha).symm⟩

end AhlbergHoffman.A2.PartD
