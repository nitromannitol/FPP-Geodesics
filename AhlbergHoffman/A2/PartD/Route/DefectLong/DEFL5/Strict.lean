/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.StrictCore
public import AhlbergHoffman.A2.Core.Metric

/-!
# The strict comparison in `T_H`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- Almost sure properties of `P` pull back to the first marginal of a coupling. -/
theorem ae_fst_of_map {P : Measure Config} {π : Measure (Config × Config)}
    (h1 : π.map Prod.fst = P) {q : Config → Prop} (h : ∀ᵐ ω ∂P, q ω) : ∀ᵐ p ∂π, q p.1 := by
  rw [← h1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- Almost sure properties of `P` pull back to the second marginal of a coupling. -/
theorem ae_snd_of_map {P : Measure Config} {π : Measure (Config × Config)}
    (h2 : π.map Prod.snd = P) {q : Config → Prop} (h : ∀ᵐ ω ∂P, q ω) : ∀ᵐ p ∂π, q p.2 := by
  rw [← h2] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- **Strict comparison in the restricted metric.** -/
theorem ae_restricted_strict_compare_proof (P : Measure Config) [IsProbabilityMeasure P] {n : ℤ × ℤ}
    (t : ℤ × ℤ) (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {R : Config → ℤ → ℕ → ℤ × ℤ} (hR : IsRestrictedRayFamily P n t G R) (π : Measure (Config × Config))
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = P)
    (hagree : ∀ᵐ p ∂π, ∀ e ∈ edgesIn (fwdHalfPlane n t), p.1 e = p.2 e) :
    ∀ᵐ p ∂π, ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann p.1 n t (G p.1 0) b →
      IsSiteBusemann p.2 n t (G p.2 0) b' → ∀ i j : ℤ, (∃ a c, R p.1 i a = R p.2 j c) →
      0 < b i j - b' i j ∨
        ∃ z, z ∈ range (R p.1 i) ∧ z ∈ range (R p.1 j) ∧ z ∈ range (R p.2 i) ∧ z ∈ range (R p.2 j) := by
  have hmet := ae_fst_of_map h1 (ae_isMetricConfig P hP)
  have hties := ae_fst_of_map h1 (ae_walkCost_ne_of_hasNoTies hP.noTies)
  have hR1 := ae_fst_of_map h1 hR.2.1
  have hR2 := ae_snd_of_map h2 hR.2.1
  filter_upwards [hmet, hties, hR1, hR2, hagree] with p hm ht hr1 hr2 hag b b' hb hb' i j ⟨a, c, hac⟩
  set H := fwdHalfPlane n t with hH
  have hpos : ∀ e : Edge, 0 < p.1 e := hm.1
  have hne : ∀ (u v : ℤ × ℤ) (p' q : grid.Walk u v), p'.IsPath → q.IsPath → p' ≠ q →
      walkCost p.1 p' ≠ walkCost p.1 q := fun u v p' q a b c => ht u v p' q a b c
  obtain ⟨hx0, hAxr, hAxc, -⟩ := hr1 i
  obtain ⟨hy0, hAyr, hAyc, -⟩ := hr1 j
  obtain ⟨hx0', hHxr, hHxc, -⟩ := hr2 i
  obtain ⟨hy0', hHyr, hHyc, -⟩ := hr2 j
  have hHxr' := hHxr.of_agree (fun e he => (hag e he).symm)
  have hHyr' := hHyr.of_agree (fun e he => (hag e he).symm)
  have hcongr : ∀ x y : ℤ × ℤ, passageTimeIn p.2 H x y = passageTimeIn p.1 H x y :=
    fun x y => (passageTimeIn_congr (fun e he => (hag e he).symm) x y)
  have hBA := tendsto_comp_of_coalesce (F := fun v => (passageTimeIn p.1 H (bdrySite n t i) v).toReal -
    (passageTimeIn p.1 H (bdrySite n t j) v).toReal) hAxc (hb.2 i j)
  have hBH0 := tendsto_comp_of_coalesce (F := fun v => (passageTimeIn p.2 H (bdrySite n t i) v).toReal -
    (passageTimeIn p.2 H (bdrySite n t j) v).toReal) hHxc (hb'.2 i j)
  have hBH : Tendsto (fun k => (passageTimeIn p.1 H (bdrySite n t i) (R p.2 i k)).toReal -
      (passageTimeIn p.1 H (bdrySite n t j) (R p.2 i k)).toReal) atTop (𝓝 (b' i j)) := by
    simpa only [hcongr] using hBH0
  have hA : Coalesce (R p.1 i) (R p.1 j) :=
    PartA.coalesce_trans hAxc (PartA.coalesce_symmetric hAyc)
  have hHc : Coalesce (R p.2 i) (R p.2 j) :=
    PartA.coalesce_trans hHxc (PartA.coalesce_symmetric hHyc)
  rcases restricted_strict_compare_core hpos hne hAxr hAyr hHxr' hHyr' hx0 hy0 hx0' hy0' hA hHc
    hBA hBH hac with h | ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
  · exact Or.inl h
  · refine Or.inr ⟨R p.1 i a, ⟨a, rfl⟩, ⟨m1, hm1⟩, ⟨m2, hm2⟩, ⟨c, hac.symm⟩⟩

end AhlbergHoffman.A2.PartD
