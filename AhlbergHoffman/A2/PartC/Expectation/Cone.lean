/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.BracketAux.Measurability
public import AhlbergHoffman.A2.PartC.Obligations.Wedge
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-! # A measurable cone cutoff for the midpoint wedges

The cutoff is expressed by the existing countable finite-walk tests. It
depends on the rooted rays and their prescribed direction arc, before
any translated marked points are chosen.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem expectation_ae_exists_cone_radius
    (P : Measure Config) (a b e : Config → ℕ → ℤ × ℤ)
    {ξ : ℤ × ℤ} {A : Set Plane} {a₀ : Plane} (ha₀ : a₀ ∈ A)
    (hAs : A ⊆ Metric.sphere (0 : Plane) 1) (hAc : IsCompact A) (hAk : IsConnected A)
    {c : ℝ} (hc : 0 < c) (hmargin : ∀ z ∈ A, 2 * c < bracketPairing ξ z)
    (hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧
      e ω ∈ rays ω 0 ∧ (a ω = b ω ∨ EndsCCW (b ω) (e ω) (a ω)) ∧
      dir (a ω) ⊆ A ∧ dir (b ω) ⊆ A ∧ Disjoint (dir (e ω)) A) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ω ∈ bracketConeGoodSet a b ξ A a₀ c n := by
  filter_upwards [hgood] with ω hg
  rcases hg with ⟨hω, ha, hb, he, hext, hda, hdb, hde⟩
  obtain ⟨d, hd⟩ := R418.Sector.dir_nonempty (Glue.isRay_planar hω.1 he.2).tendsto_cofinite
  have hdA : d ∉ A := fun hA => Set.disjoint_left.mp hde hd hA
  obtain ⟨q, r, hNo, hNc, hAN, hdN, hpair⟩ :=
    exists_rational_bracket_neighborhood ha₀ hc hAs hAc hAk hmargin
      (InnerCone.dir_subset_sphere (e ω) hd) hdA
  let N : Set Plane := bracketConeRegion a₀ (q, r)
  have hCand : (q, r) ∈ bracketConeCandidates ξ A a₀ c := by
    refine ⟨hAN, ?_⟩
    intro z hz hn
    exact hpair z hz hn
  have hrad : ∃ R : ℝ, ∀ z, ω ∈ bracketWedgeTest a b z →
      R < ‖toPlane z‖ → unitDir z ∈ N := by
    rcases hext with heq | hext
    · obtain ⟨R, hR⟩ := exists_radius_rayRange_direction hω ha N hNo (hda.trans hAN)
      exact ⟨R, fun z hz hzn => hR z ((mem_bracketWedgeTest_iff_range hω heq).mp hz) hzn⟩
    · obtain ⟨R, hR⟩ := exists_wedge_dir_mem hω ha hb he hext hNo hNc
        (hda.trans hAN) (hdb.trans hAN) ⟨d, hd, hdN⟩
      refine ⟨R, fun z hz hzn => ?_⟩
      have hzw := (mem_bracketWedgeTest_iff_wedge hω ha hb he (Or.inr hext) z).mp hz
      simpa only [N, bracketConeRegion, sub_zero] using
        hR z hzw (by simpa only [sub_zero] using hzn)
  obtain ⟨R, hR⟩ := hrad
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, Set.mem_iUnion.mpr ⟨⟨(q, r), hCand⟩, ?_⟩⟩
  exact fun z hz hmem => hR z hmem (hn.trans hz)

theorem expectation_exists_cone_cutoff
    (P : Measure Config) [IsProbabilityMeasure P]
    (a b e : Config → ℕ → ℤ × ℤ)
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    {ξ : ℤ × ℤ} {A : Set Plane}
    (hAs : A ⊆ Metric.sphere (0 : Plane) 1) (hAc : IsCompact A) (hAk : IsConnected A)
    (hpair : ∀ z ∈ A, 0 < bracketPairing ξ z)
    (hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧
      e ω ∈ rays ω 0 ∧ (a ω = b ω ∨ EndsCCW (b ω) (e ω) (a ω)) ∧
      dir (a ω) ⊆ A ∧ dir (b ω) ⊆ A ∧ Disjoint (dir (e ω)) A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ Q : Set Config,
      MeasurableSet Q ∧ P Qᶜ ≤ ε ∧ ∀ ω ∈ Q, ∀ z : ℤ × ℤ,
        ω ∈ bracketWedgeTest a b z → (ℓ : ℝ) ≤ ‖toPlane z‖ →
          c * ‖toPlane z‖ < (dotZ ξ z : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := hAk.nonempty
  obtain ⟨c, hc, hmargin⟩ := exists_bracket_margin hAc hAk hpair
  have hAE := expectation_ae_exists_cone_radius P a b e ha₀ hAs hAc hAk hc hmargin hgood
  have hlim := tendsto_measure_compl_bracketConeGoodSet P ha hb ξ A a₀ c hAE
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hlim ε hε).exists
  refine ⟨c, hc, n + 1, Nat.succ_pos n,
    bracketConeGoodSet a b ξ A a₀ c n,
    measurableSet_bracketConeGoodSet ha hb ξ A a₀ c n, hn, ?_⟩
  intro ω hω z hmem hz
  have hzn : (n : ℝ) < ‖toPlane z‖ := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hz
  have hzpos : 0 < ‖toPlane z‖ := lt_of_le_of_lt (Nat.cast_nonneg n) hzn
  have hz0 : z ≠ 0 := by
    intro heq
    simp only [heq, Shape.toPlane_zero, norm_zero, lt_self_iff_false] at hzpos
  obtain ⟨_, _, hpairz⟩ := exists_pairing_of_mem_bracketConeGoodSet hω
    (R418.Sector.norm_unitDir hz0) hmem hzn
  exact dotZ_lt_of_bracketPairing_unitDir_gt hzpos hpairz

end AhlbergHoffman.A2.PartC
