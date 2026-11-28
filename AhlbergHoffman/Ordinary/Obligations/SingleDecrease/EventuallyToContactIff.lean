/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Theorem
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tails of the terminal filter

Source: Part I, Section 9 (the tails U_j(K) = {|z| ≥ j, dist(ẑ, K) < 1/j} form a basis of z → K; countable tests).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Tails of the terminal filter** (Part I, Section 9). For a nonempty compact set `K`, a property holds for all
terminals `z → K` if and only if it holds on some tail `{|z| ≥ j, dist(ẑ, K) < 1/(j + 1)}`. -/
theorem eventually_toContact_iff {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (p : ℤ × ℤ → Prop) :
    (∀ᶠ z in toContact K, p z) ↔ ∃ j : ℕ, ∀ z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane z‖ →
      Metric.infDist (unitDir z) K < 1 / ((j : ℝ) + 1) → p z := by
  constructor
  · intro h
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.eventually_inf.1 h
    obtain ⟨N, hN, hNt⟩ := mem_comap.1 ht
    obtain ⟨U, hUo, hKU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
    obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hUo hKU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hfin : (((fun z : ℤ × ℤ => ‖toPlane z‖) '' {z | z ∉ s}).Finite) :=
      (Filter.eventually_cofinite.1 hs).image _
    obtain ⟨R, hR⟩ := hfin.bddAbove
    obtain ⟨m, hm⟩ := exists_nat_ge (R + 1)
    refine ⟨max n m, fun z hz1 hz2 => hst z ⟨?_, ?_⟩⟩
    · by_contra hzs
      have : ‖toPlane z‖ ≤ R := hR ⟨z, hzs, rfl⟩
      have hm' : (m : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_right n m
      linarith
    · refine hNt (hUN (hthick ?_))
      rw [Metric.mem_thickening_iff_infDist_lt hne]
      refine lt_of_lt_of_le hz2 (le_trans ?_ hn.le)
      have hn' : (n : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast le_max_left n m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · rintro ⟨j, hj⟩
    have h1 : ∀ᶠ z in cofinite, (j : ℝ) ≤ ‖toPlane z‖ :=
      Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop (j : ℝ))
    have hopen : IsOpen {u : Plane | Metric.infDist u K < 1 / ((j : ℝ) + 1)} :=
      isOpen_lt (Metric.continuous_infDist_pt K) continuous_const
    have hsub : K ⊆ {u : Plane | Metric.infDist u K < 1 / ((j : ℝ) + 1)} := fun u hu => by
      show Metric.infDist u K < 1 / ((j : ℝ) + 1)
      rw [Metric.infDist_zero_of_mem hu]
      positivity
    have h2 : ∀ᶠ z in comap unitDir (𝓝ˢ K), Metric.infDist (unitDir z) K < 1 / ((j : ℝ) + 1) :=
      (tendsto_comap (f := unitDir) (x := 𝓝ˢ K)).eventually (hopen.mem_nhdsSet.2 hsub)
    exact (h1.filter_mono inf_le_left).and (h2.filter_mono inf_le_right) |>.mono fun z hz =>
      hj z hz.1 hz.2

end AhlbergHoffman.Ordinary
