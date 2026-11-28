/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndSelector
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.SequenceConverges
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.SequenceAux
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.Merger

/-!
# Lemma `lem:collection`, deterministic sequence
Part III, Lemma 2.1 and Section 2 (lem:collection, second paragraph: the deterministic-sequence assertion).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Lemma `lem:collection`, deterministic sequence** (Part III, Lemma 2.1 and Section 2). Let `z_i`
be a deterministic sequence escaping to infinity. If almost surely the differences `T(x, z_i) - T(y, z_i)` converge
at all pairs to a measurable covariant field `b`, then the `b`-tight steps form a covariant coalescing family whose
Busemann function is `b`, and almost surely the geodesics to `z_i` converge in prefixes to it at every site. -/
theorem exists_coalescingFamily_of_tendsto (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (z : ℕ → ℤ × ℤ) (hz : Tendsto (fun i => max |(z i).1| |(z i).2|) atTop atTop)
    (b : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (_hbm : ∀ x y : ℤ × ℤ, Measurable fun ω => b ω x y)
    (hbcov : ∀ᵐ ω ∂P, ∀ w x y : ℤ × ℤ, b (latticeShift w ω) x y = b ω (x + w) (y + w))
    (hlim : ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ,
      Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i)) atTop (𝓝 (b ω x y))) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingFamily P G ∧ ∀ᵐ ω ∂P,
      IsBusemann ω (G ω 0) (b ω) ∧ ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ i in atTop,
        ∃ p : grid.Walk x (z i), IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = G ω x l := by
  classical
  let F : Filter (ℤ × ℤ) := Filter.map z atTop
  have hF : F ≤ cofinite := sequence_map_le_cofinite z hz
  have hFne : F.NeBot := Filter.map_neBot
  let T : ℕ → Set (ℤ × ℤ) := fun j => z '' Ici j
  have hT : F.HasBasis (fun _ : ℕ => True) T := Filter.atTop_basis.map z
  have hTmono : Antitone T := fun i j hij => Set.image_mono (Set.Ici_subset_Ici.2 hij)
  obtain ⟨δ, hδ, hCl⟩ := sequence_ae_levelClosed P hP F T hT hTmono hF
  obtain ⟨H₀, hH₀m, hH₀⟩ := exists_borel_endSelector F T hT hTmono δ hδ
  let c₀ : Σ a : ℤ × ℤ, grid.Walk 0 a := ⟨0, SimpleGraph.Walk.nil⟩
  let G : Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun ω => H₀ c₀ ω
  have hinv : IsTranslationInvariant P := hP.ergodic.1
  have hQ : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ SeqLevelClosed F δ ω ∧
      ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
        atTop (𝓝 (b ω x y)) := by
    filter_upwards [ae_isMetricConfig P hP, hCl, hlim] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hgood := sequence_ae_forall_latticeShift hinv hQ
  have hvalid : ∀ ω : Config, IsMetricConfig ω → SeqLevelClosed F δ ω →
      (∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
        atTop (𝓝 (b ω x y))) →
      IsRepresentedEnd ω (G ω) ∧ ∀ x, Calibrates ω (b ω) (G ω x) := by
    intro ω hω hcl hl
    obtain ⟨hrep, -, ζ, hζ, hjoint⟩ := hH₀ ω hω hcl c₀ (sequence_trivial_feasible hF hω)
    exact ⟨hrep, fun y => sequence_calibrates_of_joint ω z (b ω) hl (G ω) ζ hζ hjoint y⟩
  have hbase : ∀ ω : Config, (∀ w : ℤ × ℤ, IsMetricConfig (latticeShift w ω) ∧
      SeqLevelClosed F δ (latticeShift w ω) ∧
      ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime (latticeShift w ω) x (z i) : ℝ) -
        passageTime (latticeShift w ω) y (z i)) atTop (𝓝 (b (latticeShift w ω) x y))) →
      IsMetricConfig ω ∧ SeqLevelClosed F δ ω ∧
        ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
          atTop (𝓝 (b ω x y)) := by
    intro ω h
    have h0 := h 0
    rwa [latticeShift_zero] at h0
  have hgm : Measurable G :=
    measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun k => hH₀m c₀ y k
  refine ⟨G, ⟨hgm, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hgood] with ω hω x
    obtain ⟨hm0, hc0, hl0⟩ := hbase ω hω
    exact (hvalid ω hm0 hc0 hl0).1.1 x
  · filter_upwards [hgood, hbcov] with ω hω hbc x a
    obtain ⟨hm0, hc0, hl0⟩ := hbase ω hω
    obtain ⟨hma, hca, hla⟩ := hω a
    obtain ⟨hrep0, hcal0⟩ := hvalid ω hm0 hc0 hl0
    obtain ⟨hrepa, hcala⟩ := hvalid (latticeShift a ω) hma hca hla
    exact sequence_covariant_of_calibrated ω a G b hma
      (sequence_isCocycle _ z (b (latticeShift a ω)) hla)
      (sequence_isDominated _ z (b (latticeShift a ω)) hla) hrepa hcala hrep0 hcal0
      (fun x y => hbc a x y) x
  · filter_upwards [hgood] with ω hω x y
    obtain ⟨hm0, hc0, hl0⟩ := hbase ω hω
    exact (hvalid ω hm0 hc0 hl0).1.2 x y
  · filter_upwards [hgood] with ω hω
    obtain ⟨hm0, hc0, hl0⟩ := hbase ω hω
    obtain ⟨hrep0, hcal0⟩ := hvalid ω hm0 hc0 hl0
    have hcoc := sequence_isCocycle ω z (b ω) hl0
    have hdom := sequence_isDominated ω z (b ω) hl0
    refine ⟨(AhlbergHoffman.A2.Faces.calibration_merger ω hm0 (G ω) hrep0 (b ω) hcoc hdom
      hcal0).1, fun x m => ?_⟩
    exact eventually_geodesic_prefix_of_calibrated_end ω hm0 z hz (b ω) hcoc hdom hl0 (G ω)
      hrep0 hcal0 x m

end AhlbergHoffman.A2.Prescribed
