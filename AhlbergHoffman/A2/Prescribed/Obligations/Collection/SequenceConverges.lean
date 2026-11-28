/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.SequenceCalibrated
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.Merger

/-!
# Convergence of the whole sequence to the calibrated end
Part III, Section 2 (lem:collection: "Compactness gives convergence of the entire list at every root").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Convergence of the whole sequence to the calibrated end** (Part III, Section 2). Let `H` be an end represented at every vertex
whose representatives are calibrated by a dominated additive field `b` which is the limit of the differences `T(x, z_i) - T(y, z_i)`
along a sequence `z_i` escaping to infinity. Then for every start `x` and depth `m`, the geodesics from `x` to all late `z_i`
have the first `m` steps of `H x`. -/
theorem eventually_geodesic_prefix_of_calibrated_end (ω : Config) (hω : IsMetricConfig ω)
    (z : ℕ → ℤ × ℤ) (hz : Tendsto (fun i => max |(z i).1| |(z i).2|) atTop atTop)
    (b : ℤ × ℤ → ℤ × ℤ → ℝ) (hb : IsCocycle b) (hdom : IsDominated ω b)
    (hlim : ∀ x y : ℤ × ℤ, Tendsto (fun i => (passageTime ω x (z i) : ℝ) - passageTime ω y (z i))
      atTop (𝓝 (b x y)))
    (H : ℤ × ℤ → ℕ → ℤ × ℤ) (hH : IsRepresentedEnd ω H) (hcal : ∀ x, Calibrates ω b (H x))
    (x : ℤ × ℤ) (m : ℕ) :
    ∀ᶠ i in atTop, ∃ p : grid.Walk x (z i), IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = H x l := by
  classical
  let p : ∀ i, grid.Walk x (z i) := fun i => Classical.choose (hω.2.2 x (z i)).exists
  have hp : ∀ i, IsGeodesic ω (p i) := fun i => Classical.choose_spec (hω.2.2 x (z i)).exists
  -- the geodesics are eventually long
  have hlen : ∀ k : ℕ, ∀ᶠ i in atTop, k ≤ (p i).length := by
    intro k
    filter_upwards [hz.eventually_ge_atTop (|x.1| + |x.2| + (k : ℤ) + 1)] with i hi
    refine AhlbergHoffman.R418.Trap.le_length_of_not_mem_pathBox (p i) fun hbox => ?_
    have h1 := abs_sub_abs_le_abs_sub (z i).1 x.1
    have h2 := abs_sub_abs_le_abs_sub (z i).2 x.2
    have h3 := abs_nonneg x.1
    have h4 := abs_nonneg x.2
    omega
  by_contra hnot
  have hfreq := Filter.not_eventually.1 hnot
  have : NeBot (atTop ⊓ 𝓟 {i | ¬ ∃ q : grid.Walk x (z i), IsGeodesic ω q ∧ m < q.length ∧
      ∀ l ≤ m, q.getVert l = H x l}) := Filter.frequently_iff_neBot.1 hfreq
  set l : Filter ℕ := atTop ⊓ 𝓟 {i | ¬ ∃ q : grid.Walk x (z i), IsGeodesic ω q ∧ m < q.length ∧
      ∀ l ≤ m, q.getVert l = H x l} with hl
  have hl_le : l ≤ atTop := inf_le_left
  have hbad : ∀ᶠ i in l, ¬ ∃ q : grid.Walk x (z i), IsGeodesic ω q ∧ m < q.length ∧
      ∀ l ≤ m, q.getVert l = H x l :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  obtain ⟨g, -, hcl⟩ := (AhlbergHoffman.R418.Trap.isCompact_pathBox x).exists_mapClusterPt
    (f := l) (u := fun i => (p i).getVert)
    (tendsto_principal.2 (Eventually.of_forall fun i =>
      AhlbergHoffman.R418.Trap.getVert_mem_pathBox (p i)))
  -- approximation of `g` by the geodesics along `l`
  have happrox : ∀ k, ∃ᶠ i in l, k ≤ (p i).length ∧
      ∀ j ≤ k, (p i).getVert j = g j := by
    intro k
    have hagree := AhlbergHoffman.R418.Trap.frequently_agree_of_mapClusterPt hcl k
    have hlen' : ∀ᶠ i in l, k ≤ (p i).length := (hlen k).filter_mono hl_le
    exact (hagree.and_eventually hlen').mono fun i hi => ⟨hi.2, hi.1⟩
  have hgray : g ∈ rays ω x := by
    refine AhlbergHoffman.R418.Trap.mem_rays_of_approx fun k => ?_
    obtain ⟨i, hi⟩ := (happrox k).exists
    exact ⟨z i, p i, hp i, hi.1, hi.2⟩
  have hPL : IsGeodesicPrefixLimit ω x z g := by
    intro k
    refine ((happrox (k + 1)).filter_mono hl_le).mono fun i hi => ?_
    exact ⟨p i, hp i, by omega, fun j hj => hi.2 j (by omega)⟩
  have hgcal : Calibrates ω b g := calibrates_of_isGeodesicPrefixLimit ω z b hlim x g hPL
  have hgH : g = H x := by
    by_contra hne
    obtain ⟨k, hk⟩ := (AhlbergHoffman.A2.Faces.calibration_merger ω hω H hH b hb hdom hcal).2.2
      x g hgray hne
    have := hgcal 0 k (Nat.zero_le k)
    rw [hgray.1] at this
    exact absurd this hk.ne
  obtain ⟨i, hi⟩ := ((happrox (m + 1)).and_eventually hbad).exists
  exact hi.2 ⟨p i, hp i, by omega, fun j hj => by rw [hi.1.2 j (by omega), hgH]⟩

end AhlbergHoffman.A2.Prescribed
