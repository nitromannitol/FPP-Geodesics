/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Obligations.Strip
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceWedges

/-! # A main cone paired with an arc in the opposite half-plane

This implication is conditional on the bracket estimate for shifted wedges, through its stated
interface. It applies to a prescribed deterministic arc containing the displacement
direction and an opposite main cone with singleton boundary directions.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_tendsto_arc_main_bracket (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ)
    (R1m R1p E1 R2m R2p E2 : Config → ℕ → ℤ × ℤ)
    (hmeas : ∀ k, Measurable (fun ω => R1m ω k) ∧ Measurable (fun ω => R1p ω k) ∧
      Measurable (fun ω => E1 ω k) ∧ Measurable (fun ω => R2m ω k) ∧
      Measurable (fun ω => R2p ω k) ∧ Measurable (fun ω => E2 ω k))
    {A : Set Plane} {w : Plane} (hwA : w ∈ A)
    (hAs : A ⊆ Metric.sphere (0 : Plane) 1) (hAc : IsCompact A) (hAk : IsConnected A)
    (hpos : ∀ z ∈ A, 0 < (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1)
    (hrays : ∀ᵐ ω ∂P, R1m ω ∈ rays ω 0 ∧ R1p ω ∈ rays ω 0 ∧ E1 ω ∈ rays ω 0 ∧
      R2m ω ∈ rays ω 0 ∧ R2p ω ∈ rays ω 0 ∧ E2 ω ∈ rays ω 0)
    (hext : ∀ᵐ ω ∂P, (R1m ω = R1p ω ∨ EndsCCW (R1p ω) (E1 ω) (R1m ω)) ∧
      (R2m ω = R2p ω ∨ EndsCCW (R2p ω) (E2 ω) (R2m ω)))
    (hdir : ∀ᵐ ω ∂P, dir (R1m ω) ⊆ A ∧ dir (R1p ω) ⊆ A ∧
      dir (E1 ω) = {-w} ∧ dir (R2m ω) = {-w} ∧ dir (R2p ω) = {-w} ∧ dir (E2 ω) = {w})
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    Tendsto (fun k => P ({ω | 0 ∈ geoSet ω (u k) (v k)} ∩
      shiftedWedgeEvent R1m R1p E1 (u k) (v k - u k) ∩
      shiftedWedgeEvent R2m R2p E2 (v k) (u k - v k))) atTop (𝓝 0) := by
  have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hAs hwA)
  have hwpos := hpos w hwA
  have hnegpair : (ξ.1 : ℝ) * (-w) 0 + (ξ.2 : ℝ) * (-w) 1 =
      -((ξ.1 : ℝ) * w 0 + (ξ.2 : ℝ) * w 1) := by
    simp only [PiLp.neg_apply]
    ring
  have hnA : -w ∉ A := by
    intro hn
    have hnpos := hpos (-w) hn
    rw [hnegpair] at hnpos
    linarith only [hwpos, hnpos]
  have hwne : w ≠ -w := by
    intro heq
    exact hnA (heq ▸ hwA)
  have hdir1 : ∀ᵐ ω ∂P,
      dir (R1m ω) ⊆ A ∧ dir (R1p ω) ⊆ A ∧ Disjoint (dir (E1 ω)) A := by
    filter_upwards [hdir] with ω hg
    exact ⟨hg.1, hg.2.1, hg.2.2.1 ▸ disjoint_singleton_left.mpr hnA⟩
  have hdir2 : ∀ᵐ ω ∂P, dir (R2m ω) ⊆ ({-w} : Set Plane) ∧
      dir (R2p ω) ⊆ {-w} ∧ Disjoint (dir (E2 ω)) ({-w} : Set Plane) := by
    filter_upwards [hdir] with ω hg
    rw [hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]
    exact ⟨Subset.rfl, Subset.rfl, disjoint_singleton_left.mpr
      (fun h => hwne (mem_singleton_iff.mp h))⟩
  have hns : ({-w} : Set Plane) ⊆ Metric.sphere (0 : Plane) 1 := by
    intro z hz
    rw [mem_singleton_iff] at hz
    rw [hz, mem_sphere_zero_iff_norm, norm_neg, hw]
  have hnξ : ∀ z ∈ ({-w} : Set Plane),
      (ξ.1 : ℝ) * z 0 + (ξ.2 : ℝ) * z 1 < 0 := by
    intro z hz
    rw [mem_singleton_iff] at hz
    rw [hz, hnegpair]
    exact neg_neg_of_pos hwpos
  have hc := tendsto_bracket_midpoint P hP hξ R1m R1p E1 R2m R2p E2 hmeas A {-w}
    hAs hAc hAk hpos hns isCompact_singleton isConnected_singleton hnξ hrays hext hdir1 hdir2 u v huv
  apply hc.congr
  intro k
  apply congrArg P
  ext ω
  exact and_assoc.symm

end AhlbergHoffman.A2.PartC
