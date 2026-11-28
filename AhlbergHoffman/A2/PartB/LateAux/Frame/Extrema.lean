/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Frame.ContactSlope
import Mathlib.Topology.Order.Compact

/-!
# Extreme contact directions

A compact connected set of contact directions has a compact interval as its
image under the signed slope chart.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman Set

theorem continuousOn_contactSlope (q : Plane →L[ℝ] ℝ) {K : Set Plane}
    (hden : ∀ u ∈ K, q u ≠ 0) : ContinuousOn (contactSlope q) K := by
  unfold contactSlope
  apply ContinuousOn.div
  · exact (continuous_neg.comp (q.continuous.comp continuous_planeRot)).continuousOn
  · exact q.continuous.continuousOn
  · exact hden

theorem contactSlope_extrema (μ : PlaneNorm)
    {q : Plane →L[ℝ] ℝ}
    {K : Set Plane} (hK : IsCompact K) (hconn : IsConnected K)
    (hsub : K ⊆ contactArc μ q) :
    ∃ u v : Plane, u ∈ K ∧ v ∈ K ∧
      (∀ w ∈ K, contactSlope q u ≤ contactSlope q w) ∧
      (∀ w ∈ K, contactSlope q w ≤ contactSlope q v) ∧
      (∀ t ∈ Set.Icc (contactSlope q u) (contactSlope q v),
        ∃ w ∈ K, contactSlope q w = t) := by
  have hden : ∀ w ∈ K, q w ≠ 0 := by
    intro w hw
    exact (contact_value_positive μ q (hsub hw)).ne'
  have hcont := continuousOn_contactSlope q hden
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hconn.nonempty hcont
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hconn.nonempty hcont
  have himage : IsConnected (contactSlope q '' K) := hconn.image (contactSlope q) hcont
  refine ⟨u, v, hu, hv, ?_, ?_, ?_⟩
  · exact hmin
  · exact hmax
  · intro t ht
    have ht' : t ∈ contactSlope q '' K :=
      himage.2.Icc_subset (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) ht
    rcases ht' with ⟨w, hw, hwt⟩
    exact ⟨w, hw, hwt⟩

end AhlbergHoffman.A2.PartB.Late
