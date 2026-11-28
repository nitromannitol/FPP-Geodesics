/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.AllPairs.Geometry
public import Mathlib.Data.Int.Interval

/-!
# Finite vertex union for the metric-graph event

The vertices are in a box enlarged by one, and their tested distance is enlarged by two.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.AllPairs

/-- The integer square of radius `N`. -/
def vertexBox (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)

theorem mem_vertexBox_iff (N : ℕ) (u : ℤ × ℤ) :
    u ∈ vertexBox N ↔ ∀ i : Fin 2, |toPlane u i| ≤ (N : ℝ) := by
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · change |(u.1 : ℝ)| ≤ N
      exact_mod_cast abs_le.2 h0
    · change |(u.2 : ℝ)| ≤ N
      exact_mod_cast abs_le.2 h1
  · intro h
    have h0 : |u.1| ≤ (N : ℤ) := by
      have hh : |(u.1 : ℝ)| ≤ (N : ℝ) := h 0
      exact_mod_cast hh
    have h1 : |u.2| ≤ (N : ℤ) := by
      have hh : |(u.2 : ℝ)| ≤ (N : ℝ) := h 1
      exact_mod_cast hh
    exact ⟨abs_le.1 h0, abs_le.1 h1⟩

theorem card_vertexBox (N : ℕ) : (vertexBox N).card = (2 * N + 1) ^ 2 := by
  simp only [vertexBox, Finset.card_product, Int.card_Icc]
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [h, pow_two]

theorem endpoint_distance_l1_le {x y : MetricGraphPoint}
    (rx : MetricGraph.Representation x) (ry : MetricGraph.Representation y)
    {u v : ℤ × ℤ} (hu : u = rx.startVertex ∨ u = rx.endVertex)
    (hv : v = ry.startVertex ∨ v = ry.endVertex) :
    planeL1 (toPlane v - toPlane u) ≤ planeL1 (y.val - x.val) + 2 := by
  have heq : toPlane v - toPlane u =
      -(y.val - toPlane v) + (y.val - x.val) + (x.val - toPlane u) := by abel
  have hneg (z : Plane) : planeL1 (-z) = planeL1 z := by simp [planeL1]
  have h := (Rate.planeL1_add_le (-(y.val - toPlane v) + (y.val - x.val))
    (x.val - toPlane u)).trans (add_le_add
      (Rate.planeL1_add_le (-(y.val - toPlane v)) (y.val - x.val)) le_rfl)
  rw [← heq, hneg] at h
  linarith only [h, representation_endpoint_l1_le rx hu, representation_endpoint_l1_le ry hv]

/-- The uncountable graph event is contained in a finite union of vertex events. -/
theorem allPairsEvent_subset_vertexUnion (μ : PlaneNorm) (n : ℕ) (b C₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : (n : ℝ) ^ b + 1 ≤ N) :
    {ω | ∃ xy : MetricGraphPairs n b C₀,
      (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
        μ.1 (xy.val.2.val - xy.val.1.val) - t - 2 * muMax μ} ⊆
    ⋃ uv : (vertexBox N) × (vertexBox N),
      {ω | planeL1 (toPlane uv.2.val - toPlane uv.1.val) ≤ C₀ * n + 2 ∧
        (passageTime ω uv.1.val uv.2.val : ℝ) <
          μ.1 (toPlane uv.2.val - toPlane uv.1.val) - t} := by
  classical
  rintro ω ⟨xy, hxy⟩
  let rx := MetricGraph.representation xy.val.1
  let ry := MetricGraph.representation xy.val.2
  have hnot : ¬ ∀ u v : ℤ × ℤ, (u = rx.startVertex ∨ u = rx.endVertex) →
      (v = ry.startVertex ∨ v = ry.endVertex) →
      μ.1 (toPlane v - toPlane u) - t ≤ (passageTime ω u v : ℝ) := by
    intro h
    exact (not_lt_of_ge (metricGraph_lower_of_vertex_lower μ ω rx ry ht h)) hxy
  push Not at hnot
  obtain ⟨u, v, hu, hv, huv⟩ := hnot
  have huN : u ∈ vertexBox N := (mem_vertexBox_iff N u).2 fun i =>
    (endpoint_in_enlarged_box rx xy.property.1 hu i).trans hN
  have hvN : v ∈ vertexBox N := (mem_vertexBox_iff N v).2 fun i =>
    (endpoint_in_enlarged_box ry xy.property.2.1 hv i).trans hN
  apply mem_iUnion.2 ⟨(⟨u, huN⟩, ⟨v, hvN⟩), ?_⟩
  exact ⟨(endpoint_distance_l1_le rx ry hu hv).trans
    (add_le_add xy.property.2.2 le_rfl), huv⟩

/-- A uniform vertex probability gives the finite-box graph probability. -/
theorem measure_allPairsEvent_le {P : Measure Config} (μ : PlaneNorm)
    (n : ℕ) (b C₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : (n : ℝ) ^ b + 1 ≤ N) (q : ℝ≥0∞)
    (hvertex : ∀ u ∈ vertexBox N, ∀ v ∈ vertexBox N,
      planeL1 (toPlane v - toPlane u) ≤ C₀ * n + 2 →
      P {ω | (passageTime ω u v : ℝ) < μ.1 (toPlane v - toPlane u) - t} ≤ q) :
    P {ω | ∃ xy : MetricGraphPairs n b C₀,
      (metricGraphPassageTime ω xy.val.1 xy.val.2 : ℝ) <
        μ.1 (xy.val.2.val - xy.val.1.val) - t - 2 * muMax μ} ≤
      ((2 * N + 1 : ℕ) : ℝ≥0∞) ^ 4 * q := by
  classical
  refine (measure_mono (allPairsEvent_subset_vertexUnion μ n b C₀ ht hN)).trans
    ((measure_iUnion_fintype_le _ _).trans ?_)
  have hsingle (uv : (vertexBox N) × (vertexBox N)) :
      P {ω | planeL1 (toPlane uv.2.val - toPlane uv.1.val) ≤ C₀ * n + 2 ∧
        (passageTime ω uv.1.val uv.2.val : ℝ) <
          μ.1 (toPlane uv.2.val - toPlane uv.1.val) - t} ≤ q := by
    by_cases hd : planeL1 (toPlane uv.2.val - toPlane uv.1.val) ≤ C₀ * n + 2
    · exact (measure_mono fun _ h => h.2).trans
        (hvertex _ uv.1.property _ uv.2.property hd)
    · simp [hd]
  calc ∑ uv : (vertexBox N) × (vertexBox N), P _ ≤ ∑ _uv : (vertexBox N) × (vertexBox N), q :=
        Finset.sum_le_sum fun uv _ => hsingle uv
    _ = ((2 * N + 1 : ℕ) : ℝ≥0∞) ^ 4 * q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
        card_vertexBox, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      ring

end AhlbergHoffman.Strict.AllPairs
