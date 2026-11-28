/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.EdgeTail
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.TruncAux
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.Telescoping
public import AhlbergHoffman.A2.Shape.Moments

/-!
# The mean of an edge increment along `Q_N^#` (formulas for the telescoping statement)

`E_{Q_N^#}[b(0, e)] = q⁻¹ ∫_S avg_{k ∈ K_N} B_ω(U + k, U + k + e) d(P ⊗ Unif(K_N))`, and the difference with
`a(e) + λ Δ_J(e)` is `q⁻¹ ∫_S ρ`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The box average `|K_N|⁻¹ ∑_{k ∈ K_N} B_ω(U + k, U + k + e)` as a function of `(ω, U)`. -/
noncomputable def edgeAvg (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (N : ℕ) (e : ℤ × ℤ)
    (p : Config × (ℤ × ℤ)) : ℝ :=
  ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, B p.1 (p.2 + k) (p.2 + k + e)

variable {P : Measure Config} [IsProbabilityMeasure P] {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
  {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

theorem integrable_passageTime_box
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (e : ℤ × ℤ) (hint : Integrable (fun ω => (passageTime ω 0 e : ℝ)) P) (N : ℕ) (k : ℤ × ℤ) :
    Integrable (fun p : Config × (ℤ × ℤ) => (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ))
      (P.prod (uniformBox N)) := by
  have hm : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) :=
    measurable_from_prod_countable_left fun U => Shape.measurable_passageTime_real (U + k) (U + k + e)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have h1 : ∀ p : Config × (ℤ × ℤ),
      ‖(passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ)‖ₑ =
        ENNReal.ofReal (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) := fun p =>
    Real.enorm_eq_ofReal (NNReal.coe_nonneg _)
  simp only [h1]
  rw [lintegral_passageTime_shift P hmp N ENNReal.ofReal ENNReal.measurable_ofReal k e]
  have h2 := hint.2
  unfold HasFiniteIntegral at h2
  refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) h2
  exact (Real.enorm_eq_ofReal (NNReal.coe_nonneg _)).symm

theorem integrable_busemannIncr_box (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (e : ℤ × ℤ)
    (hint : Integrable (fun ω => (passageTime ω 0 e : ℝ)) P) (N : ℕ) (k : ℤ × ℤ) :
    Integrable (fun p : Config × (ℤ × ℤ) => B p.1 (p.2 + k) (p.2 + k + e))
      (P.prod (uniformBox N)) := by
  refine (integrable_passageTime_box hmp e hint N k).mono' ?_ ?_
  · exact (measurable_from_prod_countable_left fun U => hBm (U + k) (U + k + e)).aestronglyMeasurable
  · filter_upwards [ae_abs_busemann_le hBH N k e] with p hp
    simpa [Real.norm_eq_abs] using hp

theorem integrable_edgeAvg (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (e : ℤ × ℤ)
    (hint : Integrable (fun ω => (passageTime ω 0 e : ℝ)) P) (N : ℕ) :
    Integrable (edgeAvg B N e) (P.prod (uniformBox N)) := by
  unfold edgeAvg
  refine Integrable.const_mul ?_ _
  exact integrable_finsetSum _ fun k _ => integrable_busemannIncr_box hBm hmp hBH e hint N k

theorem integral_edge_empMixture (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (e : ℤ × ℤ)
    (hint : Integrable (fun ω => (passageTime ω 0 e : ℝ)) P) (S : Set (Config × (ℤ × ℤ))) (N : ℕ) (hS : MeasurableSet S) (hqpos : 0 < (P.prod (uniformBox N)) S) :
    ∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm S hS N hqpos) =
      ((P.prod (uniformBox N)) S).toReal⁻¹ * ∫ p in S, edgeAvg B N e p ∂(P.prod (uniformBox N)) := by
  have hI : ∀ k ∈ boxFinset N, Integrable (fun p : Config × (ℤ × ℤ) =>
      (empPoint H B p.1 (p.2 + k)).2.1 0 e) ((P.prod (uniformBox N)).restrict S) := by
    intro k _
    have : (fun p : Config × (ℤ × ℤ) => (empPoint H B p.1 (p.2 + k)).2.1 0 e) =
        fun p => B p.1 (p.2 + k) (p.2 + k + e) := by
      funext p; simp [empPoint]
    rw [this]
    exact (integrable_busemannIncr_box hBm hmp hBH e hint N k).restrict
  have h : ∫ p in S, edgeAvg B N e p ∂(P.prod (uniformBox N)) = ((boxFinset N).card : ℝ)⁻¹ *
      ∑ k ∈ boxFinset N, ∫ p in S, (empPoint H B p.1 (p.2 + k)).2.1 0 e ∂(P.prod (uniformBox N)) := by
    unfold edgeAvg
    rw [integral_const_mul, integral_finsetSum _ (fun k hk => (integrable_busemannIncr_box hBm hmp hBH e
      hint N k).restrict)]
    simp [empPoint]
  rw [h]
  exact integral_empMixture_eq P hHm hBm S N hS hqpos (measurable_edgeCoord e) hI

end AhlbergHoffman.A2.PartD
