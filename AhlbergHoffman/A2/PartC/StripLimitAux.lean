/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.Order

/-!
# A stationary limit of strip geodesics

The finite laws record relative vertex coordinates of the two arms, clamped at their endpoints.
Their record factor is compact. Prokhorov gives a weak limit; closed finite-segment constraints
give geodesics and a forest, and clopen cylinder events together with fixed-endpoint geodesic
length tails give order convexity. The shift identities hold on the entire record space.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem exists_strip_limit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) (u v : ℕ → ℤ × ℤ)
    (hu : Tendsto (fun k => dotZ ξ (u k)) atTop atBot)
    (hv : Tendsto (fun k => dotZ ξ (v k)) atTop atTop) {p : ℝ}
    (hfreq : ∃ᶠ k in atTop, ENNReal.ofReal p ≤
      P {ω | 0 ∈ geoSet ω (u k) (v k) ∧ geoSet ω (u k) (v k) ⊆ strip ξ (u k) (v k)}) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (σ : Ω → Ω) (π : Ω → Config) (H : Ω → SimpleGraph (ℤ × ℤ)) (A : Ω → Set ℤ)
      (Γ : Ω → ℤ → ℤ → ℤ × ℤ),
      MeasurePreserving σ Q Q ∧ MeasurePreserving π Q P ∧
      (∀ w, π (σ w) = latticeShift (rotZ ξ) (π w)) ∧
      (∀ x y, MeasurableSet {w | (H w).Adj x y}) ∧ (∀ i, MeasurableSet {w | i ∈ A w}) ∧
      (∀ i n, Measurable fun w => Γ w i n) ∧
      (∀ w x y, (H (σ w)).Adj x y ↔ (H w).Adj (x + rotZ ξ) (y + rotZ ξ)) ∧
      (∀ w i, i ∈ A (σ w) ↔ i + 1 ∈ A w) ∧
      (∀ w i n, Γ (σ w) i n = Γ w (i + 1) n - rotZ ξ) ∧
      (∀ᵐ w ∂Q, (H w).IsAcyclic) ∧
      (∀ᵐ w ∂Q, ∀ i ∈ A w, IsBigeodesic (π w) (Γ w i) ∧ Γ w i 0 = i • rotZ ξ ∧
        ∀ n, (H w).Adj (Γ w i n) (Γ w i (n + 1))) ∧
      (∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y → ∃ i ∈ A w, ∃ n, (Γ w i n = x ∧ Γ w i (n + 1) = y) ∨
        (Γ w i n = y ∧ Γ w i (n + 1) = x)) ∧
      (∀ᵐ w ∂Q, ∀ i ∈ A w, ∀ j ∈ A w, ∀ l ∈ A w, i < j → j < l →
        ∀ z ∈ range (Γ w i), z ∈ range (Γ w l) → z ∈ range (Γ w j)) ∧
      ENNReal.ofReal p ≤ Q {w | 0 ∈ A w} := by
  classical
  obtain ⟨ν, t, ht, hν, hshift, hfst, hmass⟩ :=
    StripLimit.exists_stationary_limit P hP ξ u v hfreq
  have hut := hu.comp ht.tendsto_atTop
  have hvt := hv.comp ht.tendsto_atTop
  refine ⟨StripLimit.State, inferInstance, (ν : Measure StripLimit.State), inferInstance,
    StripLimit.shift (rotZ ξ), Prod.fst, StripLimit.graph (rotZ ξ), StripLimit.active,
    StripLimit.path (rotZ ξ), hshift, hfst, fun _ => rfl,
    StripLimit.measurableSet_graph_adj (rotZ ξ),
    fun i => (StripLimit.isClopen_active i).isClosed.measurableSet,
    fun i n => (StripLimit.continuous_path (rotZ ξ) i n).measurable,
    StripLimit.graph_shift (rotZ ξ), StripLimit.active_shift (rotZ ξ),
    StripLimit.path_shift (rotZ ξ), StripLimit.limit_forest hP hξ hut hvt hν,
    ?_, ?_, StripLimit.limit_order hP hξ hut hvt hν, hmass⟩
  · filter_upwards [StripLimit.limit_bigeodesic hut hvt hν] with w hw i hi
    refine ⟨hw i hi, StripLimit.path_zero _ w i, fun n => ?_⟩
    exact ⟨(RowVelocity.line_adj (hw i hi) n).ne, i, hi, n, Or.inl ⟨rfl, rfl⟩⟩
  · exact ae_of_all _ fun w x y h => StripLimit.graph_covers (rotZ ξ) w x y h

end AhlbergHoffman.A2.PartC
