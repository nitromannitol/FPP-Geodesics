/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.PathCompetitor
public import AhlbergHoffman.Strict.MI.Assembly
import AhlbergHoffman.Strict.Calibration.Main

/-! # Restriction loss for a patch from the metric interface

The length-tail estimate in
`MI.mi_holds` supplies the escape estimate. The local competitor supplies
the second moment, and Cauchy–Schwarz bounds the expected loss.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem measurableSet_not_confined {u v : ℤ × ℤ} {γ : Config → grid.Walk u v}
    (hγ : ∀ path, MeasurableSet {ω | γ ω = path}) (V : Finset (ℤ × ℤ)) :
    MeasurableSet {ω | ∃ x ∈ (γ ω).support, x ∉ V} := by
  let : MeasurableSpace (grid.Walk u v) := ⊤
  have hm : Measurable γ := measurable_to_countable' hγ
  exact hm (MeasurableSpace.measurableSet_top :
    MeasurableSet {path : grid.Walk u v | ∃ x ∈ path.support, x ∉ V})

theorem escape_subset_length (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    {u v : ℤ × ℤ} (path : grid.Walk u v) {R : ℝ} {m : ℕ}
    (hm : ‖frame.toContinuousLinearMap‖ * m ≤ R)
    (hesc : ∃ x ∈ path.support, x ∉ obliqueBall frame u R) : m ≤ path.length := by
  obtain ⟨x, hx, hout⟩ := hesc
  have hh : R < ‖frame (toPlane x - toPlane u)‖ :=
    lt_of_not_ge fun hh => hout ((mem_obliqueBall frame u x R).2 hh)
  by_contra hn
  have hlen : (path.length : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hn))
  have hb := (frame_sub_le_length frame path hx).trans
    ((mul_le_mul_of_nonneg_left hlen (norm_nonneg _)).trans hm)
  exact hh.not_ge hb

theorem exists_patch_restriction_bound {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∃ K C c D : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ 0 ≤ D ∧
      ∀ (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (z : ℤ × ℤ), z ≠ 0 → ∀ (R : ℝ) (m : ℕ),
        ‖frame.toContinuousLinearMap‖ * (latticeL1 z + 9) ≤ R →
        ‖frame.toContinuousLinearMap‖ * m ≤ R → K * latticeL1 z ≤ m →
        ∃ hV : Nonempty (RestrictedPath (obliqueBall frame 0 R) 0 z),
          letI := hV
          Integrable (fun ω => (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ)) P ∧
          (∫ ω, (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ) -
            (passageTime ω 0 z : ℝ) ∂P) ≤
              D * latticeL1 z * Real.sqrt
                (C * latticeL1 z * (m : ℝ) ^ (-p) + C * Real.exp (-c * m)) := by
  have hmin := Calibration.minEdge_sq_integral_lt_top hPF p hp hMoment
  obtain ⟨_, _, _, hLen, _⟩ := MI.mi_holds hPF hp hp₂ hMoment hAtom hμ
  obtain ⟨ε, c₀, C₀, Cℓ, c, C, hε, _, _, _, hc, hC, M₀, _, γ, hγ, _, htail, _, _⟩ := hLen
  let J := (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal
  let K := max (4 * meanWeight F / ε) 1
  refine ⟨K, C, c, Real.sqrt J, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hC, hc, Real.sqrt_nonneg _, fun frame z hz R m hR hm hKm => ?_⟩
  obtain ⟨π, _, hπ⟩ := MI.exists_coordinate_path z
  obtain ⟨hV, σ, hσ0, hσ, hσsq, hσpath⟩ := exists_confined_patch_competitor hPF hmin frame π
    (by simpa only [hπ] using hR)
  have := hV
  have hbound (ω : Config) : (restrictedCost (obliqueBall frame 0 R) 0 z ω : ℝ) ≤ σ ω := by
    obtain ⟨q, hqV, hcq⟩ := hσpath ω
    exact (NNReal.coe_le_coe.mpr (restrictedCost_le_walkCost ω q hqV)).trans hcq
  let E : Set Config := {ω | ∃ x ∈ (γ ⟨⊤, le_top⟩ z ω).support, x ∉ obliqueBall frame 0 R}
  have hE : MeasurableSet E := measurableSet_not_confined (hγ _ z).1 _
  have hL1 : 0 ≤ latticeL1 z := by unfold latticeL1 planeL1; positivity
  have htail' : P E ≤ ENNReal.ofReal (C * latticeL1 z * (m : ℝ) ^ (-p) + C * Real.exp (-c * m)) := by
    apply (measure_mono fun ω hω => escape_subset_length frame _ hm hω).trans
    apply htail z hz m
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hL1).trans hKm
  have htailReal : P.real E ≤ C * latticeL1 z * (m : ℝ) ^ (-p) + C * Real.exp (-c * m) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail'
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  have hgood : ∀ᵐ ω ∂P, ω ∉ E → restrictedCost (obliqueBall frame 0 R) 0 z ω = passageTime ω 0 z := by
    filter_upwards [(hγ ⟨⊤, le_top⟩ z).2] with ω hω hnot
    apply restrictedCost_eq_of_selected_confined hω
    intro x hx
    exact not_not.mp (fun hout => hnot ⟨x, hx, hout⟩)
  refine ⟨hV, integrable_restrictedCost_of_bound (hσ.integrable (by norm_num)) hbound, ?_⟩
  have hloss := restriction_loss_le hσ hσ0 hbound (Shape.integrable_passageTime hPF hmin 0 z) hE hgood
  have hsq : (∫ ω, σ ω ^ 2 ∂P) ≤ (latticeL1 z) ^ 2 * J := by
    simpa only [hπ] using hσsq
  calc
    _ ≤ Real.sqrt (∫ ω, σ ω ^ 2 ∂P) * Real.sqrt (P.real E) := hloss
    _ ≤ Real.sqrt ((latticeL1 z) ^ 2 * J) *
        Real.sqrt (C * latticeL1 z * (m : ℝ) ^ (-p) + C * Real.exp (-c * m)) :=
      mul_le_mul (Real.sqrt_le_sqrt hsq) (Real.sqrt_le_sqrt htailReal)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL1]; ring

end AhlbergHoffman.Strict.Roads
