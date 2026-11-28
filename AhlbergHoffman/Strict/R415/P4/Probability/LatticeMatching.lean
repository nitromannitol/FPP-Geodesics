/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Tilings
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Bounded-displacement affine lattice permutations

The proof applies equal-area
Hall matching to bounded fundamental tiles. It works in every finite dimension.
-/

public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Pointwise

namespace AhlbergHoffman.Strict.R415.P4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lattice_finite_norm_le (Λ : Submodule ℤ E) [DiscreteTopology Λ] (R : ℝ) :
    {z : Λ | ‖(z : E)‖ ≤ R}.Finite := by
  have hfin : (Metric.closedBall (0 : E) R ∩ (Λ : Set E)).Finite := by
    change (Metric.closedBall (0 : E) R ∩ Λ.toAddSubgroup).Finite
    have : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  apply Set.Finite.of_finite_image (f := ((↑) : Λ → E)) (hfin.subset ?_)
    Subtype.coe_injective.injOn
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨mem_closedBall_zero_iff.2 hz, z.property⟩

omit [ProperSpace E] in
/-- The affine map preserves Haar measure when its linear determinant has
absolute value one. -/
theorem affine_measurePreserving (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃L[ℝ] E) (hdet : |LinearMap.det (T : E →ₗ[ℝ] E)| = 1) (a : E) :
    MeasurePreserving (fun x => T x + a) μ μ := by
  have hT : MeasurePreserving T μ μ := by
    refine ⟨T.continuous.measurable, ?_⟩
    change Measure.map (T : E →ₗ[ℝ] E) μ = μ
    have hne : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := by
      intro hz
      simp only [hz, abs_zero] at hdet
      exact zero_ne_one hdet
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hne, abs_inv, hdet]
    simp only [inv_one, ENNReal.ofReal_one, one_smul]
  exact (measurePreserving_add_right μ a).comp hT

omit [FiniteDimensional ℝ E] [BorelSpace E] [ProperSpace E] in
/-- Every positive-area overlap gives the literal tile displacement formula. -/
theorem tile_overlap_displacement (μ : Measure E) (T : E ≃L[ℝ] E) (a z w : E)
    (Q : Set E)
    (h : μ (((fun x => T x + a) '' ((fun q => z + q) '' Q)) ∩
      ((fun q => w + q) '' Q)) ≠ 0) :
    ∃ q ∈ Q, ∃ q' ∈ Q, w - (T z + a) = T q - q' := by
  obtain ⟨x, hx, hx'⟩ := nonempty_of_measure_ne_zero h
  obtain ⟨y, ⟨q, hq, rfl⟩, rfl⟩ := hx
  obtain ⟨q', hq', heq⟩ := hx'
  refine ⟨q, hq, q', hq', ?_⟩
  change w + q' = T (z + q) + a at heq
  rw [map_add] at heq
  calc w - (T z + a) = (w + q' - (T z + T q + a)) + (T q - q') := by abel
    _ = T q - q' := by rw [heq]; simp only [sub_self, zero_add]

/-- An affine volume-preserving map admits a lattice permutation. Every matched
pair has an overlap witness in the prescribed bounded fundamental tile. -/
theorem lattice_matching_of_fundamentalDomain (Λ : Submodule ℤ E)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃L[ℝ] E) (hdet : |LinearMap.det (T : E →ₗ[ℝ] E)| = 1) (a : E)
    (Q : Set E) (hQ : IsAddFundamentalDomain Λ Q μ) (hbounded : Bornology.IsBounded Q) :
    ∃ ψ : Λ ≃ Λ, ∀ z, ∃ q ∈ Q, ∃ q' ∈ Q,
      (ψ z : E) - (T z + a) = T q - q' := by
  classical
  let e : E ≃ᵐ E := (T.toHomeomorph.trans (Homeomorph.addRight a)).toMeasurableEquiv
  have he : MeasurePreserving e μ μ := affine_measurePreserving μ T hdet a
  let : VAddInvariantMeasure Λ E μ :=
    inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup E μ)
  let B (z : Λ) : Set E := (fun q => (z : E) + q) '' Q
  have hBeq (z : Λ) : B z = z +ᵥ Q := rfl
  have hB z : NullMeasurableSet (B z) μ := by
    have ht := measurePreserving_add_left μ (z : E)
    have eqB : B z = (MeasurableEquiv.addLeft (z : E)) '' Q := rfl
    rw [eqB, MeasurableEquiv.image_eq_preimage_symm]
    exact hQ.nullMeasurableSet.preimage
      (MeasurePreserving.symm (MeasurableEquiv.addLeft (z : E)) ht).quasiMeasurePreserving
  have hcover : ∀ᵐ x ∂μ, ∃ z, x ∈ B z := by
    filter_upwards [hQ.iUnion_vadd_ae_eq] with x hx
    have hx' : x ∈ ⋃ z : Λ, z +ᵥ Q := hx.mpr (mem_univ x)
    simpa only [mem_iUnion, ← hBeq] using hx'
  have harea z : μ (B z) = μ Q := by rw [hBeq, measure_vadd]
  have hfinite : μ Q ≠ ⊤ := hbounded.measure_lt_top.ne
  have hpos : 0 < (μ Q).toNNReal := ENNReal.toNNReal_pos (hQ.measure_ne_zero (NeZero.ne μ)) hfinite
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  let C : ℝ := (‖T.toContinuousLinearMap‖ + 1) * max R 0
  have hdisp (z w : Λ) (h : μ (e '' B z ∩ B w) ≠ 0) :
      ‖(w : E) - (T z + a)‖ ≤ C := by
    obtain ⟨q, hq, q', hq', heq⟩ := tile_overlap_displacement μ T a z w Q h
    rw [heq]
    calc ‖T q - q'‖ ≤ ‖T q‖ + ‖q'‖ := norm_sub_le _ _
      _ ≤ ‖T.toContinuousLinearMap‖ * max R 0 + max R 0 := add_le_add
        ((T.toContinuousLinearMap.le_opNorm q).trans (mul_le_mul_of_nonneg_left ((hR q hq).trans (le_max_left _ _)) (norm_nonneg _)))
        ((hR q' hq').trans (le_max_left _ _))
      _ = C := by dsimp [C]; ring
  have hNfin (z : Λ) : {w : Λ | μ (e '' B z ∩ B w) ≠ 0}.Finite := by
    apply (lattice_finite_norm_le Λ (C + ‖T z + a‖)).subset
    intro w hw
    calc ‖(w : E)‖ = ‖((w : E) - (T z + a)) + (T z + a)‖ := by rw [sub_add_cancel]
      _ ≤ ‖(w : E) - (T z + a)‖ + ‖T z + a‖ := norm_add_le _ _
      _ ≤ C + ‖T z + a‖ := add_le_add (hdisp z w hw) le_rfl
  have hMfin (w : Λ) : {z : Λ | μ (B w ∩ e '' B z) ≠ 0}.Finite := by
    apply (lattice_finite_norm_le Λ (‖T.symm.toContinuousLinearMap‖ * (C + ‖(w : E) - a‖))).subset
    intro z hz
    have hd := hdisp z w (by rwa [inter_comm])
    have hTz : ‖T z‖ ≤ C + ‖(w : E) - a‖ := by
      calc ‖T z‖ = ‖(T z + a - w) + ((w : E) - a)‖ := by congr 1; abel
        _ ≤ ‖T z + a - w‖ + ‖(w : E) - a‖ := norm_add_le _ _
        _ ≤ C + ‖(w : E) - a‖ := add_le_add (by rwa [norm_sub_rev]) le_rfl
    calc ‖(z : E)‖ = ‖T.symm (T z)‖ := by rw [T.symm_apply_apply]
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T z‖ := T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * (C + ‖(w : E) - a‖) := mul_le_mul_of_nonneg_left hTz (norm_nonneg _)
  obtain ⟨ψ, hψ⟩ := tiling_matching μ e he B hB (by simpa only [hBeq] using hQ.aedisjoint)
    hcover hpos (fun z => by rw [harea, ENNReal.coe_toNNReal hfinite])
    (fun z => (hNfin z).toFinset) (fun w => (hMfin w).toFinset)
    (fun _ _ => Set.Finite.mem_toFinset _) (fun _ _ => Set.Finite.mem_toFinset _)
  exact ⟨ψ, fun z => tile_overlap_displacement μ T a z (ψ z) Q (hψ z)⟩

end AhlbergHoffman.Strict.R415.P4
