/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.Matching
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Matching a tiling with its image under a measure-preserving equivalence -/

public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

theorem measure_image_equiv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) (S : Set X) : μ (e '' S) = μ S := by
  rw [e.image_eq_preimage_symm]
  exact (MeasurePreserving.symm e he).measure_preimage_equiv S

theorem tiling_matching {X α : Type*} [MeasurableSpace X] [Countable α] [DecidableEq α]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) (B : α → Set X)
    (hB : ∀ a, NullMeasurableSet (B a) μ)
    (hdisj : Pairwise (fun a b => AEDisjoint μ (B a) (B b)))
    (hcover : ∀ᵐ x ∂μ, ∃ a, x ∈ B a) {v : ℝ≥0} (hv : 0 < v)
    (harea : ∀ a, μ (B a) = v) (N M : α → Finset α)
    (hN : ∀ a b, b ∈ N a ↔ μ (e '' B a ∩ B b) ≠ 0)
    (hM : ∀ a b, b ∈ M a ↔ μ (B a ∩ e '' B b) ≠ 0) :
    ∃ ψ : α ≃ α, ∀ a, μ (e '' B a ∩ B (ψ a)) ≠ 0 := by
  have he' := MeasurePreserving.symm e he
  have hA a : NullMeasurableSet (e '' B a) μ := by
    rw [e.image_eq_preimage_symm]
    exact (hB a).preimage he'.quasiMeasurePreserving
  have hdisjA : Pairwise (fun a b => AEDisjoint μ (e '' B a) (e '' B b)) := by
    intro a b hab
    rw [e.image_eq_preimage_symm, e.image_eq_preimage_symm]
    exact (hdisj hab).preimage he'.quasiMeasurePreserving
  have hcoverA : ∀ᵐ x ∂μ, ∃ a, x ∈ e '' B a := by
    filter_upwards [he'.quasiMeasurePreserving.ae hcover] with x hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, e.symm x, ha, e.apply_symm_apply x⟩
  have hareaA a : μ (e '' B a) = v := (measure_image_equiv μ e he _).trans (harea a)
  have hleft := finite_hall_of_equal_area_nullMeasurable_tiles μ (fun a => e '' B a) B hA
    hdisjA hcover hv hareaA harea N hN
  have hright := finite_hall_of_equal_area_nullMeasurable_tiles μ B (fun a => e '' B a) hB
    hdisj hcoverA hv harea hareaA M hM
  obtain ⟨ψ, hψ⟩ := equiv_of_finite_hall N M (fun a b => by
    rw [hN, hM, inter_comm]) hleft hright
  exact ⟨ψ, fun a => (hN a (ψ a)).1 (hψ a)⟩

end AhlbergHoffman.Strict.R415.P4
