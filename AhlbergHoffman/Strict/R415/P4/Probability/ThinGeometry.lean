/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinOrder
import Mathlib.Tactic

/-! # Thin diagrams and all-pairs order errors

Every permutation and square is
deterministic. The coefficient `C` is independent of the compression `F`.
The radius convention for squares changes the diameter bound by a
fixed factor only.
-/

public noncomputable section

open Set Matrix

namespace AhlbergHoffman.Strict.R415.P4

/-- Full uniform thin-geometry estimate. The same permutation works for
all diagrams, all lengths, and all allowed widths. -/
theorem thin_geometry (Λ : Submodule ℤ Plane)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (g : ThinGeometryData)
    {H c r₀ : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) (hr₀ : 0 ≤ r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ, 1 ≤ F →
      ∃ C_F R_F : ℝ, 0 ≤ C_F ∧ 0 ≤ R_F ∧
        ∀ E ∈ g.matrices, ∃ ψ : Λ ≃ Λ,
          (∀ (N δ : ℝ), 0 ≤ N → 0 ≤ δ → ∀ z : Λ,
            InThinBox E H c N δ z →
            ‖(ψ z : Plane)‖ ≤ C*(N/F+F*δ*N)+C_F) ∧
          (∀ z w : Λ, (∀ i, -H ≤ (E⁻¹ *ᵥ ((w : Plane)-z)) i) →
            R_F < ‖(w : Plane)-z‖ →
            (ψ w : Plane)-ψ z ∈ g.cone ∧
              ∀ i, r₀ < (ψ w : Plane) i-(ψ z : Plane) i) := by
  obtain ⟨B,hB,hbound⟩ := thin_compact_bounds g
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨B*directionBound g*(c+1), by have := directionBound_pos g; positivity, fun F hF => ?_⟩
  have hF0 : 0 < F := lt_of_lt_of_le zero_lt_one hF
  obtain ⟨b,hb,hmatching⟩ := thin_matching_uniform Λ g hF0
  obtain ⟨R,hR,horder⟩ := thin_order_uniform Λ g hB hH hb hF hr₀
    (fun E hE => ⟨(hbound E hE).1,(hbound E hE).2.2⟩)
  refine ⟨b+B*directionBound g*H*(F⁻¹+F),R,?_,hR,fun E hE => ?_⟩
  · have := directionBound_pos g
    positivity
  obtain ⟨ψ,hψ⟩ := hmatching E hE
  refine ⟨ψ,?_,horder E hE ψ hψ⟩
  intro N δ hN hδ z hz
  have hbox := thin_box_norm_le g hE (hbound E hE).2.2.1 hB0.le hc hN hδ hF0 z hz
  have hn : ‖(ψ z : Plane)‖ ≤ b+‖matrixMap (thinMatrix g E F) z‖ := by
    calc _ = ‖((ψ z : Plane)-matrixMap (thinMatrix g E F) z)+
        matrixMap (thinMatrix g E F) z‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hψ z) le_rfl)
  linarith only [hn,hbox]

end AhlbergHoffman.Strict.R415.P4
