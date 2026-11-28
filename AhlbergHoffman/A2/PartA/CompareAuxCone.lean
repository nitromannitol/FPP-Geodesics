/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.R418.Deductions.Geometry

/-!
# Escape in a strict forward cone
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418

theorem tendsto_linear_atTop_of_directed {S : Set Plane} (hS : IsCompact S)
    (hne : S.Nonempty) {g : ℕ → ℤ × ℤ} (hg : IsDirectedIn S g)
    (L : Plane →L[ℝ] ℝ) (hL : ∀ u ∈ S, 0 < L u) :
    Tendsto (fun k => L (toPlane (g k))) atTop atTop := by
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hne L.continuous.continuousOn
  have hc : 0 < L u / 2 := half_pos (hL u hu)
  have hU : {v : Plane | L u / 2 < L v} ∈ 𝓝ˢ S :=
    (isOpen_lt continuous_const L.continuous).mem_nhdsSet.mpr fun v hv =>
      lt_of_lt_of_le (half_lt_self (hL u hu)) (hmin hv)
  have hbound : ∀ᶠ k in atTop, L u / 2 * ‖toPlane (g k)‖ ≤ L (toPlane (g k)) := by
    filter_upwards [hg.2 hU, hg.1.eventually (Filter.eventually_cofinite_ne 0)] with k hk hkg
    have hng : toPlane (g k) ≠ 0 := by
      intro hz
      apply hkg
      have h₀ := congrArg (fun v : Plane => v 0) hz
      have h₁ := congrArg (fun v : Plane => v 1) hz
      simp [toPlane] at h₀ h₁
      exact Prod.ext h₀ h₁
    have hn : 0 < ‖toPlane (g k)‖ := norm_pos_iff.mpr hng
    change L u / 2 < L (unitDir (g k)) at hk
    rw [unitDir, map_smul, smul_eq_mul] at hk
    calc
      L u / 2 * ‖toPlane (g k)‖ ≤
          (‖toPlane (g k)‖⁻¹ * L (toPlane (g k))) * ‖toPlane (g k)‖ :=
        mul_le_mul_of_nonneg_right hk.le hn.le
      _ = L (toPlane (g k)) := by field_simp
  exact tendsto_atTop_mono' atTop hbound
    ((tendsto_norm_toPlane_cofinite.comp hg.1).const_mul_atTop hc)

end AhlbergHoffman.A2.PartA
