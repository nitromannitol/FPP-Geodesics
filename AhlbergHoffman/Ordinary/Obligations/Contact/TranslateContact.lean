/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# Translation cofinality

Source: Part I, Section 8 ("covariant by translation cofinality"), Part I, Section 7 (the filter `z → K`).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Translation cofinality** (Part I, Section 8). For a compact set `K` of directions, the filter of terminals `z → K`
is invariant under translation by a lattice vector: `z + v → K` whenever `z → K`. -/
theorem tendsto_add_toContact (K : Set Plane) (hK : IsCompact K) (v : ℤ × ℤ) :
    Tendsto (fun z : ℤ × ℤ => z + v) (toContact K) (toContact K) := by
  by_cases hne : K.Nonempty
  · have hcof : Tendsto (fun z : ℤ × ℤ => z) (toContact K) cofinite :=
      tendsto_id.mono_right inf_le_left
    have hdir := ((tendsto_toContact_iff hK hne).1
      (tendsto_id : Tendsto (fun z : ℤ × ℤ => z) (toContact K) (toContact K))).2
    apply (tendsto_toContact_iff hK hne).2
    refine ⟨(Equiv.addRight v).injective.tendsto_cofinite.comp hcof, ?_⟩
    have hn : Tendsto (fun z : ℤ × ℤ => ‖toPlane z‖) (toContact K) atTop :=
      Shape.tendsto_norm_toPlane_cofinite.comp hcof
    have hd : Tendsto (fun z : ℤ × ℤ => 2 * ‖toPlane v‖ / ‖toPlane z‖)
        (toContact K) (𝓝 0) := by
      simpa [div_eq_mul_inv] using hn.inv_tendsto_atTop.const_mul (2 * ‖toPlane v‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => Metric.infDist_nonneg) ?_
      (by simpa using hdir.add hd)
    filter_upwards [hcof.eventually (eventually_cofinite_ne 0)] with z hz
    refine (Metric.infDist_le_infDist_add_dist (y := unitDir z)).trans
      (add_le_add le_rfl ?_)
    rw [dist_eq_norm, unitDir, unitDir]
    refine (R418.Trap.norm_unitDir_sub_le (Shape.toPlane_ne_zero hz)).trans (le_of_eq ?_)
    rw [R418.toPlane_add, add_sub_cancel_left]
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hKempty, toContact]

end AhlbergHoffman.Ordinary
