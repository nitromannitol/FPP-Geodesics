/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.NearMidpoint

/-!
# Proof of `AhlbergHoffman.A2.midpoint_decay`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/MidpointDecay.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem 1.1**. Under A2, for all deterministic sequences `u_k, v_k ∈ ℤ²`
with `min(‖u_k‖_∞, ‖v_k‖_∞) → ∞`, `P(0 ∈ Geo(u_k, v_k)) → 0`; equivalently
`sup_{min(‖u‖_∞, ‖v‖_∞) ≥ R} P(0 ∈ Geo(u, v)) → 0` as `R → ∞`. -/
theorem midpoint_decay (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∀ u v : ℕ → ℤ × ℤ,
      Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
      Tendsto (fun k => P {ω | ∃ p : grid.Walk (u k) (v k), IsGeodesic ω p ∧
        (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0)) ∧
    Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}) atTop (𝓝 0) :=
  by
  have h2 := Prescribed.midpoint_sup_decay P hP
  refine ⟨fun u v huv => ?_, h2⟩
  set m : ℕ → ℤ := fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) with hm
  have hR : Tendsto (fun k => (m k).toNat) atTop atTop :=
    tendsto_atTop.2 fun b => (tendsto_atTop.1 huv b).mono fun k hk => by omega
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2.comp hR)
    (fun k => zero_le) (fun k => ?_)
  have hnn : 0 ≤ m k := le_min (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _))
  have hk : (((m k).toNat : ℕ) : ℤ) ≤ min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) := by
    rw [Int.toNat_of_nonneg hnn]
  exact le_iSup₂_of_le (u k) (v k) (le_iSup_of_le hk le_rfl)

end AhlbergHoffman.A2.Prescribed.Main
