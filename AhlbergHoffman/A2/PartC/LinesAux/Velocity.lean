/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartC.BranchAuxPacking
public import AhlbergHoffman.A2.PartC.MarkAux
public import AhlbergHoffman.Statements.IsBigeodesic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Origin

/-!+# Velocities of stationary disjoint bigeodesics

The successor recentering preserves the finite measure restricted to occupation of the origin.
Forward and backward Birkhoff averages give opposite velocities. A positive truncated passage-time
increment, together with the shape theorem, excludes zero velocity. Countably many translations
give the assertion simultaneously at every occupied vertex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem ae_velocity_of_stationary_lines {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {occ : Ω → Set (ℤ × ℤ)} {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) (hs : ∀ x, Measurable fun w => s w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧ s (τ z w) x = s w (x + z))
    (hline : ∀ᵐ w ∂Q, ∀ x ∈ occ w, x + s w x ∈ occ w ∧ (∃! y, y ∈ occ w ∧ y + s w y = x) ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧ ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) :
    ∀ᵐ w ∂Q, ∀ x ∈ occ w, ∃ V : Plane, V ≠ 0 ∧ ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧
      (∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ n)) atTop (𝓝 V) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ (-(n : ℤ)))) atTop (𝓝 (-V)) := by
  have hroot := Velocity.ae_velocity_at_origin P hP hE hocc hs hcov hline
  filter_upwards [hE.ae_forall_act hroot, hcov] with w hw hc x hx
  have hx0 : 0 ∈ occ (τ x w) := (hc x 0).1.2 (by simpa only [zero_add] using hx)
  obtain ⟨V, hV, ℓ, hℓ, h0, hfollow, hf, hb⟩ := hw x hx0
  refine ⟨V, hV, (fun i => ℓ i + x), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hr : (fun k : ℕ => ℓ (i + k)) ∈ rays (R418.envAct x (π w)) (ℓ i) := by
      refine ⟨by simp only [Nat.cast_zero, add_zero], ?_⟩
      rw [← hE.factor_act]
      exact hℓ i
    exact ((R418.Trap.mem_rays_envAct_iff x (π w) (ℓ i) (fun k : ℕ => ℓ (i + k))).1 hr).2
  · change ℓ 0 + x = x
    rw [h0, zero_add]
  · intro i
    refine ⟨(hc x (ℓ i)).1.1 (hfollow i).1, ?_⟩
    change ℓ (i + 1) + x = (ℓ i + x) + s w (ℓ i + x)
    rw [(hfollow i).2, ← (hc x (ℓ i)).2]
    abel
  · have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [R418.toPlane_add, smul_add, zero_smul, add_zero] using
      hf.add (hinv.smul_const (toPlane x))
  · have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [R418.toPlane_add, smul_add, zero_smul, add_zero] using
      hb.add (hinv.smul_const (toPlane x))

end AhlbergHoffman.A2.PartC
