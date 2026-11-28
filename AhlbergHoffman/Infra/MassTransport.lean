/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# The mass-transport principle

Let `G` be a countable additive group, `P` a finite measure on `α`, and `τ z : α → α` a
measure-preserving map for each `z : G` (in the application `τ` is a measure-preserving action of
`ℤ²` by translations on a stationary extension; only the measure preservation of each `τ z` is
used, not the action property). A *transport* is a measurable-in-`ω` family `m ω x y ∈ [0, ∞]` of
mass sent from `x` to `y`. It is *covariant* if
`m (τ z ω) x y = m ω (x + z) (y + z)`.

Worked example: if `m ω x y = 1` exactly when `y = x + e (τ x ω)` for a measurable `e`, so that each
vertex sends one unit of mass to its successor, then covariance holds when the rule is read off the
environment seen from `x` (this uses `τ x (τ z ω) = τ (x + z) ω`, i.e. the action property); the principle then says that
the expected number of vertices whose successor is `0` equals the expected outgoing mass `1`.
In general: `∫⁻ ∑' y, m ω 0 y = ∫⁻ ∑' x, m ω x 0`.

* `AhlbergHoffman.MassTransport.lintegral_tsum_out_eq_in`: the principle;
* `AhlbergHoffman.MassTransport.ae_forall_tsum_in_lt_top`: outgoing mass at most one almost
  surely implies finite incoming mass at every vertex, almost surely simultaneously;
* `AhlbergHoffman.MassTransport.lintegral_encard_out_eq_in`: the version for covariant
  relations, counting related vertices.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.MassTransport

variable {G α : Type*} [AddCommGroup G] [Countable G] [MeasurableSpace α] {P : Measure α}
  {τ : G → α → α} {m : α → G → G → ℝ≥0∞}

/-- The mass-transport principle: for a covariant transport,
`E[mass sent out of 0] = E[mass received at 0]`. -/
theorem lintegral_tsum_out_eq_in (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hm : ∀ x y, Measurable fun ω => m ω x y)
    (hcov : ∀ ω z x y, m (τ z ω) x y = m ω (x + z) (y + z)) :
    ∫⁻ ω, ∑' y, m ω 0 y ∂P = ∫⁻ ω, ∑' x, m ω x 0 ∂P := by
  rw [lintegral_tsum (fun y => (hm 0 y).aemeasurable),
    lintegral_tsum (fun x => (hm x 0).aemeasurable)]
  have h : ∀ x, ∫⁻ ω, m ω x 0 ∂P = ∫⁻ ω, m ω 0 (-x) ∂P := fun x => by
    rw [← (hτ (-x)).lintegral_comp (hm x 0)]
    simp [hcov]
  simp_rw [h]
  exact ((Equiv.neg G).tsum_eq (fun y => ∫⁻ ω, m ω 0 y ∂P)).symm

/-- If the outgoing mass is at most one almost surely, the incoming mass is finite at every vertex
simultaneously, almost surely. -/
theorem ae_forall_tsum_in_lt_top [IsFiniteMeasure P] (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hm : ∀ x y, Measurable fun ω => m ω x y)
    (hcov : ∀ ω z x y, m (τ z ω) x y = m ω (x + z) (y + z))
    (hout : ∀ᵐ ω ∂P, ∑' y, m ω 0 y ≤ 1) :
    (∀ᵐ ω ∂P, ∑' x, m ω x 0 < ∞) ∧ ∀ᵐ ω ∂P, ∀ v, ∑' x, m ω x v < ∞ := by
  have h0 : ∀ᵐ ω ∂P, ∑' x, m ω x 0 < ∞ := by
    refine ae_lt_top (Measurable.tsum fun x => hm x 0) ?_
    rw [← lintegral_tsum_out_eq_in hτ hm hcov]
    exact ((lintegral_mono_ae hout).trans_lt (by simp)).ne
  refine ⟨h0, ?_⟩
  rw [ae_all_iff]
  intro v
  have := (hτ v).quasiMeasurePreserving.ae h0
  filter_upwards [this] with ω hω
  have e : ∑' x, m ω x v = ∑' x, m (τ v ω) x 0 := by
    simp_rw [hcov, zero_add]
    exact ((Equiv.addRight v).tsum_eq (fun x => m ω x v)).symm
  rw [e]; exact hω

/-- The mass-transport principle for covariant relations: the expected number of vertices related to
`0` equals the expected number of vertices that `0` relates to. -/
theorem lintegral_encard_out_eq_in {R : α → G → G → Prop} (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hR : ∀ x y, MeasurableSet {ω | R ω x y})
    (hcov : ∀ ω z x y, R (τ z ω) x y ↔ R ω (x + z) (y + z)) :
    ∫⁻ ω, ((Set.encard {y | R ω 0 y} : ℕ∞) : ℝ≥0∞) ∂P
      = ∫⁻ ω, ((Set.encard {x | R ω x 0} : ℕ∞) : ℝ≥0∞) ∂P := by
  classical
  have key := lintegral_tsum_out_eq_in (P := P) (τ := τ)
    (m := fun ω x y => if R ω x y then 1 else 0) hτ
    (fun x y => Measurable.ite (hR x y) measurable_const measurable_const)
    (fun ω z x y => by simp only [hcov])
  have e : ∀ (s : Set G), ∑' y, (if y ∈ s then (1 : ℝ≥0∞) else 0) = (s.encard : ℝ≥0∞) := by
    intro s
    rw [← ENNReal.tsum_set_one, tsum_subtype s (fun _ => (1 : ℝ≥0∞))]
    simp [Set.indicator]
  have e' : ∀ (ω : α) (f : G → Prop), ∑' y, (if f y then (1 : ℝ≥0∞) else 0) = ({y | f y}.encard : ℝ≥0∞) :=
    fun ω f => e {y | f y}
  have h1 : ∀ ω, ∑' y, (if R ω 0 y then (1 : ℝ≥0∞) else 0) = ({y | R ω 0 y}.encard : ℝ≥0∞) :=
    fun ω => e' ω (R ω 0)
  have h2 : ∀ ω, ∑' x, (if R ω x 0 then (1 : ℝ≥0∞) else 0) = ({x | R ω x 0}.encard : ℝ≥0∞) :=
    fun ω => e' ω (fun x => R ω x 0)
  simpa only [h1, h2] using key

end AhlbergHoffman.MassTransport
