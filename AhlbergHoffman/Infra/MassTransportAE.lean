/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.MassTransport

/-!
# The mass-transport principle, almost-everywhere version

Versions of the statements of `AhlbergHoffman.Infra.MassTransport` in which `m ω x y` is only
`AEMeasurable` in `ω` (for the relation version, `{ω | R ω x y}` is only null-measurable) and the
covariance `m (τ z ω) x y = m ω (x + z) (y + z)` holds only for almost every `ω`, for each
`z x y`. Each `τ z` is still assumed measure preserving.

* `AhlbergHoffman.MassTransport.lintegral_tsum_out_eq_in_ae`
* `AhlbergHoffman.MassTransport.ae_forall_tsum_in_lt_top_ae`
* `AhlbergHoffman.MassTransport.lintegral_encard_out_eq_in_ae`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AhlbergHoffman.MassTransport

variable {G α : Type*} [AddCommGroup G] [Countable G] [MeasurableSpace α] {P : Measure α}
  {τ : G → α → α} {m : α → G → G → ℝ≥0∞}

/-- The mass-transport principle for almost-everywhere covariant, `AEMeasurable` transports. -/
theorem lintegral_tsum_out_eq_in_ae (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hm : ∀ x y, AEMeasurable (fun ω => m ω x y) P)
    (hcov : ∀ z x y, ∀ᵐ ω ∂P, m (τ z ω) x y = m ω (x + z) (y + z)) :
    ∫⁻ ω, ∑' y, m ω 0 y ∂P = ∫⁻ ω, ∑' x, m ω x 0 ∂P := by
  rw [lintegral_tsum (fun y => hm 0 y), lintegral_tsum (fun x => hm x 0)]
  have h : ∀ x, ∫⁻ ω, m ω x 0 ∂P = ∫⁻ ω, m ω 0 (-x) ∂P := fun x => by
    have h1 : ∫⁻ ω, m ω x 0 ∂P = ∫⁻ ω, m (τ (-x) ω) x 0 ∂P := by
      have := lintegral_map' (μ := P) (f := fun ω => m ω x 0) (g := τ (-x))
        (by rw [(hτ (-x)).map_eq]; exact hm x 0) (hτ (-x)).measurable.aemeasurable
      rwa [(hτ (-x)).map_eq] at this
    rw [h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hcov (-x) x 0] with ω hω
    simpa using hω
  simp_rw [h]
  exact ((Equiv.neg G).tsum_eq (fun y => ∫⁻ ω, m ω 0 y ∂P)).symm

/-- Almost-everywhere version of `ae_forall_tsum_in_lt_top`. -/
theorem ae_forall_tsum_in_lt_top_ae [IsFiniteMeasure P] (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hm : ∀ x y, AEMeasurable (fun ω => m ω x y) P)
    (hcov : ∀ z x y, ∀ᵐ ω ∂P, m (τ z ω) x y = m ω (x + z) (y + z))
    (hout : ∀ᵐ ω ∂P, ∑' y, m ω 0 y ≤ 1) :
    (∀ᵐ ω ∂P, ∑' x, m ω x 0 < ∞) ∧ ∀ᵐ ω ∂P, ∀ v, ∑' x, m ω x v < ∞ := by
  have h0 : ∀ᵐ ω ∂P, ∑' x, m ω x 0 < ∞ := by
    refine ae_lt_top' (AEMeasurable.tsum fun x => hm x 0) ?_
    rw [← lintegral_tsum_out_eq_in_ae hτ hm hcov]
    exact ((lintegral_mono_ae hout).trans_lt (by simp)).ne
  refine ⟨h0, ?_⟩
  rw [ae_all_iff]
  intro v
  have h1 := (hτ v).quasiMeasurePreserving.ae h0
  have h2 : ∀ᵐ ω ∂P, ∀ x, m (τ v ω) x 0 = m ω (x + v) (0 + v) :=
    ae_all_iff.2 fun x => hcov v x 0
  filter_upwards [h1, h2] with ω hω hω2
  have e : ∑' x, m ω x v = ∑' x, m (τ v ω) x 0 := by
    simp_rw [hω2, zero_add]
    exact ((Equiv.addRight v).tsum_eq (fun x => m ω x v)).symm
  rw [e]; exact hω

/-- Almost-everywhere version of `lintegral_encard_out_eq_in`. -/
theorem lintegral_encard_out_eq_in_ae {R : α → G → G → Prop}
    (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hR : ∀ x y, NullMeasurableSet {ω | R ω x y} P)
    (hcov : ∀ z x y, ∀ᵐ ω ∂P, R (τ z ω) x y ↔ R ω (x + z) (y + z)) :
    ∫⁻ ω, ((Set.encard {y | R ω 0 y} : ℕ∞) : ℝ≥0∞) ∂P
      = ∫⁻ ω, ((Set.encard {x | R ω x 0} : ℕ∞) : ℝ≥0∞) ∂P := by
  classical
  have key := lintegral_tsum_out_eq_in_ae (P := P) (τ := τ)
    (m := fun ω x y => if R ω x y then 1 else 0) hτ
    (fun x y => by
      have : AEMeasurable (Set.indicator {ω | R ω x y} (fun _ => (1 : ℝ≥0∞))) P :=
        aemeasurable_const.indicator₀ (hR x y)
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp [Set.indicator])
    (fun z x y => by
      filter_upwards [hcov z x y] with ω hω
      simp only [hω])
  have e : ∀ (s : Set G), ∑' y, (if y ∈ s then (1 : ℝ≥0∞) else 0) = (s.encard : ℝ≥0∞) := by
    intro s
    rw [← ENNReal.tsum_set_one, tsum_subtype s (fun _ => (1 : ℝ≥0∞))]
    simp [Set.indicator]
  have h1 : ∀ ω, ∑' y, (if R ω 0 y then (1 : ℝ≥0∞) else 0) = ({y | R ω 0 y}.encard : ℝ≥0∞) :=
    fun ω => e {y | R ω 0 y}
  have h2 : ∀ ω, ∑' x, (if R ω x 0 then (1 : ℝ≥0∞) else 0) = ({x | R ω x 0}.encard : ℝ≥0∞) :=
    fun ω => e {x | R ω x 0}
  simpa only [h1, h2] using key

end AhlbergHoffman.MassTransport
