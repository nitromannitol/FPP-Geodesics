/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Ergodic
public import AhlbergHoffman.A2.Shape.ShiftAction

/-!
# The square-average ergodic theorem for lattice shifts (part 1)

Proved from the generic square-average theorem (iterated square averages and joint ergodicity) and the
shift action of `ℤ²`:

* `Spine.ae_tendsto_squareAverage_of_commute`: the iterated square averages in both orders give two limits
  `E[E[f | 𝓘(T₁)] | 𝓘(T₂)]` and `E[E[f | 𝓘(T₂)] | 𝓘(T₁)]` of the same square averages (the maps
  commute), so the limit is invariant under `T₂` and almost everywhere under `T₁`; joint ergodicity makes it
  almost everywhere constant, and the tower property identifies the constant as `∫ f`;
* `Spine.ae_tendsto_latticeSquareAverage`: the case `T₁ = θ_{(1,0)}`, `T₂ = θ_{(0,1)}` under
  full-group ergodicity (the shift action rewrites the square sums, and gives joint ergodicity).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.Spine

/-- **The square-average ergodic theorem, generic form.** -/
theorem ae_tendsto_squareAverage_of_commute {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α} (h₁ : MeasurePreserving T₁ μ μ)
    (h₂ : MeasurePreserving T₂ μ μ) (hcomm : ∀ x, T₁ (T₂ x) = T₂ (T₁ x))
    (herg : ∀ s : Set α, MeasurableSet s → T₁ ⁻¹' s = s → T₂ ⁻¹' s = s → μ s = 0 ∨ μ s = 1)
    {r : ℝ≥0∞} (hr : 1 < r) {f : α → ℝ} (hf : MemLp f r μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * N + 1) ^ 2) atTop
      (𝓝 (∫ y, f y ∂μ)) := by
  set L₁₂ := μ[μ[f | MeasurableSpace.invariants T₁] | MeasurableSpace.invariants T₂] with hL₁₂
  set L₂₁ := μ[μ[f | MeasurableSpace.invariants T₂] | MeasurableSpace.invariants T₁] with hL₂₁
  -- the integer powers of the two maps commute
  have hpow : ∀ (i j : ℤ) (x : α),
      (T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x) = (T₂.toEquiv ^ j) ((T₁.toEquiv ^ i) x) := by
    have hc : Commute T₁.toEquiv T₂.toEquiv := Equiv.ext fun x => hcomm x
    intro i j x
    have h := (hc.zpow_zpow i j).eq
    exact congrArg (fun σ : Equiv.Perm α => σ x) h
  have hA := ae_tendsto_squareAverage_condExp_condExp h₁ h₂ hr hf
  have hB := ae_tendsto_squareAverage_condExp_condExp h₂ h₁ hr hf
  -- the two orders give the same square sums
  have hsum : ∀ (N : ℕ) (x : α),
      (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f ((T₂.toEquiv ^ i) ((T₁.toEquiv ^ j) x))) =
      ∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x)) := by
    intro N x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpow i j x]
  have hL : L₁₂ =ᵐ[μ] L₂₁ := by
    filter_upwards [hA, hB] with x hx hy
    simp only [hsum] at hy
    exact tendsto_nhds_unique hx hy
  -- invariance of the limit under both maps
  have hm₂ : Measurable[MeasurableSpace.invariants T₂] L₁₂ :=
    stronglyMeasurable_condExp.measurable
  have hm₁ : Measurable[MeasurableSpace.invariants T₁] L₂₁ :=
    stronglyMeasurable_condExp.measurable
  have hT₂ : L₁₂ ∘ T₂ = L₁₂ := MeasurableSpace.comp_eq_of_measurable_invariants hm₂
  have hT₁' : L₂₁ ∘ T₁ = L₂₁ := MeasurableSpace.comp_eq_of_measurable_invariants hm₁
  have hT₁ : L₁₂ ∘ T₁ =ᵐ[μ] L₁₂ := by
    have hc : L₁₂ ∘ T₁ =ᵐ[μ] L₂₁ ∘ T₁ := h₁.quasiMeasurePreserving.ae_eq_comp hL
    rw [hT₁'] at hc
    exact hc.trans hL.symm
  have hmeas : Measurable L₁₂ := hm₂.mono (MeasurableSpace.invariants_le T₂) le_rfl
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_jointlyInvariant h₁ h₂ hcomm herg hmeas hT₁
    (by rw [hT₂])
  -- the constant is the mean of `f`
  have hint : ∫ x, L₁₂ x ∂μ = ∫ x, f x ∂μ := by
    rw [hL₁₂, integral_condExp (MeasurableSpace.invariants_le T₂),
      integral_condExp (MeasurableSpace.invariants_le T₁)]
  have hcf : c = ∫ x, f x ∂μ := by
    rw [← hint, integral_congr_ae hc]
    simp
  filter_upwards [hA, hc] with x hx hcx
  change Tendsto _ atTop (𝓝 (L₁₂ x)) at hx
  rwa [hcx, hcf] at hx

/-- **The square-average ergodic theorem, lattice form**: under full-group ergodicity, the averages of
`F ∈ L^r`, `r > 1`, over the shifts `θ_z`, `z ∈ [-N, N]²`, converge almost surely to `E F`. -/
theorem ae_tendsto_latticeSquareAverage (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {r : ℝ≥0∞} (hr : 1 < r) {F : Config → ℝ} (hF : MemLp F r P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2) atTop (𝓝 (∫ ω, F ω ∂P)) := by
  have h₁ : MeasurePreserving (Shape.shift (1, 0)) P P :=
    hP.1.measurePreserving_shift (1, 0)
  have h₂ : MeasurePreserving (Shape.shift (0, 1)) P P :=
    hP.1.measurePreserving_shift (0, 1)
  have hcomm : ∀ ω, Shape.shift (1, 0) (Shape.shift (0, 1) ω) =
      Shape.shift (0, 1) (Shape.shift (1, 0) ω) := by
    intro ω
    rw [Shape.shift_shift, Shape.shift_shift, add_comm]
  have herg : ∀ s : Set Config, MeasurableSet s → Shape.shift (1, 0) ⁻¹' s = s →
      Shape.shift (0, 1) ⁻¹' s = s → P s = 0 ∨ P s = 1 := fun s hs hs₁ hs₂ =>
    hP.2 s hs (latticeShift_preimage_eq_of_generators hs₁ hs₂)
  filter_upwards [ae_tendsto_squareAverage_of_commute h₁ h₂ hcomm herg hr hF] with ω hω
  simpa only [zpow_shift_apply] using hω

end AhlbergHoffman.A2.Spine
