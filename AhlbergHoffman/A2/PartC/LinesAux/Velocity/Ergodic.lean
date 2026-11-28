/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.TwoSided
public import AhlbergHoffman.R418.Basic.Plane

/-! # Opposite orbit averages and positive conditional means -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Velocity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}

/-- Strict positivity is retained by conditional expectation on a finite measure space. -/
theorem ae_pos_condExp [IsFiniteMeasure Q] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f Q)
    (hp : ∀ᵐ w ∂Q, 0 < f w) : ∀ᵐ w ∂Q, 0 < Q[f | m] w := by
  let B : Set Ω := {w | Q[f | m] w ≤ 0}
  have hBm : MeasurableSet[m] B :=
    measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hB : @MeasurableSet Ω mΩ B := hm _ hBm
  have hnonneg : 0 ≤ᵐ[Q] f := hp.mono fun _ h => h.le
  have hc : 0 ≤ᵐ[Q] Q[f | m] := condExp_nonneg hnonneg
  have hI : ∫ w in B, f w ∂Q = 0 := by
    rw [← setIntegral_condExp hm hf hBm]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hB] with w hw hwB
    exact le_antisymm hwB hw
  have hz : f =ᵐ[Q.restrict B] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hnonneg) hf.restrict).1 hI
  have hnull : Q B = 0 := by
    have hh : ∀ᵐ w ∂Q.restrict B, False := by
      filter_upwards [hz, ae_restrict_of_ae hp] with w hw hwp
      exact hwp.ne' hw
    simpa using (ae_iff.1 hh)
  apply ae_iff.2
  simpa only [not_lt] using hnull

omit mΩ in
theorem birkhoffAverage_plane_components (T : Ω → Ω) (f : Ω → Plane) (n : ℕ) (w : Ω) :
    birkhoffAverage ℝ T f n w =
      birkhoffAverage ℝ T (fun w => f w 0) n w • toPlane (1, 0) +
      birkhoffAverage ℝ T (fun w => f w 1) n w • toPlane (0, 1) := by
  ext i
  fin_cases i <;> simp [birkhoffAverage, birkhoffSum, toPlane, Finset.sum_apply]

/-- Forward averages and backward averages starting one step back have the same limit.
This is Birkhoff for `T` and `T.symm`, with equality of their invariant sigma algebras. -/
theorem ae_two_orbit_averages [IsFiniteMeasure Q] {T : Ω ≃ᵐ Ω}
    (hT : MeasurePreserving T Q Q) {f : Ω → Plane}
    (hf : ∀ i : Fin 2, Integrable (fun w => f w i) Q) :
    ∀ᵐ w ∂Q, ∃ V : Plane,
      Tendsto (fun n => birkhoffAverage ℝ T f n w) atTop (𝓝 V) ∧
      Tendsto (fun n => birkhoffAverage ℝ T.symm f n (T.symm w)) atTop (𝓝 V) := by
  let c : (Fin 2) → Ω → ℝ := fun i => Q[(fun w => f w i) | MeasurableSpace.invariants T]
  have hback : ∀ i : Fin 2, ∀ᵐ w ∂Q,
      Tendsto (fun n => birkhoffAverage ℝ T.symm (fun w => f w i) n (T.symm w))
        atTop (𝓝 (c i w)) := by
    intro i
    have hh := ae_tendsto_birkhoffAverage_condExp (hT.symm T) (hf i)
    rw [invariants_symm] at hh
    filter_upwards [(hT.symm T).quasiMeasurePreserving.ae hh] with w hw
    have hi : c i (T.symm w) = c i w := by
      have he := congrFun (condExp_invariants_comp (μ := Q) (T := (T : Ω → Ω))
        (fun w => f w i)) (T.symm w)
      simpa only [Function.comp_apply, T.apply_symm_apply] using he.symm
    change Tendsto _ atTop (𝓝 (c i (T.symm w))) at hw
    rwa [hi] at hw
  filter_upwards [ae_tendsto_birkhoffAverage_condExp hT (hf 0),
    ae_tendsto_birkhoffAverage_condExp hT (hf 1), hback 0, hback 1]
      with w h0 h1 hb0 hb1
  refine ⟨c 0 w • toPlane (1, 0) + c 1 w • toPlane (0, 1), ?_, ?_⟩
  · simpa only [birkhoffAverage_plane_components] using
      (h0.smul_const (toPlane (1, 0))).add (h1.smul_const (toPlane (0, 1)))
  · simpa only [birkhoffAverage_plane_components] using
      (hb0.smul_const (toPlane (1, 0))).add (hb1.smul_const (toPlane (0, 1)))

end AhlbergHoffman.A2.PartC.Velocity
