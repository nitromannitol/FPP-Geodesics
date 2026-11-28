/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.Infra.Ergodic.TwoSided
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orbit velocities by Birkhoff's theorem

Forward and backward averages of a bounded planar field along the orbits of a measure-preserving
bijection converge almost everywhere to the same limit, the conditional expectation onto the
invariant σ-algebra.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB

open MeasureTheory Filter Topology

open MeasureTheory Filter in
def OrbitVelocity {X : Type*} (S R : X → X) (d : X → Plane) (v : X → Plane) (x : X) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ k ∈ Finset.range n, d (S^[k] x)) atTop (𝓝 (v x)) ∧
  Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • -∑ k ∈ Finset.range n, d (R^[k+1] x)) atTop (𝓝 (-v x))

theorem tendsto_plane_of_coord {u : ℕ → Plane} {w : Plane}
    (h : ∀ i : Fin 2, Tendsto (fun n => u n i) atTop (𝓝 (w i))) :
    Tendsto u atTop (𝓝 w) := by
  have : Tendsto (fun n => WithLp.ofLp (u n)) atTop (𝓝 (WithLp.ofLp w)) :=
    tendsto_pi_nhds.2 h
  exact ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous.tendsto _).comp this

theorem tendsto_backward_avg {X : Type*} (R : X → X) (f : X → ℝ) (x : X) (L : ℝ)
    (h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (R^[k] x)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (R^[k+1] x)) atTop (𝓝 L) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 h
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 + (n:ℝ)⁻¹) *
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), f (R^[k] x)) - f x * (n:ℝ)⁻¹)
      atTop (𝓝 ((1 + 0) * L - f x * 0)) :=
    ((tendsto_const_nhds.add hn).mul h1).sub (tendsto_const_nhds.mul hn)
  rw [show (1 + 0) * L - f x * 0 = L by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_range_succ' _ n]
  simp only [Function.iterate_zero, id_eq]
  push_cast
  field_simp
  ring

theorem exists_orbitVelocity
    {X : Type*} [MeasurableSpace X] (M : Measure X) [IsFiniteMeasure M]
    (S R : X → X) (hSR : Function.LeftInverse R S ∧ Function.RightInverse R S)
    (hS : MeasurePreserving S M M) (hR : MeasurePreserving R M M)
    (d : X → Plane) (hd : Measurable d) (hbound : ∃ C, ∀ x, ‖d x‖ ≤ C) :
    ∃ v : X → Plane, Measurable v ∧ Integrable v M ∧
      (∀ᵐ x ∂M, OrbitVelocity S R d v x) ∧
      ∫ x, v x ∂M = ∫ x, d x ∂M := by
  obtain ⟨C, hC⟩ := hbound
  let T : X ≃ᵐ X := ⟨⟨S, R, hSR.1, hSR.2⟩, hS.measurable, hR.measurable⟩
  have hTS : ⇑T = S := rfl
  have hTR : ⇑T.symm = R := rfl
  have hinv : MeasurableSpace.invariants R = MeasurableSpace.invariants S := by
    rw [← hTR, ← hTS]; exact invariants_symm T
  let f : Fin 2 → X → ℝ := fun i x => d x i
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable.comp hd
  have hfi : ∀ i, Integrable (f i) M := fun i =>
    Integrable.of_bound (hfm i).aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
      simpa [f] using (PiLp.norm_apply_le (d x) i).trans (hC x))
  let c : Fin 2 → X → ℝ := fun i => M[f i | MeasurableSpace.invariants S]
  have hcm : ∀ i, Measurable (c i) := fun i => measurable_condExp_invariants (μ := M) (T := S) _
  let v : X → Plane := fun x => WithLp.toLp 2 (fun i => c i x)
  have hvi : ∀ i x, v x i = c i x := fun _ _ => rfl
  have hvm : Measurable v := by
    have : Measurable (fun x => (fun i => c i x : Fin 2 → ℝ)) := Measurable.of_eval hcm
    exact (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous.measurable.comp this
  have hvint : ∀ i, Integrable (c i) M := fun i => integrable_condExp
  refine ⟨v, hvm, ?_, ?_, ?_⟩
  · have hv : v = fun x => ∑ i, c i x • EuclideanSpace.single i (1 : ℝ) := by
      funext x; ext j; simp [hvi]
      fin_cases j <;> simp
    rw [hv]
    exact integrable_finsetSum _ fun i _ => (hvint i).smul_const _
  · have hF : ∀ i, ∀ᵐ x ∂M, Tendsto (fun n : ℕ => birkhoffAverage ℝ S (f i) n x) atTop
        (𝓝 (c i x)) := fun i => ae_tendsto_birkhoffAverage_condExp hS (hfi i)
    have hB : ∀ i, ∀ᵐ x ∂M, Tendsto (fun n : ℕ => birkhoffAverage ℝ R (f i) n x) atTop
        (𝓝 (c i x)) := fun i => by
      have := ae_tendsto_birkhoffAverage_condExp hR (hfi i)
      rwa [hinv] at this
    filter_upwards [ae_all_iff.2 hF, ae_all_iff.2 hB] with x hx1 hx2
    refine ⟨tendsto_plane_of_coord fun i => ?_, tendsto_plane_of_coord fun i => ?_⟩
    · simpa [birkhoffAverage, birkhoffSum, f, hvi, PiLp.smul_apply, WithLp.ofLp_sum] using hx1 i
    · have := (tendsto_backward_avg R (f i) x (c i x)
        (by simpa [birkhoffAverage, birkhoffSum] using hx2 i)).neg
      simpa [f, hvi, PiLp.smul_apply, WithLp.ofLp_sum] using this
  · have hdi : Integrable d M :=
      Integrable.of_bound hd.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    have hvi' : Integrable v M := by
      have hv : v = fun x => ∑ i, c i x • EuclideanSpace.single i (1 : ℝ) := by
        funext x; ext j; simp [hvi]
        fin_cases j <;> simp
      rw [hv]
      exact integrable_finsetSum _ fun i _ => (hvint i).smul_const _
    ext i
    have h1 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hvi'
    have h2 := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hdi
    have h3 : ∫ x, c i x ∂M = ∫ x, f i x ∂M := integral_condExp (MeasurableSpace.invariants_le S)
    have e1 : (∫ x, v x ∂M) i = ∫ x, c i x ∂M := by simpa [hvi] using h1.symm
    have e2 : (∫ x, d x ∂M) i = ∫ x, f i x ∂M := by simpa [f] using h2.symm
    rw [e1, e2]
    exact h3

theorem exists_unit_kernel (ℓ : Plane →L[ℝ] ℝ) :
    ∃ u : Plane, ‖u‖ = 1 ∧ ℓ u = 0 := by
  let e0 : Plane := EuclideanSpace.single 0 1
  let e1 : Plane := EuclideanSpace.single 1 1
  let w : Plane := ℓ e1 • e0 - ℓ e0 • e1
  have hw : ℓ w = 0 := by simp [w]; ring
  by_cases h : w = 0
  · have a0 : w 0 = 0 := by rw [h]; rfl
    have a1 : w 1 = 0 := by rw [h]; rfl
    simp [w, e0, e1] at a0 a1
    exact ⟨e0, by simp [e0], by simpa [e0] using a1⟩
  · refine ⟨‖w‖⁻¹ • w, ?_, by simp [hw]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

end AhlbergHoffman.A2.PartB
