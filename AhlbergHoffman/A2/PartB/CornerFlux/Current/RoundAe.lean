/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Round

/-!
# The round trip of the marked shifts, almost everywhere
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

namespace Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The conditions making the marked shifts by `z` and `-z` inverse at `(ω, t)`. -/
def RoundAt (L : Config → ℝ) (B : Config → ℝ → Cocycle) (z : Vertex) (ω : Config) (t : ℝ) :
    Prop :=
  mShift B (latticeShift z ω) (-z) (rParam L B ω z t) * mShift B ω z t = 1 ∧
    rParam L B (latticeShift z ω) (-z) (rParam L B ω z t) = t ∧ Profile B ω t 0 = 0

theorem measurableSet_roundAt
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (z : Vertex) : MeasurableSet {q : Config × ℝ | RoundAt L B z q.1 q.2} := by
  have hθ : Measurable (fun q : Config × ℝ => latticeShift z q.1) :=
    (measurable_latticeShift z).comp measurable_fst
  have hr := Marked.measurable_rParam hd L z
  have hq : Measurable (fun q : Config × ℝ => (latticeShift z q.1, rParam L B q.1 z q.2)) :=
    hθ.prodMk hr
  have h1 : Measurable (fun q : Config × ℝ =>
      mShift B (latticeShift z q.1) (-z) (rParam L B q.1 z q.2)) :=
    (Marked.measurable_mShift hd (-z)).comp hq
  have h2 : Measurable (fun q : Config × ℝ =>
      rParam L B (latticeShift z q.1) (-z) (rParam L B q.1 z q.2)) :=
    (Marked.measurable_rParam hd L (-z)).comp hq
  have h3 := Marked.measurable_mShift hd z
  have h4 := Marked.measurable_profile hd (B := B) 0
  unfold RoundAt
  simp only [ofPred_and]
  exact (measurableSet_eq_fun (h1.mul h3) measurable_const).inter
    ((measurableSet_eq_fun h2 measurable_snd).inter
      (measurableSet_eq_fun h4 measurable_const))

variable {Ga Gb : Config → Vertex → Ray}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

theorem ae_roundAt
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    {z : Vertex} {ω : Config}
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hω' : VariationPath (latticeShift z ω) Ga Gb (L (latticeShift z ω)) (B (latticeShift z ω))
      (τ (latticeShift z ω)) (σ (latticeShift z ω)) (Ba (latticeShift z ω))
      (Bb (latticeShift z ω)))
    (hcov : ∀ t, t ∈ Icc 0 (L ω) → ∀ x y,
      B (latticeShift z ω) (rParam L B ω z t) x y = B ω t (x + z) (y + z))
    (hlen : rParam L B ω z (L ω) = L (latticeShift z ω))
    (himg : rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)), RoundAt L B z ω t := by
  have h4 := ae_mShift_mul hd hω hω' hcov hlen himg
  filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with t ht htm
  refine ⟨ht, rParam_rParam hd hω hω' hlen himg h4 htm, ?_⟩
  have hev : (fun r => B ω r 0 0) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Icc_mem_nhds htm.1 htm.2] with r hr
    exact (hω.additive r hr).self 0
  unfold Profile
  rw [hev.deriv_eq]
  simp

theorem ae_levelMeasure_roundAt (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (z : Vertex) :
    ∀ᵐ p ∂levelMeasure P L, RoundAt L B z p.1 p.2.1 := by
  refine ae_levelMeasure_of_fibre hfam.length_measurable
    (measurableSet_roundAt hfam.deriv_measurable z) ?_
  have hmp := hP.ergodic.1 z
  have hpath' := hmp.quasiMeasurePreserving.ae hpath
  filter_upwards [hpath, hpath', hfam.coordinate_covariant z, hfam.param_length z,
    hfam.param_image z] with ω h1 h2 h3 h4 h5
  exact ae_roundAt hfam.deriv_measurable h1 h2 h3 h4 h5

/-- The marked shift by `-z` undoes the marked shift by `z`. -/
theorem markedShift_neg_markedShift {z : Vertex} {p : LevelBase}
    (h : TransAt L B z p.1 p.2.1) (hr : RoundAt L B z p.1 p.2.1) :
    markedShift L B (-z) (markedShift L B z p) = p := by
  obtain ⟨hm, hrr, h0⟩ := hr
  have hmpos := h.1
  have hprof := h.2.2.2 (-z)
  rw [neg_add_cancel, h0] at hprof
  obtain ⟨ω, t, s⟩ := p
  simp only [markedShift] at *
  refine Prod.ext ?_ (Prod.ext hrr ?_)
  · simp only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]
  · simp only
    rw [hprof]
    have hm' : mShift B (latticeShift z ω) (-z) (rParam L B ω z t) = (mShift B ω z t)⁻¹ :=
      eq_inv_of_mul_eq_one_left hm
    rw [hm']
    field_simp
    ring

end Cur

end AhlbergHoffman.A2.PartB.CornerFlux
