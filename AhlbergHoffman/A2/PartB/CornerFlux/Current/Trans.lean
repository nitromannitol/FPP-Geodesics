/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Chain

/-!
# The translated profile law

`TransAt z ω t` records that the marked shift by `z` sends the profile at `(ω, t)` to the
increasing affine change `u ↦ (u - a_t(z)) / m_z(t)` of the profile seen from `z`, with a positive
speed and a parameter strictly inside the shifted variation interval.  It holds for almost every
state of the level measure.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

namespace Cur

variable (L : Config → ℝ) (B : Config → ℝ → Cocycle)

/-- The translated profile law at `(ω, t)` for the shift by `z`. -/
def TransAt (z : Vertex) (ω : Config) (t : ℝ) : Prop :=
  0 < mShift B ω z t ∧ 0 < rParam L B ω z t ∧
    rParam L B ω z t < L (latticeShift z ω) ∧
    ∀ x, Profile B (latticeShift z ω) (rParam L B ω z t) x =
      (Profile B ω t (x + z) - Profile B ω t z) / mShift B ω z t

variable {L B}

/-- The translated profile law is a measurable condition. -/
theorem measurableSet_transAt
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) (z : Vertex) :
    MeasurableSet {q : Config × ℝ | TransAt L B z q.1 q.2} := by
  have hm := Marked.measurable_mShift hd z
  have hr := Marked.measurable_rParam hd L z
  have hθ : Measurable (fun q : Config × ℝ => latticeShift z q.1) :=
    (measurable_latticeShift z).comp measurable_fst
  have hLθ : Measurable (fun q : Config × ℝ => L (latticeShift z q.1)) := hL.comp hθ
  have hprof : ∀ x, Measurable (fun q : Config × ℝ => Profile B q.1 q.2 x) := fun x => hd 0 x
  have hprof' : ∀ x, Measurable (fun q : Config × ℝ =>
      Profile B (latticeShift z q.1) (rParam L B q.1 z q.2) x) := fun x =>
    (hprof x).comp (hθ.prodMk hr)
  unfold TransAt
  simp only [ofPred_and, ofPred_forall]
  refine ((measurableSet_lt measurable_const hm).inter ((measurableSet_lt measurable_const hr).inter
    ((measurableSet_lt hr hLθ).inter (MeasurableSet.iInter fun x => ?_))))
  exact measurableSet_eq_fun (hprof' x) (((hprof (x + z)).sub (hprof z)).div hm)

/-- The coordinates of a configuration with a variation path are differentiable almost everywhere. -/
theorem ae_differentiableAt_coordinate {ω : Config} {Ga Gb : Config → Vertex → Ray}
    {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      ∀ x y, DifferentiableAt ℝ (fun r => B ω r x y) t := by
  have hL := hω.length_pos.le
  have : ∀ x y, ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      DifferentiableAt ℝ (fun r => B ω r x y) t := by
    intro x y
    have hbv : BoundedVariationOn (fun t => B ω t x y) (uIcc 0 (L ω)) := by
      rw [uIcc_of_le hL]; exact hω.boundedVariation_coordinate x y
    have := hbv.ae_differentiableAt_of_mem_uIcc
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [this] with u hu hum
    exact hu (by rw [uIcc_of_le hL]; exact ⟨hum.1.le, hum.2.le⟩)
  exact ae_all_iff.2 fun x => ae_all_iff.2 (this x)

variable {Ga Gb : Config → Vertex → Ray}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

/-- The translated profile law holds almost everywhere in the parameter. -/
theorem ae_transAt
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
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)), TransAt L B z ω t := by
  filter_upwards [ae_deriv_chain hd hω hω' hcov hlen himg, ae_differentiableAt_coordinate hω,
    ae_restrict_mem measurableSet_Ioo] with t hc hdf htm
  have hK := Marked.shiftConst_pos z
  have hmpos : 0 < mShift B ω z t := lt_of_lt_of_le (inv_pos.2 hK) hc.1.1
  have hr := rParam_mem_Ioo hd hω hlen htm
  refine ⟨hmpos, hr.1, hr.2, fun x => ?_⟩
  have h1 := hc.2 0 x
  have hev : (fun r => B ω r (0 + z) (x + z)) =ᶠ[𝓝 t]
      fun r => B ω r 0 (x + z) - B ω r 0 z := by
    filter_upwards [Icc_mem_nhds htm.1 htm.2] with r hr
    rw [(hω.additive r hr).eq_sub (0 + z) (x + z), zero_add]
  rw [eq_div_iff hmpos.ne']
  change deriv (fun r => B (latticeShift z ω) r 0 x) (rParam L B ω z t) * mShift B ω z t = _
  rw [h1, hev.deriv_eq, deriv_fun_sub (hdf 0 (x + z)) (hdf 0 z)]
  rfl

/-- An almost-everywhere statement in `(ω, t)` holds almost everywhere for the level measure. -/
theorem ae_levelMeasure_of_fibre {P : Measure Config} [IsProbabilityMeasure P]
    (hL : Measurable L) {Q : Config → ℝ → Prop}
    (hQ : MeasurableSet {q : Config × ℝ | Q q.1 q.2})
    (h : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)), Q ω t) :
    ∀ᵐ p ∂levelMeasure P L, Q p.1 p.2.1 := by
  rw [ae_iff]
  have hN : MeasurableSet {p : LevelBase | ¬ Q p.1 p.2.1} :=
    (hQ.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).compl
  rw [Marked.levelMeasure_apply hL hN]
  refine (lintegral_congr_ae (g := fun _ => 0) (h.mono fun ω hω => ?_)).trans lintegral_zero
  have hsub : Prod.mk ω ⁻¹' {p : LevelBase | ¬ Q p.1 p.2.1} ⊆
      {t | ¬ Q ω t} ×ˢ (univ : Set ℝ) := fun y hy => ⟨hy, mem_univ _⟩
  refine measure_mono_null hsub ?_
  unfold Marked.slab
  rw [Measure.prod_prod]
  have : (volume.restrict (Ioo 0 (L ω))) {t | ¬ Q ω t} = 0 := ae_iff.1 hω
  rw [this, zero_mul]


/-- The translated profile law holds almost everywhere for the level measure. -/
theorem ae_levelMeasure_transAt (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (z : Vertex) :
    ∀ᵐ p ∂levelMeasure P L, TransAt L B z p.1 p.2.1 := by
  refine ae_levelMeasure_of_fibre hfam.length_measurable
    (measurableSet_transAt hfam.deriv_measurable hfam.length_measurable z) ?_
  have hmp := hP.ergodic.1 z
  have hpath' := hmp.quasiMeasurePreserving.ae hpath
  filter_upwards [hpath, hpath', hfam.coordinate_covariant z, hfam.param_length z,
    hfam.param_image z] with ω h1 h2 h3 h4 h5
  exact ae_transAt hfam.deriv_measurable h1 h2 h3 h4 h5

end Cur

end AhlbergHoffman.A2.PartB.CornerFlux
