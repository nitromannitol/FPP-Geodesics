/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.PartB.GapSetAux.B07Dir
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane

/-!
# Helpers for `exists_measurable_directionField`

The direction field of a family of selected lines is the limit of the normalized points of the
forward arm (`Filter.limUnder`), which is Borel because each normalized point is a measurable
function with countable range. On the almost sure event where the arms are Busemann linear to forms
with singleton contact arcs, the accumulation directions of the arms are contained in the contact
arcs, and a sequence in the unit ball with a single accumulation direction converges to it.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- An injective path whose accumulation directions lie in `{v}` has `dir g = {v}`, and its
normalized points converge to `v`. -/
theorem directionField_dir_eq_and_tendsto {g : ℕ → ℤ × ℤ} (hinj : Function.Injective g)
    {v : Plane} (h : dir g ⊆ {v}) :
    dir g = {v} ∧ Tendsto (fun k => unitDir (g k)) atTop (𝓝 v) := by
  have hg : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  have hne : (dir g).Nonempty := R418.Sector.dir_nonempty hg
  have heq : dir g = {v} := (hne.subset_singleton_iff).1 h
  refine ⟨heq, ?_⟩
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact R418.Sector.norm_unitDir hk
  refine (isCompact_sphere (0 : Plane) 1).tendsto_nhds_of_unique_mapClusterPt hev ?_
  intro x hx hc
  have hxd : x ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hx, hc⟩
  rw [heq] at hxd
  exact hxd

/-- The limit of the normalized points along a measurable family of paths is Borel. -/
theorem directionField_measurable_limUnder {Ω : Type*} [MeasurableSpace Ω]
    (q : Ω → ℤ → ℤ × ℤ) (hqm : ∀ k : ℕ, Measurable fun ω => q ω k) :
    Measurable fun ω => limUnder atTop (fun k : ℕ => unitDir (q ω (k : ℤ))) := by
  have hk : ∀ k : ℕ, MeasureTheory.StronglyMeasurable fun ω => unitDir (q ω (k : ℤ)) := fun k =>
    ((measurable_of_countable unitDir).comp (hqm k)).stronglyMeasurable
  exact (MeasureTheory.StronglyMeasurable.limUnder hk).measurable

/-- The ray structure of the two arms of a bigeodesic, with their injectivity. -/
theorem directionField_arms {ω : Config} {g : ℤ → ℤ × ℤ} (hb : IsBigeodesic ω g)
    (hinj : Function.Injective g) :
    IsRay ω (fun k : ℕ => g k) ∧ IsRay ω (fun k : ℕ => g (-(k : ℤ))) ∧
      Function.Injective (fun k : ℕ => g k) ∧
        Function.Injective (fun k : ℕ => g (-(k : ℤ))) := by
  refine ⟨?_, ?_, fun a b h => Nat.cast_injective (hinj h),
    fun a b h => Nat.cast_injective (neg_injective (hinj h))⟩
  · have h := hb 0
    simp only [zero_add] at h
    exact h
  · have h := R418.Sector.isBigeodesic_neg hb 0
    simp only [zero_add] at h
    exact h

/-- **Almost sure behaviour of the arms.** Almost surely, at every occupied site both arms of the
selected line have a single accumulation direction, their normalized points converge, and the arm
forms have the given contact arcs. -/
theorem directionField_ae_arms (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o))
    (hopp : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → ∃ (v : Plane) (r₁ r₂ : Plane →L[ℝ] ℝ),
      contactArc μ r₁ = {v} ∧ contactArc μ r₂ = {-v} ∧
      BusemannLinearTo ω (fun k : ℕ => q ω o k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω o (-(k : ℤ))) r₂) :
    ∀ᵐ ω ∂P, IsMetricConfig ω ∧ ∀ o, IsOccupied ω o → ∃ (v : Plane) (r₁ r₂ : Plane →L[ℝ] ℝ),
      dir (fun k : ℕ => q ω o k) = {v} ∧ dir (fun k : ℕ => q ω o (-(k : ℤ))) = {-v} ∧
      Tendsto (fun k : ℕ => unitDir (q ω o k)) atTop (𝓝 v) ∧
      contactArc μ r₁ = {v} ∧ contactArc μ r₂ = {-v} ∧
      BusemannLinearTo ω (fun k : ℕ => q ω o k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => q ω o (-(k : ℤ))) r₂ := by
  filter_upwards [ae_isMetricConfig P hP, R418.rayb_supporting_direction_ae P μ hμ, hql, hopp]
    with ω hmet hray hq hop
  refine ⟨hmet, fun o ho => ?_⟩
  obtain ⟨-, hinj, hbig⟩ := hq o ho
  obtain ⟨v, r₁, r₂, hc₁, hc₂, hl₁, hl₂⟩ := hop o ho
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := directionField_arms hbig hinj
  have hs₁ : dir (fun k : ℕ => q ω o k) ⊆ {v} := by
    rw [← hc₁]
    exact (hray hmet.1 _ r₁ hr₁ hl₁).2
  have hs₂ : dir (fun k : ℕ => q ω o (-(k : ℤ))) ⊆ {-v} := by
    rw [← hc₂]
    exact (hray hmet.1 _ r₂ hr₂ hl₂).2
  obtain ⟨he₁, ht₁⟩ := directionField_dir_eq_and_tendsto hi₁ hs₁
  obtain ⟨he₂, -⟩ := directionField_dir_eq_and_tendsto hi₂ hs₂
  exact ⟨v, r₁, r₂, he₁, he₂, ht₁, hc₁, hc₂, hl₁, hl₂⟩

/-- Translating an arm does not change the limit of its normalized points. -/
theorem directionField_tendsto_sub {ω : Config} (hmet : IsMetricConfig ω) {g : ℤ → ℤ × ℤ}
    (hb : IsBigeodesic ω g) (hinj : Function.Injective g) {v : Plane}
    (h : dir (fun k : ℕ => g k) = {v}) (w : ℤ × ℤ) :
    Tendsto (fun k : ℕ => unitDir (g k - w)) atTop (𝓝 v) := by
  obtain ⟨hr, -, hi, -⟩ := directionField_arms hb hinj
  have hray : (fun k : ℕ => g k) ∈ rays ω (g 0) := ⟨rfl, hr⟩
  have hdir : dir (fun k : ℕ => g k - w) = {v} := by
    have := A2.PartB.B07.dir_add_eq hmet hray (-w)
    simp only [← sub_eq_add_neg] at this
    rw [this, h]
  refine (directionField_dir_eq_and_tendsto (g := fun k : ℕ => g k - w) ?_ hdir.subset).2
  intro a b hab
  exact hi (sub_left_injective hab)

end AhlbergHoffman.A2.EndBoundary
