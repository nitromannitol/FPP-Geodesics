/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.Rat

/-!
# Measurability of the set where a Carathéodory family has a given derivative

If `F : α × ℝ → ℝ` and `ℓ : α × ℝ → ℝ` are measurable and `t ↦ F (a, t)` is continuous on `[0, L a]` for
`a` in a measurable set `S`, then the set of `(a, t)` with `t ∈ (0, L a)` at which `t ↦ F (a, t)` has
derivative `ℓ (a, t)` agrees, over `S`, with a measurable set (in the parametrization lemma: the good times
`𝒟(ω)` form a Borel set of `(ω, t)`).

* `crossDeriv_hasDerivAt_iff_rat`: for a continuous `g`, `HasDerivAt g c t` is a countable condition on
  rational increments;
* `crossDeriv_exists_measurableSet`: the measurable set.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

/-- For a continuous function, `HasDerivAt g c t` is a countable condition on rational increments. -/
theorem crossDeriv_hasDerivAt_iff_rat {g : ℝ → ℝ} (hg : Continuous g) (t c : ℝ) :
    HasDerivAt g c t ↔ ∀ k : ℕ, ∃ j : ℕ, ∀ q : ℚ, 0 < |(q : ℝ)| → |(q : ℝ)| < 1 / ((j : ℝ) + 1) →
      |(g (t + q) - g t) / q - c| ≤ 1 / ((k : ℝ) + 1) := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h k
    obtain ⟨δ, hδ, hh⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    refine ⟨j, fun q hq0 hqδ => ?_⟩
    have hq : (q : ℝ) ≠ 0 := abs_pos.1 hq0
    have h1 := hh (x := (q : ℝ)) hq (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq] at h1
    simpa [smul_eq_mul, inv_mul_eq_div] using h1.le
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, hj⟩ := h k
    set δ : ℝ := 1 / ((j : ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    set φ : ℝ → ℝ := fun y => |(g (t + y) - g t) / y - c| with hφ
    have hφc : ContinuousOn φ {y | y ≠ 0} := by
      refine ContinuousOn.abs (ContinuousOn.sub (ContinuousOn.div ?_ continuousOn_id fun y hy => hy)
        continuousOn_const)
      exact ((hg.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn
    have key : ∀ y : ℝ, y ≠ 0 → |y| < δ → φ y ≤ 1 / ((k : ℝ) + 1) := by
      intro y hy0 hyδ
      by_contra hcon
      push Not at hcon
      have hopen : IsOpen ({y : ℝ | y ≠ 0} ∩ φ ⁻¹' Ioi (1 / ((k : ℝ) + 1)) ∩ {y : ℝ | |y| < δ}) :=
        ((hφc.isOpen_inter_preimage isOpen_ne isOpen_Ioi).inter
          (isOpen_lt continuous_abs continuous_const))
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨y, ⟨hy0, hcon⟩, hyδ⟩
      have h1 := hj q (abs_pos.2 hq.1.1) hq.2
      exact absurd hq.1.2 (not_lt.2 h1)
    refine ⟨δ, hδpos, fun x hx0 hxδ => ?_⟩
    have hx0' : x ≠ 0 := hx0
    have hxδ' : |x| < δ := by rwa [Real.dist_eq, sub_zero] at hxδ
    have := key x hx0' hxδ'
    rw [Real.dist_eq]
    simp only [hφ] at this
    calc |x⁻¹ • (g (t + x) - g t) - c| = |(g (t + x) - g t) / x - c| := by
          simp [smul_eq_mul, inv_mul_eq_div]
      _ ≤ 1 / ((k : ℝ) + 1) := this
      _ < ε := hk

/-- The set of `(a, t)` with `t ∈ (0, L a)` at which `r ↦ F (a, r)` has derivative `ℓ (a, t)` agrees over `S`
with a measurable set, if `F`, `ℓ` are measurable and `F (a, ·)` is continuous on `[0, L a]` for `a ∈ S`: the
function is clamped to `[0, L a]`, and the derivative is a countable condition on rational increments. -/
theorem crossDeriv_exists_measurableSet {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) {Lα : α → ℝ} (hL : Measurable Lα) {F ℓ : α × ℝ → ℝ}
    (hF : Measurable F) (hℓ : Measurable ℓ)
    (hc : ∀ a ∈ S, 0 ≤ Lα a ∧ ContinuousOn (fun t => F (a, t)) (Icc 0 (Lα a))) :
    ∃ M : Set (α × ℝ), MeasurableSet M ∧ ∀ a ∈ S, ∀ t ∈ Ioo 0 (Lα a),
      ((a, t) ∈ M ↔ HasDerivAt (fun r => F (a, r)) (ℓ (a, t)) t) := by
  set cl : α × ℝ → ℝ := fun p => max 0 (min p.2 (Lα p.1)) with hcl
  have hclm : Measurable cl :=
    measurable_const.max (measurable_snd.min (hL.comp measurable_fst))
  set G : α × ℝ → ℝ := fun p => F (p.1, cl p) with hG
  have hGm : Measurable G := hF.comp (measurable_fst.prodMk hclm)
  have hGc : ∀ a ∈ S, Continuous (fun t => G (a, t)) := by
    intro a ha
    have h1 : Continuous (fun t : ℝ => max 0 (min t (Lα a))) :=
      continuous_const.max (continuous_id.min continuous_const)
    exact (hc a ha).2.comp_continuous h1 fun t => ⟨le_max_left _ _,
      max_le (hc a ha).1 (min_le_right _ _)⟩
  have hshift : ∀ q : ℚ, Measurable (fun p : α × ℝ => G (p.1, p.2 + q)) := fun q =>
    hGm.comp (measurable_fst.prodMk (measurable_snd.add_const _))
  set M : Set (α × ℝ) := {p | p.1 ∈ S ∧ ∀ k : ℕ, ∃ j : ℕ, ∀ q : ℚ, 0 < |(q : ℝ)| →
    |(q : ℝ)| < 1 / ((j : ℝ) + 1) →
      |(G (p.1, p.2 + q) - G p) / q - ℓ p| ≤ 1 / ((k : ℝ) + 1)} with hM
  refine ⟨M, ?_, ?_⟩
  · refine measurableSet_setOfPred.2 ?_
    refine Measurable.and (measurableSet_setOfPred.1 (measurable_fst hS)) ?_
    refine Measurable.forall fun k => Measurable.exists fun j => Measurable.forall fun q => ?_
    refine Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (measurableSet_le
      (continuous_abs.measurable.comp ((((hshift q).sub hGm).div_const _).sub hℓ)) measurable_const)
  · intro a ha t ht
    have hev : (fun r => G (a, r)) =ᶠ[𝓝 t] fun r => F (a, r) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      simp only [hG, hcl]
      rw [min_eq_left hr.2.le, max_eq_right hr.1.le]
    rw [← hev.hasDerivAt_iff, crossDeriv_hasDerivAt_iff_rat (hGc a ha)]
    simp only [hM, mem_ofPred_eq, ha, true_and]

end AhlbergHoffman.A2.PartE
