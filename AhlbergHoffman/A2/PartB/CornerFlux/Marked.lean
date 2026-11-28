/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Defs
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Fibre
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Measurable
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Skew
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Speed
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# The marked shift preserves the level measure

The level measure is `P` times Lebesgue measure in the parameter `t ∈ (0, L)` and the level `s`.
The marked shift sends `(ω, t, s)` to `(θ_z ω, r_z(t), (s - a_t(z)) / m_z(t))` with `r_z' = m_z`; its
Jacobian in `(t, s)` is one.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- **The marked shift preserves the level measure.** -/
theorem measurePreserving_markedShift
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray}
    {Ba Bb : Config → Cocycle} {Ga Gb : Config → Vertex → Ray}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P,
      VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) :
    ∀ z : Vertex,
      MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L) := by
  intro z
  have hd := hfam.deriv_measurable
  have hF : Measurable fun p : LevelBase =>
      ((rParam L B p.1 z p.2.1, (p.2.2 - Profile B p.1 p.2.1 z) / mShift B p.1 z p.2.1) :
        ℝ × ℝ) :=
    measurable_snd.comp (Marked.measurable_markedShift hd L z)
  refine Marked.measurePreserving_skew (F := fun ω y =>
    (rParam L B ω z y.1, (y.2 - Profile B ω y.1 z) / mShift B ω z y.1))
    hfam.length_measurable (hP.ergodic.1 z) hF ?_
  filter_upwards [hpath, hfam.param_length z, hfam.param_image z] with ω hω hlen himg
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hbd := Marked.speed_bounds hω hspeed z
  have hK := Marked.shiftConst_pos z
  have hbd' : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hbd
  exact Marked.map_fibre (a := fun t => Profile B ω t z) (m := fun t => mShift B ω z t)
    (r := fun t => rParam L B ω z t) hω.length_pos (inv_pos.2 hK)
    (hsec (Marked.measurable_profile hd z)) (hsec (Marked.measurable_mShift hd z))
    (hsec (Marked.measurable_rParam hd L z)) hbd' (fun t _ => rfl) hlen himg

end AhlbergHoffman.A2.PartB.CornerFlux
