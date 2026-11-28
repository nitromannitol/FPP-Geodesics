/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.R418.Basic.Modification

/-!
# Helpers for the Busemann field of a coalescing family

The Busemann limit along the ray `G ω 0` of a coalescing family, its measurability, its a.s.
covariance, and the stationary extension of the environment used to take a covariant
modification.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- The Busemann limit `lim_n [T(x, G ω 0 n) - T(y, G ω 0 n)]` along the ray `G ω 0`
(a junk value where the limit does not exist). -/
@[expose] noncomputable def busemannFieldLim (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config)
    (x y : ℤ × ℤ) : ℝ :=
  limUnder atTop fun n => (passageTime ω x (G ω 0 n) : ℝ) - passageTime ω y (G ω 0 n)

/-- A Busemann function of one of two coalescing paths is a Busemann function of the other. -/
theorem busemannField_isBusemann_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (hc : Coalesce g h) :
    IsBusemann ω h B := by
  obtain ⟨a, c, hac⟩ := hc
  intro x y
  have h1 := (hB x y).comp (tendsto_add_atTop_nat a)
  rw [← tendsto_add_atTop_iff_nat c]
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]

/-- On a configuration where every `G ω x` is a ray and all of them coalesce, the limit field
`busemannFieldLim` is the Busemann function of every `G ω x`. -/
theorem busemannField_isBusemann {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hr : ∀ x, G ω x ∈ rays ω x) (hc : ∀ x y, Coalesce (G ω x) (G ω y)) (x : ℤ × ℤ) :
    IsBusemann ω (G ω x) (busemannFieldLim G ω) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hr 0).2
  have h0 : IsBusemann ω (G ω 0) (busemannFieldLim G ω) := by
    intro u v
    rw [busemannFieldLim, (hB u v).limUnder_eq]
    exact hB u v
  exact busemannField_isBusemann_of_coalesce h0 (hc 0 x)

/-- The passage time from `x` to the `n`-th site of the ray `G ω 0` is measurable in `ω`. -/
theorem measurable_busemannField_passageTime {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G) (x : ℤ × ℤ) (n : ℕ) :
    Measurable fun ω => (passageTime ω x (G ω 0 n) : ℝ) := by
  have hU : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
    measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real x v
  have hn : Measurable fun ω => G ω 0 n :=
    (measurable_pi_apply n).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hG)
  exact hU.comp (measurable_id.prodMk hn)

/-- The Busemann limit field is almost everywhere measurable, being an a.s. limit of measurable
functions. -/
theorem aemeasurable_busemannFieldLim {P : Measure Config} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G)
    (hBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (busemannFieldLim G ω)) (x y : ℤ × ℤ) :
    AEMeasurable (fun ω => busemannFieldLim G ω x y) P := by
  refine aemeasurable_of_tendsto_metrizable_ae'
    (fun n => ((measurable_busemannField_passageTime hG x n).sub
      (measurable_busemannField_passageTime hG y n)).aemeasurable) ?_
  filter_upwards [hBus] with ω h
  exact h 0 x y

/-- Under translation invariance, the environment is a stationary extension of itself for the
lattice shifts. -/
theorem busemannField_stationaryExtension {P : Measure Config} (hP : AssumptionA2 P) :
    R418.IsStationaryExtension P P R418.envAct id where
  measurePreserving_act z := IsTranslationInvariant.measurePreserving_shift hP.ergodic.1 z
  act_zero ω := Shape.shift_zero ω
  act_add z w ω := by
    show Shape.shift (z + w) ω = Shape.shift z (Shape.shift w ω)
    rw [Shape.shift_shift, add_comm]
  measurePreserving_factor := MeasurePreserving.id P
  factor_act _ _ := rfl

/-- Almost sure covariance of the Busemann limit field under every fixed lattice shift. -/
theorem busemannField_ae_covariant {P : Measure Config} (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (busemannFieldLim G ω))
    (hcov : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (z : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ,
      busemannFieldLim G (R418.envAct z ω) x y = busemannFieldLim G ω (x + z) (y + z) := by
  have hE := busemannField_stationaryExtension hP
  have he : ∀ ω, R418.envAct z ω = latticeShift z ω := fun ω => by
    rw [latticeShift_eq_shift]
  filter_upwards [hBus, hE.ae_act z hBus, hcov] with ω h1 h2 h3 x y
  refine tendsto_nhds_unique (h2 0 x y) ((h1 z (x + z) (y + z)).congr fun n => ?_)
  have h4 : G (R418.envAct z ω) 0 n = G ω z n - z := by
    rw [he, h3 0 z, zero_add]
  rw [h4, R418.passageTime_envAct, R418.passageTime_envAct, sub_add_cancel]

end AhlbergHoffman.A2.Faces
