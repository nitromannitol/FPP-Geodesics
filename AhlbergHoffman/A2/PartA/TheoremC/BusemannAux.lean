/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.R418.Rayb.Cocycle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Busemann limits and line values for Theorem C

The total limsup representative is jointly measurable in the environment and path, agrees with
the Busemann function on every ray, and gives coalescing rays the same line values.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_busemann_and_line_data :
    (∀ x y : Z2, Measurable (fun p : Config × (ℕ → Z2) =>
      theoremCBusemann p.1 p.2 x y)) ∧
    (∀ (ω : Config) (g : ℕ → Z2), IsRay ω g → IsBusemann ω g (theoremCBusemann ω g)) ∧
    (∀ (w : Z2) (positive upper : Bool), Measurable (fun p : Config × (ℕ → Z2) =>
      theoremCLineValue p.1 p.2 w positive upper)) ∧
    ∀ (ω : Config) (g h : ℕ → Z2), IsRay ω g → IsRay ω h → Coalesce g h →
      ∀ (w : Z2) (positive upper : Bool),
        theoremCLineValue ω g w positive upper = theoremCLineValue ω h w positive upper := by
  have hmeasB (x y : Z2) : Measurable (fun p : Config × (ℕ → Z2) =>
      theoremCBusemann p.1 p.2 x y) := by
    have hT (z : Z2) (m : ℕ) : Measurable (fun p : Config × (ℕ → Z2) =>
        (passageTime p.1 z (p.2 m) : ℝ)) := by
      have hU : Measurable (fun q : Config × Z2 => (passageTime q.1 z q.2 : ℝ)) :=
        measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real z v
      exact hU.comp (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd))
    change Measurable (fun p : Config × (ℕ → Z2) =>
      limsup (fun v => (passageTime p.1 x (p.2 v) : ℝ) -
        passageTime p.1 y (p.2 v)) atTop)
    exact Measurable.limsup fun m => (hT x m).sub (hT y m)
  have hray (ω : Config) (g : ℕ → Z2) (hg : IsRay ω g) :
      IsBusemann ω g (theoremCBusemann ω g) := by
    obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg
    intro x y
    change Tendsto (fun m => (passageTime ω x (g m) : ℝ) -
      passageTime ω y (g m)) atTop
      (𝓝 (limsup (fun m => (passageTime ω x (g m) : ℝ) -
        passageTime ω y (g m)) atTop))
    rw [Filter.Tendsto.limsup_eq (hB x y)]
    exact hB x y
  have hmeasQ (w : Z2) (positive : Bool) (n : ℕ) :
      Measurable (fun p : Config × (ℕ → Z2) =>
        theoremCQuotient p.1 p.2 w positive n) := by
    change Measurable (fun p : Config × (ℕ → Z2) =>
      theoremCBusemann p.1 p.2 0
        ((theoremCSign positive * (n + 1 : ℕ)) • w) /
          (theoremCSign positive * (n + 1 : ℕ) : ℤ))
    exact (hmeasB 0 ((theoremCSign positive * (n + 1 : ℕ)) • w)).div measurable_const
  refine ⟨hmeasB, hray, ?_, ?_⟩
  · intro w positive upper
    cases upper
    · change Measurable (fun p : Config × (ℕ → Z2) =>
        liminf (fun n => theoremCQuotient p.1 p.2 w positive n) atTop)
      exact Measurable.liminf (hmeasQ w positive)
    · change Measurable (fun p : Config × (ℕ → Z2) =>
        limsup (fun n => theoremCQuotient p.1 p.2 w positive n) atTop)
      exact Measurable.limsup (hmeasQ w positive)
  · intro ω g h hg hh hc w positive upper
    have heq : theoremCBusemann ω g = theoremCBusemann ω h :=
      R418.isBusemann_eq_of_coalesce (hray ω g hg) (hray ω h hh) hc
    have hquot : theoremCQuotient ω g w positive = theoremCQuotient ω h w positive := by
      funext n
      change theoremCBusemann ω g 0 ((theoremCSign positive * (n + 1 : ℕ)) • w) /
          (theoremCSign positive * (n + 1 : ℕ) : ℤ) =
        theoremCBusemann ω h 0 ((theoremCSign positive * (n + 1 : ℕ)) • w) /
          (theoremCSign positive * (n + 1 : ℕ) : ℤ)
      rw [heq]
    change (if upper then limsup (theoremCQuotient ω g w positive) atTop
      else liminf (theoremCQuotient ω g w positive) atTop) =
      (if upper then limsup (theoremCQuotient ω h w positive) atTop
        else liminf (theoremCQuotient ω h w positive) atTop)
    rw [hquot]

end AhlbergHoffman.A2.PartA
