/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Invariant

/-!
# Absolute continuity of the current
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open CrossingState

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The joint law of environment, time and level of the current is absolutely continuous with
respect to the level measure. -/
theorem currentMeasure_map_ac (P : Measure Config)
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) :
    (currentMeasure P L B).map (fun ξ : CrossingState L B => (ξ.ω, (ξ.t, ξ.s))) ≪
      levelMeasure P L := by
  have hm : Measurable (fun ξ : CrossingState L B => (ξ.ω, (ξ.t, ξ.s))) :=
    coord_measurable.fst.prodMk (coord_measurable.snd.fst.prodMk coord_measurable.snd.snd.fst)
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hm hN, currentMeasure_apply P hd hL (hm hN)]
  refine Finset.sum_eq_zero fun i _ => measure_mono_null ?_ hN0
  intro p hp
  obtain ⟨_, h⟩ := mem_pull.1 hp
  exact h

/-- The environmental marginal of the current is absolutely continuous with respect to `P`. -/
theorem currentMeasure_env_ac (P : Measure Config) [IsProbabilityMeasure P]
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) :
    (currentMeasure P L B).map (crossingEnvironment L B) ≪ P := by
  have h1 := currentMeasure_map_ac P hd hL
  have hg : Measurable (fun ξ : CrossingState L B => (ξ.ω, (ξ.t, ξ.s))) :=
    coord_measurable.fst.prodMk (coord_measurable.snd.fst.prodMk coord_measurable.snd.snd.fst)
  have h2 : (levelMeasure P L).map Prod.fst ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
    rw [Measure.map_apply measurable_fst hE]
    refine le_antisymm ((Measure.restrict_le_self (μ := P.prod (volume.prod volume))
      (s := levelWindow L) _).trans (le_of_eq ?_)) (zero_le)
    exact (show (P.prod (volume.prod volume)) (Prod.fst ⁻¹' E) = 0 by
      have : (Prod.fst ⁻¹' E : Set LevelBase) = E ×ˢ (univ : Set (ℝ × ℝ)) := by
        ext; simp
      rw [this, Measure.prod_prod, hE0, zero_mul])
  have e : (currentMeasure P L B).map (crossingEnvironment L B) =
      ((currentMeasure P L B).map (fun ξ : CrossingState L B => (ξ.ω, (ξ.t, ξ.s)))).map
        Prod.fst := by
    rw [Measure.map_map measurable_fst hg]; rfl
  rw [e]
  exact (h1.map measurable_fst).trans h2

end AhlbergHoffman.A2.PartB.CornerFlux
