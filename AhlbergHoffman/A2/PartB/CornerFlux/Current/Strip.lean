/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Mass

/-!
# Outgoing and incoming level points as strips

The level measure of the level points leaving (entering) the reference cell through the edge `i`
is the integral of the positive (negative) part of the profile difference along the edge.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- The level points at which the edge `i` of the reference cell is an incoming occurrence. -/
def InSet (L : Config → ℝ) (B : Config → ℝ → Cocycle) (i : Fin 4) : Set LevelBase :=
  {p | p ∈ levelWindow L ∧ (∀ x, Profile B p.1 p.2.1 x ≠ p.2.2) ∧
    IsIncoming (Profile B p.1 p.2.1) p.2.2 0 i}

/-- The drop of the profile along the edge `i` of the reference cell. -/
noncomputable def edgeDrop (B : Config → ℝ → Cocycle) (i : Fin 4) (q : Config × ℝ) : ℝ :=
  Profile B q.1 q.2 (corner 0 i) - Profile B q.1 q.2 (corner 0 (i + 1))

theorem measurable_edgeDrop
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2)) (i : Fin 4) :
    Measurable (edgeDrop B i) :=
  (hd 0 _).sub (hd 0 _)

theorem measurableSet_inSet
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) (i : Fin 4) : MeasurableSet (InSet L B i) := by
  have hbase : Measurable (fun p : LevelBase => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hprof : ∀ x, Measurable (fun p : LevelBase => Profile B p.1 p.2.1 x) := fun x =>
    (hd 0 x).comp hbase
  have hs : Measurable (fun p : LevelBase => p.2.2) := measurable_snd.comp measurable_snd
  unfold InSet IsIncoming
  simp only [ofPred_and, ofPred_forall]
  refine (Marked.measurableSet_levelWindow hL).inter
    ((MeasurableSet.iInter fun x => ?_).inter
      ((measurableSet_lt (hprof _) hs).inter (measurableSet_lt hs (hprof _))))
  exact (measurableSet_eq_fun (hprof x) hs).compl

/-- The level measure of a set with strip fibres. -/
theorem levelMeasure_fibre (P : Measure Config) [IsProbabilityMeasure P] (hL : Measurable L)
    {Q : Set LevelBase} (hQ : MeasurableSet Q) (w : Config × ℝ → ℝ)
    (h : ∀ ω t, t ∈ Ioo 0 (L ω) →
      volume (Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' Q)) = ENNReal.ofReal (w (ω, t))) :
    levelMeasure P L Q = ∫⁻ ω, (∫⁻ t in Ioo 0 (L ω), ENNReal.ofReal (w (ω, t))) ∂P := by
  rw [Marked.levelMeasure_apply hL hQ]
  refine lintegral_congr fun ω => ?_
  unfold Marked.slab
  rw [Measure.prod_apply (measurable_prodMk_left hQ)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact h ω t ht

theorem fibre_outSet (i : Fin 4) (ω : Config) (t : ℝ) (ht : t ∈ Ioo 0 (L ω)) :
    volume (Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' OutSet L B i)) =
      ENNReal.ofReal (edgeDrop B i (ω, t)) := by
  have : Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' OutSet L B i) =
      Ioo (Profile B ω t (corner 0 (i + 1))) (Profile B ω t (corner 0 i)) \
        range (Profile B ω t) := by
    ext s
    simp only [mem_preimage, OutSet, IsOutgoing, mem_ofPred_eq, mem_sdiff, mem_Ioo, mem_range,
      not_exists, levelWindow]
    constructor
    · rintro ⟨_, hr, h1, h2⟩
      exact ⟨⟨h2, h1⟩, fun x hx => hr x hx⟩
    · rintro ⟨⟨h2, h1⟩, hr⟩
      exact ⟨ht, fun x hx => hr x hx, h1, h2⟩
  rw [this, measure_sdiff_null ((countable_range _).measure_zero volume), Real.volume_Ioo]
  rfl

theorem fibre_inSet (i : Fin 4) (ω : Config) (t : ℝ) (ht : t ∈ Ioo 0 (L ω)) :
    volume (Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' InSet L B i)) =
      ENNReal.ofReal (- edgeDrop B i (ω, t)) := by
  have : Prod.mk t ⁻¹' (Prod.mk ω ⁻¹' InSet L B i) =
      Ioo (Profile B ω t (corner 0 i)) (Profile B ω t (corner 0 (i + 1))) \
        range (Profile B ω t) := by
    ext s
    simp only [mem_preimage, InSet, IsIncoming, mem_ofPred_eq, mem_sdiff, mem_Ioo, mem_range,
      not_exists, levelWindow]
    constructor
    · rintro ⟨_, hr, h1, h2⟩
      exact ⟨⟨h1, h2⟩, fun x hx => hr x hx⟩
    · rintro ⟨⟨h1, h2⟩, hr⟩
      exact ⟨ht, fun x hx => hr x hx, h1, h2⟩
  rw [this, measure_sdiff_null ((countable_range _).measure_zero volume), Real.volume_Ioo]
  unfold edgeDrop
  congr 1
  ring

end AhlbergHoffman.A2.PartB.CornerFlux
