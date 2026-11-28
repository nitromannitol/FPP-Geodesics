/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonDecomp
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WorldLocal
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PreservedPeriods
import Mathlib.Tactic

/-! # Locality of the common span and the windows

For the preserved copy `c` generated in its own completion `w₀`:
* its road reads only `w₀`'s environment and its own seeds, so the common span `Q` reads only the
  common coordinates and no phase (`commonSpan_dependsOn`, `commonSpan_phaseFree`);
* the potential of any of its labels reads no phase (`potential_preserved_phaseFree`);
* in a world reusing it, the span equals `Q` almost surely, since the weights agree along the road
  (`ae_span_eq`);
* in a world started at `i'` periods, cells and registrations are those of `w₀` moved by
  `(−i', 0)`. So the phased window and the common window have the same trace on the common
  coordinates (`window_trace`);
* the five route supports miss the window, so their kernels with and without the window agree
  (`route_trace`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem preservedCopy_world (I : Run P p S) (o b : Fin 2) :
    (preservedCopy I o b).1.1 = preservedWorld o b := by
  unfold preservedCopy preservedWorld
  split_ifs <;> rfl

/-- A copy with phase zero, generated in its own completion `w₀`, has a road reading only `w₀`'s
environment and the copy's own seeds. -/
theorem road_copy_congr (I : Run P p S) (w₀ : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = w₀) (hph : ∀ ω, Gauges.phase I r ω = ⟨0, I.plan.phaseSize.pos⟩) {x y : I.Ω}
    (h : ∀ q ∈ commonCoordinates I w₀ r, x q = y q) :
    Gauges.road I w₀ r x = Gauges.road I w₀ r y := by
  unfold Gauges.road
  rw [hph x, hph y]
  have hw : Gauges.inputWorld I w₀ r = w₀ := by
    unfold Gauges.inputWorld
    split_ifs
    · exact hr
    · rfl
  have he : World.environment (Gauges.retained I w₀) w₀ x =
      World.environment (Gauges.retained I w₀) w₀ y := by
    funext e
    apply h
    unfold World.environmentCoordinate
    by_cases he : e ∈ Gauges.retained I w₀
    · simp only [he, ↓reduceIte]
      exact he
    · simp only [he, ↓reduceIte]
      exact ⟨rfl, he⟩
  have hs (z : ℤ × ℤ) : World.seeds (Gauges.seedCopy I r z) x =
      World.seeds (Gauges.seedCopy I r z) y := by
    funext i
    exact h _ rfl
  unfold Gauges.roadAtPhase
  simp only [hw]
  obtain ⟨r1, r2⟩ := r
  cases r2 with
  | inl q => simp only [World.road, World.input, he, hs]
  | inr q => simp only [World.road, World.input, he, hs]

/-- The preserved road reads only its world's environment and its own seeds. -/
theorem road_preserved_congr (I : Run P p S) (o b : Fin 2) {x y : I.Ω}
    (h : ∀ q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b), x q = y q) :
    Gauges.road I (preservedWorld o b) (preservedCopy I o b) x =
      Gauges.road I (preservedWorld o b) (preservedCopy I o b) y :=
  road_copy_congr I _ _ (preservedCopy_world I o b) (preservedCopy_phase I o b) h

/-- **The common span reads only the common coordinates.** -/
theorem commonSpan_dependsOn (I : Run P p S) (o b : Fin 2) (k : ℤ) (x y : I.Ω)
    (h : ∀ q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b), x q = y q) :
    commonSpan I (preservedWorld o b) (preservedCopy I o b) k x =
      commonSpan I (preservedWorld o b) (preservedCopy I o b) k y := by
  have hR := road_preserved_congr I o b h
  have hE : Gauges.environment I (preservedWorld o b) x =
      Gauges.environment I (preservedWorld o b) y := by
    funext e
    apply h
    unfold World.environmentCoordinate
    by_cases he : e ∈ Gauges.retained I (preservedWorld o b)
    · simp only [he, ↓reduceIte]
      exact he
    · simp only [he, ↓reduceIte]
      exact ⟨rfl, he⟩
  unfold commonSpan
  rw [hR, hE]

theorem not_phase_of_common (I : Run P p S) (w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize) {q : I.Coord} (hq : q ∈ commonCoordinates I w c) :
    q ∉ Fields.phaseCoordinates (I := I) := by
  rintro ⟨w', x, rfl⟩
  exact hq

/-- The common span reads no phase. -/
theorem commonSpan_phaseFree (I : Run P p S) (o b : Fin 2) (k : ℤ) (x y : I.Ω)
    (h : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) :
    commonSpan I (preservedWorld o b) (preservedCopy I o b) k x =
      commonSpan I (preservedWorld o b) (preservedCopy I o b) k y :=
  commonSpan_dependsOn I o b k x y fun q hq => h q (not_phase_of_common I _ _ hq)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The potential of a preserved-copy label reads no phase.** -/
theorem potential_preserved_phaseFree (I : Run P p S) (w : WorldKey) (o b : Fin 2) (m : ℤ)
    (x y : I.Ω) (hs : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) :
    Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) x =
      Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) y := by
  have hE : Gauges.environment I w x = Gauges.environment I w y :=
    funext fun e => hs _ (PilotAccess.not_mem_phaseCoordinates_inl I _)
  have hR : Gauges.road I w (preservedCopy I o b) x = Gauges.road I w (preservedCopy I o b) y := by
    unfold Gauges.road
    rw [preservedCopy_phase I o b x, preservedCopy_phase I o b y]
    exact PilotAccess.roadAtPhase_congr_spatial I _ _ _ hs
  have ha : Gauges.anchor I (w, preservedCopy I o b, m, 0) x =
      Gauges.anchor I (w, preservedCopy I o b, m, 0) y := by
    unfold Gauges.anchor Gauges.anchorParameter
    simp only [labelWorld]
    rw [hR]
  simp only [Gauges.potential, labelWorld, hE, ha]

/-- **In a world reusing the preserved road, its span is the common span almost surely.** -/
theorem ae_span_eq (hPF' : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o b : Fin 2) (w : WorldKey)
    (hsub : Gauges.trackingEdges I (preservedCopy I o b) ⊆
      Gauges.retained I (preservedWorld o b) ∩ Gauges.retained I w)
    (hroad : ∀ ω, Gauges.road I w (preservedCopy I o b) ω =
      Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) (k : ℤ) :
    (fun ω => P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω)
        (Gauges.road I w (preservedCopy I o b) ω)
        (cutParameter (Gauges.road I w (preservedCopy I o b) ω) ((k - commonLag I : ℤ) : ℝ))
        (cutParameter (Gauges.road I w (preservedCopy I o b) ω) (k : ℝ))) =ᵐ[I.Q F]
      commonSpan I (preservedWorld o b) (preservedCopy I o b) k := by
  have hc := preservedCopy_world I o b
  rw [← hc] at hsub
  filter_upwards [Recipes.Integrator.LocalComparison.ae_preserved_weights_eq hPF' I hdiv w
    (preservedCopy I o b) ⟨0, I.plan.phaseSize.pos⟩ hsub] with ω hω
  have hR0 : Gauges.roadAtPhase I (preservedCopy I o b).1.1 (preservedCopy I o b)
      ⟨0, I.plan.phaseSize.pos⟩ ω = Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω := by
    rw [hc]
    unfold Gauges.road
    rw [preservedCopy_phase]
  rw [hR0, hc] at hω
  have hcp : Roads.costPrimitive (Gauges.environment I w ω)
      (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) =
      Roads.costPrimitive (Gauges.environment I (preservedWorld o b) ω)
        (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) := by
    unfold Roads.costPrimitive
    congr 1
    funext j
    rw [hω j]
  unfold commonSpan
  simp only [hroad ω]
  unfold P2.rawOccurrenceCost P2.signedOccurrencePrimitive
  rw [hcp]

/-! ### Cells and registrations in a world started at `i'` periods -/

theorem cell_worldKey (I : Run P p S) (kind kind₀ : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (q : I.Coord) :
    Gauges.cell I (Gauges.worldKey kind o (i' • I.periods o)) a q =
      Gauges.cell I (Gauges.worldKey kind₀ o 0) a q - (i', 0) := by
  have h0 : (0 : ℤ × ℤ) = (0 : ℤ) • I.periods o := by rw [zero_smul]
  unfold Gauges.cell
  rw [h0, PilotPrimary.meshPoint_worldKey_period, PilotPrimary.meshPoint_worldKey_period]
  simp only [Int.cast_zero, sub_zero, Prod.mk_sub_mk]
  rw [Int.floor_sub_intCast]

theorem registration_worldKey (I : Run P p S) (kind kind₀ : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (c : RoadCopy I.periods I.plan.phaseSize) (m : ℤ) :
    Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), c, m, 0) =
      Gauges.registration I a (Gauges.worldKey kind₀ o 0, c, m, 0) - (i', 0) := by
  have h0 : (0 : ℤ × ℤ) = (0 : ℤ) • I.periods o := by rw [zero_smul]
  have hn : Gauges.nominalPoint I (Gauges.worldKey kind o (i' • I.periods o), c, m, 0) =
      Gauges.nominalPoint I (Gauges.worldKey kind₀ o 0, c, m, 0) := rfl
  unfold Gauges.registration
  simp only [labelWorld]
  rw [hn, h0, PilotPrimary.meshPoint_worldKey_period, PilotPrimary.meshPoint_worldKey_period]
  simp only [Int.cast_zero, sub_zero, Prod.mk_sub_mk]
  rw [show ∀ x : ℝ, x - (i' : ℝ) - 1 / 2 = (x - 1 / 2) - (i' : ℝ) from fun x => by ring,
    Int.ceil_sub_intCast]

/-- **The phased window and the common window have the same trace on the common coordinates.** -/
theorem window_trace (I : Run P p S) (kind kind₀ : WorldKind) (o b : Fin 2) (i' : ℤ)
    (hw₀ : preservedWorld o b = Gauges.worldKey kind₀ o 0)
    (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) :
    ({i | Gauges.cell I (Gauges.worldKey kind o (i' • I.periods o)) a i ∈
        Fields.square (phasedRadius I) (Gauges.registration I a
          (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, m, 0))} ∪
        Fields.phaseCoordinates (I := I)) ∩
        commonCoordinates I (preservedWorld o b) (preservedCopy I o b) =
      {q | q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b) ∧
        Gauges.cell I (preservedWorld o b) a q ∈ Fields.square (phasedRadius I)
          (Gauges.registration I a (preservedWorld o b, preservedCopy I o b, m, 0))} ∩
        commonCoordinates I (preservedWorld o b) (preservedCopy I o b) := by
  ext q
  rw [hw₀]
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Fields.square,
    cell_worldKey I kind kind₀ o i' a q,
    registration_worldKey I kind kind₀ o i' a (preservedCopy I o b) m]
  constructor
  · rintro ⟨h | h, hq⟩
    · refine ⟨⟨hq, ?_⟩, hq⟩
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right, sub_zero] using h
    · exact absurd h (not_phase_of_common I _ _ (hw₀ ▸ hq))
  · rintro ⟨⟨hq, h⟩, -⟩
    refine ⟨Or.inl ?_, hq⟩
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right, sub_zero] using h

/-- **The route supports miss the window.** -/
theorem route_trace (I : Run P p S) (w : WorldKey) (o b : Fin 2) (hw : Gauges.orientation w = o)
    (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) (j : Fin 5) :
    ({i | Gauges.cell I w a i ∈ Fields.square (phasedRadius I)
        (Gauges.registration I a (w, preservedCopy I o b, m, 0))} ∪
        Fields.phaseCoordinates (I := I)) ∩
        (commonRouteSupport I w o b a m j ∪ Fields.phaseCoordinates (I := I)) =
      Fields.phaseCoordinates (I := I) ∩
        (commonRouteSupport I w o b a m j ∪ Fields.phaseCoordinates (I := I)) := by
  have hd := commonRoute_support_disjoint_of I w o b hw a m j
  ext q
  simp only [Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨h | h, hs | hs⟩
    · exact absurd (Set.disjoint_left.mp hd hs ⟨h, hs.2⟩) not_false
    · exact ⟨hs, Or.inr hs⟩
    · exact ⟨h, Or.inl hs⟩
    · exact ⟨h, Or.inr hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨Or.inr h, hs⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
