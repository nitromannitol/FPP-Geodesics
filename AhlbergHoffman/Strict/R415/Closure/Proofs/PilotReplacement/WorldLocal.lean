/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.RoadLocal
import Mathlib.Tactic

/-! # Coordinates read by the roads, potentials and phased gauges of one world

A world's environment reads only its own environment coordinates; a road of a copy of the world
reads only those and the seeds of the world's copies (and its phase); a potential of a label of the
world reads only these and its road's phase (`potential_world_congr`). The phased gauge of such a
label is a product kernel keeping, besides phases, only the world's coordinates in its conditioning
windows, its road's phase and its reference wall's phase (`phasedGauge_world_congr`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The spatial coordinates of world `w`: its environment coordinates and the seeds of its copies. -/
def worldCoords (I : Run P p S) (w : WorldKey) : Set I.Coord :=
  {q | (∃ e, q = World.environmentCoordinate (Gauges.retained I w) w e) ∨
    ∃ (r : RoadCopy I.periods I.plan.phaseSize) (i : I.U.Index), q = .inr (.inl (r, i)) ∧
      r.1.1 = w}

/-- The phase coordinate of a copy's phase key. -/
abbrev copyPhaseCoord (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : I.Coord :=
  .inr (.inr (r.1.1, Gauges.copyOrigin I r))

theorem environment_world_congr (I : Run P p S) (w : WorldKey) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ worldCoords I w, ω₁ q = ω₂ q) :
    World.environment (Gauges.retained I w) w ω₁ = World.environment (Gauges.retained I w) w ω₂ := by
  funext e
  exact h _ (Or.inl ⟨e, rfl⟩)

theorem gaugesEnvironment_world_congr (I : Run P p S) (w : WorldKey) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ worldCoords I w, ω₁ q = ω₂ q) :
    Gauges.environment I w ω₁ = Gauges.environment I w ω₂ :=
  environment_world_congr I w h

theorem phase_congr (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) {ω₁ ω₂ : I.Ω}
    (h : ω₁ (copyPhaseCoord I r) = ω₂ (copyPhaseCoord I r)) :
    Gauges.phase I r ω₁ = Gauges.phase I r ω₂ := by
  unfold Gauges.phase
  split_ifs
  · exact h
  · rfl

theorem roadAtPhase_world_congr (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (hr : r.1.1 = w) (a : Fin (I.plan.phaseSize : ℕ))
    {ω₁ ω₂ : I.Ω} (h : ∀ q ∈ worldCoords I w, ω₁ q = ω₂ q) :
    Gauges.roadAtPhase I w r a ω₁ = Gauges.roadAtPhase I w r a ω₂ := by
  have hw : Gauges.inputWorld I w r = w := by
    unfold Gauges.inputWorld
    split_ifs
    · exact hr
    · rfl
  have he := environment_world_congr I w h
  have hs (z : ℤ × ℤ) : World.seeds (Gauges.seedCopy I r z) ω₁ =
      World.seeds (Gauges.seedCopy I r z) ω₂ := by
    funext i
    exact h _ (Or.inr ⟨_, i, rfl, hr⟩)
  unfold Gauges.roadAtPhase
  simp only [hw]
  obtain ⟨r1, r2⟩ := r
  cases r2 with
  | inl q => simp only [World.road, World.input, he, hs]
  | inr q => simp only [World.road, World.input, he, hs]

theorem road_world_congr (I : Run P p S) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = w) {ω₁ ω₂ : I.Ω} (h : ∀ q ∈ worldCoords I w, ω₁ q = ω₂ q)
    (hph : ω₁ (copyPhaseCoord I r) = ω₂ (copyPhaseCoord I r)) :
    Gauges.road I w r ω₁ = Gauges.road I w r ω₂ := by
  unfold Gauges.road
  rw [phase_congr I r hph]
  exact roadAtPhase_world_congr I w r hr _ h

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The potential of a label whose copy belongs to its world reads only the world's coordinates and
its road's phase. -/
theorem potential_world_congr (I : Run P p S) (l : I.Λ) (hl : l.2.1.1.1 = l.1) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ worldCoords I l.1, ω₁ q = ω₂ q)
    (hph : ω₁ (copyPhaseCoord I l.2.1) = ω₂ (copyPhaseCoord I l.2.1)) :
    Gauges.potential hPF hp hMoment hμ I l ω₁ = Gauges.potential hPF hp hMoment hμ I l ω₂ := by
  have hR : Gauges.road I (labelWorld l) l.2.1 ω₁ = Gauges.road I (labelWorld l) l.2.1 ω₂ :=
    road_world_congr I l.1 l.2.1 hl h hph
  have hE : Gauges.environment I (labelWorld l) ω₁ = Gauges.environment I (labelWorld l) ω₂ :=
    gaugesEnvironment_world_congr I l.1 h
  have ha : Gauges.anchor I l ω₁ = Gauges.anchor I l ω₂ := by
    unfold Gauges.anchor Gauges.anchorParameter
    rw [hR]
  simp only [Gauges.potential, hE, ha]

theorem phasedRegistration_congr (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    {ω₁ ω₂ : I.Ω} (hph : ω₁ (copyPhaseCoord I l.2.1) = ω₂ (copyPhaseCoord I l.2.1)) :
    phasedRegistration I a l ω₁ = phasedRegistration I a l ω₂ := by
  simp only [phasedRegistration, phasedNominalPoint, Gauges.displacement, phase_congr I l.2.1 hph]

/-- **Locality of the phased gauge of a label whose copy belongs to its world.** -/
theorem phasedGauge_world_congr (I : Run P p S) (l : I.Λ) (hl : l.2.1.1.1 = l.1) {ω ω' : I.Ω}
    (hph : ω (copyPhaseCoord I l.2.1) = ω' (copyPhaseCoord I l.2.1))
    (hwin : ∀ q ∈ worldCoords I l.1, (∃ a : Fin (I.plan.phaseSize : ℕ),
      Gauges.cell I l.1 a q ∈ Fields.square (phasedRadius I) (phasedRegistration I a l ω)) →
        ω q = ω' q)
    (href : ∀ a : Fin (I.plan.phaseSize : ℕ),
      ω (copyPhaseCoord I (Gauges.wallCopy I l.1 ((phasedRegistration I a l ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 + Gauges.absoluteStartColumn I l.1))) =
      ω' (copyPhaseCoord I (Gauges.wallCopy I l.1 ((phasedRegistration I a l ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
            Gauges.absoluteStartColumn I l.1)))) :
    phasedGauge hPF hp hMoment hμ I l ω = phasedGauge hPF hp hMoment hμ I l ω' := by
  set Φ := Fields.phaseCoordinates (I := I)
  set V := Gauges.potential hPF hp hMoment hμ I
  set R := phasedRadius I
  set w := l.1
  have hΦ : ∀ i ∈ Φ, i ∉ worldCoords I w := by
    rintro i ⟨w', x, rfl⟩ (⟨e, he⟩ | ⟨r, i', he, -⟩)
    · simp [World.environmentCoordinate] at he
    · cases he
  set Ml : Set I.Coord := worldCoords I w ∪ {copyPhaseCoord I l.2.1}
  have hVl : ∀ x y : I.Ω, (∀ i ∈ Ml, x i = y i) → V l x = V l y := fun x y hxy =>
    potential_world_congr hPF hp hMoment hμ I l hl (fun i hi => hxy i (Or.inl hi))
      (hxy _ (Or.inr rfl))
  unfold phasedGauge
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : phasedRegistration I a l ω' = phasedRegistration I a l ω :=
    (phasedRegistration_congr I a l hph).symm
  dsimp only
  rw [hz]
  set z := phasedRegistration I a l ω
  set rc := Gauges.wallCopy I w ((z + (4 * (R : ℤ), 4 * (R : ℤ))).1 + Gauges.absoluteStartColumn I w)
  set M : Set I.Coord := Ml ∪ {copyPhaseCoord I rc}
  have hΔ : ∀ x y : I.Ω, (∀ i ∈ M, x i = y i) →
      (V l x - V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) x) x) =
        (V l y - V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) y) y) := by
    intro x y hxy
    have hrc : x (copyPhaseCoord I rc) = y (copyPhaseCoord I rc) := hxy _ (Or.inr rfl)
    have hsw : ∀ i ∈ worldCoords I w, x i = y i := fun i hi => hxy i (Or.inl (Or.inl hi))
    have href' : phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) x =
        phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) y := by
      simp only [phasedReference, Gauges.displacement]
      rw [phase_congr I rc hrc]
    rw [href', hVl x y (fun i hi => hxy i (Or.inl hi))]
    congr 1
    exact potential_world_congr hPF hp hMoment hμ I _ rfl hsw hrc
  have hAM : ∀ i ∈ M, i ∈ Φ → ω i = ω' i := by
    rintro i ((hi | hi) | hi) hiΦ
    · exact absurd hi (hΦ i hiΦ)
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact hph
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact href a
  have hWM : ∀ i ∈ M, i ∈ {i | Gauges.cell I w a i ∈ Fields.square R z} → ω i = ω' i := by
    rintro i ((hi | hi) | hi) hiW
    · exact hwin i hi ⟨a, hiW⟩
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact hph
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact href a
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Access.signedKernel_dependsOn _ _ Ml hVl ω ω' (fun i hi => by
      rcases hi.2 with hi2 | hi2
      · exact absurd hi2 (hΦ i hi.1)
      · rw [Set.mem_singleton_iff] at hi2
        subst hi2
        exact hph)
  · exact Access.signedKernel_dependsOn _ _ M hΔ ω ω' (fun i hi => by
      rcases hi.1 with hiW | hiΦ
      · exact hWM i hi.2 hiW
      · exact hAM i hi.2 hiΦ)
  · exact Access.signedKernel_dependsOn _ _ M hΔ ω ω' (fun i hi => hAM i hi.2 hi.1)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
