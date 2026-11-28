/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.WorldShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowGauge
import Mathlib.Tactic

/-! # The link of any world of orientation `o` has the primary link's law

Let `W1 = (kind, i·P_o)` and `W0 = (primary, 0)`, and couple them by `M = worldSwap W0 W1 (i·P_o)`.
Wall `J` of `W0` at `M ω` is wall `J + i` of `W1` at `ω`, translated by `−i·P_o` with the same
clock (`wall_worldSwap`). This holds exactly, at every sample: the phases agree, and the input of
the `W0` wall at `M ω` is the input of the `W1` wall at `ω`. Centers, registrations, references
and gauge windows agree (`center_worldSwap`, `phasedRegistration_worldSwap`,
`phasedReference_worldSwap`, `window_worldSwap`), and potentials drop by a phase-free centered
increment. So the gauges agree almost surely (`ae_phasedGauge_transport_world`,
`ae_markedGauge_worldSwap`), and the crossing classes are translates
(`PilotReplacement.CrossingShift`). Since `M` preserves the law, the two links have the same law
(`world_link_law`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Coordinates of the two worlds -/

theorem meshPoint_worldKey_add (I : Run P p S) (kind kind' : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o z) (x + toPlane z) =
      Gauges.meshPoint I (Gauges.worldKey kind' o 0) x := by
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey,
    R418.toPlane_zero', sub_zero, add_sub_cancel_right]

theorem coordinates_worldKey_add (I : Run P p S) (kind kind' : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (x : Plane) :
    Links.coordinates I (Gauges.worldKey kind o z) (x + toPlane z) =
      Links.coordinates I (Gauges.worldKey kind' o 0) x := by
  simp only [Links.coordinates, Gauges.origin_worldKey, Gauges.orientation_worldKey,
    R418.toPlane_zero', sub_zero, add_sub_cancel_right]

theorem window_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2) (v : ℤ × ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) (R : ℕ) (Z : ℤ × ℤ) :
    {i | worldIndexInv I (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o v) v i ∈
        ({j | Gauges.cell I (Gauges.worldKey WorldKind.primary o 0) b j ∈ Fields.square R Z} ∪
          Fields.phaseCoordinates (I := I))} =
      {j | Gauges.cell I (Gauges.worldKey kind o v) b j ∈ Fields.square R Z} ∪
        Fields.phaseCoordinates (I := I) := by
  ext i
  have hph := Set.ext_iff.mp (phaseCoordinates_worldIndexInv I
    (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o v) v) i
  have hc : Gauges.cell I (Gauges.worldKey WorldKind.primary o 0) b
      (worldIndexInv I (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o v) v i) =
      Gauges.cell I (Gauges.worldKey kind o v) b i := by
    unfold Gauges.cell
    rw [primitiveLocation_worldIndexInv,
      ← meshPoint_worldKey_add I kind WorldKind.primary o v, R418.toPlane_neg, neg_add_cancel_right]
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hph ⊢
  rw [hph, hc]

/-! ### Walls -/

theorem copyOrigin_wallCopy (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (j : ℤ) :
    Gauges.copyOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j) = j • I.periods o := by
  have h := PilotPrimary.nominalOrigin_wallCopy I kind o z j
  unfold Gauges.nominalOrigin at h
  rwa [show (Gauges.wallCopy I (Gauges.worldKey kind o z) j).1.2.1 = ⟨0, I.plan.phaseSize.pos⟩
    from rfl, PilotPrimary.offsetVector_zero, add_zero] at h

theorem phase_wall_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i J J' : ℤ)
    (hJ : J' = J + i) (ω : I.Ω) :
    Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J)
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
      Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) J') ω := by
  have hk0 : (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J).1.2.2 = RoadKind.wall :=
    rfl
  have hk1 : (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) J').1.2.2 =
    RoadKind.wall := rfl
  unfold Gauges.phase
  simp only [hk0, hk1, ↓reduceIte]
  rw [copyOrigin_wallCopy, copyOrigin_wallCopy, hJ]
  change World.phases (Gauges.worldKey WorldKind.primary o 0) (worldSwap I _ _ _ ω) (J • I.periods o) =
    World.phases (Gauges.worldKey kind o (i • I.periods o)) ω ((J + i) • I.periods o)
  rw [phases_worldSwap, add_smul]

theorem swapCopy_seedCopy_wall (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (J J' : ℤ) (y : ℤ × ℤ) :
    swapCopy (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o z)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J) y) =
      Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o z) J') y := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · have h0 : (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary 0 0) J).2 =
        .inr ((J • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    have h1 : (Gauges.wallCopy I (Gauges.worldKey kind 0 z) J').2 =
        .inr ((J' • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    unfold Gauges.seedCopy
    rw [h0, h1]
    simp only [swapCopy]
    rfl
  · have h0 : (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary 1 0) J).2 =
        .inl ((J • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    have h1 : (Gauges.wallCopy I (Gauges.worldKey kind 1 z) J').2 =
        .inl ((J' • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    unfold Gauges.seedCopy
    rw [h0, h1]
    simp only [swapCopy]
    rfl

theorem input_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (J J' : ℤ)
    (y : ℤ × ℤ) (ω : I.Ω) :
    World.input (Gauges.retained I (Gauges.worldKey WorldKind.primary o 0))
        (Gauges.worldKey WorldKind.primary o 0)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J) y) y
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o z) z ω) =
      World.input (Gauges.retained I (Gauges.worldKey kind o z)) (Gauges.worldKey kind o z)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o z) J') (y + z)) (y + z) ω := by
  have he : World.environment (Gauges.retained I (Gauges.worldKey WorldKind.primary o 0))
      (Gauges.worldKey WorldKind.primary o 0)
      (worldSwap I (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o z) z ω) =
      Shape.shift z (World.environment (Gauges.retained I (Gauges.worldKey kind o z))
        (Gauges.worldKey kind o z) ω) :=
    environment_worldSwap I _ _ z ω
  unfold World.input
  rw [he, seeds_worldSwap]
  change Roads.inputShift I.U y (Roads.inputShift I.U z
    (World.environment (Gauges.retained I (Gauges.worldKey kind o z)) (Gauges.worldKey kind o z) ω,
      World.seeds (copyShift KeyShift.fixed z (swapCopy (Gauges.worldKey WorldKind.primary o 0)
        (Gauges.worldKey kind o z)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J) y))) ω)) = _
  rw [inputShift_inputShift, swapCopy_seedCopy_wall I kind o z J J', copyShift_seedCopy_fixed,
    add_comm z y]

theorem wallOrigin_add_period (I : Run P p S) (o : Fin 2) (J i : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) :
    wallOrigin I o (J + i) a = wallOrigin I o J a + i • I.periods o := by
  unfold wallOrigin
  rw [add_smul]
  abel

/-- **Walls under the coupling of worlds**: exact translates with the same clock. -/
theorem wall_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i J J' : ℤ) (hJ : J' = J + i) (ω : I.Ω) :
    (∀ k, (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) J' ω).1.1 k =
        (Links.wall I (Gauges.worldKey WorldKind.primary o 0) J
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω)).1.1 k +
          i • I.periods o) ∧
      (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) J' ω).1.2 =
        (Links.wall I (Gauges.worldKey WorldKind.primary o 0) J
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω)).1.2 := by
  have hT := phase_wall_worldSwap I kind o i J J' hJ ω
  rw [wall_eq_rule I WorldKind.primary o 0 h J, wall_eq_rule I kind o _ h J', hT,
    input_worldSwap I kind o _ J J', hJ, wallOrigin_add_period]
  exact ⟨fun k => (add_assoc _ _ _).symm, rfl⟩

/-- Centers agree. -/
theorem center_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i J J' : ℤ) (hJ : J' = J + i) (row : ℝ) (ω : I.Ω) :
    Links.center I (Gauges.worldKey WorldKind.primary o 0) J row
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
      Links.center I (Gauges.worldKey kind o (i • I.periods o)) J' row ω := by
  have hw := (wall_worldSwap I kind o h i J J' hJ ω).2
  have hT := phase_wall_worldSwap I kind o i J J' hJ ω
  have hcut : cutParameter (Links.wall I (Gauges.worldKey WorldKind.primary o 0) J
      (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
        (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω)) =
      cutParameter (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) J' ω) := by
    funext t
    simp only [cutParameter, hw]
  unfold Links.center
  rw [hcut, displacement_wall I WorldKind.primary o 0 h J, displacement_wall I kind o _ h J', hT, hJ,
    wallOrigin_add_period, R418.toPlane_add, coordinates_worldKey_add I kind WorldKind.primary o]

/-! ### Labels -/

theorem anchor_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i J J' K : ℤ) (hJ : J' = J + i) (ω : I.Ω) :
    Gauges.anchor I (Gauges.worldKey WorldKind.primary o 0,
        Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J, K, 0)
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
      PilotReplacement.translatePoint (-(i • I.periods o))
        (Gauges.anchor I (Gauges.worldKey kind o (i • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) J', K, 0) ω) := by
  obtain ⟨hv, hc⟩ := wall_worldSwap I kind o h i J J' hJ ω
  have hcut : cutParameter (Links.wall I (Gauges.worldKey WorldKind.primary o 0) J
      (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
        (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω)) =
      cutParameter (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) J' ω) := by
    funext t
    simp only [cutParameter, hc]
  unfold Gauges.anchor
  rw [Gauges.anchorParameter_zero, Gauges.anchorParameter_zero]
  change Roads.walkPointGraph (Links.wall I (Gauges.worldKey WorldKind.primary o 0) J
      (worldSwap I _ _ _ ω))
      (cutParameter (Links.wall I (Gauges.worldKey WorldKind.primary o 0) J
        (worldSwap I _ _ _ ω)) (K : ℝ)) =
    PilotReplacement.translatePoint (-(i • I.periods o))
      (Roads.walkPointGraph (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) J' ω)
        (cutParameter (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) J' ω) (K : ℝ)))
  rw [hcut, ← PilotReplacement.walkPointGraph_translate _ hv, PilotReplacement.translatePoint_neg]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem potential_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i J J' K : ℤ) (hJ : J' = J + i) (ω : I.Ω)
    (hgood : PilotReplacement.CalGood hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o))
      ω) :
    Gauges.potential hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0,
        Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J, K, 0)
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
      Gauges.potential hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) J', K, 0) ω -
        PilotReplacement.calIncrement hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o))
          (i • I.periods o) ω :=
  PilotReplacement.potential_shift hPF hp hMoment hμ I (i • I.periods o)
    (environment_worldSwap I _ _ _ ω) (anchor_worldSwap I kind o h i J J' K hJ ω) hgood

end Gauged

theorem phasedRegistration_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i J J' K : ℤ) (hJ : J' = J + i)
    (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    phasedRegistration I b (Gauges.worldKey WorldKind.primary o 0,
        Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J, K, 0)
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
      phasedRegistration I b (Gauges.worldKey kind o (i • I.periods o),
        Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) J', K, 0) ω := by
  have hT := phase_wall_worldSwap I kind o i J J' hJ ω
  unfold phasedRegistration
  simp only [labelWorld]
  rw [phasedNominalPoint_wall I WorldKind.primary o 0 h, phasedNominalPoint_wall I kind o _ h, hT, hJ,
    wallOrigin_add_period, show wallOrigin I o J (Gauges.phase I (Gauges.wallCopy I
      (Gauges.worldKey kind o (i • I.periods o)) (J + i)) ω) + i • I.periods o + K • I.periods o.rev =
      wallOrigin I o J (Gauges.phase I (Gauges.wallCopy I
        (Gauges.worldKey kind o (i • I.periods o)) (J + i)) ω) + K • I.periods o.rev +
        i • I.periods o by abel, R418.toPlane_add (_ + _) (i • I.periods o),
    meshPoint_worldKey_add I kind WorldKind.primary o]

theorem phasedReference_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ)
    (ω : I.Ω) :
    ∃ (J : ℤ) (idx : ℤ),
      phasedReference I (Gauges.worldKey WorldKind.primary o 0) b Z
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
        (Gauges.worldKey WorldKind.primary o 0,
          Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J, idx, 0) ∧
      phasedReference I (Gauges.worldKey kind o (i • I.periods o)) b Z ω =
        (Gauges.worldKey kind o (i • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) (J + i), idx, 0) := by
  have hT := phase_wall_worldSwap I kind o i Z.1 (Z.1 + i) rfl ω
  refine ⟨Z.1, ⌈(Z.2 : ℝ) + Gauges.phaseFraction I b -
      (Gauges.meshPoint I (Gauges.worldKey WorldKind.primary o 0) (toPlane (wallOrigin I o Z.1
        (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) (Z.1 + i))
          ω)))).2 - 1 / 2⌉, ?_, ?_⟩
  · unfold phasedReference
    simp only [Gauges.absoluteStartColumn_worldKey_zero, add_zero]
    rw [displacement_wall I WorldKind.primary o 0 h, hT]
  · unfold phasedReference
    simp only [Gauges.absoluteStartColumn_worldKey_period]
    rw [displacement_wall I kind o _ h, wallOrigin_add_period, R418.toPlane_add,
      meshPoint_worldKey_add I kind WorldKind.primary o]

/-! ### Gauges -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Transport of a phased gauge between two worlds** along a sample map that relabels
coordinates, fixes the phases and maps the gauge windows of one world onto those of the other. -/
theorem ae_phasedGauge_transport_world (I : Run P p S) (W W' : WorldKey) (T : I.Ω → I.Ω)
    (σinv : I.Coord → I.Coord)
    (hK : ∀ (A : Set I.Coord) (f : I.Ω → ℝ) (ω : I.Ω),
      Access.signedKernel (I.Q F) A f (T ω) =
        Access.signedKernel (I.Q F) {i | σinv i ∈ A} (fun ω' => f (T ω')) ω)
    (hΦ : {i | σinv i ∈ Fields.phaseCoordinates (I := I)} = Fields.phaseCoordinates (I := I))
    (hwin : ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      {i | σinv i ∈ ({j | Gauges.cell I W b j ∈ Fields.square (phasedRadius I) Z} ∪
          Fields.phaseCoordinates (I := I))} =
        {j | Gauges.cell I W' b j ∈ Fields.square (phasedRadius I) Z} ∪
          Fields.phaseCoordinates (I := I))
    (l l' : I.Λ) (hl : labelWorld l = W) (hl' : labelWorld l' = W')
    (hreg : ∀ ω b, phasedRegistration I b l (T ω) = phasedRegistration I b l' ω)
    (c : I.Ω → ℝ)
    (hc : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) → c x = c y)
    (hci : Integrable c (I.Q F)) (hc0 : ∫ ω, c ω ∂I.Q F = 0)
    (hV : (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω)) =ᵐ[I.Q F]
      fun ω => Gauges.potential hPF hp hMoment hμ I l' ω - c ω)
    (hΔ : ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω) -
        Gauges.potential hPF hp hMoment hμ I (phasedReference I W b Z (T ω)) (T ω)) =ᵐ[I.Q F]
      fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
        Gauges.potential hPF hp hMoment hμ I (phasedReference I W' b Z ω) ω) :
    ∀ᵐ ω ∂I.Q F, phasedGauge hPF hp hMoment hμ I l (T ω) =
      phasedGauge hPF hp hMoment hμ I l' ω := by
  have h2 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z Z' : ℤ × ℤ),
      Access.signedKernel (I.Q F)
          ({j | Gauges.cell I W' b j ∈ Fields.square (phasedRadius I) Z'} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω) -
            Gauges.potential hPF hp hMoment hμ I (phasedReference I W b Z (T ω)) (T ω)) ω =
        Access.signedKernel (I.Q F)
          ({j | Gauges.cell I W' b j ∈ Fields.square (phasedRadius I) Z'} ∪
            Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
            Gauges.potential hPF hp hMoment hμ I (phasedReference I W' b Z ω) ω) ω :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun Z => ae_all_iff.mpr fun Z' =>
      PilotReplacement.ae_signedKernel_congr I _ (hΔ b Z)
  have h3 : ∀ᵐ ω ∂I.Q F, ∀ (b : Fin (I.plan.phaseSize : ℕ)) (Z : ℤ × ℤ),
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l (T ω) -
            Gauges.potential hPF hp hMoment hμ I (phasedReference I W b Z (T ω)) (T ω)) ω =
        Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
          (fun ω => Gauges.potential hPF hp hMoment hμ I l' ω -
            Gauges.potential hPF hp hMoment hμ I (phasedReference I W' b Z ω) ω) ω :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun Z =>
      PilotReplacement.ae_signedKernel_congr I _ (hΔ b Z)
  filter_upwards [PilotReplacement.ae_signedKernel_congr I (Fields.phaseCoordinates (I := I)) hV,
    h2, h3] with ω h1 h2 h3
  simp only [phasedGauge]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hl, hl', hreg ω b, hK, hK, hK, hΦ, hwin, h1,
    PilotReplacement.signedKernel_phase_sub I _ c hc hci hc0 ω, h2 b _ _, h3 b _]

/-- **The marked gauges under the coupling of worlds.** -/
theorem ae_markedGauge_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i : ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ J J' K : ℤ, J' = J + i →
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) J
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) J' ω K := by
  have hpot : ∀ ω, PilotReplacement.CalGood hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i • I.periods o)) ω → ∀ J K : ℤ,
      Gauges.potential hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0,
          Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J, K, 0)
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
        Gauges.potential hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o),
            Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) (J + i), K, 0) ω -
          PilotReplacement.calIncrement hPF hp hMoment hμ I
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω :=
    fun ω hg J K => potential_worldSwap hPF hp hMoment hμ I kind o h i J (J + i) K rfl ω hg
  have hall : ∀ J K : ℤ, ∀ᵐ ω ∂I.Q F,
      phasedGauge hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0,
          Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) J, K, 0)
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) =
        phasedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) (J + i), K, 0) ω := by
    intro J K
    refine ae_phasedGauge_transport_world hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o (i • I.periods o))
      (worldSwap I (Gauges.worldKey WorldKind.primary o 0) (Gauges.worldKey kind o (i • I.periods o))
        (i • I.periods o))
      (worldIndexInv I (Gauges.worldKey WorldKind.primary o 0)
        (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o))
      (signedKernel_worldSwap I _ _ _) (phaseCoordinates_worldIndexInv I _ _ _)
      (fun b Z => window_worldSwap I kind o _ b (phasedRadius I) Z) _ _ rfl rfl
      (fun ω b => phasedRegistration_worldSwap I kind o h i J (J + i) K rfl b ω)
      (PilotReplacement.calIncrement hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o))
        (i • I.periods o))
      (PilotReplacement.calIncrement_phaseFree hPF hp hMoment hμ I _ _)
      (PilotReplacement.integrable_calIncrement hPF hp hMoment hμ I _ _)
      (PilotReplacement.integral_calIncrement hPF hp hMoment hμ I _ _) ?_ ?_
    · filter_upwards [PilotReplacement.ae_calGood hPF hp hMoment hμ I
        (Gauges.worldKey kind o (i • I.periods o))] with ω hg
      exact hpot ω hg J K
    · intro b Z
      filter_upwards [PilotReplacement.ae_calGood hPF hp hMoment hμ I
        (Gauges.worldKey kind o (i • I.periods o))] with ω hg
      obtain ⟨J₀, idx, h1, h2⟩ := phasedReference_worldSwap I kind o h i b Z ω
      rw [h1, h2, hpot ω hg J K, hpot ω hg J₀ idx]
      ring
  have hall' := ae_all_iff.mpr fun J : ℤ => ae_all_iff.mpr fun K : ℤ => hall J K
  filter_upwards [hall'] with ω hω J J' K hJ
  subst hJ
  exact hω J K

end Gauged

/-! ### The link infimum and its law -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem phasedInfimum_worldSwap (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (i j : ℤ) (row : ℝ) (ω : I.Ω)
    (hg : ∀ J J' K : ℤ, J' = J + i →
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) J
          (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) J' ω K) :
    phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) j row ω =
      phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) (j - i) row
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω) := by
  have e0 : j = j - i + i := by ring
  have e1 : j + 1 = j - i + 1 + i := by ring
  obtain ⟨hv₀, hc₀⟩ := wall_worldSwap I kind o h i (j - i) j e0 ω
  obtain ⟨hv₁, hc₁⟩ := wall_worldSwap I kind o h i (j - i + 1) (j + 1) e1 ω
  have hs : PilotReplacement.CrossingShift I (Gauges.worldKey WorldKind.primary o 0)
      (Gauges.worldKey kind o (i • I.periods o)) (j - i) j row row
      (Links.wall I (Gauges.worldKey WorldKind.primary o 0) (j - i)
        (worldSwap I _ _ (i • I.periods o) ω))
      (Links.wall I (Gauges.worldKey WorldKind.primary o 0) (j - i + 1)
        (worldSwap I _ _ (i • I.periods o) ω))
      (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) j ω)
      (Links.wall I (Gauges.worldKey kind o (i • I.periods o)) (j + 1) ω)
      (i • I.periods o) 0 0 :=
    { hv₀ := hv₀
      hv₁ := hv₁
      hc₀ := hc₀
      hc₁ := hc₁
      hcoord := fun q => by
        rw [coordinates_worldKey_add I kind WorldKind.primary o, add_zero, add_zero]
      hcol := by
        rw [Links.columnCoordinate, Links.columnCoordinate_worldKey_zero,
          Gauges.originColumn_worldKey_period, add_zero]
        push_cast
        ring
      hrow := by ring }
  have hg₀ : phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) (j - i)
      (worldSwap I _ _ (i • I.periods o) ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) j ω :=
    funext fun K => hg (j - i) j K e0
  have hg₁ : phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0)
      (j - i + 1) (worldSwap I _ _ (i • I.periods o) ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) (j + 1) ω :=
    funext fun K => hg (j - i + 1) (j + 1) K e1
  rw [PilotReplacement.phasedInfimum_eq_infOf, PilotReplacement.phasedInfimum_eq_infOf, hg₀, hg₁,
    center_worldSwap I kind o h i (j - i) j e0, center_worldSwap I kind o h i (j - i + 1) (j + 1) e1]
  exact hs.infOf_eq (environment_worldSwap I _ _ _ ω) _ _

/-- **The link of any world of orientation `o` has the primary link's law.** -/
theorem world_link_law (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (kind : WorldKind) (o : Fin 2) (i j : ℤ) (row : ℝ) :
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i • I.periods o)) j row ω).toReal / I.β) =
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) (j - i) row ω).toReal / I.β) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hae : (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i • I.periods o)) j row ω).toReal / I.β) =ᵐ[I.Q F]
      fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) (j - i) row
        (worldSwap I (Gauges.worldKey WorldKind.primary o 0)
          (Gauges.worldKey kind o (i • I.periods o)) (i • I.periods o) ω)).toReal / I.β := by
    filter_upwards [ae_markedGauge_worldSwap hPF hp hMoment hμ I kind o h i] with ω hg
    rw [phasedInfimum_worldSwap hPF hp hMoment hμ I kind o h i j row ω hg]
  rw [Measure.map_congr hae]
  exact map_comp_equiv (worldSwapEquiv I _ _ _) (measurePreserving_worldSwap I _ _ _)
    (fun ω => (phasedInfimum hPF hp hMoment hμ I (Gauges.worldKey WorldKind.primary o 0) (j - i)
      row ω).toReal / I.β)

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
