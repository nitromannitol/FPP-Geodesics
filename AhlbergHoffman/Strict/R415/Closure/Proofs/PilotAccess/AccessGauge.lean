/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessLocality
import Mathlib.Tactic

/-! # Locality of the marked gauges of the near labels of an access cell

The phased gauge of a label whose copy belongs to its world reads, besides phases kept by its
kernels, only the world's coordinates in its conditioning windows, its road's phase coordinates
(none for a comparison copy, whose phase is the constant zero) and its reference wall's phase
(`phasedGauge_congr_access`, the analogue of `PilotReplacement.phasedGauge_world_congr`). For a marked
label of a near label at a period index within `M` of the cell's center level, all of these lie in
the declared neighbourhood once its radius exceeds `4 R_H + M + L + 5` (`phasedGauge_label_agree`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Phase coordinates read by a copy -/

/-- The phase coordinates read by the road of a copy: its phase key for walls, none otherwise. -/
def copyPhaseSet (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) : Set I.Coord :=
  {q | r.1.2.2 = RoadKind.wall ∧ q = PilotReplacement.copyPhaseCoord I r}

theorem phase_congr_set (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ copyPhaseSet I r, ω₁ q = ω₂ q) : Gauges.phase I r ω₁ = Gauges.phase I r ω₂ := by
  unfold Gauges.phase
  split_ifs with hw
  · exact h _ ⟨hw, rfl⟩
  · rfl

theorem road_world_congr_set (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (hr : r.1.1 = w) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ PilotReplacement.worldCoords I w, ω₁ q = ω₂ q)
    (hph : ∀ q ∈ copyPhaseSet I r, ω₁ q = ω₂ q) :
    Gauges.road I w r ω₁ = Gauges.road I w r ω₂ := by
  unfold Gauges.road
  rw [phase_congr_set I r hph]
  exact PilotReplacement.roadAtPhase_world_congr I w r hr _ h

theorem phasedRegistration_congr_set (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    {ω₁ ω₂ : I.Ω} (hph : ∀ q ∈ copyPhaseSet I l.2.1, ω₁ q = ω₂ q) :
    phasedRegistration I a l ω₁ = phasedRegistration I a l ω₂ := by
  simp only [phasedRegistration, phasedNominalPoint, Gauges.displacement,
    phase_congr_set I l.2.1 hph]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem potential_world_congr_set (I : Run P p S) (l : I.Λ) (hl : l.2.1.1.1 = l.1) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ PilotReplacement.worldCoords I l.1, ω₁ q = ω₂ q)
    (hph : ∀ q ∈ copyPhaseSet I l.2.1, ω₁ q = ω₂ q) :
    Gauges.potential hPF hp hMoment hμ I l ω₁ = Gauges.potential hPF hp hMoment hμ I l ω₂ := by
  have hR : Gauges.road I (labelWorld l) l.2.1 ω₁ = Gauges.road I (labelWorld l) l.2.1 ω₂ :=
    road_world_congr_set I l.1 l.2.1 hl h hph
  have hE : Gauges.environment I (labelWorld l) ω₁ = Gauges.environment I (labelWorld l) ω₂ :=
    PilotReplacement.gaugesEnvironment_world_congr I l.1 h
  have ha : Gauges.anchor I l ω₁ = Gauges.anchor I l ω₂ := by
    unfold Gauges.anchor Gauges.anchorParameter
    rw [hR]
  simp only [Gauges.potential, hE, ha]

/-- **Locality of the phased gauge of a label whose copy belongs to its world** (the phase
coordinate of a comparison copy is not read). -/
theorem phasedGauge_congr_access (I : Run P p S) (l : I.Λ) (hl : l.2.1.1.1 = l.1) {ω ω' : I.Ω}
    (hph : ∀ q ∈ copyPhaseSet I l.2.1, ω q = ω' q)
    (hwin : ∀ q ∈ PilotReplacement.worldCoords I l.1, (∃ a : Fin (I.plan.phaseSize : ℕ),
      Gauges.cell I l.1 a q ∈ Fields.square (phasedRadius I) (phasedRegistration I a l ω)) →
        ω q = ω' q)
    (href : ∀ a : Fin (I.plan.phaseSize : ℕ),
      ω (PilotReplacement.copyPhaseCoord I (Gauges.wallCopy I l.1 ((phasedRegistration I a l ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
            Gauges.absoluteStartColumn I l.1))) =
      ω' (PilotReplacement.copyPhaseCoord I (Gauges.wallCopy I l.1 ((phasedRegistration I a l ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
            Gauges.absoluteStartColumn I l.1)))) :
    phasedGauge hPF hp hMoment hμ I l ω = phasedGauge hPF hp hMoment hμ I l ω' := by
  set Φ := Fields.phaseCoordinates (I := I)
  set V := Gauges.potential hPF hp hMoment hμ I
  set R := phasedRadius I
  set w := l.1
  have hΦ : ∀ i ∈ Φ, i ∉ PilotReplacement.worldCoords I w := by
    rintro i ⟨w', x, rfl⟩ (⟨e, he⟩ | ⟨r, i', he, -⟩)
    · simp [World.environmentCoordinate] at he
    · cases he
  set Ml : Set I.Coord := PilotReplacement.worldCoords I w ∪ copyPhaseSet I l.2.1
  have hVl : ∀ x y : I.Ω, (∀ i ∈ Ml, x i = y i) → V l x = V l y := fun x y hxy =>
    potential_world_congr_set hPF hp hMoment hμ I l hl (fun i hi => hxy i (Or.inl hi))
      (fun i hi => hxy i (Or.inr hi))
  unfold phasedGauge
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : phasedRegistration I a l ω' = phasedRegistration I a l ω :=
    (phasedRegistration_congr_set I a l hph).symm
  dsimp only
  rw [hz]
  set z := phasedRegistration I a l ω
  set rc := Gauges.wallCopy I w ((z + (4 * (R : ℤ), 4 * (R : ℤ))).1 + Gauges.absoluteStartColumn I w)
  set M : Set I.Coord := Ml ∪ {PilotReplacement.copyPhaseCoord I rc}
  have hΔ : ∀ x y : I.Ω, (∀ i ∈ M, x i = y i) →
      (V l x - V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) x) x) =
        (V l y - V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) y) y) := by
    intro x y hxy
    have hrc : x (PilotReplacement.copyPhaseCoord I rc) =
        y (PilotReplacement.copyPhaseCoord I rc) := hxy _ (Or.inr rfl)
    have hsw : ∀ i ∈ PilotReplacement.worldCoords I w, x i = y i :=
      fun i hi => hxy i (Or.inl (Or.inl hi))
    have href' : phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) x =
        phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) y := by
      simp only [phasedReference, Gauges.displacement]
      rw [PilotReplacement.phase_congr I rc hrc]
    rw [href', hVl x y (fun i hi => hxy i (Or.inl hi))]
    congr 1
    exact PilotReplacement.potential_world_congr hPF hp hMoment hμ I _ rfl hsw hrc
  have hAM : ∀ i ∈ M, i ∈ Φ → ω i = ω' i := by
    rintro i ((hi | hi) | hi) hiΦ
    · exact absurd hi (hΦ i hiΦ)
    · exact hph i hi
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact href a
  have hWM : ∀ i ∈ M, i ∈ {i | Gauges.cell I w a i ∈ Fields.square R z} → ω i = ω' i := by
    rintro i ((hi | hi) | hi) hiW
    · exact hwin i hi ⟨a, hiW⟩
    · exact hph i hi
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact href a
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Access.signedKernel_dependsOn _ _ Ml hVl ω ω' (fun i hi => by
      rcases hi.2 with hi2 | hi2
      · exact absurd hi2 (hΦ i hi.1)
      · exact hph i hi2)
  · exact Access.signedKernel_dependsOn _ _ M hΔ ω ω' (fun i hi => by
      rcases hi.1 with hiW | hiΦ
      · exact hWM i hi.2 hiW
      · exact hAM i hi.2 hiΦ)
  · exact Access.signedKernel_dependsOn _ _ M hΔ ω ω' (fun i hi => hAM i hi.2 hi.1)

end Gauged

/-! ### Geometry of the marked labels of near labels -/

theorem copy_world (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) :
    (RealizedAccess.copy I o ℓ).1.1 = RealizedAccess.world o := by
  unfold RealizedAccess.copy
  split_ifs <;> rfl

theorem worldCoords_spatial (I : Run P p S) (w : WorldKey) {q : I.Coord}
    (hq : q ∈ PilotReplacement.worldCoords I w) : q ∈ spatialSet I := by
  rcases hq with ⟨e, rfl⟩ | ⟨r, i, rfl, -⟩
  · exact envCoord_spatial I _ _ _
  · exact seed_spatial I _ _

theorem copyPhaseSet_subset (I : Run P p S) (o : Fin 2) {Lr R : ℕ} (c : ℤ × ℤ) {ℓ : RoadLabel}
    (hℓ : ℓ ∈ nearLabels Lr c) (hLR : Lr ≤ R) :
    copyPhaseSet I (RealizedAccess.copy I o ℓ) ⊆ RealizedAccess.neighborhood I o R c := by
  rintro q ⟨hw, rfl⟩
  by_cases hf : ℓ.family = 1
  · rw [copy_of_family_eq I o ℓ hf]
    apply wallPhase_mem_neighborhood
    have h := index_of_mem_nearLabels hℓ
    have hf0 : ℓ.family ≠ 0 := by rw [hf]; decide
    rw [ite_eq_right hf0] at h
    exact h.trans (by exact_mod_cast hLR)
  · exfalso
    rw [copy_of_family_ne I o ℓ hf] at hw
    exact absurd hw (by show RoadKind.comparison ≠ RoadKind.wall; decide)

theorem meshV_periods_copy (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ) :
    meshV I o (toPlane (k • I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ)))) =
      (k : ℝ) • Pi.single (labAxis ℓ) 1 := by
  by_cases hf : ℓ.family = 1
  · rw [copy_of_family_eq I o ℓ hf, copyOrientation_wallCopy, RealizedAccess.world,
      Gauges.orientation_worldKey, meshV_zsmul_transverse, labAxis, ite_eq_left hf]
  · rw [copy_of_family_ne I o ℓ hf, copyOrientation_compCopy, meshV_zsmul_periods, labAxis,
      ite_eq_right hf]

theorem meshV_phasedNominalPoint (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ) (x : I.Ω) :
    meshV I o (phasedNominalPoint I (RealizedAccess.label I o ℓ k) x) =
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) +
        (k : ℝ) • Pi.single (labAxis ℓ) 1 := by
  change meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x +
    k • I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ)))) = _
  rw [R418.toPlane_add, meshV_add, meshV_periods_copy]

theorem phasedRegistration_label (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (k : ℤ) (x : I.Ω)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    phasedRegistration I a (RealizedAccess.label I o ℓ k) x =
      (⌈meshV I o (phasedNominalPoint I (RealizedAccess.label I o ℓ k) x) 0 - 1 / 2⌉,
        ⌈meshV I o (phasedNominalPoint I (RealizedAccess.label I o ℓ k) x) 1 -
          Gauges.phaseFraction I a - 1 / 2⌉) := by
  simp only [phasedRegistration]
  rw [show labelWorld (RealizedAccess.label I o ℓ k) = RealizedAccess.world o from rfl,
    meshPoint_world]

theorem cell_offset_eq (I : Run P p S) (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (q : I.Coord) :
    Gauges.cell I (RealizedAccess.world o) a q =
      (⌊meshV I o (Gauges.primitiveLocation I q) 0⌋,
        ⌊meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a⌋) := by
  simp only [Gauges.cell, meshPoint_world]

/-- The nominal point of a near label at clock `t` is near the cell's center. -/
theorem nominal_near_center (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) {Lr : ℕ}
    (c : ℤ × ℤ) {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) (x : I.Ω) {t M : ℝ}
    (ht : |t - RealizedAccess.centerLevel I o ℓ c x| ≤ M) :
    |meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 +
        t * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 - ((c.1 : ℝ) + 1 / 2)| ≤ M + Lr + 1 / 2 ∧
      |meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 +
        t * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1 - ((c.2 : ℝ) + 1 / 2)| ≤
          M + Lr + 1 / 2 := by
  have hidx := index_of_mem_nearLabels hℓ
  have hidx' : |(ℓ.index : ℝ) - ((if ℓ.family = 0 then c.2 else c.1 : ℤ) : ℝ)| ≤ Lr := by
    exact_mod_cast hidx
  have hM := abs_le.mp ht
  rw [centerLevel_eq] at hM
  by_cases hf : ℓ.family = 1
  · have hz : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) =
        (ℓ.index : ℝ) • Pi.single 0 1 +
          Gauges.phaseFraction I (Gauges.phase I (RealizedAccess.copy I o ℓ) x) • Pi.single 1 1 := by
      rw [displacement_eq_labZ, labZ, copy_of_family_eq I o ℓ hf]
      exact meshV_wallPhaseOrigin I hdiv o ℓ.index _
    have hf0 : ℓ.family ≠ 0 := by rw [hf]; decide
    have hv0 : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 =
        ℓ.index := by
      rw [hz]; simp
    have hv1 : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 =
        Gauges.phaseFraction I (Gauges.phase I (RealizedAccess.copy I o ℓ) x) := by
      rw [hz]; simp
    have hs0 : (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp [labAxis, hf]
    have hs1 : (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1 = 1 := by simp [labAxis, hf]
    rw [ite_eq_right hf0] at hidx' hM
    rw [hv1] at hM
    rw [hv0, hv1, hs0, hs1]
    rw [abs_le] at hidx'
    constructor <;> rw [abs_le] <;> constructor <;> linarith [hidx'.1, hidx'.2, hM.1, hM.2]
  · have hz : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) =
        (ℓ.index : ℝ) • Pi.single 1 1 := by
      rw [copy_of_family_ne I o ℓ hf, displacement_compCopy, meshV_zsmul_transverse]
    have hf0 : ℓ.family = 0 := by
      rcases Fin.exists_fin_two.mp ⟨ℓ.family, rfl⟩ with h | h
      · exact h
      · exact absurd h hf
    have hv0 : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 = 0 := by
      rw [hz]; simp
    have hv1 : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 =
        ℓ.index := by
      rw [hz]; simp
    have hs0 : (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := by simp [labAxis, hf]
    have hs1 : (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by simp [labAxis, hf]
    rw [ite_eq_left hf0] at hidx' hM
    rw [hv0] at hM
    rw [hv0, hv1, hs0, hs1]
    rw [abs_le] at hidx'
    constructor <;> rw [abs_le] <;> constructor <;> linarith [hidx'.1, hidx'.2, hM.1, hM.2]

/-! ### Marked gauges of near labels -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The marked gauges of a near label agree** at period indices within `M` of the center
level, for samples agreeing on the declared neighbourhood. -/
theorem phasedGauge_label_agree (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) {Lr R : ℕ}
    (c : ℤ × ℤ) {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) {x x' : I.Ω}
    (hagree : ∀ q ∈ RealizedAccess.neighborhood I o R c, x q = x' q) {k : ℤ} {M : ℝ}
    (hk : |(k : ℝ) - RealizedAccess.centerLevel I o ℓ c x| ≤ M) (hLR : Lr ≤ R)
    (hR : 4 * (phasedRadius I : ℝ) + M + Lr + 5 ≤ R) :
    phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) x =
      phasedGauge hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) x' := by
  have hpR : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  have hnom := nominal_near_center I hdiv o c hℓ x hk
  have hreg (a : Fin (I.plan.phaseSize : ℕ)) :
      |((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 : ℝ) -
          (meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 +
            (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0)| ≤ 1 / 2 ∧
        |((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).2 : ℝ) -
          (meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 +
            (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1)| ≤ 3 / 2 := by
    have hφ := phaseFraction_mem I a
    rw [phasedRegistration_label, meshV_phasedNominalPoint]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    generalize meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 0 +
      (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 0 = y₀
    generalize meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) 1 +
      (k : ℝ) * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) 1 = y₁
    have c0 := Int.le_ceil (y₀ - 1 / 2)
    have c1 := Int.ceil_lt_add_one (y₀ - 1 / 2)
    have c2 := Int.le_ceil (y₁ - Gauges.phaseFraction I a - 1 / 2)
    have c3 := Int.ceil_lt_add_one (y₁ - Gauges.phaseFraction I a - 1 / 2)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [hφ.1, hφ.2]
  apply phasedGauge_congr_access hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k)
    (copy_world I o ℓ)
  · exact fun q hq => hagree q (copyPhaseSet_subset I o c hℓ hLR hq)
  · rintro q hq ⟨a, ha⟩
    apply hagree
    change Gauges.cell I (RealizedAccess.world o) a q ∈ Fields.square (phasedRadius I)
      (phasedRegistration I a (RealizedAccess.label I o ℓ k) x) at ha
    rw [cell_offset_eq] at ha
    obtain ⟨h1, h2⟩ := ha
    have h1' : |((⌊meshV I o (Gauges.primitiveLocation I q) 0⌋ : ℤ) : ℝ) -
        ((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 : ℝ)| ≤ phasedRadius I := by
      exact_mod_cast h1
    have h2' : |((⌊meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a⌋ : ℤ) : ℝ) -
        ((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).2 : ℝ)| ≤ phasedRadius I := by
      exact_mod_cast h2
    have hφ := phaseFraction_mem I a
    have f0 := Int.floor_le (meshV I o (Gauges.primitiveLocation I q) 0)
    have f1 := Int.lt_floor_add_one (meshV I o (Gauges.primitiveLocation I q) 0)
    have f2 := Int.floor_le (meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a)
    have f3 := Int.lt_floor_add_one
      (meshV I o (Gauges.primitiveLocation I q) 1 - Gauges.phaseFraction I a)
    obtain ⟨r0, r1⟩ := hreg a
    rw [abs_le] at h1' h2' r0 r1
    refine near_mem_neighborhood I hdiv o c hℓ x (worldCoords_spatial I _ hq) hk
      (ε := phasedRadius I + 4) ?_ (by linarith)
    intro j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [abs_le]
      constructor <;> linarith [h1'.1, h1'.2, r0.1, r0.2]
    · rw [abs_le]
      constructor <;> linarith [h2'.1, h2'.2, r1.1, r1.2]
  · intro a
    apply hagree
    have hstart : Gauges.absoluteStartColumn I (RealizedAccess.world o) = 0 := by
      have h := Gauges.absoluteStartColumn_worldKey_period I WorldKind.primary o 0
      rwa [zero_smul] at h
    change PilotReplacement.copyPhaseCoord I (Gauges.wallCopy I (RealizedAccess.world o)
      ((phasedRegistration I a (RealizedAccess.label I o ℓ k) x +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
          Gauges.absoluteStartColumn I (RealizedAccess.world o))) ∈ _
    apply wallPhase_mem_neighborhood
    rw [hstart, add_zero, Prod.fst_add]
    change |(phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 +
      4 * (phasedRadius I : ℤ) - c.1| ≤ (R : ℤ)
    obtain ⟨r0, -⟩ := hreg a
    obtain ⟨n0, -⟩ := hnom
    rw [abs_le] at r0 n0
    have hc : |((phasedRegistration I a (RealizedAccess.label I o ℓ k) x).1 : ℝ) +
        4 * (phasedRadius I : ℝ) - (c.1 : ℝ)| ≤ R := by
      rw [abs_le]
      constructor <;> linarith [r0.1, r0.2, n0.1, n0.2]
    exact_mod_cast hc

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
