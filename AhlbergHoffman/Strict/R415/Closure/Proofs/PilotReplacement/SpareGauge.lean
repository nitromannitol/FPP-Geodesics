/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareRoad
import Mathlib.Tactic

/-! # Exact locality of the localized spare period

The potentials of labels of the spare completion read the two spare environments and the seeds of their
copies and the label road's phase (`potential_spare_congr`). The phased spare gauge is therefore a
product kernel that keeps, besides phases, only the spare-world coordinates of its conditioning
windows and the phase of its reference wall (`spareGauge_congr`, for the phased gauge of a
non-wall label). With the spare road's records and
the masked spare box (`SpareRoad.lean`) this gives `localSpare_agree`: the localized spare period
agrees on worlds that agree on the spare-role primitives within `spareRadius H` of its slab.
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

/-! ### Potentials of spare-completion labels -/

/-- The spatial inputs of the generator and fresh spare comparison, both of spare role. -/
def spareWorldCoords (I : Run P p S) (o : Fin 2) : Set I.Coord :=
  {q | (∃ w, (w = spareKey o ∨ w = spareComparisonKey o) ∧ ∃ e,
      q = World.environmentCoordinate (Gauges.retained I w) w e) ∨
    ∃ (r : RoadCopy I.periods I.plan.phaseSize) (i : I.U.Index), q = .inr (.inl (r, i)) ∧
      (r.1.1 = spareKey o ∨ r.1.1 = spareComparisonKey o)}

theorem environment_spare_congr (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (hw : w = spareKey o ∨ w = spareComparisonKey o) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ spareWorldCoords I o, ω₁ q = ω₂ q) :
    World.environment (Gauges.retained I w) w ω₁ =
      World.environment (Gauges.retained I w) w ω₂ := by
  funext e
  exact h _ (Or.inl ⟨w, hw, e, rfl⟩)

theorem seeds_spare_congr (I : Run P p S) (o : Fin 2) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ spareWorldCoords I o, ω₁ q = ω₂ q) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = spareKey o ∨ r.1.1 = spareComparisonKey o) : World.seeds r ω₁ = World.seeds r ω₂ := by
  funext i
  exact h _ (Or.inr ⟨r, i, rfl, hr⟩)

theorem roadAtPhase_spare_congr (I : Run P p S) (o : Fin 2) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = spareKey o ∨ r.1.1 = spareComparisonKey o) (a : Fin (I.plan.phaseSize : ℕ)) {ω₁ ω₂ : I.Ω}
    (h : ∀ q ∈ spareWorldCoords I o, ω₁ q = ω₂ q) :
    Gauges.roadAtPhase I (spareComparisonKey o) r a ω₁ = Gauges.roadAtPhase I (spareComparisonKey o) r a ω₂ := by
  have hw : Gauges.inputWorld I (spareComparisonKey o) r = spareKey o ∨
      Gauges.inputWorld I (spareComparisonKey o) r = spareComparisonKey o := by
    unfold Gauges.inputWorld
    split_ifs
    · exact hr
    · exact Or.inr rfl
  have he := environment_spare_congr I o _ hw h
  have hs (z : ℤ × ℤ) : World.seeds (Gauges.seedCopy I r z) ω₁ =
      World.seeds (Gauges.seedCopy I r z) ω₂ := seeds_spare_congr I o h _ hr
  unfold Gauges.roadAtPhase
  obtain ⟨r1, r2⟩ := r
  cases r2 with
  | inl q => simp only [World.road, World.input, he, hs]
  | inr q => simp only [World.road, World.input, he, hs]

theorem road_spare_congr (I : Run P p S) (o : Fin 2) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1 = spareKey o ∨ r.1.1 = spareComparisonKey o) {ω₁ ω₂ : I.Ω} (h : ∀ q ∈ spareWorldCoords I o, ω₁ q = ω₂ q)
    (hph : Gauges.phase I r ω₁ = Gauges.phase I r ω₂) :
    Gauges.road I (spareComparisonKey o) r ω₁ = Gauges.road I (spareComparisonKey o) r ω₂ := by
  unfold Gauges.road
  rw [hph]
  exact roadAtPhase_spare_congr I o r hr _ h

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The potential of a spare-completion label reads only the spare world's coordinates and the
phase of its road. -/
theorem potential_spare_congr (I : Run P p S) (o : Fin 2) (l : I.Λ) (hl : l.1 = spareComparisonKey o)
    (hr : l.2.1.1.1 = spareKey o ∨ l.2.1.1.1 = spareComparisonKey o) {ω₁ ω₂ : I.Ω} (h : ∀ q ∈ spareWorldCoords I o, ω₁ q = ω₂ q)
    (hph : Gauges.phase I l.2.1 ω₁ = Gauges.phase I l.2.1 ω₂) :
    Gauges.potential hPF hp hMoment hμ I l ω₁ = Gauges.potential hPF hp hMoment hμ I l ω₂ := by
  have hR : Gauges.road I (labelWorld l) l.2.1 ω₁ = Gauges.road I (labelWorld l) l.2.1 ω₂ := by
    change Gauges.road I l.1 l.2.1 ω₁ = Gauges.road I l.1 l.2.1 ω₂
    rw [hl]
    exact road_spare_congr I o _ hr h hph
  have hE : Gauges.environment I (labelWorld l) ω₁ = Gauges.environment I (labelWorld l) ω₂ := by
    change World.environment (Gauges.retained I l.1) l.1 ω₁ =
      World.environment (Gauges.retained I l.1) l.1 ω₂
    rw [hl]
    exact environment_spare_congr I o _ (Or.inr rfl) h
  have ha : Gauges.anchor I l ω₁ = Gauges.anchor I l ω₂ := by
    unfold Gauges.anchor Gauges.anchorParameter
    rw [hR]
  simp only [Gauges.potential, hE, ha]

/-! ### The phased spare gauge -/

theorem displacement_spareCopy (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    Gauges.displacement I (spareCopy I o) ω = Gauges.copyOrigin I (spareCopy I o) := by
  rw [← spareShift_eq]
  simp only [Gauges.displacement, phase_spareCopy, spareShift]

theorem copyOrientation_spareCopy (I : Run P p S) (o : Fin 2) :
    Gauges.copyOrientation I (spareCopy I o) = o := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · rfl
  · rfl

/-- The phased registration of a spare label is deterministic. -/
theorem phasedRegistration_spare (I : Run P p S) (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ))
    (k : ℤ) (ω ω' : I.Ω) :
    phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω =
      phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω' := by
  simp only [phasedRegistration, phasedNominalPoint, displacement_spareCopy]

/-- The phased registration of the spare label `k` is within `3/2` columns of `k`. -/
theorem phasedRegistration_spare_fst (I : Run P p S) (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ))
    (k : ℤ) (ω : I.Ω) :
    |((phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω).1 : ℝ) - k| ≤ 3 / 2 := by
  have hx : (Gauges.meshPoint I (labelWorld ((spareComparisonKey o, spareCopy I o, k, 0) : I.Λ))
      (phasedNominalPoint I (spareComparisonKey o, spareCopy I o, k, 0) ω)).1 =
      slabCoord I o (toPlane (Gauges.copyOrigin I (spareCopy I o))) + k := by
    change (Gauges.meshPoint I (spareComparisonKey o) _).1 = _
    rw [spareComparisonKey, meshPoint_zero_key]
    simp only [phasedNominalPoint, displacement_spareCopy, copyOrientation_spareCopy,
      R418.toPlane_add, slabCoord_add, slabCoord_zsmul_periods]
  have hc := slabCoord_spareOrigin I o
  simp only [phasedRegistration]
  rw [hx]
  set x := slabCoord I o (toPlane (Gauges.copyOrigin I (spareCopy I o))) + (k : ℝ)
  have h1 := Int.le_ceil (x - 1 / 2)
  have h2 := Int.ceil_lt_add_one (x - 1 / 2)
  rw [abs_le]
  constructor <;> linarith [hc.1, hc.2]

/-- **Locality of the phased spare gauge.** It reads, besides phases, only the spare-world
coordinates of its conditioning windows and the phase of its reference wall. -/
theorem spareGauge_congr (I : Run P p S) (o : Fin 2) (k : ℤ) {ω ω' : I.Ω}
    (hwin : ∀ q ∈ spareWorldCoords I o, (∃ a : Fin (I.plan.phaseSize : ℕ),
      Gauges.cell I (spareComparisonKey o) a q ∈ Fields.square (phasedRadius I)
        (phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω)) → ω q = ω' q)
    (href : ∀ a : Fin (I.plan.phaseSize : ℕ),
      ω (.inr (.inr (spareComparisonKey o, Gauges.copyOrigin I (Gauges.wallCopy I (spareComparisonKey o)
        ((phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
            Gauges.absoluteStartColumn I (spareComparisonKey o)))))) =
      ω' (.inr (.inr (spareComparisonKey o, Gauges.copyOrigin I (Gauges.wallCopy I (spareComparisonKey o)
        ((phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω +
          (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
            Gauges.absoluteStartColumn I (spareComparisonKey o))))))) :
    spareGauge hPF hp hMoment hμ I o k ω = spareGauge hPF hp hMoment hμ I o k ω' := by
  set l : I.Λ := (spareComparisonKey o, spareCopy I o, k, 0) with hl
  set Φ := Fields.phaseCoordinates (I := I)
  set V := Gauges.potential hPF hp hMoment hμ I
  set R := phasedRadius I
  set w := spareComparisonKey o
  have hΦ : ∀ i ∈ Φ, i ∉ spareWorldCoords I o := by
    rintro i ⟨w', x, rfl⟩ (⟨w, -, e, he⟩ | ⟨r, i', he, -⟩)
    · simp [World.environmentCoordinate] at he
    · cases he
  have hVl : ∀ x y : I.Ω, (∀ i ∈ spareWorldCoords I o, x i = y i) → V l x = V l y := fun x y hxy =>
    potential_spare_congr hPF hp hMoment hμ I o l rfl (Or.inl rfl) hxy
      (by rw [phase_spareCopy, phase_spareCopy])
  unfold spareGauge phasedGauge
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : phasedRegistration I a l ω' = phasedRegistration I a l ω :=
    phasedRegistration_spare I o a k ω' ω
  dsimp only
  rw [hz]
  set z := phasedRegistration I a l ω
  set rc := Gauges.wallCopy I w ((z + (4 * (R : ℤ), 4 * (R : ℤ))).1 + Gauges.absoluteStartColumn I w)
  set M : Set I.Coord := spareWorldCoords I o ∪ {.inr (.inr (w, Gauges.copyOrigin I rc))}
  have hph (x y : I.Ω) (hxy : ∀ i ∈ M, x i = y i) : Gauges.phase I rc x = Gauges.phase I rc y := by
    have hwall : rc.1.2.2 = RoadKind.wall := rfl
    simp only [Gauges.phase, hwall, World.phases]
    exact hxy _ (Or.inr rfl)
  have hΔ : ∀ x y : I.Ω, (∀ i ∈ M, x i = y i) →
      (V l x - V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) x) x) =
        (V l y - V (phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) y) y) := by
    intro x y hxy
    have hsw : ∀ i ∈ spareWorldCoords I o, x i = y i := fun i hi => hxy i (Or.inl hi)
    have href' : phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) x =
        phasedReference I w a (z + (4 * (R : ℤ), 4 * (R : ℤ))) y := by
      simp only [phasedReference, Gauges.displacement]
      rw [hph x y hxy]
    rw [href', hVl x y hsw]
    congr 1
    exact potential_spare_congr hPF hp hMoment hμ I o _ rfl (Or.inr rfl) hsw (hph x y hxy)
  have hAM : ∀ i ∈ M, i ∈ Φ → ω i = ω' i := by
    rintro i (hi | hi) hiΦ
    · exact absurd hi (hΦ i hiΦ)
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact href a
  have hWM : ∀ i ∈ M, i ∈ {i | Gauges.cell I w a i ∈ Fields.square R z} → ω i = ω' i := by
    rintro i (hi | hi) hiW
    · exact hwin i hi ⟨a, hiW⟩
    · rw [Set.mem_singleton_iff] at hi
      subst hi
      exact href a
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Access.signedKernel_dependsOn _ _ (spareWorldCoords I o) hVl ω ω'
      (fun i hi => absurd hi.2 (hΦ i hi.1))
  · exact Access.signedKernel_dependsOn _ _ M hΔ ω ω' (fun i hi => by
      rcases hi.1 with hiW | hiΦ
      · exact hWM i hi.2 hiW
      · exact hAM i hi.2 hiΦ)
  · exact Access.signedKernel_dependsOn _ _ M hΔ ω ω' (fun i hi => hAM i hi.2 hi.1)

/-! ### The localized spare period -/

/-- The structural radius of the spare supports: four phased conditioning radii and margins
(a function of `H` only). -/
def spareRadius (H : ℕ) : ℝ := 4 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 30

theorem spareRadius_eq (I : Run P p S) :
    spareRadius I.plan.H = 4 * (phasedRadius I : ℝ) + 30 := rfl

/-- **Exact locality of the localized spare period.** -/
theorem localSpare_agree (I : Run P p S) (hI : Side I) (o : Fin 2) (j : ℤ) (ω ω' : I.Ω)
    (h : ∀ q ∈ slotSupport I o (spareRadius I.plan.H) Role.spare j, ω q = ω' q) :
    localSpare hPF hp hMoment hμ I o j ω = localSpare hPF hp hMoment hμ I o j ω' := by
  have hR0 : (0 : ℝ) ≤ (phasedRadius I : ℝ) := Nat.cast_nonneg _
  have hρ := spareRadius_eq I
  have hρ24 : 24 ≤ spareRadius I.plan.H := by rw [hρ]; linarith
  have hρ4 : 4 ≤ spareRadius I.plan.H := by linarith
  have hg (k : ℤ) (hk : |(k : ℝ) - j| ≤ 1) :
      spareGauge hPF hp hMoment hμ I o k ω = spareGauge hPF hp hMoment hμ I o k ω' := by
    apply spareGauge_congr hPF hp hMoment hμ I o k
    · rintro q hq ⟨a, ha⟩
      apply h q
      refine ⟨?_, ?_⟩
      · rcases hq with ⟨w, hw, e, rfl⟩ | ⟨r, i, rfl, hr⟩
        · exact roleOf_envCoord_spareEither I o w hw e
        · exact roleOf_seed_spareEither I o r hr i
      · rw [slab_eq_slabCoord]
        have h1 := slabCoord_of_cell I o a q ha
        have h2 := phasedRegistration_spare_fst I o a k ω
        rw [abs_le] at h1 h2 hk ⊢
        rw [hρ]
        constructor <;> linarith
    · intro a
      apply h
      refine phase_mem_slotSupport_comparison I o j _ ?_
      rw [slabCoord_wallCopy_comparison]
      have h2 := phasedRegistration_spare_fst I o a k ω
      have hc0 : Gauges.absoluteStartColumn I (spareComparisonKey o) = 0 :=
        Gauges.absoluteStartColumn_worldKey_zero I _ o
      rw [Prod.fst_add, hc0, add_zero]
      push_cast
      rw [abs_le] at h2 hk ⊢
      rw [hρ]
      constructor <;> linarith
  have hg0 := hg j (by simp)
  have hg1 := hg (j + 1) (by push_cast; norm_num)
  unfold localSpare P2.correctedPeriod
  rw [maskedEnvironment_spareBox_eq I o j hρ4 ω ω' h, spareRoad_rawCost_eq I hI o j hρ24 _ ω ω' h]
  beta_reduce
  rw [hg0, hg1]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
