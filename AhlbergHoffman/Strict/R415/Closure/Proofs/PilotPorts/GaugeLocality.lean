/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeBasics
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseSteps
public import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # Finite-phase locality of the phased gauge

These are, for the phased gauge, the dependence of the gauge on its support only, the inclusion of
its spatial support in a box, its dependence at fixed phases on that box only, and its
measurability for the observation σ-algebra of its support.

The phased nominal point is the phase-free one moved by `φ • period`, `φ ∈ [0, 1)` the label's
phase fraction (exact under `phaseDivisor ∣ n`). In the label world's mesh this moves each
coordinate by a number in `[0, 1)`, so each coordinate of the phased registration is the old
registration or one more. Hence every phased window lies in the old window enlarged by one cell
(`phasedSpatialSupport` uses two), and the phased reference wall is the old reference column or
the next one (`phasedPhaseKeys` keeps `-1, 0, 1`). The registration itself only reads the label's
own phase.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The phased registration is the old one or one more -/

theorem toPlane_period (I : Run P p S) (o : Fin 2) :
    toPlane (I.periods o) = (I.n : ℝ) •
      (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) := by
  fin_cases o
  · exact Classical.choose_spec I.roads.2.1.period_lattice
  · exact Classical.choose_spec I.roads.2.2.period_lattice

theorem abFrame_period (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (I.periods o)) = Pi.single o 1 := by
  have hd : abFrame I.plan.g
      (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) = Pi.single o 1 := by
    fin_cases o
    · exact abFrame_directionA I.plan.g
    · exact abFrame_directionB I.plan.g
  have hn : (I.n : ℝ) ≠ 0 := by exact_mod_cast I.n.ne_zero
  rw [toPlane_period, smul_smul, one_div_mul_cancel hn, one_smul, hd]

theorem single_mul_mem (φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ < 1) (o i : Fin 2) :
    0 ≤ φ * (Pi.single o (1 : ℝ) : Fin 2 → ℝ) i ∧ φ * (Pi.single o (1 : ℝ) : Fin 2 → ℝ) i < 1 := by
  by_cases h : i = o
  · subst h
    simp only [Pi.single_eq_same, mul_one]
    exact ⟨h0, h1⟩
  · simp only [Pi.single_eq_of_ne h, mul_zero]
    exact ⟨le_rfl, zero_lt_one⟩

/-- The phased nominal point in the label world's mesh: the old one moved by less than one in
each coordinate. -/
theorem meshPoint_phasedNominalPoint (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l : I.Λ) (ω : I.Ω) :
    ∃ δ₁ δ₂ : ℝ, 0 ≤ δ₁ ∧ δ₁ < 1 ∧ 0 ≤ δ₂ ∧ δ₂ < 1 ∧
      Gauges.meshPoint I (labelWorld l) (Closure.Improvement.phasedNominalPoint I l ω) =
        ((Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).1 + δ₁,
          (Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).2 + δ₂) := by
  have hφ := Gauges.phaseFraction_mem_Ico I (Gauges.phase I l.2.1 ω)
  have hpt : Closure.Improvement.phasedNominalPoint I l ω = Gauges.nominalPoint I l +
      Gauges.phaseFraction I (Gauges.phase I l.2.1 ω) •
        toPlane (I.periods (Gauges.copyOrientation I l.2.1)) := by
    unfold Closure.Improvement.phasedNominalPoint Gauges.nominalPoint Gauges.displacement
    rw [show Gauges.nominalOrigin I l.2.1 +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1))
            (Gauges.phase I l.2.1 ω) + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1) =
        (Gauges.nominalOrigin I l.2.1 + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)) +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1))
            (Gauges.phase I l.2.1 ω) by abel,
      R418.toPlane_add, Recipes.Integrator.LocalComparison.offsetVector_toPlane I hdiv]
  have hframe : abFrame I.plan.g ((1 / (I.n : ℝ)) •
      (Gauges.phaseFraction I (Gauges.phase I l.2.1 ω) •
        toPlane (I.periods (Gauges.copyOrientation I l.2.1)))) =
      Gauges.phaseFraction I (Gauges.phase I l.2.1 ω) •
        Pi.single (Gauges.copyOrientation I l.2.1) 1 := by
    rw [smul_comm, map_smul, abFrame_period]
  have e : (1 / (I.n : ℝ)) • (Gauges.nominalPoint I l +
      Gauges.phaseFraction I (Gauges.phase I l.2.1 ω) •
        toPlane (I.periods (Gauges.copyOrientation I l.2.1)) -
      toPlane (Gauges.origin (labelWorld l))) =
      (1 / (I.n : ℝ)) • (Gauges.nominalPoint I l - toPlane (Gauges.origin (labelWorld l))) +
        (1 / (I.n : ℝ)) • (Gauges.phaseFraction I (Gauges.phase I l.2.1 ω) •
          toPlane (I.periods (Gauges.copyOrientation I l.2.1))) := by
    rw [← smul_add]
    congr 1
    abel
  obtain ⟨h1, h1'⟩ := single_mul_mem _ hφ.1 hφ.2 (Gauges.copyOrientation I l.2.1)
    (Gauges.orientation (labelWorld l))
  obtain ⟨h2, h2'⟩ := single_mul_mem _ hφ.1 hφ.2 (Gauges.copyOrientation I l.2.1)
    (Gauges.transverse (Gauges.orientation (labelWorld l)))
  refine ⟨_, _, h1, h1', h2, h2', ?_⟩
  rw [hpt]
  simp only [Gauges.meshPoint, e, map_add, hframe, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Each coordinate of the phased registration is the old registration or one more. -/
theorem phasedRegistration_bounds (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (a : Fin (I.plan.phaseSize : ℕ))
    (l : I.Λ) (ω : I.Ω) :
    (Gauges.registration I a l).1 ≤ (Closure.Improvement.phasedRegistration I a l ω).1 ∧
      (Closure.Improvement.phasedRegistration I a l ω).1 ≤ (Gauges.registration I a l).1 + 1 ∧
      (Gauges.registration I a l).2 ≤ (Closure.Improvement.phasedRegistration I a l ω).2 ∧
      (Closure.Improvement.phasedRegistration I a l ω).2 ≤ (Gauges.registration I a l).2 + 1 := by
  obtain ⟨δ₁, δ₂, h1, h1', h2, h2', hm⟩ := meshPoint_phasedNominalPoint I hdiv l ω
  simp only [Closure.Improvement.phasedRegistration, Gauges.registration, hm]
  refine ⟨Int.ceil_mono (by linarith), ?_, Int.ceil_mono (by linarith), ?_⟩
  · rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith)
  · rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith)

/-! ### Phase keys -/

theorem phase_eq_of_key (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) (x y : I.Ω)
    (h : x (Access.phaseCoord I (Gauges.phaseKey I r)) =
      y (Access.phaseCoord I (Gauges.phaseKey I r))) :
    Gauges.phase I r x = Gauges.phase I r y := by
  unfold Gauges.phase
  split
  · exact h
  · rfl

theorem phasedRegistration_eq_of_key (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    (x y : I.Ω)
    (h : x (Access.phaseCoord I (Gauges.phaseKey I l.2.1)) =
      y (Access.phaseCoord I (Gauges.phaseKey I l.2.1))) :
    Closure.Improvement.phasedRegistration I a l x =
      Closure.Improvement.phasedRegistration I a l y := by
  simp only [Closure.Improvement.phasedRegistration, Closure.Improvement.phasedNominalPoint,
    Gauges.displacement, phase_eq_of_key I l.2.1 x y h]

theorem own_mem_phasedPhaseKeys (I : Run P p S) (l : I.Λ) :
    Gauges.phaseKey I l.2.1 ∈ Closure.phasedPhaseKeys I l :=
  Finset.mem_union_left _ (Finset.mem_singleton_self _)

/-- The reference wall of a phased window is in the phase key list. -/
theorem ref_mem_phasedPhaseKeys (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (a : Fin (I.plan.phaseSize : ℕ))
    (l : I.Λ) (ω : I.Ω) :
    Gauges.phaseKey I (Gauges.wallCopy I (labelWorld l)
      ((Closure.Improvement.phasedRegistration I a l ω +
        (4 * (Closure.Improvement.phasedRadius I : ℤ),
          4 * (Closure.Improvement.phasedRadius I : ℤ))).1 +
        Gauges.absoluteStartColumn I (labelWorld l))) ∈ Closure.phasedPhaseKeys I l := by
  obtain ⟨b1, b2, -, -⟩ := phasedRegistration_bounds I hdiv a l ω
  have h0 : (Gauges.registration I a l).1 =
      (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩ l).1 := rfl
  refine Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(Closure.Improvement.phasedRegistration I a l ω).1 -
      (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩ l).1, ?_, ?_⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · congr 2
    simp only [Prod.fst_add]
    ring

/-! ### Exact dependence -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem refIncrement_dependsOn (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) :
    Access.DependsOn I (refIncrement hPF hp hMoment hμ I l a z)
      (Access.spatialSet I ∪ {Access.phaseCoord I (Gauges.phaseKey I l.2.1),
        Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I (labelWorld l)
          ((z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
            4 * (Closure.Improvement.phasedRadius I : ℤ))).1 +
            Gauges.absoluteStartColumn I (labelWorld l))))}) := by
  intro u v huv
  have hl := Gauges.potential_dependsOn hPF hp hMoment hμ I l u v (fun i hi => huv i (by
    rcases hi with hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)))
  have hph := phase_eq_of_key I (Gauges.wallCopy I (labelWorld l)
    ((z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
      4 * (Closure.Improvement.phasedRadius I : ℤ))).1 +
      Gauges.absoluteStartColumn I (labelWorld l))) u v (huv _ (Or.inr (Or.inr rfl)))
  have hr : Closure.Improvement.phasedReference I (labelWorld l) a
      (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
        4 * (Closure.Improvement.phasedRadius I : ℤ))) u =
      Closure.Improvement.phasedReference I (labelWorld l) a
        (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
          4 * (Closure.Improvement.phasedRadius I : ℤ))) v := by
    simp only [Closure.Improvement.phasedReference, Gauges.displacement, hph]
  have hk := Gauges.potential_dependsOn hPF hp hMoment hμ I
    (Closure.Improvement.phasedReference I (labelWorld l) a
      (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
        4 * (Closure.Improvement.phasedRadius I : ℤ))) v) u v (fun i hi => huv i (by
    rcases hi with hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inr hi)))
  unfold refIncrement
  rw [hl, hr, hk]

/-- **The phased gauge depends only on its support.** -/
theorem phasedGauge_dependsOn (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l : I.Λ) :
    Access.DependsOn I (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l)
      (Closure.phasedSupport I l) := by
  intro x y hxy
  have hkey (k) (hk : k ∈ Closure.phasedPhaseKeys I l) :
      x (Access.phaseCoord I k) = y (Access.phaseCoord I k) :=
    hxy _ (Or.inr ⟨k, hk, rfl⟩)
  have hΦsp (i : I.Coord) (hi : i ∈ Fields.phaseCoordinates (I := I))
      (hsp : i ∈ Access.spatialSet I) : False := by
    obtain ⟨w, z, rfl⟩ := hi
    exact hsp (w, z) rfl
  have hv : Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
        (Gauges.potential hPF hp hMoment hμ I l) x =
      Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
        (Gauges.potential hPF hp hMoment hμ I l) y := by
    refine Access.signedKernel_dependsOn _ _ _ (Gauges.potential_dependsOn hPF hp hMoment hμ I l)
      x y fun i hi => ?_
    rcases hi.2 with hsp | hph
    · exact (hΦsp i hi.1 hsp).elim
    · rw [Set.mem_singleton_iff] at hph
      subst hph
      exact hkey _ (own_mem_phasedPhaseKeys I l)
  unfold Closure.Improvement.phasedGauge
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hreg := phasedRegistration_eq_of_key I a l x y (hkey _ (own_mem_phasedPhaseKeys I l))
  have hrefkey := ref_mem_phasedPhaseKeys I hdiv a l x
  have hb := phasedRegistration_bounds I hdiv a l x
  simp only []
  rw [← hreg]
  generalize Closure.Improvement.phasedRegistration I a l x = z at hrefkey hb ⊢
  have hd (A : Set I.Coord)
      (hA : ∀ i ∈ A, i ∈ Access.spatialSet I → i ∈ Closure.phasedSpatialSupport I l) :
      Access.signedKernel (I.Q F) A (refIncrement hPF hp hMoment hμ I l a z) x =
        Access.signedKernel (I.Q F) A (refIncrement hPF hp hMoment hμ I l a z) y := by
    refine Access.signedKernel_dependsOn _ A _ (refIncrement_dependsOn hPF hp hMoment hμ I l a z)
      x y fun i hi => ?_
    rcases hi.2 with hsp | hph
    · exact hxy i (Or.inl (hA i hi.1 hsp))
    · rcases hph with rfl | hph
      · exact hkey _ (own_mem_phasedPhaseKeys I l)
      · rw [Set.mem_singleton_iff] at hph
        subst hph
        exact hkey _ hrefkey
  have hwin : ∀ i ∈ ({i | Gauges.cell I (labelWorld l) a i ∈
      Fields.square (Closure.Improvement.phasedRadius I) z} ∪ Fields.phaseCoordinates (I := I)),
      i ∈ Access.spatialSet I → i ∈ Closure.phasedSpatialSupport I l := by
    rintro i (hi | hi) hsp
    · refine ⟨a, ?_⟩
      obtain ⟨hi1, hi2⟩ := hi
      obtain ⟨b1, b2, b3, b4⟩ := hb
      refine ⟨?_, ?_⟩
      · rw [abs_le] at hi1 ⊢
        push_cast at hi1 ⊢
        constructor <;> linarith [hi1.1, hi1.2]
      · rw [abs_le] at hi2 ⊢
        push_cast at hi2 ⊢
        constructor <;> linarith [hi2.1, hi2.2]
    · exact (hΦsp i hi hsp).elim
  exact congrArg₂ (fun b c : ℝ => b - c) (congrArg₂ (· + ·) hv (hd _ hwin))
    (hd _ fun i hi hsp => (hΦsp i hi hsp).elim)

/-! ### Box, fixed phases and observation measurability -/

theorem floor_offset_le_one (x δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |⌊x - δ⌋ - ⌊x⌋| ≤ (1 : ℤ) := by
  have h₁ := Int.floor_mono (sub_le_self x hδ)
  have h₂ := Int.floor_mono (show x ≤ x - δ + 1 by linarith only [hδ'])
  rw [Int.floor_add_one] at h₂
  rw [abs_le]
  omega

theorem ceil_offset_le_one (x δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |⌈x - δ⌉ - ⌈x⌉| ≤ (1 : ℤ) := by
  have h₁ := Int.ceil_mono (sub_le_self x hδ)
  have h₂ := Int.ceil_mono (show x ≤ x - δ + 1 by linarith only [hδ'])
  rw [Int.ceil_add_one] at h₂
  rw [abs_le]
  omega

/-- **The phased spatial support lies in one box.** -/
theorem phasedSpatialSupport_subset_box (I : Run P p S) (l : I.Λ) :
    Closure.phasedSpatialSupport I l ⊆
      {i | Gauges.cell I (labelWorld l) ⟨0, I.plan.phaseSize.pos⟩ i ∈
        Fields.square (Closure.Improvement.phasedRadius I + 4)
          (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩ l)} := by
  rintro i ⟨a, hi⟩
  have hδ := Gauges.phaseFraction_mem_Ico I a
  have hfloor := floor_offset_le_one
    (Gauges.meshPoint I (labelWorld l) (Gauges.primitiveLocation I i)).2
    (Gauges.phaseFraction I a) hδ.1 hδ.2.le
  have hceil := ceil_offset_le_one
    ((Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).2 - 1/2)
    (Gauges.phaseFraction I a) hδ.1 hδ.2.le
  rw [show (Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).2 - 1/2 -
      Gauges.phaseFraction I a = (Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).2 -
        Gauges.phaseFraction I a - 1/2 by ring] at hceil
  change |(Gauges.cell I (labelWorld l) ⟨0, I.plan.phaseSize.pos⟩ i).1 -
      (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩ l).1| ≤ _ ∧
    |(Gauges.cell I (labelWorld l) ⟨0, I.plan.phaseSize.pos⟩ i).2 -
      (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩ l).2| ≤ _
  constructor
  · exact hi.1.trans (by omega)
  · have hiy := hi.2
    change |⌊(Gauges.meshPoint I (labelWorld l) (Gauges.primitiveLocation I i)).2 -
        Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩⌋ -
      ⌈(Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).2 -
        Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩ - 1/2⌉| ≤ _
    simp only [Gauges.phaseFraction, Nat.cast_zero, zero_div, sub_zero]
    change |⌊(Gauges.meshPoint I (labelWorld l) (Gauges.primitiveLocation I i)).2 -
        Gauges.phaseFraction I a⌋ -
      ⌈(Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)).2 -
        Gauges.phaseFraction I a - 1/2⌉| ≤ _ at hiy
    have hf := abs_le.mp hfloor
    have hc := abs_le.mp hceil
    have hh := abs_le.mp hiy
    rw [abs_le]
    push_cast at hh ⊢
    omega

/-- **The support of a marked phased gauge lies in its column.** -/
theorem phasedSupport_subset_column (I : Run P p S) (kind : WorldKind) (o : Fin 2) (j k : ℤ) :
    Closure.phasedSupport I (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I
        (Gauges.worldKey kind o 0) (j, k)) ⊆
      Gauges.columnSupport I (Gauges.worldKey kind o 0) j (Closure.phasedColumnRadius I) := by
  have hw : labelWorld (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I
      (Gauges.worldKey kind o 0) (j, k)) = Gauges.worldKey kind o 0 := rfl
  have hreg := Recipes.Integrator.LinkCoding.MomentEstimates.registration_zero_markedLabel I
    kind o (j, k)
  have hR : 1 ≤ Closure.Improvement.phasedRadius I := by
    unfold Closure.Improvement.phasedRadius
    omega
  intro i hi
  rcases hi with hi | ⟨q, hq, rfl⟩
  · have hs := phasedSpatialSupport_subset_box I _ hi
    rw [hreg] at hs
    have h1 : |(Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i).1 - j| ≤
        ((Closure.Improvement.phasedRadius I + 4 : ℕ) : ℤ) := hs.1
    show |(Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i).1 - j| ≤
      ((Closure.phasedColumnRadius I : ℕ) : ℤ)
    refine h1.trans ?_
    unfold Closure.phasedColumnRadius
    push_cast
    omega
  · simp only [Finset.mem_coe, Closure.phasedPhaseKeys, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image] at hq
    rcases hq with rfl | ⟨d, hd, rfl⟩
    · show Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I (Gauges.worldKey kind o 0) j)) ∈
        Gauges.columnSupport I (Gauges.worldKey kind o 0) j (Closure.phasedColumnRadius I)
      rw [Gauges.columnSupport, Set.mem_ofPred_eq, Gauges.cell_phaseKey_wallCopy, sub_self, abs_zero]
      positivity
    · rw [Gauges.columnSupport, Set.mem_ofPred_eq, hw, hreg]
      simp only [Gauges.absoluteStartColumn_worldKey_zero, add_zero]
      rw [Gauges.cell_phaseKey_wallCopy]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      unfold Closure.phasedColumnRadius
      push_cast
      rw [abs_le]
      rcases hd with rfl | rfl | rfl <;> constructor <;> omega

/-- Monotonicity of exact dependence in the support. -/
theorem dependsOn_mono (I : Run P p S) {β : Type*} {f : I.Ω → β} {M M' : Set I.Coord}
    (hf : Access.DependsOn I f M) (hM : M ⊆ M') : Access.DependsOn I f M' :=
  fun x y hxy => hf x y fun i hi => hxy i (hM hi)

/-- **Fixing the phases leaves a function of the spatial support**, from the dependence on the support. -/
theorem phasedGauge_withPhases_dependsOn (I : Run P p S) (l : I.Λ)
    (hdep : Access.DependsOn I (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l)
      (Closure.phasedSupport I l))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Access.DependsOn I
      (fun ω => Closure.Improvement.phasedGauge hPF hp hMoment hμ I l (Access.withPhases I π ω))
      (Closure.phasedSpatialSupport I l) := by
  have h : Access.DependsOn I (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l)
      (Closure.phasedSpatialSupport I l ∩ Access.spatialSet I ∪ Access.phaseCoord I '' Set.univ) := by
    refine dependsOn_mono I hdep fun i hi => ?_
    by_cases hsp : i ∈ Access.spatialSet I
    · rcases hi with hi | ⟨k, -, rfl⟩
      · exact Or.inl ⟨hi, hsp⟩
      · exact Or.inr ⟨k, Set.mem_univ _, rfl⟩
    · simp only [Access.spatialSet, Set.mem_ofPred_eq, not_forall, not_not] at hsp
      obtain ⟨k, rfl⟩ := hsp
      exact Or.inr ⟨k, Set.mem_univ _, rfl⟩
  exact dependsOn_mono I (Access.dependsOn_withPhases I h π) Set.inter_subset_left

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
