/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.PrimaryGeometry
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
import Mathlib.Tactic

/-! # Exact locality of the localized primary minimum

On worlds agreeing on the primary-role primitives within `slotRadius H` of slab `i`:
* walls `i, i + 1` of the primary world are equal (every window tube of a wall lies at its column,
  and normalized roads agreeing on every window are equal, `eq_of_windowShift`);
* the primary baseline agrees near the slot up to one index shift (`baseline_windowShift`), so the
  local cuts move with that shift (`WindowShift.localMeetPair_eq`) and the baseline cost between
  them is unchanged (`WindowShift.rawOccurrenceCost_int`);
* the marked wall gauges, the masked slot, cut and link environments and the centers are equal.
Hence the localized `Z_i = min(B_i, X_i/β + E_i)` agrees (`localPrimaryMinimum_agree`).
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

/-- The structural radius of the slot supports (a function of `H` only). -/
def slotRadius (H : ℕ) : ℝ := 4 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 30

theorem slotRadius_eq (I : Run P p S) : slotRadius I.plan.H = 4 * (phasedRadius I : ℝ) + 30 := rfl

theorem slotRadius_ge (I : Run P p S) : 30 ≤ slotRadius I.plan.H := by
  rw [slotRadius_eq]
  have : (0 : ℝ) ≤ (phasedRadius I : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### Membership in the primary slot support -/

theorem primaryKey_eq (o : Fin 2) : primaryKey o = Gauges.worldKey WorldKind.primary o 0 := rfl

theorem envCoord_primary_mem (I : Run P p S) (o : Fin 2) (i : ℤ) {ρ : ℝ} {e : Edge}
    (hslab : |slabCoord I o (Output.edgeMidpoint e) - i| ≤ ρ) :
    World.environmentCoordinate (Gauges.retained I (primaryKey o)) (primaryKey o) e ∈
      slotSupport I o ρ Role.primary i := by
  refine ⟨roleOf_envCoord_primaryKey I o e, ?_⟩
  rw [slab_eq_slabCoord, envCoord_location]
  exact hslab

theorem envCoord_baseline_mem (I : Run P p S) (o : Fin 2) (i : ℤ) {ρ : ℝ} {e : Edge}
    (hslab : |slabCoord I o (Output.edgeMidpoint e) - i| ≤ ρ) :
    World.environmentCoordinate (Gauges.retained I (baselineKey o)) (baselineKey o) e ∈
      slotSupport I o ρ Role.primary i := by
  refine ⟨roleOf_envCoord_baselineKey I o e, ?_⟩
  rw [slab_eq_slabCoord, envCoord_location]
  exact hslab

theorem worldCoords_primary_mem (I : Run P p S) (o : Fin 2) (i : ℤ) {ρ : ℝ} {q : I.Coord}
    (hq : q ∈ worldCoords I (primaryKey o))
    (hslab : |slabCoord I o (Output.primitiveLocation q) - i| ≤ ρ) :
    q ∈ slotSupport I o ρ Role.primary i := by
  refine ⟨?_, by rw [slab_eq_slabCoord]; exact hslab⟩
  rcases hq with ⟨e, rfl⟩ | ⟨r, i', rfl, hr⟩
  · exact roleOf_envCoord_primaryKey I o e
  · exact roleOf_seed_primaryKey I o r hr i'

theorem wallPhase_primary_mem (I : Run P p S) (o : Fin 2) (i j : ℤ) {ρ : ℝ}
    (hj : |(j : ℝ) - i| ≤ ρ) :
    copyPhaseCoord I (Gauges.wallCopy I (primaryKey o) j) ∈ slotSupport I o ρ Role.primary i := by
  refine ⟨roleOf_phase_primaryKey I o _, ?_⟩
  rw [slab_eq_slabCoord]
  change |slabCoord I o (toPlane (Gauges.copyOrigin I
    (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j))) - i| ≤ ρ
  rw [slabCoord_wall_phaseCoord]
  exact hj

/-! ### Walls -/

theorem displacement_congr (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) {ω ω' : I.Ω}
    (h : ω (copyPhaseCoord I r) = ω' (copyPhaseCoord I r)) :
    Gauges.displacement I r ω = Gauges.displacement I r ω' := by
  simp only [Gauges.displacement, phase_congr I r h]

/-- **Walls near the slot agree.** -/
theorem primaryWall_agree (I : Run P p S) (hI : Side I) (o : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 1) {ρ : ℝ} (hρ : 23 ≤ ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) :
    Links.wall I (primaryKey o) j ω = Links.wall I (primaryKey o) j ω' := by
  set r := Gauges.wallCopy I (primaryKey o) j
  have hph : ω (copyPhaseCoord I r) = ω' (copyPhaseCoord I r) :=
    h _ (wallPhase_primary_mem I o i j (hj.trans (by linarith)))
  unfold Links.wall Gauges.road
  rw [phase_congr I r hph]
  set b := Gauges.phase I r ω'
  rw [primaryKey_eq, roadAtPhase_wall_eq I WorldKind.primary o j b]
  set z := wallPhaseOrigin I (Gauges.worldKey WorldKind.primary o 0) j b
  have hz : slabCoord I o (toPlane z) = j := slabCoord_wallPhaseOrigin I hI WorldKind.primary o j b
  apply eq_of_windowShift
  intro T
  refine worldRoad_windowShift I (inputRoad I (Gauges.transverse o)) _ _ _ z
    (by linarith : -(T : ℝ) - 1 < (T : ℝ) + 1) (slotSupport I o ρ Role.primary i) ?_ ?_ ω ω' h
  · intro e he
    have hb := slabCoord_edge_of_tube_transverse I hI o he z
    rw [hz] at hb
    refine envCoord_primary_mem I o i ?_
    have := abs_le.mp hb
    have := abs_le.mp hj
    rw [abs_le]
    constructor <;> linarith
  · intro i' hi'
    have hb := slabCoord_private_of_tube_transverse I o hi' z
    rw [hz] at hb
    refine ⟨roleOf_seed_primaryKey I o _ rfl _, ?_⟩
    rw [slab_eq_slabCoord]
    change |slabCoord I o (I.U.location (I.U.shift z i')) - i| ≤ ρ
    have := abs_le.mp hb
    have := abs_le.mp hj
    rw [abs_le]
    constructor <;> linarith

theorem wallDisplacement_agree (I : Run P p S) (o : Fin 2) (i j : ℤ) (hj : |(j : ℝ) - i| ≤ 1)
    {ρ : ℝ} (hρ : 23 ≤ ρ) {ω ω' : I.Ω} (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) :
    Gauges.displacement I (Gauges.wallCopy I (primaryKey o) j) ω =
      Gauges.displacement I (Gauges.wallCopy I (primaryKey o) j) ω' :=
  displacement_congr I _ (h _ (wallPhase_primary_mem I o i j (hj.trans (by linarith))))

theorem center_agree (I : Run P p S) (hI : Side I) (o : Fin 2) (i j : ℤ) (hj : |(j : ℝ) - i| ≤ 1)
    {ρ : ℝ} (hρ : 23 ≤ ρ) {ω ω' : I.Ω} (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q)
    (y : ℝ) : Links.center I (primaryKey o) j y ω = Links.center I (primaryKey o) j y ω' := by
  simp only [Links.center, primaryWall_agree I hI o i j hj hρ h,
    wallDisplacement_agree I o i j hj hρ h]

theorem wallHeight_agree (I : Run P p S) (o : Fin 2) (i j : ℤ) (hj : |(j : ℝ) - i| ≤ 1)
    {ρ : ℝ} (hρ : 23 ≤ ρ) {ω ω' : I.Ω} (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) :
    Closure.Improvement.wallHeight I (primaryKey o) j ω =
      Closure.Improvement.wallHeight I (primaryKey o) j ω' := by
  simp only [Closure.Improvement.wallHeight, wallDisplacement_agree I o i j hj hρ h]

/-! ### The baseline and the cuts -/

/-- **The primary baseline agrees near the slot up to an index shift.** -/
theorem baseline_windowShift (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) {ρ : ℝ}
    (hρ : 26 ≤ ρ) {ω ω' : I.Ω} (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) :
    ∃ d, WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((i : ℝ) - 2) ((i : ℝ) + 3) d := by
  rw [baselineRoad_eq_inputRoad, baselineRoad_eq_inputRoad]
  have hz := slabCoord_baselineShift I o
  refine worldRoad_windowShift I (inputRoad I o) _ _ _ _ (by linarith) _ ?_ ?_ ω ω' h
  · intro e he
    obtain ⟨t, ht, hbd⟩ := slabCoord_edge_of_tube I hI o he (baselineShift I o)
    refine envCoord_baseline_mem I o i ?_
    have := abs_le.mp hbd
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hz.1, hz.2]
  · intro i' hi'
    obtain ⟨t, ht, hbd⟩ := slabCoord_private_of_tube I o hi' (baselineShift I o)
    refine ⟨roleOf_seed_baselineKey I o _ (seedCopy_baseline_key I o _) _, ?_⟩
    rw [slab_eq_slabCoord]
    change |slabCoord I o (I.U.location (I.U.shift (baselineShift I o) i')) - i| ≤ ρ
    have := abs_le.mp hbd
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hz.1, hz.2]

/-- The first component of a local meeting lies in the occurrence range of a window containing the
road's meeting window. -/
theorem localMeetPair_fst_mem (R W : ParametrizedWalk) {A B a b c e : ℝ} (haA : A ≤ a)
    (hab : a ≤ b) (hbB : b ≤ B) :
    ⌊cutParameter R A⌋ ≤ (localMeetPair R W a b c e).1 ∧
      (localMeetPair R W a b c e).1 ≤ ⌈P1.lastParameter R B⌉ := by
  unfold localMeetPair
  split_ifs with hm
  · obtain ⟨hE, -, -⟩ := P1.canonicalWindowPair_spec a b c e ⟨(R, W), hm⟩
    obtain ⟨h1, h2, -, -, -⟩ := hE
    set k := (P1.canonicalWindowPair a b c e ⟨(R, W), hm⟩).1
    have hk1 : cutParameter R A ≤ k := (P1.cutParameter_le_iff R A _).mpr (haA.trans h1)
    have hk2 : (k : ℝ) ≤ P1.lastParameter R B := (P1.le_lastParameter_iff R B _).mpr (h2.trans hbB)
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  · have h1 : cutParameter R A ≤ cutParameter R ((a + b) / 2) :=
      P1.cutParameter_mono R (by linarith)
    have h2 : cutParameter R ((a + b) / 2) ≤ P1.lastParameter R B :=
      (P1.le_lastParameter_iff R B _).mpr ((P1.clock_cutParameter R _).trans_le (by linarith))
    exact ⟨Int.floor_le_iff.mpr (by linarith [Int.le_ceil (cutParameter R ((a + b) / 2))]),
      Int.ceil_mono h2⟩

theorem cutRadius_nonneg (I : Run P p S) : 0 ≤ Recipes.Primary.cutRadius I := by
  have := s_pos I
  simp only [Recipes.Primary.cutRadius, Recipes.Primary.slope]
  positivity

theorem cutRadius_le_one (I : Run P p S) : Recipes.Primary.cutRadius I ≤ 1 := by
  have := s_lt_quarter I
  simp only [Recipes.Primary.cutRadius, Recipes.Primary.slope]
  linarith

/-- **The local cuts move with the baseline's shift; their wall component is unchanged.** -/
theorem localCutPair_shift (I : Run P p S) (hI : Side I) (o : Fin 2) (i j : ℤ)
    (hj : j = i ∨ j = i + 1) {ρ : ℝ} (hρ : 26 ≤ ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) {d : ℤ}
    (hw : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((i : ℝ) - 2) ((i : ℝ) + 3) d) :
    localCutPair I o j ω' = localCutPair I o j ω + (d, 0) := by
  have hj1 : |(j : ℝ) - i| ≤ 1 := by
    rcases hj with rfl | rfl <;> simp
  have hc0 := cutRadius_nonneg I
  have hc1 := cutRadius_le_one I
  have hji : (i : ℝ) ≤ j ∧ (j : ℝ) ≤ i + 1 := by
    rcases hj with rfl | rfl <;> constructor <;> push_cast <;> linarith
  simp only [localCutPair, localWallMeeting]
  rw [← primaryWall_agree I hI o i j hj1 (by linarith) h, ← wallHeight_agree I o i j hj1 (by linarith) h]
  exact hw.localMeetPair_eq (by linarith) (by linarith) (by linarith)

/-- **The cut evaluation point is unchanged** (`localCutPoint`): the meeting event moves
with the baseline's shift, the wall and its height agree, and the wall component of the cut is
unchanged. -/
theorem localCutPoint_shift (I : Run P p S) (hI : Side I) (o : Fin 2) (i j : ℤ)
    (hj : j = i ∨ j = i + 1) {ρ : ℝ} (hρ : 26 ≤ ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) {d : ℤ}
    (hw : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((i : ℝ) - 2) ((i : ℝ) + 3) d) :
    localCutPoint I o j ω' = localCutPoint I o j ω := by
  have hj1 : |(j : ℝ) - i| ≤ 1 := by
    rcases hj with rfl | rfl <;> simp
  have hc0 := cutRadius_nonneg I
  have hc1 := cutRadius_le_one I
  have hji : (i : ℝ) ≤ j ∧ (j : ℝ) ≤ i + 1 := by
    rcases hj with rfl | rfl <;> constructor <;> push_cast <;> linarith
  have hW := primaryWall_agree I hI o i j hj1 (by linarith) h
  have hH := wallHeight_agree I o i j hj1 (by linarith) h
  have hC := localCutPair_shift I hI o i j hj hρ h hw
  have hlev : cutWallLevel I o j ω' = cutWallLevel I o j ω := by
    simp only [cutWallLevel]
    rw [hH]
  have hmeet : CutMeets I o j ω' ↔ CutMeets I o j ω := by
    simp only [CutMeets, hlev]
    rw [← hW]
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨a - d, b, (hw.windowMeeting_iff (by linarith) (by linarith) (a - d) b).mp
        (by rwa [sub_add_cancel])⟩
    · rintro ⟨a, b, hab⟩
      exact ⟨a + d, b, (hw.windowMeeting_iff (by linarith) (by linarith) a b).mpr hab⟩
  by_cases hm : CutMeets I o j ω
  · rw [localCutPoint_of_meets (hmeet.mpr hm), localCutPoint_of_meets hm, hC]
    simp only [Prod.snd_add, add_zero]
  · have hm' : ¬ CutMeets I o j ω' := fun h' => hm (hmeet.mp h')
    unfold localCutPoint
    rw [ite_eq_right hm, ite_eq_right hm', hlev, hW]

theorem localCutPair_fst_mem (I : Run P p S) (o : Fin 2) (i j : ℤ) (hj : j = i ∨ j = i + 1)
    (ω : I.Ω) :
    ⌊cutParameter (baselineRoad I o ω) ((i : ℝ) - 2)⌋ ≤ (localCutPair I o j ω).1 ∧
      (localCutPair I o j ω).1 ≤ ⌈P1.lastParameter (baselineRoad I o ω) ((i : ℝ) + 3)⌉ := by
  have hc0 := cutRadius_nonneg I
  have hc1 := cutRadius_le_one I
  have hji : (i : ℝ) ≤ j ∧ (j : ℝ) ≤ i + 1 := by
    rcases hj with rfl | rfl <;> constructor <;> push_cast <;> linarith
  exact localMeetPair_fst_mem _ _ (by linarith) (by linarith) (by linarith)

/-! ### Masked environments -/

theorem maskedEnvironment_primary_eq (I : Run P p S) (o : Fin 2) (i : ℤ) {ρ : ℝ} (T : Set Edge)
    (hT : ∀ e ∈ T, |slabCoord I o (Output.edgeMidpoint e) - i| ≤ ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o ρ Role.primary i, ω q = ω' q) :
    maskedEnvironment I (primaryKey o) T ω = maskedEnvironment I (primaryKey o) T ω' := by
  funext e
  unfold maskedEnvironment
  split_ifs with he
  · exact h _ (envCoord_primary_mem I o i (hT e he))
  · rfl

theorem columnCoordinate_primaryKey (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Links.columnCoordinate I (primaryKey o) j = j := Links.columnCoordinate_worldKey_zero I _ o j

theorem slotBox_slab (I : Run P p S) (o : Fin 2) (i : ℤ) {e : Edge}
    (he : e ∈ slotBox I (primaryKey o) i) : |slabCoord I o (Output.edgeMidpoint e) - i| ≤ 4 := by
  simp only [slotBox, columnCoordinate_primaryKey, wallSpacing] at he
  exact slabCoord_of_coordBox I WorldKind.primary o i le_rfl he

theorem cutBox_slab (I : Run P p S) (o : Fin 2) (j : ℤ) {e : Edge}
    (he : e ∈ cutBox I (primaryKey o) j) : |slabCoord I o (Output.edgeMidpoint e) - j| ≤ 4 := by
  simp only [cutBox, columnCoordinate_primaryKey, wallSpacing] at he
  have hd := geometry_d_pos I
  exact slabCoord_of_coordBox I WorldKind.primary o j (by nlinarith) he

theorem linkBox_slab (I : Run P p S) (o : Fin 2) (j : ℤ) (row : ℝ) {e : Edge}
    (he : e ∈ linkBox I (primaryKey o) j row) : |slabCoord I o (Output.edgeMidpoint e) - j| ≤ 4 := by
  simp only [linkBox, columnCoordinate_primaryKey, wallSpacing] at he
  exact slabCoord_of_coordBox I WorldKind.primary o j le_rfl he

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The marked gauges of the walls near the slot agree.** -/
theorem markedGauge_agree (I : Run P p S) (hI : Side I) (o : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 1) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o (slotRadius I.plan.H) Role.primary i, ω q = ω' q) :
    phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j ω =
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j ω' := by
  have hR0 : (0 : ℝ) ≤ (phasedRadius I : ℝ) := Nat.cast_nonneg _
  have hρ := slotRadius_eq I
  funext K
  refine phasedGauge_world_congr hPF hp hMoment hμ I _ rfl
    (h _ (wallPhase_primary_mem I o i j (hj.trans (by rw [hρ]; linarith)))) ?_ ?_
  · rintro q hq ⟨a, ha⟩
    refine h q (worldCoords_primary_mem I o i hq ?_)
    have h1 := slabCoord_of_zeroCell I WorldKind.primary o a q ha
    have hreg := phasedRegistration_wall_fst I hI WorldKind.primary o j K a ω
    rw [← primaryKey_eq] at hreg
    rw [hreg] at h1
    have := abs_le.mp h1
    have := abs_le.mp hj
    rw [abs_le, hρ]
    constructor <;> linarith
  · intro a
    refine h _ (wallPhase_primary_mem I o i _ ?_)
    change |((((phasedRegistration I a (Gauges.worldKey WorldKind.primary o 0,
        Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j, K, 0) ω) +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
        Gauges.absoluteStartColumn I (Gauges.worldKey WorldKind.primary o 0) : ℤ) : ℝ) - i| ≤ _
    rw [Prod.fst_add, phasedRegistration_wall_fst I hI WorldKind.primary o j K a ω,
      Gauges.absoluteStartColumn_worldKey_zero, add_zero]
    push_cast
    have := abs_le.mp hj
    rw [abs_le, hρ]
    constructor <;> linarith

/-- **Exact locality of the localized primary minimum.** -/
theorem localPrimaryMinimum_agree (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω ω' : I.Ω)
    (h : ∀ q ∈ slotSupport I o (slotRadius I.plan.H) Role.primary i, ω q = ω' q) :
    localPrimaryMinimum hPF hp hMoment hμ I o i ω =
      localPrimaryMinimum hPF hp hMoment hμ I o i ω' := by
  have hρ := slotRadius_ge I
  have hρR := slotRadius_eq I
  have hR0 : (0 : ℝ) ≤ (phasedRadius I : ℝ) := Nat.cast_nonneg _
  have h0 : |(i : ℝ) - i| ≤ 1 := by simp
  have h1 : |((i + 1 : ℤ) : ℝ) - i| ≤ 1 := by push_cast; simp
  obtain ⟨d, hw⟩ := baseline_windowShift I hI o i (by linarith) h
  have hW0 := primaryWall_agree I hI o i i h0 (by linarith) h
  have hW1 := primaryWall_agree I hI o i (i + 1) h1 (by linarith) h
  have hG0 := markedGauge_agree hPF hp hMoment hμ I hI o i i h0 h
  have hG1 := markedGauge_agree hPF hp hMoment hμ I hI o i (i + 1) h1 h
  have hC0 := localCutPair_shift I hI o i i (Or.inl rfl) (by linarith) h hw
  have hC1 := localCutPair_shift I hI o i (i + 1) (Or.inr rfl) (by linarith) h hw
  have hP0 := localCutPoint_shift I hI o i i (Or.inl rfl) (by linarith) h hw
  have hP1 := localCutPoint_shift I hI o i (i + 1) (Or.inr rfl) (by linarith) h hw
  have hEslot := maskedEnvironment_primary_eq I o i (slotBox I (primaryKey o) i)
    (fun e he => (slotBox_slab I o i he).trans (by linarith)) h
  have hEcut0 := maskedEnvironment_primary_eq I o i (cutBox I (primaryKey o) i)
    (fun e he => (cutBox_slab I o i he).trans (by linarith)) h
  have hEcut1 := maskedEnvironment_primary_eq I o i (cutBox I (primaryKey o) (i + 1))
    (fun e he => by
      have := abs_le.mp (cutBox_slab I o (i + 1) he)
      rw [abs_le]; push_cast at this; constructor <;> linarith) h
  -- the baseline
  have hB : localBaseline hPF hp hMoment hμ I o i ω = localBaseline hPF hp hMoment hμ I o i ω' := by
    simp only [localBaseline, localBaselineCost, localCutGauge, localInterpolatedGauge]
    rw [hC0, hC1, hP0, hP1, ← hEslot, ← hEcut0, ← hEcut1, ← hW0, ← hW1, ← hG0, ← hG1]
    simp only [Prod.fst_add]
    have m0 := localCutPair_fst_mem I o i i (Or.inl rfl) ω
    have m1 := localCutPair_fst_mem I o i (i + 1) (Or.inr rfl) ω
    rw [hw.rawOccurrenceCost_int I.f.h _ m0.1 m0.2 m1.1 m1.2]
  -- the residual arms
  have hE : localError hPF hp hMoment hμ I o i ω = localError hPF hp hMoment hμ I o i ω' := by
    simp only [localError, localResidualArms, primaryWall, primaryCenter]
    rw [hP0, hP1, ← hEslot, ← hW0, ← hW1, ← hG0, ← hG1,
      center_agree I hI o i i h0 (by linarith) h, center_agree I hI o i (i + 1) h1 (by linarith) h]
  -- the slot link
  have hX : localX hPF hp hMoment hμ I (Links.primaryLink I o) i ω =
      localX hPF hp hMoment hμ I (Links.primaryLink I o) i ω' := by
    simp only [localX, Recipes.Integrator.templateOrientation_primaryLink I hI.two_links o]
    rw [← primaryKey_eq]
    congr 1
    refine localInfimum_congr hPF hp hMoment hμ I (primaryKey o) i _ hW0 hW1
      (center_agree I hI o i i h0 (by linarith) h _)
      (center_agree I hI o i (i + 1) h1 (by linarith) h _)
      (maskedEnvironment_primary_eq I o i _ (fun e he => (linkBox_slab I o i _ he).trans
        (by linarith)) h) hG0 hG1
  simp only [localPrimaryMinimum, hB, hE, hX]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
