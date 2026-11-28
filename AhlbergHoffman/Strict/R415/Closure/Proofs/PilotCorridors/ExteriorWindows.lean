/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.CorridorGrid
public import AhlbergHoffman.Strict.R415.Closure.Defs.SourceDesign
import Mathlib.Tactic

/-! # The exterior attachments lie outside the test windows

The exterior occurrence of a test road is the floor (entry) or ceiling (exit) of the cut parameter
at the clock `u` where the road's nominal line reaches the level
`slab ∓ (margin + 100(8H+21))(|a|+|b|)` (`a = h(A)`, `b = h(B)`). The clock at the floor of a cut
is at most `u`, and at the ceiling at least `u` (`clock_floor_cutParameter_le`,
`le_clock_ceil_cutParameter`). The road's displacement enters both `u` and the center level, and
only its transverse coordinate survives: a comparison road's equals its index, and a wall's
longitudinal coordinate equals its index at every phase (`meshPoint_comparison`,
`meshPoint_wall`). For the source types the slab contains the entry and exit centers up to `10`,
and `a, b > 0` (`h_outputDirection_pos`: both road directions lie in the face cone), so the
margin `≥ 2100 (a + b)` puts `u` far beyond the `±2` windows. No sample property is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors

open Integrator Recipes Recipes.Access Deterministic.Slots Closure.Proofs.PilotPrimary

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The face form on the road directions -/

theorem h_directionA_pos {f : FlatFace μ} (g : RoadGeometry f) : 0 < f.h (Roads.directionA g) := by
  rw [← Roads.norm_directionA]
  exact lt_of_le_of_ne (apply_nonneg μ.1 _) fun h => Roads.directionA_ne_zero g (μ.2 _ h.symm)

theorem h_directionB_pos {f : FlatFace μ} (g : RoadGeometry f) : 0 < f.h (Roads.directionB g) := by
  rw [← Roads.norm_directionB]
  exact lt_of_le_of_ne (apply_nonneg μ.1 _) fun h => Roads.directionB_ne_zero g (μ.2 _ h.symm)

theorem h_outputDirection_pos {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) :
    0 < f.h (Recipes.Output.outputDirection g o) := by
  fin_cases o
  · exact h_directionA_pos g
  · exact h_directionB_pos g

/-! ### Clocks at the floor and ceiling of a cut -/

theorem clock_floor_cutParameter_le (R : ParametrizedWalk) (t : ℝ) :
    R.1.2 (⌊cutParameter R t⌋ : ℝ) ≤ t :=
  (P1.clock_monotone R (Int.floor_le _)).trans_eq (P1.clock_cutParameter R t)

theorem le_clock_ceil_cutParameter (R : ParametrizedWalk) (t : ℝ) :
    t ≤ R.1.2 (⌈cutParameter R t⌉ : ℝ) :=
  (P1.clock_cutParameter R t).symm.trans_le (P1.clock_monotone R (Int.le_ceil _))

/-! ### Mesh coordinates of the displacements -/

theorem abFrame_directionA_geometry_self (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (Roads.directionA (Recipes.Primary.geometry I o)) o = 1 := by
  fin_cases o
  · show abFrame I.plan.g (Roads.directionA (Recipes.Primary.geometry I 0)) 0 = 1
    simp only [Recipes.Primary.geometry, ↓reduceIte, abFrame_directionA]
    simp
  · show abFrame I.plan.g (Roads.directionA (Recipes.Primary.geometry I 1)) 1 = 1
    simp only [Recipes.Primary.geometry, one_ne_zero, ↓reduceIte,
      Recipes.Primary.directionA_swapGeometry, abFrame_directionB]
    simp

theorem phase_comparison (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hl : l.family = 0)
    (ω : I.Ω) : Gauges.phase I (RealizedAccess.copy I o l) ω = ⟨0, I.plan.phaseSize.pos⟩ := by
  obtain ⟨fam, k⟩ := l
  simp only at hl
  subst hl
  have h : (RealizedAccess.copy I o ⟨0, k⟩).1.2.2 ≠ RoadKind.wall := by
    change RoadKind.comparison ≠ RoadKind.wall
    decide
  unfold Gauges.phase
  simp only [h, ↓reduceIte]

/-- The transverse mesh coordinate of a comparison road's displacement is its index. -/
theorem meshPoint_comparison (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hl : l.family = 0)
    (ω : I.Ω) :
    (Gauges.meshPoint I (RealizedAccess.world o)
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))).2 = l.index := by
  have hd : Gauges.displacement I (RealizedAccess.copy I o l) ω = l.index • I.periods o.rev := by
    unfold Gauges.displacement
    rw [phase_comparison I o l hl, PilotPrimary.offsetVector_zero, add_zero]
    obtain ⟨fam, k⟩ := l
    simp only at hl
    subst hl
    exact nominalOrigin_comparison I o k
  rw [hd, meshPoint_world]
  change abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (l.index • I.periods o.rev))
    (Gauges.transverse o) = _
  rw [toPlane_comparisonOrigin, map_smul, Pi.smul_apply, abFrame_directionB_geometry_transverse,
    smul_eq_mul, mul_one]

/-- The scaled position of wall `j` at phase `a`: `j A + (a/m) B`. -/
theorem wallDisplacement_frame (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o)
    (j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) :
    (1 / (I.n : ℝ)) • toPlane (Gauges.nominalOrigin I
        (Gauges.wallCopy I (RealizedAccess.world o) j) +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
        (Gauges.wallCopy I (RealizedAccess.world o) j))) a) =
      (j : ℝ) • Roads.directionA (Recipes.Primary.geometry I o) +
        (((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
          Roads.directionB (Recipes.Primary.geometry I o) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  rw [worldWallDisplacement_eq I o j h, R418.toPlane_add, R418.toPlane_zsmul, R418.toPlane_zsmul]
  change (1 / (I.n : ℝ)) • ((j : ℝ) • toPlane (Recipes.Primary.improvedPeriod I o) +
    (((a : ℕ) : ℤ) : ℝ) • toPlane (Recipes.Primary.phaseStep I o)) = _
  rw [Recipes.Primary.toPlane_improvedPeriod, Recipes.Primary.toPlane_phaseStep I o h]
  push_cast
  match_scalars
  · field_simp
  · field_simp

/-- The longitudinal mesh coordinate of a wall's displacement is its index, at every phase. -/
theorem meshPoint_wall (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o)
    (l : RoadLabel) (hl : l.family = 1) (ω : I.Ω) :
    (Gauges.meshPoint I (RealizedAccess.world o)
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))).1 = l.index := by
  obtain ⟨fam, j⟩ := l
  simp only at hl
  subst hl
  rw [meshPoint_world]
  change abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (Gauges.nominalOrigin I
      (Gauges.wallCopy I (RealizedAccess.world o) j) +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
      (Gauges.wallCopy I (RealizedAccess.world o) j)))
      (Gauges.phase I (Gauges.wallCopy I (RealizedAccess.world o) j) ω))) o = _
  rw [wallDisplacement_frame I o h j, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, abFrame_directionA_geometry_self, abFrame_directionB_geometry_self, smul_zero,
    add_zero, smul_eq_mul, mul_one]

/-! ### The exterior clock -/

/-- The clock at which the nominal line of road `l` reaches the exterior level
`base + z·(a,b) + sign (margin + 100(8H+21))(|a|+|b|)`; the body of `RealizedAccess.exterior`. -/
def exteriorClock (D : AccessDesign) (I : Run P p S) (o : Fin 2) (l : RoadLabel) (base sign : ℝ)
    (z : Site) (ω : I.Ω) : ℝ :=
  let x := Gauges.meshPoint I (RealizedAccess.world o)
    (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))
  let a := I.f.h (Recipes.Output.outputDirection I.plan.g o)
  let b := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
  let level := base + (siteVec z).1*a + (siteVec z).2*b +
    sign*(D.margin + 100*(8*I.plan.H+21))*(|a|+|b|)
  if l.family = 0 then (level-x.2*b)/a-x.1 else (level-x.1*a)/b-x.2

theorem exterior_false_eq (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (ω : I.Ω) :
    RealizedAccess.exterior D I o ty z false ω =
      ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) ω)
        (exteriorClock D I o (shiftLabel ty.incoming z) (ty.slabLow : ℝ) (-1) z ω)⌋ := rfl

theorem exterior_true_eq (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (z : Site) (ω : I.Ω) :
    RealizedAccess.exterior D I o ty z true ω =
      ⌈cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) ω)
        (exteriorClock D I o (shiftLabel ty.outgoing z) (ty.slabHigh : ℝ) 1 z ω)⌉ := rfl

theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The exterior clock lies below the window around the center level, once the level is below
the center's level by more than the window, measured along the road. -/
theorem exteriorClock_lt_centerLevel (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (l : RoadLabel) (c : ℤ × ℤ) (base sign w : ℝ)
    (z : Site) (ω : I.Ω) (a b : ℝ) (ha : I.f.h (Recipes.Output.outputDirection I.plan.g o) = a)
    (hb : I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = b)
    (h0 : l.family = 0 → base + (siteVec z).1 * a + (siteVec z).2 * b +
        sign * (D.margin + 100 * (8 * I.plan.H + 21)) * (|a| + |b|) - (l.index : ℝ) * b <
      ((c.1 : ℝ) + 1 / 2 - w) * a)
    (h1 : l.family = 1 → base + (siteVec z).1 * a + (siteVec z).2 * b +
        sign * (D.margin + 100 * (8 * I.plan.H + 21)) * (|a| + |b|) - (l.index : ℝ) * a <
      ((c.2 : ℝ) + 1 / 2 - w) * b) :
    exteriorClock D I o l base sign z ω < RealizedAccess.centerLevel I o l c ω - w := by
  subst ha hb
  have ha := h_outputDirection_pos I.plan.g o
  have hb := h_outputDirection_pos I.plan.g (Gauges.transverse o)
  rcases fin_two_cases l.family with hf | hf
  · have hx := meshPoint_comparison I o l hf ω
    have hq := (div_lt_iff₀ ha).mpr (h0 hf)
    simp only [exteriorClock, RealizedAccess.centerLevel, hf, ↓reduceIte, hx]
    linarith
  · have hx := meshPoint_wall I o h l hf ω
    have hq := (div_lt_iff₀ hb).mpr (h1 hf)
    simp only [exteriorClock, RealizedAccess.centerLevel, hf, one_ne_zero, ↓reduceIte, hx]
    linarith

/-- The exterior clock lies above the window around the center level, once the level is above
the center's level by more than the window, measured along the road. -/
theorem centerLevel_lt_exteriorClock (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) (l : RoadLabel) (c : ℤ × ℤ) (base sign w : ℝ)
    (z : Site) (ω : I.Ω) (a b : ℝ) (ha : I.f.h (Recipes.Output.outputDirection I.plan.g o) = a)
    (hb : I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = b)
    (h0 : l.family = 0 → ((c.1 : ℝ) + 1 / 2 + w) * a <
      base + (siteVec z).1 * a + (siteVec z).2 * b +
        sign * (D.margin + 100 * (8 * I.plan.H + 21)) * (|a| + |b|) - (l.index : ℝ) * b)
    (h1 : l.family = 1 → ((c.2 : ℝ) + 1 / 2 + w) * b <
      base + (siteVec z).1 * a + (siteVec z).2 * b +
        sign * (D.margin + 100 * (8 * I.plan.H + 21)) * (|a| + |b|) - (l.index : ℝ) * a) :
    RealizedAccess.centerLevel I o l c ω + w < exteriorClock D I o l base sign z ω := by
  subst ha hb
  have ha := h_outputDirection_pos I.plan.g o
  have hb := h_outputDirection_pos I.plan.g (Gauges.transverse o)
  rcases fin_two_cases l.family with hf | hf
  · have hx := meshPoint_comparison I o l hf ω
    have hq := (lt_div_iff₀ ha).mpr (h0 hf)
    simp only [exteriorClock, RealizedAccess.centerLevel, hf, ↓reduceIte, hx]
    linarith
  · have hx := meshPoint_wall I o h l hf ω
    have hq := (lt_div_iff₀ hb).mpr (h1 hf)
    simp only [exteriorClock, RealizedAccess.centerLevel, hf, one_ne_zero, ↓reduceIte, hx]
    linarith

/-! ### The source types -/

/-- **The exterior windows** of a source type, at every sample. -/
theorem exterior_windows_of (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Q : ℕ)
    (i : Closure.TestIndex Q) (z : Site) (ω : I.Ω) :
    (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z) ω).1.2
        (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z false ω) <
      RealizedAccess.centerLevel I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z)
          ((Closure.sourceType I.plan.g o Q i).inCell + siteVec z) ω -
        ((Closure.sourceType I.plan.g o Q i).window : ℝ) ∧
    RealizedAccess.centerLevel I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z)
          ((Closure.sourceType I.plan.g o Q i).outCell + siteVec z) ω +
        ((Closure.sourceType I.plan.g o Q i).window : ℝ) <
      (RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z) ω).1.2
        (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z true ω) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hlow : ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) ≤
      (Closure.testInt Q (i.1 0) : ℝ) * I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        (Closure.testInt Q (i.1 1) : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) - 10 := by
    change ((((⌊(Closure.testInt Q (i.1 0) : ℝ) *
        I.f.h (Recipes.Output.outputDirection I.plan.g o) + (Closure.testInt Q (i.1 1) : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))⌋ : ℤ) : ℚ) -
      10 : ℚ) : ℝ) ≤ _
    push_cast
    linarith [Int.floor_le ((Closure.testInt Q (i.1 0) : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g o) + (Closure.testInt Q (i.1 1) : ℝ) *
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)))]
  have hhigh : (Closure.testInt Q (i.1 2) : ℝ) * I.f.h (Recipes.Output.outputDirection I.plan.g o) +
      (Closure.testInt Q (i.1 3) : ℝ) *
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) + 10 ≤
      ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) := by
    change _ ≤ ((((⌈(Closure.testInt Q (i.1 2) : ℝ) *
        I.f.h (Recipes.Output.outputDirection I.plan.g o) + (Closure.testInt Q (i.1 3) : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))⌉ : ℤ) : ℚ) +
      10 : ℚ) : ℝ)
    push_cast
    linarith [Int.le_ceil ((Closure.testInt Q (i.1 2) : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g o) + (Closure.testInt Q (i.1 3) : ℝ) *
        I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)))]
  obtain ⟨a, ha_def⟩ : ∃ a, I.f.h (Recipes.Output.outputDirection I.plan.g o) = a := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ :
      ∃ b, I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = b := ⟨_, rfl⟩
  rw [ha_def, hb_def] at hlow hhigh
  have ha : 0 < a := ha_def ▸ h_outputDirection_pos I.plan.g o
  have hb : 0 < b := hb_def ▸ h_outputDirection_pos I.plan.g (Gauges.transverse o)
  have hab : |a| = a := abs_of_pos ha
  have hbb : |b| = b := abs_of_pos hb
  have hDa : 0 ≤ (D.margin : ℝ) * a := by positivity
  have hDb : 0 ≤ (D.margin : ℝ) * b := by positivity
  have hHa : 0 ≤ (I.plan.H : ℝ) * a := by positivity
  have hHb : 0 ≤ (I.plan.H : ℝ) * b := by positivity
  have he2 : 0 ≤ ((i.2 2 : ℕ) : ℝ) * b ∧ 0 ≤ ((i.2 2 : ℕ) : ℝ) * a :=
    ⟨by positivity, by positivity⟩
  have he3 : ((i.2 3 : ℕ) : ℝ) * b ≤ b ∧ ((i.2 3 : ℕ) : ℝ) * a ≤ a := by
    have : ((i.2 3 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (i.2 3).isLt
    exact ⟨by nlinarith, by nlinarith⟩
  have hw : (((Closure.sourceType I.plan.g o Q i).window : ℕ) : ℝ) = 2 := by
    change ((2 : ℕ) : ℝ) = 2
    norm_num
  have hz1 : (((Closure.sourceType I.plan.g o Q i).inCell + siteVec z).1 : ℝ) =
      (Closure.testInt Q (i.1 0) : ℝ) + (siteVec z).1 := by
    simp only [Closure.sourceType, Prod.fst_add, Int.cast_add]
  have hz2 : (((Closure.sourceType I.plan.g o Q i).inCell + siteVec z).2 : ℝ) =
      (Closure.testInt Q (i.1 1) : ℝ) + (siteVec z).2 := by
    simp only [Closure.sourceType, Prod.snd_add, Int.cast_add]
  have hz3 : (((Closure.sourceType I.plan.g o Q i).outCell + siteVec z).1 : ℝ) =
      (Closure.testInt Q (i.1 2) : ℝ) + (siteVec z).1 := by
    simp only [Closure.sourceType, Prod.fst_add, Int.cast_add]
  have hz4 : (((Closure.sourceType I.plan.g o Q i).outCell + siteVec z).2 : ℝ) =
      (Closure.testInt Q (i.1 3) : ℝ) + (siteVec z).2 := by
    simp only [Closure.sourceType, Prod.snd_add, Int.cast_add]
  refine ⟨?_, ?_⟩
  · rw [exterior_false_eq]
    refine (clock_floor_cutParameter_le _ _).trans_lt ?_
    refine exteriorClock_lt_centerLevel D I o h _ _ _ _ _ z ω a b ha_def hb_def
      (fun hf => ?_) (fun hf => ?_)
    · have hf' : i.2 0 = 0 := hf
      have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z).index : ℤ) : ℝ) =
          (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).2 := by
        simp only [shiftLabel, Closure.sourceType, hf', ↓reduceIte, Int.cast_add, Int.cast_natCast]
      rw [hidx, hz1, hw, hab, hbb]
      linarith
    · have hf' : i.2 0 = 1 := hf
      have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z).index : ℤ) : ℝ) =
          (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).1 := by
        simp only [shiftLabel, Closure.sourceType, hf', one_ne_zero, ↓reduceIte, Int.cast_add,
          Int.cast_natCast]
      rw [hidx, hz2, hw, hab, hbb]
      linarith
  · rw [exterior_true_eq]
    refine lt_of_lt_of_le ?_ (le_clock_ceil_cutParameter _ _)
    refine centerLevel_lt_exteriorClock D I o h _ _ _ _ _ z ω a b ha_def hb_def
      (fun hf => ?_) (fun hf => ?_)
    · have hf' : i.2 1 = 0 := hf
      have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z).index : ℤ) : ℝ) =
          (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).2 := by
        simp only [shiftLabel, Closure.sourceType, hf', ↓reduceIte, Int.cast_add, Int.cast_natCast]
      rw [hidx, hz3, hw, hab, hbb]
      linarith
    · have hf' : i.2 1 = 1 := hf
      have hidx : (((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z).index : ℤ) : ℝ) =
          (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).1 := by
        simp only [shiftLabel, Closure.sourceType, hf', one_ne_zero, ↓reduceIte, Int.cast_add,
          Int.cast_natCast]
      rw [hidx, hz4, hw, hab, hbb]
      linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors
