/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourMain
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.ExteriorParts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.ClockExterior
import Mathlib.Tactic

/-! # Positions of the h-face exterior vertices

The exterior vertex of a test road (`RealizedAccess.exterior`) is the floor (entry)
or ceiling (exit) of the cut parameter at the clock where the road's nominal line reaches the
h-level `slab ∓ K(a+b)` relative to the site, `K = margin + 100(8H+21)`, `a = h(A)`, `b = h(B)`.
On the tracking event the vertex is within `1/30` of that point of the nominal line, so
* its h-level relative to the site is within `(a+b)/2000` of `slab ∓ K(a+b)` on the outer side;
* for a source type, whose slab is within `11` of the attachment cell's level and whose road passes
  through that cell, its cell coordinates are within `Q + (K+12)(1+ρ) + 2` of the site, with
  `ρ = max(a/b, b/a, 1/a, 1/b)`: the transverse level terms cancel.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The h-value of the template's longitudinal direction. -/
def aH (I : Run P p S) (o : Fin 2) : ℝ := I.f.h (Recipes.Output.outputDirection I.plan.g o)

/-- The h-value of the template's transverse direction. -/
def bH (I : Run P p S) (o : Fin 2) : ℝ :=
  I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))

/-- The geometry ratio `ρ = max(a/b, b/a, 1/a, 1/b)` of `exteriorGeometryFactor`. -/
def rhoH (I : Run P p S) (o : Fin 2) : ℝ :=
  max (max (aH I o / bH I o) (bH I o / aH I o)) (max (1 / aH I o) (1 / bH I o))

theorem aH_pos (I : Run P p S) (o : Fin 2) : 0 < aH I o := h_outputDirection_pos I.plan.g o

theorem bH_pos (I : Run P p S) (o : Fin 2) : 0 < bH I o :=
  h_outputDirection_pos I.plan.g (Gauges.transverse o)

theorem rhoH_bounds (I : Run P p S) (o : Fin 2) :
    1 ≤ rhoH I o * aH I o ∧ 1 ≤ rhoH I o * bH I o ∧ bH I o ≤ rhoH I o * aH I o ∧
      aH I o ≤ rhoH I o * bH I o := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  have h1 : aH I o / bH I o ≤ rhoH I o := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : bH I o / aH I o ≤ rhoH I o := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : 1 / aH I o ≤ rhoH I o := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 1 / bH I o ≤ rhoH I o := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ ha] at h3; exact h3
  · rw [div_le_iff₀ hb] at h4; exact h4
  · rw [div_le_iff₀ ha] at h2; exact h2
  · rw [div_le_iff₀ hb] at h1; exact h1

theorem one_le_rhoH (I : Run P p S) (o : Fin 2) : 1 ≤ rhoH I o := by
  have ha := aH_pos I o
  have hb := bH_pos I o
  rcases le_total (aH I o) (bH I o) with h | h
  · have h2 : bH I o / aH I o ≤ rhoH I o := (le_max_right _ _).trans (le_max_left _ _)
    exact le_trans (by rw [le_div_iff₀ ha]; linarith) h2
  · have h1 : aH I o / bH I o ≤ rhoH I o := (le_max_left _ _).trans (le_max_left _ _)
    exact le_trans (by rw [le_div_iff₀ hb]; linarith) h1

theorem rhoH_le_factor (I : Run P p S) (o : Fin 2) :
    rhoH I o ≤ 2 * (Closure.exteriorGeometryFactor I.plan.g o : ℝ) := by
  have h1 : rhoH I o / 2 ≤ (⌈rhoH I o / 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈rhoH I o / 2⌉₊ : ℝ) ≤ (Closure.exteriorGeometryFactor I.plan.g o : ℝ) := by
    exact_mod_cast (le_max_right 1 ⌈rhoH I o / 2⌉₊ : _)
  linarith

/-! ### Abstract real positions -/

theorem le_of_mul_le_mul_pos {p x y : ℝ} (hp : 0 < p) (h : p * x ≤ p * y) : x ≤ y :=
  le_of_mul_le_mul_left h hp

/-- The entry vertex in real coordinates relative to the site: `α` along the road (h-value `p`),
`τ` across it (h-value `q`). -/
theorem entry_real {p q ρ K Q cα cτ δ s slab α τ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hρp : 1 ≤ ρ * p) (hρq : q ≤ ρ * p) (hK : 0 ≤ K)
    (hcα : |cα| ≤ Q) (hcτ : |cτ| ≤ Q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hslab1 : cα * p + cτ * q - 11 ≤ slab) (hslab2 : slab ≤ cα * p + cτ * q - 10)
    (hs : p * s = slab - K * (p + q) - (cτ + δ) * q)
    (hτ : |τ - (cτ + δ)| ≤ 1 / 2000)
    (hα1 : s - 1 / 30 ≤ α) (hα2 : α ≤ s + 1 / 2000) :
    p * α + q * τ ≤ slab - K * (p + q) + (p + q) / 2000 ∧
      |α| ≤ Q + (K + 12) * (1 + ρ) + 2 ∧ |τ| ≤ Q + (K + 12) * (1 + ρ) + 2 := by
  rw [abs_le] at hcα hcτ hτ
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    push Not at h
    nlinarith
  have hpα : p * α ≤ p * (s + 1 / 2000) := mul_le_mul_of_nonneg_left hα2 hp.le
  have hqτ : q * τ ≤ q * (cτ + δ + 1 / 2000) := mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hδq : 0 ≤ δ * q := mul_nonneg hδ0 hq.le
  have hδq' : δ * q ≤ q := by nlinarith
  have hKpq : 0 ≤ K * (p + q) := mul_nonneg hK (by linarith)
  have hKq : K * q ≤ K * (ρ * p) := mul_le_mul_of_nonneg_left hρq hK
  have hs_up : s ≤ Q := by
    apply le_of_mul_le_mul_pos hp
    nlinarith
  have hs_lo : -Q - (K + 12) * (1 + ρ) ≤ s := by
    apply le_of_mul_le_mul_pos hp
    nlinarith
  have hK12 : 0 ≤ (K + 12) * (1 + ρ) := by positivity
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- The exit vertex in real coordinates relative to the site. -/
theorem exit_real {p q ρ K Q cα cτ δ s slab α τ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hρp : 1 ≤ ρ * p) (hρq : q ≤ ρ * p) (hK : 0 ≤ K)
    (hcα : |cα| ≤ Q) (hcτ : |cτ| ≤ Q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hslab1 : cα * p + cτ * q + 10 ≤ slab) (hslab2 : slab ≤ cα * p + cτ * q + 11)
    (hs : p * s = slab + K * (p + q) - (cτ + δ) * q)
    (hτ : |τ - (cτ + δ)| ≤ 1 / 2000)
    (hα1 : s - 1 / 2000 ≤ α) (hα2 : α ≤ s + 1 / 30) :
    slab + K * (p + q) - (p + q) / 2000 ≤ p * α + q * τ ∧
      |α| ≤ Q + (K + 12) * (1 + ρ) + 2 ∧ |τ| ≤ Q + (K + 12) * (1 + ρ) + 2 := by
  rw [abs_le] at hcα hcτ hτ
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    push Not at h
    nlinarith
  have hpα : p * (s - 1 / 2000) ≤ p * α := mul_le_mul_of_nonneg_left hα1 hp.le
  have hqτ : q * (cτ + δ - 1 / 2000) ≤ q * τ := mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hδq : 0 ≤ δ * q := mul_nonneg hδ0 hq.le
  have hδq' : δ * q ≤ q := by nlinarith
  have hKpq : 0 ≤ K * (p + q) := mul_nonneg hK (by linarith)
  have hKq : K * q ≤ K * (ρ * p) := mul_le_mul_of_nonneg_left hρq hK
  have hs_lo : -Q - ρ ≤ s := by
    apply le_of_mul_le_mul_pos hp
    nlinarith
  have hs_up : s ≤ Q + (K + 12) * (1 + ρ) - 1 := by
    apply le_of_mul_le_mul_pos hp
    nlinarith
  have hK12 : 0 ≤ (K + 12) * (1 + ρ) := by positivity
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

/-! ### The exterior vertices of a source type -/

/-- The entry exterior vertex. -/
def entryVertex (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    (ω : I.Ω) : ℤ × ℤ :=
  (RealizedAccess.road I o (shiftLabel ty.incoming z) ω).1.1
    (RealizedAccess.exterior D I o ty z false ω)

/-- The exit exterior vertex. -/
def exitVertex (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (z : Site)
    (ω : I.Ω) : ℤ × ℤ :=
  (RealizedAccess.road I o (shiftLabel ty.outgoing z) ω).1.1
    (RealizedAccess.exterior D I o ty z true ω)

/-- The exterior h-distance factor `K = margin + 100(8H+21)`. -/
def armK (D : AccessDesign) (I : Run P p S) : ℝ := (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21)

/-- The deterministic bound of the exterior vertices around their site. -/
def armM (D : AccessDesign) (I : Run P p S) (o : Fin 2) (Q : ℕ) : ℝ :=
  Q + (armK D I + 12) * (1 + rhoH I o) + 2

theorem armK_nonneg (D : AccessDesign) (I : Run P p S) : 0 ≤ armK D I := by
  unfold armK; positivity

theorem sourceType_slabLow (I : Run P p S) (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) :
    (Closure.testInt Q (i.1 0) : ℝ) * aH I o + (Closure.testInt Q (i.1 1) : ℝ) * bH I o - 11 ≤
        ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) ∧
      ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) ≤
        (Closure.testInt Q (i.1 0) : ℝ) * aH I o + (Closure.testInt Q (i.1 1) : ℝ) * bH I o - 10 := by
  change (Closure.testInt Q (i.1 0) : ℝ) * aH I o + (Closure.testInt Q (i.1 1) : ℝ) * bH I o - 11 ≤
      ((((⌊(Closure.testInt Q (i.1 0) : ℝ) * aH I o + (Closure.testInt Q (i.1 1) : ℝ) * bH I o⌋ :
        ℤ) : ℚ) - 10 : ℚ) : ℝ) ∧
    ((((⌊(Closure.testInt Q (i.1 0) : ℝ) * aH I o + (Closure.testInt Q (i.1 1) : ℝ) * bH I o⌋ :
        ℤ) : ℚ) - 10 : ℚ) : ℝ) ≤
      (Closure.testInt Q (i.1 0) : ℝ) * aH I o + (Closure.testInt Q (i.1 1) : ℝ) * bH I o - 10
  push_cast
  have h1 := Int.floor_le ((Closure.testInt Q (i.1 0) : ℝ) * aH I o +
    (Closure.testInt Q (i.1 1) : ℝ) * bH I o)
  have h2 := Int.lt_floor_add_one ((Closure.testInt Q (i.1 0) : ℝ) * aH I o +
    (Closure.testInt Q (i.1 1) : ℝ) * bH I o)
  constructor <;> linarith

theorem sourceType_slabHigh (I : Run P p S) (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) :
    (Closure.testInt Q (i.1 2) : ℝ) * aH I o + (Closure.testInt Q (i.1 3) : ℝ) * bH I o + 10 ≤
        ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) ∧
      ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) ≤
        (Closure.testInt Q (i.1 2) : ℝ) * aH I o + (Closure.testInt Q (i.1 3) : ℝ) * bH I o + 11 := by
  change (Closure.testInt Q (i.1 2) : ℝ) * aH I o + (Closure.testInt Q (i.1 3) : ℝ) * bH I o + 10 ≤
      ((((⌈(Closure.testInt Q (i.1 2) : ℝ) * aH I o + (Closure.testInt Q (i.1 3) : ℝ) * bH I o⌉ :
        ℤ) : ℚ) + 10 : ℚ) : ℝ) ∧
    ((((⌈(Closure.testInt Q (i.1 2) : ℝ) * aH I o + (Closure.testInt Q (i.1 3) : ℝ) * bH I o⌉ :
        ℤ) : ℚ) + 10 : ℚ) : ℝ) ≤
      (Closure.testInt Q (i.1 2) : ℝ) * aH I o + (Closure.testInt Q (i.1 3) : ℝ) * bH I o + 11
  push_cast
  have h1 := Int.le_ceil ((Closure.testInt Q (i.1 2) : ℝ) * aH I o +
    (Closure.testInt Q (i.1 3) : ℝ) * bH I o)
  have h2 := Int.ceil_lt_add_one ((Closure.testInt Q (i.1 2) : ℝ) * aH I o +
    (Closure.testInt Q (i.1 3) : ℝ) * bH I o)
  constructor <;> linarith

theorem fin_two_val_le_one (j : Fin 2) : ((j : ℕ) : ℝ) ≤ 1 := by
  exact_mod_cast Nat.le_of_lt_succ j.isLt

/-- **The entry exterior vertex of a source type**, on the tracking event: its h-level relative to
the site is at most `slabLow − K(a+b) + (a+b)/2000`, its cell coordinates are within `armM` of
the site, and its clock is bounded. -/
theorem entry_position (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (z : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) :
    aH I o * (cellCoord I o (entryVertex D I o (Closure.sourceType I.plan.g o Q i) z
          (withPhases I π ω)) 0 - (siteVec z).1) +
        bH I o * (cellCoord I o (entryVertex D I o (Closure.sourceType I.plan.g o Q i) z
          (withPhases I π ω)) 1 - (siteVec z).2) ≤
      ((Closure.sourceType I.plan.g o Q i).slabLow : ℝ) - armK D I * (aH I o + bH I o) +
        (aH I o + bH I o) / 2000 ∧
    |cellCoord I o (entryVertex D I o (Closure.sourceType I.plan.g o Q i) z (withPhases I π ω)) 0 -
        (siteVec z).1| ≤ armM D I o Q ∧
    |cellCoord I o (entryVertex D I o (Closure.sourceType I.plan.g o Q i) z (withPhases I π ω)) 1 -
        (siteVec z).2| ≤ armM D I o Q ∧
    |(RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming z)
        (withPhases I π ω)).1.2 (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z
          false (withPhases I π ω))| ≤ |((siteVec z).1 : ℝ)| + |((siteVec z).2 : ℝ)| + armM D I o Q + 2 := by
  set ty := Closure.sourceType I.plan.g o Q i with hty
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabLow I o Q i
  have hc0 := abs_testInt_le Q (i.1 0)
  have hc1 := abs_testInt_le Q (i.1 1)
  have hδ0 : (0 : ℝ) ≤ ((i.2 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 2)
  have hz1 := le_abs_self ((siteVec z).1 : ℝ)
  have hz1' := neg_abs_le ((siteVec z).1 : ℝ)
  have hz2 := le_abs_self ((siteVec z).2 : ℝ)
  have hz2' := neg_abs_le ((siteVec z).2 : ℝ)
  rcases fin_two_cases (i.2 0) with hf | hf
  · have hf' : (shiftLabel ty.incoming z).family = 0 := hf
    have hidx : (((shiftLabel ty.incoming z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).2 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, ↓reduceIte, Int.cast_add, Int.cast_natCast]
    have hl : shiftLabel ty.incoming z = ⟨0, (shiftLabel ty.incoming z).index⟩ := by rw [← hf']
    have hR := hA (shiftLabel ty.incoming z).index
    rw [← hl] at hR
    have hpos := comparison_position I o _ _ hR
    have hx1 := meshPoint_comparison_fst I o (shiftLabel ty.incoming z) hf' π ω
    have hx2 := meshPoint_comparison I o (shiftLabel ty.incoming z) hf' (withPhases I π ω)
    obtain ⟨u, hq, hu⟩ : ∃ u, RealizedAccess.exterior D I o ty z false (withPhases I π ω) =
        ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)) u⌋ ∧
        aH I o * u = (ty.slabLow : ℝ) + (siteVec z).1 * aH I o + (siteVec z).2 * bH I o -
          armK D I * (aH I o + bH I o) - ((shiftLabel ty.incoming z).index : ℝ) * bH I o := by
      refine ⟨_, exterior_false_eq D I o ty z (withPhases I π ω), ?_⟩
      unfold exteriorClock
      simp only [hf', ↓reduceIte, hx1, hx2, sub_zero]
      rw [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
        show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
        abs_of_pos ha, abs_of_pos hb]
      unfold armK
      field_simp
      try ring
    obtain ⟨b1, b2⟩ := floor_cut_position I o hfine
      (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)) 0 0
      (fun q => by rw [zero_add]; exact (hpos q).1) u
    rw [← hq] at b1 b2
    have hτ := (hpos (RealizedAccess.exterior D I o ty z false (withPhases I π ω))).2
    have hcl := (hpos (RealizedAccess.exterior D I o ty z false (withPhases I π ω))).1
    rw [hidx] at hτ hu
    obtain ⟨r1, r2, r3⟩ := entry_real (p := aH I o) (q := bH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 0)) (cτ := Closure.testInt Q (i.1 1))
      (δ := ((i.2 2 : ℕ) : ℝ)) (s := u - (siteVec z).1) (slab := (ty.slabLow : ℝ))
      (α := cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 0 - (siteVec z).1)
      (τ := cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 1 - (siteVec z).2)
      ha hb hρa hba hK hc0 hc1 hδ0 hδ1 hs1 hs2 (by linear_combination hu)
      (by
        have e : cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 1 - (siteVec z).2 -
            ((Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ)) =
            cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 1 -
              ((Closure.testInt Q (i.1 1) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).2) := by ring
        rw [e]; exact hτ)
      (by simp only [entryVertex]; linarith) (by simp only [entryVertex]; linarith)
    refine ⟨r1, r2, r3, ?_⟩
    rw [abs_le] at hcl r2 ⊢
    simp only [entryVertex] at r2
    unfold armM
    constructor <;> linarith [hcl.1, hcl.2, r2.1, r2.2]
  · have hf' : (shiftLabel ty.incoming z).family = 1 := hf
    have hf0 : (shiftLabel ty.incoming z).family ≠ 0 := by rw [hf']; decide
    have hidx : (((shiftLabel ty.incoming z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).1 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, one_ne_zero, ↓reduceIte, Int.cast_add,
        Int.cast_natCast]
    have hl : shiftLabel ty.incoming z = ⟨1, (shiftLabel ty.incoming z).index⟩ := by rw [← hf']
    have hR := hW (shiftLabel ty.incoming z).index
    rw [← road_wall_withPhases, ← hl] at hR
    have hpos := wall_position I o _ _ _ hR
    have hx1 := meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o)
      (shiftLabel ty.incoming z) hf' (withPhases I π ω)
    have hx2 := meshPoint_wall_snd I o hdiv (shiftLabel ty.incoming z) hf' π ω
    set wf := wallFraction I o π (shiftLabel ty.incoming z).index with hwf
    obtain ⟨u, hq, hu⟩ : ∃ u, RealizedAccess.exterior D I o ty z false (withPhases I π ω) =
        ⌊cutParameter (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)) u⌋ ∧
        bH I o * (wf + u) = (ty.slabLow : ℝ) + (siteVec z).1 * aH I o + (siteVec z).2 * bH I o -
          armK D I * (aH I o + bH I o) - ((shiftLabel ty.incoming z).index : ℝ) * aH I o := by
      refine ⟨_, exterior_false_eq D I o ty z (withPhases I π ω), ?_⟩
      unfold exteriorClock
      simp only [hf0, ↓reduceIte, hx1, hx2]
      rw [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
        show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
        abs_of_pos ha, abs_of_pos hb]
      unfold armK
      field_simp
      try ring
    obtain ⟨b1, b2⟩ := floor_cut_position I o hfine
      (RealizedAccess.road I o (shiftLabel ty.incoming z) (withPhases I π ω)) 1 wf (fun q => (hpos q).2) u
    rw [← hq] at b1 b2
    have hτ := (hpos (RealizedAccess.exterior D I o ty z false (withPhases I π ω))).1
    have hcl := (hpos (RealizedAccess.exterior D I o ty z false (withPhases I π ω))).2
    have hwf1 := abs_wallFraction_le I o π (shiftLabel ty.incoming z).index
    rw [hidx] at hτ hu
    obtain ⟨r1, r2, r3⟩ := entry_real (p := bH I o) (q := aH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 1)) (cτ := Closure.testInt Q (i.1 0))
      (δ := ((i.2 2 : ℕ) : ℝ)) (s := wf + u - (siteVec z).2) (slab := (ty.slabLow : ℝ))
      (α := cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 1 - (siteVec z).2)
      (τ := cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 0 - (siteVec z).1)
      hb ha hρb hab hK hc1 hc0 hδ0 hδ1 (by linarith) (by linarith) (by linear_combination hu)
      (by
        have e : cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 0 - (siteVec z).1 -
            ((Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ)) =
            cellCoord I o (entryVertex D I o ty z (withPhases I π ω)) 0 -
              ((Closure.testInt Q (i.1 0) : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).1) := by ring
        rw [e]; exact hτ)
      (by simp only [entryVertex]; linarith) (by simp only [entryVertex]; linarith)
    refine ⟨by linarith, r3, r2, ?_⟩
    rw [abs_le] at hcl r2 hwf1 ⊢
    simp only [entryVertex] at r2
    unfold armM
    constructor <;> linarith [hcl.1, hcl.2, r2.1, r2.2]

/-- **The exit exterior vertex of a source type**, on the tracking event: its h-level relative to
the site is at least `slabHigh + K(a+b) − (a+b)/2000`, its cell coordinates are within `armM` of
the site, and its clock is bounded. -/
theorem exit_position (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (z : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) :
    ((Closure.sourceType I.plan.g o Q i).slabHigh : ℝ) + armK D I * (aH I o + bH I o) -
        (aH I o + bH I o) / 2000 ≤
      aH I o * (cellCoord I o (exitVertex D I o (Closure.sourceType I.plan.g o Q i) z
          (withPhases I π ω)) 0 - (siteVec z).1) +
        bH I o * (cellCoord I o (exitVertex D I o (Closure.sourceType I.plan.g o Q i) z
          (withPhases I π ω)) 1 - (siteVec z).2) ∧
    |cellCoord I o (exitVertex D I o (Closure.sourceType I.plan.g o Q i) z (withPhases I π ω)) 0 -
        (siteVec z).1| ≤ armM D I o Q ∧
    |cellCoord I o (exitVertex D I o (Closure.sourceType I.plan.g o Q i) z (withPhases I π ω)) 1 -
        (siteVec z).2| ≤ armM D I o Q ∧
    |(RealizedAccess.road I o (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing z)
        (withPhases I π ω)).1.2 (RealizedAccess.exterior D I o (Closure.sourceType I.plan.g o Q i) z
          true (withPhases I π ω))| ≤ |((siteVec z).1 : ℝ)| + |((siteVec z).2 : ℝ)| + armM D I o Q + 2 := by
  set ty := Closure.sourceType I.plan.g o Q i with hty
  have ha := aH_pos I o
  have hb := bH_pos I o
  obtain ⟨hρa, hρb, hba, hab⟩ := rhoH_bounds I o
  have hK := armK_nonneg D I
  obtain ⟨hs1, hs2⟩ := sourceType_slabHigh I o Q i
  have hc0 := abs_testInt_le Q (i.1 2)
  have hc1 := abs_testInt_le Q (i.1 3)
  have hδ0 : (0 : ℝ) ≤ ((i.2 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδ1 := fin_two_val_le_one (i.2 3)
  have hz1 := le_abs_self ((siteVec z).1 : ℝ)
  have hz1' := neg_abs_le ((siteVec z).1 : ℝ)
  have hz2 := le_abs_self ((siteVec z).2 : ℝ)
  have hz2' := neg_abs_le ((siteVec z).2 : ℝ)
  rcases fin_two_cases (i.2 1) with hf | hf
  · have hf' : (shiftLabel ty.outgoing z).family = 0 := hf
    have hidx : (((shiftLabel ty.outgoing z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).2 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, ↓reduceIte, Int.cast_add, Int.cast_natCast]
    have hl : shiftLabel ty.outgoing z = ⟨0, (shiftLabel ty.outgoing z).index⟩ := by rw [← hf']
    have hR := hA (shiftLabel ty.outgoing z).index
    rw [← hl] at hR
    have hpos := comparison_position I o _ _ hR
    have hx1 := meshPoint_comparison_fst I o (shiftLabel ty.outgoing z) hf' π ω
    have hx2 := meshPoint_comparison I o (shiftLabel ty.outgoing z) hf' (withPhases I π ω)
    obtain ⟨u, hq, hu⟩ : ∃ u, RealizedAccess.exterior D I o ty z true (withPhases I π ω) =
        ⌈cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)) u⌉ ∧
        aH I o * u = (ty.slabHigh : ℝ) + (siteVec z).1 * aH I o + (siteVec z).2 * bH I o +
          armK D I * (aH I o + bH I o) - ((shiftLabel ty.outgoing z).index : ℝ) * bH I o := by
      refine ⟨_, exterior_true_eq D I o ty z (withPhases I π ω), ?_⟩
      unfold exteriorClock
      simp only [hf', ↓reduceIte, hx1, hx2, sub_zero]
      rw [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
        show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
        abs_of_pos ha, abs_of_pos hb]
      unfold armK
      field_simp
      try ring
    obtain ⟨b1, b2⟩ := ceil_cut_position I o hfine
      (RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)) 0 0
      (fun q => by rw [zero_add]; exact (hpos q).1) u
    rw [← hq] at b1 b2
    have hτ := (hpos (RealizedAccess.exterior D I o ty z true (withPhases I π ω))).2
    have hcl := (hpos (RealizedAccess.exterior D I o ty z true (withPhases I π ω))).1
    rw [hidx] at hτ hu
    obtain ⟨r1, r2, r3⟩ := exit_real (p := aH I o) (q := bH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 2)) (cτ := Closure.testInt Q (i.1 3))
      (δ := ((i.2 3 : ℕ) : ℝ)) (s := u - (siteVec z).1) (slab := (ty.slabHigh : ℝ))
      (α := cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 0 - (siteVec z).1)
      (τ := cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 1 - (siteVec z).2)
      ha hb hρa hba hK hc0 hc1 hδ0 hδ1 hs1 hs2 (by linear_combination hu)
      (by
        have e : cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 1 - (siteVec z).2 -
            ((Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ)) =
            cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 1 -
              ((Closure.testInt Q (i.1 3) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).2) := by ring
        rw [e]; exact hτ)
      (by simp only [exitVertex]; linarith) (by simp only [exitVertex]; linarith)
    refine ⟨r1, r2, r3, ?_⟩
    rw [abs_le] at hcl r2 ⊢
    simp only [exitVertex] at r2
    unfold armM
    constructor <;> linarith [hcl.1, hcl.2, r2.1, r2.2]
  · have hf' : (shiftLabel ty.outgoing z).family = 1 := hf
    have hf0 : (shiftLabel ty.outgoing z).family ≠ 0 := by rw [hf']; decide
    have hidx : (((shiftLabel ty.outgoing z).index : ℤ) : ℝ) =
        (Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).1 := by
      simp only [ty, shiftLabel, Closure.sourceType, hf, one_ne_zero, ↓reduceIte, Int.cast_add,
        Int.cast_natCast]
    have hl : shiftLabel ty.outgoing z = ⟨1, (shiftLabel ty.outgoing z).index⟩ := by rw [← hf']
    have hR := hW (shiftLabel ty.outgoing z).index
    rw [← road_wall_withPhases, ← hl] at hR
    have hpos := wall_position I o _ _ _ hR
    have hx1 := meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o)
      (shiftLabel ty.outgoing z) hf' (withPhases I π ω)
    have hx2 := meshPoint_wall_snd I o hdiv (shiftLabel ty.outgoing z) hf' π ω
    set wf := wallFraction I o π (shiftLabel ty.outgoing z).index with hwf
    obtain ⟨u, hq, hu⟩ : ∃ u, RealizedAccess.exterior D I o ty z true (withPhases I π ω) =
        ⌈cutParameter (RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)) u⌉ ∧
        bH I o * (wf + u) = (ty.slabHigh : ℝ) + (siteVec z).1 * aH I o + (siteVec z).2 * bH I o +
          armK D I * (aH I o + bH I o) - ((shiftLabel ty.outgoing z).index : ℝ) * aH I o := by
      refine ⟨_, exterior_true_eq D I o ty z (withPhases I π ω), ?_⟩
      unfold exteriorClock
      simp only [hf0, ↓reduceIte, hx1, hx2]
      rw [show I.f.h (Recipes.Output.outputDirection I.plan.g o) = aH I o from rfl,
        show I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) = bH I o from rfl,
        abs_of_pos ha, abs_of_pos hb]
      unfold armK
      field_simp
      try ring
    obtain ⟨b1, b2⟩ := ceil_cut_position I o hfine
      (RealizedAccess.road I o (shiftLabel ty.outgoing z) (withPhases I π ω)) 1 wf (fun q => (hpos q).2) u
    rw [← hq] at b1 b2
    have hτ := (hpos (RealizedAccess.exterior D I o ty z true (withPhases I π ω))).1
    have hcl := (hpos (RealizedAccess.exterior D I o ty z true (withPhases I π ω))).2
    have hwf1 := abs_wallFraction_le I o π (shiftLabel ty.outgoing z).index
    rw [hidx] at hτ hu
    obtain ⟨r1, r2, r3⟩ := exit_real (p := bH I o) (q := aH I o) (ρ := rhoH I o) (K := armK D I)
      (Q := Q) (cα := Closure.testInt Q (i.1 3)) (cτ := Closure.testInt Q (i.1 2))
      (δ := ((i.2 3 : ℕ) : ℝ)) (s := wf + u - (siteVec z).2) (slab := (ty.slabHigh : ℝ))
      (α := cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 1 - (siteVec z).2)
      (τ := cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 0 - (siteVec z).1)
      hb ha hρb hab hK hc1 hc0 hδ0 hδ1 (by linarith) (by linarith) (by linear_combination hu)
      (by
        have e : cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 0 - (siteVec z).1 -
            ((Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ)) =
            cellCoord I o (exitVertex D I o ty z (withPhases I π ω)) 0 -
              ((Closure.testInt Q (i.1 2) : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).1) := by ring
        rw [e]; exact hτ)
      (by simp only [exitVertex]; linarith) (by simp only [exitVertex]; linarith)
    refine ⟨by linarith, r3, r2, ?_⟩
    rw [abs_le] at hcl r2 hwf1 ⊢
    simp only [exitVertex] at r2
    unfold armM
    constructor <;> linarith [hcl.1, hcl.2, r2.1, r2.2]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
