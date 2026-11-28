/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.DetourPositions
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors.ExteriorWindows
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
import Mathlib.Tactic

/-! # The attachment arms lie in the envelope windows

The exterior vertex of a source test lies on its road at the h-level `K(a+b)` beyond the slab,
`K = margin + 100(8H+21)`, `a = h(A)`, `b = h(B)`. The slab is within `11` of the attachment cell,
so along the road the nominal exterior parameter is within `(K + 12)(1 + ρ) + 1/2` of the attachment
center level, with `ρ = max(a/b, b/a, 1/a, 1/b)` (the closed forms `exteriorClock_in_eq`,
`exteriorClock_out_eq` and the arm arithmetic `arm_arith_in`, `arm_arith_out`).
Where the roads track their nominal lines (a full-measure event), the clock at the floor (ceiling)
of the cut is within `1/40` of the nominal parameter. The envelope window of `sourceDesign` is
`cutWindow H · exteriorGeometryFactor ≥ (K + 12)(1 + ρ) + 1` (`armBound_le_window`). So the exterior
occurrence is in the envelope window of the attachment cell (`exterior_inWindow_in`, `exterior_inWindow_out`).

The envelope `U_c` is finite (as in `PilotCutSelection.accessEnvelope_lt_top`), and it dominates every window corrected cost of a nearby label
(`abs_correctedCost_le_envelope`). The test roads are near their attachment cells
(`incoming_mem_nearLabels`, `outgoing_mem_nearLabels`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The envelope dominates window corrected costs -/

section Envelope

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The access envelope is finite** (as in `PilotCutSelection.accessEnvelope_lt_top`). -/
theorem accessEnvelope_lt_top (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    (ω : I.Ω) : RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω < ⊤ := by
  unfold RealizedAccess.accessEnvelope
  refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr fun ℓ _ => ?_,
      ENNReal.sum_lt_top.mpr fun ℓ _ => ENNReal.sum_lt_top.mpr fun ℓ' _ => ?_⟩)
  · have hK : IsCompact (Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω) ×ˢ Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω)) := isCompact_Icc.prod isCompact_Icc
    have hf : Continuous fun x : ℝ × ℝ =>
        |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω x.1 x.2| :=
      (PilotAccess.continuous_correctedCost hPF hp hMoment hμ I o ℓ ω).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    refine lt_of_le_of_lt (iSup_le fun u => iSup_le fun t => iSup_le fun hut => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM ⟨(u, t),
      ⟨(PilotAccess.inWindow_iff I o D.window ℓ c ω u).mp hut.1,
        (PilotAccess.inWindow_iff I o D.window ℓ c ω t).mp hut.2⟩, rfl⟩)
  · have hK : IsCompact (Icc (PilotAccess.winLo I o D.window ℓ c ω)
        (PilotAccess.winHi I o D.window ℓ c ω) ×ˢ Icc (PilotAccess.winLo I o D.window ℓ' c ω)
        (PilotAccess.winHi I o D.window ℓ' c ω)) := isCompact_Icc.prod isCompact_Icc
    have hf : Continuous fun x : ℝ × ℝ =>
        |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω x.1 -
          RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω x.2| :=
      (((PilotAccess.continuous_gauge hPF hp hMoment hμ I o ℓ ω).comp continuous_fst).sub
        ((PilotAccess.continuous_gauge hPF hp hMoment hμ I o ℓ' ω).comp continuous_snd)).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    refine lt_of_le_of_lt (iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_)
      (ENNReal.ofReal_lt_top (r := M))
    exact ENNReal.ofReal_le_ofReal (hM ⟨(u, v),
      ⟨(PilotAccess.inWindow_iff I o D.window ℓ c ω u).mp huv.1,
        (PilotAccess.inWindow_iff I o D.window ℓ' c ω v).mp huv.2.1⟩, rfl⟩)

/-- **A window corrected cost of a nearby label is at most `U_c`.** -/
theorem abs_correctedCost_le_envelope (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (c : ℤ × ℤ) (ω : I.Ω) (hmult : 1 ≤ D.mult) {l : RoadLabel}
    (hl : l ∈ nearLabels D.labelRadius c) {u v : ℝ}
    (hu : RealizedAccess.InWindow I o D.window l c ω u)
    (hv : RealizedAccess.InWindow I o D.window l c ω v) :
    |RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω u v| ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω).toReal := by
  have hterm : (D.mult : ℝ≥0∞) *
      ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω u v| ≤
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω := by
    unfold RealizedAccess.accessEnvelope
    refine mul_le_mul_right ?_ _
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ => ⨆ (u : ℝ) (t : ℝ)
      (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
        RealizedAccess.InWindow I o D.window ℓ c ω t),
      ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t|)
      (fun _ _ => bot_le) hl)
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le ⟨hu, hv⟩ le_rfl))
  have hfin := accessEnvelope_lt_top hPF hp hMoment hμ D I o c ω
  have h := ENNReal.toReal_mono hfin.ne hterm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hm : (1 : ℝ) ≤ D.mult := by exact_mod_cast hmult
  have ha := abs_nonneg (RealizedAccess.correctedCost hPF hp hMoment hμ I o l ω u v)
  nlinarith

end Envelope

/-! ### The test roads are near their attachment cells -/

theorem incoming_mem_nearLabels {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (i : TestIndex Q) (z : Site) :
    shiftLabel (sourceType g o Q i).incoming z ∈
      nearLabels 4 ((sourceType g o Q i).inCell + siteVec z) := by
  unfold nearLabels
  rw [Finset.mem_image]
  refine ⟨(i.2 0, ((i.2 2 : ℕ) : ℤ)), ?_, ?_⟩
  · have := (i.2 2).isLt
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  · rcases fin_two_cases (i.2 0) with h | h
    · simp only [shiftLabel, sourceType, h, ↓reduceIte, Prod.snd_add, RoadLabel.mk.injEq,
        true_and]
      ring
    · simp only [shiftLabel, sourceType, h, one_ne_zero, ↓reduceIte, Prod.fst_add,
        RoadLabel.mk.injEq, true_and]
      ring

theorem outgoing_mem_nearLabels {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (Q : ℕ)
    (i : TestIndex Q) (z : Site) :
    shiftLabel (sourceType g o Q i).outgoing z ∈
      nearLabels 4 ((sourceType g o Q i).outCell + siteVec z) := by
  unfold nearLabels
  rw [Finset.mem_image]
  refine ⟨(i.2 1, ((i.2 3 : ℕ) : ℤ)), ?_, ?_⟩
  · have := (i.2 3).isLt
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    omega
  · rcases fin_two_cases (i.2 1) with h | h
    · simp only [shiftLabel, sourceType, h, ↓reduceIte, Prod.snd_add, RoadLabel.mk.injEq,
        true_and]
      ring
    · simp only [shiftLabel, sourceType, h, one_ne_zero, ↓reduceIte, Prod.fst_add,
        RoadLabel.mk.injEq, true_and]
      ring

/-! ### The arm arithmetic -/

/-- The incoming arm: the slab is between `11` and `10` below the attachment level. -/
theorem arm_arith_in {p₁ p₂ K ρ s X e : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK : 0 ≤ K)
    (hρ1 : 1 / p₁ ≤ ρ) (hρ2 : p₂ / p₁ ≤ ρ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hs1 : -11 ≤ s - X) (hs2 : s - X ≤ -10) :
    -((K + 12) * (1 + ρ)) - 1 / 2 ≤ (s - X - e * p₂ - K * (p₁ + p₂)) / p₁ - 1 / 2 ∧
      (s - X - e * p₂ - K * (p₁ + p₂)) / p₁ - 1 / 2 ≤ -1 / 2 := by
  have hρa : 1 ≤ ρ * p₁ := by
    have := (div_le_iff₀ hp₁).mp hρ1
    linarith
  have hρb : p₂ ≤ ρ * p₁ := (div_le_iff₀ hp₁).mp hρ2
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ1
  constructor
  · have hnum : -((K + 12) * (1 + ρ)) * p₁ ≤ s - X - e * p₂ - K * (p₁ + p₂) := by
      have h1 : e * p₂ ≤ p₂ := by nlinarith
      nlinarith [mul_nonneg hK hρ0]
    have := (le_div_iff₀ hp₁).mpr hnum
    linarith
  · have hnum : s - X - e * p₂ - K * (p₁ + p₂) ≤ 0 := by
      have h1 : 0 ≤ e * p₂ := by positivity
      have h2 : 0 ≤ K * (p₁ + p₂) := by positivity
      linarith
    have := div_nonpos_of_nonpos_of_nonneg hnum hp₁.le
    linarith

/-- The outgoing arm: the slab is between `10` and `11` above the attachment level. -/
theorem arm_arith_out {p₁ p₂ K ρ s X e : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hK : 0 ≤ K)
    (hρ1 : 1 / p₁ ≤ ρ) (hρ2 : p₂ / p₁ ≤ ρ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hs1 : 10 ≤ s - X) (hs2 : s - X ≤ 11) :
    -((K + 12) * (1 + ρ)) - 1 / 2 ≤ (s - X - e * p₂ + K * (p₁ + p₂)) / p₁ - 1 / 2 ∧
      (s - X - e * p₂ + K * (p₁ + p₂)) / p₁ - 1 / 2 ≤ (K + 12) * (1 + ρ) := by
  have hρa : 1 ≤ ρ * p₁ := by
    have := (div_le_iff₀ hp₁).mp hρ1
    linarith
  have hρb : p₂ ≤ ρ * p₁ := (div_le_iff₀ hp₁).mp hρ2
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ1
  constructor
  · have hnum : -((K + 12) * (1 + ρ)) * p₁ ≤ s - X - e * p₂ + K * (p₁ + p₂) := by
      have h1 : e * p₂ ≤ p₂ := by nlinarith
      nlinarith [mul_nonneg hK hρ0, mul_nonneg hK hp₁.le, mul_nonneg hK hp₂.le]
    have := (le_div_iff₀ hp₁).mpr hnum
    linarith
  · have hnum : s - X - e * p₂ + K * (p₁ + p₂) ≤ ((K + 12) * (1 + ρ)) * p₁ := by
      have h1 : 0 ≤ e * p₂ := by positivity
      nlinarith [mul_nonneg hK hρ0]
    have := (div_le_iff₀ hp₁).mpr hnum
    linarith

/-! ### The exterior parameter against the center level -/

section Levels

variable (I : Run P p S)

/-- The ratio `ρ = max (a/b, b/a, 1/a, 1/b)` of the face geometry. -/
def faceRatio (o : Fin 2) : ℝ :=
  max (max (I.f.h (Recipes.Output.outputDirection I.plan.g o) /
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)))
      (I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) /
        I.f.h (Recipes.Output.outputDirection I.plan.g o)))
    (max (1 / I.f.h (Recipes.Output.outputDirection I.plan.g o))
      (1 / I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))))

/-- The arm bound `(K + 12)(1 + ρ) + 1` fits in the envelope window of the source design. -/
theorem armBound_le_window (o : Fin 2) (m : ℕ) :
    ((100 * (8 * (I.plan.H : ℝ) + 21) + 100 * (8 * (I.plan.H : ℝ) + 21)) + 12) *
        (1 + faceRatio I o) + 1 ≤
      ((sourceDesign p I.plan.g o I.plan.H m).window : ℝ) := by
  have hF1 : (1 : ℝ) ≤ exteriorGeometryFactor I.plan.g o := by
    exact_mod_cast one_le_exteriorGeometryFactor I.plan.g o
  have hFρ : faceRatio I o / 2 ≤ exteriorGeometryFactor I.plan.g o := by
    unfold exteriorGeometryFactor faceRatio
    push_cast
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hH : (0 : ℝ) ≤ I.plan.H := Nat.cast_nonneg _
  change _ ≤ ((cutWindow I.plan.H * exteriorGeometryFactor I.plan.g o : ℕ) : ℝ)
  unfold cutWindow
  push_cast
  nlinarith

variable {I} {o : Fin 2}

/-- The incoming exterior parameter minus the attachment center level, in closed form. -/
theorem exteriorClock_in_eq (h : Recipes.Primary.PhaseExact I o) (D : AccessDesign) {Q : ℕ}
    (i : TestIndex Q) (z : Site) (ω : I.Ω) :
    let a := I.f.h (Recipes.Output.outputDirection I.plan.g o)
    let b := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
    let c := (sourceType I.plan.g o Q i).inCell
    let K := (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21)
    let s := ((sourceType I.plan.g o Q i).slabLow : ℝ)
    let e := ((i.2 2 : ℕ) : ℝ)
    exteriorClock D I o (shiftLabel (sourceType I.plan.g o Q i).incoming z)
        ((sourceType I.plan.g o Q i).slabLow : ℝ) (-1) z ω -
      RealizedAccess.centerLevel I o (shiftLabel (sourceType I.plan.g o Q i).incoming z)
        ((sourceType I.plan.g o Q i).inCell + siteVec z) ω =
      if i.2 0 = 0 then (s - ((c.1 : ℝ) * a + (c.2 : ℝ) * b) - e * b - K * (a + b)) / a - 1 / 2
      else (s - ((c.1 : ℝ) * a + (c.2 : ℝ) * b) - e * a - K * (b + a)) / b - 1 / 2 := by
  intro a b c K s e
  simp only [a, b, c, K, s, e]
  have ha : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g o) := h_outputDirection_pos I.plan.g o
  have hb : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) :=
    h_outputDirection_pos I.plan.g (Gauges.transverse o)
  rcases fin_two_cases (i.2 0) with hf | hf
  · have hl : (shiftLabel (sourceType I.plan.g o Q i).incoming z).family = 0 := hf
    have hx := meshPoint_comparison I o _ hl ω
    have hidx : (((shiftLabel (sourceType I.plan.g o Q i).incoming z).index : ℤ) : ℝ) =
        ((sourceType I.plan.g o Q i).inCell.2 : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).2 := by
      simp only [shiftLabel, sourceType, hf, ↓reduceIte, Int.cast_add, Int.cast_natCast]
    simp only [exteriorClock, RealizedAccess.centerLevel, hl, ↓reduceIte, hf, hx, hidx,
      Prod.fst_add, Int.cast_add]
    rw [abs_of_pos ha, abs_of_pos hb]
    field_simp
    ring
  · have hl : (shiftLabel (sourceType I.plan.g o Q i).incoming z).family = 1 := hf
    have hl0 : (shiftLabel (sourceType I.plan.g o Q i).incoming z).family ≠ 0 := by
      rw [hl]; decide
    have hf0 : i.2 0 ≠ 0 := by rw [hf]; decide
    have hx := meshPoint_wall I o h _ hl ω
    have hidx : (((shiftLabel (sourceType I.plan.g o Q i).incoming z).index : ℤ) : ℝ) =
        ((sourceType I.plan.g o Q i).inCell.1 : ℝ) + ((i.2 2 : ℕ) : ℝ) + (siteVec z).1 := by
      simp only [shiftLabel, sourceType, hf, one_ne_zero, ↓reduceIte, Int.cast_add,
        Int.cast_natCast]
    simp only [exteriorClock, RealizedAccess.centerLevel, hl0, ↓reduceIte, hf0, hx, hidx,
      Prod.snd_add, Int.cast_add]
    rw [abs_of_pos ha, abs_of_pos hb]
    field_simp
    ring

/-- The outgoing exterior parameter minus the attachment center level, in closed form. -/
theorem exteriorClock_out_eq (h : Recipes.Primary.PhaseExact I o) (D : AccessDesign) {Q : ℕ}
    (i : TestIndex Q) (z : Site) (ω : I.Ω) :
    let a := I.f.h (Recipes.Output.outputDirection I.plan.g o)
    let b := I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
    let d := (sourceType I.plan.g o Q i).outCell
    let K := (D.margin : ℝ) + 100 * (8 * (I.plan.H : ℝ) + 21)
    let s := ((sourceType I.plan.g o Q i).slabHigh : ℝ)
    let e := ((i.2 3 : ℕ) : ℝ)
    exteriorClock D I o (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
        ((sourceType I.plan.g o Q i).slabHigh : ℝ) 1 z ω -
      RealizedAccess.centerLevel I o (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
        ((sourceType I.plan.g o Q i).outCell + siteVec z) ω =
      if i.2 1 = 0 then (s - ((d.1 : ℝ) * a + (d.2 : ℝ) * b) - e * b + K * (a + b)) / a - 1 / 2
      else (s - ((d.1 : ℝ) * a + (d.2 : ℝ) * b) - e * a + K * (b + a)) / b - 1 / 2 := by
  intro a b d K s e
  simp only [a, b, d, K, s, e]
  have ha : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g o) := h_outputDirection_pos I.plan.g o
  have hb : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) :=
    h_outputDirection_pos I.plan.g (Gauges.transverse o)
  rcases fin_two_cases (i.2 1) with hf | hf
  · have hl : (shiftLabel (sourceType I.plan.g o Q i).outgoing z).family = 0 := hf
    have hx := meshPoint_comparison I o _ hl ω
    have hidx : (((shiftLabel (sourceType I.plan.g o Q i).outgoing z).index : ℤ) : ℝ) =
        ((sourceType I.plan.g o Q i).outCell.2 : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).2 := by
      simp only [shiftLabel, sourceType, hf, ↓reduceIte, Int.cast_add, Int.cast_natCast]
    simp only [exteriorClock, RealizedAccess.centerLevel, hl, ↓reduceIte, hf, hx, hidx,
      Prod.fst_add, Int.cast_add]
    rw [abs_of_pos ha, abs_of_pos hb]
    field_simp
    ring
  · have hl : (shiftLabel (sourceType I.plan.g o Q i).outgoing z).family = 1 := hf
    have hl0 : (shiftLabel (sourceType I.plan.g o Q i).outgoing z).family ≠ 0 := by
      rw [hl]; decide
    have hf0 : i.2 1 ≠ 0 := by rw [hf]; decide
    have hx := meshPoint_wall I o h _ hl ω
    have hidx : (((shiftLabel (sourceType I.plan.g o Q i).outgoing z).index : ℤ) : ℝ) =
        ((sourceType I.plan.g o Q i).outCell.1 : ℝ) + ((i.2 3 : ℕ) : ℝ) + (siteVec z).1 := by
      simp only [shiftLabel, sourceType, hf, one_ne_zero, ↓reduceIte, Int.cast_add,
        Int.cast_natCast]
    simp only [exteriorClock, RealizedAccess.centerLevel, hl0, ↓reduceIte, hf0, hx, hidx,
      Prod.snd_add, Int.cast_add]
    rw [abs_of_pos ha, abs_of_pos hb]
    field_simp
    ring

end Levels

/-! ### Tracked clocks at the exterior occurrences -/

section Tracking

variable (I : Run P p S)

/-- A road of the template world at fixed phases tracks one cell coordinate (where all roads
track their nominal lines). -/
theorem tracked_coordinate (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) (l : RoadLabel) :
    ∃ (a : Fin 2) (off : ℝ), ∀ q : ℤ,
      |cellCoord I o ((RealizedAccess.road I o l (withPhases I π ω)).1.1 q) a -
        (off + (RealizedAccess.road I o l (withPhases I π ω)).1.2 q)| ≤ 1 / 2000 := by
  rcases fin_two_cases l.family with hf | hf
  · have hl : l = ⟨0, l.index⟩ := by rw [← hf]
    have hR := hA l.index
    rw [← hl] at hR
    have hpos := comparison_position I o _ _ hR
    exact ⟨0, 0, fun q => by rw [zero_add]; exact (hpos q).1⟩
  · have hl : l = ⟨1, l.index⟩ := by rw [← hf]
    have hR := hW l.index
    rw [← road_wall_withPhases, ← hl] at hR
    have hpos := wall_position I o _ _ _ hR
    exact ⟨1, wallFraction I o π l.index, fun q => (hpos q).2⟩

/-- The clock at the floor of a cut of a tracked road is within `1/40` below the level. -/
theorem clock_floor_cut_ge (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (a : Fin 2) (off : ℝ)
    (hR : ∀ q : ℤ, |cellCoord I o (R.1.1 q) a - (off + R.1.2 q)| ≤ 1 / 2000) (t : ℝ) :
    t - 1 / 40 ≤ R.1.2 (⌊cutParameter R t⌋ : ℝ) := by
  set q := ⌊cutParameter R t⌋ with hq
  have hge : t ≤ R.1.2 ((q + 1 : ℤ) : ℝ) := by
    rw [← P1.clock_cutParameter R t]
    apply P1.clock_monotone R
    push_cast
    exact (Int.lt_floor_add_one _).le
  have hstep := clock_step_le I o hfine R a off hR q
  linarith

/-- The clock at the ceiling of a cut of a tracked road is within `1/40` above the level. -/
theorem clock_ceil_cut_le (o : Fin 2)
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (R : ParametrizedWalk) (a : Fin 2) (off : ℝ)
    (hR : ∀ q : ℤ, |cellCoord I o (R.1.1 q) a - (off + R.1.2 q)| ≤ 1 / 2000) (t : ℝ) :
    R.1.2 (⌈cutParameter R t⌉ : ℝ) ≤ t + 1 / 40 := by
  set q := ⌈cutParameter R t⌉ with hq
  have hlt := Int.ceil_lt_add_one (cutParameter R t)
  rw [← hq] at hlt
  have hle : R.1.2 ((q - 1 : ℤ) : ℝ) ≤ t := by
    rw [← P1.clock_cutParameter R t]
    apply P1.clock_monotone R
    push_cast
    linarith
  have hstep := clock_step_le I o hfine R a off hR (q - 1)
  have e1 : ((q - 1 + 1 : ℤ) : ℝ) = (q : ℝ) := by
    push_cast; ring
  rw [e1] at hstep
  linarith

variable {I}

theorem slabLow_bounds (o : Fin 2) {Q : ℕ} (i : TestIndex Q) :
    -11 ≤ ((sourceType I.plan.g o Q i).slabLow : ℝ) -
        (((sourceType I.plan.g o Q i).inCell.1 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g o) +
          ((sourceType I.plan.g o Q i).inCell.2 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))) ∧
      ((sourceType I.plan.g o Q i).slabLow : ℝ) -
        (((sourceType I.plan.g o Q i).inCell.1 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g o) +
          ((sourceType I.plan.g o Q i).inCell.2 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))) ≤ -10 := by
  have e : ((sourceType I.plan.g o Q i).slabLow : ℝ) =
      (⌊((sourceType I.plan.g o Q i).inCell.1 : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        ((sourceType I.plan.g o Q i).inCell.2 : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))⌋ : ℝ) - 10 := by
    simp only [sourceType]
    push_cast
    ring
  rw [e]
  constructor <;> linarith [Int.floor_le (((sourceType I.plan.g o Q i).inCell.1 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g o) +
    ((sourceType I.plan.g o Q i).inCell.2 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))),
    Int.lt_floor_add_one (((sourceType I.plan.g o Q i).inCell.1 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g o) +
    ((sourceType I.plan.g o Q i).inCell.2 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)))]

theorem slabHigh_bounds (o : Fin 2) {Q : ℕ} (i : TestIndex Q) :
    10 ≤ ((sourceType I.plan.g o Q i).slabHigh : ℝ) -
        (((sourceType I.plan.g o Q i).outCell.1 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g o) +
          ((sourceType I.plan.g o Q i).outCell.2 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))) ∧
      ((sourceType I.plan.g o Q i).slabHigh : ℝ) -
        (((sourceType I.plan.g o Q i).outCell.1 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g o) +
          ((sourceType I.plan.g o Q i).outCell.2 : ℝ) *
            I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))) ≤ 11 := by
  have e : ((sourceType I.plan.g o Q i).slabHigh : ℝ) =
      (⌈((sourceType I.plan.g o Q i).outCell.1 : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g o) +
        ((sourceType I.plan.g o Q i).outCell.2 : ℝ) *
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))⌉ : ℝ) + 10 := by
    simp only [sourceType]
    push_cast
    ring
  rw [e]
  constructor <;> linarith [Int.le_ceil (((sourceType I.plan.g o Q i).outCell.1 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g o) +
    ((sourceType I.plan.g o Q i).outCell.2 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))),
    Int.ceil_lt_add_one (((sourceType I.plan.g o Q i).outCell.1 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g o) +
    ((sourceType I.plan.g o Q i).outCell.2 : ℝ) *
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)))]

theorem faceRatio_ge (o : Fin 2) :
    1 / I.f.h (Recipes.Output.outputDirection I.plan.g o) ≤ faceRatio I o ∧
      1 / I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) ≤ faceRatio I o ∧
      I.f.h (Recipes.Output.outputDirection I.plan.g o) /
          I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) ≤ faceRatio I o ∧
      I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) /
          I.f.h (Recipes.Output.outputDirection I.plan.g o) ≤ faceRatio I o := by
  unfold faceRatio
  exact ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩

theorem sourceDesign_margin (o : Fin 2) (m : ℕ) :
    (((sourceDesign p I.plan.g o I.plan.H m).margin : ℕ) : ℝ) = 100 * (8 * (I.plan.H : ℝ) + 21) := by
  change ((100 * (8 * I.plan.H + 21) : ℕ) : ℝ) = _
  push_cast
  ring

/-- **The incoming exterior occurrence is in the envelope window of the in-cell.** -/
theorem exterior_inWindow_in (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ)) (o : Fin 2)
    (m : ℕ) {Q : ℕ} (i : TestIndex Q) (z : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) :
    RealizedAccess.InWindow I o (sourceDesign p I.plan.g o I.plan.H m).window
      (shiftLabel (sourceType I.plan.g o Q i).incoming z)
      ((sourceType I.plan.g o Q i).inCell + siteVec z) (withPhases I π ω)
      (RealizedAccess.exterior (sourceDesign p I.plan.g o I.plan.H m) I o
        (sourceType I.plan.g o Q i) z false (withPhases I π ω) : ℝ) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  obtain ⟨c0, off, hR⟩ := tracked_coordinate I o π ω hA hW
    (shiftLabel (sourceType I.plan.g o Q i).incoming z)
  have hlo := clock_floor_cut_ge I o hfine _ c0 off hR (exteriorClock
    (sourceDesign p I.plan.g o I.plan.H m) I o (shiftLabel (sourceType I.plan.g o Q i).incoming z)
    ((sourceType I.plan.g o Q i).slabLow : ℝ) (-1) z (withPhases I π ω))
  have hhi := clock_floor_cutParameter_le (RealizedAccess.road I o
    (shiftLabel (sourceType I.plan.g o Q i).incoming z) (withPhases I π ω)) (exteriorClock
    (sourceDesign p I.plan.g o I.plan.H m) I o (shiftLabel (sourceType I.plan.g o Q i).incoming z)
    ((sourceType I.plan.g o Q i).slabLow : ℝ) (-1) z (withPhases I π ω))
  have heq := exteriorClock_in_eq h (sourceDesign p I.plan.g o I.plan.H m) i z (withPhases I π ω)
  have hwin := armBound_le_window I o m
  have hK := sourceDesign_margin (I := I) (p := p) o m
  obtain ⟨r1, r2, r3, r4⟩ := faceRatio_ge (I := I) o
  obtain ⟨s1, s2⟩ := slabLow_bounds (I := I) o i
  have ha : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g o) := h_outputDirection_pos I.plan.g o
  have hb : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) :=
    h_outputDirection_pos I.plan.g (Gauges.transverse o)
  have he0 : (0 : ℝ) ≤ ((i.2 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have he1 : ((i.2 2 : ℕ) : ℝ) ≤ 1 := by
    have := (i.2 2).isLt
    exact_mod_cast Nat.le_of_lt_succ this
  have hH : (0 : ℝ) ≤ 100 * (8 * (I.plan.H : ℝ) + 21) := by positivity
  have hρ0 : 0 ≤ faceRatio I o := le_trans (by positivity) r1
  have hV : -(((100 * (8 * (I.plan.H : ℝ) + 21) + 100 * (8 * (I.plan.H : ℝ) + 21)) + 12) *
        (1 + faceRatio I o)) - 1 / 2 ≤
      exteriorClock (sourceDesign p I.plan.g o I.plan.H m) I o
          (shiftLabel (sourceType I.plan.g o Q i).incoming z)
          ((sourceType I.plan.g o Q i).slabLow : ℝ) (-1) z (withPhases I π ω) -
        RealizedAccess.centerLevel I o (shiftLabel (sourceType I.plan.g o Q i).incoming z)
          ((sourceType I.plan.g o Q i).inCell + siteVec z) (withPhases I π ω) ∧
      exteriorClock (sourceDesign p I.plan.g o I.plan.H m) I o
          (shiftLabel (sourceType I.plan.g o Q i).incoming z)
          ((sourceType I.plan.g o Q i).slabLow : ℝ) (-1) z (withPhases I π ω) -
        RealizedAccess.centerLevel I o (shiftLabel (sourceType I.plan.g o Q i).incoming z)
          ((sourceType I.plan.g o Q i).inCell + siteVec z) (withPhases I π ω) ≤ -1 / 2 := by
    rw [heq, hK]
    split_ifs with hf
    · exact arm_arith_in ha hb (by positivity) r1 r4 he0 he1 s1 s2
    · have s1' : -11 ≤ ((sourceType I.plan.g o Q i).slabLow : ℝ) -
          (((sourceType I.plan.g o Q i).inCell.1 : ℝ) *
              I.f.h (Recipes.Output.outputDirection I.plan.g o) +
            ((sourceType I.plan.g o Q i).inCell.2 : ℝ) *
              I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))) := s1
      exact arm_arith_in hb ha (by positivity) r2 r3 he0 he1 s1' s2
  unfold RealizedAccess.InWindow
  rw [exterior_false_eq]
  constructor <;> linarith [hV.1, hV.2]

/-- **The outgoing exterior occurrence is in the envelope window of the out-cell.** -/
theorem exterior_inWindow_out (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ)) (o : Fin 2)
    (m : ℕ) {Q : ℕ} (i : TestIndex Q) (z : Site)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hA : ComparisonTracked I o π ω) (hW : WallTracked I o π ω) :
    RealizedAccess.InWindow I o (sourceDesign p I.plan.g o I.plan.H m).window
      (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
      ((sourceType I.plan.g o Q i).outCell + siteVec z) (withPhases I π ω)
      (RealizedAccess.exterior (sourceDesign p I.plan.g o I.plan.H m) I o
        (sourceType I.plan.g o Q i) z true (withPhases I π ω) : ℝ) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  obtain ⟨c0, off, hR⟩ := tracked_coordinate I o π ω hA hW
    (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
  have hhi := clock_ceil_cut_le I o hfine _ c0 off hR (exteriorClock
    (sourceDesign p I.plan.g o I.plan.H m) I o (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
    ((sourceType I.plan.g o Q i).slabHigh : ℝ) 1 z (withPhases I π ω))
  have hlo := le_clock_ceil_cutParameter (RealizedAccess.road I o
    (shiftLabel (sourceType I.plan.g o Q i).outgoing z) (withPhases I π ω)) (exteriorClock
    (sourceDesign p I.plan.g o I.plan.H m) I o (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
    ((sourceType I.plan.g o Q i).slabHigh : ℝ) 1 z (withPhases I π ω))
  have heq := exteriorClock_out_eq h (sourceDesign p I.plan.g o I.plan.H m) i z (withPhases I π ω)
  have hwin := armBound_le_window I o m
  have hK := sourceDesign_margin (I := I) (p := p) o m
  obtain ⟨r1, r2, r3, r4⟩ := faceRatio_ge (I := I) o
  obtain ⟨s1, s2⟩ := slabHigh_bounds (I := I) o i
  have ha : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g o) := h_outputDirection_pos I.plan.g o
  have hb : 0 < I.f.h (Recipes.Output.outputDirection I.plan.g (Gauges.transverse o)) :=
    h_outputDirection_pos I.plan.g (Gauges.transverse o)
  have he0 : (0 : ℝ) ≤ ((i.2 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have he1 : ((i.2 3 : ℕ) : ℝ) ≤ 1 := by
    have := (i.2 3).isLt
    exact_mod_cast Nat.le_of_lt_succ this
  have hH : (0 : ℝ) ≤ 100 * (8 * (I.plan.H : ℝ) + 21) := by positivity
  have hρ0 : 0 ≤ faceRatio I o := le_trans (by positivity) r1
  have hV : -(((100 * (8 * (I.plan.H : ℝ) + 21) + 100 * (8 * (I.plan.H : ℝ) + 21)) + 12) *
        (1 + faceRatio I o)) - 1 / 2 ≤
      exteriorClock (sourceDesign p I.plan.g o I.plan.H m) I o
          (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
          ((sourceType I.plan.g o Q i).slabHigh : ℝ) 1 z (withPhases I π ω) -
        RealizedAccess.centerLevel I o (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
          ((sourceType I.plan.g o Q i).outCell + siteVec z) (withPhases I π ω) ∧
      exteriorClock (sourceDesign p I.plan.g o I.plan.H m) I o
          (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
          ((sourceType I.plan.g o Q i).slabHigh : ℝ) 1 z (withPhases I π ω) -
        RealizedAccess.centerLevel I o (shiftLabel (sourceType I.plan.g o Q i).outgoing z)
          ((sourceType I.plan.g o Q i).outCell + siteVec z) (withPhases I π ω) ≤
        ((100 * (8 * (I.plan.H : ℝ) + 21) + 100 * (8 * (I.plan.H : ℝ) + 21)) + 12) *
          (1 + faceRatio I o) := by
    rw [heq, hK]
    split_ifs with hf
    · exact arm_arith_out ha hb (by positivity) r1 r4 he0 he1 s1 s2
    · exact arm_arith_out hb ha (by positivity) r2 r3 he0 he1 s1 s2
  unfold RealizedAccess.InWindow
  rw [exterior_true_eq]
  constructor <;> linarith [hV.1, hV.2]

end Tracking

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPhysical
