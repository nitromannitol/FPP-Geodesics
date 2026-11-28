/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.A2.Shape.MomentsAux

/-!
# `L^p` bounds for passage times along a lattice segment

Under A2 (ii) and translation invariance, `‖T(0, y)‖_{2+ε} ≤ (|y₁| + |y₂|) K` for a constant `K`.
This is the `L^p` input of the uniform-integrability discharge of the canonical mean helper.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux.Mean

/-- The `L^q` norm of the passage time from the origin. -/
noncomputable def tn (q : ℝ≥0∞) (P : Measure Config) (y : ℤ × ℤ) : ℝ≥0∞ :=
  eLpNorm (fun ω : Config => (passageTime ω 0 y : ℝ)) q P

theorem aesm_T (P : Measure Config) (x y : ℤ × ℤ) :
    AEStronglyMeasurable (fun ω : Config => (passageTime ω x y : ℝ)) P :=
  (Shape.measurable_passageTime_real x y).aestronglyMeasurable

theorem eLpNorm_T_shift {P : Measure Config} (hinv : IsTranslationInvariant P) (q : ℝ≥0∞)
    (u s : ℤ × ℤ) :
    eLpNorm (fun ω : Config => (passageTime ω u (u + s) : ℝ)) q P = tn q P s := by
  have hmp : MeasurePreserving (latticeShift u) P P := hinv u
  have h := eLpNorm_comp_measurePreserving (p := q) (g := fun ω : Config => (passageTime ω 0 s : ℝ))
    (aesm_T P 0 s) hmp
  unfold tn
  rw [← h]
  congr 1
  funext ω
  simp only [Function.comp_apply, passageTime_latticeShift, zero_add, add_comm s u]

theorem tn_step {P : Measure Config} (hinv : IsTranslationInvariant P) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (u v s : ℤ × ℤ) (h : v = u + s ∨ u = v + s) :
    tn q P v ≤ tn q P u + tn q P s := by
  have hle : ∀ ω : Config, (passageTime ω 0 v : ℝ) ≤
      (passageTime ω 0 u : ℝ) + (passageTime ω u v : ℝ) := by
    intro ω
    exact_mod_cast Shape.passageTime_triangle ω 0 u v
  have hstep : eLpNorm (fun ω : Config => (passageTime ω u v : ℝ)) q P = tn q P s := by
    rcases h with rfl | rfl
    · exact eLpNorm_T_shift hinv q u s
    · have : (fun ω : Config => (passageTime ω (v + s) v : ℝ)) =
          fun ω : Config => (passageTime ω v (v + s) : ℝ) := by
        funext ω; rw [Shape.passageTime_symm]
      rw [this]; exact eLpNorm_T_shift hinv q v s
  calc tn q P v
      ≤ eLpNorm (fun ω : Config => (passageTime ω 0 u : ℝ) + (passageTime ω u v : ℝ)) q P := by
        refine eLpNorm_mono_ae (aesm_T P 0 v) (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg
          (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
        exact hle ω
    _ ≤ tn q P u + eLpNorm (fun ω : Config => (passageTime ω u v : ℝ)) q P :=
        eLpNorm_add_le (f := fun ω : Config => (passageTime ω 0 u : ℝ)) (g := fun ω : Config => (passageTime ω u v : ℝ)) hq
    _ = tn q P u + tn q P s := by rw [hstep]

theorem tn_zero (q : ℝ≥0∞) (P : Measure Config) : tn q P 0 = 0 := by
  unfold tn
  simp [Shape.passageTime_self]

/-- The segment bound along the horizontal axis. -/
theorem tn_horizontal {P : Measure Config} (hinv : IsTranslationInvariant P) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (K : ℝ≥0∞) (h1 : tn q P (1, 0) ≤ K) (a : ℤ) (b : ℤ) :
    tn q P (a, b) ≤ (a.natAbs : ℝ≥0∞) * K + tn q P (0, b) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hs := tn_step hinv hq (i, b) ((i : ℤ) + 1, b) (1, 0) (Or.inl (by simp))
    calc tn q P ((i : ℤ) + 1, b) ≤ tn q P (i, b) + tn q P (1, 0) := hs
      _ ≤ ((i : ℕ) : ℝ≥0∞) * K + tn q P (0, b) + K := by
        gcongr
        simpa using ih
      _ = (((i : ℤ) + 1).natAbs : ℝ≥0∞) * K + tn q P (0, b) := by
        have : (((i : ℤ) + 1).natAbs : ℝ≥0∞) = (i : ℝ≥0∞) + 1 := by
          have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
          rw [this]; push_cast; rfl
        rw [this]; ring
  | pred i ih =>
    have hs := tn_step hinv hq (-(i : ℤ), b) (-(i : ℤ) - 1, b) (1, 0) (Or.inr (by ext <;> simp))
    calc tn q P (-(i : ℤ) - 1, b) ≤ tn q P (-(i : ℤ), b) + tn q P (1, 0) := hs
      _ ≤ ((i : ℕ) : ℝ≥0∞) * K + tn q P (0, b) + K := by
        gcongr
        simpa using ih
      _ = ((-(i : ℤ) - 1).natAbs : ℝ≥0∞) * K + tn q P (0, b) := by
        have : ((-(i : ℤ) - 1).natAbs : ℝ≥0∞) = (i : ℝ≥0∞) + 1 := by
          have : (-(i : ℤ) - 1).natAbs = i + 1 := by omega
          rw [this]; push_cast; rfl
        rw [this]; ring

theorem tn_vertical {P : Measure Config} (hinv : IsTranslationInvariant P) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (K : ℝ≥0∞) (h2 : tn q P (0, 1) ≤ K) (b : ℤ) :
    tn q P (0, b) ≤ (b.natAbs : ℝ≥0∞) * K := by
  induction b using Int.induction_on with
  | zero => exact (tn_zero q P).le.trans (zero_le)
  | succ i ih =>
    have hs := tn_step hinv hq (0, i) (0, (i : ℤ) + 1) (0, 1) (Or.inl (by simp))
    calc tn q P (0, (i : ℤ) + 1) ≤ tn q P (0, i) + tn q P (0, 1) := hs
      _ ≤ ((i : ℕ) : ℝ≥0∞) * K + K := by
        gcongr
        simpa using ih
      _ = (((i : ℤ) + 1).natAbs : ℝ≥0∞) * K := by
        have : (((i : ℤ) + 1).natAbs : ℝ≥0∞) = (i : ℝ≥0∞) + 1 := by
          have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
          rw [this]; push_cast; rfl
        rw [this]; ring
  | pred i ih =>
    have hs := tn_step hinv hq (0, -(i : ℤ)) (0, -(i : ℤ) - 1) (0, 1) (Or.inr (by ext <;> simp))
    calc tn q P (0, -(i : ℤ) - 1) ≤ tn q P (0, -(i : ℤ)) + tn q P (0, 1) := hs
      _ ≤ ((i : ℕ) : ℝ≥0∞) * K + K := by
        gcongr
        simpa using ih
      _ = ((-(i : ℤ) - 1).natAbs : ℝ≥0∞) * K := by
        have : ((-(i : ℤ) - 1).natAbs : ℝ≥0∞) = (i : ℝ≥0∞) + 1 := by
          have : (-(i : ℤ) - 1).natAbs = i + 1 := by omega
          rw [this]; push_cast; rfl
        rw [this]; ring

/-- The segment bound `‖T(0, y)‖_q ≤ (|y₁| + |y₂|) K`. -/
theorem tn_le {P : Measure Config} (hinv : IsTranslationInvariant P) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (K : ℝ≥0∞) (h1 : tn q P (1, 0) ≤ K) (h2 : tn q P (0, 1) ≤ K)
    (y : ℤ × ℤ) :
    tn q P y ≤ ((y.1.natAbs + y.2.natAbs : ℕ) : ℝ≥0∞) * K := by
  obtain ⟨a, b⟩ := y
  calc tn q P (a, b) ≤ (a.natAbs : ℝ≥0∞) * K + tn q P (0, b) := tn_horizontal hinv hq K h1 a b
    _ ≤ (a.natAbs : ℝ≥0∞) * K + (b.natAbs : ℝ≥0∞) * K := by
        gcongr; exact tn_vertical hinv hq K h2 b
    _ = _ := by push_cast; ring

end AhlbergHoffman.A2.PartB.CornerFlux.Mean
