/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.TwoApplications

/-!
# Helpers for joining a whole narrower crossing

Source: Part I, Section 5 ((N), joining a whole narrower crossing).

Deterministic bookkeeping of the one-ratio argument: the continuation event with a constant `C` is monotone in `C`, the
numbers of mesh columns in the two enlarged ranges are bounded independently of the scale pair, and one application of
the two-step estimate to one endpoint support gives the bound `p² P(event) ≤ N² δ'`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.JoiningAux

/-- The continuation event of Part I, Section 5 from the site `v` to the column `J`, with constant `C`. -/
def contEv (m₀ a b : ℝ) (w hstar : ℕ) (C : ℝ) (v : ℤ × ℤ) (J : ℤ) : Set Config :=
  {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = v ∧ (z l).1 = J ∧
    (∀ k < l, R413.linZ m₀ a b v < R413.linZ m₀ a b (z k) ∨
      R413.linZ m₀ a b v < R413.linZ m₀ a b (z (k + 1))) ∧
    (∀ k ≤ l, |(((z k).1 - v.1 : ℤ) : ℝ)| ≤ 2 * hstar + C * w ∧
      |R413.rc b (z k) - R413.rc b v| ≤ C * w) ∧
    R413.segCost ω z 0 l ≤ R413.linZ m₀ a b (z l) - R413.linZ m₀ a b v + C * w}

/-- The continuation event grows with the constant. -/
theorem contEv_mono (m₀ a b : ℝ) (w hstar : ℕ) {C C' : ℝ} (h : C ≤ C') (v : ℤ × ℤ) (J : ℤ) :
    contEv m₀ a b w hstar C v J ⊆ contEv m₀ a b w hstar C' v J := by
  rintro ω ⟨z, l, hz, h0, hl, hmono, hbox, hcost⟩
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hCw : C * w ≤ C' * w := mul_le_mul_of_nonneg_right h hw
  refine ⟨z, l, hz, h0, hl, hmono, fun k hk => ?_, by linarith⟩
  obtain ⟨h1, h2⟩ := hbox k hk
  exact ⟨by linarith, by linarith⟩

/-- The one-sided deficient-path event: a path in `{|x| ≤ A L, |r| ≤ R s}` with `H_F < -ε s` for `F = linZ m₀ a`. -/
def sideEv (m₀ a b A R ε : ℝ) (L s : ℕ) : Set Config :=
  {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧
    (∀ k ≤ l, |((z k).1 : ℝ)| ≤ A * L ∧ |R413.rc b (z k)| ≤ R * s) ∧
    R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - ε * s}

/-- The deficient-path event is the union of the two one-sided events. -/
theorem defEvent_subset (m₀ aL aR b A R ε : ℝ) (L s : ℕ) :
    R413.defEvent m₀ aL aR b A R ε L s ⊆ sideEv m₀ aR b A R ε L s ∪ sideEv m₀ aL b A R ε L s := by
  rintro ω ⟨z, l, hz, hbox, hd | hd⟩
  · exact Or.inl ⟨z, l, hz, hbox, hd⟩
  · exact Or.inr ⟨z, l, hz, hbox, hd⟩

/-- The bound for the numbers of mesh columns in the two enlarged ranges. -/
noncomputable def colBound (A : ℝ) (B : ℕ) (C : ℝ) : ℕ := ⌈14 * A * (B : ℝ) ^ 4 + 9 + 4 * C / 21⌉₊

/-- Both column counts are bounded by `colBound`, independently of the scale pair, when `L(s) ≤ B⁴ L(w)`,
`L(w) ≤ 4 h* + 3` and `21 w ≤ h*`. -/
theorem colCount_le {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {B w h Lw Ls : ℕ} (hh : 1 ≤ h) (hw : 21 * w ≤ h)
    (hLw : Lw ≤ 4 * h + 3) (hLs : Ls ≤ B ^ 4 * Lw) :
    2 * ⌊(A * Ls + 2 * h + C * w) / h⌋₊ + 1 ≤ colBound A B C ∧
      2 * ⌊(A * Ls + 4 * h + 2 * C * w) / h⌋₊ + 1 ≤ colBound A B C := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < h := by linarith
  have hw' : 21 * (w : ℝ) ≤ h := by exact_mod_cast hw
  have hB4 : (0 : ℝ) ≤ (B : ℝ) ^ 4 := by positivity
  have hLs' : (Ls : ℝ) ≤ (B : ℝ) ^ 4 * (4 * h + 3) := by
    have : Ls ≤ B ^ 4 * (4 * h + 3) := hLs.trans (Nat.mul_le_mul_left _ hLw)
    exact_mod_cast this
  have hX : A * (Ls : ℝ) ≤ 7 * A * (B : ℝ) ^ 4 * h := by
    calc A * (Ls : ℝ) ≤ A * ((B : ℝ) ^ 4 * (4 * h + 3)) := by gcongr
      _ ≤ A * ((B : ℝ) ^ 4 * (7 * h)) := by gcongr; linarith
      _ = 7 * A * (B : ℝ) ^ 4 * h := by ring
  have hCw : C * (w : ℝ) ≤ C * h / 21 := by
    have := mul_le_mul_of_nonneg_left hw' hC
    linarith
  have hnonneg : 0 ≤ A * (Ls : ℝ) := by positivity
  have hx1 : (A * Ls + 2 * h + C * w) / h ≤ 7 * A * (B : ℝ) ^ 4 + 2 + C / 21 := by
    rw [div_le_iff₀ hhpos]
    have : (7 * A * (B : ℝ) ^ 4 + 2 + C / 21) * h = 7 * A * (B : ℝ) ^ 4 * h + 2 * h + C * h / 21 := by ring
    linarith
  have hx2 : (A * Ls + 4 * h + 2 * C * w) / h ≤ 7 * A * (B : ℝ) ^ 4 + 4 + 2 * C / 21 := by
    rw [div_le_iff₀ hhpos]
    have : (7 * A * (B : ℝ) ^ 4 + 4 + 2 * C / 21) * h = 7 * A * (B : ℝ) ^ 4 * h + 4 * h + 2 * C * h / 21 := by ring
    linarith
  have hf1 : (⌊(A * Ls + 2 * h + C * w) / h⌋₊ : ℝ) ≤ (A * Ls + 2 * h + C * w) / h :=
    Nat.floor_le (by positivity)
  have hf2 : (⌊(A * Ls + 4 * h + 2 * C * w) / h⌋₊ : ℝ) ≤ (A * Ls + 4 * h + 2 * C * w) / h :=
    Nat.floor_le (by positivity)
  have hceil : 14 * A * (B : ℝ) ^ 4 + 9 + 4 * C / 21 ≤ (colBound A B C : ℝ) := Nat.le_ceil _
  constructor
  · have : ((2 * ⌊(A * Ls + 2 * h + C * w) / h⌋₊ + 1 : ℕ) : ℝ) ≤ (colBound A B C : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  · have : ((2 * ⌊(A * Ls + 4 * h + 2 * C * w) / h⌋₊ + 1 : ℕ) : ℝ) ≤ (colBound A B C : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this

/-- One endpoint support: `p² P(path in {|x| ≤ A L(s), |r| ≤ R s} with defect < -ε s)` is at most `N² δ'`, where `N`
bounds the numbers of mesh columns (Part I, Section 5). The continuation (`hcont`) has constant `C`, the base `B`
satisfies `C ≤ B` and `4 C ≤ ε B`, so that `ε s - 2 C w ≥ (ε/2) s` and `R s + 2 C w ≤ (R + 2) s` for `s = B w`,
and `hcross` is the crossing estimate (C) for `R + 2`, `ε/2`. -/
theorem sq_mul_measure_le {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (m₀ a b A R ε C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (B w h Lw Ls s : ℕ) (hs : s = B * w) (hh : 1 ≤ h) (hw : 21 * w ≤ h) (hLw : Lw ≤ 4 * h + 3)
    (hLs : Ls ≤ B ^ 4 * Lw) (hCB : C ≤ B) (hCε : 4 * C ≤ ε * B) (p δ' : ℝ≥0∞)
    (hcont : ∀ (v : ℤ × ℤ) (J : ℤ), v.1 + h ≤ J → J ≤ v.1 + 2 * h → p ≤ P (contEv m₀ a b w h C v J))
    (hcross : ∀ i j : ℤ, P {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ (z 0).1 = i ∧ (z l).1 = j ∧
        (∀ k ≤ l, |R413.rc b (z k)| ≤ (R + 2) * s) ∧
        R413.segCost ω z 0 l < R413.linZ m₀ a b (z l) - R413.linZ m₀ a b (z 0) - ε / 2 * s} ≤ δ') :
    p ^ 2 * P (sideEv m₀ a b A R ε Ls s) ≤ (colBound A B C : ℝ≥0∞) ^ 2 * δ' := by
  have hsR : (s : ℝ) = B * w := by rw [hs]; push_cast; ring
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hCw : C * w ≤ s := by
    rw [hsR]; exact mul_le_mul_of_nonneg_right hCB hw0
  have hCεw : 2 * C * w ≤ ε * s / 2 := by
    rw [hsR]
    have := mul_le_mul_of_nonneg_right hCε hw0
    nlinarith
  have hmain := mul_sq_measure_le_mul_mul_of_continuation P hP m₀ a b w h hh C (A * Ls) (R * s) (ε * s) p δ'
    hcont (fun i j => (measure_mono (fun ω hω => ?_)).trans (hcross i j))
  · obtain ⟨hN1, hN2⟩ := colCount_le hA hC hh hw hLw hLs
    refine hmain.trans ?_
    rw [sq]
    refine mul_le_mul' (mul_le_mul' ?_ ?_) le_rfl
    · exact_mod_cast hN1
    · exact_mod_cast hN2
  · obtain ⟨z, l, hz, h0, hl, hr, hc⟩ := hω
    refine ⟨z, l, hz, h0, hl, fun k hk => ?_, ?_⟩
    · have := hr k hk
      linarith
    · linarith

end AhlbergHoffman.Ordinary.JoiningAux
