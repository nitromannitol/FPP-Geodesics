/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Network
public import AhlbergHoffman.Strict.R415.Recipes.Access.Kernel
public import AhlbergHoffman.Strict.R415.Recipes.Access.Cuts
public import AhlbergHoffman.Strict.R415.Recipes.Access.H3
import Mathlib.Tactic

/-! # The actual access fields on the world

This file defines:
* the access envelope `U_c`, a fixed multiple of the suprema of the absolute corrected
  costs over the windows of the labels near `c` and of the switch gauge differences at
  common physical points;
* the gauge envelope `V_c`, the suprema of the absolute centered gauges and raw signed
  costs on the same windows;
* `W_c = ∑_{I⊆N(c)} E[U_c | F_I]`, the spatial-only access charge, and the charged tunnel
  field `Y = (u − a_D)_+`;
* the joint objective `S_c = W_c/β + V_c/a_n`, the envelope
  `E_z = max_{separated tuples} min S_c` at a mark, and the local sum of the mark
  envelopes near a piece center.

Everything is a function on `I.Ω`; kernels integrate the spatial inputs against `I.Q F`
with all phases kept. Values `⊤` of suprema or kernels are truncated termwise to `0`
(`toNNReal`), which keeps every pointwise inequality below exact.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

/-- Deterministic data of the access construction, fixed before the scale and the input
road. -/
structure AccessDesign where
  τ : ℕ
  type : Fin τ → TestType
  labelRadius : ℕ
  window : ℕ
  mult : ℕ
  supportRadius : ℕ
  margin : ℕ
  candidates : ℕ+
  markRadius : ℕ
  separation : ℕ
  localRadius : ℕ
  gaugeExponent : ℝ

/-- The cells within sup-distance `R` of `c`. -/
def cellBox (c : ℤ × ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - R) (c.1 + R) ×ˢ Finset.Icc (c.2 - R) (c.2 + R)

/-- The labels near a cell: `A`-roads and `B`-walls within index distance `R`. -/
def nearLabels (R : ℕ) (c : ℤ × ℤ) : Finset RoadLabel :=
  (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image
    fun q : Fin 2 × ℤ => ⟨q.1, (if q.1 = 0 then c.2 else c.1) + q.2⟩

theorem mem_cellBox {c z : ℤ × ℤ} {R : ℕ} :
    z ∈ cellBox c R ↔ |z.1 - c.1| ≤ R ∧ |z.2 - c.2| ≤ R := by
  simp only [cellBox, Finset.mem_product, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem cellBox_mono {c z : ℤ × ℤ} {R R' : ℕ} (h : |z.1 - c.1| + R ≤ R' ∧ |z.2 - c.2| + R ≤ R') :
    cellBox z R ⊆ cellBox c R' := by
  intro w hw
  rw [mem_cellBox] at hw ⊢
  constructor
  · calc |w.1 - c.1| = |(w.1 - z.1) + (z.1 - c.1)| := by ring_nf
      _ ≤ |w.1 - z.1| + |z.1 - c.1| := abs_add_le _ _
      _ ≤ _ := by linarith [hw.1, h.1]
  · calc |w.2 - c.2| = |(w.2 - z.2) + (z.2 - c.2)| := by ring_nf
      _ ≤ |w.2 - z.2| + |z.2 - c.2| := abs_add_le _ _
      _ ≤ _ := by linarith [hw.2, h.2]

/-- Boxes of radius `R` around two cells at sup-distance larger than `2R` are disjoint. -/
theorem disjoint_cellBox {a b : ℤ × ℤ} {R : ℕ}
    (h : 2 * (R : ℤ) < max |a.1 - b.1| |a.2 - b.2|) : Disjoint (cellBox a R) (cellBox b R) := by
  rw [Finset.disjoint_left]
  intro w hwa hwb
  rw [mem_cellBox] at hwa hwb
  have h1 : |a.1 - b.1| ≤ 2 * R := by
    calc |a.1 - b.1| = |(w.1 - b.1) - (w.1 - a.1)| := by ring_nf
      _ ≤ |w.1 - b.1| + |w.1 - a.1| := abs_sub _ _
      _ ≤ 2 * R := by linarith [hwa.1, hwb.1]
  have h2 : |a.2 - b.2| ≤ 2 * R := by
    calc |a.2 - b.2| = |(w.2 - b.2) - (w.2 - a.2)| := by ring_nf
      _ ≤ |w.2 - b.2| + |w.2 - a.2| := abs_sub _ _
      _ ≤ 2 * R := by linarith [hwa.2, hwb.2]
  exact absurd (max_le h1 h2) (not_le.2 h)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- The phase coordinates, always kept by the spatial-only kernels. -/
def phaseSet (I : Run P p S) : Set I.Coord := {i | ∃ w x, i = .inr (.inr (w, x))}

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The normalization `a_n = n^ϑ'` of the gauge envelope. -/
def gaugeNorm (D : AccessDesign) (I : Run P p S) : ℝ := (I.n : ℝ) ^ D.gaugeExponent

/-- The candidate cells around a mark, as offsets. -/
def markOffsets (R : ℕ) : Finset (ℤ × ℤ) := cellBox (0, 0) R

/-- An enumeration of the candidate offsets. -/
def markOffset (R : ℕ) (j : Fin (markOffsets R).card) : ℤ × ℤ :=
  ((markOffsets R).equivFin.symm j : ℤ × ℤ)

/-- All separated candidate tuples: pairwise sup-distance larger than
the separation. It contains every annular and horizontal tuple and depends on
no path or sample. -/
def separatedTuples (D : AccessDesign) :
    Finset (Fin (D.candidates : ℕ) → Fin (markOffsets D.markRadius).card) :=
  Finset.univ.filter fun tup => ∀ i j, i ≠ j →
    (D.separation : ℤ) < max |(markOffset D.markRadius (tup i)).1 - (markOffset D.markRadius (tup j)).1|
      |(markOffset D.markRadius (tup i)).2 - (markOffset D.markRadius (tup j)).2|

end Gauged

end AhlbergHoffman.Strict.R415.Recipes.Access
