/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.ExitEnvelopes
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.ExteriorVertexMerge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
import Mathlib.Tactic

/-! # Means of the corridor terms

On the tracking event at fixed phases, every corridor term is at most a sum of at most
`10 (Sp + 1)` access envelopes at deterministic cells, divided by `β` (`rawTerm_four`): the
segments and turns by `segA_le`, `segB_le`, `turn_le`, the entry and exit terms by the route
bounds. Each envelope has mean at most `C β` at fixed phases, where `C` is the constant of the
access-envelope mean through the a.e. identity of the envelope with the local `U`
(`env_mean`). Hence every corridor term has mean at most `10 C (Sp + 1)`
(`corridor_mean_source`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The spacing margin of the source design, in the form used by the envelope bounds. -/
theorem spacing20_source (I : Run P p S) (o : Fin 2) (m : ℕ)
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ) :
    armM (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
        (10000 * (Closure.candidateRadius I.plan.H m + 1)) +
      ((((Closure.sourceDesign p I.plan.g o I.plan.H m).type t).box +
        (Closure.sourceDesign p I.plan.g o I.plan.H m).margin + 2 : ℕ) : ℝ) + 20 ≤
    100 * ((RealizedAccess.testRadius (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H : ℝ) +
      1) := by
  have h := exterior_spacing_source I o m t
  have h0 : (0 : ℝ) ≤ (Improvement.phasedRadius I : ℝ) := Nat.cast_nonneg _
  push_cast at h ⊢
  linarith

/-- The corridor spacing is `200 (tR + 1)` for the test radius `tR`. -/
theorem corridorSpacing_val (D : AccessDesign) (H : ℕ) :
    ((Closure.corridorSpacing D H : ℕ+) : ℕ) = 200 * (RealizedAccess.testRadius D H + 1) := rfl

/-- The source design's window is at least `5` and its multiplier at least `1`. -/
theorem source_window_mult (I : Run P p S) (o : Fin 2) (m : ℕ) :
    5 ≤ (Closure.sourceDesign p I.plan.g o I.plan.H m).window ∧
      1 ≤ (Closure.sourceDesign p I.plan.g o I.plan.H m).mult := by
  have h1 := Closure.one_le_exteriorGeometryFactor I.plan.g o
  refine ⟨?_, ?_⟩
  · show 5 ≤ Closure.cutWindow I.plan.H * Closure.exteriorGeometryFactor I.plan.g o
    calc 5 ≤ Closure.cutWindow I.plan.H * 1 := by unfold Closure.cutWindow; omega
      _ ≤ Closure.cutWindow I.plan.H * Closure.exteriorGeometryFactor I.plan.g o :=
        Nat.mul_le_mul_left _ h1
  · show 1 ≤ 100
    norm_num

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Envelope means at fixed phases**: the envelope of a cell is integrable, a.e. finite, and
has mean at most `C β` when the local `U` has. -/
theorem env_mean (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ c, ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≤
      ENNReal.ofReal (C * I.β)) (c : ℤ × ℤ) :
    Integrable (fun ω => (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω)).toReal) (I.Q F) ∧ ∫ ω, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω)).toReal ∂I.Q F ≤ C * I.β ∧
      ∀ᵐ ω ∂I.Q F, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) ≠ ⊤ := by
  have hm : Measurable (fun ω =>
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω)) :=
    (PilotAccess.measurable_accessEnvelope hPF hp hMoment hμ D I o c).comp (measurable_withPhases I π)
  have hle : ∫⁻ ω, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≤
      ENNReal.ofReal (C * I.β) := by
    rw [← lintegral_congr_ae (PilotAccess.localU_ae_eq hPF hp hMoment hμ D I hdiv hfine o c π)]
    exact hU c
  have hne : ∫⁻ ω, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≠
      ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne, ?_,
    (ae_lt_top hm hne).mono fun ω h => h.ne⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hne)]
  calc _ ≤ (ENNReal.ofReal (C * I.β)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = C * I.β := ENNReal.toReal_ofReal (mul_nonneg hC I.β_pos.le)

/-- **The mean of a four-piece envelope bound**: a function a.e. below two sums of envelopes and two
more envelopes, divided by `β`, has mean at most the number of envelopes times `C`. -/
theorem integral_le_of_four (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ c, ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ D I o c (withPhases I π ω) ∂I.Q F ≤
      ENNReal.ofReal (C * I.β)) (r : I.Ω → ℝ) (N1 N2 : ℕ) (f1 f2 : ℕ → ℤ × ℤ) (c3 c4 : ℤ × ℤ)
    (hr : ∀ᵐ ω ∂I.Q F, r ω ≤ ((∑ j ∈ Finset.range N1, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π ω)).toReal) + (∑ j ∈ Finset.range N2, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π ω)).toReal) +
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c3 (withPhases I π ω)).toReal + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c4 (withPhases I π ω)).toReal) / I.β) :
    ∫ ω, r ω ∂I.Q F ≤ ((N1 + N2 + 2 : ℕ) : ℝ) * C := by
  have hβ := I.β_pos
  have hE := env_mean hPF hp hMoment hμ D I hdiv hfine o π hC hU
  by_cases hint : Integrable r (I.Q F)
  swap
  · rw [integral_undef hint]
    exact mul_nonneg (Nat.cast_nonneg _) hC
  have i1 : Integrable (fun ω => ∑ j ∈ Finset.range N1, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π ω)).toReal) (I.Q F) :=
    integrable_finsetSum _ fun j _ => (hE (f1 j)).1
  have i2 : Integrable (fun ω => ∑ j ∈ Finset.range N2, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π ω)).toReal) (I.Q F) :=
    integrable_finsetSum _ fun j _ => (hE (f2 j)).1
  have i12 : Integrable (fun ω => (∑ j ∈ Finset.range N1, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π ω)).toReal) +
      (∑ j ∈ Finset.range N2, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π ω)).toReal)) (I.Q F) := i1.add i2
  have i123 : Integrable (fun ω => (∑ j ∈ Finset.range N1, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π ω)).toReal) +
      (∑ j ∈ Finset.range N2, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π ω)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c3 (withPhases I π ω)).toReal) (I.Q F) := i12.add (hE c3).1
  have i1234 : Integrable (fun ω => ((∑ j ∈ Finset.range N1, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π ω)).toReal) +
      (∑ j ∈ Finset.range N2, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π ω)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c3 (withPhases I π ω)).toReal + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c4 (withPhases I π ω)).toReal) / I.β) (I.Q F) :=
    (i123.add (hE c4).1).div_const I.β
  refine (integral_mono_ae hint i1234 hr).trans ?_
  rw [integral_div, integral_add i123 (hE c4).1, integral_add i12 (hE c3).1, integral_add i1 i2,
    integral_finsetSum (Finset.range N1) fun j _ => (hE (f1 j)).1,
    integral_finsetSum (Finset.range N2) fun j _ => (hE (f2 j)).1]
  have s1 : ∑ j ∈ Finset.range N1, ∫ ω, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π ω)).toReal ∂I.Q F ≤ N1 * (C * I.β) := by
    calc _ ≤ ∑ j ∈ Finset.range N1, C * I.β := Finset.sum_le_sum fun j _ => (hE (f1 j)).2.1
      _ = N1 * (C * I.β) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have s2 : ∑ j ∈ Finset.range N2, ∫ ω, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π ω)).toReal ∂I.Q F ≤ N2 * (C * I.β) := by
    calc _ ≤ ∑ j ∈ Finset.range N2, C * I.β := Finset.sum_le_sum fun j _ => (hE (f2 j)).2.1
      _ = N2 * (C * I.β) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have s3 := (hE c3).2.1
  have s4 := (hE c4).2.1
  rw [div_le_iff₀ hβ]
  push_cast
  linarith

/-- **Every corridor term is a four-piece envelope bound** on the tracking event: at most
`10 (Sp + 1)` envelopes at deterministic cells, divided by `β`. -/
theorem rawTerm_four (D : AccessDesign) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (Q : ℕ) (i : Closure.TestIndex Q) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (tR : ℕ)
    (hSp : (Sp : ℕ) = 200 * (tR + 1))
    (hsp : armM D I o Q + (((Closure.sourceType I.plan.g o Q i).box + D.margin + 2 : ℕ) : ℝ) + 20 ≤ (100 * ((tR : ℝ) + 1)))
    (hmult : 1 ≤ D.mult) (hW5 : 5 ≤ D.window)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (e : CorridorTerm) :
    ∃ (N1 N2 : ℕ) (f1 f2 : ℕ → ℤ × ℤ) (c3 c4 : ℤ × ℤ),
      ((N1 + N2 + 2 : ℕ) : ℝ) ≤ 10 * (((Sp : ℕ) : ℝ) + 1) ∧
      ∀ x : I.Ω, ComparisonTracked I o π x → WallTracked I o π x →
        (∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c (withPhases I π x) ≠ ⊤) →
        RealizedAccess.rawTerm hPF hp hMoment hμ D I o (Closure.sourceType I.plan.g o Q i) Sp v π e x ≤
          ((∑ j ∈ Finset.range N1, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f1 j) (withPhases I π x)).toReal) + (∑ j ∈ Finset.range N2, (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (f2 j) (withPhases I π x)).toReal) + (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c3 (withPhases I π x)).toReal +
            (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c4 (withPhases I π x)).toReal) / I.β := by
  have hW2 : 2 ≤ D.window := by omega
  have hSp1 : (1 : ℝ) ≤ ((Sp : ℕ) : ℝ) := by exact_mod_cast Sp.pos
  cases e with
  | segA k l =>
    refine ⟨(Sp : ℕ) + 8 + 1, 0, fun j => cellComp (RealizedAccess.corridorLabel Sp v 0 k)
      (((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) - 4 + j + 1 / 2), fun _ => (0, 0),
      (0, 0), (0, 0), by push_cast; linarith, fun x hA hW hfin => ?_⟩
    refine (segA_le hPF hp hMoment hμ D I hdiv o (Closure.sourceType I.plan.g o Q i) Sp v hmult hW2 π x hA hW hfin k l).trans
      (div_le_div_of_nonneg_right ?_ I.β_pos.le)
    rw [Finset.sum_range_zero, add_zero]
    have h0 := ENNReal.toReal_nonneg
      (a := RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (0, 0) (withPhases I π x))
    linarith
  | segB l k =>
    refine ⟨(Sp : ℕ) + 8 + 1, 0, fun j => cellWall (RealizedAccess.corridorLabel Sp v 1 l)
      (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index)
      (((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4 + j +
          1 / 2), fun _ => (0, 0),
      (0, 0), (0, 0), by push_cast; linarith, fun x hA hW hfin => ?_⟩
    refine (segB_le hPF hp hMoment hμ D I hdiv o (Closure.sourceType I.plan.g o Q i) Sp v hmult hW2 π x hA hW hfin l k).trans
      (div_le_div_of_nonneg_right ?_ I.β_pos.le)
    rw [Finset.sum_range_zero, add_zero]
    have h0 := ENNReal.toReal_nonneg
      (a := RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (0, 0) (withPhases I π x))
    linarith
  | turn k l =>
    refine ⟨0, 0, fun _ => (0, 0), fun _ => (0, 0),
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index),
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index),
      by push_cast; linarith, fun x hA hW hfin => ?_⟩
    refine (turn_le hPF hp hMoment hμ D I hdiv o (Closure.sourceType I.plan.g o Q i) Sp v hmult hW5 π x hA hW hfin k l).trans
      (div_le_div_of_nonneg_right ?_ I.β_pos.le)
    simp only [Finset.sum_range_zero, zero_add]
    have h0 := ENNReal.toReal_nonneg (a := RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
      ((RealizedAccess.corridorLabel Sp v 1 l).index, (RealizedAccess.corridorLabel Sp v 0 k).index)
      (withPhases I π x))
    linarith
  | entry w =>
    rcases PilotCorridors.fin_two_cases (Closure.sourceType I.plan.g o Q i).incoming.family with hf | hf
    · exact ⟨(Sp : ℕ) + 1, (Sp : ℕ) + 1,
        fun j => cellWall (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)) (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index) - 4 + j + 1 / 2),
        fun j => cellComp (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4 + j + 1 / 2),
        ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index), ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index), by push_cast; linarith,
        fun x hA hW hfin => entry_comp_le hPF hp hMoment hμ D I hdiv hfine o Q i Sp v tR hSp hsp
          hmult hW5 π x hA hW hfin w hf⟩
    · exact ⟨(Sp : ℕ) + 1, (Sp : ℕ) + 1,
        fun j => cellComp (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)) ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) - 4 + j + 1 / 2),
        fun j => cellWall (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)) (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index) - 4 + j + 1 / 2),
        ((shiftLabel (Closure.sourceType I.plan.g o Q i).incoming (sparseSite Sp v w)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index), ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index), by push_cast; linarith,
        fun x hA hW hfin => entry_wall_le hPF hp hMoment hμ D I hdiv hfine o Q i Sp v tR hSp hsp
          hmult hW5 π x hA hW hfin w hf⟩
  | exit w =>
    rcases PilotCorridors.fin_two_cases (Closure.sourceType I.plan.g o Q i).outgoing.family with hf | hf
    · exact ⟨(Sp : ℕ) + 1, (Sp : ℕ) + 1,
        fun j => cellComp (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) ((((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0)).index : ℤ) : ℝ) + 3 + j + 1 / 2),
        fun j => cellWall (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)) (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index) - 4 + j + 1 / 2),
        ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index), ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index), by push_cast; linarith,
        fun x hA hW hfin => exit_comp_le hPF hp hMoment hμ D I hdiv hfine o Q i Sp v tR hSp hsp
          hmult hW5 π x hA hW hfin w hf⟩
    · exact ⟨(Sp : ℕ) + 1, (Sp : ℕ) + 1,
        fun j => cellWall (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)) (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) ((((RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1)).index : ℤ) : ℝ) - (PilotCorridors.wallFraction I o π (shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index) + 3 + j + 1 / 2),
        fun j => cellComp (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)) ((((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index : ℤ) : ℝ) - 4 + j + 1 / 2),
        ((shiftLabel (Closure.sourceType I.plan.g o Q i).outgoing (sparseSite Sp v w)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index), ((RealizedAccess.corridorLabel Sp v 1 (siteCoord w 0 + 1)).index, (RealizedAccess.corridorLabel Sp v 0 (siteCoord w 1 + 1)).index), by push_cast; linarith,
        fun x hA hW hfin => exit_wall_le hPF hp hMoment hμ D I hdiv hfine o Q i Sp v tR hSp hsp
          hmult hW5 π x hA hW hfin w hf⟩

/-- **The corridor-term mean for the source design**: every raw corridor term has mean at
most `10 C (Sp + 1)`, where `C` bounds the mean of the local `U` at fixed phases. -/
theorem corridor_mean_source (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (hfine : PilotAccess.Fine I)
    (o : Fin 2) (m : ℕ)
    (v : Fin 2 → Fin (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
      I.plan.H : ℕ))
    (t : Fin (Closure.sourceDesign p I.plan.g o I.plan.H m).τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (e : CorridorTerm) {C : ℝ} (hC : 0 < C)
    (hU : ∀ (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)),
      ∫⁻ ω, RealizedAccess.localU hPF hp hMoment hμ (Closure.sourceDesign p I.plan.g o I.plan.H m)
        I o c (withPhases I π ω) ∂I.Q F ≤ ENNReal.ofReal (C * I.β)) :
    ∫ ω, RealizedAccess.rawTerm hPF hp hMoment hμ (Closure.sourceDesign p I.plan.g o I.plan.H m) I o
        ((Closure.sourceDesign p I.plan.g o I.plan.H m).type t)
        (Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H) v π e ω
        ∂I.Q F ≤
      10 * C * (((Closure.corridorSpacing (Closure.sourceDesign p I.plan.g o I.plan.H m)
        I.plan.H : ℕ) : ℝ) + 1) := by
  obtain ⟨hW5, hmult⟩ := source_window_mult (p := p) I o m
  have hsp := spacing20_source I o m t
  have h4 := rawTerm_four hPF hp hMoment hμ _ I hdiv hfine o _ _ _ v
    (RealizedAccess.testRadius (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H)
    (corridorSpacing_val _ _) hsp hmult hW5 π e
  obtain ⟨N1, N2, f1, f2, c3, c4, harith, hpath⟩ := h4
  have hE := env_mean hPF hp hMoment hμ (Closure.sourceDesign p I.plan.g o I.plan.H m) I hdiv hfine
    o π hC.le (fun c => hU c π)
  have hfin : ∀ᵐ x ∂I.Q F, ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ
      (Closure.sourceDesign p I.plan.g o I.plan.H m) I o c (withPhases I π x) ≠ ⊤ :=
    ae_all_iff.2 fun c => (hE c).2.2
  refine (integral_le_of_four hPF hp hMoment hμ (Closure.sourceDesign p I.plan.g o I.plan.H m) I
    hdiv hfine o π hC.le (fun c => hU c π) _ N1 N2 f1 f2 c3 c4 ?_).trans ?_
  · filter_upwards [ae_tracked I hPF hdiv o π, hfin] with x hx hf
    exact hpath x hx.1 hx.2 hf
  · calc ((N1 + N2 + 2 : ℕ) : ℝ) * C ≤ 10 * (((Closure.corridorSpacing
          (Closure.sourceDesign p I.plan.g o I.plan.H m) I.plan.H : ℕ) : ℝ) + 1) * C :=
        mul_le_mul_of_nonneg_right harith hC.le
      _ = _ := by ring

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

