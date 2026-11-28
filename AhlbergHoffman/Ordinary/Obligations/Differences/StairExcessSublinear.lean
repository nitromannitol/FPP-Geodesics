/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.ErgodicSumsDecreasing
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairSideIntegrable
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxDist
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxSeq
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairExcessSublinearAuxBirkhoff

/-!
# The excess through a wall vertex is sublinear (7.2)

Source: Part I, Section 7 ((7.2) and the Birkhoff step: the excess D(w_{-k},0) + D(0,h) - D(w_{-k},h) is o(k), uniformly in h).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal
open AhlbergHoffman.Ordinary.StairExcessSublinearAux

namespace AhlbergHoffman.Ordinary

/-- **The excess through a wall vertex is sublinear (7.2)** (Part I, Section 7). Under the broader law, for each closed
side `H` of the staircase of `q = (a, b)`, almost surely for every `ε > 0` and all large `k`, uniformly in `h ≥ 0`,
`D(w_{-k}, 0) + D(0, h) ≤ D(w_{-k}, h) + ε k`, where `w_{-k}` is the vertex of index `-k (4a + 4b)`. -/
theorem ae_passageTimeIn_stair_excess_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (a : ℕ+) (b : ℕ) (hb : b ≤ a) {H : Set (ℤ × ℤ)} (hH : H = stairUpper a b ∨ H = stairLower a b) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ h : ℤ, 0 ≤ h →
      passageTimeIn ω H (stairVertex a b (-(k : ℤ) * (4 * a + 4 * b))) (stairVertex a b 0) +
          passageTimeIn ω H (stairVertex a b 0) (stairVertex a b h) ≤
        passageTimeIn ω H (stairVertex a b (-(k : ℤ) * (4 * a + 4 * b))) (stairVertex a b h) +
          ENNReal.ofReal (ε * k) := by
  obtain ⟨F, hF, hiid, -⟩ := hP.exists_atom_lt_half
  have hv : ((-(4 * (a : ℤ)), -(4 * (b : ℤ))) : ℤ × ℤ) ≠ 0 := by
    have := a.pos
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    omega
  have herg := Bridge.ergodic_edgeShift hv hiid
  have hD : Integrable (fun ω => 2 * stairD ω a b H 0 (4 * a + 4 * b)) P :=
    (integrable_passageTimeIn_stairSide P hP a b hb hH).2.const_mul 2
  have hsum := ae_exists_sum_iterate_le_of_antitone herg hD (V := Vseq a b H) (measurable_Vseq a b hb hH)
    (fun m ω => Vseq_nonneg ω a b hb hH m) (fun m ω => Vseq_le ω a b hb hH m)
    (fun ω => Vseq_antitone ω a b hb hH) (fun ω => Vseq_tendsto ω a b hb hH)
  filter_upwards [hsum] with ω hω ε hε
  obtain ⟨m, hm⟩ := hω (ε / 4) (by positivity)
  set C : ℝ := 2 * ∑ i ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ) + 1) (-1),
    stairD ω a b H (i * (4 * a + 4 * b)) ((i + 1) * (4 * a + 4 * b))
  have hk1 := (tendsto_add_atTop_nat 1).eventually hm
  have hk2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop (2 * C / ε)
  filter_upwards [hk1, hk2, eventually_ge_atTop (m + 1)] with k hk1 hk2 hk3
  intro h hh
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hCk : C ≤ ε / 2 * k := by
    rw [div_le_iff₀ hε] at hk2
    linarith
  have hreal := excess_le_birkhoff ω a b hb hH m k hk3 h hh
  have hfin := fun s t => passageTimeIn_stair_lt_top ω a b hH s t
  have hmain : stairD ω a b H (-(k : ℤ) * (4 * a + 4 * b)) 0 + stairD ω a b H 0 h ≤
      stairD ω a b H (-(k : ℤ) * (4 * a + 4 * b)) h + ε * k := by
    push_cast at hk1
    have := mul_le_mul_of_nonneg_left hkpos hε.le
    linarith
  have h1 := (hfin (-(k : ℤ) * (4 * a + 4 * b)) 0).ne
  have h2 := (hfin 0 h).ne
  have h3 := (hfin (-(k : ℤ) * (4 * a + 4 * b)) h).ne
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (ENNReal.add_ne_top.2 ⟨h3, ENNReal.ofReal_ne_top⟩)).1 ?_
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_add h3 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  exact hmain

end AhlbergHoffman.Ordinary
