/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.LocalCarrier
public import AhlbergHoffman.Strict.R415.Closure.Output.PiecesOffset
import Mathlib.Tactic

/-! # Window records of the localized output

The equality of window records from the agreement of the pieces, for the
localized output record, with the pieces agreeing up to one renumbering of the spare road
(`PiecesAgreeOffsetOn`). The block-path agreement is `walkShift_blockPath_offset`
(`PiecesOffset.lean`). The block paths agree exactly
(offset `0`), so the rest of the proof (block windows, boundary offset,
`records_eq_of_blockClocks_local`) is the same as for `outputOnWorld`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Recipes.Output Deterministic.Slots Deterministic.Replacement
  Recipes.Primary

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Pieces

variable {F Um Up F' Um' Up' : ℤ → Prop} {G L B T : ℤ}

theorem walkShift_blockPath_offset' (S : ReplacementPieces Um Up T)
    (S' : ReplacementPieces Um' Up' T) {s₀ s₁ q₀ q₁ d : ℤ}
    (hS : Closure.Output.PiecesAgreeOffsetOn S S' s₀ s₁ q₀ q₁ d)
    (hF : ∀ j ∈ Icc s₀ s₁, F' j ↔ F j) (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (j j' : ℤ) (hjj : j = j')
    (hj : s₀ + (L + B + G) ≤ j' ∧ j' + (L + B + G) ≤ s₁) :
    WalkShift (S.blockPath (F := F) (L := L) hG hT hBT j)
      (S'.blockPath (F := F') (L := L) hG hT hBT j') 0 := by
  subst hjj
  exact Closure.Output.walkShift_blockPath_offset S S' hS hF hG hT hBT hB hL j hj

end Pieces

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Window locality of the localized output from the agreement of its pieces up to a spare
renumbering**. -/
theorem localOutput_records_eq_of_agree (I : Run P p S) (R : ℕ) (hR : 64 ≤ R) (M : ℝ)
    (o : Fin 2) (ω ω' : I.Ω) {s₀ s₁ q₀ q₁ d : ℤ}
    (hF : ∀ j ∈ Icc s₀ s₁, carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω' j ↔
      carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω j)
    (hS : Closure.Output.PiecesAgreeOffsetOn (Closure.Output.localPieces hPF hp hMoment hμ I o ω)
      (Closure.Output.localPieces hPF hp hMoment hμ I o ω') s₀ s₁ q₀ q₁ d)
    (xx yy : ℝ) (hxy : xx ≤ yy) (hxx : ((s₀ + maskRadius R + spanBound R : ℤ) : ℝ) < xx)
    (hyy : yy < ((s₁ - maskRadius R - 2 * spanBound R : ℤ) : ℝ)) :
    roadRecord (Closure.Output.localOutput hPF hp hMoment hμ R hR I M o ω) xx yy hxy =
      roadRecord (Closure.Output.localOutput hPF hp hMoment hμ R hR I M o ω') xx yy hxy := by
  have hB0 : 0 ≤ clusterMargin R := (clusterMargin_pos R).le
  have hL0 : 0 ≤ clusterLength R := clusterLength_nonneg R
  have hG : 2 * clusterMargin R ≤ clusterGap R := clusterGap_ge R
  have hC : maskRadius R = clusterLength R + clusterMargin R + clusterGap R := rfl
  have hD : spanBound R = clusterLength R + 2 * clusterMargin R + 1 := rfl
  have hw : s₀ + maskRadius R + spanBound R < s₁ - maskRadius R - 2 * spanBound R := by
    have h := hxx.trans_le (hxy.trans hyy.le)
    exact_mod_cast h
  -- the two partitions and chains
  have hblk : ∀ j ∈ Icc (s₀ + maskRadius R) (s₁ - maskRadius R),
      (Closure.Output.localPartition hPF hp hMoment hμ R I M o ω).block j =
        (Closure.Output.localPartition hPF hp hMoment hμ R I M o ω').block j := by
    intro j hj
    have hj0 := hj.1
    have hj1 := hj.2
    exact replacementBlock_congr_of_local hG hB0
      (fun k hk => (hF k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).symm)
      (fun k hk => (hS.Um_iff k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).symm)
      (fun k hk => (hS.Up_iff k ⟨by have := hk.1; omega, by have := hk.2; omega⟩).symm)
  set P₀ := Closure.Output.localPartition hPF hp hMoment hμ R I M o ω with hP₀
  set P₁ := Closure.Output.localPartition hPF hp hMoment hμ R I M o ω' with hP₁
  have hspanb (j : ℤ) : P₁.boundary (j + 1) - P₁.boundary j ≤ spanBound R := by
    have h := outputPartition_span R (carrierFlag I (Closure.Output.localZ hPF hp hMoment hμ I) M o ω') (Closure.Output.localIncomingTest hPF hp hMoment hμ I o ω')
      (Closure.Output.localOutgoingTest hPF hp hMoment hμ I o ω') (P₁.boundary j)
    change (P₁.block (P₁.boundary j)).2 - (P₁.block (P₁.boundary j)).1 ≤ _ at h
    rw [P₁.boundary_block] at h
    exact h
  obtain ⟨a, ha⟩ : ∃ a, a = P₁.index (s₀ + maskRadius R) + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = P₁.index (s₁ - maskRadius R) := ⟨_, rfl⟩
  have ha0 : P₁.boundary (a - 1) ≤ s₀ + maskRadius R := by
    rw [ha, add_sub_cancel_right]
    exact P₁.boundary_index_le _
  have ha1 : s₀ + maskRadius R < P₁.boundary a := by
    rw [ha]
    exact P₁.lt_boundary_index_add_one _
  have hb0 : P₁.boundary b ≤ s₁ - maskRadius R := by
    rw [hb]
    exact P₁.boundary_index_le _
  have hb1 : s₁ - maskRadius R < P₁.boundary (b + 1) := by
    rw [hb]
    exact P₁.lt_boundary_index_add_one _
  have hsa := hspanb (a - 1)
  rw [sub_add_cancel] at hsa
  have hsb := hspanb b
  have hsb' := hspanb (b - 1)
  rw [sub_add_cancel] at hsb'
  -- boundaries of the block window lie in the deep window
  have hab : a < b := by
    have hlt : P₁.boundary a < P₁.boundary b := by omega
    exact P₁.boundary_strictMono.lt_iff_lt.mp hlt
  have hmem : ∀ j, a ≤ j → j ≤ b →
      P₁.boundary j ∈ Icc (s₀ + maskRadius R) (s₁ - maskRadius R) := by
    intro j hja hjb
    have h1 := P₁.boundary_strictMono.monotone hja
    have h2 := P₁.boundary_strictMono.monotone hjb
    exact ⟨by omega, by omega⟩
  -- the enumeration offset
  set k := P₀.index (P₁.boundary a) - a with hk
  have hP : ∀ j, a ≤ j → j ≤ b → P₀.boundary (j + k) = P₁.boundary j := by
    intro j hja hjb
    have h := boundary_offset_of_local P₀ P₁ hblk a (hmem a le_rfl hab.le) (j - a).toNat
      (fun m hm => hmem _ (by omega) (by omega))
    rwa [show a + ((j - a).toNat : ℤ) = j by omega] at h
  -- the block paths
  have hpath : ∀ j, a ≤ j → j < b →
      WalkShift ((Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω).path (j + k))
        ((Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω').path j) 0 := by
    intro j hja hjb
    have hm := hmem j hja hjb.le
    have hdeep : s₀ + (clusterLength R + clusterMargin R + clusterGap R) ≤ P₁.boundary j ∧
        P₁.boundary j + (clusterLength R + clusterMargin R + clusterGap R) ≤ s₁ :=
      ⟨by have := hm.1; omega, by have := hm.2; omega⟩
    exact (WalkShift.copy_left _ _).mpr ((WalkShift.copy_right _ _).mpr
      (walkShift_blockPath_offset' (Closure.Output.localPieces hPF hp hMoment hμ I o ω)
        (Closure.Output.localPieces hPF hp hMoment hμ I o ω') hS hF hG one_le_transitionLength
        (transitionLength_lt_clusterMargin hR) hB0 hL0 _ _ (hP j hja hjb.le) hdeep))
  have hxx' : (P₁.boundary a : ℝ) < xx := by
    have h : P₁.boundary a ≤ s₀ + maskRadius R + spanBound R := by omega
    exact (show (P₁.boundary a : ℝ) ≤ ((s₀ + maskRadius R + spanBound R : ℤ) : ℝ) by
      exact_mod_cast h).trans_lt hxx
  have hyy' : yy < (P₁.boundary (b - 1) : ℝ) := by
    have h : s₁ - maskRadius R - 2 * spanBound R ≤ P₁.boundary (b - 1) := by omega
    exact hyy.trans_le (by exact_mod_cast h)
  exact records_eq_of_blockClocks_local (geometry I o) (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω)
    (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω') P₀ P₁
    (horizontal I o (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω))
    (horizontal I o (Closure.Output.localChain hPF hp hMoment hμ R hR I M o ω')) (fun v => rfl) (fun v => rfl)
    _ _ _ _ _ _ _ _ _ _ k a b hab (fun j hja hjb => PNat.eq (hpath j hja hjb).1)
    (fun j hja hjb mm => by rw [(hpath j hja hjb).2 mm, add_zero]) hP xx yy hxy hxx' hyy'

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
