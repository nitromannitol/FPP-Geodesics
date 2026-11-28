/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.MeanComparison
public import AhlbergHoffman.Strict.R415.P7.Links.MatchedCounts

/-! # Equal-cap losses from selected original-row flags

The negative-tail probability is multiplied
by M, rather than its square root. A finite menu permits one common bound
Mmax for the irregular and row-tolerance terms before selecting a level.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P7

theorem matched_mean_of_row_flags {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (G : Set Ω) (hG : MeasurableSet G)
    (hprob : ENNReal.ofReal (1/2 : ℝ) ≤ Q G) (H : Ω → ℝ≥0∞)
    (N q : ℕ) (hN : 1 ≤ N) {c ζ ε m M Mmax T C a ν p : ℝ}
    (hc : 0 < c) (hζ : 0 < ζ) (hε : 0 < ε)
    (hsmall : 4*((C*((q : ℝ)+2)+3)*ε) < c*ζ)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hC : 0 ≤ C) (ha : 0 ≤ a) (hν : 0 ≤ ν) (hp : 0 ≤ p)
    (hTM : T ≤ M) (hMM : M ≤ Mmax) (hdyadic : M*p ≤ ε)
    (hirregular : ((q : ℝ)*Mmax+2*T)*a ≤ ε)
    (hrowerror : C*((q : ℝ)*Mmax+2*T)*ν ≤ ε)
    (htail : (∫⁻ ω, H ω ∂Q) ≤ ENNReal.ofReal (ε*N))
    (hextract : ∀ ω ∈ G, ∃ k, ∃ D : PieceData k,
      D.Valid q ∧ c*N ≤ D.linkCount ∧ D.totalCost ≤ ε*N ∧
      (D.linkCount : ℝ)*m-ε*N ≤ D.cappedSum M M ∧
      ((exceptionalPieces D.regular D.links M).card : ℝ) ≤ a*N+C*N*(p+ν) ∧
      ENNReal.ofReal (∑ i, (tailCharge T (D.tunnel i)+tailCharge T (D.cutError i))) ≤ H ω) :
    m ≤ ζ := by
  let A : ℝ := (q : ℝ)*M+2*T
  let Amax : ℝ := (q : ℝ)*Mmax+2*T
  let B : ℝ := A*(a+C*(p+ν))
  let K : ℝ := C*((q : ℝ)+2)+3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAA : A ≤ Amax := by
    dsimp [A,Amax]
    exact add_le_add (mul_le_mul_of_nonneg_left hMM (Nat.cast_nonneg q)) le_rfl
  have hAB : A ≤ ((q : ℝ)+2)*M := by dsimp [A]; nlinarith only [hTM]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 1 ≤ K := by
    have h := mul_nonneg hC (show (0 : ℝ) ≤ (q : ℝ)+2 by positivity)
    dsimp [K]
    linarith only [h]
  have hBa : A*a ≤ ε := (mul_le_mul_of_nonneg_right hAA ha).trans hirregular
  have hBν : A*C*ν ≤ ε := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA hC) hν
    convert h.trans hrowerror using 1
    ring
  have hBp : A*C*p ≤ C*((q : ℝ)+2)*ε := by
    have h₁ := mul_le_mul_of_nonneg_right hAB (mul_nonneg hC hp)
    have h₂ := mul_le_mul_of_nonneg_left hdyadic (mul_nonneg hC (by positivity : (0 : ℝ) ≤ (q : ℝ)+2))
    nlinarith only [h₁,h₂]
  have hBK : B+ε ≤ K*ε := by dsimp [B,K]; nlinarith only [hBa,hBν,hBp]
  let L (ω : Ω) := ENNReal.ofReal (B*N)+H ω
  have hmean : (∫⁻ ω, L ω ∂Q) ≤ ENNReal.ofReal ((K*ε)*N) := by
    dsimp [L]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    apply (add_le_add le_rfl htail).trans
    rw [← ENNReal.ofReal_add (mul_nonneg hB (Nat.cast_nonneg N))
      (mul_nonneg hε.le (Nat.cast_nonneg N))]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith only [h]
  apply mean_le_of_master_rows Q G hG hprob L
    (Nat.cast_pos.2 (Nat.zero_lt_one.trans_le hN)) hc hζ
    (mul_nonneg (zero_le_one.trans hK) hε.le) hsmall hM hM hT q hmean
  intro ω hω
  obtain ⟨k,D,hD,hlen,hcost,hrow,hexception,hHω⟩ := hextract ω hω
  have hεK : ε*(N : ℝ) ≤ K*ε*N := by
    have h := mul_le_mul_of_nonneg_right hK (mul_nonneg hε.le (Nat.cast_nonneg N))
    nlinarith only [h]
  refine ⟨k,D,hD,hlen,hcost.trans hεK,?_,?_⟩
  · linarith only [hrow,hεK]
  · have ht : 0 ≤ ∑ i, (tailCharge T (D.tunnel i)+tailCharge T (D.cutError i)) :=
      sum_nonneg (fun i _ => add_nonneg (tailCharge_nonneg (hD.2.2.2.1 i) T)
        (tailCharge_nonneg (hD.2.2.2.2 i) T))
    change ENNReal.ofReal (A*(exceptionalPieces D.regular D.links M).card+_) ≤ _
    rw [ENNReal.ofReal_add (mul_nonneg hA (Nat.cast_nonneg _)) ht]
    apply add_le_add _ hHω
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hexception hA
    dsimp [B]
    nlinarith only [h]

end AhlbergHoffman.Strict.R415.P7
