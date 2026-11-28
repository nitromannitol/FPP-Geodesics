/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.MatchedLoss
public import AhlbergHoffman.Strict.R415.P7.Links.DyadicMenu

/-! # One deterministic cap for the means and all required tails

The common event and finite menu precede
the law-dependent level. This assembly uses original-row negative flags,
not the planar square-root estimate. Its extraction and moment inputs are
explicit hypotheses.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P7

universe u

theorem matched_cap_of_row_extractions {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {r k : ℕ}
    (X : Fin r → Ω → ℝ) (U : Fin k → Ω → ℝ) (β M₀ A : ℝ) (J : ℕ+)
    (hM₀ : 0 < M₀) (hX : ∀ a, Measurable (X a))
    (hiX : ∀ a, Integrable (fun ω => max (-(X a ω/β)) 0) Q)
    (hU : ∀ b, Measurable (U b)) (hiU : ∀ b, Integrable (U b) Q)
    (hU0 : ∀ b ω, 0 ≤ U b ω)
    (hmean : (∑ a, ∫ ω, max (-(X a ω/β)) 0 ∂Q)+(∑ b, ∫ ω, U b ω ∂Q) ≤ A)
    (G : Set Ω) (hG : MeasurableSet G) (hprob : ENNReal.ofReal (1/2 : ℝ) ≤ Q G)
    (H : Fin r → Ω → ℝ≥0∞) (N q : ℕ) (hN : 1 ≤ N)
    {c ζ ε T C a₀ ν : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (hε : 0 < ε) (hεζ : ε ≤ ζ)
    (hsmall : 4*((C*((q : ℝ)+2)+3)*ε) < c*ζ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (ha₀ : 0 ≤ a₀) (hν : 0 ≤ ν) (hTM : T ≤ M₀)
    (hJ : 2*A/(J : ℝ) ≤ ε)
    (hirregular : ((q : ℝ)*dyadicMenuMax M₀ J+2*T)*a₀ ≤ ε)
    (hrowerror : C*((q : ℝ)*dyadicMenuMax M₀ J+2*T)*ν ≤ ε)
    (htail : ∀ a, (∫⁻ ω, H a ω ∂Q) ≤ ENNReal.ofReal (ε*N))
    (hextract : ∀ M ∈ dyadicMenu M₀ J, ∀ a, ∀ ω ∈ G, ∃ l, ∃ D : PieceData l,
      D.Valid q ∧ c*N ≤ D.linkCount ∧ D.totalCost ≤ ε*N ∧
      (D.linkCount : ℝ)*(∫ ω, clip M M (X a ω/β) ∂Q)-ε*N ≤ D.cappedSum M M ∧
      ((exceptionalPieces D.regular D.links M).card : ℝ) ≤ a₀*N+C*N*
        ((∑ a, (Q {ω | M < max (-(X a ω/β)) 0}).toReal)+ν) ∧
      ENNReal.ofReal (∑ i, (tailCharge T (D.tunnel i)+tailCharge T (D.cutError i))) ≤ H a ω) :
    MatchedCap Q X U β ζ (dyadicMenu M₀ J) := by
  have hn a : Measurable (fun ω => max (-(X a ω/β)) 0) :=
    ((hX a).div_const β).neg.max measurable_const
  obtain ⟨M,hM,hlevel⟩ := good_joint_dyadic_tail_level Q X U β M₀ A J hM₀
    hn hiX hU hiU hU0 hmean
  have hMlow : M₀ ≤ M := lower_bound_dyadicMenu hM₀.le hM
  have hMpos : 0 < M := hM₀.trans_le hMlow
  have hMupper := upper_bound_dyadicMenu hM₀.le hM
  have hlevelε := hlevel.trans hJ
  have hp0 : 0 ≤ ∑ a, (Q {ω | M < max (-(X a ω/β)) 0}).toReal :=
    sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hu0 : 0 ≤ ∑ b, (Q {ω | M < U b ω}).toReal :=
    sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hneg : M*(∑ a, (Q {ω | M < max (-(X a ω/β)) 0}).toReal) ≤ ε := by
    have h : M*(∑ a, (Q {ω | M < max (-(X a ω/β)) 0}).toReal) ≤
        M*((∑ a, (Q {ω | M < max (-(X a ω/β)) 0}).toReal)+
          ∑ b, (Q {ω | M < U b ω}).toReal) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu0) hMpos.le
    exact h.trans hlevelε
  refine ⟨M,hM,?_,hlevelε.trans hεζ⟩
  intro a
  change (∫ ω, clip M M (X a ω/β) ∂Q) ≤ ζ
  apply matched_mean_of_row_flags Q G hG hprob (H a) N q hN hc hζ hε hsmall
    hMpos.le hT hC ha₀ hν hp0 (hTM.trans hMlow) hMupper hneg
    hirregular hrowerror (htail a)
  exact hextract M hM a

end AhlbergHoffman.Strict.R415.P7
