/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Order
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedVariation

/-!
# Edge variation up to a family parameter

The chain variation is bounded by the variation of the continuous marked
path. Equality of the weighted sums then forces equality on each edge.
This proves the edgewise identity needed for the shifted parameter as a weighted sum of edge variations.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem edgeVariation_le_curveVariation {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {L : ℝ} {b : ℝ → Cocycle}
    (hat : ∀ g (hg : g ∈ varFamily C J O ω ρ) s, s ∈ Icc 0 L →
      varValue C J O ω ρ g = ENNReal.ofReal s → b s = rayCocycle ω g hg.1)
    {g : Ray} {t : ℝ} (ht : t ∈ Icc 0 L) (hval : varValue C J O ω ρ g = ENNReal.ofReal t)
    (e : EdgeIndex) : edgeVariation C J O ω ρ g e ≤
      eVariationOn (fun s => edgeValue (b s) e) (Icc 0 t) := by
  classical
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  let v (i : Fin (N + 1)) := varValue C J O ω ρ (f i)
  have hle (i : Fin (N + 1)) : v i ≤ ENNReal.ofReal t := by
    rw [← hval]
    exact varValue_mono_end ((VarParamAux.chain_le hord.2.1 (Fin.le_last i)).trans hord.2.2)
  have hfin (i : Fin (N + 1)) : v i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle i)
  let s (i : Fin (N + 1)) := (v i).toReal
  have hs (i : Fin (N + 1)) : s i ∈ Icc 0 t := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle i)
    rwa [ENNReal.toReal_ofReal ht.1] at hh
  have hmono : Monotone s := by
    intro i j hij
    exact ENNReal.toReal_mono (hfin j) (varValue_mono_end (VarParamAux.chain_le hord.2.1 hij))
  have heq (i : Fin (N + 1)) : b (s i) = rayCocycle ω (f i) (hf i).1 :=
    hat (f i) (hf i) (s i) ⟨(hs i).1, (hs i).2.trans ht.2⟩ (ENNReal.ofReal_toReal (hfin i)).symm
  have hsum := sum_fin_le_eVariationOn (F := fun r => edgeValue (b r) e) hmono hs
  simpa only [heq, edist_dist, Real.dist_eq] using hsum

/-- Finite equal weighted sums of coordinatewise ordered terms force equality. -/
theorem eq_of_weighted_tsum_eq {ι : Type*} (c a b : ι → ℝ≥0∞)
    (hc : ∀ i, c i ≠ 0 ∧ c i ≠ ⊤) (hab : ∀ i, a i ≤ b i)
    (hfin : (∑' i, c i * a i) ≠ ⊤)
    (heq : (∑' i, c i * a i) = ∑' i, c i * b i) (i : ι) : a i = b i := by
  have hp : c i * a i = c i * b i := by
    apply le_antisymm (mul_le_mul_right (hab i) (c i))
    by_contra hn
    have hlt := ENNReal.tsum_lt_tsum hfin
      (fun j => mul_le_mul_right (hab j) (c j)) (lt_of_not_ge hn)
    exact (ne_of_lt hlt) heq
  exact (ENNReal.mul_left_inj (hc i).1 (hc i).2).mp (by simpa only [mul_comm] using hp)

/-- The edgewise identity follows from the total variation identity. -/
theorem edgeVariation_eq_curveVariation {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {L : ℝ} {b : ℝ → Cocycle}
    (hat : ∀ g (hg : g ∈ varFamily C J O ω ρ) s, s ∈ Icc 0 L →
      varValue C J O ω ρ g = ENNReal.ofReal s → b s = rayCocycle ω g hg.1)
    {g : Ray} {t : ℝ} (ht : t ∈ Icc 0 L) (hval : varValue C J O ω ρ g = ENNReal.ofReal t)
    (hsum : ENNReal.ofReal t = ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) *
      eVariationOn (fun s => edgeValue (b s) e) (Icc 0 t)) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e = eVariationOn (fun s => edgeValue (b s) e) (Icc 0 t) := by
  apply eq_of_weighted_tsum_eq (fun e => ENNReal.ofReal (edgeCoeff e))
    (edgeVariation C J O ω ρ g) (fun e => eVariationOn (fun s => edgeValue (b s) e) (Icc 0 t))
    (fun e => ⟨(ne_of_gt (ENNReal.ofReal_pos.mpr (edgeCoeff_pos e))), ENNReal.ofReal_ne_top⟩)
    (edgeVariation_le_curveVariation hat ht hval)
  · change varValue C J O ω ρ g ≠ ⊤
    rw [hval]; exact ENNReal.ofReal_ne_top
  · change varValue C J O ω ρ g = _
    exact hval.trans hsum

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
