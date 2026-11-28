/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.VarParamB
public import AhlbergHoffman.A2.PartF.Route.VarParam.VarParamBVariation

/-!
# The variation identity

`t - s = ∑_e c_e Var_{[s, t]} b_{ρ,·}(e)`.
The weighted `ℓ¹` estimate gives `∑_e c_e Var_{[a, c]} b_{ρ,·}(e) ≤ c - a` on every subinterval. For the reverse
inequality on `[0, 𝔏_ρ]`, every chain of `𝒯_ρ` below `G_{ρ-}(0)` samples `r ↦ b_{ρ,r}(e)` at the values of `V_ρ`
(`b_{ρ,V_ρ(g)} = B_g`), so `V_ρ(G_{ρ-}(0)) = 𝔏_ρ` is at most the weighted variation over `[0, 𝔏_ρ]`; additivity of
the variation over adjacent intervals then gives equality on each subinterval.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamAux

namespace MarkedGoodAt

variable {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope}

/-- The chain sum below `G_{ρ-}(0)` is at most the variation of `r ↦ b_{ρ,r}(e)` over `[0, 𝔏_ρ]`. -/
theorem edgeVariation_le_variation (h : MarkedGoodAt D C J O ω ρ) (hL0 : 0 ≤ D.L ω ρ)
    (hLv : ENNReal.ofReal (D.L ω ρ) = varLength C J O ω ρ) (e : EdgeIndex) :
    edgeVariation C J O ω ρ (O.Gm ρ ω 0) e ≤
      eVariationOn (fun r => edgeValue (D.b ω ρ r) e) (Icc 0 (D.L ω ρ)) := by
  refine edgeVariation_le_of_chains fun N f hf => ?_
  have hle : ∀ i j : Fin (N + 1), i ≤ j → cutLE C J ω 0 (f i) (f j) :=
    fun i j hij => chain_le hf.2.2.1 hij
  have hleg : ∀ i, cutLE C J ω 0 (f i) (O.Gm ρ ω 0) := fun i =>
    PartD.EndsLE.trans (hle i (Fin.last N) (Fin.le_last i)) hf.2.2.2
  have hV : ∀ i, varValue C J O ω ρ (f i) ≤ ENNReal.ofReal (D.L ω ρ) := fun i => by
    rw [hLv]
    exact varValue_mono (hleg i)
  have hfin : ∀ i, varValue C J O ω ρ (f i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV i)
  let r (i : Fin (N + 1)) : ℝ := (varValue C J O ω ρ (f i)).toReal
  have hr_mem : ∀ i, r i ∈ Icc 0 (D.L ω ρ) := fun i =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hL0 (hV i)⟩
  have hvr : ∀ i, varValue C J O ω ρ (f i) = ENNReal.ofReal (r i) := fun i =>
    (ENNReal.ofReal_toReal (hfin i)).symm
  have hcoc : ∀ i, cocOf ω (f i) = D.b ω ρ (r i) := fun i =>
    (h.b_eq_cocOf (hf.1 i) (hr_mem i) (hvr i)).symm
  have hmono : ∀ i j : Fin (N + 1), i ≤ j → r i ≤ r j := fun i j hij =>
    ENNReal.toReal_mono (hfin j) (varValue_mono (hle i j hij))
  let idx (i : ℕ) : Fin (N + 1) := ⟨min i N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let seq (i : ℕ) : ℝ := r (idx i)
  have hseq : Monotone seq := fun i j hij =>
    hmono _ _ (show idx i ≤ idx j from min_le_min_right N hij)
  have hmem : ∀ i, seq i ∈ Icc 0 (D.L ω ρ) := fun i => hr_mem _
  have hb := eVariationOn.sum_le (f := fun r => edgeValue (D.b ω ρ r) e) (n := N) hseq hmem
  have hid (i : ℕ) (hi : i ≤ N) : idx i = ⟨i, Nat.lt_succ_of_le hi⟩ :=
    Fin.ext (Nat.min_eq_left hi)
  have heq : chainSum ω e f = ∑ i ∈ Finset.range N,
      edist (edgeValue (D.b ω ρ (seq (i + 1))) e) (edgeValue (D.b ω ρ (seq i)) e) := by
    unfold chainSum
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : seq (i.val + 1) = r i.succ := by
      simp only [seq, hid (i.val + 1) (by omega)]
      rfl
    have e2 : seq i.val = r i.castSucc := by
      simp only [seq, hid i.val (by omega)]
      rfl
    rw [e1, e2, hcoc i.succ, hcoc i.castSucc, edist_dist, Real.dist_eq]
  rw [heq]
  exact hb

theorem ofReal_length_le_wVar (h : MarkedGoodAt D C J O ω ρ) (hL0 : 0 ≤ D.L ω ρ)
    (hLv : ENNReal.ofReal (D.L ω ρ) = varLength C J O ω ρ) :
    ENNReal.ofReal (D.L ω ρ) ≤ wVar (D.b ω ρ) 0 (D.L ω ρ) := by
  rw [hLv]
  unfold varLength varValue wVar
  exact ENNReal.tsum_le_tsum fun e => mul_le_mul_right (h.edgeVariation_le_variation hL0 hLv e) _

/-- The variation identity at a good configuration. -/
theorem wVar_eq (h : MarkedGoodAt D C J O ω ρ) (hL0 : 0 ≤ D.L ω ρ)
    (hLv : ENNReal.ofReal (D.L ω ρ) = varLength C J O ω ρ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ D.L ω ρ) : wVar (D.b ω ρ) s t = ENNReal.ofReal (t - s) := by
  have hw := h.cocDist_le
  apply le_antisymm (wVar_le hw hs hst ht)
  have hlow := h.ofReal_length_le_wVar hL0 hLv
  have h0s : wVar (D.b ω ρ) 0 s + wVar (D.b ω ρ) s t = wVar (D.b ω ρ) 0 t := wVar_add _ hs hst
  have h0t : wVar (D.b ω ρ) 0 t + wVar (D.b ω ρ) t (D.L ω ρ) = wVar (D.b ω ρ) 0 (D.L ω ρ) :=
    wVar_add _ (hs.trans hst) ht
  have hup₁ : wVar (D.b ω ρ) 0 s ≤ ENNReal.ofReal s := by
    simpa only [sub_zero] using wVar_le hw le_rfl hs (hst.trans ht)
  have hup₂ : wVar (D.b ω ρ) t (D.L ω ρ) ≤ ENNReal.ofReal (D.L ω ρ - t) :=
    wVar_le hw (hs.trans hst) ht le_rfl
  have hsum : ENNReal.ofReal (D.L ω ρ) =
      ENNReal.ofReal s + ENNReal.ofReal (t - s) + ENNReal.ofReal (D.L ω ρ - t) := by
    rw [← ENNReal.ofReal_add hs (sub_nonneg.2 hst),
      ← ENNReal.ofReal_add (add_nonneg hs (sub_nonneg.2 hst)) (sub_nonneg.2 ht)]
    congr 1
    ring
  have hchain : ENNReal.ofReal s + ENNReal.ofReal (t - s) + ENNReal.ofReal (D.L ω ρ - t) ≤
      ENNReal.ofReal s + wVar (D.b ω ρ) s t + ENNReal.ofReal (D.L ω ρ - t) := by
    rw [← hsum]
    calc ENNReal.ofReal (D.L ω ρ) ≤ wVar (D.b ω ρ) 0 (D.L ω ρ) := hlow
      _ = wVar (D.b ω ρ) 0 s + wVar (D.b ω ρ) s t + wVar (D.b ω ρ) t (D.L ω ρ) := by
        rw [← h0t, ← h0s]
      _ ≤ _ := by gcongr
  rw [ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top,
    ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top] at hchain
  exact hchain

end MarkedGoodAt

end VarParamAux

theorem Route.F713 (hF701 : Stmt.F701) (hF702 : Stmt.F702) (hF708 : Stmt.F708) : Stmt.F713 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [VarParamAux.ae_markedGoodAt hF701 hF702 hF708 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hD.length] with ω hω hlen
  intro ρ hρ s t hs hst ht
  obtain ⟨hL0, hLv⟩ := hlen ρ hρ
  exact ((hω ρ hρ).wVar_eq hL0 hLv hs hst ht).symm

end AhlbergHoffman.A2.PartF
