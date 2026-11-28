/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IntegralVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedParameter

/-! # Coordinate variation of the path up to a node

For the variation path built on a ranked cocycle table, the variation of every edge coordinate
up to a node is exactly the table variation up to that node. -/

@[expose] public section

open Set
open scoped ENNReal NNReal Classical

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The edge coordinates of a variation path are Lipschitz on the parameter interval. -/
theorem VariationPath.lipschitzOn_edge {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ}
    {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (h : VariationPath ω Ga Gb L B τ σ Ba Bb) (e : EdgeIndex) :
    LipschitzOnWith ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
      (fun p => edgeValue (B p) e) (Icc 0 L) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have := h.edge_lipschitz e s t hs ht
  rw [Real.dist_eq, Real.dist_eq]
  exact this

/-- The variation of an edge coordinate up to a node is the table variation up to that node. -/
theorem integral_abs_deriv_eq_indexedVariation
    {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ}
    {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (hVP : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (hsum : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    {q : ℕ → ℝ} {D : ℕ → Cocycle} {τf : ℕ → ℝ}
    (hτ : ∀ n, τf n = indexedVariationParam q D 0 (q n))
    (hB : ∀ n, B (τf n) = D n) (hI : ∀ n, τf n ∈ Icc 0 L)
    (hmono : ∀ i j, q i ≤ q j → τf i ≤ τf j) (m : ℕ) (e : EdgeIndex) :
    ∫ r in (0 : ℝ)..τf m, |deriv (fun p => edgeValue (B p) e) r| =
      (indexedVariation q (fun k => edgeValue (D k) e) 0 (q m)).toReal := by
  -- notation
  let V : EdgeIndex → ℝ := fun e => ∫ r in (0 : ℝ)..τf m, |deriv (fun p => edgeValue (B p) e) r|
  let I : EdgeIndex → ℝ := fun e => (indexedVariation q (fun k => edgeValue (D k) e) 0 (q m)).toReal
  have hτm : τf m ∈ Icc 0 L := hI m
  have hvarV (e : EdgeIndex) : eVariationOn (fun p => edgeValue (B p) e) (Icc 0 (τf m)) =
      ENNReal.ofReal (V e) :=
    eVariationOn_eq_integral_abs_deriv hτm.1
      ((hVP.lipschitzOn_edge e).mono (Icc_subset_Icc le_rfl hτm.2))
  have hVnn (e : EdgeIndex) : 0 ≤ V e :=
    intervalIntegral.integral_nonneg hτm.1 (fun _ _ => abs_nonneg _)
  have hVle (e : EdgeIndex) : V e ≤ 4 * (passageTime ω e.1 (edgeHead e) : ℝ) := by
    have h1 : eVariationOn (fun p => edgeValue (B p) e) (Icc 0 (τf m)) ≤
        ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) :=
      (eVariationOn.mono _ (Icc_subset_Icc le_rfl hτm.2)).trans
        (hVP.coordinate_variation e.1 (edgeHead e))
    rw [hvarV e] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (NNReal.coe_nonneg _))).mp h1
  -- the table variation is below the path variation
  have hIle (e : EdgeIndex) : indexedVariation q (fun k => edgeValue (D k) e) 0 (q m) ≤
      ENNReal.ofReal (V e) := by
    rw [← hvarV e]
    unfold indexedVariation
    apply iSup_le
    rintro ⟨k, u⟩
    split_ifs with h
    · have hum : Monotone (fun i => τf (u i)) := fun i j hij => hmono _ _ (h.1 hij)
      have hus : ∀ i, τf (u i) ∈ Icc 0 (τf m) := fun i =>
        ⟨(hI _).1, hmono _ _ (h.2 i).2⟩
      have := sum_fin_le_eVariationOn (F := fun p => edgeValue (B p) e) (s := Icc 0 (τf m))
        (u := fun i => τf (u i)) hum hus
      simpa only [hB] using this
    · exact bot_le
  have hIfin (e : EdgeIndex) : indexedVariation q (fun k => edgeValue (D k) e) 0 (q m) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hIle e)
  have hIV (e : EdgeIndex) : I e ≤ V e := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIle e)
    rwa [ENNReal.toReal_ofReal (hVnn e)] at this
  have hInn (e : EdgeIndex) : 0 ≤ I e := ENNReal.toReal_nonneg
  have hs4 : Summable (fun e : EdgeIndex =>
      edgeCoeff e * (4 * (passageTime ω e.1 (edgeHead e) : ℝ))) := by
    convert hsum.mul_left 4 using 1
    ext e
    ring
  have hsV : Summable (fun e => edgeCoeff e * V e) :=
    hs4.of_nonneg_of_le (fun e => mul_nonneg (edgeCoeff_pos e).le (hVnn e))
      (fun e => mul_le_mul_of_nonneg_left (hVle e) (edgeCoeff_pos e).le)
  have hsI : Summable (fun e => edgeCoeff e * I e) :=
    hsV.of_nonneg_of_le (fun e => mul_nonneg (edgeCoeff_pos e).le (hInn e))
      (fun e => mul_le_mul_of_nonneg_left (hIV e) (edgeCoeff_pos e).le)
  have hsumV : ∑' e, edgeCoeff e * V e = τf m := by
    have := hVP.variation_identity 0 (τf m) le_rfl hτm.1 hτm.2
    rw [sub_zero] at this
    exact this.symm
  have hsumI : ∑' e, edgeCoeff e * I e = τf m := (hτ m).symm
  have hzero : HasSum (fun e => edgeCoeff e * V e - edgeCoeff e * I e) 0 := by
    have := hsV.hasSum.sub hsI.hasSum
    rwa [hsumV, hsumI, sub_self] at this
  have hfun := (hasSum_zero_iff_of_nonneg (fun e =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hIV e) (edgeCoeff_pos e).le))).mp hzero
  have := congrFun hfun e
  simp only [Pi.zero_apply, ← mul_sub] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (edgeCoeff_pos e).ne'
  · exact (sub_eq_zero.mp h)

end AhlbergHoffman.A2.PartB.CornerFlux
