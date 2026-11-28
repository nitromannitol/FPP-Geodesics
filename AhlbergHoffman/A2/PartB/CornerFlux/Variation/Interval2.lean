/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Completion
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.EndpointVariation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Interval

/-! # The cumulative-variation identity on the closed parameter set -/

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

section ClosureIdentity

variable {B : ℝ → Cocycle} {s : Set ℝ} {M : EdgeIndex → ℝ} {F : ℝ → Cocycle} {a : ℝ}

/-- The cumulative variation of the completed table, taken on the closure of the
parameter image, is the identity on that closure. -/
theorem variationParam_closure_eq_self
    (hM : ∀ e, 0 ≤ M e)
    (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
    (hsum : Summable (fun e => edgeCoeff e * M e))
    (ha : a ∈ s) (hmin : ∀ x ∈ s, a ≤ x)
    (hFc : ∀ x y, Continuous (fun t => F t x y))
    (hvarK : ∀ x y, eVariationOn (fun t => F t x y) (closure (variationParam B s a '' s)) =
      eVariationOn (fun q => B q x y) s)
    (hvarI : ∀ x ∈ s, ∀ y ∈ s, ∀ u v,
      eVariationOn (fun t => F t u v)
        (variationParam B s a '' s ∩ Icc (variationParam B s a x) (variationParam B s a y)) =
        eVariationOn (fun q => B q u v) (s ∩ Icc x y))
    {y : ℝ} (hy : y ∈ closure (variationParam B s a '' s)) :
    variationParam F (closure (variationParam B s a '' s)) 0 y = y := by
  set P := variationParam B s a with hPdef
  set K := closure (P '' s) with hKdef
  have hPa : P a = 0 := variationParam_self B s a
  have hPmono : MonotoneOn P s := monotoneOn_variationParam hM hbound hsum ha
  have hPnn : ∀ x ∈ s, 0 ≤ P x := fun x hx => hPa ▸ hPmono ha hx (hmin x hx)
  have hbK : ∀ e, eVariationOn (fun q => edgeValue (F q) e) K ≤ ENNReal.ofReal (M e) :=
    fun e => (hvarK e.1 (edgeHead e)).le.trans (hbound e)
  have hKa : (0 : ℝ) ∈ K := subset_closure ⟨a, ha, hPa⟩
  have hBu {u : ℕ → ℝ} {y : ℝ} (hut : Tendsto u atTop (𝓝 y)) (e : EdgeIndex) :
      Tendsto (fun n => edgeValue (F (u n)) e) atTop (𝓝 (edgeValue (F y) e)) :=
    ((hFc e.1 (edgeHead e)).tendsto y).comp hut
  have hstep : ∀ x ∈ s, variationParam F K 0 (P x) = P x := by
    intro x hx
    have hsub : K ∩ Icc 0 (P x) ⊆ closure (P '' s ∩ Icc 0 (P x)) := by
      rintro t ⟨htK, ht0, htx⟩
      rcases htx.eq_or_lt with h | h
      · exact subset_closure ⟨⟨x, hx, h.symm⟩, ht0, htx⟩
      · rw [mem_closure_iff]
        intro U hU htU
        obtain ⟨z, hzU, hzP⟩ := mem_closure_iff.mp htK (U ∩ Iio (P x))
          (hU.inter isOpen_Iio) ⟨htU, h⟩
        obtain ⟨x', hx', hz⟩ := hzP
        exact ⟨z, hzU.1, ⟨x', hx', hz⟩, hz ▸ hPnn x' hx', hzU.2.le⟩
    conv_rhs => rw [hPdef, variationParam]
    rw [variationParam]
    apply tsum_congr
    intro e
    congr 1
    rw [variationOnFromTo.eq_of_le _ _ (hPnn x hx), variationOnFromTo.eq_of_le _ _ (hmin x hx)]
    congr 1
    have hv := hvarI a ha x hx e.1 (edgeHead e)
    rw [hPa] at hv
    change eVariationOn (fun t => F t e.1 (edgeHead e)) (K ∩ Icc 0 (P x)) =
      eVariationOn (fun q => B q e.1 (edgeHead e)) (s ∩ Icc a x)
    rw [← hv]
    apply le_antisymm
    · exact (eVariationOn.mono _ hsub).trans
        (eVariationOn_closure_le (hFc _ _).continuousOn)
    · exact eVariationOn.mono _ (inter_subset_inter_left _ subset_closure)
  by_cases hyA : y ∈ P '' s
  · obtain ⟨x, hx, rfl⟩ := hyA
    exact hstep x hx
  have hcl : y ∈ closure (P '' s ∩ Iio y) ∪ closure (P '' s ∩ Ioi y) := by
    have hsub : P '' s ⊆ (P '' s ∩ Iio y) ∪ (P '' s ∩ Ioi y) := fun t ht => by
      rcases lt_trichotomy t y with h | h | h
      · exact Or.inl ⟨ht, h⟩
      · exact (hyA (h ▸ ht)).elim
      · exact Or.inr ⟨ht, h⟩
    have := closure_mono hsub hy
    rwa [closure_union] at this
  rcases hcl with hl | hr
  · obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hl
    have hu' : ∀ n, u n ∈ K ∧ u n < y := fun n => ⟨subset_closure (hu n).1, (hu n).2⟩
    have h1 := tendsto_variationParam_at_upper (B := F) (s := K) (M := M) hM hbK hsum
      hKa hy hu' hut (hBu hut)
    have h2 : ∀ n, variationParam F K 0 (u n) = u n := fun n => by
      obtain ⟨x, hx, hxe⟩ := (hu n).1
      rw [← hxe]
      exact hstep x hx
    have h3 : Tendsto (fun n => variationParam F K 0 (u n)) atTop (𝓝 y) := by
      simp only [h2]
      exact hut
    exact tendsto_nhds_unique h1 h3
  · obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hr
    have hu' : ∀ n, u n ∈ K ∧ y < u n := fun n => ⟨subset_closure (hu n).1, (hu n).2⟩
    have h1 := tendsto_variationParam_right_zero (B := F) (s := K) (M := M) hM hbK hsum
      hu' hut (hBu hut)
    have hdiff : ∀ n, variationParam F K 0 (u n) =
        variationParam F K 0 y + variationParam F K y (u n) := fun n => by
      have := variationParam_sub hM hbK hsum hKa hy (hu' n).1
      change variationParam F K 0 (u n) - variationParam F K 0 y = variationParam F K y (u n)
        at this
      linarith only [this]
    have h2 : ∀ n, variationParam F K 0 (u n) = u n := fun n => by
      obtain ⟨x, hx, hxe⟩ := (hu n).1
      rw [← hxe]
      exact hstep x hx
    have h3 : Tendsto (fun n => variationParam F K 0 (u n)) atTop (𝓝 y) := by
      simp only [h2]
      exact hut
    have h4 : Tendsto (fun n => variationParam F K 0 (u n)) atTop
        (𝓝 (variationParam F K 0 y + 0)) := by
      simp only [hdiff]
      exact tendsto_const_nhds.add h1
    rw [add_zero] at h4
    exact tendsto_nhds_unique h4 h3

/-- The weighted interval identity for the affinely filled completion of a selected
cocycle table, on the whole closed parameter interval `[0, L]` with `L` the total
cumulative variation. -/
theorem weighted_identity_filled_completion
    (hM : ∀ e, 0 ≤ M e)
    (hbound : ∀ e, eVariationOn (fun q => edgeValue (B q) e) s ≤ ENNReal.ofReal (M e))
    (hsum : Summable (fun e => edgeCoeff e * M e))
    (ha : a ∈ s) {b : ℝ} (hb : b ∈ s) (hmin : ∀ x ∈ s, a ≤ x) (hmax : ∀ x ∈ s, x ≤ b)
    (hFc : ∀ x y, Continuous (fun t => F t x y))
    (hFedge : ∀ e, LipschitzOnWith
        ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩
        (fun t => edgeValue (F t) e) (closure (variationParam B s a '' s)))
    (hvarK : ∀ x y, eVariationOn (fun t => F t x y) (closure (variationParam B s a '' s)) =
      eVariationOn (fun q => B q x y) s)
    (hvarI : ∀ x ∈ s, ∀ y ∈ s, ∀ u v,
      eVariationOn (fun t => F t u v)
        (variationParam B s a '' s ∩ Icc (variationParam B s a x) (variationParam B s a y)) =
        eVariationOn (fun q => B q u v) (s ∩ Icc x y))
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hvL : v ≤ variationParam B s a b) :
    v - u = ∑' e : EdgeIndex, edgeCoeff e *
      ∫ r in u..v, |deriv (fun q => edgeValue
        (fillCocycle (closure (variationParam B s a '' s)) F 0 (variationParam B s a b) q) e) r| := by
  set P := variationParam B s a with hPdef
  set K := closure (P '' s) with hKdef
  have hPa : P a = 0 := variationParam_self B s a
  have hPmono : MonotoneOn P s := monotoneOn_variationParam hM hbound hsum ha
  have hKa : (0 : ℝ) ∈ K := subset_closure ⟨a, ha, hPa⟩
  have hKb : P b ∈ K := subset_closure ⟨b, hb, rfl⟩
  have hbK : ∀ e, eVariationOn (fun q => edgeValue (F q) e) K ≤ ENNReal.ofReal (M e) :=
    fun e => (hvarK e.1 (edgeHead e)).le.trans (hbound e)
  have hsub : K ⊆ Icc 0 (P b) := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hPa ▸ hPmono ha hx (hmin x hx), hPmono hx hb (hmax x hx)⟩
  have key := weighted_interval_identity (K := K) (L := P b) (f := fun e t => edgeValue (F t) e)
    isClosed_closure hKa hKb hsub
    (fun e => ne_of_lt ((hbK e).trans_lt ENNReal.ofReal_lt_top))
    hFedge
    (fun y _ => summable_weightedVariation hM hbK hsum 0 y)
    (fun y hy => (variationParam_closure_eq_self hM hbound hsum ha hmin hFc hvarK hvarI hy).symm)
    hu0 huv hvL
  rw [key]
  congr 1
  funext e
  have hfun : (fun q => edgeValue (fillCocycle K F 0 (P b) q) e) =
      fillScalar K (fun t => edgeValue (F t) e) 0 (P b) :=
    funext fun q => fillCocycle_apply K F 0 (P b) q e.1 (edgeHead e)
  rw [hfun]

end ClosureIdentity

end AhlbergHoffman.A2.PartB.CornerFlux
