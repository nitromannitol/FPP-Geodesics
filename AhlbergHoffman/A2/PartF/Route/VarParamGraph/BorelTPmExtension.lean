/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelTPmClosed

/-! # Measurability of continuous extensions on closed sets and affine gaps -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.VarParamGraphAux

/-- Evaluate a continuous extension at a measurable point of the closed set,
using the first member of the generating sequence within each tolerance. -/
theorem measurable_eval_on_closure {α : Type*} [MeasurableSpace α]
    {v : ℕ → α → ℝ} (hv : ∀ k, Measurable (v k)) {f : α → ℝ → ℝ}
    (hf : ∀ k, Measurable (fun p => f p (v k p)))
    (hc : ∀ p, ContinuousOn (f p) (closure (range (fun k => v k p))))
    {t : α → ℝ} (ht : Measurable t)
    (hmem : ∀ p, t p ∈ closure (range (fun k => v k p))) :
    Measurable (fun p => f p (t p)) := by
  classical
  have hex (n : ℕ) (p : α) : ∃ k, dist (v k p) (t p) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨s, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hmem p)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨k, by simpa only [dist_comm] using hk⟩
  let k (n : ℕ) (p : α) := Nat.find (hex n p)
  have hkm (n : ℕ) : Measurable (fun p => f p (v (k n p) p)) :=
    Measurable.find hf (fun j => measurableSet_lt ((hv j).dist ht) measurable_const) (hex n)
  apply measurable_of_tendsto_metrizable hkm
  apply tendsto_pi_nhds.mpr
  intro p
  have hvlim : Tendsto (fun n => v (k n p) p) atTop (𝓝 (t p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (Nat.find_spec (hex n p)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact (hc p _ (hmem p)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hvlim,
      Eventually.of_forall fun n => subset_closure (mem_range_self (k n p))⟩)

/-- Extremal nodes around a point of an interval, including the empty gap. -/
theorem adjacent_nodes_properties {K : Set ℝ} (hK : IsClosed K) {L t : ℝ}
    (hsub : K ⊆ Icc 0 L) (h0 : 0 ∈ K) (hL : L ∈ K) (ht : t ∈ Icc 0 L) :
    let l := sSup (K ∩ Icc 0 t)
    let r := sInf (K ∩ Icc t L)
    l ∈ K ∧ r ∈ K ∧ l ≤ t ∧ t ≤ r ∧
      (l = r → t = l) ∧ (l < r → Ioo l r ⊆ Ioo 0 L \ K) := by
  dsimp only
  have hnlo : (K ∩ Icc 0 t).Nonempty := ⟨0, h0, le_rfl, ht.1⟩
  have hnhi : (K ∩ Icc t L).Nonempty := ⟨L, hL, ht.2, le_rfl⟩
  have hlo := (isCompact_Icc.inter_left hK).sSup_mem hnlo
  have hhi := (isCompact_Icc.inter_left hK).sInf_mem hnhi
  refine ⟨hlo.1, hhi.1, hlo.2.2, hhi.2.1, ?_, ?_⟩
  · intro he
    exact le_antisymm (he ▸ hhi.2.1) hlo.2.2
  · intro hlr s hs
    refine ⟨⟨lt_of_le_of_lt hlo.2.1 hs.1, lt_of_lt_of_le hs.2 hhi.2.2⟩, ?_⟩
    intro hsk
    by_cases hst : s ≤ t
    · have hle := le_csSup (isCompact_Icc.inter_left hK).bddAbove
        (show s ∈ K ∩ Icc 0 t from ⟨hsk, (hsub hsk).1, hst⟩)
      exact (not_lt_of_ge hle) hs.1
    · have hle := csInf_le (isCompact_Icc.inter_left hK).bddBelow
        (show s ∈ K ∩ Icc t L from ⟨hsk, (not_le.mp hst).le, (hsub hsk).2⟩)
      exact (not_lt_of_ge hle) hs.2

/-- Affine interpolation on the gaps preserves joint measurability of a
continuous extension specified on a measurably generated closed set. -/
theorem measurable_eval_affine_extension {α : Type*} [MeasurableSpace α]
    {v : ℕ → α → ℝ} (hv : ∀ k, Measurable (v k)) {f : α → ℝ → ℝ}
    (hf : ∀ k, Measurable (fun p => f p (v k p)))
    (hc : ∀ p, ContinuousOn (f p) (closure (range (fun k => v k p))))
    {L t : α → ℝ} (hLm : Measurable L) (htm : Measurable t)
    (hsub : ∀ p, closure (range (fun k => v k p)) ⊆ Icc 0 (L p))
    (h0 : ∀ p, 0 ∈ closure (range (fun k => v k p)))
    (hL : ∀ p, L p ∈ closure (range (fun k => v k p)))
    (ht : ∀ p, t p ∈ Icc 0 (L p))
    (haff : ∀ p l r, l ∈ closure (range (fun k => v k p)) →
      r ∈ closure (range (fun k => v k p)) → l < r →
      Ioo l r ⊆ Ioo 0 (L p) \ closure (range (fun k => v k p)) →
      ∀ u ∈ Icc l r, f p u = (r - u) / (r - l) * f p l + (u - l) / (r - l) * f p r) :
    Measurable (fun p => f p (t p)) := by
  classical
  let K (p : α) := closure (range (fun k => v k p))
  let l (p : α) := sSup (K p ∩ Icc 0 (t p))
  let r (p : α) := sInf (K p ∩ Icc (t p) (L p))
  have hp (p : α) := adjacent_nodes_properties isClosed_closure (hsub p) (h0 p) (hL p) (ht p)
  have hlm : Measurable l := measurable_sSup_closure_range_inter_Icc hv measurable_const htm
    (fun p => ⟨0, h0 p, le_rfl, (ht p).1⟩)
  have hrm : Measurable r := measurable_sInf_closure_range_inter_Icc hv htm hLm
    (fun p => ⟨L p, hL p, (ht p).2, le_rfl⟩)
  have hfl := measurable_eval_on_closure hv hf hc hlm (fun p => (hp p).1)
  have hfr := measurable_eval_on_closure hv hf hc hrm (fun p => (hp p).2.1)
  have hm : Measurable (fun p => if l p = r p then f p (l p) else
      (r p - t p) / (r p - l p) * f p (l p) + (t p - l p) / (r p - l p) * f p (r p)) :=
    Measurable.ite (measurableSet_eq_fun hlm hrm) hfl
      ((((hrm.sub htm).div (hrm.sub hlm)).mul hfl).add
        (((htm.sub hlm).div (hrm.sub hlm)).mul hfr))
  convert hm using 1
  funext p
  split_ifs with he
  · exact congrArg (f p) ((hp p).2.2.2.2.1 he)
  · have hlr : l p < r p := lt_of_le_of_ne ((hp p).2.2.1.trans (hp p).2.2.2.1) he
    exact haff p (l p) (r p) (hp p).1 (hp p).2.1 hlr
      ((hp p).2.2.2.2.2 hlr) (t p) ⟨(hp p).2.2.1, (hp p).2.2.2.1⟩

end AhlbergHoffman.A2.PartF.VarParamGraphAux
