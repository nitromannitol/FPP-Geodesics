/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Edge
public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Barrier
public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Order
public import AhlbergHoffman.A2.PartB.TransferAux.Trap

/-!
# Interior tight rays at a closure parameter (fixed-barrier argument)

For a parameter `t` in the closed selected set and strictly inside `(0, L)`, two selected ends
with parameters on either side of `t` are replaced, at the given root, by interior rays
below and above them (inward density and cofinality). Geodesics from the root towards the
selected rays with parameters near `t` have prefix limits trapped between those barriers and
calibrated by the corresponding coordinates; a prefix limit of these rays is interior and
calibrated by the coordinate at `t`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

theorem exists_interiorTightRay_of_param (hω : IsMetricConfig ω)
    (hA : ∀ y, Ga ω y ∈ rays ω y) (hB : ∀ y, Gb ω y ∈ rays ω y)
    (hcA : ∀ y z, Coalesce (Ga ω y) (Ga ω z)) (hcB : ∀ y z, Coalesce (Gb ω y) (Gb ω z))
    (hinw : InwardAt ω Ga Gb) (hcof : CofinalAt ω Ga Gb)
    (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (htcl : t ∈ closure (Set.range τ)) (ht : t ∈ Set.Ioo 0 L) (x : Vertex) :
    ∃ g, Interior Ga Gb ω x g ∧ TightFor ω (B t) g := by
  obtain ⟨i, j, hi, hj, hij⟩ := hp.exists_selected_brackets ht
  have hσr : ∀ n, σ n ∈ rays ω (σ n 0) := fun n => (hp.selected_interior n).2.1
  have hσo : ∀ n, EndsCCW (Ga ω (σ n 0)) (σ n) (Gb ω (σ n 0)) :=
    fun n => (hp.selected_interior n).2.2
  obtain ⟨Lx, hLr, hLo, hLsi⟩ := exists_lower_barrier hinw hcof x (hσr i) (hσo i)
  obtain ⟨Hx, hHr, hHo, hHsj⟩ := exists_upper_barrier hinw hcof x (hσr j) (hσo j)
  have hxo : ∀ n, EndsCCW (Ga ω x) (σ n) (Gb ω x) := fun n =>
    endsCCW_boundary_transfer hω hA hB hcA hcB (hσr n) x (hσo n)
  have hord : ∀ n, τ i < τ n → τ n < τ j → EndsCCW Lx (σ n) Hx ∧
      EndsCCW Hx (Gb ω x) Lx ∧ EndsCCW (Ga ω x) Lx Hx := by
    intro n h1 h2
    have e1 := (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := σ i) (k := σ n)
      (hcA 0 x)).1 (hp.selected_order i n h1)
    have e2 := (AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux (h := σ n) (k := σ j)
      (hcA 0 x)).1 (hp.selected_order n j h2)
    exact barrier_orders hLsi hHsj hHo (hxo j) e1 e2
  -- parameters near `t`
  have hδ : 0 < min (t - τ i) (τ j - t) := lt_min (by linarith) (by linarith)
  have hex : ∀ l : ℕ, ∃ n, |τ n - t| < min (min (t - τ i) (τ j - t)) (1 / ((l : ℝ) + 1)) := by
    intro l
    rw [Metric.mem_closure_iff] at htcl
    obtain ⟨b, ⟨n, rfl⟩, hb⟩ := htcl _ (lt_min hδ (by positivity : (0 : ℝ) < 1 / ((l : ℝ) + 1)))
    exact ⟨n, by rwa [Real.dist_eq, abs_sub_comm] at hb⟩
  choose nseq hn using hex
  have hnear : ∀ l, |τ (nseq l) - t| < 1 / ((l : ℝ) + 1) := fun l => (hn l).trans_le (min_le_right _ _)
  have hbr : ∀ l, τ i < τ (nseq l) ∧ τ (nseq l) < τ j := by
    intro l
    have h1 := (abs_lt.1 ((hn l).trans_le (min_le_left _ _)))
    have h2 := min_le_left (t - τ i) (τ j - t)
    have h3 := min_le_right (t - τ i) (τ j - t)
    constructor <;> linarith [h1.1, h1.2]
  have hLH : EndsCCW (Ga ω x) Lx Hx := (hord (nseq 0) (hbr 0).1 (hbr 0).2).2.2
  have hkex : ∀ l, ∃ k : Ray, k ∈ rays ω x ∧
      (Coalesce k Lx ∨ Coalesce k Hx ∨ EndsCCW Lx k Hx) ∧
      ∀ m, B (τ (nseq l)) (k m) (k (m + 1)) = (passageTime ω (k m) (k (m + 1)) : ℝ) := by
    intro l
    obtain ⟨hord1, hord2, -⟩ := hord (nseq l) (hbr l).1 (hbr l).2
    obtain ⟨k, hk⟩ := CornerAux.exists_geodesicPrefixLimit hω (hσr (nseq l)) (x := x)
    exact ⟨k, Transfer.mem_rays_of_prefixLimit hk,
      Transfer.prefixLimit_in_endInterval hω hLr hHr hord2 (hσr _) hord1 hk,
      fun m => busemann_tight_of_prefixLimit (hp.isBusemann_selected _) hk m⟩
  choose ks hksr hksI hksT using hkex
  obtain ⟨k, hkr, q, hq, hlim⟩ := exists_tendsto_subseq_rays ω ks hksr
  have hnot : ¬ EndsCCW Lx Hx k :=
    not_endsCCW_of_limit_of_mem_Icc hω hLr hHr hkr (fun l => hksr (q l)) hlim
      (fun l => hksI (q l))
  have hmem := mem_Icc_of_not_endsCCW hω hLr hHr hkr hLH.distinct.2.1 hnot
  refine ⟨k, ⟨hkr, endsCCW_of_mem_Icc hLo hHo hLH hmem⟩, ?_, ?_⟩
  · have h0 : k 0 = x := hkr.1
    rw [h0]
    exact hkr
  intro m
  obtain ⟨hadj, -⟩ := hkr.2
  have ht' : t ∈ Set.Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have hs_mem : ∀ l, τ (nseq (q l)) ∈ Set.Icc 0 L := fun l =>
    ⟨(hp.selected_interior _).1.1.le, (hp.selected_interior _).1.2.le⟩
  have hst : Tendsto (fun l => τ (nseq (q l))) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun l => dist_nonneg) (fun l => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    refine (hnear (q l)).le.trans ?_
    have : (l : ℝ) ≤ q l := by exact_mod_cast hq.id_le l
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hconv := tendsto_adj_of_tendsto hp (hadj m) hs_mem ht' hst
  have hev : ∀ᶠ l in atTop, B (τ (nseq (q l))) (k m) (k (m + 1)) =
      (passageTime ω (k m) (k (m + 1)) : ℝ) := by
    filter_upwards [eventually_agreeUpTo_of_tendsto hlim (m + 1)] with l hl
    have e0 : ks (q l) m = k m := hl m (by omega)
    have e1 : ks (q l) (m + 1) = k (m + 1) := hl (m + 1) le_rfl
    have := hksT (q l) m
    rwa [e0, e1] at this
  exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr' (hev.mono fun l h => h.symm))

end AhlbergHoffman.A2.PartB.CornerFlux
