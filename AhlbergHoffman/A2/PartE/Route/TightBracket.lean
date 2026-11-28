/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Edge
public import AhlbergHoffman.A2.PartB.TransferAux.Trap
public import AhlbergHoffman.A2.PartE.Route.RayArcs

/-!
# The bracket lemma: a tight ray in a bracket of two all-root ends

This is the fixed-barrier argument of `PartB.CornerFlux.exists_interiorTightRay_of_param` with the
barriers `F, F'` given instead of constructed from inward density and cofinality: the barriers are
compared with the selected rays in the cut order `⪯` at `end(G_a)`, the prefix limits of the geodesics
towards selected rays with parameters near `t` are trapped in the arc `[F, F']`, and a prefix cluster
point of these limits is `B t`-tight and, by the closedness of the arc, lies in the `⪯`-interval.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.CornerFlux

namespace AhlbergHoffman.A2.PartE

/-- S1: a tight ray from `x` in a bracket of two all-root ends around the parameter. -/
theorem exists_tightRay_in_bracket {Ga Gb : Config → Vertex → Ray} {ω : Config}
    (hω : IsMetricConfig ω)
    (hcB : ∀ y z, Coalesce (Gb ω y) (Gb ω z))
    {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray}
    {Ba Bb : Cocycle} (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (htcl : t ∈ closure (Set.range τ)) (ht : t ∈ Set.Ioo 0 L)
    {x : Vertex} {F F' : Ray} (hF : F ∈ rays ω x) (hF' : F' ∈ rays ω x)
    (hF'b : EndsCCW (Ga ω 0) F' (Gb ω 0))
    {i j : ℕ} (hi : τ i < t) (hj : t < τ j)
    (hFi : PartD.EndsLE (Ga ω 0) F (σ i)) (hjF' : PartD.EndsLE (Ga ω 0) (σ j) F') :
    ∃ k, k ∈ rays ω x ∧ PartD.EndsLE (Ga ω 0) F k ∧ PartD.EndsLE (Ga ω 0) k F' ∧
      TightFor ω (B t) k := by
  have hσr : ∀ n, σ n ∈ rays ω (σ n 0) := fun n => (hp.selected_interior n).2.1
  -- the barriers are strictly separated by every selected ray with parameter in between
  have hord : ∀ n, τ i < τ n → τ n < τ j →
      PartD.EndsLT (Ga ω 0) F (σ n) ∧ PartD.EndsLT (Ga ω 0) (σ n) F' := by
    intro n h1 h2
    refine ⟨hFi.trans_endsLT (Or.inr (hp.selected_order i n h1)), ?_⟩
    exact endsLT_trans_endsLE (Or.inr (hp.selected_order n j h2)) hjF'
  -- parameters near `t`
  have hδ : 0 < min (t - τ i) (τ j - t) := lt_min (by linarith) (by linarith)
  have hex : ∀ l : ℕ, ∃ n,
      |τ n - t| < min (min (t - τ i) (τ j - t)) (1 / ((l : ℝ) + 1)) := by
    intro l
    rw [Metric.mem_closure_iff] at htcl
    obtain ⟨b, ⟨n, rfl⟩, hb⟩ := htcl _ (lt_min hδ (by positivity : (0 : ℝ) < 1 / ((l : ℝ) + 1)))
    exact ⟨n, by rwa [Real.dist_eq, abs_sub_comm] at hb⟩
  choose nseq hn using hex
  have hnear : ∀ l, |τ (nseq l) - t| < 1 / ((l : ℝ) + 1) :=
    fun l => (hn l).trans_le (min_le_right _ _)
  have hbr : ∀ l, τ i < τ (nseq l) ∧ τ (nseq l) < τ j := by
    intro l
    have h1 := (abs_lt.1 ((hn l).trans_le (min_le_left _ _)))
    have h2 := min_le_left (t - τ i) (τ j - t)
    have h3 := min_le_right (t - τ i) (τ j - t)
    constructor <;> linarith [h1.1, h1.2]
  have hLT : PartD.EndsLT (Ga ω 0) F F' :=
    (hord (nseq 0) (hbr 0).1 (hbr 0).2).1.endsLE.trans_endsLT (hord (nseq 0) (hbr 0).1 (hbr 0).2).2
  have hext : EndsCCW F' (Gb ω x) F :=
    PartD.flowOrd_second (hcB 0 x) (rayArcs_ccw_exterior hLT hF'b)
  have hne : F ≠ F' :=
    (rayArcs_ccw_of_endsLT_endsLT (hord (nseq 0) (hbr 0).1 (hbr 0).2).1
      (hord (nseq 0) (hbr 0).1 (hbr 0).2).2).left_ne_right
  have hkex : ∀ l, ∃ k : Ray, k ∈ rays ω x ∧
      (Coalesce k F ∨ Coalesce k F' ∨ EndsCCW F k F') ∧
      ∀ m, B (τ (nseq l)) (k m) (k (m + 1)) = (passageTime ω (k m) (k (m + 1)) : ℝ) := by
    intro l
    obtain ⟨h1, h2⟩ := hord (nseq l) (hbr l).1 (hbr l).2
    obtain ⟨k, hk⟩ := PartB.CornerAux.exists_geodesicPrefixLimit hω (hσr (nseq l)) (x := x)
    exact ⟨k, PartB.Transfer.mem_rays_of_prefixLimit hk,
      PartB.Transfer.prefixLimit_in_endInterval hω hF hF' hext (hσr _)
        (rayArcs_ccw_of_endsLT_endsLT h1 h2) hk,
      fun m => busemann_tight_of_prefixLimit (hp.isBusemann_selected _) hk m⟩
  choose ks hksr hksI hksT using hkex
  obtain ⟨k, hkr, q, hq, hlim⟩ := exists_tendsto_subseq_rays ω ks hksr
  have hkarc : k ∈ {k | k ∈ rays ω x ∧ (Coalesce k F ∨ Coalesce k F' ∨ EndsCCW F k F')} :=
    (isClosed_arc hω hF hF' hne).mem_of_tendsto hlim
      (Eventually.of_forall fun l => ⟨hksr (q l), hksI (q l)⟩)
  have hkle := (rayArcs_endsLE_interval_iff hLT.endsLE).2 hkarc.2
  refine ⟨k, hkr, hkle.1, hkle.2, ?_, ?_⟩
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

end AhlbergHoffman.A2.PartE
