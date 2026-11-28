/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartE.Core.Param
public import AhlbergHoffman.A2.PartE.Route.CovK
public import AhlbergHoffman.A2.PartE.Route.CovD
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovFields
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IndexedParameter
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.IntegralVariation

/-!
# Covariance of the variation parametrization

Proofs of the seven covariance statements of the parametrization lemma, from `Route/CovK.lean` and `Route/CovD.lean`.

* `covVC_eVariationOn_eq_indexed`: at one environment the variation of an edge coordinate on `[0, τ n]` is the chain
  variation of the node cocycles along the real rank table (with equality).
* `covVC_param_eq_indexed`: `τ n` is the chain variation parameter of the table.
* `ae_eVariationOn_le_indexedVariation_route`, `ae_tau_eq_indexedVariationParam_route`,
  `ae_rParam_tau_match_route`, `ae_nodes_covariant_route`, `ae_rParam_comp_route`,
  `ae_rParam_mem_goodTimes_route`, `ae_goodTimes_covariant_route`: the seven statements.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-! ### The rank table at one environment -/

section Pointwise

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {D : VarData}

/-- No selected ray is the first in the end order: the parameters accumulate at `0`. -/
theorem covVC_rank_pos (hV : CovVarPath Ga Gb D ω) (n : ℕ) :
    0 < endRank (Ga ω 0) (D.σ ω) (D.σ ω n) := by
  have hmem := hV.lower_param_mem
  rw [mem_closure_iff] at hmem
  obtain ⟨x, hlt, i, rfl⟩ := hmem (Iio (D.τ ω n)) isOpen_Iio (hV.selected_interior n).1.1
  exact endRank_pos_of_endsCCW (hV.selected_order i n hlt)

/-- The rank is strictly increasing along the parameters of the selected rays. -/
theorem covVC_rank_lt (hE : CovEnv Ga Gb D ω) {i j : ℕ} (h : D.τ ω i < D.τ ω j) :
    endRank (Ga ω 0) (D.σ ω) (D.σ ω i) < endRank (Ga ω 0) (D.σ ω) (D.σ ω j) :=
  (endRank_lt_iff_of_interior hE.metric hE.famA.1 hE.famA.2.1 hE.famB.2.1
    (fun n => (hE.path.selected_interior n).2) i j).mpr (hE.path.selected_order i j h)

/-- The real rank table is strictly increasing along the parameter table (with the two endpoints). -/
theorem covVC_table_rank_lt (hE : CovEnv Ga Gb D ω) {i j : ℕ}
    (h : withEndpoints 0 (D.L ω) (D.τ ω) i < withEndpoints 0 (D.L ω) (D.τ ω) j) :
    rankTable (Ga ω 0) (D.σ ω) i < rankTable (Ga ω 0) (D.σ ω) j := by
  have hV : CovVarPath Ga Gb D ω := hE.path
  have hpos := covVC_rank_pos hV
  have h2 := endRank_selected_lt_two (Ga ω 0) (D.σ ω)
  have hL := hV.length_pos
  have hτ := fun k => (hV.selected_interior k).1
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [rankTable, withEndpoints] at h ⊢
  all_goals first
    | exact absurd h (lt_irrefl _)
    | exact zero_lt_two
    | exact hpos _
    | exact h2 _
    | exact covVC_rank_lt hE h
    | (exfalso; linarith [hL])
    | (exfalso; linarith [(hτ i).1])
    | (exfalso; linarith [(hτ j).2])

/-- The parameter table is weakly increasing along the rank table. -/
theorem covVC_table_param_le (hE : CovEnv Ga Gb D ω) {i j : ℕ}
    (h : rankTable (Ga ω 0) (D.σ ω) i ≤ rankTable (Ga ω 0) (D.σ ω) j) :
    withEndpoints 0 (D.L ω) (D.τ ω) i ≤ withEndpoints 0 (D.L ω) (D.τ ω) j := by
  by_contra hcon
  exact absurd (covVC_table_rank_lt hE (not_le.mp hcon)) (not_lt.mpr h)

theorem covVC_rank_nonneg (E : Ray) (σ : ℕ → Ray) (i : ℕ) : 0 ≤ rankTable E σ i := by
  rcases i with _ | _ | i
  · exact le_rfl
  · exact zero_le_two
  · exact endRank_nonneg _ _ _

/-- The variation of an edge coordinate, at one environment, with equality. -/
theorem covVC_eVariationOn_eq_indexed (hE : CovEnv Ga Gb D ω) (e : EdgeIndex) (n : ℕ) :
    eVariationOn (fun r => edgeValue (D.b ω r) e) (Icc 0 (D.τ ω n)) =
      indexedVariation (rankTable (Ga ω 0) (D.σ ω))
        (fun k => edgeValue
          (withEndpoints (D.b ω 0) (D.b ω (D.L ω)) (fun j => D.b ω (D.τ ω j)) k) e)
        0 (rankTable (Ga ω 0) (D.σ ω) (n + 2)) := by
  classical
  have hV : CovVarPath Ga Gb D ω := hE.path
  have hmono : ∀ i j, rankTable (Ga ω 0) (D.σ ω) i ≤ rankTable (Ga ω 0) (D.σ ω) j →
      withEndpoints 0 (D.L ω) (D.τ ω) i ≤ withEndpoints 0 (D.L ω) (D.τ ω) j :=
    fun i j h => covVC_table_param_le hE h
  have hlt : ∀ i j, withEndpoints 0 (D.L ω) (D.τ ω) i < withEndpoints 0 (D.L ω) (D.τ ω) j →
      rankTable (Ga ω 0) (D.σ ω) i < rankTable (Ga ω 0) (D.σ ω) j :=
    fun i j h => covVC_table_rank_lt hE h
  -- the coordinate as a function of the rank
  let Fr : ℝ → ℝ := fun r =>
    if h : ∃ i, rankTable (Ga ω 0) (D.σ ω) i = r then
      edgeValue (D.b ω (withEndpoints 0 (D.L ω) (D.τ ω) (Classical.choose h))) e else 0
  have hFr : ∀ i, Fr (rankTable (Ga ω 0) (D.σ ω) i) =
      edgeValue (D.b ω (withEndpoints 0 (D.L ω) (D.τ ω) i)) e := by
    intro i
    have h : ∃ j, rankTable (Ga ω 0) (D.σ ω) j = rankTable (Ga ω 0) (D.σ ω) i := ⟨i, rfl⟩
    have hc := Classical.choose_spec h
    have hT : withEndpoints 0 (D.L ω) (D.τ ω) (Classical.choose h) =
        withEndpoints 0 (D.L ω) (D.τ ω) i := le_antisymm (hmono _ _ hc.le) (hmono _ _ hc.ge)
    simp only [Fr, dite_eq_left h, hT]
  have hC : ∀ k, edgeValue
      (withEndpoints (D.b ω 0) (D.b ω (D.L ω)) (fun j => D.b ω (D.τ ω j)) k) e =
        edgeValue (D.b ω (withEndpoints 0 (D.L ω) (D.τ ω) k)) e := by
    intro k
    rcases k with _ | _ | k <;> rfl
  have hset : insert (0 : ℝ) (range (D.τ ω)) ∩ Iic (D.τ ω n) =
      range (withEndpoints 0 (D.L ω) (D.τ ω)) ∩ Iic (D.τ ω n) := by
    ext s
    constructor
    · rintro ⟨hs | ⟨k, rfl⟩, hle⟩
      · exact ⟨⟨0, hs.symm⟩, hle⟩
      · exact ⟨⟨k + 2, rfl⟩, hle⟩
    · rintro ⟨⟨i, rfl⟩, hle⟩
      rcases i with _ | _ | k
      · exact ⟨Or.inl rfl, hle⟩
      · exact absurd hle (not_le.mpr (hV.selected_interior n).1.2)
      · exact ⟨Or.inr ⟨k, rfl⟩, hle⟩
  have hIcc : range (rankTable (Ga ω 0) (D.σ ω)) ∩ Icc 0 (rankTable (Ga ω 0) (D.σ ω) (n + 2)) =
      range (rankTable (Ga ω 0) (D.σ ω)) ∩ Iic (rankTable (Ga ω 0) (D.σ ω) (n + 2)) := by
    ext s
    constructor
    · rintro ⟨hs, -, hle⟩
      exact ⟨hs, hle⟩
    · rintro ⟨⟨i, rfl⟩, hle⟩
      exact ⟨⟨i, rfl⟩, covVC_rank_nonneg _ _ i, hle⟩
  have hrank := indexedVariation_eq_eVariationOn (q := rankTable (Ga ω 0) (D.σ ω))
    (C := fun k => edgeValue
      (withEndpoints (D.b ω 0) (D.b ω (D.L ω)) (fun j => D.b ω (D.τ ω j)) k) e) (F := Fr)
    (fun i => (hFr i).trans (hC i).symm) 0 (rankTable (Ga ω 0) (D.σ ω) (n + 2))
  rw [hrank, hIcc, covK_eVariationOn_Icc_eq_nodes hV e (Or.inr ⟨n, rfl⟩), hset]
  refine covK_eVariationOn_eq_of_rel
    (R := fun s s' => ∃ i, withEndpoints 0 (D.L ω) (D.τ ω) i = s ∧
      rankTable (Ga ω 0) (D.σ ω) i = s') ?_ ?_ ?_ ?_ ?_
    (⟨n + 2, rfl⟩ : D.τ ω n ∈ range (withEndpoints 0 (D.L ω) (D.τ ω)))
    (⟨n + 2, rfl⟩ : rankTable (Ga ω 0) (D.σ ω) (n + 2) ∈
      range (rankTable (Ga ω 0) (D.σ ω)))
    ⟨n + 2, rfl, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, i, rfl, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, i, rfl, rfl⟩
  · rintro s₁ s₁' s₂ s₂' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ h
    exact (hlt i j h).le
  · rintro s₁ s₁' s₂ s₂' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ h
    exact hmono i j h.le
  · rintro s s' ⟨i, rfl, rfl⟩
    exact (hFr i).symm

/-- The chain variation parameter, at one environment. -/
theorem covVC_param_eq_indexed (hE : CovEnv Ga Gb D ω) (n : ℕ) :
    D.τ ω n = indexedVariationParam (rankTable (Ga ω 0) (D.σ ω))
      (withEndpoints (D.b ω 0) (D.b ω (D.L ω)) (fun k => D.b ω (D.τ ω k))) 0
      (rankTable (Ga ω 0) (D.σ ω) (n + 2)) := by
  have hV : CovVarPath Ga Gb D ω := hE.path
  have hτn : D.τ ω n ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self (hV.selected_interior n).1
  have hid := hV.variation_identity 0 (D.τ ω n) le_rfl hτn.1 hτn.2
  rw [sub_zero] at hid
  refine hid.trans ?_
  unfold indexedVariationParam
  refine tsum_congr fun e => ?_
  congr 1
  rw [← covVC_eVariationOn_eq_indexed hE e n,
    eVariationOn_eq_integral_abs_deriv hτn.1
      ((hV.lipschitzOn_edge e).mono (Icc_subset_Icc le_rfl hτn.2)),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hτn.1 (fun r _ => abs_nonneg _))]

end Pointwise

/-! ### The almost sure environments -/

/-- Almost surely the environment carries the fields of `CovEnv`. -/
theorem covVC_ae_covEnv (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCoalescingFamily P Ga) (hGb : IsCoalescingFamily P Gb)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, CovEnv Ga Gb D ω := by
  filter_upwards [covK_ae_covEnv_shifts P hP hGa hGb hD] with ω h
  simpa only [latticeShift_zero] using h 0

/-! ### The seven covariance statements -/

theorem ae_eVariationOn_le_indexedVariation_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (e : EdgeIndex),
      eVariationOn (fun r => edgeValue (D.b ω r) e) (Icc 0 (D.τ ω n)) ≤
        indexedVariation (rankTable (Ga ω 0) (D.σ ω))
          (fun k => edgeValue
            (withEndpoints (D.b ω 0) (D.b ω (D.L ω)) (fun j => D.b ω (D.τ ω j)) k) e)
          0 (rankTable (Ga ω 0) (D.σ ω) (n + 2)) := by
  filter_upwards [covVC_ae_covEnv P hP hGa.1 hGb.1 hD] with ω hE n e
  exact (covVC_eVariationOn_eq_indexed hE e n).le

theorem ae_tau_eq_indexedVariationParam_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, D.τ ω n =
      indexedVariationParam (rankTable (Ga ω 0) (D.σ ω))
        (withEndpoints (D.b ω 0) (D.b ω (D.L ω)) (fun k => D.b ω (D.τ ω k))) 0
        (rankTable (Ga ω 0) (D.σ ω) (n + 2)) := by
  filter_upwards [covVC_ae_covEnv P hP hGa.1 hGb.1 hD] with ω hE n
  exact covVC_param_eq_indexed hE n

theorem ae_rParam_tau_match_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ n m : ℕ, (fun k => D.σ (latticeShift z ω) m k + z) = D.σ ω n →
      rParam D.L D.b ω z (D.τ ω n) = D.τ (latticeShift z ω) m := by
  filter_upwards [covK_ae_covEnv_shifts P hP hGa.1 hGb.1 hD] with ω h n m hnm
  have hE : CovEnv Ga Gb D ω := by simpa only [latticeShift_zero] using h 0
  exact (covK_param_eq_of_match hE (h z) (hD.covariant_rays z ω) hnm).symm

theorem ae_nodes_covariant_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) (z : Vertex) :
    ∀ᵐ ω ∂P, rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω) := by
  filter_upwards [covK_ae_nodes_covariant_forall P hP hGa.1 hGb.1 hD] with ω h
  exact h z

theorem ae_rParam_comp_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (z w : Vertex) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 (D.L ω),
      rParam D.L D.b (latticeShift z ω) w (rParam D.L D.b ω z t) = rParam D.L D.b ω (z + w) t := by
  filter_upwards [covK_ae_pathEnv_shifts hP.ergodic.1 hD] with ω h t ht
  have hE : CovPathEnv Ga Gb D ω := by simpa only [latticeShift_zero] using h 0
  have hE' := h z
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simp only [rParam_zero]
  · rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      have hz := (hE.shift z).2.1
      have hw := (hE'.shift w).2.1
      have hzw := (hE.shift (z + w)).2.1
      rw [hz, hw, hzw, latticeShift_latticeShift]
    · exact covD_comp hD.family.deriv_measurable hE hE' w ⟨h0, h1⟩

theorem ae_rParam_mem_goodTimes_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ t ∈ D.goodTimes ω, rParam D.L D.b ω z t ∈ D.goodTimes (latticeShift z ω) := by
  filter_upwards [covK_ae_pathEnv_shifts hP.ergodic.1 hD] with ω h t ht
  have hE : CovPathEnv Ga Gb D ω := by simpa only [latticeShift_zero] using h 0
  exact covD_image_subset hD.family.deriv_measurable hE (h z) ⟨t, ht, rfl⟩

theorem ae_goodTimes_covariant_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (z : Vertex) :
    ∀ᵐ ω ∂P, rParam D.L D.b ω z '' D.goodTimes ω = D.goodTimes (latticeShift z ω) := by
  filter_upwards [covD_ae_goodTimes_covariant_forall hP.ergodic.1 hD] with ω h
  exact h z

end AhlbergHoffman.A2.PartE
