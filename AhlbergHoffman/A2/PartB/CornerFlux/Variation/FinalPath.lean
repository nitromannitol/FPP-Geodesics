/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Interval2
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FillingBounds

/-! # The filled path of one environment is a variation path

Deterministic assembly: for one environment carrying the ranked selected data, the
affine filling of the continuous completion of the table is a `VariationPath`. -/

@[expose] public section

open Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The filled completion of the ranked table is a variation path, and it is the node
formula of the nodes `τ n = indexedVariationParam q D 0 (q n)`. -/
theorem variationPath_fill_of_ranked_data
    {P : MeasureTheory.Measure Config} {Ga Gb : Config → Vertex → Ray}
    (hfacts : GapFacts P Ga Gb) {ω : Config} (hω : IsMetricConfig ω)
    (hin : InwardAt ω Ga Gb) (hcof : CofinalAt ω Ga Gb) (hend : EndpointLimitAt ω Ga Gb)
    (hGa : ∀ x, Ga ω x ∈ rays ω x) (hGb : ∀ x, Gb ω x ∈ rays ω x)
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y)) (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    {σ : ℕ → Ray} {C : ℕ → Cocycle} {Ba Bb : Cocycle}
    (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n))
    (hdense : ∀ x g, Interior Ga Gb ω x g → ∀ m, ∃ n, σ n 0 = x ∧ AgreeUpTo (σ n) g m)
    (hC : ∀ n, IsBusemann ω (σ n) (C n))
    (hBa : IsBusemann ω (Ga ω 0) Ba) (hBb : IsBusemann ω (Gb ω 0) Bb)
    (hpos : ∀ n, 0 < endRank (Ga ω 0) σ (σ n))
    (hsum : Summable (fun e : EdgeIndex =>
      edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ)))
    {q : ℕ → ℝ} {D : ℕ → Cocycle}
    (hq : q = withEndpoints 0 2 (fun n => endRank (Ga ω 0) σ (σ n)))
    (hD : D = withEndpoints Ba Bb C) {F : ℝ → Cocycle}
    (hF : ∀ n, F (q n) = D n)
    (hFad : ∀ t ∈ Set.range q, Additive (F t) ∧ IsDominated ω (F t))
    (hFvar : ∀ x y, eVariationOn (fun t => F t x y) (Set.range q) ≤
      ENNReal.ofReal (4 * (passageTime ω x y : ℝ))) :
    ∃ F2 : ℝ → Cocycle,
      (∀ x y, ∃ C : ℝ≥0, LipschitzWith C (fun t => F2 t x y)) ∧
      (∀ n, F2 (indexedVariationParam q D 0 (q n)) = D n) ∧
      indexedVariationParam q D 0 (q 0) = 0 ∧
      indexedVariationParam q D 0 (q 1) = indexedVariationParam q D 0 2 ∧
      (∀ n, indexedVariationParam q D 0 (q n) ∈
        Icc 0 (indexedVariationParam q D 0 2)) ∧
      VariationPath ω Ga Gb (indexedVariationParam q D 0 2)
        (fun t => fillCocycle (closure (Set.range fun n => indexedVariationParam q D 0 (q n)))
          F2 0 (indexedVariationParam q D 0 2) t)
        (fun n => indexedVariationParam q D 0 (q (n + 2))) σ Ba Bb := by
  classical
  have hsel : 0 < indexedVariationParam q D 0 2 ∧
      (∀ n, indexedVariationParam q D 0 (endRank (Ga ω 0) σ (σ n)) ∈
        Ioo 0 (indexedVariationParam q D 0 2)) ∧
      ∀ i j, indexedVariationParam q D 0 (endRank (Ga ω 0) σ (σ i)) <
          indexedVariationParam q D 0 (endRank (Ga ω 0) σ (σ j)) →
        EndsCCW (Ga ω 0) (σ i) (σ j) := by
    subst hq hD
    exact selected_variation_parameters hfacts hω hGa hGb hca hcb hσ hpos hC hBa hBb hsum
  obtain ⟨ia, ib, hia, hib, hcia, hcib⟩ :=
    exists_allRoot_endpoint_limits hin hcof hend hca hcb hσ hdense hC hBa hBb
  set s := Set.range q with hs
  set M : EdgeIndex → ℝ := fun e => 4 * (passageTime ω e.1 (edgeHead e) : ℝ) with hMdef
  have hM (e : EdgeIndex) : 0 ≤ M e := mul_nonneg (by norm_num) (NNReal.coe_nonneg _)
  have hbound (e : EdgeIndex) : eVariationOn (fun r => edgeValue (F r) e) s ≤
      ENNReal.ofReal (M e) := hFvar e.1 (edgeHead e)
  have hsumM : Summable (fun e => edgeCoeff e * M e) := by
    convert hsum.mul_left 4 using 1
    ext e
    dsimp only [M]
    ring
  have hq0 : q 0 = 0 := by rw [hq]; rfl
  have hq1 : q 1 = 2 := by rw [hq]; rfl
  have hqn (n : ℕ) : q (n + 2) = endRank (Ga ω 0) σ (σ n) := by rw [hq]; rfl
  have hqmin (n : ℕ) : 0 ≤ q n := by
    rcases n with _ | _ | n
    · rw [hq0]
    · rw [hq1]; norm_num
    · rw [hqn]; exact endRank_nonneg _ _ _
  have hqmax (n : ℕ) : q n ≤ 2 := by
    rcases n with _ | _ | n
    · rw [hq0]; norm_num
    · rw [hq1]
    · rw [hqn]; exact endRank_le_two _ _ _
  have h0 : (0 : ℝ) ∈ s := ⟨0, hq0⟩
  have h2 : (2 : ℝ) ∈ s := ⟨1, hq1⟩
  have hmin : ∀ x ∈ s, (0 : ℝ) ≤ x := by rintro _ ⟨n, rfl⟩; exact hqmin n
  have hmax : ∀ x ∈ s, x ≤ (2 : ℝ) := by rintro _ ⟨n, rfl⟩; exact hqmax n
  set Pf : ℝ → ℝ := variationParam F s 0 with hPf
  have hv (t : ℝ) (ht : 0 ≤ t) : indexedVariationParam q D 0 t = Pf t :=
    indexedVariationParam_eq_variationParam (B := F) hF ht
  have hPmono : MonotoneOn Pf s := monotoneOn_variationParam hM hbound hsumM h0
  have hP0 : Pf 0 = 0 := variationParam_self F s 0
  set L := indexedVariationParam q D 0 2 with hLdef
  have hLP : L = Pf 2 := hv 2 (by norm_num)
  set τ : ℕ → ℝ := fun n => indexedVariationParam q D 0 (q n) with hτdef
  have hτP (n : ℕ) : τ n = Pf (q n) := hv _ (hqmin n)
  have hτ0 : τ 0 = 0 := by rw [hτP, hq0, hP0]
  have hτ1 : τ 1 = L := by rw [hτP, hq1, hLP]
  have hτI (n : ℕ) : τ n ∈ Icc 0 L := by
    rw [hτP, hLP]
    refine ⟨?_, hPmono ⟨n, rfl⟩ h2 (hqmax n)⟩
    exact hP0 ▸ hPmono h0 ⟨n, rfl⟩ (hqmin n)
  have hrange : Set.range τ = Pf '' s := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨q n, ⟨n, rfl⟩, (hτP n).symm⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, hτP n⟩
  obtain ⟨F2, hF2lip, hF2, hF2dom, hF2edge, hF2var, hF2int⟩ :=
    exists_continuous_variation_reparametrization (B := F) (s := s) (M := M) hM hbound hsumM
      (fun x hx => (hFad x hx).1) (fun x hx => (hFad x hx).2) h0
  have hFc : ∀ x y, Continuous (fun t => F2 t x y) := fun x y =>
    (hF2lip x y).choose_spec.continuous
  have hF2τ (n : ℕ) : F2 (τ n) = D n := by
    rw [hτP, hF2 _ ⟨n, rfl⟩, hF]
  set K := closure (Set.range τ) with hKdef
  have hKP : K = closure (Pf '' s) := by rw [hKdef, hrange]
  have hDn (n : ℕ) : D (n + 2) = C n := by rw [hD]; rfl
  have hD0 : D 0 = Ba := by rw [hD]; rfl
  have hD1 : D 1 = Bb := by rw [hD]; rfl
  have hu (n : ℕ) : q (ia n + 2) ∈ s ∧ 0 < q (ia n + 2) :=
    ⟨⟨_, rfl⟩, by rw [hqn]; exact hpos _⟩
  have hBu0 (e : EdgeIndex) : Tendsto (fun n => edgeValue (F (q (ia n + 2))) e) atTop
      (𝓝 (edgeValue (F 0) e)) := by
    have h0' : F 0 = Ba := by rw [← hq0, hF, hD0]
    simp only [hF, hDn, h0', edgeValue]
    exact hcia _ _
  have hut0 : Tendsto (fun n => q (ia n + 2)) atTop (𝓝 0) := by
    simpa only [hqn] using hia
  have hlow := tendsto_variationParam_right_zero (B := F) (s := s) (M := M) (a := 0) hM hbound
    hsumM hu hut0 hBu0
  have hv' (n : ℕ) : q (ib n + 2) ∈ s ∧ q (ib n + 2) < 2 :=
    ⟨⟨_, rfl⟩, by rw [hqn]; exact endRank_selected_lt_two _ _ _⟩
  have hBu2 (e : EdgeIndex) : Tendsto (fun n => edgeValue (F (q (ib n + 2))) e) atTop
      (𝓝 (edgeValue (F 2) e)) := by
    have h2' : F 2 = Bb := by rw [← hq1, hF, hD1]
    simp only [hF, hDn, h2', edgeValue]
    exact hcib _ _
  have hut2 : Tendsto (fun n => q (ib n + 2)) atTop (𝓝 2) := by
    simpa only [hqn] using hib
  have hhigh := tendsto_variationParam_at_upper (B := F) (s := s) (M := M) (a := 0) (b := 2)
    hM hbound hsumM h0 h2 hv' hut2 hBu2
  set τi : ℕ → ℝ := fun n => τ (n + 2) with hτi
  have hl0 : (0 : ℝ) ∈ closure (Set.range τi) := by
    refine mem_closure_of_tendsto (f := fun n => τi (ia n)) (b := atTop) ?_
      (Eventually.of_forall fun n => ⟨_, rfl⟩)
    simpa only [hτi, hτP, hP0] using hlow
  have hlL : L ∈ closure (Set.range τi) := by
    refine mem_closure_of_tendsto (f := fun n => τi (ib n)) (b := atTop) ?_
      (Eventually.of_forall fun n => ⟨_, rfl⟩)
    simpa only [hτi, hτP, hLP] using hhigh
  have hKint : closure (Set.range τi) = K := by
    apply subset_antisymm
    · exact closure_mono (by rintro _ ⟨n, rfl⟩; exact ⟨n + 2, rfl⟩)
    · apply closure_minimal _ isClosed_closure
      rintro _ ⟨n, rfl⟩
      rcases n with _ | _ | n
      · rw [hτ0]; exact hl0
      · rw [hτ1]; exact hlL
      · exact subset_closure ⟨n, rfl⟩
  have hKsub : K ⊆ Icc 0 L := closure_minimal (by rintro _ ⟨n, rfl⟩; exact hτI n) isClosed_Icc
  have h0K : (0 : ℝ) ∈ K := subset_closure ⟨0, hτ0⟩
  have hLK : L ∈ K := subset_closure ⟨1, hτ1⟩
  have hL0 : 0 ≤ L := (hKsub hLK).1
  have hFadK : ∀ t ∈ K, Additive (F2 t) ∧ IsDominated ω (F2 t) := by
    rw [hKP]; exact hF2dom
  have hbvK (x y : Vertex) : BoundedVariationOn (fun t => F2 t x y) K := by
    have := hF2var x y
    rw [← hKP] at this
    exact ne_of_lt (this.trans_lt ((hFvar x y).trans_lt ENNReal.ofReal_lt_top))
  have hτi_eq (n : ℕ) : τi n = indexedVariationParam q D 0 (endRank (Ga ω 0) σ (σ n)) := by
    simp only [hτi, hτdef, hqn]
  refine ⟨F2, hF2lip, hF2τ, hτ0, hτ1, hτI, ?_⟩
  have hfill (t : ℝ) (ht : t ∈ Icc 0 L) := fillCocycle_additive_dominated (ω := ω)
    (K := K) (F := F2) isClosed_closure h0K hLK hFadK ht
  have hKmem (n : ℕ) : τ n ∈ K := subset_closure ⟨n, rfl⟩
  have hBpK (n : ℕ) : fillCocycle K F2 0 L (τ n) = D n := by
    rw [fillCocycle_eq_of_mem (hKmem n) (hτI n), hF2τ]
  have hFeq (t : ℝ) (ht : t ∈ K) : fillCocycle K F2 0 L t = F2 t :=
    fillCocycle_eq_of_mem ht (hKsub ht)
  have hLP2 : L = Pf 2 := hLP
  refine
    { length_pos := hsel.1
      params_bounded := ?_
      lower_param_mem := hl0
      upper_param_mem := hlL
      additive := fun t ht => (hfill t ht).1
      dominated := fun t ht x y => (hfill t ht).2 x y
      left_busemann := hBa
      right_busemann := hBb
      left_endpoint := ?_
      right_endpoint := ?_
      selected_interior := ?_
      selected_busemann := ?_
      selected_order := ?_
      coordinate_variation := ?_
      edge_lipschitz := ?_
      variation_identity := ?_
      affine_on_parameter_gaps := ?_ }
  · rw [hKint]; exact hKsub
  · have := hBpK 0
    rw [hD0] at this
    rw [← this, hτ0]
  · have := hBpK 1
    rw [hD1] at this
    rw [← this, hτ1]
  · intro n
    refine ⟨?_, hσ n⟩
    rw [hτi_eq]
    exact hsel.2.1 n
  · intro n
    refine ⟨C n, hC n, ?_⟩
    have := hBpK (n + 2)
    rw [hDn] at this
    exact this
  · intro i j hij
    rw [hτi_eq, hτi_eq] at hij
    exact hsel.2.2 i j hij
  · intro x y
    have heq := eVariationOn_fillCocycle_coordinate (F := F2) isClosed_closure h0K hLK hKsub
      x y (hbvK x y)
    refine heq.le.trans ?_
    have := hF2var x y
    rw [← hKP] at this
    exact this.le.trans (hFvar x y)
  · intro e u v hu hv
    have hlipK : LipschitzOnWith (⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩ : ℝ≥0)
        (fun t => F2 t e.1 (edgeHead e)) K := by
      rw [hKP]; exact hF2edge e
    have hlip := lipschitzOnWith_fillCocycle_coordinate (F := F2) isClosed_closure h0K hLK
      (C := (⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩ : ℝ≥0)) e.1 (edgeHead e)
      hlipK
    have := hlip.dist_le_mul u hu v hv
    have h2 : |fillCocycle K F2 0 L u e.1 (edgeHead e) - fillCocycle K F2 0 L v e.1 (edgeHead e)| ≤
        (edgeCoeff e)⁻¹ * |u - v| := by
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this
    exact h2
  · intro u v hu0 huv hvL
    have := weighted_identity_filled_completion (B := F) (s := s) (M := M) (F := F2) (a := 0)
      hM hbound hsumM h0 h2 hmin hmax hFc hF2edge hF2var hF2int hu0 huv (hvL.trans hLP.le)
    have hK2 : closure (variationParam F s 0 '' s) = K := hKP.symm
    have hL2 : variationParam F s 0 2 = L := hLP.symm
    rw [hK2, hL2] at this
    exact this
  · intro u v hu hv huv hgap r hr x y
    rw [hKint] at hu hv hgap
    have h1 := fillCocycle_affine_on_gap (F := F2) hKsub hu hv huv hgap hr
    rw [h1]
    simp only [affineCocycle, hFeq u hu, hFeq v hv]

end AhlbergHoffman.A2.PartB.CornerFlux
