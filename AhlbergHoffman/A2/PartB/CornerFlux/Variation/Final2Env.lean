/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Final
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovFields

/-! # The measurable variation-path family with its environment data

The construction of the measurable variation family, retaining the node table and the
per-environment data used for covariance. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The jointly measurable variation-path family, with the data of each environment. -/
theorem exists_measurable_variationFamily_env
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hfacts : GapFacts P Ga Gb)
    (hnonempty : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∃ L : Config → ℝ, ∃ B : Config → ℝ → Cocycle,
    ∃ τf : Config → ℕ → ℝ, ∃ σ : Config → ℕ → Ray, ∃ C : Config → ℕ → Cocycle,
    ∃ Ba Bb : Config → Cocycle,
      Measurable L ∧
      (∀ x y, Measurable (fun p : Config × ℝ => B p.1 p.2 x y)) ∧
      (∀ n, Measurable (fun ω => τf ω (n + 2))) ∧
      (∀ n k, Measurable (fun ω => σ ω n k)) ∧
      (∀ x y, Measurable (fun ω => Ba ω x y)) ∧
      (∀ x y, Measurable (fun ω => Bb ω x y)) ∧
      (∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2)) ∧
      (∀ z ω, Set.range (fun n k => σ (latticeShift z ω) n k + z) = Set.range (σ ω)) ∧
      (∀ᵐ ω ∂P, EnvData Ga Gb ω (L ω) (B ω) (τf ω) (σ ω) (C ω) (Ba ω) (Bb ω)) ∧
      Integrable L P ∧
      ∫ ω, L ω ∂P ≤ 4 * ∑' e : EdgeIndex,
        edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P := by
  classical
  obtain ⟨σ, C, Ba, Bb, L, hσm, hCm, hBam, hBbm, hσcov, hLm, hLi, hLint, hLdef, hdata⟩ :=
    exists_measurable_ranked_data P hP hGa hGb hfacts hnonempty
  let q : Config → ℕ → ℝ := fun ω =>
    withEndpoints 0 2 (fun n => endRank (Ga ω 0) (σ ω) (σ ω n))
  let D : Config → ℕ → Cocycle := fun ω => withEndpoints (Ba ω) (Bb ω) (C ω)
  have hqm (n : ℕ) : Measurable (fun ω => q ω n) := by
    rcases n with _ | (_ | n)
    · exact measurable_const
    · exact measurable_const
    · exact measurable_endRank ((measurable_pi_apply 0).comp hGa.1.1) (hσm n) hσm
  have hDm (n : ℕ) (x y : Vertex) : Measurable (fun ω => D ω n x y) := by
    rcases n with _ | (_ | n)
    · exact hBam x y
    · exact hBbm x y
    · exact hCm n x y
  let τ' : Config → ℕ → ℝ := fun ω n => indexedVariationParam (q ω) (D ω) 0 (q ω n)
  have hτm (n : ℕ) : Measurable (fun ω => τ' ω n) :=
    measurable_indexedVariationParam hqm hDm measurable_const (hqm n)
  have hfull := ae_interior_nonempty_of_pos P hP hGa hGb hnonempty
  have hgood : ∀ᵐ ω ∂P, ∃ F2 : ℝ → Cocycle,
      (∀ x y, ∃ C : ℝ≥0, LipschitzWith C (fun t => F2 t x y)) ∧
      (∀ n, F2 (τ' ω n) = D ω n) ∧ τ' ω 0 = 0 ∧ τ' ω 1 = L ω ∧
      (∀ n, τ' ω n ∈ Icc 0 (L ω)) ∧
      VariationPath ω Ga Gb (L ω)
        (fun t => fillCocycle (closure (Set.range (τ' ω))) F2 0 (L ω) t)
        (fun n => τ' ω (n + 2)) (σ ω) (Ba ω) (Bb ω) := by
    filter_upwards [hfacts.metric, hfacts.inward, hfacts.cofinal, hfacts.endpoint, hfull,
      hdata, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2,
      ae_summable_edgeCoeff_passageTime P hP]
      with ω hω hin hcof hend hne hd hga hgb hca hcb hsm
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, F, hF, hFad, hFvar⟩ := hd
    have := variationPath_fill_of_ranked_data hfacts hω (hin hne) hcof hend hga hgb hca hcb
      hs1 hs2 hs3 (hs4 0) (hs5 0) hs6 hsm (q := q ω) (D := D ω) rfl rfl hF hFad hFvar
    rw [← hLdef ω] at this
    exact this
  obtain ⟨N, hNsup, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hnot : ∀ ω, ω ∉ N → ∃ F2 : ℝ → Cocycle,
      (∀ x y, ∃ C : ℝ≥0, LipschitzWith C (fun t => F2 t x y)) ∧
      (∀ n, F2 (τ' ω n) = D ω n) ∧ τ' ω 0 = 0 ∧ τ' ω 1 = L ω ∧
      (∀ n, τ' ω n ∈ Icc 0 (L ω)) ∧
      VariationPath ω Ga Gb (L ω)
        (fun t => fillCocycle (closure (Set.range (τ' ω))) F2 0 (L ω) t)
        (fun n => τ' ω (n + 2)) (σ ω) (Ba ω) (Bb ω) := by
    intro ω hω
    by_contra hcon
    exact hω (hNsup hcon)
  let B : Config → ℝ → Cocycle := fun ω t x y =>
    if ω ∈ N then 0 else nodeFill (τ' ω) (D ω) (L ω) t x y
  have hBeq (ω : Config) (hω : ω ∉ N) {F2 : ℝ → Cocycle}
      (hF2 : ∀ n, F2 (τ' ω n) = D ω n) (h0 : τ' ω 0 = 0) (h1 : τ' ω 1 = L ω)
      (hI : ∀ n, τ' ω n ∈ Icc 0 (L ω))
      (hlip : ∀ x y, ∃ C : ℝ≥0, LipschitzWith C (fun t => F2 t x y)) :
      B ω = fun t => fillCocycle (closure (Set.range (τ' ω))) F2 0 (L ω) t := by
    funext t
    have hFc : ∀ x y, Continuous (fun t => F2 t x y) := fun x y => (hlip x y).choose_spec.continuous
    simp only [B, hω, ite_false]
    exact nodeFill_eq h0 h1 hI hFc hF2 t
  have hBm (x y : Vertex) : Measurable (fun p : Config × ℝ => B p.1 p.2 x y) := by
    have key : Measurable (Set.piecewise {p : Config × ℝ | p.1 ∈ N} (fun _ => (0 : ℝ))
        (fun p : Config × ℝ => nodeFill (τ' p.1) (D p.1) (L p.1) p.2 x y)) :=
      Measurable.piecewise (measurable_fst hNm) measurable_const
        (measurable_nodeFill (α := Config) (τ := τ') (D := D) hτm hDm hLm x y)
    convert key using 1
    funext p
    simp only [B, Set.piecewise, mem_ofPred_eq]
  have hae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    exact hN0
  refine ⟨L, B, τ', σ, C, Ba, Bb, hLm, hBm, fun n => hτm (n + 2),
    fun n k => (measurable_pi_apply k).comp (hσm n),
    fun x y => hBam x y, fun x y => hBbm x y, ?_, hσcov, ?_, hLi, hLint⟩
  · intro x y
    refine measurable_deriv_of_continuous (f := fun ω t => B ω t x y) (hBm x y) (fun ω => ?_)
    by_cases hω : ω ∈ N
    · simp only [B, hω, ite_true]
      exact continuous_const
    · obtain ⟨F2, hlip, hF2, h0, h1, hI, -⟩ := hnot ω hω
      have := hBeq ω hω hF2 h0 h1 hI hlip
      have hKL0 : (0 : ℝ) ∈ closure (Set.range (τ' ω)) := subset_closure ⟨0, h0⟩
      have hKL1 : L ω ∈ closure (Set.range (τ' ω)) := subset_closure ⟨1, h1⟩
      have hL0 : 0 ≤ L ω := (hI 0).1.trans (hI 0).2
      obtain ⟨Cc, hCc⟩ := hlip x y
      have hcont := continuous_fillCocycle_coordinate (K := closure (Set.range (τ' ω)))
        (F := F2) isClosed_closure hKL0 hKL1 hL0 (C := Cc) x y (hCc.lipschitzOnWith)
      have h3 : (fun t => B ω t x y) = fun t =>
          fillCocycle (closure (Set.range (τ' ω))) F2 0 (L ω) t x y := by
        funext t
        rw [this]
      rw [h3]
      exact hcont
  · filter_upwards [hae, hfacts.metric, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2,
      ae_summable_edgeCoeff_passageTime P hP, hdata] with ω hω hmet hga hgb hca hcb hsm hd
    obtain ⟨F2, hlip, hF2, h0, h1, hI, hvp⟩ := hnot ω hω
    obtain ⟨hs1, -, hs3, hs4, -, hs6, -⟩ := hd
    have hBω := hBeq ω hω hF2 h0 h1 hI hlip
    refine ⟨hmet, hga, hca, hcb, hs1, hs3, hs4, hs6, hsm, ?_, fun n => rfl, ?_, hI, h0, h1⟩
    · rw [hBω]
      exact hvp
    · intro n
      rw [hBω]
      have hKmem : τ' ω n ∈ closure (Set.range (τ' ω)) := subset_closure ⟨n, rfl⟩
      show fillCocycle (closure (Set.range (τ' ω))) F2 0 (L ω) (τ' ω n) = _
      rw [fillCocycle_eq_of_mem hKmem (hI n), hF2 n]

end AhlbergHoffman.A2.PartB.CornerFlux
