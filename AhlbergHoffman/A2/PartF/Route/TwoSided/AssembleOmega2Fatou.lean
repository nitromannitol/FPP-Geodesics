/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.TwoSided.AssembleOmega2Partitions
public import AhlbergHoffman.A2.PartF.Route.Telescoping.HitMinusExcess
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
/-!
# The Fatou estimate for detours

The finite sums over adjacent cut intervals dominate
all finite detours eventually. Fatou and disjoint interval lengths give the bound.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

/-- Conversion to nonnegative extended reals preserves an upper bound. -/
theorem le_coe_of_toENNReal_le {a : EReal} {b : ℝ≥0∞} (h : a.toENNReal ≤ b) :
    a ≤ (b : EReal) := by
  have ha : a ≤ (a.toENNReal : EReal) := by
    rw [EReal.coe_toENNReal_eq_max]
    exact le_max_right _ _
  exact ha.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)

end TwoSidedAux

/-- Finite partition sums dominate the supremum and have uniformly bounded integrals. -/
theorem Route.F438 (hF402 : Stmt.F402) (hF435 : Stmt.F435)
    (hF436 : Stmt.F436) (hF437 : Stmt.F437) (hF231 : Stmt.F231) : Stmt.F438 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Er El hEr Bfam hBfam
    H₀ hH₀ α₀ β₀ hI qs hqs hq0 hq1 X hX
  obtain ⟨e, he⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hqmem : ∀ i, qs i ∈ Q ∩ J.closedBin μ α₀ β₀ := by
    intro i
    rw [← hqs]
    exact mem_range_self i
  have hinj : ∀ i j, Chart.r (qs i) = Chart.r (qs j) → qs i = qs j := by
    intro i j hij
    apply congrArg Subtype.val (e.injective (Subtype.ext
      ((he ⟨qs i, (hqmem i).2.1⟩).trans (hij.trans (he ⟨qs j, (hqmem j).2.1⟩).symm))))
  have hrat : ∀ n p, p ∈ TwoSidedAux.adjacentCutPairs qs n → IsRationalBin μ Q J p.1 p.2 := by
    intro n p hp
    obtain ⟨a, _, b, _, ha, hb, hab, _⟩ := TwoSidedAux.mem_adjacentCutPairs.mp hp
    exact ⟨ha ▸ (hqmem a).1, ha ▸ (hqmem a).2.1,
      hb ▸ (hqmem b).1, hb ▸ (hqmem b).2.1, hab⟩
  let S : ℕ → Config → ℝ≥0∞ := fun j ω =>
    ∑ p ∈ TwoSidedAux.adjacentCutPairs qs (j + 2), ENNReal.ofReal (X p.1 p.2 ω)
  have hSm : ∀ j, Measurable (S j) := by
    intro j
    exact Finset.measurable_sum _ fun p hp => (hX p.1 p.2 (hrat _ p hp)).1.ennreal_ofReal
  have hbound : ∀ j, ∫⁻ ω, S j ω ∂P ≤
      ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β₀ - Chart.r α₀)) := by
    intro j
    rw [show (fun ω => S j ω) = (fun ω => ∑ p ∈ TwoSidedAux.adjacentCutPairs qs (j + 2),
      ENNReal.ofReal (X p.1 p.2 ω)) from rfl,
      lintegral_finsetSum _ (fun p hp => (hX p.1 p.2 (hrat _ p hp)).1.ennreal_ofReal)]
    calc
      _ ≤ ∑ p ∈ TwoSidedAux.adjacentCutPairs qs (j + 2),
          ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r p.2 - Chart.r p.1)) :=
        Finset.sum_le_sum fun p hp => (hX p.1 p.2 (hrat _ p hp)).2.2
      _ = ENNReal.ofReal (ell (H₀ : ℝ) : ℝ) *
          ∑ p ∈ TwoSidedAux.adjacentCutPairs qs (j + 2), ENNReal.ofReal (Chart.r p.2 - Chart.r p.1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        exact ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (ell (H₀ : ℝ) : ℝ) * ENNReal.ofReal (Chart.r β₀ - Chart.r α₀) :=
        mul_le_mul' le_rfl (TwoSidedAux.adjacentCutPairs_sum_width_le (fun i => (hqmem i).2) hinj (j + 2))
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hallX : ∀ᵐ ω ∂P, ∀ α ∈ Q, ∀ β ∈ Q, IsRationalBin μ Q J α β →
      0 ≤ X α β ω ∧ IsCrossingExcess (H₀ : ℝ) C α β
        (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω (X α β ω) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro α hα
    apply (ae_ball_iff hQ.2.1).mpr
    intro β hβ
    apply ae_all_iff.mpr
    intro hab
    exact (hX α β hab).2.1
  have hallD : ∀ᵐ ω ∂P, ∀ α ∈ Q, ∀ β ∈ Q, IsRationalBin μ Q J α β →
      ∀ m : ℕ, ∀ hm : 0 < m, ∀ y : Vertex,
        ω ∈ Bfam (H₀ : ℝ) (J.openBin μ α β) 0 →
        IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω y →
        (⌈(2 * (H₀ : ℝ) + 2 * m) / sJ⌉ + 2 < y.1) →
        ∀ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α β)),
          detourCost ω q (Qbi.isBigeodesic hq) 0 m hm ≤ (crossingSum C α β ω 0 y : EReal) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro α hα
    apply (ae_ball_iff hQ.2.1).mpr
    intro β hβ
    apply ae_all_iff.mpr
    intro hab
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro hm
    exact hF437 P hP hμ hQ hC hJ hc Bfam hBfam H₀ hH₀ hab m hm
  have hpoint : ∀ᵐ ω ∂P, ω ∈ Er J C H₀ 0 α₀ β₀ →
      (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)),
        detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal).toENNReal ≤
        liminf (fun j => S j ω) atTop := by
    filter_upwards [hallX, hallD, hF435 P hP hμ hQ hJ hI qs hqs hq0 hq1,
      hF436 P hP hμ hQ hC hJ hc Bfam hBfam H₀ hH₀ hI qs hqs hq0 hq1]
      with ω hXω hDω hcuts hreturns hω
    rw [hEr] at hω
    obtain ⟨hA, ρ, hsing, hheavy, hright⟩ := hω
    have hρ : ρ ∈ bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ := by
      rw [hsing]
      exact mem_singleton ρ
    have hex := (hcuts ρ (mem_iUnion.mpr ⟨0, hρ.1⟩) hρ.2).1
    choose ab hab using fun j => (hex j).exists
    let α' : ℕ → Slope := fun j => (ab j).1
    let β' : ℕ → Slope := fun j => (ab j).2
    have hbin : ∀ j, (∃ a < j + 2, ∃ b < j + 2, qs a = α' j ∧ qs b = β' j ∧
        Chart.r (α' j) < Chart.r (β' j) ∧ ∀ i < j + 2,
          ¬ (Chart.r (α' j) < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r (β' j))) ∧
        ρ ∈ J.openBin μ (α' j) (β' j) := hab
    have hpairs (j : ℕ) : (α' j, β' j) ∈ TwoSidedAux.adjacentCutPairs qs (j + 2) :=
      TwoSidedAux.mem_adjacentCutPairs.mpr (hbin j).1
    have hrat' (j : ℕ) := hrat _ _ (hpairs j)
    have hB0 (j : ℕ) : ω ∈ Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j)) 0 := by
      rw [hBfam]
      exact ⟨hA, ρ, hheavy, (hbin j).2⟩
    have hreturn := hreturns ρ hA hsing hheavy hright α' β' hbin
    choose y hy using hreturn.1
    have hdiv := hreturn.2 y hy
    have hqsmall (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)) (j : ℕ) :
        q ∈ Qbi₀ ω 0 (J.openBin μ (α' j) (β' j)) := by
      obtain ⟨σ, hσ, hlin⟩ := hq.2.2.2.1
      have hσs : σ ∈ bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ :=
        ⟨⟨q, hq.2.1, hq.2.2.1, hq.1, hlin⟩, hσ⟩
      have hσρ : σ = ρ := mem_singleton_iff.mp (hsing ▸ hσs)
      exact ⟨hq.1, hq.2.1, hq.2.2.1, ⟨σ, hσρ ▸ (hbin j).2, hlin⟩, hq.2.2.2.2⟩
    have hcost (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀))
        (m : ℕ) (hm : 0 < m) :
        (detourCost ω q (Qbi.isBigeodesic hq) 0 m hm).toENNReal ≤ liminf (fun j => S j ω) atTop := by
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [(tendsto_atTop.1 hdiv) (⌈(2 * (H₀ : ℝ) + 2 * m) / sJ⌉ + 3)] with j hj
      have hXi := (hXω _ (hrat' j).1 _ (hrat' j).2.2.1 (hrat' j)).2
      obtain ⟨z, hz, hXeq⟩ := hXi.1 (hB0 j)
      have hzy : z = y j := TelescopingAux.isFirstReturn_unique hz (hy j)
      rw [hzy] at hXeq
      have hdc := hDω _ (hrat' j).1 _ (hrat' j).2.2.1 (hrat' j)
        m hm (y j) (hB0 j) (hy j) (by omega) q (hqsmall q hq j)
      calc
        _ ≤ ENNReal.ofReal (X (α' j) (β' j) ω) := by
          rw [hXeq]
          exact EReal.toENNReal_le_toENNReal hdc
        _ ≤ S j ω := Finset.single_le_sum (f := fun p : Slope × Slope => ENNReal.ofReal (X p.1 p.2 ω))
          (fun _ _ => bot_le) (hpairs j)
    have hinfty (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)) :
        (detourInfty ω q (Qbi.isBigeodesic hq) 0).toENNReal ≤ liminf (fun j => S j ω) atTop := by
      apply le_of_tendsto (EReal.continuous_toENNReal.continuousAt.tendsto.comp
        (hF402 ω q (Qbi.isBigeodesic hq) 0).2)
      exact Eventually.of_forall fun n => hcost q hq (0 + 1 + n) (by omega)
    have hsup : (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω 0 (J.openBin μ α₀ β₀)),
        detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal) ≤
        ((liminf (fun j => S j ω) atTop : ℝ≥0∞) : EReal) := by
      apply iSup_le
      intro q
      apply iSup_le
      intro hq
      exact TwoSidedAux.le_coe_of_toENNReal_le (hinfty q hq)
    simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hsup
  have hfatou : ∫⁻ ω, liminf (fun j => S j ω) atTop ∂P ≤
      ENNReal.ofReal ((ell (H₀ : ℝ) : ℝ) * (Chart.r β₀ - Chart.r α₀)) :=
    (lintegral_liminf_le hSm).trans (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hbound)))
  constructor
  · apply le_trans (lintegral_mono_ae ?_) hfatou
    filter_upwards [hpoint] with ω hω
    by_cases hm : ω ∈ Er J C H₀ 0 α₀ β₀
    · rw [Set.indicator_of_mem hm]
      exact hω hm
    · rw [Set.indicator_of_notMem hm]
      exact bot_le
  · have hfinite := ae_lt_top (Measurable.liminf hSm)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
    filter_upwards [hpoint, hfinite] with ω hp hf hω
    exact lt_top_iff_ne_top.mpr (EReal.toENNReal_ne_top_iff.mp
      (ne_top_of_le_ne_top hf.ne (hp hω)))
end AhlbergHoffman.A2.PartF
