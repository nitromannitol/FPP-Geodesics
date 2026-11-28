/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.HitMinusSum
public import AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# The conditional expectation of the truncated crossing excess

Birkhoff's theorem without ergodicity for `T = θ_{ℓe₁}` (`T^k = θ_{kℓe₁}`) gives the almost sure convergence of the
averages `N⁻¹ ∑_{k<N} (X₀ ∧ M)(T^k ω)` to the conditional expectation on the invariant `σ`-algebra. The pathwise
telescoping and the linear growth bound these averages by `N⁻¹ M + ℓ (r(β) - r(α)) + ε` for large `N`;
let `N → ∞`, then `ε ↓ 0`. When `X₀ ∧ M` is not integrable the conditional expectation is `0`, which is below the bound
since `ℓ (r(β) - r(α)) ≥ 0`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- The `k`-th iterate of `θ_{ℓe₁}` is the shift by `ℓk e₁`. -/
theorem iterate_ell_latticeShift_apply (H₀ : ℝ) (k : ℕ) (ω : Config) :
    (latticeShift (((ell H₀ : ℤ), 0) : Vertex))^[k] ω = latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω := by
  rw [iterate_latticeShift]
  congr 1
  ext <;> simp [mul_comm]

/-- The bound on the partial sums of the truncated crossing excess along the orbit of `θ_{ℓe₁}`, from the pathwise telescoping and the linear growth. -/
theorem sum_min_le_of_bounds {C : Canon} {α β : Slope} {H₀ : ℝ} {B : Vertex → Set Config} {X₀ : Config → ℝ}
    {ω : Config} {M ε c : ℝ} (hM : 0 < M) (hε : 0 < ε) (hc : 0 ≤ c) (hcdef : c = (ell H₀ : ℝ) * (Chart.r β - Chart.r α))
    {N : ℕ}
    (h317 :
      ((∀ k < N, ω ∉ B (((ell H₀ : ℤ) * k, 0) : Vertex)) →
        ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M = 0) ∧
      ∀ k₁ k₂ : ℕ, k₁ < N → k₂ < N → ω ∈ B (((ell H₀ : ℤ) * k₁, 0) : Vertex) →
        ω ∈ B (((ell H₀ : ℤ) * k₂, 0) : Vertex) →
        (∀ k < N, ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) → k₁ ≤ k ∧ k ≤ k₂) →
        ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M ≤
          M + crossingSum C α β ω (((ell H₀ : ℤ) * k₁, 0) : Vertex) (((ell H₀ : ℤ) * k₂, 0) : Vertex))
    (h318 : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ < N →
      |crossingSum C α β ω (((ell H₀ : ℤ) * k₁, 0) : Vertex) (((ell H₀ : ℤ) * k₂, 0) : Vertex) -
          (ell H₀ : ℝ) * (Chart.r β - Chart.r α) * ((k₂ : ℝ) - k₁)| ≤ ε * N) :
    ∑ k ∈ Finset.range N, min (X₀ (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω)) M ≤
      M + c * N + ε * N := by
  classical
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨hnone, hex⟩ := h317
  by_cases hS : ∃ k < N, ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex)
  · set S : Finset ℕ := (Finset.range N).filter fun k => ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) with hSdef
    have hmem : ∀ k, k ∈ S ↔ k < N ∧ ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) := fun k => by
      rw [hSdef, Finset.mem_filter, Finset.mem_range]
    have hne : S.Nonempty := by
      obtain ⟨k, hk, hkB⟩ := hS
      exact ⟨k, (hmem k).2 ⟨hk, hkB⟩⟩
    have h1 := (hmem _).1 (S.min'_mem hne)
    have h2 := (hmem _).1 (S.max'_mem hne)
    have h12 : S.min' hne ≤ S.max' hne := S.min'_le _ (S.max'_mem hne)
    have hsum := hex (S.min' hne) (S.max' hne) h1.1 h2.1 h1.2 h2.2 (fun k hk hkB =>
      ⟨S.min'_le _ ((hmem k).2 ⟨hk, hkB⟩), S.le_max' _ ((hmem k).2 ⟨hk, hkB⟩)⟩)
    have hlin := h318 _ _ h12 h2.1
    have hcr := (abs_le.1 hlin).2
    have hk : ((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ) ≤ N := by
      have : (S.max' hne : ℝ) < N := by exact_mod_cast h2.1
      have : (0 : ℝ) ≤ (S.min' hne : ℝ) := Nat.cast_nonneg _
      linarith
    have hmul : c * (((S.max' hne : ℕ) : ℝ) - (S.min' hne : ℕ)) ≤ c * N := mul_le_mul_of_nonneg_left hk hc
    rw [hcdef] at hmul ⊢
    nlinarith
  · push Not at hS
    rw [hnone hS]
    have : 0 ≤ c * N := mul_nonneg hc hN0
    have : 0 ≤ ε * N := mul_nonneg hε.le hN0
    linarith

end TelescopingAux

open TelescopingAux

/-- **The conditional expectation of the truncated crossing excess** is at most `ℓ(r(β) - r(α))`. -/
theorem Route.F319 (hF317 : Stmt.F317) (hF318 : Stmt.F318) : Stmt.F319 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB X₀ hX₀m hX₀ M hM
  have hc : 0 ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hαβ.2.2.2.2.le)
  by_cases hint : Integrable (fun ω => min (X₀ ω) M) P
  swap
  · rw [condExp_of_not_integrable hint]
    exact Eventually.of_forall fun ω => hc
  have hbirk := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp
    (measurePreserving_latticeShift hP (((ell H₀ : ℤ), 0) : Vertex)) hint
  filter_upwards [hbirk, hF317 P hP hμ hQ hC hJ hαβ hH₀ hB hX₀, hF318 P hP hμ hQ hC hJ hαβ hH₀] with ω hbω h317 h318
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := h318 ε hε
  have hev : ∀ᶠ N : ℕ in atTop, birkhoffAverage ℝ (latticeShift (((ell H₀ : ℤ), 0) : Vertex))
      (fun ω => min (X₀ ω) M) N ω ≤ M / N + ((ell H₀ : ℝ) * (Chart.r β - Chart.r α) + ε) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have hN₀' : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < N := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    have hsum := sum_min_le_of_bounds hM hε hc rfl (h317 M N hM) (fun k₁ k₂ hk hk₂ => hN₀ N hN₀' k₁ k₂ hk hk₂)
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    simp only [iterate_ell_latticeShift_apply]
    rw [inv_mul_le_iff₀ hNpos]
    have : (N : ℝ) * (M / N + ((ell H₀ : ℝ) * (Chart.r β - Chart.r α) + ε)) =
        M + (ell H₀ : ℝ) * (Chart.r β - Chart.r α) * N + ε * N := by
      field_simp
      ring
    rw [this]
    exact hsum
  have hlim : Tendsto (fun N : ℕ => M / (N : ℝ) + ((ell H₀ : ℝ) * (Chart.r β - Chart.r α) + ε)) atTop
      (𝓝 (0 + ((ell H₀ : ℝ) * (Chart.r β - Chart.r α) + ε))) :=
    (tendsto_const_div_atTop_nhds_zero_nat M).add tendsto_const_nhds
  have := le_of_tendsto_of_tendsto hbω hlim hev
  linarith

end AhlbergHoffman.A2.PartF
