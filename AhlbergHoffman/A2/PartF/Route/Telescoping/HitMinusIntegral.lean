/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.HitMinusAverage

/-!
# The telescoping bound `E[X_I(0)] ≤ ℓ (r(β) - r(α))` and the first telescoping statement assembled

Taking expectations in the bound on the conditional expectation (tower property) gives `E[X₀ ∧ M] ≤ ℓ (r(β) - r(α))` for every
`M > 0`; `X₀ ≥ 0` almost surely, so the truncations increase to `X₀` and monotone convergence gives the
integrability and the bound. The assembled statement is pure assembly of the existence of the first return, the two hitting statements, the nonnegativity of the excess, its Borel representative and this bound.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- The truncations `ofReal (X ∧ (n + 1))` increase to `ofReal X`. -/
theorem iSup_ofReal_min_natCast_add_one (x : ℝ) :
    ⨆ n : ℕ, ENNReal.ofReal (min x ((n : ℝ) + 1)) = ENNReal.ofReal x := by
  apply le_antisymm
  · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · obtain ⟨n, hn⟩ := exists_nat_ge x
    refine le_iSup_of_le n ?_
    rw [min_eq_left (by linarith)]

end TelescopingAux

open TelescopingAux

/-- **The telescoping bound** `E[X_I(0)] ≤ ℓ(r(β) - r(α))`. -/
theorem Route.F320 (hF314 : Stmt.F314) (hF319 : Stmt.F319) : Stmt.F320 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB X₀ hX₀m hX₀
  have hc0 : 0 ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hαβ.2.2.2.2.le)
  have hnn : ∀ᵐ ω ∂P, 0 ≤ X₀ ω := by
    filter_upwards [hF314 P hP hμ hQ hC hJ hαβ hH₀ hB, hX₀] with ω h1 h2
    exact (h1 0 (zero_mem_horizLattice H₀) _ h2).1
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hmeas : ∀ n : ℕ, Measurable fun ω => min (X₀ ω) ((n : ℝ) + 1) := fun n =>
    hX₀m.min measurable_const
  have hnnM : ∀ n : ℕ, ∀ᵐ ω ∂P, 0 ≤ min (X₀ ω) ((n : ℝ) + 1) := fun n => by
    filter_upwards [hnn] with ω h
    exact le_min h (hpos n).le
  have hint : ∀ n : ℕ, Integrable (fun ω => min (X₀ ω) ((n : ℝ) + 1)) P := by
    intro n
    refine Integrable.of_bound (hmeas n).aestronglyMeasurable ((n : ℝ) + 1) ?_
    filter_upwards [hnnM n] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact min_le_right _ _
  have hle : ∀ n : ℕ, ∫ ω, min (X₀ ω) ((n : ℝ) + 1) ∂P ≤ (ell H₀ : ℝ) * (Chart.r β - Chart.r α) := by
    intro n
    have h1 := hF319 P hP hμ hQ hC hJ hαβ hH₀ hB hX₀m hX₀ (hpos n)
    rw [← integral_condExp (μ := P) (MeasurableSpace.invariants_le
      (latticeShift (((ell H₀ : ℤ), 0) : Vertex)))]
    calc _ ≤ ∫ _ : Config, (ell H₀ : ℝ) * (Chart.r β - Chart.r α) ∂P :=
          integral_mono_ae integrable_condExp (integrable_const _) h1
      _ = _ := by simp
  have hlint : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (X₀ ω) ((n : ℝ) + 1)) ∂P ≤
      ENNReal.ofReal ((ell H₀ : ℝ) * (Chart.r β - Chart.r α)) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (hnnM n)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hlint2 : ∫⁻ ω, ENNReal.ofReal (X₀ ω) ∂P ≤ ENNReal.ofReal ((ell H₀ : ℝ) * (Chart.r β - Chart.r α)) := by
    calc ∫⁻ ω, ENNReal.ofReal (X₀ ω) ∂P
        = ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (min (X₀ ω) ((n : ℝ) + 1)) ∂P := by
          simp_rw [iSup_ofReal_min_natCast_add_one]
      _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (X₀ ω) ((n : ℝ) + 1)) ∂P :=
          lintegral_iSup (fun n => ENNReal.measurable_ofReal.comp (hmeas n))
            (fun n m hnm ω => ENNReal.ofReal_le_ofReal
              (min_le_min le_rfl (by simpa using hnm)))
      _ ≤ _ := iSup_le hlint
  have hfin : ∫⁻ ω, ENNReal.ofReal (X₀ ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint2
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hX₀m.aestronglyMeasurable hnn).1 hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hX₀m.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc0 hlint2

/-- **The first telescoping statement, assembled.** -/
theorem Route.F321 (hF310 : Stmt.F310) (hF311 : Stmt.F311) (hF312 : Stmt.F312) (hF314 : Stmt.F314)
    (hF315 : Stmt.F315) (hF320 : Stmt.F320) : Stmt.F321 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  refine ⟨?_, hF314 P hP hμ hQ hC hJ hαβ hH₀ hB, ?_⟩
  · filter_upwards [hF310 P hP hH₀ hB, hF311 P hP hμ hQ hC hJ hαβ hH₀ hB,
      hF312 P hP hμ hQ hC hJ hαβ hH₀ hB] with ω h310 h311 h312
    intro x hx hωB
    obtain ⟨y, hy, -⟩ := h310 x hx hωB
    exact ⟨y, hy, fun q hq => ⟨h311 x hx hωB y hy q hq, h312 x hx hωB y hy q hq⟩⟩
  · obtain ⟨X₀, hX₀m, hX₀⟩ := hF315 P hP hμ hQ hC hJ hαβ hH₀ hB
    exact ⟨X₀, hX₀m, hX₀, hF320 P hP hμ hQ hC hJ hαβ hH₀ hB hX₀m hX₀⟩

end AhlbergHoffman.A2.PartF
