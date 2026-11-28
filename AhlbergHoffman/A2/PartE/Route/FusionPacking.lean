/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Obligations.Lines
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Wrappers for the fusion proposition and the sublinear ray packing

* The instance of capped connector fusion with no caps and no
  connector conditions, together with the unique tight successor at every vertex, from `exists_fusion_selector`
  and `PartA.coalescing_family_busemann`.
* `K_N^{ray} / N → 0` in `P`-probability, by Markov's inequality from the sublinearity of
  `E K_N^{ray}` (`rayPacking_measurable_and_sublinear`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.A2

/-- **Sublinear ray packing** (the form used for the contour argument): under A2,
`K_N^{ray} / N → 0` in `P`-probability, where `K_N^{ray}` is the maximal number of pairwise vertex-disjoint simple
geodesic rays with roots in `K_N`: for every `ε > 0`, `P(K_N^{ray} / N ≥ ε) → 0`. -/
theorem rayPacking_div_tendsto_zero_in_probability (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => P {ω | ε ≤ (PartC.rayPacking ω N : ℝ) / N}) atTop (𝓝 0) := by
  obtain ⟨hmeas, hlim⟩ := PartC.rayPacking_measurable_and_sublinear P hP
  have hbound : ∀ (N : ℕ) (ω : Config), (PartC.rayPacking ω N : ℝ) ≤ ((2 * N + 1 : ℕ) ^ 2 : ℕ) := by
    intro N ω
    obtain ⟨g, hg, hd⟩ := PartC.exists_rayPacking ω N
    exact_mod_cast PartC.le_sq_of_pairwise_disjoint g (fun i => (hg i).2.2) hd
  have hint : ∀ N : ℕ, Integrable (fun ω => (PartC.rayPacking ω N : ℝ)) P := by
    intro N
    refine Integrable.of_bound (C := (((2 * N + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ?_ ?_
    · exact ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp (hmeas N)).aestronglyMeasurable
    · exact Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact hbound N ω
  have hmarkov : ∀ N : ℕ, 1 ≤ N →
      P {ω | ε ≤ (PartC.rayPacking ω N : ℝ) / N} ≤
        ENNReal.ofReal (ε⁻¹ * ((∫ ω, (PartC.rayPacking ω N : ℝ) ∂P) / N)) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hεN : 0 < ε * N := mul_pos hε hNpos
    have hset : {ω : Config | ε ≤ (PartC.rayPacking ω N : ℝ) / N} =
        {ω | ε * N ≤ (PartC.rayPacking ω N : ℝ)} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [le_div_iff₀ hNpos]
    rw [hset]
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω => (PartC.rayPacking ω N : ℝ)) (Eventually.of_forall fun ω => Nat.cast_nonneg _)
      (hint N) (ε * N)
    have hreal : P.real {ω | ε * N ≤ (PartC.rayPacking ω N : ℝ)} ≤
        ε⁻¹ * ((∫ ω, (PartC.rayPacking ω N : ℝ) ∂P) / N) := by
      have h1 : P.real {ω | ε * N ≤ (PartC.rayPacking ω N : ℝ)} ≤
          (∫ ω, (PartC.rayPacking ω N : ℝ) ∂P) / (ε * N) := by
        rw [le_div_iff₀ hεN]
        linarith
      have h2 : (∫ ω, (PartC.rayPacking ω N : ℝ) ∂P) / (ε * N) =
          ε⁻¹ * ((∫ ω, (PartC.rayPacking ω N : ℝ) ∂P) / N) := by
        field_simp
      rw [← h2]
      exact h1
    calc P {ω | ε * N ≤ (PartC.rayPacking ω N : ℝ)}
        = ENNReal.ofReal (P.real {ω | ε * N ≤ (PartC.rayPacking ω N : ℝ)}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have hlim' : Tendsto (fun N : ℕ => ENNReal.ofReal (ε⁻¹ * ((∫ ω, (PartC.rayPacking ω N : ℝ) ∂P) / N)))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hlim.const_mul ε⁻¹)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => bot_le) ((eventually_ge_atTop 1).mono hmarkov)

end AhlbergHoffman.A2.PartE
