/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Bigeo.Part2.TripleLawAux

/-!
# Set-up helpers for P2-20: the law of the base environment and the choice of `η`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem eq_infinitePi_edgeLaw (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    P = Measure.infinitePi fun _ : Edge => edgeLaw P := by
  obtain ⟨F, hF, hiid, -, -⟩ := hP
  have hlaw : edgeLaw P = F := by
    unfold edgeLaw
    exact (hiid.2 (hEdge 0)).map_eq
  rw [hlaw]
  have h := ProbabilityTheory.iIndepFun.hasLaw_infinitePi
    (X := fun (e : Edge) (ω : Config) => ω e) (μ := fun _ => F) hiid.2 hiid.1
    measurable_id.aemeasurable
  simpa using h.map_eq

/-- The base environment `X` of the shared triples has the law `P`. -/
theorem map_baseEnv (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) {a₀ b₀ : ℝ≥0}
    (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) (Q : Measure TripleConfig) (hQ : IsTripleLaw P b₀ Q) :
    Q.map baseEnv = P := by
  have := isProbabilityMeasure_tripleFactor hab
  have := isProbabilityMeasure_edgeLaw P
  rw [eq_infinitePi_of_isTripleLaw hab hQ]
  have hfst : (tripleFactor P b₀).map (fun x : ℝ≥0 × ℝ × ℝ≥0 => x.1) = edgeLaw P := by
    unfold tripleFactor
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
    have : IsProbabilityMeasure (ProbabilityTheory.cond (edgeLaw P) (Ici b₀)) :=
      ProbabilityTheory.cond_isProbabilityMeasure (edgeLaw_Ici_ne_zero hab)
    rw [Measure.map_fst_prod]; simp
  have h := Measure.infinitePi_map_pi (μ := fun _ : Edge => tripleFactor P b₀)
    (f := fun _ x => x.1) (fun _ => measurable_fst)
  have e : baseEnv = fun (x : TripleConfig) (i : Edge) => (x i).1 := rfl
  rw [e, h]
  simp only [hfst]
  exact (eq_infinitePi_edgeLaw P hP).symm

/-- **Choice of `η`.** -/
theorem exists_eta (C pa ε : ℝ) (hpa : 0 < pa) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η / (2 * Real.log 2) ≤ pa / 2 ∧ Real.sqrt (Real.exp (C * η ^ 2) - 1) / 2 ≤ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the function `η ↦ √(exp(C η²) - 1)` is continuous at `0` with value `0`
  have hc : Continuous fun η : ℝ => Real.sqrt (Real.exp (C * η ^ 2) - 1) / 2 := by fun_prop
  have h0 : (fun η : ℝ => Real.sqrt (Real.exp (C * η ^ 2) - 1) / 2) 0 = 0 := by simp
  have hev : ∀ᶠ η in nhds (0 : ℝ), Real.sqrt (Real.exp (C * η ^ 2) - 1) / 2 < ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [h0] using hε))
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ / 2) (pa * Real.log 2), lt_min (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have := min_le_right (δ / 2) (pa * Real.log 2)
    nlinarith
  · refine (hδε ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by positivity))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

end AhlbergHoffman.Bigeo.Part2
