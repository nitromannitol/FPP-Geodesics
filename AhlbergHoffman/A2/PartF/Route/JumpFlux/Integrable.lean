/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableBound
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableMeasurable
public import AhlbergHoffman.A2.Shape.MomentsAux

/-!
# Absolute summability and integrability of the vertical flux

Part (1): the finite total jump
bound (`IntegrableBound`) gives summability and `∑ ≤ 4 T(0, e₁)`. Part (2): `T(0, e₁)` is integrable by the
moment condition. Part (3): the flux `ξ` is measurable on the Borel full event of the enumeration
(`IntegrableMeasurable`) and dominated by `4 T(0, e₁)`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- A nonnegative function on slopes whose finite partial sums over a set are bounded by `c` is
summable over that set, with sum at most `c`. -/
theorem summable_tsum_le_of_finset_bound {s : Set Slope} {f : Slope → ℝ} (hf : ∀ ρ, 0 ≤ f ρ)
    {c : ℝ} (h : ∀ F : Finset Slope, (∀ ρ ∈ F, ρ ∈ s) → ∑ ρ ∈ F, f ρ ≤ c) :
    Summable (fun ρ : ↥s => f ρ) ∧ ∑' ρ : ↥s, f ρ ≤ c := by
  have h' : ∀ u : Finset ↥s, ∑ ρ ∈ u, f ρ ≤ c := by
    intro u
    have := h (u.map (Function.Embedding.subtype _)) (by
      intro ρ hρ
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hρ
      exact a.2)
    rwa [Finset.sum_map] at this
  exact ⟨summable_of_sum_le (fun ρ => hf ρ) h', Real.tsum_le_of_sum_le (fun ρ => hf ρ) h'⟩

end JumpFluxAux

open JumpFluxAux in
/-- **Summability and integrability of the flux.** -/
theorem Route.F535 (hF219 : Stmt.F219) (hF230 : Stmt.F230) (hF531 : Stmt.F531) (hF532 : Stmt.F532)
    (hF534 : Stmt.F534) (hF222 : Stmt.F222) : Stmt.F535 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO J' hJ'
  have hArc := hJ.isChartArc
  have hinj := OneSidedLimitsAux.chart_r_injOn_for_limits hF230 hArc
  have hρl : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hlt : Chart.r J.ρl < Chart.r J.ρr :=
    (ChartAux.isRationalBin_endpoints hF230 hArc).2.2.2.2
  have hl : ∀ ρ ∈ J.int μ, Chart.r J.ρl < Chart.r ρ := fun ρ hρ =>
    ChartAux.r_left_lt_of_mem_int hF230 hArc.2.2.2.1 hArc.2.2.2.2.2 hρ
  have hr : ∀ ρ ∈ J.int μ, Chart.r ρ < Chart.r J.ρr := fun ρ hρ =>
    ChartAux.r_lt_right_of_mem_int hF230 hArc.2.2.2.2.1 hArc.2.2.2.2.2 hρ
  have hbound : ∀ᵐ ω ∂P,
      Summable (fun ρ : ↥(J' ω) =>
        |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))|) ∧
      ∑' ρ : ↥(J' ω), |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))| ≤
        4 * (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ) := by
    filter_upwards [hF219 P hP hμ hQ hC hJ hO, hF531 P hP hμ hQ hC hJ, hF532 P hP hμ hQ hC hJ hO]
      with ω h219 h531 h532
    have hdom : ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex, |O.Bp ρ ω x y| ≤ (passageTime ω x y : ℝ) ∧
        |O.Bm ρ ω x y| ≤ (passageTime ω x y : ℝ) := fun ρ hρ x y =>
      ⟨(h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.1 x y,
        (h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.1 x y⟩
    have h531' := h531 0 ((1 : ℤ), (0 : ℤ))
    have h532' := h532 0 ((1 : ℤ), (0 : ℤ))
    have hdom' : ∀ ρ ∈ slopeSet P ∩ J.int μ, |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ))| ≤
        (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ) ∧
        |O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))| ≤ (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ) :=
      fun ρ hρ => hdom ρ hρ 0 ((1 : ℤ), (0 : ℤ))
    refine summable_tsum_le_of_finset_bound (s := J' ω)
      (f := fun ρ => |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))|)
      (c := 4 * (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ)) (fun ρ => abs_nonneg _) ?_
    intro F hF
    exact sum_jumps_le (P := P) (μ := μ) (Q := Q) (C := C) (J := J) (O := O) 0
      ((1 : ℤ), (0 : ℤ)) ω hinj hlt hl hr hρl hdom' h531' h532' F
      (fun ρ hρ => mem_slopeSet_inter_int_of_mem hJ' (hF ρ hρ))
  refine ⟨hbound, integrable_passageTime_of_moment' hP.moment 0 ((1 : ℤ), (0 : ℤ)), ?_⟩
  obtain ⟨Ω₂, dom, ρm, -, hΩ₂ae, hdom, hρm, henum⟩ := hF534 P hP hμ hQ hC hJ hO
  obtain ⟨E, hE, hE0, hEB⟩ := hF222 P hP hμ hQ hC hJ hO
  have hsumΔ : ∀ᵐ ω ∂P, Summable (fun ρ : ↥(J' ω) =>
      O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))) := by
    filter_upwards [hbound] with ω h
    exact h.1.of_abs
  have hmeas := aemeasurable_flux hJ' Ω₂ dom ρm hΩ₂ae hdom hρm henum E hE (mem_ae_iff.2 hE0)
    0 ((1 : ℤ), (0 : ℤ)) ((hEB 0 ((1 : ℤ), (0 : ℤ))).2.2.1.sub (hEB 0 ((1 : ℤ), (0 : ℤ))).2.2.2.1)
    hsumΔ
  refine Integrable.mono' (((integrable_passageTime_of_moment' hP.moment 0
    ((1 : ℤ), (0 : ℤ))).const_mul 4)) hmeas.aestronglyMeasurable ?_
  filter_upwards [hbound] with ω h
  rw [Real.norm_eq_abs]
  calc |∑' ρ : ↥(J' ω), (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))|
      ≤ ∑' ρ : ↥(J' ω), |O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun ρ : ↥(J' ω) => O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))
          (by simpa only [Real.norm_eq_abs] using h.1)
    _ ≤ 4 * (passageTime ω 0 ((1 : ℤ), (0 : ℤ)) : ℝ) := h.2

end AhlbergHoffman.A2.PartF
