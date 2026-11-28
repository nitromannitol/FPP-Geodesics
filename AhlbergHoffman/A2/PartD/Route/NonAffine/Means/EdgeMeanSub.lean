/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.SubMeanBound
public import AhlbergHoffman.Infra.WeakLimit
public import AhlbergHoffman.R418.Exist.Limit
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.A2.Core

/-!
# The mean of the edge increment along `Q_m^#`

`λ_m = lamMean ∈ [λ₁, λ₂]`, and `E_{Q_m^#}[b(0, e)] - (a(e) + λ_m Δ_J(e)) → 0`: the difference is
`q⁻¹ ∫_S ρ_m`, and `ρ_m` is bounded by the telescoping bound `ε_m` and by the passage-time average; the
truncation `min (ε, Y) ≤ min (ε, M + c) + (Y - M - c)⁺` replaces the Vitali argument.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

section Aux

variable {P : Measure Config} [IsProbabilityMeasure P]

theorem lamMean_mem_Icc {Lam : Config → ℝ} (hLam : Measurable Lam) {Es : Set Config} {l₁ l₂ : ℝ}
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S)
    (hSE : ∀ p ∈ S, p.1 ∈ Es) {N : ℕ} (hq0 : (P.prod (uniformBox N)) S ≠ 0) :
    lamMean P Lam S hS N (pos_iff_ne_zero.2 hq0)
      (integrableOn_comp_fst_of_mem_Icc P hLam hS N fun p hp => hEΛ p.1 (hSE p hp)) ∈ Icc l₁ l₂ := by
  have hqt : (P.prod (uniformBox N)) S ≠ ∞ := measure_ne_top _ _
  have hqpos : 0 < ((P.prod (uniformBox N)) S).toReal := ENNReal.toReal_pos hq0 hqt
  have : IsFiniteMeasure ((P.prod (uniformBox N)).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hqt.symm.symm⟩
  have hb : ∀ᵐ p ∂((P.prod (uniformBox N)).restrict S), Lam p.1 ∈ Icc l₁ l₂ :=
    ae_restrict_of_forall_mem hS fun p hp => hEΛ _ (hSE p hp)
  have hint : Integrable (fun p : Config × (ℤ × ℤ) => Lam p.1)
      ((P.prod (uniformBox N)).restrict S) :=
    Integrable.of_bound (hLam.comp measurable_fst).aestronglyMeasurable (max |l₁| |l₂|)
      (hb.mono fun p hp => by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hp.1 hp.2)
  have hvol : ((P.prod (uniformBox N)).restrict S).real univ =
      ((P.prod (uniformBox N)) S).toReal := by
    simp [Measure.real]
  have hup : ∫ p in S, Lam p.1 ∂(P.prod (uniformBox N)) ≤
      ((P.prod (uniformBox N)) S).toReal * l₂ := by
    have := integral_mono_ae hint (integrable_const l₂) (hb.mono fun p hp => hp.2)
    simpa [integral_const, hvol] using this
  have hlo : ((P.prod (uniformBox N)) S).toReal * l₁ ≤ ∫ p in S, Lam p.1 ∂(P.prod (uniformBox N)) := by
    have := integral_mono_ae (integrable_const l₁) hint (hb.mono fun p hp => hp.1)
    simpa [integral_const, hvol] using this
  unfold lamMean
  constructor
  · rw [le_inv_mul_iff₀ hqpos]; exact hlo
  · rw [inv_mul_le_iff₀ hqpos]; exact hup

theorem integrable_lam_restrict {Lam : Config → ℝ} (hLam : Measurable Lam) {Es : Set Config}
    {l₁ l₂ : ℝ} (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂) {S : Set (Config × (ℤ × ℤ))}
    (hS : MeasurableSet S) (hSE : ∀ p ∈ S, p.1 ∈ Es) {N : ℕ} :
    Integrable (fun p : Config × (ℤ × ℤ) => Lam p.1) ((P.prod (uniformBox N)).restrict S) := by
  have : IsFiniteMeasure ((P.prod (uniformBox N)).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (measure_ne_top _ _)⟩
  have hb : ∀ᵐ p ∂((P.prod (uniformBox N)).restrict S), Lam p.1 ∈ Icc l₁ l₂ :=
    ae_restrict_of_forall_mem hS fun p hp => hEΛ _ (hSE p hp)
  exact Integrable.of_bound (hLam.comp measurable_fst).aestronglyMeasurable (max |l₁| |l₂|)
    (hb.mono fun p hp => by
      rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hp.1 hp.2)

variable {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

theorem edge_diff_eq (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (e : ℤ × ℤ)
    (hint : Integrable (fun ω => (passageTime ω 0 e : ℝ)) P) (a b : Plane →L[ℝ] ℝ)
    {Lam : Config → ℝ} (hLam : Measurable Lam) {Es : Set Config} {l₁ l₂ : ℝ}
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S)
    (hSE : ∀ p ∈ S, p.1 ∈ Es) {N : ℕ} (hq0 : (P.prod (uniformBox N)) S ≠ 0) :
    (∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm S hS N (pos_iff_ne_zero.2 hq0))) -
        (a (toPlane e) + lamMean P Lam S hS N (pos_iff_ne_zero.2 hq0)
      (integrableOn_comp_fst_of_mem_Icc P hLam hS N fun p hp => hEΛ p.1 (hSE p hp)) * (b - a) (toPlane e)) =
      ((P.prod (uniformBox N)) S).toReal⁻¹ * ∫ p in S, (edgeAvg B N e p - a (toPlane e) -
        Lam p.1 * (b - a) (toPlane e)) ∂(P.prod (uniformBox N)) := by
  have hqt : (P.prod (uniformBox N)) S ≠ ∞ := measure_ne_top _ _
  have hqpos : 0 < ((P.prod (uniformBox N)) S).toReal := ENNReal.toReal_pos hq0 hqt
  have : IsFiniteMeasure ((P.prod (uniformBox N)).restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hqt⟩
  have hI1 : Integrable (edgeAvg B N e) ((P.prod (uniformBox N)).restrict S) :=
    (integrable_edgeAvg hBm hmp hBH e hint N).restrict
  have hI2 : Integrable (fun p : Config × (ℤ × ℤ) => Lam p.1 * (b - a) (toPlane e))
      ((P.prod (uniformBox N)).restrict S) :=
    (integrable_lam_restrict (P := P) hLam hEΛ hS hSE (N := N)).mul_const ((b - a) (toPlane e))
  have hI3 : Integrable (fun p : Config × (ℤ × ℤ) => edgeAvg B N e p - a (toPlane e))
      ((P.prod (uniformBox N)).restrict S) := hI1.sub (integrable_const _)
  have hvol : ((P.prod (uniformBox N)).restrict S).real univ =
      ((P.prod (uniformBox N)) S).toReal := by
    simp [Measure.real]
  rw [integral_edge_empMixture hHm hBm hmp hBH e hint S N hS (pos_iff_ne_zero.2 hq0)]
  rw [integral_sub hI3 hI2, integral_sub hI1 (integrable_const _),
    integral_mul_const, integral_const]
  unfold lamMean
  rw [hvol, smul_eq_mul]
  field_simp
  ring

end Aux

/-- **Telescoping**: `λ_m := q_m⁻¹ E[1_{S_m} Λ] ∈ [λ₁, λ₂]` and
`E_{Q_m^#}[b(0, e_i)] = a(e_i) + λ_m Δ_J(e_i) + o(1)` for `e_i ∈ {e₁, e₂}`: telescoping along the rows and
columns of `U + K_{L_m}` gives the average `a(e_i) + Λ Δ_J(e_i) + ρ_{m,i}`, `|ρ_{m,i}| ≤ ε_m(ω)` (all `z`
involved lie in `K_{3 L_m}`), and `ρ` is negligible in expectation by Vitali (`min(ε_m, Y_{m,i})`, the moment
condition in A2, stationarity, Minkowski). -/
theorem tendsto_integral_edge_mixture_sub_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) (Es : Set Config) (hEs : MeasurableSet Es) (Lam : Config → ℝ) (hLam : Measurable Lam)
    (l₁ l₂ : ℝ)
    (hEΛ : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) (hSE : ∀ m, ∀ p ∈ S m, p.1 ∈ Es)
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) :
    (∀ m, lamMean P Lam (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
        (integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) ∈
        Icc l₁ l₂) ∧
      ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), Tendsto (fun m =>
        (∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)))) -
          (a (toPlane e) + lamMean P Lam (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
            (integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) *
              (b - a) (toPlane e))) atTop (𝓝 0) := by
  have hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have hq0 : ∀ m, (P.prod (uniformBox (L m))) (S m) ≠ 0 := fun m =>
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hqs) (hq m)).ne'
  have hEΛ1 : ∀ ω ∈ Es, Lam ω ∈ Icc l₁ l₂ := fun ω hω => (hEΛ ω hω).1
  refine ⟨fun m => lamMean_mem_Icc hLam hEΛ1 (hS m) (hSE m) (hq0 m), ?_⟩
  intro e he
  have he' : e = (1, 0) ∨ e = (0, 1) := by simpa using he
  have hint : Integrable (fun ω => (passageTime ω 0 e : ℝ)) P :=
    integrable_passageTime_of_moment hP.moment 0 e
  set c : ℝ := |a (toPlane e)| + max |l₁| |l₂| * |(b - a) (toPlane e)| with hcdef
  have hc : ∀ ω ∈ Es, |a (toPlane e)| + |Lam ω| * |(b - a) (toPlane e)| ≤ c := by
    intro ω hω
    have h1 : |Lam ω| ≤ max |l₁| |l₂| := abs_le_max_abs_abs (hEΛ1 ω hω).1 (hEΛ1 ω hω).2
    rw [hcdef]
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg ((b - a) (toPlane e)))
    linarith
  have hI : ∀ M : ℝ, Tendsto (fun m => ∫⁻ ω, Es.indicator (fun ω =>
      ENNReal.ofReal (min (epsBox B a b Lam (L m) ω) (M + c))) ω ∂P) atTop (𝓝 0) := by
    intro M
    have := tendsto_lintegral_of_dominated_convergence (μ := P)
      (F := fun m => Es.indicator (fun ω => ENNReal.ofReal (min (epsBox B a b Lam (L m) ω) (M + c))))
      (f := fun _ => 0) (fun _ => ENNReal.ofReal (M + c))
      (fun m => (((measurable_epsBox hBm a b hLam (L m)).min measurable_const).ennreal_ofReal).indicator hEs)
      (fun m => ae_of_all _ fun ω => by
        by_cases hω : ω ∈ Es
        · rw [Set.indicator_of_mem hω]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        · rw [Set.indicator_of_notMem hω]; exact zero_le)
      (by simp) (ae_of_all _ fun ω => by
        by_cases hω : ω ∈ Es
        · simp only [Set.indicator_of_mem hω]
          have h1 := (hEΛ ω hω).2
          have h2 : Tendsto (fun m => min (epsBox B a b Lam (L m) ω) (M + c)) atTop
              (𝓝 (min 0 (M + c))) := h1.min tendsto_const_nhds
          have h3 := (ENNReal.tendsto_ofReal h2)
          have h4 : ENNReal.ofReal (min 0 (M + c)) = 0 :=
            ENNReal.ofReal_of_nonpos (min_le_left _ _)
          rwa [h4] at h3
        · simp only [Set.indicator_of_notMem hω]; exact tendsto_const_nhds)
    simpa using this
  have htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P ≤
      ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨M, _, hM⟩ := R418.Exist.exists_lintegral_ofReal_sub_le hint hε
    exact ⟨M, hM⟩
  have hd : ∀ M : ℝ, ∀ᶠ m in atTop, ENNReal.ofReal |(∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)))) -
      (a (toPlane e) + lamMean P Lam (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
      (integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) * (b - a) (toPlane e))| ≤
      (ENNReal.ofReal qs)⁻¹ * (∫⁻ ω, Es.indicator (fun ω =>
        ENNReal.ofReal (min (epsBox B a b Lam (L m) ω) (M + c))) ω ∂P +
        ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P) := by
    intro M
    filter_upwards [hL.eventually_ge_atTop 1] with m hm
    have hqt : (P.prod (uniformBox (L m))) (S m) ≠ ∞ := measure_ne_top _ _
    have hqpos : 0 < ((P.prod (uniformBox (L m))) (S m)).toReal := ENNReal.toReal_pos (hq0 m) hqt
    have hqs' : qs ≤ ((P.prod (uniformBox (L m))) (S m)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hqt).1 (hq m)
    rw [edge_diff_eq hHm hBm hmp hBH e hint a b hLam hEΛ1 (hS m) (hSE m) (hq0 m), abs_mul,
      abs_of_pos (inv_pos.2 hqpos), ENNReal.ofReal_mul (inv_pos.2 hqpos).le]
    refine mul_le_mul' ?_ ?_
    · rw [ENNReal.ofReal_inv_of_pos hqpos]
      exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hqs')
    · rw [← Real.enorm_eq_ofReal_abs]
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_rho_le hBm hmp hBH hLam hEs he' hc (hS m) (hSE m) hm M)
  have key := tendsto_zero_of_trunc (d := fun m => (∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)))) -
      (a (toPlane e) + lamMean P Lam (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))
      (integrableOn_comp_fst_of_mem_Icc P hLam (hS m) (L m) fun p hp => (hEΛ p.1 (hSE m p hp)).1) * (b - a) (toPlane e))) hqs
    (fun m M => ∫⁻ ω, Es.indicator (fun ω =>
        ENNReal.ofReal (min (epsBox B a b Lam (L m) ω) (M + c))) ω ∂P)
    (fun M => ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P) hI htail hd
  exact key

end AhlbergHoffman.A2.PartD
