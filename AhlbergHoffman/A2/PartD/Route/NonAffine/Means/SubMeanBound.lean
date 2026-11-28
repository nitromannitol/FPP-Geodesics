/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.SubMeanFormula

/-!
# The truncation bound for the remainder of the telescoping statement

For `p = (ω, U) ∈ S`, the remainder `ρ(p) = avg_k B(U + k, U + k + e) - a(e) - Λ(ω) Δ_J(e)` satisfies both
`|ρ| ≤ ε_N(ω)` (telescoping) and `|ρ| ≤ avg_k T(U + k, U + k + e) + c` (domination), hence
`|ρ| ≤ min (ε_N, M + c) + avg_k (T_k - M)⁺`; integrating gives a bound by a vanishing term plus a tail.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The error `ε_N(ω) = N⁻¹ sup_{z ∈ K_{3N}} |B(0, z) - a(z) - Λ(ω) Δ_J(z)|` of the affine approximation. -/
noncomputable def epsBox (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (a b : Plane →L[ℝ] ℝ) (Lam : Config → ℝ)
    (N : ℕ) (ω : Config) : ℝ :=
  (⨆ z : (boxFinset (3 * N) : Set (ℤ × ℤ)),
    |B ω 0 z - a (toPlane z) - Lam ω * (b - a) (toPlane z)|) / (N : ℝ)

theorem measurable_epsBox {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (a b : Plane →L[ℝ] ℝ) {Lam : Config → ℝ}
    (hLam : Measurable Lam) (N : ℕ) : Measurable (epsBox B a b Lam N) := by
  unfold epsBox
  refine Measurable.div_const (Measurable.iSup fun z => ?_) _
  exact continuous_abs.measurable.comp (((hBm 0 z).sub_const _).sub (hLam.mul_const _))

theorem ofReal_avg_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ENNReal.ofReal ((s.card : ℝ)⁻¹ * ∑ k ∈ s, f k) =
      (s.card : ℝ≥0∞)⁻¹ * ∑ k ∈ s, ENNReal.ofReal (f k) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_sum_of_nonneg fun k _ => hf k,
    ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]

theorem ofReal_max_zero_eq (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · simp [h, ENNReal.ofReal_of_nonpos]
  · simp [h]

variable {P : Measure Config} [IsProbabilityMeasure P] {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
  {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

/-- The pointwise bound of the remainder on `S`. -/
theorem abs_rho_le_trunc {a b : Plane →L[ℝ] ℝ} {Lam : Config → ℝ} {N : ℕ} (hN : 1 ≤ N) {ω : Config}
    {g : ℕ → ℤ × ℤ} (hB : IsBusemann ω g (B ω)) {U : ℤ × ℤ} (hU : U ∈ boxFinset N)
    {e : ℤ × ℤ} (he : e = (1, 0) ∨ e = (0, 1)) {c M : ℝ}
    (hc : |a (toPlane e)| + |Lam ω| * |(b - a) (toPlane e)| ≤ c) :
    |edgeAvg B N e (ω, U) - a (toPlane e) - Lam ω * (b - a) (toPlane e)| ≤
      min (epsBox B a b Lam N ω) (M + c) +
        ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N,
          max ((passageTime ω (U + k) (U + k + e) : ℝ) - M) 0 := by
  have hcoc : IsCocycle (B ω) := fun x y z => R418.isBusemann_add hB x y z
  have hcard : ((boxFinset N).card : ℝ) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  refine truncSplit_bound (fun k => (passageTime ω (U + k) (U + k + e) : ℝ)) hcard ?_ ?_
  · have := abs_boxAverage_cocycle_sub_le hcoc a b (Lam ω) hN hU he
    unfold edgeAvg epsBox
    simpa [div_eq_inv_mul] using this
  · unfold edgeAvg
    have h1 : |((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, B ω (U + k) (U + k + e)| ≤
        ((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, (passageTime ω (U + k) (U + k + e) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        R418.isBusemann_abs_le hB _ _)
    have h2 := abs_sub (((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, B ω (U + k) (U + k + e) -
      a (toPlane e)) (Lam ω * (b - a) (toPlane e))
    have h3 := abs_sub (((boxFinset N).card : ℝ)⁻¹ * ∑ k ∈ boxFinset N, B ω (U + k) (U + k + e))
      (a (toPlane e))
    rw [abs_mul] at h2
    linarith

theorem lintegral_rho_le (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) {a b : Plane →L[ℝ] ℝ} {Lam : Config → ℝ}
    (hLam : Measurable Lam) {Es : Set Config} (hEs : MeasurableSet Es) {e : ℤ × ℤ}
    (he : e = (1, 0) ∨ e = (0, 1)) {c : ℝ}
    (hc : ∀ ω ∈ Es, |a (toPlane e)| + |Lam ω| * |(b - a) (toPlane e)| ≤ c)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (hSE : ∀ p ∈ S, p.1 ∈ Es) {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) :
    ∫⁻ p in S, ‖edgeAvg B N e p - a (toPlane e) - Lam p.1 * (b - a) (toPlane e)‖ₑ
        ∂(P.prod (uniformBox N)) ≤
      ∫⁻ ω, Es.indicator (fun ω => ENNReal.ofReal (min (epsBox B a b Lam N ω) (M + c))) ω ∂P +
        ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P := by
  set g : Config → ℝ≥0∞ := fun ω => ENNReal.ofReal (min (epsBox B a b Lam N ω) (M + c)) with hg
  have hgm : Measurable g :=
    ((measurable_epsBox hBm a b hLam N).min measurable_const).ennreal_ofReal
  have hne : (boxFinset N).Nonempty := Finset.card_pos.1 (card_boxFinset_pos N)
  set G1 : Config × (ℤ × ℤ) → ℝ≥0∞ := fun p => Es.indicator g p.1 with hG1
  set G2 : Config × (ℤ × ℤ) → ℝ≥0∞ := fun p => ((boxFinset N).card : ℝ≥0∞)⁻¹ *
    ∑ k ∈ boxFinset N, ENNReal.ofReal (max ((passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) - M) 0)
    with hG2
  have hTk : ∀ k : ℤ × ℤ, Measurable fun p : Config × (ℤ × ℤ) =>
      ENNReal.ofReal (max ((passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) - M) 0) := fun k =>
    ((measurable_from_prod_countable_left fun U =>
      Shape.measurable_passageTime_real (U + k) (U + k + e) :
        Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ)).sub_const
        M |>.max measurable_const).ennreal_ofReal
  have hG1m : Measurable G1 := (hgm.indicator hEs).comp measurable_fst
  have hG2m : Measurable G2 := Measurable.const_mul (Finset.measurable_sum _ fun k _ => hTk k) _
  have hae : ∀ᵐ p ∂(P.prod (uniformBox N)).restrict S,
      ‖edgeAvg B N e p - a (toPlane e) - Lam p.1 * (b - a) (toPlane e)‖ₑ ≤ G1 p + G2 p := by
    rw [ae_restrict_iff' hS]
    filter_upwards [ae_snd_mem_boxFinset P N, ae_fst_of_ae P hBH N] with p hp2 hpB hpS
    obtain ⟨ω, U⟩ := p
    have hω : ω ∈ Es := hSE _ hpS
    have h1 := abs_rho_le_trunc (a := a) (b := b) (Lam := Lam) hN hpB hp2 he (M := M) (hc ω hω)
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    have hnn : ∀ k, 0 ≤ max ((passageTime ω (U + k) (U + k + e) : ℝ) - M) 0 := fun k => le_max_right _ _
    refine ENNReal.ofReal_add_le.trans ?_
    have e2 := ofReal_avg_sum (boxFinset N) hne _ hnn
    simp only [hG1, hG2, Set.indicator_of_mem hω]
    rw [e2]
  have hI2 : ∫⁻ p, G2 p ∂(P.prod (uniformBox N)) = ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P := by
    simp only [hG2]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hTk k),
      lintegral_finsetSum _ fun k _ => hTk k]
    have hk : ∀ k ∈ boxFinset N, ∫⁻ p, ENNReal.ofReal (max ((passageTime p.1 (p.2 + k) (p.2 + k + e) : ℝ) - M) 0)
        ∂(P.prod (uniformBox N)) = ∫⁻ ω, ENNReal.ofReal ((passageTime ω 0 e : ℝ) - M) ∂P := by
      intro k _
      have := lintegral_passageTime_shift P hmp N (fun t => ENNReal.ofReal (max (t - M) 0))
        (by fun_prop) k e
      rw [this]
      exact lintegral_congr fun ω => ofReal_max_zero_eq _
    rw [Finset.sum_congr rfl hk]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]
  calc _ ≤ ∫⁻ p in S, (G1 p + G2 p) ∂(P.prod (uniformBox N)) := lintegral_mono_ae hae
    _ ≤ ∫⁻ p, (G1 p + G2 p) ∂(P.prod (uniformBox N)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, G1 p ∂(P.prod (uniformBox N)) + ∫⁻ p, G2 p ∂(P.prod (uniformBox N)) :=
        lintegral_add_left hG1m _
    _ = _ := by
        rw [hI2]
        congr 1
        exact lintegral_fst_uniformBox P N (hgm.indicator hEs)

end AhlbergHoffman.A2.PartD
