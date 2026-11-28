/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core

/-!
# The slope of the limit mixture lies in the window

The two mean identities (convergence of the edge means and telescoping) are taken as
hypotheses of `measure_slope_eq_mem_Icc_proof_of`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

private theorem slopeLaw_plane_ext {r s : Plane →L[ℝ] ℝ}
    (h0 : r (toPlane (1, 0)) = s (toPlane (1, 0))) (h1 : r (toPlane (0, 1)) = s (toPlane (0, 1))) :
    r = s := by
  ext x
  have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
    ext i; fin_cases i <;> simp [toPlane]
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1]

/-- **The mean slope of the limit**, from the two mean identities. -/
theorem measure_slope_eq_mem_Icc_proof_of (P : Measure Config) [IsProbabilityMeasure P]
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (Lam : Config → ℝ) (l₁ l₂ : ℝ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    (hqpos : ∀ m, 0 < (P.prod (uniformBox (L m))) (S m))
    (hLI : ∀ m, IntegrableOn (fun p => Lam p.1) (S m) (P.prod (uniformBox (L m)))) (φ : ℕ → ℕ) (Q : Measure (Config × CocycleSpace))
    (hD127 : ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), Tendsto (fun m =>
      ∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) (hqpos (φ m)))) atTop (𝓝 (∫ x, x.2.1 0 e ∂Q)))
    (hD128 : (∀ m, lamMean P Lam (S (φ m)) (hS (φ m)) (L (φ m)) (hqpos (φ m)) (hLI (φ m)) ∈ Icc l₁ l₂) ∧
      ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), Tendsto (fun m =>
        (∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) (hqpos (φ m)))) -
          (a (toPlane e) + lamMean P Lam (S (φ m)) (hS (φ m)) (L (φ m)) (hqpos (φ m)) (hLI (φ m)) * (b - a) (toPlane e))) atTop (𝓝 0))
    (hst : IsStationaryLaw P Q)
    (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hRab : ∀ᵐ p ∂Q, (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨
      (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0))
    (hRmean : ∀ z : ℤ × ℤ, ∫ p, R p (toPlane z) ∂Q = ∫ p, p.2.1 0 z ∂Q) :
    (Q {p | R p = b}).toReal ∈ Icc l₁ l₂ := by
  classical
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have := hst.1
    have h2 : (Q.map Prod.fst) univ = 1 := by rw [this]; exact measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h2
  have hAm : MeasurableSet {p : Config × CocycleSpace | R p = b} := by
    have : {p : Config × CocycleSpace | R p = b} =
        {p | R p (toPlane (1, 0)) = b (toPlane (1, 0))} ∩
          {p | R p (toPlane (0, 1)) = b (toPlane (0, 1))} := by
      ext p
      refine ⟨fun h => by have h' : R p = b := h; exact ⟨(by show R p (toPlane (1, 0)) = _; rw [h']), (by show R p (toPlane (0, 1)) = _; rw [h'])⟩, fun h => slopeLaw_plane_ext h.1 h.2⟩
    rw [this]
    exact (measurableSet_eq_fun (hRm _) measurable_const).inter
      (measurableSet_eq_fun (hRm _) measurable_const)
  set A : Set (Config × CocycleSpace) := {p | R p = b} with hA
  set lam : ℝ := (Q A).toReal with hlam
  -- the mean of `R` on the two edges
  have hmean : ∀ e : ℤ × ℤ, ∫ p, R p (toPlane e) ∂Q =
      a (toPlane e) + lam * (b - a) (toPlane e) := by
    intro e
    have hae : ∀ᵐ p ∂Q, R p (toPlane e) =
        a (toPlane e) + A.indicator (fun _ => (b - a) (toPlane e)) p := by
      filter_upwards [hRab] with p hp
      rcases hp with ⟨h, -⟩ | ⟨h, -⟩
      · by_cases hpA : p ∈ A
        · have : R p = b := hpA
          have hba : b = a := by rw [← this, h]
          simp [indicator_of_mem hpA, h, hba]
        · simp [indicator_of_notMem hpA, h]
      · have hpA : p ∈ A := h
        simp [indicator_of_mem hpA, h]
    rw [integral_congr_ae hae, integral_add (integrable_const _), integral_indicator hAm]
    · simp [hlam, Measure.real, mul_comm]
    · exact (integrable_const _).indicator hAm
  obtain ⟨e, he, hΔ⟩ : ∃ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), (b - a) (toPlane e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hab.2.2.1 (slopeLaw_plane_ext ?_ ?_)
    · have := hcon (1, 0) (by simp)
      simp at this; linarith
    · have := hcon (0, 1) (by simp)
      simp at this; linarith
  set Δ : ℝ := (b - a) (toPlane e) with hΔdef
  have h1 := hD127 e he
  have h2 := hD128.2 e he
  have hlim : Tendsto (fun m => lamMean P Lam (S (φ m)) (hS (φ m)) (L (φ m)) (hqpos (φ m)) (hLI (φ m))) atTop (𝓝 lam) := by
    have h3 : Tendsto (fun m => (a (toPlane e) + lamMean P Lam (S (φ m)) (hS (φ m)) (L (φ m)) (hqpos (φ m)) (hLI (φ m)) * Δ)) atTop
        (𝓝 (a (toPlane e) + lam * Δ)) := by
      have h4 := h1.sub h2
      have h5 : (∫ x, x.2.1 0 e ∂Q) - 0 = a (toPlane e) + lam * Δ := by
        rw [sub_zero, ← hRmean e, hmean e]
      rw [h5] at h4
      refine h4.congr fun m => ?_
      ring
    have h6 := (h3.sub_const (a (toPlane e))).div_const Δ
    have h7 : (a (toPlane e) + lam * Δ - a (toPlane e)) / Δ = lam := by
      field_simp; ring
    rw [h7] at h6
    refine h6.congr fun m => ?_
    field_simp; ring
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hD128.1)

end AhlbergHoffman.A2.PartD
