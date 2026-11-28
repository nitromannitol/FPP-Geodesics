/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice.RateWitness
import Mathlib.Tactic

/-! # The extreme-point modulus

The endpoint `e = orientEnd f o` of the face is an extreme point of the unit ball. Let `β` be the
coordinate of the other endpoint in the basis `(a, b)`: `β e = 0`, and on the face `β ≥ 0` and
`‖x − e‖ ≤ ‖a − b‖ β x` (`exists_endpoint_coord`). For `γ = angle/(2(‖a − b‖ + 1))` and
`γ' = γ εf / 4`, the unit vectors with `β ≤ −γ'`, or with `‖u − e‖ ≥ angle` and `β ≤ γ`, form a
compact set missing the face, so `μ − h ≥ g > 0` there (`exists_gap`).

For vectors `zᵢ` with `‖Σ zᵢ − N e‖ ≤ dN` and `Σ μ(zᵢ) ≤ (1 + d)N` (from the bounds on `tᵢ`), the
deficits `μ(zᵢ) − h(zᵢ) ≥ 0` sum to at most `(1 + ‖h‖)dN`, and `Σ β(zᵢ) ≤ ‖β‖dN`. With
`φᵢ = (μ(zᵢ) − h(zᵢ))/g` and `rᵢ = β(zᵢ) + γ'μ(zᵢ) + (‖β‖/cμ)φᵢ ≥ 0`, every far index has
`γ μ(zᵢ) ≤ rᵢ + γ φᵢ`; summing gives `γ Σ_T μ(zᵢ) ≤ dK₀N + γ'(1 + d)N ≤ (7/8)γ εf N` for small `d`
(`extreme_modulus_of`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Extraction

section Generic

variable {μ : PlaneNorm}

/-! ### The face coordinates as linear functionals -/

theorem faceCoord_add (f : FlatFace μ) (x y : Plane) :
    faceCoord f (x + y) = faceCoord f x + faceCoord f y := by
  unfold faceCoord
  have : (fun i => (x + y) i) = (fun i => x i) + (fun i => y i) := by funext i; simp
  rw [this, Matrix.mulVec_add]

theorem faceCoord_smul (f : FlatFace μ) (c : ℝ) (x : Plane) :
    faceCoord f (c • x) = c • faceCoord f x := by
  unfold faceCoord
  have : (fun i => (c • x) i) = c • (fun i => x i) := by funext i; simp
  rw [this, Matrix.mulVec_smul]

/-- The `j`-th coordinate in the basis `(a, b)`, as a linear functional. -/
def faceCoordL (f : FlatFace μ) (j : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun x := faceCoord f x j
  map_add' x y := by rw [faceCoord_add]; rfl
  map_smul' c x := by rw [faceCoord_smul]; rfl

theorem faceCoord_segment (f : FlatFace μ) {x : Plane} (hx : x ∈ segment ℝ f.a f.b) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ x = p • f.a + q • f.b ∧ faceCoord f x = ![p, q] := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
  refine ⟨p, q, hp, hq, hpq, rfl, ?_⟩
  have := faceCoord_comb f ![p, q]
  simpa using this

/-- A coordinate vanishing at the endpoint, nonnegative on the face and controlling the distance
to the endpoint along the face. -/
theorem exists_endpoint_coord (f : FlatFace μ) (o : Fin 2) :
    ∃ β : Plane →ₗ[ℝ] ℝ, β (orientEnd f o) = 0 ∧
      ∀ x ∈ segment ℝ f.a f.b, 0 ≤ β x ∧ ‖x - orientEnd f o‖ ≤ ‖f.a - f.b‖ * β x := by
  have hoa : orientEnd f 0 = f.a := by simp [orientEnd]
  have hob : orientEnd f 1 = f.b := by simp [orientEnd]
  have hca : faceCoord f f.a = ![1, 0] := by
    have := faceCoord_comb f ![1, 0]
    simpa using this
  have hcb : faceCoord f f.b = ![0, 1] := by
    have := faceCoord_comb f ![0, 1]
    simpa using this
  have ho : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  rcases ho with rfl | rfl
  · refine ⟨faceCoordL f 1, ?_, fun x hx => ?_⟩
    · rw [hoa]
      show faceCoord f f.a 1 = 0
      rw [hca]; rfl
    · obtain ⟨p, q, hp, hq, hpq, rfl, hc⟩ := faceCoord_segment f hx
      rw [hoa]
      show 0 ≤ faceCoord f (p • f.a + q • f.b) 1 ∧
        ‖p • f.a + q • f.b - f.a‖ ≤ ‖f.a - f.b‖ * faceCoord f (p • f.a + q • f.b) 1
      rw [hc]
      have h1 : (![p, q] : Fin 2 → ℝ) 1 = q := rfl
      rw [h1]
      refine ⟨hq, ?_⟩
      have e : p • f.a + q • f.b - f.a = q • (f.b - f.a) := by
        rw [show p = 1 - q by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, norm_sub_rev f.b f.a, mul_comm]
  · refine ⟨faceCoordL f 0, ?_, fun x hx => ?_⟩
    · rw [hob]
      show faceCoord f f.b 0 = 0
      rw [hcb]; rfl
    · obtain ⟨p, q, hp, hq, hpq, rfl, hc⟩ := faceCoord_segment f hx
      rw [hob]
      show 0 ≤ faceCoord f (p • f.a + q • f.b) 0 ∧
        ‖p • f.a + q • f.b - f.b‖ ≤ ‖f.a - f.b‖ * faceCoord f (p • f.a + q • f.b) 0
      rw [hc]
      have h0 : (![p, q] : Fin 2 → ℝ) 0 = p := rfl
      rw [h0]
      refine ⟨hp, ?_⟩
      have e : p • f.a + q • f.b - f.b = p • (f.a - f.b) := by
        rw [show q = 1 - p by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, mul_comm]

/-- The deficit `μ − h` is bounded below on the unit vectors far from the endpoint. -/
theorem exists_gap (f : FlatFace μ) (o : Fin 2) (β : Plane →ₗ[ℝ] ℝ)
    (hβface : ∀ x ∈ segment ℝ f.a f.b, 0 ≤ β x ∧ ‖x - orientEnd f o‖ ≤ ‖f.a - f.b‖ * β x)
    {angle γ γ' : ℝ} (hγ' : 0 < γ') (hγ : ‖f.a - f.b‖ * γ < angle) :
    ∃ g : ℝ, 0 < g ∧ ∀ u : Plane, μ.1 u = 1 →
      (β u ≤ -γ' ∨ (angle ≤ ‖u - orientEnd f o‖ ∧ β u ≤ γ)) → g ≤ μ.1 u - f.h u := by
  set D := {u : Plane | μ.1 u = 1 ∧ (β u ≤ -γ' ∨ (angle ≤ ‖u - orientEnd f o‖ ∧ β u ≤ γ))}
    with hD
  obtain ⟨cμ, hcμ, hcμle⟩ := AhlbergHoffman.Convex.exists_pos_mul_norm_le μ.2
  have hβc : Continuous β := LinearMap.continuous_of_finiteDimensional β
  have hμc := continuous_mu μ
  have hclosed : IsClosed D :=
    (isClosed_eq hμc continuous_const).inter ((isClosed_le hβc continuous_const).union
      ((isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le hβc continuous_const)))
  have hsub : D ⊆ Metric.closedBall (0 : Plane) (1 / cμ) := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hcμ]
    have := hcμle u
    rw [hu.1] at this
    linarith
  have hcompact : IsCompact D := (isCompact_closedBall (0 : Plane) (1 / cμ)).of_isClosed_subset
    hclosed hsub
  rcases Set.eq_empty_or_nonempty D with hE | hne
  · refine ⟨1, one_pos, fun u hu1 hu2 => ?_⟩
    have hu : u ∈ D := ⟨hu1, hu2⟩
    rw [hE] at hu
    exact absurd hu (Set.notMem_empty u)
  · obtain ⟨u₀, hu₀, hmin⟩ := hcompact.exists_isMinOn hne (hμc.sub f.h.continuous).continuousOn
    refine ⟨μ.1 u₀ - f.h u₀, ?_, fun u hu1 hu2 => hmin ⟨hu1, hu2⟩⟩
    rcases lt_or_eq_of_le (sub_nonneg.mpr (f.dominated u₀)) with h | h
    · exact h
    · exfalso
      have hface : u₀ ∈ segment ℝ f.a f.b := by
        rw [← f.contact_eq]
        exact ⟨hu₀.1.le, by linarith [hu₀.1]⟩
      obtain ⟨hβ0, hdist⟩ := hβface u₀ hface
      rcases hu₀.2 with h1 | ⟨h2, h3⟩
      · linarith
      · have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (f.a - f.b))
        linarith

/-- The extreme-point modulus for any set containing the unit vectors near the endpoint. -/
theorem extreme_modulus_of (f : FlatFace μ) (o : Fin 2) {U : Set Plane} {angle εf : ℝ}
    (hangle : 0 < angle) (hεf : 0 < εf)
    (hU : ∀ y : Plane, μ.1 y = 1 → ‖y - orientEnd f o‖ < angle → y ∈ U) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ sourceExtremeMass f o U εf d := by
  obtain ⟨β, hβe, hβface⟩ := exists_endpoint_coord f o
  set L := ‖f.a - f.b‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  set γ := angle / (2 * (L + 1)) with hγdef
  have hγ : 0 < γ := by positivity
  have hLγ : L * γ < angle := by
    rw [hγdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  set γ' := γ * εf / 4 with hγ'def
  have hγ' : 0 < γ' := by positivity
  obtain ⟨g, hg, hgap⟩ := exists_gap f o β hβface hγ' hLγ
  obtain ⟨cμ, hcμ, hcμle⟩ := AhlbergHoffman.Convex.exists_pos_mul_norm_le μ.2
  set Mβ := ‖LinearMap.toContinuousLinearMap β‖ with hMβ
  have hMβ0 : 0 ≤ Mβ := norm_nonneg _
  have hβle : ∀ x, |β x| ≤ Mβ * ‖x‖ := fun x => by
    have := (LinearMap.toContinuousLinearMap β).le_opNorm x
    rw [Real.norm_eq_abs] at this
    exact this
  set K₁ := Mβ / cμ with hK₁
  have hK₁0 : 0 ≤ K₁ := div_nonneg hMβ0 hcμ.le
  set Hn := ‖f.h‖ with hHn
  have hHn0 : 0 ≤ Hn := norm_nonneg _
  set K₀ := Mβ + (K₁ + γ) * (1 + Hn) / g with hK₀def
  have hK₀ : 0 ≤ K₀ := by positivity
  set d := min (1 / 2) (εf * γ / (2 * (K₀ + 1))) with hd
  have hd0 : 0 < d := lt_min (by norm_num) (by positivity)
  have hd2 : d ≤ 1 / 2 := min_le_left _ _
  refine ⟨d, hd0, by linarith, ?_⟩
  intro ι s T z t n N e excess hn hN hTs hTU hsum _hlow ht hts hex
  -- the total mass
  have hF1 : ∑ i ∈ s, μ.1 (z i) ≤ (1 + d) * N := by
    have h1 : ∑ i ∈ s, (n * μ.1 (z i) - e) ≤ ∑ i ∈ s, t i := Finset.sum_le_sum ht
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : excess + e * s.card ≤ d * N * n := (div_le_iff₀ hn).mp hex
    have h3 : n * ∑ i ∈ s, μ.1 (z i) ≤ n * ((1 + d) * N) := by linarith
    exact le_of_mul_le_mul_left h3 hn
  -- the face functional of the sum
  have hF2 : N - Hn * (d * N) ≤ ∑ i ∈ s, f.h (z i) := by
    rw [← map_sum]
    have h1 : |f.h (∑ i ∈ s, z i - N • orientEnd f o)| ≤ Hn * (d * N) := by
      have := f.h.le_opNorm (∑ i ∈ s, z i - N • orientEnd f o)
      rw [Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsum hHn0)
    rw [map_sub, map_smul, smul_eq_mul, h_orientEnd, mul_one] at h1
    have := (abs_le.mp h1).1
    linarith
  -- the endpoint coordinate of the sum
  have hF3 : ∑ i ∈ s, β (z i) ≤ Mβ * (d * N) := by
    rw [← map_sum]
    have h1 := hβle (∑ i ∈ s, z i - N • orientEnd f o)
    rw [map_sub, map_smul, hβe, smul_zero, sub_zero] at h1
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hsum hMβ0))
  -- pointwise bounds
  set φ : ι → ℝ := fun i => (μ.1 (z i) - f.h (z i)) / g with hφdef
  set rr : ι → ℝ := fun i => β (z i) + γ' * μ.1 (z i) + K₁ * φ i with hrdef
  have hφ0 : ∀ i, 0 ≤ φ i := fun i => div_nonneg (sub_nonneg.mpr (f.dominated _)) hg.le
  have hunit : ∀ i, 0 < μ.1 (z i) → μ.1 ((μ.1 (z i))⁻¹ • z i) = 1 := fun i hpos => by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hgapz : ∀ i, 0 < μ.1 (z i) → (β (z i) ≤ -γ' * μ.1 (z i) ∨
      (angle ≤ ‖(μ.1 (z i))⁻¹ • z i - orientEnd f o‖ ∧ β (z i) ≤ γ * μ.1 (z i))) →
      μ.1 (z i) ≤ φ i := by
    intro i hpos hcase
    have hβu : β ((μ.1 (z i))⁻¹ • z i) = (μ.1 (z i))⁻¹ * β (z i) := by
      rw [map_smul, smul_eq_mul]
    have hhu : f.h ((μ.1 (z i))⁻¹ • z i) = (μ.1 (z i))⁻¹ * f.h (z i) := by
      rw [map_smul, smul_eq_mul]
    have key := hgap _ (hunit i hpos) (by
      rcases hcase with h | ⟨h1, h2⟩
      · left
        rw [hβu, inv_mul_le_iff₀ hpos]
        linarith
      · right
        refine ⟨h1, ?_⟩
        rw [hβu, inv_mul_le_iff₀ hpos]
        linarith)
    rw [hunit i hpos, hhu] at key
    show μ.1 (z i) ≤ (μ.1 (z i) - f.h (z i)) / g
    rw [le_div_iff₀ hg]
    have h1 := mul_le_mul_of_nonneg_left key hpos.le
    have e : μ.1 (z i) * (1 - (μ.1 (z i))⁻¹ * f.h (z i)) = μ.1 (z i) - f.h (z i) := by
      field_simp
    linarith
  have hzero : ∀ i, μ.1 (z i) = 0 → β (z i) = 0 := fun i h0 => by
    rw [μ.2 _ h0, map_zero]
  have hP1 : ∀ i, 0 ≤ rr i := by
    intro i
    show 0 ≤ β (z i) + γ' * μ.1 (z i) + K₁ * φ i
    have hm0 : 0 ≤ μ.1 (z i) := apply_nonneg _ _
    have hK₁φ : 0 ≤ K₁ * φ i := mul_nonneg hK₁0 (hφ0 i)
    have hγm : 0 ≤ γ' * μ.1 (z i) := mul_nonneg hγ'.le hm0
    by_cases hb : -γ' * μ.1 (z i) ≤ β (z i)
    · linarith
    · have hb' := (not_le.mp hb).le
      have hpos : 0 < μ.1 (z i) := by
        rcases lt_or_eq_of_le hm0 with h | h
        · exact h
        · exfalso
          have := hzero i h.symm
          rw [this, ← h] at hb
          exact hb (by norm_num)
      have hle := hgapz i hpos (Or.inl hb')
      have hab : -β (z i) ≤ K₁ * μ.1 (z i) := by
        have h1 := hβle (z i)
        have h2 := hcμle (z i)
        have h3 : ‖z i‖ ≤ μ.1 (z i) / cμ := by rw [le_div_iff₀ hcμ]; linarith
        have h4 : Mβ * ‖z i‖ ≤ Mβ * (μ.1 (z i) / cμ) := mul_le_mul_of_nonneg_left h3 hMβ0
        have h5 : Mβ * (μ.1 (z i) / cμ) = K₁ * μ.1 (z i) := by rw [hK₁]; ring
        linarith [neg_le_abs (β (z i))]
      have := mul_le_mul_of_nonneg_left hle hK₁0
      linarith
  have hP2 : ∀ i ∈ T, γ * μ.1 (z i) ≤ rr i + γ * φ i := by
    intro i hi
    have hm0 : 0 ≤ μ.1 (z i) := apply_nonneg _ _
    have hr := hP1 i
    have hγφ : 0 ≤ γ * φ i := mul_nonneg hγ.le (hφ0 i)
    rcases lt_or_eq_of_le hm0 with hpos | h0
    · by_cases hb : γ * μ.1 (z i) ≤ β (z i)
      · show γ * μ.1 (z i) ≤ β (z i) + γ' * μ.1 (z i) + K₁ * φ i + γ * φ i
        have := mul_nonneg hγ'.le hm0
        have := mul_nonneg hK₁0 (hφ0 i)
        linarith
      · have hfar : angle ≤ ‖(μ.1 (z i))⁻¹ • z i - orientEnd f o‖ := by
          by_contra hcon
          exact hTU i hi (hU _ (hunit i hpos) (not_le.mp hcon))
        have hle := hgapz i hpos (Or.inr ⟨hfar, (not_le.mp hb).le⟩)
        have := mul_le_mul_of_nonneg_left hle hγ.le
        linarith
    · rw [← h0, mul_zero]
      linarith
  -- summation
  have hS1 : γ * ∑ i ∈ T, μ.1 (z i) ≤ ∑ i ∈ s, (rr i + γ * φ i) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ T, γ * μ.1 (z i) ≤ ∑ i ∈ T, (rr i + γ * φ i) := Finset.sum_le_sum hP2
      _ ≤ ∑ i ∈ s, (rr i + γ * φ i) := Finset.sum_le_sum_of_subset_of_nonneg hTs
          (fun i _ _ => add_nonneg (hP1 i) (mul_nonneg hγ.le (hφ0 i)))
  have hS2 : ∑ i ∈ s, (rr i + γ * φ i) =
      ∑ i ∈ s, β (z i) + γ' * ∑ i ∈ s, μ.1 (z i) + (K₁ + γ) * ∑ i ∈ s, φ i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hrdef]
    ring
  have hS3 : ∑ i ∈ s, φ i ≤ (1 + Hn) * (d * N) / g := by
    have e : ∑ i ∈ s, φ i = (∑ i ∈ s, μ.1 (z i) - ∑ i ∈ s, f.h (z i)) / g := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hfin : γ * ∑ i ∈ T, μ.1 (z i) ≤
      Mβ * (d * N) + γ' * ((1 + d) * N) + (K₁ + γ) * ((1 + Hn) * (d * N) / g) := by
    rw [hS2] at hS1
    have h1 := mul_le_mul_of_nonneg_left hF1 hγ'.le
    have h2 := mul_le_mul_of_nonneg_left hS3 (by positivity : (0 : ℝ) ≤ K₁ + γ)
    linarith
  have hg' : g ≠ 0 := hg.ne'
  have hR : Mβ * (d * N) + γ' * ((1 + d) * N) + (K₁ + γ) * ((1 + Hn) * (d * N) / g) =
      d * K₀ * N + γ' * (1 + d) * N := by
    rw [hK₀def]; field_simp; ring
  have hdK : d * K₀ ≤ εf * γ / 2 := by
    have h1 : d ≤ εf * γ / (2 * (K₀ + 1)) := min_le_right _ _
    have h2 : d * K₀ ≤ εf * γ / (2 * (K₀ + 1)) * K₀ := mul_le_mul_of_nonneg_right h1 hK₀
    have h3 : εf * γ / (2 * (K₀ + 1)) * K₀ ≤ εf * γ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hεf hγ]
    linarith
  have hmain : γ * ∑ i ∈ T, μ.1 (z i) ≤ γ * (εf * N) := by
    rw [hR] at hfin
    have h1 : d * K₀ * N ≤ εf * γ / 2 * N := mul_le_mul_of_nonneg_right hdK hN.le
    have h2 : γ' * (1 + d) * N ≤ γ' * (3 / 2) * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hγ'.le) hN.le
    have h3 : γ' * (3 / 2) * N = 3 / 8 * (γ * εf * N) := by rw [hγ'def]; ring
    have h4 : 0 < γ * εf * N := mul_pos (mul_pos hγ hεf) hN
    linarith
  exact le_of_mul_le_mul_left hmain hγ

end Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (f : FlatFace μ) (r : Request (sourceConstants hPF hp hMoment hμ f)) (o : Fin 2)

theorem w_Uf : ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).Uf =
    {x : Plane | 0 < μ.1 x ∧ ‖(μ.1 x)⁻¹ • x - orientEnd f o‖ <
      min (1 / (100 * (sourceFrameBudget f + 1)))
        (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εy /
          (100 * (sourceFrameBudget f + 1)))} := rfl

/-- The extreme-point modulus of the source fine cone and mass tolerance. -/
theorem source_extreme_modulus :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ sourceExtremeMass f o
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).Uf
      ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εf d := by
  have hfb := frameBudget_nonneg f
  have hF : 0 < sourceFrameBudget f + 1 := by linarith
  have hsp : (0 : ℝ) < (r.s : ℝ) := by exact_mod_cast r.hs
  have hH : (0 : ℝ) ≤ (sourceConstants hPF hp hMoment hμ f).Hstar := by
    show (0 : ℝ) ≤ 10 * ((sourceRadius hPF hp hMoment hμ : ℝ) + 1) + 1
    positivity
  have he : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.e :=
    NumericClauses2.e_pos (NumericClauses2.zeta_pos r.hε hH) (Nat.cast_nonneg _)
  have hν : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.ν := NumericClauses2.nu_pos he
  have hσ : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ :=
    one_div_pos.mpr (Nat.cast_pos.mpr (PNat.pos _))
  have hrow := w_row_pos hPF hp hMoment hμ f r o he hν
  have ha₀ : 0 < (sourceRequestData hPF hp hMoment hμ f r).1.a₀ :=
    lt_min (by norm_num) (div_pos he (by positivity))
  have hA : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).A' := by
    rw [w_A', w_c]
    exact lt_min (div_pos ha₀ (by positivity))
      (lt_min (div_pos hrow.2 (by positivity)) (by norm_num))
  have hV : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).V' := by
    rw [w_V']
    exact lt_min (half_pos hA) (div_pos hrow.1 (by norm_num))
  have hεy : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εy := epsy_pos hσ hV
  have hcμ : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).cμ := by
    rw [w_cμ]
    exact (Classical.epsilon_spec (AhlbergHoffman.Convex.exists_pos_mul_norm_le μ.2)).1
  have hϱ : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).ϱ := by
    rw [w_ϱ]
    exact lt_min (div_pos hsp (by norm_num)) (div_pos hσ (by norm_num))
  have hk : 0 < 1 + ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ /
      (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).bb -
        ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).σ / 2) := by
    rw [w_bb]
    exact add_pos one_pos (div_pos hσ (by linarith))
  have hεf : 0 < ((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εf := by
    rw [w_εf]
    exact lt_min (by norm_num)
      (lt_min (div_pos (mul_pos (mul_pos hσ hV) hcμ) (mul_pos (mul_pos (by norm_num) hk) hF))
        (div_pos (mul_pos (mul_pos hA hcμ) hϱ) (mul_pos (by norm_num) hF)))
  have hangle : 0 < min (1 / (100 * (sourceFrameBudget f + 1)))
      (((sourceRequestData hPF hp hMoment hμ f r).2.2.1 o).εy /
        (100 * (sourceFrameBudget f + 1))) :=
    lt_min (by positivity) (div_pos hεy (by positivity))
  refine extreme_modulus_of f o hangle hεf fun y hy1 hy2 => ?_
  rw [w_Uf]
  refine ⟨by rw [hy1]; exact one_pos, ?_⟩
  rw [hy1, inv_one, one_smul]
  exact hy2

end AhlbergHoffman.Strict.R415.Closure.Proofs.NumericChoice
