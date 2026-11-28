/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P4.Probability.ThinDomination
public import AhlbergHoffman.Strict.R415.P4.Probability.CollisionTails
public import AhlbergHoffman.Strict.R415.P4.Probability.WeakTwo
import Mathlib.Tactic

/-! # Negligible selected tails in a thin diagram

The sole observation-size
premise is the uniform finite-volume collection estimate.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

universe u

/-- The exact finite-scale source estimate, uniformly over the probability
space, the iid law and all allowed deterministic source matrices. The
constants depend only on the lattice, geometry, `H,c,r₀,m₀` and the two
collection constants. No second moment is assumed. -/
theorem thin_tail_bound (Λ : Submodule ℤ Plane) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (g : ThinGeometryData) {H c r₀ C₀ C₁ : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c)
    (hr₀ : 0 ≤ r₀) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ, 1 ≤ F → ∃ C_F : ℝ, 0 < C_F ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Y : Λ → Ω → ℝ≥0), (∀ z, Measurable (Y z)) → iIndepFun Y Q →
        (∀ z w, IdentDistrib (Y z) (Y w) Q Q) →
        (∀ L, 1 ≤ L → ∀ x,
          (∫⁻ ω, (collectionMaximum Λ Y g.cone r₀ L x ω : ℝ≥0∞) ∂Q) ≤
            ENNReal.ofReal (C₀*L+C₁)) →
        ∀ E ∈ g.matrices, ∀ (N : ℕ) (T δ : ℝ), 1 ≤ T → 0 ≤ δ → δ ≤ 1/F^2 →
          (∫⁻ ω, thinTailMaximum Y E H c m₀ N δ T ω ∂Q) ≤
            ENNReal.ofReal (C*(N : ℝ)/F+C_F*(N+1 : ℕ)/T+C_F) := by
  classical
  obtain ⟨W,hW,hweak⟩ := weak_two_collection_uniform.{u} Λ g.cone r₀ C₀ C₁
  obtain ⟨D,hD,hgeometry⟩ := thin_geometry Λ g hH hc hr₀
  let a := 2*|C₀| *D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let C := (m₀ : ℝ)*a+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun F hF => ?_⟩
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  obtain ⟨b,R,hb,hR,hmatch⟩ := hgeometry F hF
  obtain ⟨A,hA,hcollision⟩ := lattice_collision_tails.{u} Λ hR hc (zero_le_one.trans hW)
  let B := |C₀| *(b+1)+|C₁|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C_F := (m₀ : ℝ)*(B+A)+1
  have hCF : 0 < C_F := by dsimp [C_F]; positivity
  refine ⟨C_F,hCF,fun {Ω} _ Q _ Y hY hind hsame hcollection E hE N T δ hT hδ hδF => ?_⟩
  have hweak' (z : Λ) (t : ℝ) (ht : 1 ≤ t) :
      Q {ω | t < (Y z ω : ℝ)} ≤ ENNReal.ofReal (W/t^2) := by
    have hw := hweak Q Y hY hind hsame hcollection z t (zero_lt_one.trans_le ht)
    have hw' : Q.real {ω | t < (Y z ω : ℝ)} ≤ W/t^2 := hw.trans (by
      convert mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (1/t^2))
        (zero_le_one.trans hW) using 1; ring)
    calc _ = ENNReal.ofReal (Q.real {ω | t < (Y z ω : ℝ)}) :=
        (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hw'
  obtain ⟨ψ,hsize,hlong⟩ := hmatch E hE
  let L := max 1 (D*((N : ℝ)/F+F*δ*N)+b)
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hδ' : F*δ*(N : ℝ) ≤ (N : ℝ)/F := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hF0)).1 hδF
    have hh' : F*δ ≤ 1/F := (le_div_iff₀ hF0).2 (by nlinarith only [hh])
    convert mul_le_mul_of_nonneg_right hh' hN using 1; ring
  have hLu : L ≤ 2*D*(N : ℝ)/F+b+1 := by
    apply max_le
    · have hp := mul_nonneg hD.le (div_nonneg hN hF0.le)
      simp only [div_eq_mul_inv] at hp ⊢
      nlinarith only [hp,hb]
    · have hp := mul_le_mul_of_nonneg_left hδ' hD.le
      simp only [div_eq_mul_inv] at hp ⊢
      nlinarith only [hp]
  have hg : (∫⁻ ω, (collectionMaximum Λ (fun w => Y (ψ.symm w)) g.cone r₀ L 0 ω : ℝ≥0∞) ∂Q) ≤
      ENNReal.ofReal (a*(N : ℝ)/F+B) := by
    rw [collection_reindex_lintegral Λ Q Y hY hind hsame ψ.symm]
    apply (hcollection L hL 0).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      C₀*L+C₁ ≤ |C₀| *L+|C₁| := add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self _) hL0) (le_abs_self _)
      _ ≤ |C₀| *(2*D*(N : ℝ)/F+b+1)+|C₁| :=
        add_le_add (mul_le_mul_of_nonneg_left hLu (abs_nonneg _)) le_rfl
      _ = _ := by dsimp [a,B]; ring
  have hd := hcollision Q Y hY hind hweak' N T hT
  have hpoint := thinTailMaximum_le_collection_add_collision Λ Y g E H c r₀ L R δ T m₀ N
    (zero_le_one.trans hT) ψ
    (fun z hz => (hsize N δ hN hδ z hz).trans (le_max_right _ _)) hlong
  have hmeas := (measurable_collectionMaximum Λ (fun w => Y (ψ.symm w))
    (fun w => hY (ψ.symm w)) g.cone r₀ L 0).coe_nnreal_ennreal
  have hmain : (∫⁻ ω, thinTailMaximum Y E H c m₀ N δ T ω ∂Q) ≤
      (m₀ : ℝ≥0∞)*(ENNReal.ofReal (a*(N : ℝ)/F+B)+ENNReal.ofReal (A*(N+1 : ℕ)/T)) := by
    apply (lintegral_mono hpoint).trans
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hmeas]
    exact mul_le_mul' le_rfl (add_le_add hg hd)
  have hb0 : 0 ≤ a*(N : ℝ)/F+B := add_nonneg (div_nonneg (mul_nonneg ha hN) hF0.le) hB
  have hd0 : 0 ≤ A*(N+1 : ℕ)/T := div_nonneg (mul_nonneg hA.le (Nat.cast_nonneg _))
    (zero_le_one.trans hT)
  rw [← ENNReal.ofReal_add hb0 hd0, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m₀)] at hmain
  apply hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hma : (m₀ : ℝ)*a ≤ C := by dsimp [C]; linarith
  have hmB : (m₀ : ℝ)*B ≤ C_F := by
    have := mul_nonneg (Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀) hA.le
    dsimp [C_F]; nlinarith only [this]
  have hmA : (m₀ : ℝ)*A ≤ C_F := by
    have := mul_nonneg (Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀) hB
    dsimp [C_F]; nlinarith only [this]
  have hm1 := mul_le_mul_of_nonneg_right hma (div_nonneg hN hF0.le)
  have hm2 := mul_le_mul_of_nonneg_right hmA
    (div_nonneg (Nat.cast_nonneg (N+1) : (0 : ℝ) ≤ (N+1 : ℕ)) (zero_le_one.trans hT))
  simp only [div_eq_mul_inv] at hm1 hm2 ⊢
  nlinarith only [hm1,hm2,hmB]

end AhlbergHoffman.Strict.R415.P4
