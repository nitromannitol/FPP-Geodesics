/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxBounds

/-! # Uniform bounds on the errors in translated strips -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- The finite set of transverse coordinates in a translated strip. -/
def columnSet (b R : ℝ) (s l : ℕ) (c : ℤ) : Finset ℤ :=
  Finset.Icc ⌈b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - R * s⌉
    ⌊b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) + R * s⌋

/-- A uniform linear L² estimate for every admissible root and column. -/
theorem exists_uniform_columnError_L2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (b R : ℝ) (hb : |b| ≤ 1) (hR : 0 < R)
    (D M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s l : ℕ), 1 ≤ s → ∀ (A : ℤ × ℤ) (c : ℤ),
      |((c - A.1 : ℤ) : ℝ)| ≤ D * s → |R413.rc b A| ≤ M * s + 1 →
      eLpNorm (columnError μ A c (columnSet b R s l c)) 2 P ≤
        ENNReal.ofReal (C * (l + 1) * s) := by
  obtain ⟨Ct, hCt, ht⟩ := exists_eLpNorm_columnTime_le P hP
  obtain ⟨Cn, hCn, hn⟩ := exists_norm_le_coordinates μ
  let K := boxCoefficient D M R
  have hK : 0 < K := boxCoefficient_pos D M hR
  refine ⟨Ct * (D + 2 * K) + Cn * (D + K), by positivity, ?_⟩
  intro s l hs A c hd hm
  obtain ⟨hy₁, hlen, hy⟩ := column_interval_uniform b R hb hR D M s l hs A c hd hm
  let y₁ : ℤ := ⌈b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) - R * s⌉
  let y₂ : ℤ := ⌊b * c + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) + R * s⌋
  have hlen' : ((y₂ - y₁).toNat : ℝ) ≤ K * (l + 1) * s := by
    by_cases hn : 0 ≤ y₂ - y₁
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
      exact hlen
    · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
      positivity
  have hsize : (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ) ≤
      (D + 2 * K) * (l + 1) * s := by
    simp only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
    have hd' : (D : ℝ) * s ≤ D * (l + 1) * s := by
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Nat.cast_nonneg D) (by linarith only [Nat.cast_nonneg (α := ℝ) l])) (Nat.cast_nonneg s)
    change |((c - A.1 : ℤ) : ℝ)| + |((y₁ - A.2 : ℤ) : ℝ)| + _ ≤ _
    dsimp [y₁] at *
    linarith only [hd, hd', hy₁, hlen']
  have hnorm : ∀ y ∈ columnSet b R s l c,
      μ.1 (toPlane ((c, y) - A)) ≤ Cn * (D + K) * (l + 1) * s := by
    intro y hy'
    apply (hn _).trans
    have hd' : (D : ℝ) * s ≤ D * (l + 1) * s := by
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Nat.cast_nonneg D) (by linarith only [Nat.cast_nonneg (α := ℝ) l])) (Nat.cast_nonneg s)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hd.trans hd') (hy y hy')) hCn
    simpa only [Prod.fst_sub, Prod.snd_sub] using hh.trans_eq (by ring)
  calc
    _ ≤ eLpNorm (fun ω => columnTime A c (columnSet b R s l c) ω +
          Cn * (D + K) * (l + 1) * s) 2 P := by
      apply eLpNorm_mono (measurable_columnError μ A c _).aestronglyMeasurable
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (columnError_nonneg μ A c _ ω),
        Real.norm_eq_abs, abs_of_nonneg (by
          exact add_nonneg (columnTime_nonneg A c _ ω) (by positivity))]
      exact columnError_le_time_add μ A c _ _ (by positivity) hnorm ω
    _ ≤ eLpNorm (columnTime A c (columnSet b R s l c)) 2 P +
        eLpNorm (fun _ : Config => Cn * (D + K) * (l + 1) * s) 2 P :=
      eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (Ct * ((D + 2 * K) * (l + 1) * s)) +
        ENNReal.ofReal (Cn * (D + K) * (l + 1) * s) := by
      apply add_le_add
      · exact (ht A c y₁ y₂).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hsize hCt))
      · rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
        simp only [measure_univ, ENNReal.one_rpow, mul_one,
          Real.enorm_of_nonneg (by positivity : 0 ≤ Cn * (D + K) * (l + 1) * s), le_refl]
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The triangle inequality with a constant third summand. -/
theorem eLpNorm_add_add_const_le (P : Measure Config) [IsProbabilityMeasure P]
    (f g : Config → ℝ) (v : ℝ) (hv : 0 ≤ v) :
    eLpNorm (fun ω => f ω + g ω + v) 2 P ≤
      eLpNorm f 2 P + eLpNorm g 2 P + ENNReal.ofReal v := by
  calc
    _ ≤ eLpNorm (f + g) 2 P + eLpNorm (fun _ : Config => v) 2 P :=
      eLpNorm_add_le (f := f + g) (g := fun _ => v) (by norm_num)
    _ ≤ (eLpNorm f 2 P + eLpNorm g 2 P) + ENNReal.ofReal v := by
      apply add_le_add (eLpNorm_add_le (f := f) (g := g) (by norm_num))
      rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hv, le_refl]

/-- L² control on the sum of both column errors and the two norm excesses. -/
theorem exists_uniform_errors_L2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (b σ R : ℝ) (hb : |b| ≤ 1) (hσ : |σ| = 1)
    (hR : 0 < R) (D M : ℕ) (C₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s l : ℕ), 1 ≤ s → ∀ (i j : ℤ) (ν : ℝ),
      0 ≤ ν → ν ≤ C₂ * (l + 1) * s →
      eLpNorm (fun ω =>
        columnError μ (leftSite b σ M D s i) i (columnSet b R s l i) ω +
        columnError μ (rightSite b σ M D s j) j (columnSet b R s l j) ω + 2 * ν) 2 P ≤
        ENNReal.ofReal (C * (l + 1) * s) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_columnError_L2 P hP μ b R hb hR D M
  refine ⟨2 * C + 2 * max C₂ 0, by positivity, ?_⟩
  intro s l hs i j ν hν hνb
  have hdA : |((i - (leftSite b σ M D s i).1 : ℤ) : ℝ)| ≤ D * s := by
    simp [leftSite, Int.cast_mul]
  have hdB : |((j - (rightSite b σ M D s j).1 : ℤ) : ℝ)| ≤ D * s := by
    simp [rightSite, Int.cast_mul]
  have hA := hbound s l hs _ i hdA (endSite_abs_rc b σ hσ M D s i).1
  have hB := hbound s l hs _ j hdB (endSite_abs_rc b σ hσ M D s j).2
  have hn : 2 * ν ≤ 2 * max C₂ 0 * (l + 1) * s := by
    have hh := hνb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity)) (Nat.cast_nonneg s))
    linarith only [hh]
  calc
    _ ≤ (eLpNorm (columnError μ (leftSite b σ M D s i) i (columnSet b R s l i)) 2 P +
        eLpNorm (columnError μ (rightSite b σ M D s j) j (columnSet b R s l j)) 2 P) +
        ENNReal.ofReal (2 * ν) := eLpNorm_add_add_const_le P _ _ _ (by positivity)
    _ ≤ (ENNReal.ofReal (C * (l + 1) * s) + ENNReal.ofReal (C * (l + 1) * s)) +
        ENNReal.ofReal (2 * max C₂ 0 * (l + 1) * s) :=
      add_le_add (add_le_add hA hB) (ENNReal.ofReal_le_ofReal hn)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A single local shape estimate controls every one of the first finitely many strips. -/
theorem exists_uniform_errors_mean (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (b σ R : ℝ) (hb : |b| ≤ 1) (hσ : |σ| = 1) (hR : 0 < R)
    (D M L : ℕ) (hD : 0 < D) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → 1 ≤ s → ∀ l : ℕ, l < L → ∀ i j : ℤ,
      ∫ ω, (columnError μ (leftSite b σ M D s i) i (columnSet b R s l i) ω +
        columnError μ (rightSite b σ M D s j) j (columnSet b R s l j) ω) ∂P ≤ 2 * η * s := by
  let K := boxCoefficient D M R
  have hK : 0 < K := boxCoefficient_pos D M hR
  obtain ⟨s₀, hs₀⟩ := exists_forall_integral_columnError_le P hP μ hμ D
    (K * (L + 1)) η (by exact_mod_cast hD) (by positivity) hη
  refine ⟨⌈s₀⌉₊, fun s hs hsp l hl i j => ?_⟩
  have hscale : s₀ ≤ (s : ℝ) := (Nat.le_ceil s₀).trans (by exact_mod_cast hs)
  have hroot : ∀ (A : ℤ × ℤ) (c : ℤ),
      |((c - A.1 : ℤ) : ℝ)| ≤ D * s → |R413.rc b A| ≤ M * s + 1 →
      ∫ ω, columnError μ A c (columnSet b R s l c) ω ∂P ≤ η * s := by
    intro A c hd hm
    obtain ⟨hlo, hlen, _⟩ := column_interval_uniform b R hb hR D M s l hsp A c hd hm
    have hl' : (l : ℝ) ≤ L := by exact_mod_cast hl.le
    have hh : K * (l + 1) * s ≤ K * (L + 1) * s := by gcongr
    exact hs₀ s hscale A c _ _ hd (hlo.trans hh) (hlen.trans hh)
  rw [integral_add (integrable_columnError P hP μ _ _ _) (integrable_columnError P hP μ _ _ _)]
  have hA := hroot (leftSite b σ M D s i) i (by
    simp [leftSite, Int.cast_mul])
    (endSite_abs_rc b σ hσ M D s i).1
  have hB := hroot (rightSite b σ M D s j) j (by
    simp [rightSite, Int.cast_mul])
    (endSite_abs_rc b σ hσ M D s j).2
  linarith only [hA, hB]

end AhlbergHoffman.Ordinary.CrossingEstimateAux
