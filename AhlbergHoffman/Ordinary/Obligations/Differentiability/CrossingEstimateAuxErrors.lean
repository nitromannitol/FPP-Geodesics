/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.LocalShapeMean
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.StripSplice
public import AhlbergHoffman.Infra.Shape.Radial

/-!
# Maximal column errors and the splicing estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- The largest absolute passage-time error over a finite part of a column; zero on the empty set. -/
def columnError (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) (ω : Config) : ℝ :=
  ((S.sup (fun y => ‖(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))‖₊) : ℝ≥0) : ℝ)

theorem columnError_nonneg (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) (ω : Config) :
    0 ≤ columnError μ A c S ω := NNReal.coe_nonneg _

theorem abs_sub_le_columnError (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) {S : Finset ℤ}
    {y : ℤ} (hy : y ∈ S) (ω : Config) :
    |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))| ≤ columnError μ A c S ω := by
  unfold columnError
  simpa only [coe_nnnorm, Real.norm_eq_abs] using
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y =>
    ‖(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))‖₊) hy))

theorem measurable_columnError (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) :
    Measurable (columnError μ A c S) := by
  classical
  induction S using Finset.induction_on with
  | empty => change Measurable (fun _ : Config => (0 : ℝ))
             exact measurable_const
  | @insert y S hy ih =>
    have heq : columnError μ A c (insert y S) = fun ω =>
        max |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))| (columnError μ A c S ω) := by
      ext ω
      unfold columnError
      rw [Finset.sup_insert]
      simp only [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs]
    rw [heq]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((Shape.measurable_passageTime_real A (c, y)).sub measurable_const).norm.max ih

theorem integrable_columnError (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) :
    Integrable (columnError μ A c S) P := by
  classical
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  induction S using Finset.induction_on with
  | empty => change Integrable (fun _ : Config => (0 : ℝ)) P
             exact integrable_const _
  | @insert y S hy ih =>
    have heq : columnError μ A c (insert y S) = fun ω =>
        max |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))| (columnError μ A c S ω) := by
      ext ω
      unfold columnError
      rw [Finset.sup_insert]
      simp only [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs]
    rw [heq]
    exact ((Shape.integrable_passageTime hiid hP.lintegral_sq_min_lt_top A (c, y)).sub
      (integrable_const _)).abs.sup ih

/-- The maximum in the local mean theorem is precisely the nonnegative real maximum. -/
theorem ofReal_columnError (μ : PlaneNorm) (A : ℤ × ℤ) (c : ℤ) (S : Finset ℤ) (ω : Config) :
    ENNReal.ofReal (columnError μ A c S ω) =
      ⨆ y ∈ S, ENNReal.ofReal |(passageTime ω A (c, y) : ℝ) - μ.1 (toPlane ((c, y) - A))| := by
  unfold columnError
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_finset_sup, Finset.sup_eq_iSup]
  simp only [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs]

/-- The local shape estimate bounds the mean maximum over each admissible column interval. -/
theorem exists_forall_integral_columnError_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∀ (A : ℤ × ℤ) (c y₁ y₂ : ℤ),
      |((c - A.1 : ℤ) : ℝ)| ≤ D * s → |((y₁ - A.2 : ℤ) : ℝ)| ≤ K * s →
      ((y₂ - y₁ : ℤ) : ℝ) ≤ K * s →
      ∫ ω, columnError μ A c (Finset.Icc y₁ y₂) ω ∂P ≤ η * s := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_lintegral_iSup_abs_passageTime_sub_le P hP μ hμ D K η hD hK hη
  refine ⟨max s₀ 0, fun s hs A c y₁ y₂ hc hy hlen => ?_⟩
  have h := hs₀ s ((le_max_left _ _).trans hs) A c y₁ y₂ hc hy hlen
  simp_rw [← ofReal_columnError] at h
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (columnError_nonneg μ A c _)) (measurable_columnError μ A c _).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hη.le ((le_max_right _ _).trans hs)))

/-- Splicing gives a bound in terms of two maximal shape errors and two norm excesses. -/
theorem passageTime_sub_le_columnErrors (μ : PlaneNorm) (a b R ε : ℝ) (s h : ℕ) (i j : ℤ)
    (l : ℕ) (ω : Config) (hω : ω ∈ stripEvent (μ.1 (R413.dirVec b)) a b R ε ((l * h : ℕ) : ℝ) s i j)
    (A B : ℤ × ℤ) (ν : ℝ)
    (hpν : ∀ p : ℤ × ℤ, p.1 = i → |R413.rc b p - ((l * h : ℕ) : ℝ)| ≤ R * s →
      μ.1 (toPlane (p - A)) - (R413.linZ (μ.1 (R413.dirVec b)) a b p -
        R413.linZ (μ.1 (R413.dirVec b)) a b A) ≤ ν)
    (hqν : ∀ q : ℤ × ℤ, q.1 = j → |R413.rc b q - ((l * h : ℕ) : ℝ)| ≤ R * s →
      μ.1 (toPlane (B - q)) - (R413.linZ (μ.1 (R413.dirVec b)) a b B -
        R413.linZ (μ.1 (R413.dirVec b)) a b q) ≤ ν) :
    (passageTime ω A B : ℝ) - (R413.linZ (μ.1 (R413.dirVec b)) a b B -
      R413.linZ (μ.1 (R413.dirVec b)) a b A) + ε * s ≤
      columnError μ A i (Finset.Icc ⌈b * i + ((l * h : ℕ) : ℝ) - R * s⌉
        ⌊b * i + ((l * h : ℕ) : ℝ) + R * s⌋) ω +
      columnError μ B j (Finset.Icc ⌈b * j + ((l * h : ℕ) : ℝ) - R * s⌉
        ⌊b * j + ((l * h : ℕ) : ℝ) + R * s⌋) ω + 2 * ν := by
  obtain ⟨p, q, hpi, hqj, hp, hq, hsplice⟩ :=
    exists_passageTime_sub_le_of_strip_witness (μ.1 (R413.dirVec b)) a b R ε s h i j l ω hω A B
  have hpE := abs_sub_le_columnError μ A i (mem_column_interval b R _ s hpi hp) ω
  have hqE := abs_sub_le_columnError μ B j (mem_column_interval b R _ s hqj hq) ω
  have hpν' := hpν p hpi hp
  have hqν' := hqν q hqj hq
  have ep : (i, p.2) = p := by ext <;> simp only [hpi]
  have eq : (j, q.2) = q := by ext <;> simp only [hqj]
  rw [ep] at hpE
  rw [eq, Shape.passageTime_symm ω B q] at hqE
  have en : μ.1 (toPlane (q - B)) = μ.1 (toPlane (B - q)) := by
    have he : toPlane (q - B) = -toPlane (B - q) := by
      ext k
      fin_cases k <;> simp [toPlane]
    rw [he, map_neg_eq_map]
  rw [en] at hqE
  linarith only [hsplice, hpν', hqν', le_abs_self
    ((passageTime ω A p : ℝ) - μ.1 (toPlane (p - A))), hpE,
    le_abs_self ((passageTime ω q B : ℝ) - μ.1 (toPlane (B - q))), hqE]

end AhlbergHoffman.Ordinary.CrossingEstimateAux
