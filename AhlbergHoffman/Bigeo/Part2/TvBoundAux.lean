/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Perturb
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.R418.Shield.Energy
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-!
# Product laws and coordinate maps for the uniform change of law

Auxiliary facts for the uniform change of law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_edgeLaw_probability (P : Measure Config) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (edgeLaw P) := by
  unfold edgeLaw
  infer_instance

theorem tv_eq_infinitePi (P : Measure Config) (hP : AssumptionA1 P) :
    P = Measure.infinitePi (fun _ : Edge => edgeLaw P) := by
  obtain ⟨F, hF, hiid, _, _⟩ := hP
  have hν : edgeLaw P = F := (hiid.2 (hEdge 0)).map_eq
  rw [hν]
  exact R418.Shield.eq_infinitePi_of_iid hiid

theorem tv_triple_eq_infinitePi (P : Measure Config) (b : ℝ≥0)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P b Q) :
    Q = Measure.infinitePi (fun _ : Edge => tripleFactor P b) := by
  have h := hQ.1.hasLaw_infinitePi hQ.2 measurable_id.aemeasurable
  simpa using h.map_eq

theorem tv_triple_probability (P : Measure Config) (b : ℝ≥0)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P b Q) :
    IsProbabilityMeasure Q := hQ.1.isProbabilityMeasure

theorem tv_factor_probability (P : Measure Config) (b : ℝ≥0)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P b Q) :
    IsProbabilityMeasure (tripleFactor P b) := by
  have := tv_triple_probability P b Q hQ
  exact (hQ.2 (hEdge 0)).isProbabilityMeasure_iff.1 inferInstance

/-- The map on one coordinate, for a deterministic set of modified edges. -/
noncomputable def tv_coordinate {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (A : Set Edge) (e : Edge)
    (t : ℝ≥0 × ℝ × ℝ≥0) : ℝ≥0 := by
  classical
  exact if e ∈ A then
    if t.1 ≤ S.a₀ ∧ t.2.1 ≤ S.δ (S.height e) / S.pa P then t.2.2 else t.1
    else t.1

theorem tv_coordinate_measurable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (A : Set Edge) (e : Edge) :
    Measurable (tv_coordinate S P A e) := by
  classical
  unfold tv_coordinate
  split_ifs with he
  · exact Measurable.ite
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const))
      (measurable_snd.comp measurable_snd) measurable_fst
  · exact measurable_fst

theorem tv_env_coordinate {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (k : ℤ) (R : ℕ) :
    S.env P k R = fun ω e => tv_coordinate S P (S.region k R) e (ω e) := by
  classical
  funext ω e
  unfold PertSetup.env tv_coordinate
  by_cases he : e ∈ S.region k R
  · rw [ite_eq_left he, ite_eq_left he]
    unfold PertSetup.Xhat
    by_cases hx : S.ξ P e ω
    · have hx' : (ω e).1 ≤ S.a₀ ∧ (ω e).2.1 ≤ S.δ (S.height e) / S.pa P := by
        simpa only [PertSetup.ξ, baseEnv, unifVar] using hx
      rw [ite_eq_left hx, ite_eq_left hx']
      simp only [raiseVar]
    · have hx' : ¬ ((ω e).1 ≤ S.a₀ ∧ (ω e).2.1 ≤ S.δ (S.height e) / S.pa P) := by
        simpa only [PertSetup.ξ, baseEnv, unifVar] using hx
      rw [ite_eq_right hx, ite_eq_right hx']
      simp only [baseEnv]
  · rw [ite_eq_right he, ite_eq_right he]
    simp only [baseEnv]

theorem tv_union_coordinate {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (k y : ℤ) (R : ℕ) :
    S.unionEnv P k y R =
      fun ω e => tv_coordinate S P (S.region k R ∪ S.region y R) e (ω e) := by
  classical
  funext ω e
  unfold PertSetup.unionEnv tv_coordinate
  by_cases he : e ∈ S.region k R ∪ S.region y R
  · rw [ite_eq_left he, ite_eq_left he]
    unfold PertSetup.Xhat
    by_cases hx : S.ξ P e ω
    · have hx' : (ω e).1 ≤ S.a₀ ∧ (ω e).2.1 ≤ S.δ (S.height e) / S.pa P := by
        simpa only [PertSetup.ξ, baseEnv, unifVar] using hx
      rw [ite_eq_left hx, ite_eq_left hx']
      simp only [raiseVar]
    · have hx' : ¬ ((ω e).1 ≤ S.a₀ ∧ (ω e).2.1 ≤ S.δ (S.height e) / S.pa P) := by
        simpa only [PertSetup.ξ, baseEnv, unifVar] using hx
      rw [ite_eq_right hx, ite_eq_right hx']
      simp only [baseEnv]
  · rw [ite_eq_right he, ite_eq_right he]
    simp only [baseEnv]

theorem tv_env_product {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q) (k : ℤ) (R : ℕ) :
    Q.map (S.env P k R) = Measure.infinitePi
      (fun e => (tripleFactor P S.b₀).map (tv_coordinate S P (S.region k R) e)) := by
  have := tv_factor_probability P S.b₀ Q hQ
  rw [tv_triple_eq_infinitePi P S.b₀ Q hQ, tv_env_coordinate]
  exact Measure.infinitePi_map_pi _ (tv_coordinate_measurable S P _)

theorem tv_union_product {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q) (k y : ℤ) (R : ℕ) :
    Q.map (S.unionEnv P k y R) = Measure.infinitePi
      (fun e => (tripleFactor P S.b₀).map
        (tv_coordinate S P (S.region k R ∪ S.region y R) e)) := by
  have := tv_factor_probability P S.b₀ Q hQ
  rw [tv_triple_eq_infinitePi P S.b₀ Q hQ, tv_union_coordinate]
  exact Measure.infinitePi_map_pi _ (tv_coordinate_measurable S P _)

theorem tv_delta_pos {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (hη : 0 < S.η) (h : ℕ) : 0 < S.δ h := by
  unfold PertSetup.δ
  exact div_pos hη (mul_pos (by positivity) (Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) h; linarith)))

theorem tv_delta_antitone {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (hη : 0 ≤ S.η) : Antitone S.δ := by
  intro m n hmn
  unfold PertSetup.δ
  have h2m : (1 : ℝ) < (m : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
  exact div_le_div_of_nonneg_left hη
    (mul_pos (by positivity) (Real.log_pos h2m))
    (mul_le_mul hmn' (Real.log_le_log (by positivity) hmn')
      (Real.log_nonneg h2m.le) (by positivity))

theorem tv_raise_probability_bounds {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (h : ℕ) :
    0 ≤ S.δ h / S.pa P ∧ S.δ h / S.pa P ≤ 1 / 2 := by
  have := tv_edgeLaw_probability P
  have hp : 0 < S.pa P := ENNReal.toReal_pos (ne_of_gt hab.2.1) (measure_ne_top _ _)
  constructor
  · exact div_nonneg (tv_delta_pos S hη h).le hp.le
  · apply (div_le_iff₀ hp).2
    have hd := (tv_delta_antitone S hη.le (Nat.zero_le h)).trans hδ
    linarith only [hd]

end AhlbergHoffman.Bigeo.Part2
