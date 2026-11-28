/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.RowFields

/-! # Matched-cap exceptions counted along the original rows

Equal caps use original row indicators,
rather than a square-root planar sparse bound multiplied by the cap.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P7

open P4

def negativeIndicator (J x : ℝ) : ℝ := if x < -J then 1 else 0

theorem measurable_negativeIndicator (J : ℝ) : Measurable (negativeIndicator J) :=
  measurable_const.piecewise (measurableSet_lt measurable_id measurable_const) measurable_const

theorem abs_negativeIndicator_le_one (J x : ℝ) : |negativeIndicator J x| ≤ 1 := by
  unfold negativeIndicator
  split_ifs <;> norm_num

theorem negative_part_gt_iff {J x : ℝ} (hJ : 0 ≤ J) :
    J < max (-x) 0 ↔ x < -J := by
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · linarith only [h]
    · exact (not_lt_of_ge hJ h).elim
  · intro h
    exact Or.inl (by linarith only [h])

theorem integral_negativeIndicator {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (J : ℝ) :
    (∫ ω, negativeIndicator J (X ω) ∂Q) = Q.real {ω | X ω < -J} := by
  have hm := measurableSet_lt hX (measurable_const (a := -J))
  have h := integral_indicator_one (μ := Q) hm
  simpa only [negativeIndicator,Set.indicator,Pi.one_apply,Set.mem_ofPred_eq] using h

namespace PieceData

variable {k : ℕ}

def irregularCount (D : PieceData k) : ℕ := by
  classical
  exact (univ.filter (fun i => i ∉ D.regular)).card

def negativeCount (D : PieceData k) (J : ℝ) : ℕ :=
  ∑ i, ((D.links i).filter (fun x => decide (x < -J))).length

theorem exceptional_card_le (D : PieceData k) (J : ℝ) :
    (exceptionalPieces D.regular D.links J).card ≤ D.irregularCount+D.negativeCount J := by
  classical
  have he : (exceptionalPieces D.regular D.links J).card =
      ∑ i, if i ∉ D.regular ∨ ∃ x ∈ D.links i, x < -J then (1 : ℕ) else 0 := by
    simp only [exceptionalPieces,Finset.sum_boole,Nat.cast_id]
  have hi : D.irregularCount = ∑ i, if i ∉ D.regular then (1 : ℕ) else 0 := by
    simp only [irregularCount,Finset.sum_boole,Nat.cast_id]
  rw [he,hi,negativeCount,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hr : i ∉ D.regular
  · simp only [hr,not_false_eq_true,true_or,ite_true]
    exact Nat.le_add_right _ _
  · by_cases hx : ∃ x ∈ D.links i, x < -J
    · obtain ⟨x,hx,hneg⟩ := hx
      have hmem : x ∈ (D.links i).filter (fun x => decide (x < -J)) :=
        List.mem_filter.2 ⟨hx,decide_eq_true hneg⟩
      have hp := List.length_pos_of_mem hmem
      simp only [hr,false_or,ite_false,zero_add]
      rw [ite_eq_left ⟨x,hx,hneg⟩]
      omega
    · simp only [hr,hx,false_or,ite_false,zero_add]
      exact Nat.zero_le _

theorem list_negativeIndicator_sum (J : ℝ) (xs : List ℝ) :
    (xs.map (negativeIndicator J)).sum = ((xs.filter (fun x => decide (x < -J))).length : ℝ) := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil,Nat.cast_zero]
  | cons x xs ih =>
    change (if x < -J then (1 : ℝ) else 0)+(xs.map (negativeIndicator J)).sum = _
    by_cases h : x < -J <;> simp [h,ih,Nat.cast_add,add_comm]

theorem negativeCount_eq_sum (D : PieceData k) (J : ℝ) :
    (D.negativeCount J : ℝ) = ∑ i, ((D.links i).map (negativeIndicator J)).sum := by
  simp only [negativeCount,Nat.cast_sum,list_negativeIndicator_sum]

end PieceData
/-- The same row representation is used for costs and for original-link
negative indicators; no planar independence is used in this count. -/
theorem RepresentsRow.negativeCount_le {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {D : PieceData k} {W : ℕ → ℕ → ℤ → Ω → ℝ} {N n : ℕ}
    {j : ℕ → ℤ} {O : Finset ℕ} {ω : Ω}
    (hD : RepresentsRow D W N n j O ω) (Q : Measure Ω)
    (δ η ε d p J : ℝ)
    (hω : ω ∉ RowBad Q (fun n i j ω => negativeIndicator J (W n i j ω)) N n δ η ε d)
    (hO : O ⊆ range N) (hfirst : ((j 0).natAbs : ℝ) ≤ (N : ℝ)^d)
    (hvariation : (rowVariation N j : ℝ) ≤ δ*N) (homit : (O.card : ℝ) ≤ η*N)
    (hmean : ∀ i ∈ range N \ O, (∫ ω, negativeIndicator J (W n i (j i) ω) ∂Q) = p) :
    (D.negativeCount J : ℝ) ≤ ((range N \ O).card : ℝ)*p+ε*N := by
  rw [D.negativeCount_eq_sum, hD.2 (negativeIndicator J)]
  exact selected_row_sum_le_mean Q _ N n δ η ε d p j O ω
    hω hO hfirst hvariation homit hmean

theorem exceptional_card_le_of_row_bound {k : ℕ} (D : PieceData k)
    (J : ℝ) {a C N p P ν e R : ℝ}
    (hCN : 0 ≤ C*N) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hirregular : (D.irregularCount : ℝ) ≤ a*N)
    (hrows : (D.negativeCount J : ℝ) ≤ R*p+e)
    (hlength : R ≤ C*N) (herror : e ≤ C*N*ν) :
    ((exceptionalPieces D.regular D.links J).card : ℝ) ≤ a*N+C*N*(P+ν) := by
  have h := Nat.cast_le (α := ℝ).2 (D.exceptional_card_le J)
  rw [Nat.cast_add] at h
  have hlen := mul_le_mul_of_nonneg_right hlength hp
  have hprob := mul_le_mul_of_nonneg_left hpP hCN
  nlinarith only [h,hirregular,hrows,hlen,hprob,herror]

theorem integral_negativeIndicator_eq_tail {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) {J : ℝ} (hJ : 0 ≤ J) :
    (∫ ω, negativeIndicator J (X ω) ∂Q) = Q.real {ω | J < max (-(X ω)) 0} := by
  rw [integral_negativeIndicator Q X hX J]
  congr 1
  ext ω
  exact (negative_part_gt_iff hJ).symm

end AhlbergHoffman.Strict.R415.P7
