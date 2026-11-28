/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovData

/-! # The covariance fields of the constructed path family

For a family of environments carrying the ranked data and the variation path, the pair
(ray, Busemann cocycle) set is translation covariant, and the covariance fields follow from the
deterministic comparison. -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The table of ranks of the selected ends, with the two endpoints. -/
noncomputable def rankTable (E : Ray) (σ : ℕ → Ray) : ℕ → ℝ :=
  withEndpoints 0 2 (fun n => endRank E σ (σ n))

/-- The ranks of the selected ends, with the two endpoints, are nonnegative. -/
theorem rankTable_nonneg (E : Ray) (σ : ℕ → Ray) (i : ℕ) : 0 ≤ rankTable E σ i := by
  rcases i with _ | _ | i
  · exact le_rfl
  · exact zero_le_two
  · exact endRank_nonneg _ _ _

/-- Everything about one environment that the covariance argument uses. -/
structure EnvData (Ga Gb : Config → Vertex → Ray) (ω : Config) (L : ℝ) (B : ℝ → Cocycle)
    (τf : ℕ → ℝ) (σ : ℕ → Ray) (C : ℕ → Cocycle) (Ba Bb : Cocycle) : Prop where
  metric : IsMetricConfig ω
  hGa : ∀ x, Ga ω x ∈ rays ω x
  hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y)
  hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y)
  interior : ∀ n, Interior Ga Gb ω (σ n 0) (σ n)
  busemann : ∀ n, IsBusemann ω (σ n) (C n)
  ba : ∀ x, IsBusemann ω (Ga ω x) Ba
  pos : ∀ n, 0 < endRank (Ga ω 0) σ (σ n)
  summable : Summable (fun e : EdgeIndex => edgeCoeff e * (passageTime ω e.1 (edgeHead e) : ℝ))
  vp : VariationPath ω Ga Gb L B (fun n => τf (n + 2)) σ Ba Bb
  tau : ∀ n, τf n = indexedVariationParam (rankTable (Ga ω 0) σ) (withEndpoints Ba Bb C) 0
    (rankTable (Ga ω 0) σ n)
  node : ∀ n, B (τf n) = withEndpoints Ba Bb C n
  mem : ∀ n, τf n ∈ Icc 0 L
  zero : τf 0 = 0
  one : τf 1 = L

namespace EnvData

variable {Ga Gb : Config → Vertex → Ray} {ω : Config} {L : ℝ} {B : ℝ → Cocycle}
  {τf : ℕ → ℝ} {σ : ℕ → Ray} {C : ℕ → Cocycle} {Ba Bb : Cocycle}

/-- The node parameters are monotone in the rank. -/
theorem tau_mono (h : EnvData Ga Gb ω L B τf σ C Ba Bb) (i j : ℕ)
    (hij : rankTable (Ga ω 0) σ i ≤ rankTable (Ga ω 0) σ j) : τf i ≤ τf j := by
  have hsel := h.vp.selected_interior
  have hlt := endRank_lt_iff_of_interior h.metric h.hGa h.hca h.hcb h.interior
  rcases i with _ | _ | i <;> rcases j with _ | _ | j
  · exact le_rfl
  · rw [h.zero, h.one]; exact h.vp.length_pos.le
  · rw [h.zero]; exact (hsel j).1.1.le
  · exfalso; change (2 : ℝ) ≤ 0 at hij; linarith
  · exact le_rfl
  · exfalso
    have := endRank_selected_lt_two (Ga ω 0) σ j
    change (2 : ℝ) ≤ endRank (Ga ω 0) σ (σ j) at hij
    linarith
  · exfalso
    have := h.pos i
    change endRank (Ga ω 0) σ (σ i) ≤ 0 at hij
    linarith
  · rw [h.one]; exact (hsel i).1.2.le
  · by_contra hcon
    have h1 : τf (j + 2) < τf (i + 2) := not_le.mp hcon
    have h2 := h.vp.selected_order j i h1
    have h3 := (hlt j i).mpr h2
    change endRank (Ga ω 0) σ (σ i) ≤ endRank (Ga ω 0) σ (σ j) at hij
    linarith

end EnvData

/-- The correspondence of table indices of two translated environments. -/
def NodeMatch (z : Vertex) (σ σ' : ℕ → Ray) (C C' : ℕ → Cocycle) : ℕ → ℕ → Prop :=
  fun n' n => (n' = 0 ∧ n = 0) ∨ (n' = 1 ∧ n = 1) ∨
    ∃ i' i, n' = i' + 2 ∧ n = i + 2 ∧ (fun k => σ' i' k + z) = σ i ∧
      C' i' = shiftCocycle z (C i)

/-- Covariance of the constructed path at one environment, from the data of the environment
and of its translate. -/
theorem covariance_at {Ga Gb : Config → Vertex → Ray} {z : Vertex} {ω : Config}
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τf : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {C : Config → ℕ → Cocycle} {Ba Bb : Config → Cocycle}
    (h : EnvData Ga Gb ω (L ω) (B ω) (τf ω) (σ ω) (C ω) (Ba ω) (Bb ω))
    (h' : EnvData Ga Gb (latticeShift z ω) (L (latticeShift z ω)) (B (latticeShift z ω))
      (τf (latticeShift z ω)) (σ (latticeShift z ω)) (C (latticeShift z ω))
      (Ba (latticeShift z ω)) (Bb (latticeShift z ω)))
    (hθ : IsMetricConfig (latticeShift z ω))
    (hGacov : ∀ k, Ga (latticeShift z ω) 0 k + z = Ga ω z k)
    (hpair : Set.range (fun n => ((fun k => σ (latticeShift z ω) n k + z),
        (fun x y => C (latticeShift z ω) n (x - z) (y - z)))) =
      Set.range (fun n => (σ ω n, C ω n)))
    (hBa : Ba (latticeShift z ω) = shiftCocycle z (Ba ω))
    (hBb : Bb (latticeShift z ω) = shiftCocycle z (Bb ω)) :
    (∀ t ∈ Icc 0 (L ω), B (latticeShift z ω) (rParam L B ω z t) = shiftCocycle z (B ω t)) ∧
    rParam L B ω z 0 = 0 ∧ rParam L B ω z (L ω) = L (latticeShift z ω) ∧
    MonotoneOn (rParam L B ω z) (Icc 0 (L ω)) ∧
    rParam L B ω z '' Icc 0 (L ω) = Icc 0 (L (latticeShift z ω)) := by
  have hsel1 : ∀ i', ∃ i, (fun k => σ (latticeShift z ω) i' k + z) = σ ω i ∧
      C (latticeShift z ω) i' = shiftCocycle z (C ω i) := by
    intro i'
    have hm : ((fun k => σ (latticeShift z ω) i' k + z),
        (fun x y => C (latticeShift z ω) i' (x - z) (y - z))) ∈
        Set.range (fun n => (σ ω n, C ω n)) := by
      rw [← hpair]
      exact ⟨i', rfl⟩
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, (Prod.ext_iff.mp hi).1.symm, ?_⟩
    funext x y
    have := congrFun (congrFun (Prod.ext_iff.mp hi).2 (x + z)) (y + z)
    simp only [add_sub_cancel_right] at this
    exact this.symm
  have hsel2 : ∀ i, ∃ i', (fun k => σ (latticeShift z ω) i' k + z) = σ ω i ∧
      C (latticeShift z ω) i' = shiftCocycle z (C ω i) := by
    intro i
    have hm : (σ ω i, C ω i) ∈ Set.range (fun n => ((fun k => σ (latticeShift z ω) n k + z),
        (fun x y => C (latticeShift z ω) n (x - z) (y - z)))) := by
      rw [hpair]
      exact ⟨i, rfl⟩
    obtain ⟨i', hi⟩ := hm
    refine ⟨i', (Prod.ext_iff.mp hi).1, ?_⟩
    funext x y
    have := congrFun (congrFun (Prod.ext_iff.mp hi).2 (x + z)) (y + z)
    simp only [add_sub_cancel_right] at this
    exact this
  have hp := h.pos
  have hp' := h'.pos
  have l2 := endRank_selected_lt_two (Ga ω 0) (σ ω)
  have l2' := endRank_selected_lt_two (Ga (latticeShift z ω) 0) (σ (latticeShift z ω))
  refine covariance_of_match (M := NodeMatch z (σ ω) (σ (latticeShift z ω)) (C ω)
    (C (latticeShift z ω))) h.vp h'.vp h.summable z h.tau h'.tau h.node h'.node h.mem h.one h'.one
    h.tau_mono (rankTable_nonneg _ _) (rankTable_nonneg _ _) ?_ ?_ ?_ ?_ ?_ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro n'
    rcases n' with _ | _ | i'
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨i, hi1, hi2⟩ := hsel1 i'
      exact ⟨i + 2, Or.inr (Or.inr ⟨i', i, rfl, rfl, hi1, hi2⟩)⟩
  · intro n
    rcases n with _ | _ | i
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨i', hi1, hi2⟩ := hsel2 i
      exact ⟨i' + 2, Or.inr (Or.inr ⟨i', i, rfl, rfl, hi1, hi2⟩)⟩
  · intro i' i j' j hi hj
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a', a, rfl, rfl, ha, -⟩ <;>
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨b', b, rfl, rfl, hb, -⟩ <;>
    simp only [rankTable, withEndpoints]
    all_goals first
      | exact Iff.rfl
      | exact iff_of_true (hp' _) (hp _)
      | exact iff_of_false (not_lt.mpr (l2' _).le) (not_lt.mpr (l2 _).le)
      | exact iff_of_false (not_lt.mpr (hp' _).le) (not_lt.mpr (hp _).le)
      | exact iff_of_true (l2' _) (l2 _)
      | exact endRank_lt_translate_iff h.metric hθ h.hGa h.hca h.hcb h'.hGa h'.hca h'.hcb hGacov
          h.interior h'.interior ha hb
  · rintro n' n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i', i, rfl, rfl, -, hC⟩)
    · exact hBa
    · exact hBb
    · exact hC
  · rintro n' n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i', i, rfl, rfl, -, -⟩) <;> simp

end AhlbergHoffman.A2.PartB.CornerFlux
