/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Statements.VEdge
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Infra.Ergodic.IIDPermutation
public import CurvatureVariance.Infra.EfronStein.Coordinates
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Bad vertices

A vertex is *bad* (`IsBad M ω v`) if one of its four incident edges has weight above `M`.

* `measure_isBad_le`: a vertex is bad with probability at most `4 F(M, ∞)`;
* `disjoint_incEdges`: distinct vertices in the same class modulo `3` have disjoint incident
  edge sets, so their badness events are independent;
* `measure_allBad_le`: if `4 F(M, ∞) ≤ θ^9` with `θ ≤ 1`, then a finite set `I` of
  vertices is all bad with probability at most `θ^{|I|}` (a largest class modulo `3` has at least
  `|I| / 9` elements).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

/-- The four edges incident to a vertex. -/
def incEdges (v : ℤ × ℤ) : Finset Edge :=
  {hEdge v, vEdge v, hEdge (v - (1, 0)), vEdge (v - (0, 1))}

theorem card_incEdges_le (v : ℤ × ℤ) : (incEdges v).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))

/-- Every incident edge contains the vertex. -/
theorem mem_of_mem_incEdges {v : ℤ × ℤ} {e : Edge} (he : e ∈ incEdges v) : v ∈ (e : Sym2 _) := by
  simp only [incEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [hEdge, vEdge]

/-- `v` is bad: one of its incident edges has weight above `M`. -/
def IsBad (M : ℝ≥0) (ω : Config) (v : ℤ × ℤ) : Prop := ∃ e ∈ incEdges v, M < ω e

theorem setOf_isBad (M : ℝ≥0) (v : ℤ × ℤ) :
    {ω : Config | IsBad M ω v} = ⋃ e ∈ incEdges v, {ω : Config | M < ω e} := by
  ext ω; simp [IsBad]

/-- **A vertex is bad** with probability at most `4 F(M, ∞)`. -/
theorem measure_isBad_le {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F)
    (M : ℝ≥0) (v : ℤ × ℤ) : P {ω | IsBad M ω v} ≤ 4 * F (Ioi M) := by
  rw [setOf_isBad]
  calc P (⋃ e ∈ incEdges v, {ω : Config | M < ω e})
      ≤ ∑ e ∈ incEdges v, P {ω : Config | M < ω e} := measure_biUnion_finset_le _ _
    _ = ∑ _e ∈ incEdges v, F (Ioi M) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← (hP.2 e).map_eq, Measure.map_apply (measurable_pi_apply e) measurableSet_Ioi]
        rfl
    _ ≤ 4 * F (Ioi M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_incEdges_le v

/-- Distinct vertices in the same class modulo `3` have disjoint incident edge sets. -/
theorem disjoint_incEdges {v w : ℤ × ℤ} (hvw : v ≠ w) (h1 : v.1 % 3 = w.1 % 3)
    (h2 : v.2 % 3 = w.2 % 3) : Disjoint (incEdges v) (incEdges w) := by
  rw [Finset.disjoint_left]
  intro e hv hw
  have hve := mem_of_mem_incEdges hv
  have hwe := mem_of_mem_incEdges hw
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ x y =>
    have hadj : grid.Adj x y := hz
    simp only [Sym2.mem_iff] at hve hwe
    rcases grid_adj_iff.1 hadj with h | h | h | h <;> subst h <;>
      rcases hve with rfl | rfl <;> rcases hwe with h' | h' <;>
      first
      | exact hvw h'.symm
      | exact hvw h'
      | (simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h' h1 h2; omega)

/-- **A finite set of vertices is all bad** with probability at most `θ^{|I|}`. -/
theorem measure_allBad_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {M : ℝ≥0} {θ : ℝ≥0∞} (hθ : θ ≤ 1)
    (hM : 4 * F (Ioi M) ≤ θ ^ 9) (I : Finset (ℤ × ℤ)) :
    P {ω | ∀ v ∈ I, IsBad M ω v} ≤ θ ^ I.card := by
  classical
  -- a largest class modulo `3`
  set f : ℤ × ℤ → ℕ × ℕ := fun v => ((v.1 % 3).toNat, (v.2 % 3).toNat) with hf
  set t : Finset (ℕ × ℕ) := Finset.range 3 ×ˢ Finset.range 3 with ht
  have hmaps : ∀ v ∈ I, f v ∈ t := by
    intro v _
    simp only [hf, ht, Finset.mem_product, Finset.mem_range]
    omega
  have htcard : t.card = 9 := by simp [ht]
  have hPeq : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hP.1 hP.2
  have : IsProbabilityMeasure P := by rw [hPeq]; infer_instance
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0, pow_zero]; exact prob_le_one
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := (I.card - 1) / 9) (by rw [htcard]; omega)
  set J := I.filter fun v => f v = c with hJ
  have hJcard : I.card ≤ 9 * J.card := by omega
  have hJsub : J ⊆ I := Finset.filter_subset _ _
  -- independence inside the class
  let S : (ℤ × ℤ) → Set Edge := fun v => if v ∈ J then (incEdges v : Set Edge) else ∅
  have hS : Pairwise fun a b => Disjoint (S a) (S b) := by
    intro a b hab
    by_cases ha : a ∈ J
    · by_cases hb : b ∈ J
      · simp only [S, ha, hb, ite_true]
        rw [Finset.disjoint_coe]
        have hfa := (Finset.mem_filter.1 ha).2
        have hfb := (Finset.mem_filter.1 hb).2
        refine disjoint_incEdges hab ?_ ?_
        · have := congrArg Prod.fst (hfa.trans hfb.symm)
          simp only [hf] at this
          omega
        · have := congrArg Prod.snd (hfa.trans hfb.symm)
          simp only [hf] at this
          omega
      · simp [S, hb]
    · simp [S, ha]
  have hind := CurvatureVariance.Infra.EfronStein.iIndep_coordinateSigma
    (X := fun _ : Edge => ℝ≥0) (fun _ => F) S hS
  have hmeas : ∀ v ∈ J, MeasurableSet[CurvatureVariance.Infra.EfronStein.coordinateSigma
      (fun _ : Edge => ℝ≥0) (S v)] {ω : Config | IsBad M ω v} := by
    intro v hv
    rw [setOf_isBad]
    refine Finset.measurableSet_biUnion _ fun e he => ?_
    have hSe : e ∈ S v := by simp only [S, hv, ite_true]; exact he
    rw [CurvatureVariance.Infra.EfronStein.coordinateSigma_eq_iSup]
    exact (le_iSup₂ (f := fun i (_ : i ∈ S v) => (inferInstance : MeasurableSpace ℝ≥0).comap
      (fun x : Config => x i)) e hSe) _ ⟨Ioi M, measurableSet_Ioi, rfl⟩
  have hprod : P (⋂ v ∈ J, {ω : Config | IsBad M ω v}) =
      ∏ v ∈ J, P {ω : Config | IsBad M ω v} := by
    rw [hPeq]
    exact (iIndep_iff _ _).1 hind J hmeas
  calc P {ω | ∀ v ∈ I, IsBad M ω v}
      ≤ P (⋂ v ∈ J, {ω : Config | IsBad M ω v}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_iInter]
        exact fun v hv => hω v (hJsub hv)
    _ = ∏ v ∈ J, P {ω : Config | IsBad M ω v} := hprod
    _ ≤ ∏ _v ∈ J, θ ^ 9 := Finset.prod_le_prod fun v _ =>
        (measure_isBad_le hP M v).trans hM
    _ = θ ^ (9 * J.card) := by rw [Finset.prod_const, ← pow_mul]
    _ ≤ θ ^ I.card := pow_le_pow_of_le_one zero_le hθ hJcard

end AhlbergHoffman.R413
