/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.LocalCompetitors
public import AhlbergHoffman.Strict.Roads.FiniteRegion
public import AhlbergHoffman.Strict.Roads.RestrictionLoss
import AhlbergHoffman.Infra.RayGlue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The confined local competitor for a whole patch

Concatenating short local bypasses
gives a competitor whose second-moment norm is at most a constant times the
number of baseline steps, without requiring independent bypass costs.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem exists_stepCosts_competitor (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (V : Finset (ℤ × ℤ)) {u v : ℤ × ℤ} (π : grid.Walk u v)
    (hV : ∀ x ∈ π.support, ∀ y (q : grid.Walk x y), q.length ≤ 9 → ∀ z ∈ q.support, z ∈ V) :
    ∃ (m : ℕ) (ℓ : Fin m → Config → ℝ≥0), m = π.length ∧
      (∀ i, Measurable (ℓ i) ∧ MemLp (fun ω => (ℓ i ω : ℝ)) 2 P ∧
        (∫ ω, (ℓ i ω : ℝ) ^ 2 ∂P) ≤
          (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal) ∧
      ∀ ω, ∃ q : grid.Walk u v, (∀ z ∈ q.support, z ∈ V) ∧
        walkCost ω q ≤ ∑ i, ℓ i ω := by
  induction π with
  | nil =>
    refine ⟨0, Fin.elim0, rfl, fun i => Fin.elim0 i, fun ω => ⟨.nil, ?_, ?_⟩⟩
    · exact hV _ (by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]) _ .nil
        (by norm_num only [SimpleGraph.Walk.length_nil])
    · exact bot_le
  | @cons u v w huv π ih =>
    obtain ⟨ℓ₀, hm₀, hLp₀, hsq₀, hq₀⟩ := exists_local_step_cost hPF hmin huv
    obtain ⟨m, ℓ, hm, hℓ, hq⟩ := ih (fun x hx => hV x
      (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hx))
    refine ⟨m + 1, Fin.cases ℓ₀ ℓ, by rw [SimpleGraph.Walk.length_cons, hm], ?_, fun ω => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hm₀, hLp₀, hsq₀⟩
      · exact hℓ j
    · obtain ⟨q₀, hlen₀, heq₀⟩ := hq₀ ω
      obtain ⟨q, hqV, hqcost⟩ := hq ω
      refine ⟨q₀.append q, ?_, ?_⟩
      · intro z hz
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hz | hz
        · exact hV u (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons, true_or])
            v q₀ hlen₀ z hz
        · exact hqV z (List.mem_of_mem_tail hz)
      · rw [Glue.walkCost_append, Fin.sum_univ_succ]
        change walkCost ω q₀ + walkCost ω q ≤ ℓ₀ ω + ∑ i, ℓ i ω
        exact add_le_add heq₀.le hqcost

omit [IsProbabilityMeasure P] in
theorem integral_sq_sum_le {R : ℕ} {ℓ : Fin R → Config → ℝ≥0} {K : ℝ}
    (hℓ : ∀ i, MemLp (fun ω => (ℓ i ω : ℝ)) 2 P)
    (hK : ∀ i, (∫ ω, (ℓ i ω : ℝ) ^ 2 ∂P) ≤ K) :
    (∫ ω, (∑ i, (ℓ i ω : ℝ)) ^ 2 ∂P) ≤ (R : ℝ) ^ 2 * K := by
  have hi : MemLp (fun ω => ∑ i, (ℓ i ω : ℝ)) 2 P := memLp_finsetSum _ (fun i _ => hℓ i)
  calc
    _ ≤ ∫ ω, (R : ℝ) * ∑ i, (ℓ i ω : ℝ) ^ 2 ∂P := by
      apply integral_mono hi.integrable_sq
        ((integrable_finsetSum _ (fun i _ => (hℓ i).integrable_sq)).const_mul R)
      intro ω
      have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin R => (1 : ℝ)) (fun i => (ℓ i ω : ℝ))
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] using hh
    _ = (R : ℝ) * ∑ i, ∫ ω, (ℓ i ω : ℝ) ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hℓ i).integrable_sq)]
    _ ≤ (R : ℝ) * ∑ _i : Fin R, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hK i) (Nat.cast_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem exists_confined_patch_competitor (hPF : IsIIDWeights P F)
    (hmin : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {u v : ℤ × ℤ} (π : grid.Walk u v) {R : ℝ}
    (hR : ‖frame.toContinuousLinearMap‖ * (π.length + 9) ≤ R) :
    Nonempty (RestrictedPath (obliqueBall frame u R) u v) ∧
      ∃ σ : Config → ℝ, (∀ ω, 0 ≤ σ ω) ∧ MemLp σ 2 P ∧
        (∫ ω, σ ω ^ 2 ∂P) ≤ (π.length : ℝ) ^ 2 *
          (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P).toReal ∧
        ∀ ω, ∃ q : grid.Walk u v, (∀ x ∈ q.support, x ∈ obliqueBall frame u R) ∧
          (walkCost ω q : ℝ) ≤ σ ω := by
  obtain ⟨m, ℓ, hm, hℓ, hq⟩ := exists_stepCosts_competitor hPF hmin (obliqueBall frame u R) π
    (fun x hx y q hlen => detour_confined frame π hx q hlen hR)
  have hne : Nonempty (RestrictedPath (obliqueBall frame u R) u v) := by
    obtain ⟨q, hV, _⟩ := hq (fun _ => 0)
    exact nonempty_restrictedPath_of_walk q hV
  have hsq := integral_sq_sum_le (fun i => (hℓ i).2.1) (fun i => (hℓ i).2.2)
  conv_rhs at hsq => rw [hm]
  refine ⟨hne, (fun ω => ∑ i, (ℓ i ω : ℝ)), fun ω => Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _),
    memLp_finsetSum _ (fun i _ => (hℓ i).2.1), hsq, fun ω => ?_⟩
  obtain ⟨q, hV, hc⟩ := hq ω
  exact ⟨q, hV, by exact_mod_cast hc⟩

end AhlbergHoffman.Strict.Roads
