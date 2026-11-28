/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability.Raise

/-!
# Part 1 finite modification helpers

Comparison of passage times of two environments that differ on a finite edge set.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open scoped NNReal

theorem walkCost_bypass_le (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.bypass ≤ walkCost ω p := by
  unfold walkCost
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => zero_le

theorem walkCost_finset_modify (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e ∉ F, ω' e = ω e) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    (walkCost ω' p : ℝ) = walkCost ω p +
      ∑ f ∈ F, ((ω' f : ℝ) - ω f) * (p.edges.count (f : Sym2 (ℤ × ℤ))) := by
  induction p with
  | nil => simp [walkCost]
  | @cons u w v h q ih =>
    rw [Glue.walkCost_cons, Glue.walkCost_cons, NNReal.coe_add, NNReal.coe_add, ih,
      SimpleGraph.Walk.edges_cons]
    have key : ∑ f ∈ F, ((ω' f : ℝ) - ω f) *
        ((s(u, w) :: q.edges).count (f : Sym2 (ℤ × ℤ)) : ℕ) =
        ((ω' ⟨s(u, w), h⟩ : ℝ) - ω ⟨s(u, w), h⟩) +
          ∑ f ∈ F, ((ω' f : ℝ) - ω f) * (q.edges.count (f : Sym2 (ℤ × ℤ))) := by
      have h1 : ∀ f ∈ F, ((ω' f : ℝ) - ω f) * ((s(u, w) :: q.edges).count (f : Sym2 (ℤ × ℤ)) : ℕ)
          = (if (⟨s(u, w), h⟩ : Edge) = f then ((ω' f : ℝ) - ω f) else 0) +
            ((ω' f : ℝ) - ω f) * (q.edges.count (f : Sym2 (ℤ × ℤ))) := by
        intro f _
        rw [List.count_cons]
        by_cases hf : (⟨s(u, w), h⟩ : Edge) = f
        · have : (s(u, w) == (f : Sym2 (ℤ × ℤ))) = true := by simp [← hf]
          simp only [this, hf, ite_true]; push_cast; ring
        · have : (s(u, w) == (f : Sym2 (ℤ × ℤ))) = false := by
            simpa using fun h' => hf (Subtype.ext h')
          simp only [this, hf, ite_false]; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq]
      by_cases hm : (⟨s(u, w), h⟩ : Edge) ∈ F
      · simp [hm]
      · simp [hm, hF _ hm]
    rw [key]; ring

theorem walkCost_le_of_isPath (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e ∉ F, ω' e = ω e) {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : p.IsPath) :
    (walkCost ω' p : ℝ) ≤ walkCost ω p + ∑ e ∈ F, |(ω' e : ℝ) - ω e| := by
  rw [walkCost_finset_modify ω ω' F hF p]
  refine (add_le_add_iff_left _).2 (Finset.sum_le_sum fun f _ => ?_)
  have hc : p.edges.count (f : Sym2 (ℤ × ℤ)) ≤ 1 :=
    List.nodup_iff_count_le_one.1 hp.edges_nodup _
  have hc' : ((p.edges.count (f : Sym2 (ℤ × ℤ)) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ p.edges.count (f : Sym2 (ℤ × ℤ)) := Nat.cast_nonneg _
  calc _ ≤ |((ω' f : ℝ) - ω f) * (p.edges.count (f : Sym2 (ℤ × ℤ)))| := le_abs_self _
    _ = |(ω' f : ℝ) - ω f| * (p.edges.count (f : Sym2 (ℤ × ℤ))) := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |(ω' f : ℝ) - ω f| * 1 := by gcongr
    _ = _ := mul_one _

theorem passageTime_le_add_of_finite (ω ω' : Config) (F : Finset Edge)
    (hF : ∀ e ∉ F, ω' e = ω e) (x y : ℤ × ℤ) :
    (passageTime ω' x y : ℝ) ≤ passageTime ω x y + ∑ e ∈ F, |(ω' e : ℝ) - ω e| := by
  set K := ∑ e ∈ F, |(ω' e : ℝ) - ω e|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := R418.Exist.nonempty_walk x y
  have hle : ∀ p : grid.Walk x y, (passageTime ω' x y : ℝ) - K ≤ walkCost ω p := fun p => by
    have h1 : (passageTime ω' x y : ℝ) ≤ walkCost ω' p.bypass := by
      exact_mod_cast Glue.passageTime_le ω' _
    have h2 := walkCost_le_of_isPath ω ω' F hF p.bypass p.bypass_isPath
    have h3 : (walkCost ω p.bypass : ℝ) ≤ walkCost ω p := by exact_mod_cast walkCost_bypass_le ω p
    linarith
  have : ((passageTime ω' x y : ℝ) - K).toNNReal ≤ passageTime ω x y :=
    le_ciInf fun p => Real.toNNReal_le_iff_le_coe.2 (hle p)
  have h4 := Real.toNNReal_le_iff_le_coe.1 this
  linarith

end AhlbergHoffman.Bigeo.Part1
