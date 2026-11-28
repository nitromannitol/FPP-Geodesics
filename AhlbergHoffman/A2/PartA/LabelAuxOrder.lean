/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Angles
public import Mathlib.Data.Set.Countable
public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Surface.IsGap
import Mathlib.Tactic.Order

/-!
# Circular order and open arcs for the label argument
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem argCCW_trans {a b c d : ℂ} (habc : ArgCCW a b c) (hacd : ArgCCW a c d) :
    ArgCCW a b d := by
  refine ⟨habc.1, habc.2.1, hacd.2.2.1, ?_⟩
  rcases habc.2.2.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases hacd.2.2.2 with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  all_goals first
    | (left; constructor <;> order)
    | (right; left; constructor <;> order)
    | (right; right; constructor <;> order)

theorem endsCCW_trans {a b c d : ℕ → ℤ × ℤ}
    (habc : EndsCCW a b c) (hacd : EndsCCW a c d) : EndsCCW a b d := by
  filter_upwards [habc, hacd] with n hn hm
  obtain ⟨i, j, k, hi, hj, hk, hijk⟩ := hn
  obtain ⟨i', k', l, hi', hk', hl, hikl⟩ := hm
  obtain rfl := hi.unique hi'
  obtain rfl := hk.unique hk'
  exact ⟨i, j, l, hi, hj, hl, argCCW_trans hijk hikl⟩

theorem slopeCCW_trans {a b c d : Plane →L[ℝ] ℝ}
    (habc : SlopeCCW a b c) (hacd : SlopeCCW a c d) : SlopeCCW a b d :=
  argCCW_trans habc hacd

@[fun_prop] theorem continuous_slopeNormal : Continuous slopeNormal := by
  unfold slopeNormal
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem isOpen_slopeCCW (a b : Plane →L[ℝ] ℝ) :
    IsOpen {r | SlopeCCW a r b} := by
  exact isOpen_argCCW.preimage
    (continuous_const.prodMk (continuous_slopeNormal.prodMk continuous_const))

theorem exists_mem_skeleton_arc {D Q : Set (Plane →L[ℝ] ℝ)}
    (hdense : D ⊆ closure Q) {a b r : Plane →L[ℝ] ℝ}
    (hr : r ∈ D) (ho : SlopeCCW a r b) : ∃ q ∈ Q, SlopeCCW a q b := by
  obtain ⟨q, hq, hqQ⟩ := mem_closure_iff.mp (hdense hr)
    {s | SlopeCCW a s b} (isOpen_slopeCCW a b) ho
  exact ⟨q, hqQ, hq⟩

theorem exists_finset_min_of_trans {α : Type*} (R : α → α → Prop)
    (hirr : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (s : Finset α) (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, ¬ R b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hs'
      by_cases hab : R a b
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro c hc hca
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hirr c hca
        · exact hmin c hc (htrans c a b hca hab)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro c hc hcb
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hab hcb
        · exact hmin c hc hcb
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst s
      refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      intro b hb
      have hba : b = a := by simpa using hb
      subst b
      exact hirr a

end AhlbergHoffman.A2.PartA
