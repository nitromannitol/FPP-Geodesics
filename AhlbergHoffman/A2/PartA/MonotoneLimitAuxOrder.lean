/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.GapCountAux
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Topology.Sequences

/-!
# Selecting slopes in strict angular order

A convergent sequence of supporting slopes which never attains its limit has a
subsequence whose normal arguments strictly increase or strictly decrease. In
particular this selection needs no regularity of the boundary of the limit shape.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem exists_strictly_ordered_subsequence {f : ℕ → ℝ}
    (hf : ∀ i, ∀ᶠ n in atTop, f n ≠ f i) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (StrictMono (f ∘ p) ∨ StrictAnti (f ∘ p)) := by
  classical
  obtain ⟨q, hq | hq⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) f
  · exact ⟨q, q.strictMono, Or.inl hq⟩
  · have hex (m : ℕ) : ∃ n : ℕ, m < n ∧ f (q n) < f (q m) := by
      have hn := q.strictMono.tendsto_atTop.eventually (hf (q m))
      obtain ⟨n, hmn, hne⟩ := ((eventually_gt_atTop m).and hn).exists
      exact ⟨n, hmn, lt_of_le_of_ne (le_of_not_gt (hq m n hmn)) hne⟩
    let next : ℕ → ℕ := fun m => Nat.find (hex m)
    have hn (m : ℕ) : m < next m ∧ f (q (next m)) < f (q m) := Nat.find_spec (hex m)
    let p : ℕ → ℕ := fun n => next^[n] 0
    have hpstep (n : ℕ) : p (n + 1) = next (p n) := Function.iterate_succ_apply' _ _ _
    have hp : StrictMono p := strictMono_nat_of_lt_succ fun n => by
      rw [hpstep]
      exact (hn _).1
    refine ⟨fun n => q (p n), q.strictMono.comp hp, Or.inr ?_⟩
    apply strictAnti_nat_of_succ_lt
    intro n
    change f (q (p (n + 1))) < f (q (p n))
    rw [hpstep]
    exact (hn _).2

theorem exists_strict_arg_subsequence {μ : PlaneNorm}
    {s : ℕ → Plane →L[ℝ] ℝ} {r : Plane →L[ℝ] ℝ}
    (hs : ∀ n, IsSupporting μ (s n)) (hne : ∀ n, s n ≠ r)
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      (StrictMono (fun n => (slopeComplex (s (p n))).arg) ∨
        StrictAnti (fun n => (slopeComplex (s (p n))).arg)) := by
  apply exists_strictly_ordered_subsequence (f := fun n => (slopeComplex (s n)).arg)
  intro i
  have havoid : ∀ᶠ n in atTop, s n ≠ s i :=
    hlim.eventually (isClosed_singleton.isOpen_compl.mem_nhds (hne i).symm)
  filter_upwards [havoid] with n hn heq
  exact hn (eq_of_slopeComplex_arg_eq (hs n) (hs i) heq)

theorem slopeCCW_of_arg_lt {a b c : Plane →L[ℝ] ℝ}
    (ha : slopeComplex a ≠ 0) (hb : slopeComplex b ≠ 0) (hc : slopeComplex c ≠ 0)
    (hab : (slopeComplex a).arg < (slopeComplex b).arg)
    (hbc : (slopeComplex b).arg < (slopeComplex c).arg) : SlopeCCW a b c :=
  ⟨ha, hb, hc, Or.inl ⟨hab, hbc⟩⟩

end AhlbergHoffman.A2.PartA
