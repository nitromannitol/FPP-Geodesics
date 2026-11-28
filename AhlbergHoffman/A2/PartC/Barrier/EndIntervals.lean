/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.GapSelection

/-! # Nested intervals in the order of ends at a common root -/

@[expose] public section

open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.Barrier

theorem cyc_trans_left {α : Type*} [LinearOrder α] {a b c d : α}
    (h1 : Cyc a b c) (h2 : Cyc a c d) : Cyc a b d := by
  unfold Cyc at *
  grind

theorem cyc_trans_right {α : Type*} [LinearOrder α] {a b c d : α}
    (h1 : Cyc a b d) (h2 : Cyc b c d) : Cyc a c d := by
  unfold Cyc at *
  grind

theorem cyc_middle_of_chain {α : Type*} [LinearOrder α] {a b c d : α}
    (h1 : Cyc a b c) (h2 : Cyc a c d) : Cyc b c d := by
  unfold Cyc at *
  grind

theorem cyc_exterior_of_between {α : Type*} [LinearOrder α] {a b c e : α}
    (h1 : Cyc a b c) (h2 : Cyc c e a) : Cyc c e b ∧ Cyc b e a := by
  unfold Cyc at *
  grind

theorem cyc_of_nested_interval {α : Type*} [LinearOrder α] {a b u v t e : α}
    (hab : Cyc b e a) (hu : u = a ∨ u = b ∨ Cyc a u b)
    (hv : v = a ∨ v = b ∨ Cyc a v b) (huv : Cyc v e u) (ht : Cyc u t v) : Cyc a t b := by
  unfold Cyc at *
  grind

theorem endsCCW_of_treeSBtw_at_root {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hc : c ∈ rays ω x)
    (htree : TreeSBtw a b c) : EndsCCW a b c := by
  obtain ⟨h1, h2, h3⟩ := treeSBtw_distinct_paths htree
  exact (endsCCW_iff_treeSBtw hω ha hb hc h1 h2 h3).mpr htree

theorem endsCCW_trans_left {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c d : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hd : d ∈ rays ω x)
    (h1 : EndsCCW a b c) (h2 : EndsCCW a c d) : EndsCCW a b d := by
  apply endsCCW_of_treeSBtw_at_root hω ha hb hd
  exact cyc_trans_left (treeSBtw_of_endsCCW hω ha hb hc h1)
    (treeSBtw_of_endsCCW hω ha hc hd h2)

theorem endsCCW_trans_right {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c d : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hd : d ∈ rays ω x)
    (h1 : EndsCCW a b d) (h2 : EndsCCW b c d) : EndsCCW a c d := by
  apply endsCCW_of_treeSBtw_at_root hω ha hc hd
  exact cyc_trans_right (treeSBtw_of_endsCCW hω ha hb hd h1)
    (treeSBtw_of_endsCCW hω hb hc hd h2)

theorem endsCCW_middle_of_chain {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c d : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hd : d ∈ rays ω x)
    (h1 : EndsCCW a b c) (h2 : EndsCCW a c d) : EndsCCW b c d := by
  apply endsCCW_of_treeSBtw_at_root hω hb hc hd
  exact cyc_middle_of_chain (treeSBtw_of_endsCCW hω ha hb hc h1)
    (treeSBtw_of_endsCCW hω ha hc hd h2)

theorem endsCCW_initial_of_chain {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c d : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hd : d ∈ rays ω x)
    (h1 : EndsCCW a b d) (h2 : EndsCCW b c d) : EndsCCW a b c :=
  endsCCW_middle_of_chain hω hd ha hb hc h1.rotate.rotate h2.rotate.rotate

theorem endsCCW_exterior_of_between {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c e : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (he : e ∈ rays ω x)
    (h1 : EndsCCW a b c) (h2 : EndsCCW c e a) : EndsCCW c e b ∧ EndsCCW b e a := by
  have hh := cyc_exterior_of_between (treeSBtw_of_endsCCW hω ha hb hc h1)
    (treeSBtw_of_endsCCW hω hc he ha h2)
  exact ⟨endsCCW_of_treeSBtw_at_root hω hc he hb hh.1,
    endsCCW_of_treeSBtw_at_root hω hb he ha hh.2⟩

theorem endsCCW_of_nested_interval {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b u v t e : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hu : u ∈ rays ω x) (hv : v ∈ rays ω x) (ht : t ∈ rays ω x) (he : e ∈ rays ω x)
    (hab : EndsCCW b e a) (huint : u = a ∨ u = b ∨ EndsCCW a u b)
    (hvint : v = a ∨ v = b ∨ EndsCCW a v b) (huv : EndsCCW v e u)
    (htuv : EndsCCW u t v) : EndsCCW a t b := by
  apply endsCCW_of_treeSBtw_at_root hω ha ht hb
  have hucode : rayCode u = rayCode a ∨ rayCode u = rayCode b ∨
      Cyc (rayCode a) (rayCode u) (rayCode b) := by
    rcases huint with h | h | h
    · exact Or.inl (congrArg rayCode h)
    · exact Or.inr (Or.inl (congrArg rayCode h))
    · exact Or.inr (Or.inr (treeSBtw_of_endsCCW hω ha hu hb h))
  have hvcode : rayCode v = rayCode a ∨ rayCode v = rayCode b ∨
      Cyc (rayCode a) (rayCode v) (rayCode b) := by
    rcases hvint with h | h | h
    · exact Or.inl (congrArg rayCode h)
    · exact Or.inr (Or.inl (congrArg rayCode h))
    · exact Or.inr (Or.inr (treeSBtw_of_endsCCW hω ha hv hb h))
  exact cyc_of_nested_interval (treeSBtw_of_endsCCW hω hb he ha hab) hucode hvcode
    (treeSBtw_of_endsCCW hω hv he hu huv) (treeSBtw_of_endsCCW hω hu ht hv htuv)

end AhlbergHoffman.A2.PartC.Barrier
