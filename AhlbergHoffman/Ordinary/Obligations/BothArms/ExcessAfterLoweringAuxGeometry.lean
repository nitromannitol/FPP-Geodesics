/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.OneEdgeFormula

/-!
# Helpers: lowering one edge of a bigeodesic (path geometry)

Deterministic facts about the segments of a bigeodesic `q` and the passage times after lowering the
weight of one edge `e = {q i, q (i + 1)}`: sub-segments of a bigeodesic split passage times additively,
lowering `e` by `d` lowers every passage time by at most `d` (from the one-edge formula), the bigeodesic
stays a bigeodesic, and the two legs of a site `y` to a far terminal of `q` change by the savings
`[d - (T(y, u) + T(u, z) - T(y, z))]_+` (formula (12.2a), Part I, Section 12 and (12.2a)).
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.Ordinary.ExcessAfterLoweringAux

variable {ω : Config} {q : ℤ → ℤ × ℤ}

/-! ### Elementary facts on passage times -/

theorem passageTime_tri (ω : Config) (x y z : ℤ × ℤ) :
    (passageTime ω x z : ℝ) ≤ passageTime ω x y + passageTime ω y z := by
  exact_mod_cast Shape.passageTime_triangle ω x y z

theorem passageTime_symm_real (ω : Config) (x y : ℤ × ℤ) :
    (passageTime ω x y : ℝ) = passageTime ω y x := by
  rw [Shape.passageTime_symm ω x y]

/-- An edge `e = {u, v}` is a walk from `u` to `v`: `T(u, v) ≤ ω e`. -/
theorem passageTime_le_weight (ω : Config) (e : Edge) {u v : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(u, v)) : passageTime ω u v ≤ ω e := by
  have hadj : grid.Adj u v := by
    have h := e.2
    rw [he] at h
    exact h
  have h := Shape.passageTime_le_walkCost ω (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  rw [Glue.walkCost_cons] at h
  have h2 : ω ⟨s(u, v), hadj⟩ = ω e := congrArg ω (Subtype.ext he.symm)
  simpa [h2, walkCost] using h

/-! ### Segments of a bigeodesic -/

theorem adj_of_isBigeodesic (hq : IsBigeodesic ω q) (i : ℤ) : grid.Adj (q i) (q (i + 1)) :=
  ((Bigeo.Part2.isBigeodesic_iff ω q).1 hq).1 i

theorem segCost_eq (hq : IsBigeodesic ω q) (a : ℤ) (n : ℕ) :
    Bigeo.Part2.segCost ω q a n = passageTime ω (q a) (q (a + n)) :=
  ((Bigeo.Part2.isBigeodesic_iff ω q).1 hq).2 a n

theorem edgeW_eq (ω : Config) (e : Edge) {x y : ℤ × ℤ} (h : grid.Adj x y)
    (he : (e : Sym2 (ℤ × ℤ)) = s(x, y)) : Bigeo.Part2.edgeW ω x y = ω e := by
  unfold Bigeo.Part2.edgeW
  simp only [h, dite_true]
  exact congrArg ω (Subtype.ext he.symm)

theorem segCost_one (ω : Config) (q : ℤ → ℤ × ℤ) (i : ℤ) (e : Edge) (hadj : grid.Adj (q i) (q (i + 1)))
    (he : (e : Sym2 (ℤ × ℤ)) = s(q i, q (i + 1))) : Bigeo.Part2.segCost ω q i 1 = ω e := by
  simp only [Bigeo.Part2.segCost, Finset.sum_range_one, Nat.cast_zero, add_zero]
  exact edgeW_eq ω e hadj he

/-- Passage times are additive along a bigeodesic. -/
theorem passageTime_split (hq : IsBigeodesic ω q) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (passageTime ω (q a) (q c) : ℝ) = passageTime ω (q a) (q b) + passageTime ω (q b) (q c) := by
  obtain ⟨m, rfl⟩ := Int.le.dest hab
  obtain ⟨n, rfl⟩ := Int.le.dest hbc
  have h := segCost_eq hq a (m + n)
  have e : a + ((m + n : ℕ) : ℤ) = a + m + n := by push_cast; ring
  rw [e, Bigeo.Part2.segCost_add, segCost_eq hq a m, segCost_eq hq (a + m) n] at h
  exact_mod_cast h.symm

/-- The passage time across one step of a bigeodesic is the weight of the step. -/
theorem passageTime_step (hq : IsBigeodesic ω q) (i : ℤ) (e : Edge)
    (he : (e : Sym2 (ℤ × ℤ)) = s(q i, q (i + 1))) :
    (passageTime ω (q i) (q (i + 1)) : ℝ) = ω e := by
  have h := segCost_eq hq i 1
  rw [segCost_one ω q i e (adj_of_isBigeodesic hq i) he] at h
  simp only [Nat.cast_one] at h
  rw [← h]

theorem segCost_split3 (ω : Config) (q : ℤ → ℤ × ℤ) (x : ℤ) (m n : ℕ) :
    Bigeo.Part2.segCost ω q x (m + 1 + n) = Bigeo.Part2.segCost ω q x m +
      Bigeo.Part2.segCost ω q (x + m) 1 + Bigeo.Part2.segCost ω q (x + m + 1) n := by
  have e : x + ((m + 1 : ℕ) : ℤ) = x + m + 1 := by push_cast; ring
  rw [Bigeo.Part2.segCost_add, Bigeo.Part2.segCost_add ω q x m 1, e]

theorem segCost_mono_config {ω ω' : Config} (h : ∀ e, ω' e ≤ ω e) (q : ℤ → ℤ × ℤ) (a : ℤ) (n : ℕ) :
    Bigeo.Part2.segCost ω' q a n ≤ Bigeo.Part2.segCost ω q a n := by
  unfold Bigeo.Part2.segCost
  refine Finset.sum_le_sum fun k _ => ?_
  unfold Bigeo.Part2.edgeW
  split_ifs with hk
  · exact h _
  · exact le_rfl

/-! ### Passage times after lowering one edge -/

theorem update_le (ω : Config) (e : Edge) (s : ℝ≥0) (hs : s ≤ ω e) (e' : Edge) :
    Function.update ω e s e' ≤ ω e' := by
  by_cases h : e' = e
  · subst h
    simpa using hs
  · rw [Function.update_of_ne h]

/-- Lowering the weight of `e` by `d` lowers every passage time by at most `d`. -/
theorem sub_le_passageTime_update (ω : Config) (e : Edge) {u v : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(u, v)) (s : ℝ≥0) (hs : s ≤ ω e) (x y : ℤ × ℤ) :
    (passageTime ω x y : ℝ) - ((ω e : ℝ) - s) ≤ passageTime (Function.update ω e s) x y := by
  rw [passageTime_update_eq_min ω e u v he s hs x y]
  have huv : (passageTime ω u v : ℝ) ≤ ω e := by exact_mod_cast passageTime_le_weight ω e he
  have hvu : (passageTime ω v u : ℝ) ≤ ω e := by
    exact_mod_cast passageTime_le_weight ω e (he.trans Sym2.eq_swap)
  have h1 := passageTime_tri ω x u v
  have h2 := passageTime_tri ω x v y
  have h3 := passageTime_tri ω x v u
  have h4 := passageTime_tri ω x u y
  have hd : (s : ℝ) ≤ ω e := by exact_mod_cast hs
  refine le_min (by linarith) (le_min ?_ ?_)
  · have := passageTime_tri ω u v y
    linarith
  · have := passageTime_tri ω v u y
    linarith

/-- The bigeodesic `q` stays a bigeodesic after lowering the weight of one of its edges. -/
theorem isBigeodesic_update (hq : IsBigeodesic ω q) (i : ℤ) (e : Edge)
    (he : (e : Sym2 (ℤ × ℤ)) = s(q i, q (i + 1))) (s : ℝ≥0) (hs : s ≤ ω e) :
    IsBigeodesic (Function.update ω e s) q := by
  have hadj := adj_of_isBigeodesic hq
  have hle := update_le ω e s hs
  have big : ∀ (x : ℤ) (N : ℕ), x ≤ i → i + 1 ≤ x + N →
      Bigeo.Part2.segCost (Function.update ω e s) q x N =
        passageTime (Function.update ω e s) (q x) (q (x + N)) := by
    intro x N hxi hiN
    obtain ⟨m, hm⟩ := Int.le.dest hxi
    obtain ⟨n, rfl⟩ : ∃ n, N = m + 1 + n := ⟨N - (m + 1), by omega⟩
    refine le_antisymm ?_ (Bigeo.Part2.passageTime_le_segCost _ hadj x _)
    have h3 := segCost_split3 (Function.update ω e s) q x m n
    have h3' := segCost_split3 ω q x m n
    rw [hm] at h3 h3'
    have hmid : Bigeo.Part2.segCost (Function.update ω e s) q i 1 = s := by
      rw [segCost_one _ q i e (hadj i) he]
      simp
    have hmid' : Bigeo.Part2.segCost ω q i 1 = ω e := segCost_one ω q i e (hadj i) he
    have hA := segCost_mono_config hle q x m
    have hC := segCost_mono_config hle q (i + 1) n
    have hL := sub_le_passageTime_update ω e he s hs (q x) (q (x + ((m + 1 + n : ℕ) : ℤ)))
    have h4 := segCost_eq hq x (m + 1 + n)
    have r3 : (Bigeo.Part2.segCost (Function.update ω e s) q x (m + 1 + n) : ℝ) =
        Bigeo.Part2.segCost (Function.update ω e s) q x m + s +
          Bigeo.Part2.segCost (Function.update ω e s) q (i + 1) n := by
      rw [h3, hmid]; push_cast; ring
    have r3' : (Bigeo.Part2.segCost ω q x (m + 1 + n) : ℝ) =
        Bigeo.Part2.segCost ω q x m + ω e + Bigeo.Part2.segCost ω q (i + 1) n := by
      rw [h3', hmid']; push_cast; ring
    have rA : (Bigeo.Part2.segCost (Function.update ω e s) q x m : ℝ) ≤
        Bigeo.Part2.segCost ω q x m := by exact_mod_cast hA
    have rC : (Bigeo.Part2.segCost (Function.update ω e s) q (i + 1) n : ℝ) ≤
        Bigeo.Part2.segCost ω q (i + 1) n := by exact_mod_cast hC
    have r4 : (Bigeo.Part2.segCost ω q x (m + 1 + n) : ℝ) =
        passageTime ω (q x) (q (x + ((m + 1 + n : ℕ) : ℤ))) := by exact_mod_cast h4
    have : (Bigeo.Part2.segCost (Function.update ω e s) q x (m + 1 + n) : ℝ) ≤
        passageTime (Function.update ω e s) (q x) (q (x + ((m + 1 + n : ℕ) : ℤ))) := by
      linarith
    exact_mod_cast this
  rw [Bigeo.Part2.isBigeodesic_iff]
  refine ⟨hadj, fun a n => ?_⟩
  set ω' := Function.update ω e s with hω'
  have hbig := big (a - ((a - i).toNat : ℕ)) ((a - i).toNat + n + (i + 1 - (a + n)).toNat)
    (by omega) (by omega)
  have := Bigeo.Part2.segCost_middle ω' hadj (a - ((a - i).toNat : ℕ)) (a - i).toNat n
    (i + 1 - (a + n)).toNat hbig
  rwa [sub_add_cancel] at this

/-- The leg of a site `y` to a terminal `z` beyond the edge `e = {u, v}` (`T(u, z) = ω e + T(v, z)`) changes by
the saving `[d - (T(y, u) + T(u, z) - T(y, z))]_+` when the weight of `e` is lowered by `d`. -/
theorem passageTime_update_leg (ω : Config) (e : Edge) {u v : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(u, v)) (s : ℝ≥0) (hs : s ≤ ω e) (y z : ℤ × ℤ)
    (hz : (passageTime ω u z : ℝ) = ω e + passageTime ω v z) :
    (passageTime (Function.update ω e s) y z : ℝ) = passageTime ω y z -
      max 0 (((ω e : ℝ) - s) - (passageTime ω y u + passageTime ω u z - passageTime ω y z)) := by
  rw [passageTime_update_eq_min ω e u v he s hs y z]
  have hvu : (passageTime ω v u : ℝ) ≤ ω e := by
    exact_mod_cast passageTime_le_weight ω e (he.trans Sym2.eq_swap)
  have h1 := passageTime_tri ω y v u
  have hmin : min ((passageTime ω y u : ℝ) + s + passageTime ω v z)
      ((passageTime ω y v : ℝ) + s + passageTime ω u z) =
      (passageTime ω y u : ℝ) + s + passageTime ω v z := min_eq_left (by linarith)
  rw [hmin]
  rcases le_total (passageTime ω y z : ℝ) ((passageTime ω y u : ℝ) + s + passageTime ω v z) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    linarith

/-- The passage time between the two ends of a segment of a bigeodesic that contains the edge `e` falls by `d`. -/
theorem passageTime_update_span (ω : Config) (e : Edge) {u v : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(u, v)) (s : ℝ≥0) (hs : s ≤ ω e) (b z : ℤ × ℤ)
    (hb : (passageTime ω b z : ℝ) = passageTime ω b u + ω e + passageTime ω v z) :
    (passageTime (Function.update ω e s) b z : ℝ) = passageTime ω b z - ((ω e : ℝ) - s) := by
  refine le_antisymm ?_ (sub_le_passageTime_update ω e he s hs b z)
  rw [passageTime_update_eq_min ω e u v he s hs b z]
  refine (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq ?_))
  rw [hb]
  ring

end AhlbergHoffman.Ordinary.ExcessAfterLoweringAux
