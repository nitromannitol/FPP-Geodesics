/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration

/-!
# Agreement of all quartets gives agreement up to a common reversal
Part III, Section 3 (lem:quad, common reversal: agreement of all quartets gives agreement of the two circular orders up to a common reversal).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Agreement of all quartets gives agreement up to a common reversal** (Part III, Section 3).
Let `E` and `S` be two strict cyclic orders on a type of indices (rotation invariant, asymmetric, total on distinct
triples, transitive in cut form, with distinct entries). If for every `E`-counterclockwise quartet `i, j, k, l`
the order `S` is `i, j, k, l` or `i, l, k, j`, then either `E` and `S` agree on every triple, or `E` is `S` reversed
on every triple. -/
theorem eq_or_reverse_of_cyclic_quartets {ι : Type*} (E S : ι → ι → ι → Prop)
    (Erot : ∀ i j k, E i j k → E j k i) (Eswap : ∀ i j k, E i j k → ¬ E i k j)
    (Etot : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i j k ∨ E i k j)
    (Etrans : ∀ i j k l, E i j k → E i k l → E i j l)
    (Edist : ∀ i j k, E i j k → i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (Srot : ∀ i j k, S i j k → S j k i) (Sswap : ∀ i j k, S i j k → ¬ S i k j)
    (Stot : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → S i j k ∨ S i k j)
    (Strans : ∀ i j k l, S i j k → S i k l → S i j l)
    (Sdist : ∀ i j k, S i j k → i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (hquartet : ∀ i j k l, E i j k → E i k l → (S i j k ∧ S i k l) ∨ (S i l k ∧ S i k j)) :
    (∀ i j k, E i j k ↔ S i j k) ∨ (∀ i j k, E i j k ↔ S k j i) := by
  classical
  -- a rotation invariant, cut-transitive relation: the fourth triple of a cyclic quartet
  have cyc : ∀ (R : ι → ι → ι → Prop), (∀ i j k, R i j k → R j k i) →
      (∀ i j k l, R i j k → R i k l → R i j l) →
      ∀ i j k l, R i j k → R i k l → R j k l := by
    intro R Rrot Rtrans i j k l h1 h2
    have h3 : R k l i := Rrot _ _ _ h2
    have h4 : R k i j := Rrot _ _ _ (Rrot _ _ _ h1)
    exact Rrot _ _ _ (Rrot _ _ _ (Rtrans k l i j h3 h4))
  -- `A a b c` : the two orders agree on the triple `a, b, c`
  obtain ⟨A, hA⟩ : ∃ A : ι → ι → ι → Prop, ∀ a b c, A a b c ↔ (E a b c ↔ S a b c) :=
    ⟨fun a b c => (E a b c ↔ S a b c), fun _ _ _ => Iff.rfl⟩
  have Arot : ∀ a b c, A a b c ↔ A b c a := by
    intro a b c
    rw [hA, hA]
    have e : E a b c ↔ E b c a := ⟨Erot a b c, fun h => Erot _ _ _ (Erot _ _ _ h)⟩
    have s : S a b c ↔ S b c a := ⟨Srot a b c, fun h => Srot _ _ _ (Srot _ _ _ h)⟩
    rw [e, s]
  have Aswap : ∀ a b c, A a b c ↔ A a c b := by
    intro a b c
    rw [hA, hA]
    by_cases hd : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · obtain ⟨h1, h2, h3⟩ := hd
      have e1 : E a b c ↔ ¬ E a c b :=
        ⟨Eswap a b c, fun h => (Etot a b c h1 h2 h3).resolve_right h⟩
      have s1 : S a b c ↔ ¬ S a c b :=
        ⟨Sswap a b c, fun h => (Stot a b c h1 h2 h3).resolve_right h⟩
      tauto
    · have n1 : ¬ E a b c := fun h => hd (Edist _ _ _ h)
      have n2 : ¬ E a c b := fun h =>
        hd ⟨(Edist _ _ _ h).2.2, fun e => (Edist _ _ _ h).2.1 e.symm, (Edist _ _ _ h).1⟩
      have n3 : ¬ S a b c := fun h => hd (Sdist _ _ _ h)
      have n4 : ¬ S a c b := fun h =>
        hd ⟨(Sdist _ _ _ h).2.2, fun e => (Sdist _ _ _ h).2.1 e.symm, (Sdist _ _ _ h).1⟩
      tauto
  -- all four triples of a cyclic quartet agree, or none does
  have quart : ∀ i j k l, E i j k → E i k l →
      (A i j k ∧ A i k l ∧ A i j l ∧ A j k l) ∨
        (¬ A i j k ∧ ¬ A i k l ∧ ¬ A i j l ∧ ¬ A j k l) := by
    intro i j k l h1 h2
    have e3 : E i j l := Etrans i j k l h1 h2
    have e4 : E j k l := cyc E Erot Etrans i j k l h1 h2
    rcases hquartet i j k l h1 h2 with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · left
      have s3 : S i j l := Strans i j k l s1 s2
      have s4 : S j k l := cyc S Srot Strans i j k l s1 s2
      simp only [hA]
      exact ⟨iff_of_true h1 s1, iff_of_true h2 s2, iff_of_true e3 s3, iff_of_true e4 s4⟩
    · right
      have s3 : S i l j := Strans i l k j s1 s2
      have s4 : S l k j := cyc S Srot Strans i l k j s1 s2
      have n1 : ¬ S i j k := Sswap i k j s2
      have n2 : ¬ S i k l := Sswap i l k s1
      have n3 : ¬ S i j l := Sswap i l j s3
      have n4 : ¬ S j k l := Sswap j l k (Srot _ _ _ (Srot _ _ _ s4))
      simp only [hA]
      exact ⟨fun h => n1 (h.mp h1), fun h => n2 (h.mp h2), fun h => n3 (h.mp e3),
        fun h => n4 (h.mp e4)⟩
  have Q : ∀ i j k l, E i j k → E i k l →
      (A i j k ↔ A i k l) ∧ (A i j k ↔ A i j l) ∧ (A i j k ↔ A j k l) := by
    intro i j k l h1 h2
    rcases quart i j k l h1 h2 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exact ⟨iff_of_true a1 a2, iff_of_true a1 a3, iff_of_true a1 a4⟩
    · exact ⟨iff_of_false a1 a2, iff_of_false a1 a3, iff_of_false a1 a4⟩
  -- two triples sharing a pair have the same status
  have L1 : ∀ x y z w, x ≠ y → x ≠ z → y ≠ z → x ≠ w → y ≠ w → (A x y z ↔ A x y w) := by
    intro x y z w hxy hxz hyz hxw hyw
    by_cases hzw : z = w
    · rw [hzw]
    have s1 := Aswap x y z
    have s2 := Aswap x y w
    rcases Etot x y z hxy hyz hxz with h1 | h1 <;>
    rcases Etot x y w hxy hyw hxw with h2 | h2 <;>
    rcases Etot x z w hxz hzw hxw with h3 | h3
    · exact (Q x y z w h1 h3).2.1
    · exact ((Q x y w z h2 h3).2.1).symm
    · exact absurd (Etrans x w y z h2 h1) (Eswap x z w h3)
    · obtain ⟨q1, q2, q3⟩ := Q x w y z h2 h1
      tauto
    · obtain ⟨q1, q2, q3⟩ := Q x z y w h1 h2
      tauto
    · exact absurd (Etrans x z y w h1 h2) (Eswap x w z h3)
    · obtain ⟨q1, q2, q3⟩ := Q x z w y h3 h2
      tauto
    · obtain ⟨q1, q2, q3⟩ := Q x w z y h3 h1
      tauto
  -- two triples sharing one element have the same status
  have L2 : ∀ x y z v w, x ≠ y → x ≠ z → y ≠ z → x ≠ v → x ≠ w → v ≠ w →
      (A x y z ↔ A x v w) := by
    intro x y z v w hxy hxz hyz hxv hxw hvw
    by_cases hyv : y = v
    · rw [← hyv]
      exact L1 x y z w hxy hxz hyz hxw (by rw [hyv]; exact hvw)
    · have t1 := L1 x y z v hxy hxz hyz hxv hyv
      have t2 := Aswap x y v
      have t3 := L1 x v y w hxv hxy (Ne.symm hyv) hxw hvw
      exact t1.trans (t2.trans t3)
  -- any two triples of distinct elements have the same status
  have Lc : ∀ a b c d e f, a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      (A a b c ↔ A d e f) := by
    intro a b c d e f hab hac hbc hde hdf hef
    by_cases hda : d = a
    · rw [hda] at hde hdf ⊢
      exact L2 a b c e f hab hac hbc hde hdf hef
    by_cases hdb : d = b
    · rw [hdb] at hde hdf ⊢
      exact (Arot a b c).trans (L2 b c a e f hbc hab.symm hac.symm hde hdf hef)
    by_cases hdc : d = c
    · rw [hdc] at hde hdf ⊢
      exact ((Arot a b c).trans (Arot b c a)).trans
        (L2 c a b e f hac.symm hbc.symm hab hde hdf hef)
    have t1 := L1 a b c d hab hac hbc (Ne.symm hda) (Ne.symm hdb)
    have t2 := (Arot a b d).trans (Arot b d a)
    exact t1.trans (t2.trans (L2 d a b e f hda hdb hab hde hdf hef))
  by_cases hbad : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ A a b c
  · right
    obtain ⟨a, b, c, hab, hac, hbc, hna⟩ := hbad
    have hall : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ A i j k := fun i j k hij hik hjk h =>
      hna ((Lc a b c i j k hab hac hbc hij hik hjk).mpr h)
    intro i j k
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := Edist i j k h
      have hn : ¬ S i j k := fun hs =>
        hall i j k h1 h3 h2 ((hA _ _ _).mpr (iff_of_true h hs))
      exact Srot _ _ _ ((Stot i j k h1 h2 h3).resolve_left hn)
    · intro h
      obtain ⟨h1, h2, h3⟩ := Sdist k j i h
      have s1 : S i k j := Srot _ _ _ (Srot _ _ _ h)
      have hn : ¬ S i j k := Sswap i k j s1
      by_contra hE
      exact hall i j k h2.symm h3.symm h1.symm ((hA _ _ _).mpr (iff_of_false hE hn))
  · left
    have hgood : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → A a b c := fun a b c h1 h2 h3 =>
      by_contra fun h => hbad ⟨a, b, c, h1, h2, h3, h⟩
    intro i j k
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := Edist i j k h
      exact ((hA _ _ _).mp (hgood i j k h1 h3 h2)).mp h
    · intro h
      obtain ⟨h1, h2, h3⟩ := Sdist i j k h
      exact ((hA _ _ _).mp (hgood i j k h1 h3 h2)).mpr h

end AhlbergHoffman.A2.Faces
