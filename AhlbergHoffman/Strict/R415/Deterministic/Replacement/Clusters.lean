/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # Complete short flag clusters and the finite replacement mask

Everything here is a statement about plain predicates `F Um Up : ℤ → Prop` on old slots:
`F` marks a large primary cost, `Um`/`Up` mark successful incoming/outgoing transition
tests. No probability measure, event or sample space occurs; a world-space consumer
instantiates the predicates at a sample point.

* `ShortCluster F G L a b`: the finite complete-cluster test. Successive flags are
  `G`-connected across every interior integer cut and both `G`-margins are empty.
  It never accepts a proper portion of a longer or infinite run.
* `AcceptedCluster`: a short cluster whose two boundary tests succeed.
* `Covered`: the bounded search over roots `a ∈ [i-L-B, i+B]`, `b ∈ [a, a+L]`; it is
  equivalent to the unbounded existential over accepted clusters.
* `CoversFrom`: the same test at a prescribed leftmost flag; each covered slot has a
  unique root when `2B ≤ G`, so its spare bound is sent to
  exactly one root.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### Complete short clusters -/

/-- The finite, complete cluster test. Connectivity across integer cuts is
equivalent to saying successive flagged indices have separation at most `G`. -/
def ShortCluster (F : ℤ → Prop) (G L a b : ℤ) : Prop :=
  a ≤ b ∧ b - a ≤ L ∧ F a ∧ F b ∧
  (∀ j ∈ Icc (a - G) (a - 1), ¬ F j) ∧
  (∀ j ∈ Icc (b + 1) (b + G), ¬ F j) ∧
  ∀ t ∈ Icc a (b - 1), ∃ j ∈ Icc a t, ∃ k ∈ Icc (t + 1) b, F j ∧ F k ∧ k - j ≤ G

/-- Two distinct complete short clusters are separated by more than `G`. -/
theorem shortCluster_separation {F : ℤ → Prop} {G L a b c d : ℤ}
    (hab : ShortCluster F G L a b) (hcd : ShortCluster F G L c d) (hac : a < c) : b + G < c := by
  obtain ⟨hab, _, hFa, hFb, _, _, hconn⟩ := hab
  obtain ⟨hcd, _, hFc, hFd, hleft, _, _⟩ := hcd
  have hbc : b < c := by
    by_contra hcb
    obtain ⟨j, hj, k, hk, hFj, _, hjk⟩ := hconn (c - 1) ⟨by omega, by omega⟩
    have hklo := hk.1
    exact hleft j ⟨by omega, hj.2⟩ hFj
  by_contra hh
  exact hleft b ⟨by omega, by omega⟩ hFb

/-- A complete short cluster is determined by its leftmost flag. -/
theorem shortCluster_endpoints_unique {F : ℤ → Prop} {G L a b c d : ℤ}
    (hab : ShortCluster F G L a b) (hcd : ShortCluster F G L c d) (hac : a = c) : b = d := by
  subst c
  by_contra hbd
  rcases lt_or_gt_of_ne hbd with hbd | hdb
  · obtain ⟨j, hj, k, hk, _, hFk, hjk⟩ := hcd.2.2.2.2.2.2 b ⟨hab.1, by omega⟩
    have hjhi := hj.2
    exact hab.2.2.2.2.2.1 k ⟨hk.1, by omega⟩ hFk
  · obtain ⟨j, hj, k, hk, _, hFk, hjk⟩ := hab.2.2.2.2.2.2 d ⟨hcd.1, by omega⟩
    have hjhi := hj.2
    exact hcd.2.2.2.2.2.1 k ⟨hk.1, by omega⟩ hFk

/-- The old slots `I(a,b) = [a-B, b+B]` replaced for an accepted cluster. -/
def replacementInterval (B a b : ℤ) : Set ℤ := Icc (a - B) (b + B)

/-- Distinct complete short clusters have disjoint replacement intervals when `2B ≤ G`. -/
theorem replacementIntervals_disjoint {F : ℤ → Prop} {G L B a b c d : ℤ}
    (hG : 2 * B ≤ G) (hab : ShortCluster F G L a b) (hcd : ShortCluster F G L c d)
    (hne : (a, b) ≠ (c, d)) :
    Disjoint (replacementInterval B a b) (replacementInterval B c d) := by
  have hac : a ≠ c := by
    intro he
    exact hne (Prod.ext he (shortCluster_endpoints_unique hab hcd he))
  rcases lt_or_gt_of_ne hac with hac | hca
  · have hsep := shortCluster_separation hab hcd hac
    exact Set.disjoint_left.mpr (fun i hi hj => by
      have hi' : a - B ≤ i ∧ i ≤ b + B := hi
      have hj' : c - B ≤ i ∧ i ≤ d + B := hj
      omega)
  · have hsep := shortCluster_separation hcd hab hca
    exact Set.disjoint_left.mpr (fun i hi hj => by
      have hi' : a - B ≤ i ∧ i ≤ b + B := hi
      have hj' : c - B ≤ i ∧ i ≤ d + B := hj
      omega)

/-- The short-cluster test reads only the flags in `[a-G, b+G]`. -/
theorem shortCluster_congr {F H : ℤ → Prop} {G L a b : ℤ} (hG : 0 ≤ G) (hab : a ≤ b)
    (hFH : ∀ i ∈ Icc (a - G) (b + G), F i ↔ H i) :
    ShortCluster F G L a b ↔ ShortCluster H G L a b := by
  have ha := hFH a ⟨by omega, by omega⟩
  have hb := hFH b ⟨by omega, by omega⟩
  have hl (j : ℤ) (hj : j ∈ Icc (a - G) (a - 1)) := hFH j ⟨hj.1, by have hj2 := hj.2; omega⟩
  have hr (j : ℤ) (hj : j ∈ Icc (b + 1) (b + G)) := hFH j ⟨by have hj1 := hj.1; omega, hj.2⟩
  have hm (j : ℤ) (hj : j ∈ Icc a b) :=
    hFH j ⟨by have hj1 := hj.1; omega, by have hj2 := hj.2; omega⟩
  simp only [ShortCluster, ha, hb]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, hleft, hright, hconn⟩
  · refine ⟨h₁, h₂, h₃, h₄, fun j hj => (hl j hj).not.mp (hleft j hj),
      fun j hj => (hr j hj).not.mp (hright j hj), ?_⟩
    intro t ht
    obtain ⟨j, hj, k, hk, hjF, hkF, hjk⟩ := hconn t ht
    have hta := ht.1
    have htb := ht.2
    have hjt := hj.2
    have hkt := hk.1
    exact ⟨j, hj, k, hk, (hm j ⟨hj.1, by omega⟩).mp hjF,
      (hm k ⟨by omega, hk.2⟩).mp hkF, hjk⟩
  · refine ⟨h₁, h₂, h₃, h₄, fun j hj => (hl j hj).not.mpr (hleft j hj),
      fun j hj => (hr j hj).not.mpr (hright j hj), ?_⟩
    intro t ht
    obtain ⟨j, hj, k, hk, hjF, hkF, hjk⟩ := hconn t ht
    have hta := ht.1
    have htb := ht.2
    have hjt := hj.2
    have hkt := hk.1
    exact ⟨j, hj, k, hk, (hm j ⟨hj.1, by omega⟩).mpr hjF,
      (hm k ⟨by omega, hk.2⟩).mpr hkF, hjk⟩

/-! ### Accepted clusters and the covered mask -/

/-- A complete short cluster with a successful incoming test at `a-B` and a
successful outgoing test at `b+B`. -/
def AcceptedCluster (F Uminus Uplus : ℤ → Prop) (G L B a b : ℤ) : Prop :=
  ShortCluster F G L a b ∧ Uminus (a - B) ∧ Uplus (b + B)

/-- The finite replacement mask `O_i`: slot `i` lies in the replacement interval of an
accepted cluster whose root is searched in the bounded window `[i-L-B, i+B]`. -/
def Covered (F Uminus Uplus : ℤ → Prop) (G L B i : ℤ) : Prop :=
  ∃ a ∈ Icc (i - L - B) (i + B), ∃ b ∈ Icc a (a + L),
    AcceptedCluster F Uminus Uplus G L B a b ∧ i ∈ replacementInterval B a b

/-- The bounded search equals the unbounded existential over accepted clusters. -/
theorem covered_iff_exists_accepted (F Uminus Uplus : ℤ → Prop) (G L B i : ℤ) :
    Covered F Uminus Uplus G L B i ↔
      ∃ a b, AcceptedCluster F Uminus Uplus G L B a b ∧ i ∈ replacementInterval B a b := by
  constructor
  · rintro ⟨a, _, b, _, ha, hi⟩
    exact ⟨a, b, ha, hi⟩
  · rintro ⟨a, b, ha, hi⟩
    have hab := ha.1.1
    have hlen := ha.1.2.1
    have hi' : a - B ≤ i ∧ i ≤ b + B := hi
    exact ⟨a, ⟨by omega, by omega⟩, b, ⟨hab, by omega⟩, ha, hi⟩

/-- A covered slot has a flag in `[i-L-B, i+B]` (its covering witness). -/
theorem covered_has_nearby_flag {F Uminus Uplus : ℤ → Prop} {G L B i : ℤ}
    (hi : Covered F Uminus Uplus G L B i) : ∃ a ∈ Icc (i - L - B) (i + B), F a := by
  obtain ⟨a, ha, b, _, hab, _⟩ := hi
  exact ⟨a, ha, hab.1.2.2.1⟩

/-- Locality of the mask: flags within `L+B+G` and tests within `L+2B` of `i` decide it. -/
theorem covered_congr_of_local {F H Um Up Vm Vp : ℤ → Prop} {G L B i : ℤ}
    (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hF : ∀ j ∈ Icc (i - (L + B + G)) (i + (L + B + G)), F j ↔ H j)
    (hUm : ∀ j ∈ Icc (i - (L + 2 * B)) (i + (L + 2 * B)), Um j ↔ Vm j)
    (hUp : ∀ j ∈ Icc (i - (L + 2 * B)) (i + (L + 2 * B)), Up j ↔ Vp j) :
    Covered F Um Up G L B i ↔ Covered H Vm Vp G L B i := by
  have hclusters (a b : ℤ) (ha : a ∈ Icc (i - L - B) (i + B)) (hb : b ∈ Icc a (a + L)) :
      ShortCluster F G L a b ↔ ShortCluster H G L a b := by
    have ha₀ := ha.1
    have ha₁ := ha.2
    have hb₀ := hb.1
    have hb₁ := hb.2
    apply shortCluster_congr hG hb.1
    intro j hj
    have hj₀ := hj.1
    have hj₁ := hj.2
    exact hF j ⟨by omega, by omega⟩
  have hm (a : ℤ) (ha : a ∈ Icc (i - L - B) (i + B)) : Um (a - B) ↔ Vm (a - B) := by
    have ha₀ := ha.1
    have ha₁ := ha.2
    exact hUm _ ⟨by omega, by omega⟩
  have hp (a b : ℤ) (ha : a ∈ Icc (i - L - B) (i + B)) (hb : b ∈ Icc a (a + L)) :
      Up (b + B) ↔ Vp (b + B) := by
    have ha₀ := ha.1
    have ha₁ := ha.2
    have hb₀ := hb.1
    have hb₁ := hb.2
    exact hUp _ ⟨by omega, by omega⟩
  constructor
  · rintro ⟨a, ha, b, hb, ⟨hc, hm', hp'⟩, hi⟩
    exact ⟨a, ha, b, hb, ⟨(hclusters a b ha hb).mp hc, (hm a ha).mp hm',
      (hp a b ha hb).mp hp'⟩, hi⟩
  · rintro ⟨a, ha, b, hb, ⟨hc, hm', hp'⟩, hi⟩
    exact ⟨a, ha, b, hb, ⟨(hclusters a b ha hb).mpr hc, (hm a ha).mpr hm',
      (hp a b ha hb).mpr hp'⟩, hi⟩

/-! ### The unique root of a covered slot -/

/-- Slot `i` is covered by an accepted cluster whose leftmost flag is `a`. -/
def CoversFrom (F Um Up : ℤ → Prop) (G L B a i : ℤ) : Prop :=
  ∃ b ∈ Icc a (a + L), AcceptedCluster F Um Up G L B a b ∧ i ∈ replacementInterval B a b

theorem coversFrom_bounds {F Um Up : ℤ → Prop} {G L B a i : ℤ}
    (h : CoversFrom F Um Up G L B a i) : a - B ≤ i ∧ i ≤ a + L + B := by
  obtain ⟨b, hb, _, hi⟩ := h
  have hhi := hb.2
  have hi' : a - B ≤ i ∧ i ≤ b + B := hi
  exact ⟨hi'.1, by omega⟩

theorem coversFrom_flag {F Um Up : ℤ → Prop} {G L B a i : ℤ}
    (h : CoversFrom F Um Up G L B a i) : F a := by
  obtain ⟨b, _, hab, _⟩ := h
  exact hab.1.2.2.1

theorem covered_iff_exists_coversFrom (F Um Up : ℤ → Prop) (G L B i : ℤ) :
    Covered F Um Up G L B i ↔ ∃ a, CoversFrom F Um Up G L B a i := by
  constructor
  · rintro ⟨a, _, b, hb, hab, hi⟩
    exact ⟨a, b, hb, hab, hi⟩
  · rintro ⟨a, b, hb, hab, hi⟩
    exact (covered_iff_exists_accepted _ _ _ _ _ _ _).mpr ⟨a, b, hab, hi⟩

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
