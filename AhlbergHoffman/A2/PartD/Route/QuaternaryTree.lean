/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.RelClasses

/-!
# The quaternary prefix tree of the cross-root transfer

Inside a set `Y` of rays from `v` whose ends lie
strictly between those of `L` and `U`, with no prefix cylinder meeting `Y` in a countable set, there is
a quaternary tree of prefixes whose cylinders are nested, avoid the cut ray `E`, lie strictly between
`L` and `U`, meet `Y`, and are ordered in the cut order of `E` along each word. The order-convexity of
cut-avoiding cylinders is the hypothesis `hconv`.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartD

section QuaternaryTree

open Classical in
private theorem qt_sort4 {α : Type*} (r : α → α → Prop) (htrans : ∀ a b c, r a b → r b c → r a c)
    (hirr : ∀ a, ¬ r a a) (s : Finset α)
    (htri : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a) (hs : s.card = 4) :
    ∃ f : Fin 4 → α, (∀ i, f i ∈ s) ∧ ∀ i j, i < j → r (f i) (f j) := by
  let r' : s → s → Prop := fun a b => r a.1 b.1
  have : IsStrictTotalOrder s r' :=
    { irrefl := fun a => hirr a.1
      trans := fun a b c => htrans a.1 b.1 c.1
      trichotomous := fun a b hab hba => by
        by_contra h
        rcases htri a.1 a.2 b.1 b.2 (fun e => h (Subtype.ext e)) with h' | h'
        · exact hab h'
        · exact hba h' }
  let _ : LinearOrder s := linearOrderOfSTO r'
  have hc : Fintype.card s = 4 := by simp [hs]
  let e := monoEquivOfFin s hc
  refine ⟨fun i => (e i).1, fun i => (e i).2, fun i j hij => ?_⟩
  have : e i < e j := e.strictMono hij
  exact this

private theorem qt_trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsCCW E a b) (h2 : EndsCCW E b c) :
    EndsCCW E a c :=
  (PartB.Transfer.endsCCW_trans_at_cut (E := b) h2.rotate h1.rotate.rotate).rotate

private theorem qt_cut_left {E L U g : ℕ → ℤ × ℤ} (h1 : EndsCCW E L U) (h2 : EndsCCW L g U) :
    EndsCCW E L g :=
  PartB.Transfer.endsCCW_trans_at_cut (E := U) h1.rotate.rotate h2.rotate.rotate

private theorem qt_cut_right {E L U g : ℕ → ℤ × ℤ} (h1 : EndsCCW E L U) (h2 : EndsCCW L g U) :
    EndsCCW E g U :=
  (PartB.Transfer.endsCCW_trans_at_cut (E := L) h2 h1.rotate).rotate.rotate

private theorem qt_inner {E L g U : ℕ → ℤ × ℤ} (h1 : EndsCCW E L g) (h2 : EndsCCW E g U) :
    EndsCCW L g U :=
  PartB.Transfer.endsCCW_trans_at_cut h1 h2

private theorem qt_rays_zero {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (h : g ∈ rays ω v) :
    g ∈ rays ω (g 0) := by
  have := h.1
  rw [this]
  exact h

private theorem qt_tri {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E a b : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) (haE : a ≠ E) (hbE : b ≠ E)
    (hab : a ≠ b) : EndsCCW E a b ∨ EndsCCW E b a :=
  PartA.endsCCW_or_endsCCW hω (qt_rays_zero hE) (qt_rays_zero ha) (qt_rays_zero hb)
    (fun h => haE (eq_of_coalesce_of_mem_rays hω hE ha h).symm)
    (fun h => hab (eq_of_coalesce_of_mem_rays hω ha hb h))
    (fun h => hbE (eq_of_coalesce_of_mem_rays hω hE hb h).symm)

private theorem qt_pathPrefix_length (g : ℕ → ℤ × ℤ) (k : ℕ) :
    (pathPrefix g k).length = k := by
  simp [pathPrefix]

private theorem qt_pathPrefix_getElem (g : ℕ → ℤ × ℤ) (k i : ℕ)
    (hi : i < (pathPrefix g k).length) : (pathPrefix g k)[i] = g (i + 1) := by
  simp [pathPrefix]

private theorem qt_mem_cyl_pathPrefix {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v)
    (k : ℕ) : g ∈ cyl ω v (pathPrefix g k) :=
  ⟨hg, fun i hi => (qt_pathPrefix_getElem g k i hi).symm⟩

private theorem qt_pathPrefix_eq_of_mem_cyl {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    {P : List (ℤ × ℤ)} (hg : g ∈ cyl ω v P) : pathPrefix g P.length = P := by
  apply List.ext_getElem (qt_pathPrefix_length g _)
  intro i h1 h2
  rw [qt_pathPrefix_getElem]
  exact hg.2 i h2

private theorem qt_cyl_mono {ω : Config} {v : ℤ × ℤ} {P Q : List (ℤ × ℤ)} (h : P <+: Q) :
    cyl ω v Q ⊆ cyl ω v P := fun _ hg =>
  ⟨hg.1, fun i hi => by rw [hg.2 i (lt_of_lt_of_le hi h.length_le)]; exact (h.getElem hi).symm⟩

private theorem qt_exists_idx {ω : Config} {v : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω v)
    (hb : b ∈ rays ω v) (hab : a ≠ b) : ∃ k, 1 ≤ k ∧ a k ≠ b k := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hab
  refine ⟨k, ?_, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact absurd (ha.1.trans hb.1.symm) hk
  · exact h

private theorem qt_not_mem_cyl {ω : Config} {v : ℤ × ℤ} {h r : ℕ → ℤ × ℤ} {k j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ k) (hne : h j ≠ r j) : r ∉ cyl ω v (pathPrefix h k) := by
  intro hm
  have hlt : j - 1 < (pathPrefix h k).length := by rw [qt_pathPrefix_length]; omega
  have h1 := hm.2 (j - 1) hlt
  rw [qt_pathPrefix_getElem, Nat.sub_add_cancel hj] at h1
  exact hne h1.symm

/-- Convexity of the cut-avoiding cylinders in the cut order of `E`. -/
private def QConv (ω : Config) (v : ℤ × ℤ) (E : ℕ → ℤ × ℤ) : Prop :=
  ∀ P : List (ℤ × ℤ), P ≠ pathPrefix E P.length →
    ∀ g₁ g₂ g : ℕ → ℤ × ℤ, g₁ ∈ cyl ω v P → g₂ ∈ cyl ω v P → g ∈ rays ω v →
      EndsLE E g₁ g → EndsLE E g g₂ → g ∈ cyl ω v P

private theorem qt_le {E a b : ℕ → ℤ × ℤ} (h : EndsCCW E a b) : EndsLE E a b :=
  Or.inr (Or.inr h)

private theorem qt_ord {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (hconv : QConv ω v E) {P P' : List (ℤ × ℤ)}
    (hP : P ≠ pathPrefix E P.length) (hP' : P' ≠ pathPrefix E P'.length)
    (hnE : ∀ g ∈ cyl ω v P, g ≠ E) (hnE' : ∀ g ∈ cyl ω v P', g ≠ E)
    (hdisj : ∀ x, x ∈ cyl ω v P → x ∉ cyl ω v P') {a b : ℕ → ℤ × ℤ}
    (ha : a ∈ cyl ω v P) (hb : b ∈ cyl ω v P') (hab : EndsCCW E a b) :
    ∀ g ∈ cyl ω v P, ∀ g' ∈ cyl ω v P', EndsCCW E g g' := by
  intro g hg g' hg'
  by_contra hn
  have hne : g ≠ g' := fun e => hdisj g hg (e ▸ hg')
  have h1 : EndsCCW E g' g :=
    (qt_tri hω hE hg.1 hg'.1 (hnE g hg) (hnE' g' hg') hne).resolve_left hn
  have hbg : b ≠ g := fun e => hdisj g hg (e ▸ hb)
  rcases qt_tri hω hE hb.1 hg.1 (hnE' b hb) (hnE g hg) hbg with h | h
  · exact hdisj b (hconv P hP a g b ha hg hb.1 (qt_le hab) (qt_le h)) hb
  · exact hdisj g hg (hconv P' hP' g' b g hg' hb hg.1 (qt_le h1) (qt_le h))

/-- A node of the tree: its cylinder lies strictly between `L` and `U` and meets `Y`. -/
private def QGood (ω : Config) (v : ℤ × ℤ) (L U : ℕ → ℤ × ℤ) (Y : Set (ℕ → ℤ × ℤ))
    (P : List (ℤ × ℤ)) : Prop :=
  (∀ g ∈ cyl ω v P, EndsCCW L g U) ∧ ∃ y ∈ Y, y ∈ cyl ω v P

private theorem qt_good_ne {ω : Config} {v : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ} (hELU : EndsCCW E L U)
    {Y : Set (ℕ → ℤ × ℤ)} {P : List (ℤ × ℤ)} (hP : QGood ω v L U Y P) :
    ∀ g ∈ cyl ω v P, g ≠ E := by
  intro g hg e
  have := hP.1 g hg
  rw [e] at this
  exact hELU.rotate.not_swap this

private theorem qt_good_prefix {ω : Config} {v : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v)
    (hELU : EndsCCW E L U) {Y : Set (ℕ → ℤ × ℤ)} {P : List (ℤ × ℤ)} (hP : QGood ω v L U Y P) :
    P ≠ pathPrefix E P.length := by
  intro h
  have hm := qt_mem_cyl_pathPrefix hE P.length
  rw [← h] at hm
  exact qt_good_ne hELU hP E hm rfl

private theorem qt_step {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (hELU : EndsCCW E L U) (hconv : QConv ω v E)
    {Y : Set (ℕ → ℤ × ℤ)} (hY : ∀ g ∈ Y, g ∈ rays ω v ∧ EndsCCW L g U)
    (hYk : ∀ h ∈ Y, ∀ m : ℕ, ¬ {g | g ∈ Y ∧ ∀ i ≤ m, g i = h i}.Countable)
    {P : List (ℤ × ℤ)} (hP : QGood ω v L U Y P) :
    ∃ Q : Fin 4 → List (ℤ × ℤ), (∀ i, QGood ω v L U Y (Q i)) ∧
      (∀ i, P <+: Q i ∧ P ≠ Q i) ∧
      ∀ i j : Fin 4, i < j → ∀ g ∈ cyl ω v (Q i), ∀ g' ∈ cyl ω v (Q j),
        EndsCCW E g g' := by
  obtain ⟨hZ, y, hyY, hy⟩ := hP
  have hP' : QGood ω v L U Y P := ⟨hZ, y, hyY, hy⟩
  let S : Set (ℕ → ℤ × ℤ) := {g | g ∈ Y ∧ ∀ i ≤ P.length, g i = y i}
  have hSinf : S.Infinite := fun hfin => hYk y hyY P.length hfin.countable
  have hSsub : ∀ g ∈ S, g ∈ cyl ω v P := fun g hg =>
    ⟨(hY g hg.1).1, fun i hi => (hg.2 (i + 1) hi).trans (hy.2 i hi)⟩
  obtain ⟨s, hsS, hscard⟩ := hSinf.exists_subset_card_eq 4
  obtain ⟨f, hfs, hfo⟩ := qt_sort4 (EndsCCW E) (fun a b c => qt_trans) (fun a h => h.distinct.2.1 rfl)
    s (fun a ha b hb hab => qt_tri hω hE (hSsub a (hsS ha)).1 (hSsub b (hsS hb)).1
      (qt_good_ne hELU hP' a (hSsub a (hsS ha))) (qt_good_ne hELU hP' b (hSsub b (hsS hb))) hab)
    hscard
  have hfS : ∀ i, f i ∈ S := fun i => hsS (hfs i)
  have hfne : ∀ i j, i ≠ j → f i ≠ f j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hfo i j h).distinct.2.1
    · exact (hfo j i h).distinct.2.1.symm
  have hidx : ∀ p : Fin 4 × Fin 4, ∃ k, p.1 ≠ p.2 → 1 ≤ k ∧ f p.1 k ≠ f p.2 k := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨k, hk1, hk2⟩ := qt_exists_idx (hSsub _ (hfS p.1)).1 (hSsub _ (hfS p.2)).1
        (hfne _ _ h)
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
  choose k hk using hidx
  let m : ℕ := max (Finset.univ.sup k) P.length + 1
  have hmP : P.length < m := Nat.lt_succ_of_le (le_max_right _ _)
  have hmk : ∀ p : Fin 4 × Fin 4, k p ≤ m := fun p =>
    (Finset.le_sup (f := k) (Finset.mem_univ p)).trans
      ((le_max_left _ _).trans (Nat.le_succ _))
  have hQlen : ∀ i, (pathPrefix (f i) m).length = m := fun i => qt_pathPrefix_length _ _
  have hfQ : ∀ i, f i ∈ cyl ω v (pathPrefix (f i) m) := fun i =>
    qt_mem_cyl_pathPrefix (hSsub _ (hfS i)).1 m
  have hpre : ∀ i, P <+: pathPrefix (f i) m := by
    intro i
    rw [List.prefix_iff_getElem]
    refine ⟨by rw [hQlen]; exact hmP.le, fun x hx => ?_⟩
    rw [qt_pathPrefix_getElem]
    exact ((hSsub _ (hfS i)).2 x hx).symm
  have hsub : ∀ i, cyl ω v (pathPrefix (f i) m) ⊆ cyl ω v P := fun i =>
    qt_cyl_mono (hpre i)
  have hgood : ∀ i, QGood ω v L U Y (pathPrefix (f i) m) := fun i =>
    ⟨fun g hg => hZ g (hsub i hg), f i, (hfS i).1, hfQ i⟩
  have hdisj : ∀ i j, i ≠ j → ∀ x, x ∈ cyl ω v (pathPrefix (f i) m) →
      x ∉ cyl ω v (pathPrefix (f j) m) := by
    intro i j hij x hxi hxj
    have e1 := qt_pathPrefix_eq_of_mem_cyl hxi
    have e2 := qt_pathPrefix_eq_of_mem_cyl hxj
    rw [hQlen] at e1 e2
    have e : pathPrefix (f i) m = pathPrefix (f j) m := e1.symm.trans e2
    obtain ⟨h1, h2⟩ := hk (i, j) hij
    have hm' := hfQ j
    rw [← e] at hm'
    exact qt_not_mem_cyl (ω := ω) (v := v) h1 (hmk (i, j)) h2 hm'
  refine ⟨fun i => pathPrefix (f i) m, hgood, fun i => ⟨hpre i, ?_⟩, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [hQlen] at this
    omega
  · intro i j hij
    exact qt_ord hω hE hconv (qt_good_prefix hE hELU (hgood i)) (qt_good_prefix hE hELU (hgood j))
      (qt_good_ne hELU (hgood i)) (qt_good_ne hELU (hgood j)) (hdisj i j hij.ne) (hfQ i) (hfQ j)
      (hfo i j hij)

private def qtF {α : Type*} (root : α) (step : α → Fin 4 → α) : List (Fin 4) → α
  | [] => root
  | j :: ρ => step (qtF root step ρ) j

private theorem qt_root {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hELU : EndsCCW E L U)
    (hconv : QConv ω v E) {Y : Set (ℕ → ℤ × ℤ)} (hY : ∀ g ∈ Y, g ∈ rays ω v ∧ EndsCCW L g U)
    (hYne : Y.Nonempty) : ∃ P, QGood ω v L U Y P := by
  obtain ⟨h, hhY⟩ := hYne
  obtain ⟨hhR, hhLU⟩ := hY h hhY
  have hEh : EndsCCW E h U := qt_cut_right hELU hhLU
  have hLh : EndsCCW E L h := qt_cut_left hELU hhLU
  obtain ⟨kE, hkE1, hkE⟩ := qt_exists_idx hhR hE hEh.distinct.1.symm
  obtain ⟨kL, hkL1, hkL⟩ := qt_exists_idx hhR hL hhLU.distinct.1.symm
  obtain ⟨kU, hkU1, hkU⟩ := qt_exists_idx hhR hU hhLU.distinct.2.1
  let k : ℕ := max kE (max kL kU)
  have hEn : E ∉ cyl ω v (pathPrefix h k) :=
    qt_not_mem_cyl hkE1 (le_max_left _ _) hkE
  have hLn : L ∉ cyl ω v (pathPrefix h k) :=
    qt_not_mem_cyl hkL1 ((le_max_left _ _).trans (le_max_right _ _)) hkL
  have hUn : U ∉ cyl ω v (pathPrefix h k) :=
    qt_not_mem_cyl hkU1 ((le_max_right _ _).trans (le_max_right _ _)) hkU
  have hP0 : pathPrefix h k ≠ pathPrefix E (pathPrefix h k).length := by
    intro e
    apply hEn
    have hm := qt_mem_cyl_pathPrefix hE (pathPrefix h k).length
    rw [← e] at hm
    exact hm
  have hhC := qt_mem_cyl_pathPrefix hhR k
  refine ⟨pathPrefix h k, fun g hg => ?_, h, hhY, hhC⟩
  have hgE : g ≠ E := fun e => hEn (e ▸ hg)
  have hgL : g ≠ L := fun e => hLn (e ▸ hg)
  have hgU : g ≠ U := fun e => hUn (e ▸ hg)
  have hLE : L ≠ E := hELU.distinct.1.symm
  have hUE : U ≠ E := hELU.distinct.2.2.symm
  have hmid : EndsCCW E L g := by
    rcases qt_tri hω hE hg.1 hL hgE hLE hgL with h1 | h1
    · exact absurd (hconv _ hP0 g h L hg hhC hL (qt_le h1) (qt_le hLh)) hLn
    · exact h1
  have hup : EndsCCW E g U := by
    rcases qt_tri hω hE hg.1 hU hgE hUE hgU with h1 | h1
    · exact h1
    · exact absurd (hconv _ hP0 h g U hhC hg hU (qt_le hEh) (qt_le h1)) hUn
  exact qt_inner hmid hup

/-- **A quaternary prefix tree** of cylinders inside `Y`, nested, strictly between `L` and `U`,
meeting `Y`, with the four children of each node ordered in the cut order of `E`. -/
theorem exists_quaternary_tree_of_convex {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E L U : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v) (hL : L ∈ rays ω v) (hU : U ∈ rays ω v)
    (hELU : EndsCCW E L U)
    (hconv : ∀ P : List (ℤ × ℤ), P ≠ pathPrefix E P.length →
      ∀ g₁ g₂ g : ℕ → ℤ × ℤ, g₁ ∈ cyl ω v P → g₂ ∈ cyl ω v P → g ∈ rays ω v →
        EndsLE E g₁ g → EndsLE E g g₂ → g ∈ cyl ω v P)
    {Y : Set (ℕ → ℤ × ℤ)} (hY : ∀ g ∈ Y, g ∈ rays ω v ∧ EndsCCW L g U) (hYne : Y.Nonempty)
    (hYk : ∀ h ∈ Y, ∀ m : ℕ, ¬ {g | g ∈ Y ∧ ∀ i ≤ m, g i = h i}.Countable) :
    ∃ T : List (Fin 4) → List (ℤ × ℤ),
      (∀ σ, ∀ g ∈ cyl ω v (T σ), EndsCCW L g U) ∧
      (∀ σ, (cyl ω v (T σ) ∩ Y).Nonempty) ∧
      (∀ σ j, T σ <+: T (σ ++ [j]) ∧ T σ ≠ T (σ ++ [j])) ∧
      ∀ σ (i j : Fin 4), i < j → ∀ g ∈ cyl ω v (T (σ ++ [i])),
        ∀ g' ∈ cyl ω v (T (σ ++ [j])), EndsCCW E g g' := by
  obtain ⟨P0, hP0⟩ := qt_root hω hE hL hU hELU hconv hY hYne
  have hstep : ∀ p : {P // QGood ω v L U Y P}, ∃ Q : Fin 4 → {P // QGood ω v L U Y P},
      (∀ i, p.1 <+: (Q i).1 ∧ p.1 ≠ (Q i).1) ∧
      ∀ i j : Fin 4, i < j → ∀ g ∈ cyl ω v (Q i).1, ∀ g' ∈ cyl ω v (Q j).1,
        EndsCCW E g g' := by
    intro p
    obtain ⟨Q, hQg, hQp, hQo⟩ := qt_step hω hE hELU hconv hY hYk p.2
    exact ⟨fun i => ⟨Q i, hQg i⟩, hQp, hQo⟩
  choose step hstep1 hstep2 using hstep
  have hF : ∀ σ j, qtF (⟨P0, hP0⟩ : {P // QGood ω v L U Y P}) step (σ ++ [j]).reverse =
      step (qtF ⟨P0, hP0⟩ step σ.reverse) j := by
    intro σ j
    simp [qtF]
  refine ⟨fun σ => (qtF ⟨P0, hP0⟩ step σ.reverse).1, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact (qtF ⟨P0, hP0⟩ step σ.reverse).2.1
  · intro σ
    obtain ⟨y, hy, hyc⟩ := (qtF ⟨P0, hP0⟩ step σ.reverse).2.2
    exact ⟨y, hyc, hy⟩
  · intro σ j
    show _ <+: (qtF ⟨P0, hP0⟩ step (σ ++ [j]).reverse).1 ∧ _ ≠ (qtF ⟨P0, hP0⟩ step (σ ++ [j]).reverse).1
    rw [hF]
    exact hstep1 _ j
  · intro σ i j hij g hg g' hg'
    change g ∈ cyl ω v (qtF ⟨P0, hP0⟩ step (σ ++ [i]).reverse).1 at hg
    change g' ∈ cyl ω v (qtF ⟨P0, hP0⟩ step (σ ++ [j]).reverse).1 at hg'
    rw [hF] at hg hg'
    exact hstep2 _ i j hij g hg g' hg'

end QuaternaryTree

end AhlbergHoffman.A2.PartD
