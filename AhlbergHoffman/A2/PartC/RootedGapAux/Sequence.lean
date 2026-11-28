/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RootedGapAux.Order

/-! # Measurable nested sequences in a cyclic interval -/

@[expose] public section

open MeasureTheory Filter Set Topology
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.RootedGapAux

abbrev GapPath := ℕ → ℤ × ℤ

theorem measurable_evalNat {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]
    (f : ℕ → X → Y) (hf : ∀ n, Measurable (f n)) (N : X → ℕ) (hN : Measurable N) :
    Measurable fun x => f (N x) x := by
  apply measurable_to_countable'
  intro y
  have heq : {x | f (N x) x = y} =
      ⋃ n, {x | N x = n} ∩ {x | f n x = y} := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨N x, rfl, h⟩
    · rintro ⟨n, hNn, hn⟩
      rw [hNn]
      exact hn
  change MeasurableSet {x | f (N x) x = y}
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_eq_fun hN measurable_const).inter
    (measurableSet_eq_fun (hf n) measurable_const)

noncomputable def selectedGapLeft {X : Type*} (A : X → GapPath)
    (U : ℕ → X → GapPath) : ℕ → X → GapPath
  | 0 => U 0
  | n + 1 => fun x => U (firstNat (fun x' m => n + 1 ≤ m ∧
      TreeSBtw (A x') (U m x') (selectedGapLeft A U n x')) x) x

noncomputable def selectedGapRight {X : Type*} (A B : X → GapPath)
    (U V : ℕ → X → GapPath) : ℕ → X → GapPath
  | 0 => fun x => V (firstNat (fun x' m =>
      TreeSBtw (selectedGapLeft A U 0 x') (V m x') (B x')) x) x
  | n + 1 => fun x => V (firstNat (fun x' m => n + 1 ≤ m ∧
      TreeSBtw (selectedGapRight A B U V n x') (V m x') (B x')) x) x

theorem measurable_selectedGapLeft {X : Type*} [MeasurableSpace X]
    (A : X → GapPath) (U : ℕ → X → GapPath)
    (hA : ∀ k, Measurable fun x => A x k)
    (hU : ∀ n k, Measurable fun x => U n x k) :
    ∀ n k, Measurable fun x => selectedGapLeft A U n x k := by
  intro n
  induction n with
  | zero => intro k; exact hU 0 k
  | succ n ih =>
      intro k
      let q : X → ℕ → Prop := fun x m => n + 1 ≤ m ∧
        TreeSBtw (A x) (U m x) (selectedGapLeft A U n x)
      have hq : ∀ m, MeasurableSet {x | q x m} := by
        intro m
        by_cases hm : n + 1 ≤ m
        · have ht := measurableSet_treeSBtw A (fun x => U m x)
            (fun x => selectedGapLeft A U n x) hA (hU m) ih
          rw [show {x | q x m} = {x | TreeSBtw (A x) (U m x)
              (selectedGapLeft A U n x)} by
            ext x
            simp only [Set.mem_ofPred_eq, q]
            constructor
            · rintro ⟨_, htree⟩
              exact htree
            · intro htree
              exact ⟨hm, htree⟩]
          exact ht
        · rw [show {x | q x m} = ∅ by
            ext x
            simp only [Set.mem_ofPred_eq, q, Set.mem_empty_iff_false]
            constructor
            · rintro ⟨hbound, _⟩
              exact hm hbound
            · intro hfalse
              exact False.elim hfalse]
          exact MeasurableSet.empty
      have hN : Measurable (firstNat q) := measurable_firstNat q hq
      exact measurable_evalNat (fun m x => U m x k)
        (fun m => hU m k) (firstNat q) hN

theorem measurable_selectedGapRight {X : Type*} [MeasurableSpace X]
    (A B : X → GapPath) (U V : ℕ → X → GapPath)
    (hA : ∀ k, Measurable fun x => A x k) (hB : ∀ k, Measurable fun x => B x k)
    (hU : ∀ n k, Measurable fun x => U n x k)
    (hV : ∀ n k, Measurable fun x => V n x k) :
    ∀ n k, Measurable fun x => selectedGapRight A B U V n x k := by
  intro n
  induction n with
  | zero =>
      intro k
      have hH := measurable_selectedGapLeft A U hA hU 0
      let q : X → ℕ → Prop := fun x m =>
        TreeSBtw (selectedGapLeft A U 0 x) (V m x) (B x)
      have hq : ∀ m, MeasurableSet {x | q x m} := by
        intro m
        exact measurableSet_treeSBtw (selectedGapLeft A U 0) (fun x => V m x) B
          (fun i => hH i) (fun i => hV m i) hB
      have hN : Measurable (firstNat q) := measurable_firstNat q hq
      exact measurable_evalNat (fun m x => V m x k)
        (fun m => hV m k) (firstNat q) hN
  | succ n ih =>
      intro k
      have hR := ih
      let q : X → ℕ → Prop := fun x m => n + 1 ≤ m ∧
        TreeSBtw (selectedGapRight A B U V n x) (V m x) (B x)
      have hq : ∀ m, MeasurableSet {x | q x m} := by
        intro m
        by_cases hm : n + 1 ≤ m
        · have ht := measurableSet_treeSBtw (selectedGapRight A B U V n)
            (fun x => V m x) B (fun i => hR i) (fun i => hV m i) hB
          rw [show {x | q x m} = {x | TreeSBtw (selectedGapRight A B U V n x)
              (V m x) (B x)} by
            ext x
            simp only [Set.mem_ofPred_eq, q]
            constructor
            · rintro ⟨_, htree⟩
              exact htree
            · intro htree
              exact ⟨hm, htree⟩]
          exact ht
        · rw [show {x | q x m} = ∅ by
            ext x
            simp only [Set.mem_ofPred_eq, q, Set.mem_empty_iff_false]
            constructor
            · rintro ⟨hbound, _⟩
              exact hm hbound
            · intro hfalse
              exact False.elim hfalse]
          exact MeasurableSet.empty
      have hN : Measurable (firstNat q) := measurable_firstNat q hq
      exact measurable_evalNat (fun m x => V m x k)
        (fun m => hV m k) (firstNat q) hN

theorem selectedGapSequences_spec {X : Type*} [MeasurableSpace X]
    (A B : X → GapPath) (U V : ℕ → X → GapPath) (Good : X → Prop)
    (Ray : X → GapPath → Prop)
    (hA : ∀ x, Good x → ∀ m, TreeSBtw (A x) (U m x) (B x))
    (hB : ∀ x, Good x → ∀ m, TreeSBtw (A x) (V m x) (B x))
    (hUray : ∀ x, Good x → ∀ m, Ray x (U m x))
    (hVray : ∀ x, Good x → ∀ m, Ray x (V m x))
    (hUprefix : ∀ x, Good x → ∀ m, AgreeUpTo (U m x) (A x) m)
    (hVprefix : ∀ x, Good x → ∀ m, AgreeUpTo (V m x) (B x) m)
    (hUcofinal : ∀ x, Good x → ∀ g, Ray x g → TreeSBtw (A x) g (B x) →
      Tendsto (fun m => U m x) atTop (𝓝 (A x)) →
        ∀ᶠ m in atTop, TreeSBtw (A x) (U m x) g)
    (hVcofinal : ∀ x, Good x → ∀ g, Ray x g → TreeSBtw (A x) g (B x) →
      Tendsto (fun m => V m x) atTop (𝓝 (B x)) →
        ∀ᶠ m in atTop, TreeSBtw g (V m x) (B x)) :
    ∀ x, Good x → ∀ n,
      TreeSBtw (A x) (selectedGapLeft A U (n + 1) x) (selectedGapLeft A U n x) ∧
      TreeSBtw (A x) (selectedGapLeft A U n x) (selectedGapRight A B U V n x) ∧
      TreeSBtw (A x) (selectedGapRight A B U V n x)
        (selectedGapRight A B U V (n + 1) x) ∧
      TreeSBtw (A x) (selectedGapRight A B U V (n + 1) x) (B x) ∧
      AgreeUpTo (selectedGapLeft A U n x) (A x) n ∧
      AgreeUpTo (selectedGapRight A B U V n x) (B x) n  := by
  classical
  intro x hx n
  let H := selectedGapLeft A U
  let R := selectedGapRight A B U V
  let qL (j : ℕ) : X → ℕ → Prop := fun x' m => j + 1 ≤ m ∧
    TreeSBtw (A x') (U m x') (H j x')
  let qR0 : X → ℕ → Prop := fun x' m =>
    TreeSBtw (H 0 x') (V m x') (B x')
  let qR (j : ℕ) : X → ℕ → Prop := fun x' m => j + 1 ≤ m ∧
    TreeSBtw (R j x') (V m x') (B x')
  have hULimit : Tendsto (fun m => U m x) atTop (𝓝 (A x)) := by
    rw [tendsto_pi_nhds]
    intro k
    have hev : ∀ᶠ m : ℕ in atTop, U m x k = A x k :=
      eventually_atTop.2 ⟨k, fun m hm => hUprefix x hx m k hm⟩
    exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
  have hVLimit : Tendsto (fun m => V m x) atTop (𝓝 (B x)) := by
    rw [tendsto_pi_nhds]
    intro k
    have hev : ∀ᶠ m : ℕ in atTop, V m x k = B x k :=
      eventually_atTop.2 ⟨k, fun m hm => hVprefix x hx m k hm⟩
    exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
  have hHint : ∀ j, TreeSBtw (A x) (H j x) (B x) := by
    intro j
    induction j with
    | zero => exact hA x hx 0
    | succ j => exact hA x hx (firstNat (qL j) x)
  have hRinterior : ∀ j, TreeSBtw (A x) (R j x) (B x) := by
    intro j
    cases j with
    | zero => exact hB x hx (firstNat qR0 x)
    | succ j => exact hB x hx (firstNat (qR j) x)
  have hHray : ∀ j, Ray x (H j x) := by
    intro j
    cases j with
    | zero => exact hUray x hx 0
    | succ j => exact hUray x hx (firstNat (qL j) x)
  have hRray : ∀ j, Ray x (R j x) := by
    intro j
    cases j with
    | zero => exact hVray x hx (firstNat qR0 x)
    | succ j => exact hVray x hx (firstNat (qR j) x)
  have hLeftSearch : ∀ j, ∃ m, qL j x m := by
    intro j
    have hevent := hUcofinal x hx (H j x) (hHray j) (hHint j) hULimit
    have hbound : ∀ᶠ m in atTop, j + 1 ≤ m :=
      eventually_atTop.2 ⟨j + 1, fun m hm => hm⟩
    obtain ⟨m, hm⟩ := (hevent.and hbound).exists
    exact ⟨m, hm.2, hm.1⟩
  have hRightSearch : ∀ j, ∃ m, qR j x m := by
    intro j
    have hevent := hVcofinal x hx (R j x) (hRray j) (hRinterior j) hVLimit
    have hbound : ∀ᶠ m in atTop, j + 1 ≤ m :=
      eventually_atTop.2 ⟨j + 1, fun m hm => hm⟩
    obtain ⟨m, hm⟩ := (hevent.and hbound).exists
    exact ⟨m, hm.2, hm.1⟩
  have hRzeroRel : TreeSBtw (H 0 x) (R 0 x) (B x) := by
    have hex : ∃ m, qR0 x m :=
      (hVcofinal x hx (H 0 x) (hHray 0) (hHint 0) hVLimit).exists
    have hs := firstNat_spec qR0 x hex
    change TreeSBtw (H 0 x) (V (firstNat qR0 x) x) (B x) at hs
    exact hs
  have hCentral : ∀ j, TreeSBtw (A x) (H j x) (R j x) := by
    intro j
    induction j with
    | zero => exact treeSBtw_tail_trans (hHint 0) hRzeroRel
    | succ j ih =>
        have hL := firstNat_spec (qL j) x (hLeftSearch j)
        have hleft : TreeSBtw (A x) (H (j + 1) x) (H j x) := by
          change TreeSBtw (A x) (U (firstNat (qL j) x) x) (H j x)
          exact hL.2
        have hAnewOld : TreeSBtw (A x) (H (j + 1) x) (R j x) :=
          treeSBtw_between_left ih hleft
        have hR := firstNat_spec (qR j) x (hRightSearch j)
        have hright : TreeSBtw (R j x) (R (j + 1) x) (B x) := by
          change TreeSBtw (R j x) (V (firstNat (qR j) x) x) (B x)
          exact hR.2
        have hAoldNew : TreeSBtw (A x) (R j x) (R (j + 1) x) :=
          treeSBtw_tail_trans (hRinterior j) hright
        exact treeSBtw_between_left hAoldNew hAnewOld
  have hLeftRel : TreeSBtw (A x) (H (n + 1) x) (H n x) := by
    have hs := firstNat_spec (qL n) x (hLeftSearch n)
    change TreeSBtw (A x) (U (firstNat (qL n) x) x) (H n x)
    exact hs.2
  have hRightRel : TreeSBtw (R n x) (R (n + 1) x) (B x) := by
    have hs := firstNat_spec (qR n) x (hRightSearch n)
    change TreeSBtw (R n x) (V (firstNat (qR n) x) x) (B x)
    exact hs.2
  have hPrefixLeft : AgreeUpTo (H n x) (A x) n := by
    cases n with
    | zero => exact hUprefix x hx 0
    | succ j =>
        have hs := (firstNat_spec (qL j) x (hLeftSearch j)).1
        change AgreeUpTo (U (firstNat (qL j) x) x) (A x) (j + 1)
        intro i hi
        exact hUprefix x hx (firstNat (qL j) x) i (hi.trans hs)
  have hPrefixRight : AgreeUpTo (R n x) (B x) n := by
    cases n with
    | zero =>
        have hex : ∃ m, qR0 x m :=
          (hVcofinal x hx (H 0 x) (hHray 0) (hHint 0) hVLimit).exists
        have hs := firstNat_spec qR0 x hex
        change AgreeUpTo (V (firstNat qR0 x) x) (B x) 0
        intro i hi
        exact hVprefix x hx (firstNat qR0 x) i (hi.trans (Nat.zero_le _))
    | succ j =>
        have hs := (firstNat_spec (qR j) x (hRightSearch j)).1
        change AgreeUpTo (V (firstNat (qR j) x) x) (B x) (j + 1)
        intro i hi
        exact hVprefix x hx (firstNat (qR j) x) i (hi.trans hs)
  have hA_Rnext : TreeSBtw (A x) (R n x) (R (n + 1) x) :=
    treeSBtw_tail_trans (hRinterior n) hRightRel
  exact ⟨hLeftRel, hCentral n, hA_Rnext, hRinterior (n + 1),
    hPrefixLeft, hPrefixRight⟩

end AhlbergHoffman.A2.PartC.RootedGapAux
