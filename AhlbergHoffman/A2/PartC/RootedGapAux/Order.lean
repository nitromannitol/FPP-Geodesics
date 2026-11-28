/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RootedGapAux.CountableSelection
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import Mathlib.Logic.Encodable.Basic

/-! # Measurable rays in a strict interval of ends -/

@[expose] public section

open Set Topology

namespace AhlbergHoffman.A2.PartC.RootedGapAux

open AhlbergHoffman.Planar

abbrev RootedGapParameters := Config × ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ))

private theorem continuous_turnDigit (k : ℕ) :
    Continuous fun g : ℕ → ℤ × ℤ => turnDigit g k := by
  apply continuous_iff_continuousAt.mpr
  intro g
  let cylinder : Set (ℕ → ℤ × ℤ) := {g' | ∀ i ∈ Finset.range (k + 2), g' i = g i}
  have hcyl : cylinder ∈ 𝓝 g := by
    have heq : cylinder = ⋂ i ∈ Finset.range (k + 2),
        {g' : ℕ → ℤ × ℤ | g' i = g i} := by
      ext g'
      simp [cylinder]
    rw [heq, Filter.biInter_finset_mem]
    intro i hi
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({g i} : Set (ℤ × ℤ))).mem_nhds rfl)
  have heq : (fun g' => turnDigit g' k) =ᶠ[𝓝 g] fun _ => turnDigit g k := by
    filter_upwards [hcyl] with g' hg'
    apply turnDigit_congr
    · exact hg' k (Finset.mem_range.mpr (by omega))
    · exact hg' (k + 1) (Finset.mem_range.mpr (by omega))
    · exact hg' (k - 1) (Finset.mem_range.mpr (by omega))
  exact Filter.Tendsto.congr' heq.symm continuousAt_const

private theorem continuous_turnDigit_codedPath (k : ℕ) :
    Continuous fun c : ℕ → Fin 4 => turnDigit (codedPath c) k :=
  (continuous_turnDigit k).comp (continuous_pi_iff.mpr fun i => continuous_codedPath i)

private theorem measurable_fin_sub_one {X : Type*} [MeasurableSpace X]
    (f g : X → Fin 4) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x - g x - 1 := by
  have hp : Measurable fun x => (f x, g x) := hf.prodMk hg
  have hmap : Measurable (fun z : Fin 4 × Fin 4 => z.1 - z.2 - 1) :=
    Measurable.of_discrete
  exact hmap.comp hp

def turnLessCertificate (g h : ℕ → ℤ × ℤ) (k : ℕ) : Prop :=
  (∀ j < k, turnDigit g j = turnDigit h j) ∧ turnDigit g k < turnDigit h k

private theorem isClosed_turnLessCertificate {Y : Type*} [TopologicalSpace Y]
    (g h : Y → ℕ → ℤ × ℤ)
    (hg : ∀ k, Continuous fun y => turnDigit (g y) k)
    (hh : ∀ k, Continuous fun y => turnDigit (h y) k) (k : ℕ) :
    IsClosed {y : Y | turnLessCertificate (g y) (h y) k} := by
  change IsClosed {y : Y | (∀ j < k, turnDigit (g y) j = turnDigit (h y) j) ∧
    turnDigit (g y) k < turnDigit (h y) k}
  have heq (j : ℕ) : IsClosed {y : Y | turnDigit (g y) j = turnDigit (h y) j} :=
    isClosed_eq (hg j) (hh j)
  have hlt : IsClosed {y : Y | turnDigit (g y) k < turnDigit (h y) k} :=
    IsClosed.preimage ((hg k).prodMk (hh k))
      (isClosed_discrete {z : Fin 4 × Fin 4 | z.1 < z.2})
  rw [show {y : Y | (∀ j < k, turnDigit (g y) j = turnDigit (h y) j) ∧
      turnDigit (g y) k < turnDigit (h y) k} =
      (⋂ j : ℕ, {y : Y | j < k → turnDigit (g y) j = turnDigit (h y) j}) ∩
        {y : Y | turnDigit (g y) k < turnDigit (h y) k} by
    ext y
    simp]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro j
    by_cases hj : j < k
    · simpa [hj] using heq j
    · simp [hj]
  · exact hlt

def GapRayCertificate := Fin 3 × ℕ × ℕ deriving DecidableEq, Encodable

def certifiedTreeBetween (q : GapRayCertificate) (a g b : ℕ → ℤ × ℤ) : Prop :=
  match q.1 with
  | 0 => turnLessCertificate a g q.2.1 ∧ turnLessCertificate g b q.2.2
  | 1 => turnLessCertificate g b q.2.1 ∧ turnLessCertificate b a q.2.2
  | _ => turnLessCertificate b a q.2.1 ∧ turnLessCertificate a g q.2.2

private theorem isClosed_agreePrefix (m : ℕ) :
    IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      AgreeUpTo (codedPath p.2) p.1.2.1 m} := by
  change IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
    ∀ i ≤ m, codedPath p.2 i = p.1.2.1 i}
  rw [show {p : RootedGapParameters × (ℕ → Fin 4) |
      ∀ i ≤ m, codedPath p.2 i = p.1.2.1 i} =
      ⋂ i : ℕ, {p : RootedGapParameters × (ℕ → Fin 4) |
        i ≤ m → codedPath p.2 i = p.1.2.1 i} by
    ext p
    simp]
  apply isClosed_iInter
  intro i
  by_cases hi : i ≤ m
  · simpa [hi] using isClosed_eq
      ((continuous_codedPath i).comp continuous_snd)
      ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  · simp [hi]

private theorem isClosed_agreeRightPrefix (m : ℕ) :
    IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      AgreeUpTo (codedPath p.2) p.1.2.2 m} := by
  change IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
    ∀ i ≤ m, codedPath p.2 i = p.1.2.2 i}
  rw [show {p : RootedGapParameters × (ℕ → Fin 4) |
      ∀ i ≤ m, codedPath p.2 i = p.1.2.2 i} =
      ⋂ i : ℕ, {p : RootedGapParameters × (ℕ → Fin 4) |
        i ≤ m → codedPath p.2 i = p.1.2.2 i} by
    ext p
    simp]
  apply isClosed_iInter
  intro i
  by_cases hi : i ≤ m
  · simpa [hi] using isClosed_eq
      ((continuous_codedPath i).comp continuous_snd)
      ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  · simp [hi]

private theorem isClosed_certifiedTreeBetween (q : GapRayCertificate) :
    IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2} := by
  let a : RootedGapParameters × (ℕ → Fin 4) → ℕ → ℤ × ℤ := fun p => p.1.2.1
  let g : RootedGapParameters × (ℕ → Fin 4) → ℕ → ℤ × ℤ := fun p => codedPath p.2
  let b : RootedGapParameters × (ℕ → Fin 4) → ℕ → ℤ × ℤ := fun p => p.1.2.2
  have ha (k : ℕ) : Continuous fun p => turnDigit (a p) k := by
    exact (continuous_turnDigit k).comp
      (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hg (k : ℕ) : Continuous fun p => turnDigit (g p) k :=
    continuous_turnDigit_codedPath k |>.comp continuous_snd
  have hb (k : ℕ) : Continuous fun p => turnDigit (b p) k := by
    exact (continuous_turnDigit k).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))
  rcases q with ⟨branch, i, j⟩
  fin_cases branch
  · change IsClosed {p | turnLessCertificate (a p) (g p) i ∧
      turnLessCertificate (g p) (b p) j}
    exact (isClosed_turnLessCertificate a g ha hg i).inter
      (isClosed_turnLessCertificate g b hg hb j)
  · change IsClosed {p | turnLessCertificate (g p) (b p) i ∧
      turnLessCertificate (b p) (a p) j}
    exact (isClosed_turnLessCertificate g b hg hb i).inter
      (isClosed_turnLessCertificate b a hb ha j)
  · change IsClosed {p | turnLessCertificate (b p) (a p) i ∧
      turnLessCertificate (a p) (g p) j}
    exact (isClosed_turnLessCertificate b a hb ha i).inter
      (isClosed_turnLessCertificate a g ha hg j)

def rootedGapRayRelation (m n : ℕ) (x : RootedGapParameters) (c : ℕ → Fin 4) : Prop :=
  codedRayRelation (x.1, c) ∧
    AgreeUpTo (codedPath c) x.2.1 m ∧
      ∃ q : GapRayCertificate, (Encodable.decode n : Option GapRayCertificate) = some q ∧
        certifiedTreeBetween q x.2.1 (codedPath c) x.2.2

def rootedGapRightRayRelation (m n : ℕ) (x : RootedGapParameters) (c : ℕ → Fin 4) : Prop :=
  codedRayRelation (x.1, c) ∧
    AgreeUpTo (codedPath c) x.2.2 m ∧
      ∃ q : GapRayCertificate, (Encodable.decode n : Option GapRayCertificate) = some q ∧
        certifiedTreeBetween q x.2.1 (codedPath c) x.2.2

theorem isClosed_rootedGapRayRelation (m n : ℕ) :
    IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      rootedGapRayRelation m n p.1 p.2} := by
  have hray : IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      codedRayRelation (p.1.1, p.2)} := by
    have hcont : Continuous fun p : RootedGapParameters × (ℕ → Fin 4) => (p.1.1, p.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    exact isClosed_codedRayRelation.preimage hcont
  have hagree : IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      AgreeUpTo (codedPath p.2) p.1.2.1 m} := isClosed_agreePrefix m
  have hcert : IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      ∃ q : GapRayCertificate, (Encodable.decode n : Option GapRayCertificate) = some q ∧
        certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2} := by
    cases hdecode : (Encodable.decode n : Option GapRayCertificate) with
    | none =>
        simp
    | some q =>
        have hset : {p : RootedGapParameters × (ℕ → Fin 4) |
            ∃ q' : GapRayCertificate, (some q : Option GapRayCertificate) = some q' ∧
              certifiedTreeBetween q' p.1.2.1 (codedPath p.2) p.1.2.2} =
            {p : RootedGapParameters × (ℕ → Fin 4) |
              certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2} := by
          ext p
          simp
        change IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
          ∃ q' : GapRayCertificate, (some q : Option GapRayCertificate) = some q' ∧
            certifiedTreeBetween q' p.1.2.1 (codedPath p.2) p.1.2.2}
        rw [hset]
        exact isClosed_certifiedTreeBetween q
  change IsClosed ({p : RootedGapParameters × (ℕ → Fin 4) |
      codedRayRelation (p.1.1, p.2)} ∩
    ({p : RootedGapParameters × (ℕ → Fin 4) |
      AgreeUpTo (codedPath p.2) p.1.2.1 m} ∩
      {p : RootedGapParameters × (ℕ → Fin 4) |
        ∃ q : GapRayCertificate, (Encodable.decode n : Option GapRayCertificate) = some q ∧
        certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2}))
  exact hray.inter (hagree.inter hcert)

theorem isClosed_rootedGapRightRayRelation (m n : ℕ) :
    IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      rootedGapRightRayRelation m n p.1 p.2} := by
  have hray : IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      codedRayRelation (p.1.1, p.2)} := by
    have hcont : Continuous fun p : RootedGapParameters × (ℕ → Fin 4) => (p.1.1, p.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    exact isClosed_codedRayRelation.preimage hcont
  have hagree : IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      AgreeUpTo (codedPath p.2) p.1.2.2 m} := isClosed_agreeRightPrefix m
  have hcert : IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
      ∃ q : GapRayCertificate, (Encodable.decode n : Option GapRayCertificate) = some q ∧
        certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2} := by
    cases hdecode : (Encodable.decode n : Option GapRayCertificate) with
    | none =>
        simp
    | some q =>
        have hset : {p : RootedGapParameters × (ℕ → Fin 4) |
            ∃ q' : GapRayCertificate, (some q : Option GapRayCertificate) = some q' ∧
              certifiedTreeBetween q' p.1.2.1 (codedPath p.2) p.1.2.2} =
            {p : RootedGapParameters × (ℕ → Fin 4) |
              certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2} := by
          ext p
          simp
        change IsClosed {p : RootedGapParameters × (ℕ → Fin 4) |
          ∃ q' : GapRayCertificate, (some q : Option GapRayCertificate) = some q' ∧
            certifiedTreeBetween q' p.1.2.1 (codedPath p.2) p.1.2.2}
        rw [hset]
        exact isClosed_certifiedTreeBetween q
  change IsClosed ({p : RootedGapParameters × (ℕ → Fin 4) |
      codedRayRelation (p.1.1, p.2)} ∩
    ({p : RootedGapParameters × (ℕ → Fin 4) |
      AgreeUpTo (codedPath p.2) p.1.2.2 m} ∩
      {p : RootedGapParameters × (ℕ → Fin 4) |
        ∃ q : GapRayCertificate, (Encodable.decode n : Option GapRayCertificate) = some q ∧
        certifiedTreeBetween q p.1.2.1 (codedPath p.2) p.1.2.2}))
  exact hray.inter (hagree.inter hcert)

private theorem certifiedTreeBetween_iff_treeSBtw {a g b : ℕ → ℤ × ℤ} :
    (∃ q : GapRayCertificate, certifiedTreeBetween q a g b) ↔ TreeSBtw a g b := by
  constructor
  · rintro ⟨q, hq⟩
    rcases q with ⟨branch, i, j⟩
    fin_cases branch
    · change turnLessCertificate a g i ∧ turnLessCertificate g b j at hq
      change rayCode a < rayCode g ∧ rayCode g < rayCode b ∨
        rayCode g < rayCode b ∧ rayCode b < rayCode a ∨
        rayCode b < rayCode a ∧ rayCode a < rayCode g
      exact Or.inl ⟨(rayCode_lt_iff a g).2 ⟨i, hq.1⟩,
        (rayCode_lt_iff g b).2 ⟨j, hq.2⟩⟩
    · change turnLessCertificate g b i ∧ turnLessCertificate b a j at hq
      change rayCode a < rayCode g ∧ rayCode g < rayCode b ∨
        rayCode g < rayCode b ∧ rayCode b < rayCode a ∨
        rayCode b < rayCode a ∧ rayCode a < rayCode g
      exact Or.inr (Or.inl ⟨(rayCode_lt_iff g b).2 ⟨i, hq.1⟩,
        (rayCode_lt_iff b a).2 ⟨j, hq.2⟩⟩)
    · change turnLessCertificate b a i ∧ turnLessCertificate a g j at hq
      change rayCode a < rayCode g ∧ rayCode g < rayCode b ∨
        rayCode g < rayCode b ∧ rayCode b < rayCode a ∨
        rayCode b < rayCode a ∧ rayCode a < rayCode g
      exact Or.inr (Or.inr ⟨(rayCode_lt_iff b a).2 ⟨i, hq.1⟩,
        (rayCode_lt_iff a g).2 ⟨j, hq.2⟩⟩)
  · intro h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases (rayCode_lt_iff a g).1 h₁ with ⟨i, hi, hl⟩
      rcases (rayCode_lt_iff g b).1 h₂ with ⟨j, hj, hjl⟩
      refine ⟨(0, i, j), ?_⟩
      change turnLessCertificate a g i ∧ turnLessCertificate g b j
      exact ⟨⟨hi, hl⟩, ⟨hj, hjl⟩⟩
    · rcases (rayCode_lt_iff g b).1 h₁ with ⟨i, hi, hl⟩
      rcases (rayCode_lt_iff b a).1 h₂ with ⟨j, hj, hjl⟩
      refine ⟨(1, i, j), ?_⟩
      change turnLessCertificate g b i ∧ turnLessCertificate b a j
      exact ⟨⟨hi, hl⟩, ⟨hj, hjl⟩⟩
    · rcases (rayCode_lt_iff b a).1 h₁ with ⟨i, hi, hl⟩
      rcases (rayCode_lt_iff a g).1 h₂ with ⟨j, hj, hjl⟩
      refine ⟨(2, i, j), ?_⟩
      change turnLessCertificate b a i ∧ turnLessCertificate a g j
      exact ⟨⟨hi, hl⟩, ⟨hj, hjl⟩⟩

theorem treeSBtw_tail_trans {a x y b : ℕ → ℤ × ℤ}
    (h₁ : TreeSBtw a x b) (h₂ : TreeSBtw x y b) : TreeSBtw a x y := by
  rcases h₁ with ⟨hax, hxb⟩ | ⟨hxb, hba⟩ | ⟨hba, hax⟩
  · rcases h₂ with ⟨hxy, hyb⟩ | ⟨hyb, hbx⟩ | ⟨hbx, hxy⟩
    · exact Or.inl ⟨hax, hxy⟩
    · exact False.elim ((not_lt_of_ge hxb.le) hbx)
    · exact False.elim ((not_lt_of_ge hxb.le) hbx)
  · rcases h₂ with ⟨hxy, hyb⟩ | ⟨hyb, hbx⟩ | ⟨hbx, hxy⟩
    · exact Or.inr (Or.inl ⟨hxy, lt_trans hyb hba⟩)
    · exact False.elim ((not_lt_of_ge hxb.le) hbx)
    · exact False.elim ((not_lt_of_ge hxb.le) hbx)
  · rcases h₂ with ⟨hxy, hyb⟩ | ⟨hyb, hbx⟩ | ⟨hbx, hxy⟩
    · exact False.elim
        (lt_irrefl (rayCode b) (lt_trans hba (lt_trans hax (lt_trans hxy hyb))))
    · exact Or.inr (Or.inr ⟨lt_trans hyb hba, hax⟩)
    · exact Or.inl ⟨hax, hxy⟩

theorem treeSBtw_between_left {a x y b : ℕ → ℤ × ℤ}
    (h₁ : TreeSBtw a x b) (h₂ : TreeSBtw a y x) : TreeSBtw a y b := by
  rcases h₁ with ⟨hax, hxb⟩ | ⟨hxb, hba⟩ | ⟨hba, hax⟩
  · rcases h₂ with ⟨hay, hyx⟩ | ⟨hyx, hxa⟩ | ⟨hxa, hay⟩
    · exact Or.inl ⟨hay, lt_trans hyx hxb⟩
    · exact False.elim (lt_asymm hax hxa)
    · exact False.elim (lt_asymm hax hxa)
  · rcases h₂ with ⟨hay, hyx⟩ | ⟨hyx, hxa⟩ | ⟨hxa, hay⟩
    · exact Or.inr (Or.inl ⟨lt_trans hyx hxb, hba⟩)
    · exact Or.inr (Or.inl ⟨lt_trans hyx hxb, hba⟩)
    · exact Or.inr (Or.inr ⟨hba, hay⟩)
  · rcases h₂ with ⟨hay, hyx⟩ | ⟨hyx, hxa⟩ | ⟨hxa, hay⟩
    · exact Or.inr (Or.inr ⟨hba, hay⟩)
    · exact False.elim (lt_asymm hax hxa)
    · exact False.elim (lt_asymm hax hxa)

theorem treeSBtw_distinct {a b c : ℕ → ℤ × ℤ} (h : TreeSBtw a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  rcases h with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e
      subst b
      exact lt_irrefl _ hab
    · intro e
      subst c
      exact lt_irrefl _ hbc
    · intro e
      subst c
      exact lt_irrefl _ (lt_trans hab hbc)
  · refine ⟨?_, ?_, ?_⟩
    · intro e
      subst b
      exact lt_irrefl _ (lt_trans hbc hca)
    · intro e
      subst c
      exact lt_irrefl _ hbc
    · intro e
      subst c
      exact lt_irrefl _ hca
  · refine ⟨?_, ?_, ?_⟩
    · intro e
      subst b
      exact lt_irrefl _ hab
    · intro e
      subst c
      exact lt_irrefl _ (lt_trans hca hab)
    · intro e
      subst c
      exact lt_irrefl _ hca

theorem endsCCW_of_treeSBtw {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (ht : TreeSBtw a b c) : EndsCCW a b c := by
  have hne := treeSBtw_distinct ht
  exact (endsCCW_iff_treeSBtw hω ha hb hc hne.1 hne.2.1 hne.2.2).2 ht

private theorem measurable_turnDigit {X : Type*} [MeasurableSpace X]
    (g : X → ℕ → ℤ × ℤ) (hg : ∀ n, Measurable fun x => g x n) (k : ℕ) :
    Measurable fun x => turnDigit (g x) k := by
  have hdir (i j : ℕ) : Measurable fun x => dirIndex (g x i - g x j) :=
    (Measurable.of_discrete (f := dirIndex)).comp ((hg i).sub (hg j))
  by_cases hk : k = 0
  · subst k
    simpa [turnDigit] using hdir 1 0
  · have hsub := measurable_fin_sub_one
      (fun x => dirIndex (g x (k + 1) - g x k))
      (fun x => dirIndex (g x (k - 1) - g x k))
      (hdir (k + 1) k) (hdir (k - 1) k)
    have heq : (fun x => turnDigit (g x) k) =
        fun x => dirIndex (g x (k + 1) - g x k) -
          dirIndex (g x (k - 1) - g x k) - 1 := by
      funext x
      simp [turnDigit, hk]
    rw [heq]
    exact hsub

private theorem measurableSet_rayCodeLt {X : Type*} [MeasurableSpace X]
    (g h : X → ℕ → ℤ × ℤ)
    (hg : ∀ n, Measurable fun x => g x n) (hh : ∀ n, Measurable fun x => h x n) :
    MeasurableSet {x | rayCode (g x) < rayCode (h x)} := by
  rw [show {x | rayCode (g x) < rayCode (h x)} =
      ⋃ i : ℕ, {x | (∀ j < i, turnDigit (g x) j = turnDigit (h x) j) ∧
        turnDigit (g x) i < turnDigit (h x) i} by
    ext x
    simp [rayCode_lt_iff]]
  apply MeasurableSet.iUnion
  intro i
  have hdg (j : ℕ) := measurable_turnDigit g hg j
  have hdh (j : ℕ) := measurable_turnDigit h hh j
  have heq : MeasurableSet {x | ∀ j < i, turnDigit (g x) j = turnDigit (h x) j} := by
    rw [show {x | ∀ j < i, turnDigit (g x) j = turnDigit (h x) j} =
        ⋂ j : ℕ, {x | j < i → turnDigit (g x) j = turnDigit (h x) j} by
      ext x
      simp]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < i
    · simpa [hj] using measurableSet_eq_fun (hdg j) (hdh j)
    · simp [hj]
  have hlt : MeasurableSet {x | turnDigit (g x) i < turnDigit (h x) i} := by
    exact MeasurableSet.preimage
      (MeasurableSet.of_discrete (s := {z : Fin 4 × Fin 4 | z.1 < z.2}))
      ((hdg i).prodMk (hdh i))
  change MeasurableSet ({x | (∀ j < i,
      turnDigit (g x) j = turnDigit (h x) j)} ∩
      {x | turnDigit (g x) i < turnDigit (h x) i})
  exact heq.inter hlt

theorem measurableSet_treeSBtw {X : Type*} [MeasurableSpace X]
    (a g b : X → ℕ → ℤ × ℤ)
    (ha : ∀ n, Measurable fun x => a x n) (hg : ∀ n, Measurable fun x => g x n)
    (hb : ∀ n, Measurable fun x => b x n) :
    MeasurableSet {x | TreeSBtw (a x) (g x) (b x)} := by
  have h₁₂ := measurableSet_rayCodeLt a g ha hg
  have h₂₃ := measurableSet_rayCodeLt g b hg hb
  have h₃₁ := measurableSet_rayCodeLt b a hb ha
  simp only [TreeSBtw, Set.ofPred_or, Set.ofPred_and]
  exact (h₁₂.inter h₂₃).union ((h₂₃.inter h₃₁).union (h₃₁.inter h₁₂))

def firstNatPred {X : Type*} (q : X → ℕ → Prop) (x : X) (n : ℕ) : Prop :=
  q x n ∨ (n = 0 ∧ ¬ ∃ m, q x m)

theorem firstNatPred_exists {X : Type*} (q : X → ℕ → Prop) (x : X) :
    ∃ n, firstNatPred q x n := by
  by_cases h : ∃ n, q x n
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

noncomputable def firstNat {X : Type*} (q : X → ℕ → Prop) (x : X) : ℕ := by
  classical
  exact Nat.find (firstNatPred_exists q x)

theorem measurable_firstNat {X : Type*} [MeasurableSpace X] (q : X → ℕ → Prop)
    (hq : ∀ n, MeasurableSet {x | q x n}) : Measurable (firstNat q) := by
  classical
  have hpred : ∀ n, MeasurableSet {x | firstNatPred q x n} := by
    intro n
    by_cases hn : n = 0
    · subst n
      have hnone : MeasurableSet {x | ¬ ∃ m, q x m} := by
        rw [show {x | ¬ ∃ m, q x m} = (⋃ m, {x | q x m})ᶜ by ext; simp]
        exact (MeasurableSet.iUnion hq).compl
      have heq : {x | firstNatPred q x 0} = {x | q x 0} ∪ {x | ¬ ∃ m, q x m} := by
        ext x
        simp [firstNatPred]
      rw [heq]
      exact (hq 0).union hnone
    · simpa [firstNatPred, hn] using hq n
  unfold firstNat
  exact measurable_find (firstNatPred_exists q) hpred

theorem firstNat_spec {X : Type*} (q : X → ℕ → Prop) (x : X)
    (hx : ∃ n, q x n) : q x (firstNat q x) := by
  classical
  unfold firstNat
  have hs := Nat.find_spec (firstNatPred_exists q x)
  rcases hs with hs | ⟨_, hnone⟩
  · exact hs
  · exact False.elim (hnone hx)

def rayCodeOfPath (g : ℕ → ℤ × ℤ) : ℕ → Fin 4 :=
  fun k => dirIndex (g (k + 1) - g k)

theorem codedPath_rayCodeOfPath {g : ℕ → ℤ × ℤ}
    (hroot : g 0 = 0) (hadj : ∀ k, squareLattice.Adj (g k) (g (k + 1))) :
    codedPath (rayCodeOfPath g) = g := by
  funext k
  induction k with
  | zero => exact hroot.symm
  | succ k ih =>
      change codedPath (rayCodeOfPath g) k + Planar.unitVec (rayCodeOfPath g k) = g (k + 1)
      rw [ih]
      have hv := Planar.unitVec_dirIndex_sub (hadj k)
      calc
        g k + Planar.unitVec (Planar.dirIndex (g (k + 1) - g k)) =
          g k + (g (k + 1) - g k) := by rw [hv]
        _ = g (k + 1) := by abel

theorem exists_code_of_rooted_ray {ω : Config} (hω : IsMetricConfig ω)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω 0) :
    ∃ c, codedRayRelation (ω, c) ∧ codedPath c = g := by
  have hplan := Glue.isRay_planar hω.1 hg.2
  refine ⟨rayCodeOfPath g, (codedRayRelation_iff).2 ?_, codedPath_rayCodeOfPath hg.1 hplan.adj⟩
  rw [codedPath_rayCodeOfPath hg.1 hplan.adj]
  exact hg.2

theorem exists_measurable_rootedGapRayChoices (m : ℕ) :
    ∃ f : RootedGapParameters → ℕ → Fin 4,
      (∀ k, Measurable fun x => f x k) ∧
      ∀ x, (∃ c, codedRayRelation (x.1, c) ∧ AgreeUpTo (codedPath c) x.2.1 m ∧
        TreeSBtw x.2.1 (codedPath c) x.2.2) →
        IsRay x.1 (codedPath (f x)) ∧ AgreeUpTo (codedPath (f x)) x.2.1 m ∧
          TreeSBtw x.2.1 (codedPath (f x)) x.2.2 := by
  let : BorelSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) :=
    @Prod.borelSpace (ℕ → ℤ × ℤ) (ℕ → ℤ × ℤ) _ _ inferInstance _ _ inferInstance inferInstance
  let : BorelSpace RootedGapParameters :=
    @Prod.borelSpace Config ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) _ _ inferInstance _ _ inferInstance inferInstance
  let R : ℕ → RootedGapParameters → (ℕ → Fin 4) → Prop := rootedGapRayRelation m
  have hR : ∀ n, IsClosed {p : RootedGapParameters × (ℕ → Fin 4) | R n p.1 p.2} :=
    isClosed_rootedGapRayRelation m
  obtain ⟨N, f, hNm, hfm, hRmem⟩ := exists_measurable_countableClosedRayChoice R hR
  refine ⟨f, hfm, ?_⟩
  intro x hx
  obtain ⟨c, hcoded, hprefix, htree⟩ := hx
  obtain ⟨q, hq⟩ := (certifiedTreeBetween_iff_treeSBtw).2 htree
  have hinput : R (Encodable.encode q) x c := by
    refine ⟨hcoded, hprefix, q, ?_, hq⟩
    exact Encodable.encodek q
  have hchosen := hRmem x ⟨Encodable.encode q, c, hinput⟩
  change R (N x) x (f x) at hchosen
  rcases hchosen with ⟨hray, hprefix', q', hdecode, hcert⟩
  refine ⟨(codedRayRelation_iff).1 hray, hprefix', ?_⟩
  apply (certifiedTreeBetween_iff_treeSBtw).1
  exact ⟨q', hcert⟩

theorem exists_measurable_rootedGapRightRayChoices (m : ℕ) :
    ∃ f : RootedGapParameters → ℕ → Fin 4,
      (∀ k, Measurable fun x => f x k) ∧
      ∀ x, (∃ c, codedRayRelation (x.1, c) ∧ AgreeUpTo (codedPath c) x.2.2 m ∧
        TreeSBtw x.2.1 (codedPath c) x.2.2) →
        IsRay x.1 (codedPath (f x)) ∧ AgreeUpTo (codedPath (f x)) x.2.2 m ∧
          TreeSBtw x.2.1 (codedPath (f x)) x.2.2 := by
  let : BorelSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) :=
    @Prod.borelSpace (ℕ → ℤ × ℤ) (ℕ → ℤ × ℤ) _ _ inferInstance _ _ inferInstance inferInstance
  let : BorelSpace RootedGapParameters :=
    @Prod.borelSpace Config ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) _ _ inferInstance _ _ inferInstance inferInstance
  let R : ℕ → RootedGapParameters → (ℕ → Fin 4) → Prop := rootedGapRightRayRelation m
  have hR : ∀ n, IsClosed {p : RootedGapParameters × (ℕ → Fin 4) | R n p.1 p.2} :=
    isClosed_rootedGapRightRayRelation m
  obtain ⟨N, f, hNm, hfm, hRmem⟩ := exists_measurable_countableClosedRayChoice R hR
  refine ⟨f, hfm, ?_⟩
  intro x hx
  obtain ⟨c, hcoded, hprefix, htree⟩ := hx
  obtain ⟨q, hq⟩ := (certifiedTreeBetween_iff_treeSBtw).2 htree
  have hinput : R (Encodable.encode q) x c := by
    refine ⟨hcoded, hprefix, q, ?_, hq⟩
    exact Encodable.encodek q
  have hchosen := hRmem x ⟨Encodable.encode q, c, hinput⟩
  change R (N x) x (f x) at hchosen
  rcases hchosen with ⟨hray, hprefix', q', hdecode, hcert⟩
  refine ⟨(codedRayRelation_iff).1 hray, hprefix', ?_⟩
  apply (certifiedTreeBetween_iff_treeSBtw).1
  exact ⟨q', hcert⟩

end AhlbergHoffman.A2.PartC.RootedGapAux
