/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.EndMin
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Linear codes for a rooted circular order cut at a reference ray
-/

@[expose] public section

open Set Topology

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- The planar ray code with its linear cut moved to the code of `E`. -/
noncomputable def cutRayCode (E g : ℕ → ℤ × ℤ) : Bool ×ₗ Lex (ℕ → Fin 4) := by
  classical
  exact toLex (if AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g
    then false else true, AhlbergHoffman.Planar.rayCode g)

/-- The cut code orders a pair exactly as the counterclockwise order starting at the cut ray. -/
theorem cutRayCode_lt_iff_cyclic {E a b : ℕ → ℤ × ℤ}
    (hEa : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode a)
    (hEb : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode b) :
    cutRayCode E a < cutRayCode E b ↔
      (AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode a ∧
        AhlbergHoffman.Planar.rayCode a < AhlbergHoffman.Planar.rayCode b) ∨
      (AhlbergHoffman.Planar.rayCode a < AhlbergHoffman.Planar.rayCode b ∧
        AhlbergHoffman.Planar.rayCode b < AhlbergHoffman.Planar.rayCode E) ∨
      (AhlbergHoffman.Planar.rayCode b < AhlbergHoffman.Planar.rayCode E ∧
        AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode a) := by
  by_cases hea : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode a
  · by_cases heb : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode b
    · have heq : cutRayCode E a < cutRayCode E b ↔
        AhlbergHoffman.Planar.rayCode a < AhlbergHoffman.Planar.rayCode b := by
        simp [cutRayCode, hea, heb, Prod.Lex.toLex_lt_toLex]
      rw [heq]
      constructor
      · intro hab
        exact Or.inl ⟨hea, hab⟩
      · rintro (⟨_, hab⟩ | ⟨hab, hbe⟩ | ⟨hbe, _⟩)
        · exact hab
        · exact hab
        · exact (not_lt_of_ge (le_of_lt hbe) heb).elim
    · have hbe : AhlbergHoffman.Planar.rayCode b < AhlbergHoffman.Planar.rayCode E :=
        lt_of_le_of_ne (le_of_not_gt heb) (Ne.symm hEb)
      have : cutRayCode E a < cutRayCode E b := by
        simp [cutRayCode, hea, heb, Prod.Lex.toLex_lt_toLex, Bool.false_lt_true]
      constructor
      · intro _
        exact Or.inr (Or.inr ⟨hbe, hea⟩)
      · intro _
        exact this
  · have hae : AhlbergHoffman.Planar.rayCode a < AhlbergHoffman.Planar.rayCode E :=
      lt_of_le_of_ne (le_of_not_gt hea) (Ne.symm hEa)
    by_cases heb : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode b
    · have : ¬ cutRayCode E a < cutRayCode E b := by
        simp [cutRayCode, hea, heb, Prod.Lex.toLex_lt_toLex]
      constructor
      · exact False.elim ∘ this
      · rintro (⟨he, _⟩ | ⟨hab, hbe⟩ | ⟨hbe, _⟩)
        · exact (not_lt_of_ge (le_of_lt hae) he).elim
        · exact (not_lt_of_ge (le_of_lt hbe) heb).elim
        · exact (not_lt_of_ge (le_of_lt hbe) heb).elim
    · have hbe : AhlbergHoffman.Planar.rayCode b < AhlbergHoffman.Planar.rayCode E :=
        lt_of_le_of_ne (le_of_not_gt heb) (Ne.symm hEb)
      have heq : cutRayCode E a < cutRayCode E b ↔
        AhlbergHoffman.Planar.rayCode a < AhlbergHoffman.Planar.rayCode b := by
        simp [cutRayCode, hea, heb, Prod.Lex.toLex_lt_toLex]
      rw [heq]
      constructor
      · intro hab
        exact Or.inr (Or.inl ⟨hab, hbe⟩)
      · rintro (⟨_, hab⟩ | ⟨hab, _⟩ | ⟨_, he'a⟩)
        · exact hab
        · exact hab
        · exact (not_lt_of_ge (le_of_lt hae) he'a).elim

/-- The cut code represents the rooted end order when the three codes are distinct. -/
theorem endsCCW_iff_cutRayCode_lt {ω : Config} {x : ℤ × ℤ}
    {E a b : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hEa : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode a)
    (hEb : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode b)
    (hAb : AhlbergHoffman.Planar.rayCode a ≠ AhlbergHoffman.Planar.rayCode b) :
    EndsCCW E a b ↔ cutRayCode E a < cutRayCode E b := by
  have hEane : E ≠ a := by
    intro he
    exact hEa (congrArg AhlbergHoffman.Planar.rayCode he)
  have hEbne : E ≠ b := by
    intro he
    exact hEb (congrArg AhlbergHoffman.Planar.rayCode he)
  have habne : a ≠ b := by
    intro he
    exact hAb (congrArg AhlbergHoffman.Planar.rayCode he)
  have htree := AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw
    hω hE ha hb hEane habne hEbne
  have hcyc : cutRayCode E a < cutRayCode E b ↔
      AhlbergHoffman.Planar.TreeSBtw E a b := by
    rw [cutRayCode_lt_iff_cyclic hEa hEb]
    rfl
  exact htree.trans hcyc.symm

/-- Strict order at a rooted cut is transitive. -/
theorem endsCCW_cut_trans {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    {E a b c : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (ha : a ∈ rays ω x)
    (hb : b ∈ rays ω x) (hc : c ∈ rays ω x)
    (hab : EndsCCW E a b) (hbc : EndsCCW E b c) : EndsCCW E a c := by
  have ⟨hEane, habne, hEbne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hab
  have ⟨hEbne', hbcne, hEcne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hbc
  have hacne : a ≠ c := by
    intro he
    subst c
    exact hab.not_swap hbc
  have hcodeEa : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode a := by
    intro he
    exact hEane (AhlbergHoffman.Planar.eq_of_rayCode_eq (g := E) (h := a)
      (Glue.isRay_planar hω.1 hE.2).adj (Glue.isRay_planar hω.1 ha.2).adj
      (hE.1.trans ha.1.symm) he)
  have hcodeEb : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode b := by
    intro he
    exact hEbne' (AhlbergHoffman.Planar.eq_of_rayCode_eq (g := E) (h := b)
      (Glue.isRay_planar hω.1 hE.2).adj (Glue.isRay_planar hω.1 hb.2).adj
      (hE.1.trans hb.1.symm) he)
  have hcodeEc : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode c := by
    intro he
    exact hEcne (AhlbergHoffman.Planar.eq_of_rayCode_eq (g := E) (h := c)
      (Glue.isRay_planar hω.1 hE.2).adj (Glue.isRay_planar hω.1 hc.2).adj
      (hE.1.trans hc.1.symm) he)
  have hcodeac : AhlbergHoffman.Planar.rayCode a ≠ AhlbergHoffman.Planar.rayCode c := by
    intro he
    exact hacne (AhlbergHoffman.Planar.eq_of_rayCode_eq (g := a) (h := c)
      (Glue.isRay_planar hω.1 ha.2).adj (Glue.isRay_planar hω.1 hc.2).adj
      (ha.1.trans hc.1.symm) he)
  have hcodeab : AhlbergHoffman.Planar.rayCode a ≠ AhlbergHoffman.Planar.rayCode b := by
    intro he
    exact habne (AhlbergHoffman.Planar.eq_of_rayCode_eq (g := a) (h := b)
      (Glue.isRay_planar hω.1 ha.2).adj (Glue.isRay_planar hω.1 hb.2).adj
      (ha.1.trans hb.1.symm) he)
  have hcodebc : AhlbergHoffman.Planar.rayCode b ≠ AhlbergHoffman.Planar.rayCode c := by
    intro he
    exact hbcne (AhlbergHoffman.Planar.eq_of_rayCode_eq (g := b) (h := c)
      (Glue.isRay_planar hω.1 hb.2).adj (Glue.isRay_planar hω.1 hc.2).adj
      (hb.1.trans hc.1.symm) he)
  have h₁ := (endsCCW_iff_cutRayCode_lt hω hE ha hb hcodeEa hcodeEb hcodeab).1 hab
  have h₂ := (endsCCW_iff_cutRayCode_lt hω hE hb hc hcodeEb hcodeEc hcodebc).1 hbc
  exact (endsCCW_iff_cutRayCode_lt hω hE ha hc hcodeEa hcodeEc hcodeac).2 (lt_trans h₁ h₂)

/-- A strict lower interval for the cut code is open away from the cut ray. -/
theorem isOpen_cutRayCode_lt_fixed (E h : ℕ → ℤ × ℤ)
    (hEh : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode h) :
    IsOpen {g | cutRayCode E g < cutRayCode E h} := by
  by_cases heh : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode h
  · have heq : {g | cutRayCode E g < cutRayCode E h} =
      {g | AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g ∧
        AhlbergHoffman.Planar.rayCode g < AhlbergHoffman.Planar.rayCode h} := by
      ext g
      by_cases heg : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g <;>
        simp [cutRayCode, heh, heg, Prod.Lex.toLex_lt_toLex]
    rw [heq]
    exact (isOpen_rayCode_lt_fixed E).inter (isOpen_rayCode_gt_fixed h)
  · have hhe : AhlbergHoffman.Planar.rayCode h < AhlbergHoffman.Planar.rayCode E :=
      lt_of_le_of_ne (le_of_not_gt heh) (Ne.symm hEh)
    have heq : {g | cutRayCode E g < cutRayCode E h} =
      {g | AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g} ∪
        {g | AhlbergHoffman.Planar.rayCode g < AhlbergHoffman.Planar.rayCode h} := by
      ext g
      by_cases heg : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g <;>
        simp [cutRayCode, heh, heg, Prod.Lex.toLex_lt_toLex, Bool.false_lt_true]
    rw [heq]
    exact (isOpen_rayCode_lt_fixed E).union (isOpen_rayCode_gt_fixed h)

/- Strict upper intervals are open when restricted to a closed ray set away from the cut. -/
theorem isOpen_cutRayCode_gt_fixed_in {E : ℕ → ℤ × ℤ} {R : Set (ℕ → ℤ × ℤ)}
    (hE : ∀ g ∈ R, AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode g)
    {h : ℕ → ℤ × ℤ} (hh : h ∈ R) :
    IsOpen {g : R | cutRayCode E h < cutRayCode E g.1} := by
  classical
  rw [isOpen_induced_iff]
  by_cases heh : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode h
  · let O : Set (ℕ → ℤ × ℤ) :=
      {g | AhlbergHoffman.Planar.rayCode g < AhlbergHoffman.Planar.rayCode E} ∪
      {g | AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g ∧
        AhlbergHoffman.Planar.rayCode h < AhlbergHoffman.Planar.rayCode g}
    have hO : IsOpen O := by
      exact (isOpen_rayCode_gt_fixed E).union
        ((isOpen_rayCode_lt_fixed E).inter (isOpen_rayCode_lt_fixed h))
    refine ⟨O, hO, ?_⟩
    ext g
    have hEg := hE g.1 g.2
    by_cases heg : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g.1
    · have hnot : ¬ AhlbergHoffman.Planar.rayCode g.1 < AhlbergHoffman.Planar.rayCode E :=
        not_lt_of_ge heg.le
      simp [O, cutRayCode, heh, heg, hnot, Prod.Lex.toLex_lt_toLex]
    · have hge : AhlbergHoffman.Planar.rayCode g.1 < AhlbergHoffman.Planar.rayCode E :=
        lt_of_le_of_ne (le_of_not_gt heg) (Ne.symm hEg)
      simp [O, cutRayCode, heh, heg, hge, Prod.Lex.toLex_lt_toLex]
  · have hhe : AhlbergHoffman.Planar.rayCode h < AhlbergHoffman.Planar.rayCode E := by
      have hne := hE h hh
      exact lt_of_le_of_ne (le_of_not_gt heh) (Ne.symm hne)
    let O : Set (ℕ → ℤ × ℤ) :=
      {g | AhlbergHoffman.Planar.rayCode h < AhlbergHoffman.Planar.rayCode g ∧
        AhlbergHoffman.Planar.rayCode g < AhlbergHoffman.Planar.rayCode E}
    have hO : IsOpen O :=
      (isOpen_rayCode_lt_fixed h).inter (isOpen_rayCode_gt_fixed E)
    refine ⟨O, hO, ?_⟩
    ext g
    have hEg := hE g.1 g.2
    by_cases heg : AhlbergHoffman.Planar.rayCode E < AhlbergHoffman.Planar.rayCode g.1
    · have hnot : ¬ AhlbergHoffman.Planar.rayCode g.1 < AhlbergHoffman.Planar.rayCode E :=
        not_lt_of_ge heg.le
      simp [O, cutRayCode, heh, heg, hnot, Prod.Lex.toLex_lt_toLex]
    · have hge : AhlbergHoffman.Planar.rayCode g.1 < AhlbergHoffman.Planar.rayCode E :=
        lt_of_le_of_ne (le_of_not_gt heg) (Ne.symm hEg)
      simp [O, cutRayCode, heh, heg, hge, Prod.Lex.toLex_lt_toLex]

/-- Equal cut codes have equal ordinary ray codes. -/
theorem cutRayCode_eq_iff {E g h : ℕ → ℤ × ℤ} :
    cutRayCode E g = cutRayCode E h ↔
      AhlbergHoffman.Planar.rayCode g = AhlbergHoffman.Planar.rayCode h := by
  constructor
  · intro he
    have hp := congrArg (fun z : Bool ×ₗ Lex (ℕ → Fin 4) => (ofLex z).2) he
    simpa [cutRayCode] using hp
  · intro he
    simp [cutRayCode, he]

/-- The closed interval of ray codes in the order cut at `E`. -/
def cutRayCodeIcc (E L U : ℕ → ℤ × ℤ) : Set (ℕ → ℤ × ℤ) :=
  {g | cutRayCode E L ≤ cutRayCode E g ∧ cutRayCode E g ≤ cutRayCode E U}

/-- A closed arc whose endpoints occur in order and which avoids the cut is closed in path space. -/
theorem isClosed_cutRayCodeIcc {E L U : ℕ → ℤ × ℤ}
    (hEL : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode L)
    (hEU : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode U)
    (hLU : cutRayCode E L < cutRayCode E U) : IsClosed (cutRayCodeIcc E L U) := by
  classical
  let ρ := AhlbergHoffman.Planar.rayCode
  by_cases heL : ρ E < ρ L
  · by_cases heU : ρ E < ρ U
    · have hLUraw : ρ L < ρ U := by
        simpa [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex] using hLU
      have hrepr : cutRayCodeIcc E L U = {g | ρ L ≤ ρ g ∧ ρ g ≤ ρ U} := by
        ext g
        by_cases heg : ρ E < ρ g
        · simp [cutRayCodeIcc, cutRayCode, ρ, heL, heU, heg,
            Prod.Lex.toLex_le_toLex, Bool.lt_iff]
        · have hge : ρ g ≤ ρ E := le_of_not_gt heg
          have hgl : ρ g < ρ L := lt_of_le_of_lt hge heL
          simp [cutRayCodeIcc, cutRayCode, ρ, heL, heU, heg,
            Prod.Lex.toLex_le_toLex, Bool.lt_iff]
          intro hLg
          exact False.elim ((not_le_of_gt hgl) hLg)
      rw [hrepr, ← isOpen_compl_iff]
      have hcompl : ({g | ρ L ≤ ρ g ∧ ρ g ≤ ρ U} : Set (ℕ → ℤ × ℤ))ᶜ =
          {g | ρ g < ρ L} ∪ {g | ρ U < ρ g} := by
        ext g
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_cases h₁ : ρ L ≤ ρ g
          · exact Or.inr (not_le.mp (fun h₂ => h ⟨h₁, h₂⟩))
          · exact Or.inl (not_le.mp h₁)
        · rintro (hgL | hUg)
          · intro hpair
            exact (not_le_of_gt hgL) hpair.1
          · intro hpair
            exact (not_le_of_gt hUg) hpair.2
      rw [hcompl]
      exact (isOpen_rayCode_gt_fixed L).union (isOpen_rayCode_lt_fixed U)
    · have hUE : ρ U < ρ E := lt_of_le_of_ne (le_of_not_gt heU) (Ne.symm hEU)
      have hrepr : cutRayCodeIcc E L U = {g | ρ L ≤ ρ g ∨ ρ g ≤ ρ U} := by
        ext g
        by_cases heg : ρ E < ρ g
        · have hnotU : ¬ ρ g ≤ ρ U := not_le_of_gt (lt_trans hUE heg)
          simp [cutRayCodeIcc, cutRayCode, ρ, heL, heU, heg, hnotU,
            Prod.Lex.toLex_le_toLex]
        · have hge : ρ g ≤ ρ E := le_of_not_gt heg
          have hnotL : ¬ ρ L ≤ ρ g := not_le_of_gt (lt_of_le_of_lt hge heL)
          simp [cutRayCodeIcc, cutRayCode, ρ, heL, heU, heg, hnotL,
            Prod.Lex.toLex_le_toLex]
      rw [hrepr, ← isOpen_compl_iff]
      have hcompl : ({g | ρ L ≤ ρ g ∨ ρ g ≤ ρ U} : Set (ℕ → ℤ × ℤ))ᶜ =
          {g | ρ U < ρ g ∧ ρ g < ρ L} := by
        ext g
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          have h₁ : ¬ ρ L ≤ ρ g := (not_or.mp h).1
          have h₂ : ¬ ρ g ≤ ρ U := (not_or.mp h).2
          exact ⟨not_le.mp h₂, not_le.mp h₁⟩
        · rintro ⟨hUg, hgL⟩
          exact not_or.mpr ⟨not_le_of_gt hgL, not_le_of_gt hUg⟩
      rw [hcompl]
      exact (isOpen_rayCode_lt_fixed U).inter (isOpen_rayCode_gt_fixed L)
  · have hLE : ρ L < ρ E := lt_of_le_of_ne (le_of_not_gt heL) (Ne.symm hEL)
    by_cases heU : ρ E < ρ U
    · have hfalse : ¬ cutRayCode E L < cutRayCode E U := by
        simp [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex]
      exact (hfalse hLU).elim
    · have hUE : ρ U < ρ E := lt_of_le_of_ne (le_of_not_gt heU) (Ne.symm hEU)
      have hLUraw : ρ L < ρ U := by
        simpa [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex] using hLU
      have hrepr : cutRayCodeIcc E L U = {g | ρ L ≤ ρ g ∧ ρ g ≤ ρ U} := by
        ext g
        by_cases heg : ρ E < ρ g
        · have hnotU : ¬ ρ g ≤ ρ U := not_le_of_gt (lt_trans hUE heg)
          simp [cutRayCodeIcc, cutRayCode, ρ, heL, heU, heg, hnotU,
            Prod.Lex.toLex_le_toLex]
        · have hge : ρ g ≤ ρ E := le_of_not_gt heg
          simp [cutRayCodeIcc, cutRayCode, ρ, heL, heU, heg,
            Prod.Lex.toLex_le_toLex]
      rw [hrepr, ← isOpen_compl_iff]
      have hcompl : ({g | ρ L ≤ ρ g ∧ ρ g ≤ ρ U} : Set (ℕ → ℤ × ℤ))ᶜ =
          {g | ρ g < ρ L} ∪ {g | ρ U < ρ g} := by
        ext g
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_cases h₁ : ρ L ≤ ρ g
          · have h₂ : ¬ ρ g ≤ ρ U := fun h₂ => h ⟨h₁, h₂⟩
            exact Or.inr (not_le.mp h₂)
          · exact Or.inl (not_le.mp h₁)
        · rintro (hgL | hUg)
          · intro hpair
            change ρ g < ρ L at hgL
            exact (not_le_of_gt hgL) hpair.1
          · intro hpair
            change ρ U < ρ g at hUg
            exact (not_le_of_gt hUg) hpair.2
      rw [hcompl]
      exact (isOpen_rayCode_gt_fixed L).union (isOpen_rayCode_lt_fixed U)

/-- A compact nonempty ray set has a least code when cut at `E`. -/
theorem exists_least_cutRayCode {E : ℕ → ℤ × ℤ} {s : Set (ℕ → ℤ × ℤ)}
    (hs : IsCompact s) (hne : s.Nonempty)
    (hE : ∀ g ∈ s, AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode g) :
    ∃ g ∈ s, ∀ h ∈ s, cutRayCode E g ≤ cutRayCode E h := by
  classical
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let T : s → Set s := fun h =>
    {g | cutRayCode E g ≤ cutRayCode E h.1}
  have hT : ∀ h : s, IsClosed (T h) := by
    intro h
    change IsClosed {g : s | cutRayCode E g.1 ≤ cutRayCode E h.1}
    rw [← isOpen_compl_iff]
    have heq : ({g : s | cutRayCode E g.1 ≤ cutRayCode E h.1}ᶜ) =
        {g : s | cutRayCode E h.1 < cutRayCode E g.1} := by
      ext g
      simp only [mem_compl_iff, Set.mem_ofPred_eq]
      exact not_le
    rw [heq]
    exact isOpen_cutRayCode_gt_fixed_in hE h.2
  have hfinite : ∀ u : Finset s, (Set.univ ∩ ⋂ i ∈ u, T i).Nonempty := by
    intro u
    by_cases hu : u.Nonempty
    · let S : Finset (Bool ×ₗ Lex (ℕ → Fin 4)) :=
        u.image fun h : s => cutRayCode E h.1
      have hS : S.Nonempty := Finset.image_nonempty.mpr hu
      let c := S.min' hS
      have hc : c ∈ S := Finset.min'_mem S hS
      obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp hc
      refine ⟨j, ?_⟩
      constructor
      · simp
      · simp only [mem_iInter]
        intro k hk
        have hkc : c ≤ cutRayCode E k.1 :=
          Finset.min'_le S _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
        change cutRayCode E j.1 ≤ cutRayCode E k.1
        rw [hjc]
        exact hkc
    · obtain ⟨g, hg⟩ := hne
      refine ⟨⟨g, hg⟩, ?_⟩
      constructor
      · simp
      · simp only [mem_iInter]
        intro k hk
        exact (hu ⟨k, hk⟩).elim
  obtain ⟨g, hg⟩ := isCompact_univ.inter_iInter_nonempty T hT hfinite
  refine ⟨g.1, g.2, ?_⟩
  intro h hh
  exact Set.mem_iInter.mp hg.2 ⟨h, hh⟩

/-- A compact rooted set cannot omit every finite-prefix neighborhood of its cut-order infimum. -/
theorem exists_mem_agreeUpTo_of_cutInfimum {ω : Config} {x : ℤ × ℤ}
    (hω : IsMetricConfig ω) (E : ℕ → ℤ × ℤ) (R S : Set (ℕ → ℤ × ℤ))
    (hRcompact : IsCompact R) (hRclosed : IsClosed R)
    (hSsubset : S ⊆ R) (hS : S.Nonempty)
    (hEnotR : ∀ g ∈ R, AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode g)
    {L : ℕ → ℤ × ℤ} (hL : L ∈ rays ω x)
    (hRray : ∀ g ∈ R, g ∈ rays ω x)
    (hEnotL : AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode L)
    (hLbound : ∀ g ∈ S, cutRayCode E L ≤ cutRayCode E g)
    (hGreatest : ∀ g ∈ R, (∀ v ∈ S, cutRayCode E g ≤ cutRayCode E v) →
      cutRayCode E g ≤ cutRayCode E L)
    (m : ℕ) : ∃ g ∈ S, AgreeUpTo g L m := by
  classical
  by_contra hExists
  have hNo : ∀ g ∈ S, ¬ AgreeUpTo g L m := by
    intro g hg hagree
    exact hExists ⟨g, hg, hagree⟩
  have hCeq : {g : ℕ → ℤ × ℤ | AgreeUpTo g L m} =
      Set.pi (↑(Finset.range (m + 1))) fun i => {L i} := by
    ext g
    constructor
    · intro h i hi
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp
        (Finset.mem_coe.mp hi))
      exact h i hi'
    · intro h i hi
      have hi' : i ∈ (↑(Finset.range (m + 1)) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      exact h i hi'
  have hCopen : IsOpen {g : ℕ → ℤ × ℤ | AgreeUpTo g L m} := by
    rw [hCeq]
    exact isOpen_set_pi (Finset.range (m + 1)).finite_toSet fun _ _ => isOpen_discrete _
  have hSoutside : S ⊆ {g | ¬ AgreeUpTo g L m} := fun g hg => hNo g hg
  have hclosureOutside : closure S ⊆ {g | ¬ AgreeUpTo g L m} :=
    closure_minimal hSoutside (isClosed_compl_iff.mpr hCopen)
  have hclosureSub : closure S ⊆ R := closure_minimal hSsubset hRclosed
  have hclosureCompact : IsCompact (closure S) :=
    hRcompact.of_isClosed_subset isClosed_closure hclosureSub
  have hclosureNonempty : (closure S).Nonempty := hS.mono subset_closure
  have hclosureE : ∀ g ∈ closure S,
      AhlbergHoffman.Planar.rayCode E ≠ AhlbergHoffman.Planar.rayCode g :=
    fun g hg => hEnotR g (hclosureSub hg)
  obtain ⟨g, hgClosure, hgle⟩ :=
    exists_least_cutRayCode hclosureCompact hclosureNonempty hclosureE
  have hgleS : ∀ v ∈ S, cutRayCode E g ≤ cutRayCode E v :=
    fun v hv => hgle v (subset_closure hv)
  have hLle : cutRayCode E L ≤ cutRayCode E g := by
    by_contra hnot
    have hlt : cutRayCode E g < cutRayCode E L := lt_of_not_ge hnot
    obtain ⟨v, ⟨hvOpen, hvS⟩⟩ :=
      (mem_closure_iff_nhds.mp hgClosure) _
        ((isOpen_cutRayCode_lt_fixed E L hEnotL).mem_nhds hlt)
    exact (not_lt_of_ge (hLbound v hvS)) hvOpen
  have hgleL := hGreatest g (hclosureSub hgClosure) hgleS
  have hcode : cutRayCode E g = cutRayCode E L := le_antisymm hgleL hLle
  have hcode' : AhlbergHoffman.Planar.rayCode g = AhlbergHoffman.Planar.rayCode L :=
    cutRayCode_eq_iff.mp hcode
  have hgr : g ∈ rays ω x := hRray g (hclosureSub hgClosure)
  have hEq : g = L := AhlbergHoffman.Planar.eq_of_rayCode_eq
    (Glue.isRay_planar hω.1 hgr.2).adj (Glue.isRay_planar hω.1 hL.2).adj
    (hgr.1.trans hL.1.symm) hcode'
  exact hclosureOutside hgClosure (hEq ▸ fun _ _ => rfl)

end AhlbergHoffman.A2.PartB.GapSetAux
