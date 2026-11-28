/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionClassBorel

/-!
# Measurable greedy prefixes of the fusion classes

The least-coded extendible next vertex, the greedy prefix lists of the lexicographically least
member of a fusion class, and their measurability.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

open Classical in
/-- The vertex of least code satisfying `P` (a default if none does). -/
noncomputable def fcMin (P : ℤ × ℤ → Prop) : ℤ × ℤ :=
  if h : ∃ y, P y then
    Classical.choose (Nat.find_spec (p := fun n => ∃ y, P y ∧ Encodable.encode y = n)
      (let ⟨y, hy⟩ := h; ⟨_, y, hy, rfl⟩))
  else (0, 0)

theorem fcMin_spec {P : ℤ × ℤ → Prop} (h : ∃ y, P y) :
    P (fcMin P) ∧ ∀ y, P y → Encodable.encode (fcMin P) ≤ Encodable.encode y := by
  classical
  have H : ∃ n, ∃ y, P y ∧ Encodable.encode y = n := let ⟨y, hy⟩ := h; ⟨_, y, hy, rfl⟩
  have hf : fcMin P = Classical.choose (Nat.find_spec H) := by
    simp only [fcMin, h, dite_true]
  have hs := Classical.choose_spec (Nat.find_spec H)
  rw [hf]
  refine ⟨hs.1, fun y hy => ?_⟩
  rw [hs.2]
  exact Nat.find_min' H ⟨y, hy, rfl⟩

theorem fcMin_eq_iff (P : ℤ × ℤ → Prop) (y : ℤ × ℤ) :
    fcMin P = y ↔ (P y ∧ ∀ y', Encodable.encode y' < Encodable.encode y → ¬ P y') ∨
      ((¬ ∃ y, P y) ∧ y = (0, 0)) := by
  classical
  by_cases h : ∃ y, P y
  · obtain ⟨hP, hmin⟩ := fcMin_spec h
    constructor
    · rintro rfl
      exact Or.inl ⟨hP, fun y' hy' hy'P => absurd (hmin y' hy'P) (by omega)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · by_contra hne
        have hne' : Encodable.encode (fcMin P) ≠ Encodable.encode y :=
          fun e => hne (Encodable.encode_injective e)
        have := hmin y h1
        exact h2 _ (by omega) hP
      · exact absurd h h1
  · have : fcMin P = (0, 0) := by simp [fcMin, h]
    rw [this]
    constructor
    · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd ⟨y, h1⟩ h
      · exact h2.symm

/-- The least-coded vertex `y` such that the class with prefix `L ++ [y]` is nonempty. -/
noncomputable def fcLeast (ω : Config) (v : ℤ × ℤ) (C : List Connector) (L : List (ℤ × ℤ)) :
    ℤ × ℤ :=
  fcMin fun y => (fusionClass ω v (L ++ [y]) C).Nonempty

/-- The greedy prefix after `n` steps. -/
noncomputable def fcStage (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    ℕ → Config → List (ℤ × ℤ)
  | 0, _ => Q
  | n + 1, ω => fcStage v Q C n ω ++ [fcLeast ω v C (fcStage v Q C n ω)]

theorem measurableSet_fcLeast_eq (v : ℤ × ℤ) (C : List Connector) (L : List (ℤ × ℤ))
    (y : ℤ × ℤ) : MeasurableSet {ω : Config | fcLeast ω v C L = y} := by
  have : {ω : Config | fcLeast ω v C L = y} =
      ({ω : Config | (fusionClass ω v (L ++ [y]) C).Nonempty} ∩
        ⋂ y' : ℤ × ℤ, ⋂ (_ : Encodable.encode y' < Encodable.encode y),
          {ω : Config | (fusionClass ω v (L ++ [y']) C).Nonempty}ᶜ) ∪
      ((⋃ y' : ℤ × ℤ, {ω : Config | (fusionClass ω v (L ++ [y']) C).Nonempty})ᶜ ∩
        {_ω : Config | y = (0, 0)}) := by
    ext ω
    simp only [fcLeast, fcMin_eq_iff, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_iUnion, not_exists]
  rw [this]
  exact ((measurableSet_fusionClass_nonempty_proof v _ C).inter
    (MeasurableSet.iInter fun y' => MeasurableSet.iInter fun _ =>
      (measurableSet_fusionClass_nonempty_proof v _ C).compl)).union
    ((MeasurableSet.iUnion fun y' => measurableSet_fusionClass_nonempty_proof v _ C).compl.inter
      (MeasurableSet.const _))

theorem measurableSet_fcStage_eq (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    ∀ (n : ℕ) (L : List (ℤ × ℤ)), MeasurableSet {ω : Config | fcStage v Q C n ω = L} := by
  intro n
  induction n with
  | zero => intro L; exact (MeasurableSet.const (Q = L) :)
  | succ n ih =>
    intro L
    have : {ω : Config | fcStage v Q C (n + 1) ω = L} =
        ⋃ (L' : List (ℤ × ℤ)), ⋃ (y : ℤ × ℤ), ⋃ (_ : L' ++ [y] = L),
          ({ω : Config | fcStage v Q C n ω = L'} ∩ {ω : Config | fcLeast ω v C L' = y}) := by
      ext ω
      simp only [fcStage, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        exact ⟨_, _, h, rfl, rfl⟩
      · rintro ⟨L', y, hL, h1, h2⟩
        subst hL h1 h2
        rfl
    rw [this]
    exact MeasurableSet.iUnion fun L' => MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      (ih L').inter (measurableSet_fcLeast_eq v C L' y)

end AhlbergHoffman.A2.PartD
