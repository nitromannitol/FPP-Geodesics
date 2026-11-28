/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.TreeOrder
public import Mathlib.Topology.Compactness.Compact

/-!
# Compact sets of rooted rays have least planar codes
-/

@[expose] public section

open Set Topology

local instance : TopologicalSpace (Fin 4) := ⊥
local instance : DiscreteTopology (Fin 4) := ⟨rfl⟩

namespace AhlbergHoffman.A2.PartB

private theorem continuous_turnDigit :
    Continuous (fun g : ℕ → ℤ × ℤ => AhlbergHoffman.Planar.turnDigit g) := by
  apply continuous_pi
  intro i
  unfold AhlbergHoffman.Planar.turnDigit
  split_ifs with hi
  ·
    have hp : Continuous (fun g : ℕ → ℤ × ℤ => (g 1, g 0)) :=
      (continuous_apply 1).prodMk (continuous_apply 0)
    exact ((continuous_of_discreteTopology : Continuous (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      AhlbergHoffman.Planar.dirIndex (p.1 - p.2))).comp hp :)
  ·
    have hp : Continuous (fun g : ℕ → ℤ × ℤ => (g (i + 1), g i, g (i - 1))) :=
      (continuous_apply (i + 1)).prodMk ((continuous_apply i).prodMk (continuous_apply (i - 1)))
    exact ((continuous_of_discreteTopology : Continuous
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) =>
        AhlbergHoffman.Planar.dirIndex (p.1 - p.2.1) -
          AhlbergHoffman.Planar.dirIndex (p.2.2 - p.2.1) - 1)).comp hp :)

/-- Strict lexicographic upper intervals have open preimages in the path topology. -/
theorem isOpen_rayCode_lt_fixed (h : ℕ → ℤ × ℤ) :
    IsOpen {g : ℕ → ℤ × ℤ | AhlbergHoffman.Planar.rayCode h <
      AhlbergHoffman.Planar.rayCode g} := by
  have hdecomp : {g : ℕ → ℤ × ℤ | AhlbergHoffman.Planar.rayCode h <
      AhlbergHoffman.Planar.rayCode g} =
      ⋃ i : ℕ, {g | (∀ j < i, AhlbergHoffman.Planar.turnDigit h j =
        AhlbergHoffman.Planar.turnDigit g j) ∧
        AhlbergHoffman.Planar.turnDigit h i < AhlbergHoffman.Planar.turnDigit g i} := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, AhlbergHoffman.Planar.rayCode_lt_iff]
  rw [hdecomp]
  apply isOpen_iUnion
  intro i
  let c := AhlbergHoffman.Planar.turnDigit h
  let W : Set (ℕ → Fin 4) := Set.pi (↑(Finset.range (i + 1))) fun j =>
    if j = i then {d | c i < d} else {c j}
  have hW : IsOpen W := by
    apply isOpen_set_pi (Set.toFinite _)
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  have hpre : {g : ℕ → ℤ × ℤ | (∀ j < i, c j = AhlbergHoffman.Planar.turnDigit g j) ∧
      c i < AhlbergHoffman.Planar.turnDigit g i} =
      (fun g => AhlbergHoffman.Planar.turnDigit g) ⁻¹' W := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, W, Set.mem_pi]
    constructor
    · rintro ⟨hp, hlt⟩ j hj
      by_cases hji : j = i
      · subst j
        simp [hlt]
      · have hjle : j ≤ i := by simpa using hj
        have hji' : j < i := by omega
        simp [hji, hp j hji']
    · intro hw
      refine ⟨?_, ?_⟩
      · intro j hji
        have hj : j ∈ (Finset.range (i + 1) : Set ℕ) := by simp; omega
        have := hw j hj
        have hEq : AhlbergHoffman.Planar.turnDigit g j = c j := by
          simpa [show j ≠ i by omega] using this
        exact hEq.symm
      · have hi : i ∈ (Finset.range (i + 1) : Set ℕ) := by simp
        have := hw i hi
        simpa using this
  rw [hpre]
  exact hW.preimage continuous_turnDigit

/-- Strict lexicographic lower intervals have open preimages in the path topology. -/
theorem isOpen_rayCode_gt_fixed (h : ℕ → ℤ × ℤ) :
    IsOpen {g : ℕ → ℤ × ℤ | AhlbergHoffman.Planar.rayCode g <
      AhlbergHoffman.Planar.rayCode h} := by
  have hdecomp : {g : ℕ → ℤ × ℤ | AhlbergHoffman.Planar.rayCode g <
      AhlbergHoffman.Planar.rayCode h} =
      ⋃ i : ℕ, {g | (∀ j < i, AhlbergHoffman.Planar.turnDigit g j =
        AhlbergHoffman.Planar.turnDigit h j) ∧
        AhlbergHoffman.Planar.turnDigit g i < AhlbergHoffman.Planar.turnDigit h i} := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, AhlbergHoffman.Planar.rayCode_lt_iff]
  rw [hdecomp]
  apply isOpen_iUnion
  intro i
  let c := AhlbergHoffman.Planar.turnDigit h
  let W : Set (ℕ → Fin 4) := Set.pi (↑(Finset.range (i + 1))) fun j =>
    if j = i then {d | d < c i} else {c j}
  have hW : IsOpen W := by
    apply isOpen_set_pi (Set.toFinite _)
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  have hpre : {g : ℕ → ℤ × ℤ | (∀ j < i, AhlbergHoffman.Planar.turnDigit g j = c j) ∧
      AhlbergHoffman.Planar.turnDigit g i < c i} =
      (fun g => AhlbergHoffman.Planar.turnDigit g) ⁻¹' W := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, W, Set.mem_pi]
    constructor
    · rintro ⟨hp, hlt⟩ j hj
      by_cases hji : j = i
      · subst j
        simp [hlt]
      · have hjle : j ≤ i := by simpa using hj
        have hji' : j < i := by omega
        simp [hji, hp j hji']
    · intro hw
      refine ⟨?_, ?_⟩
      · intro j hji
        have hj : j ∈ (Finset.range (i + 1) : Set ℕ) := by simp; omega
        have := hw j hj
        have hEq : AhlbergHoffman.Planar.turnDigit g j = c j := by
          simpa [show j ≠ i by omega] using this
        exact hEq
      · have hi : i ∈ (Finset.range (i + 1) : Set ℕ) := by simp
        have := hw i hi
        simpa using this
  rw [hpre]
  exact hW.preimage continuous_turnDigit

private theorem isClosed_rayCode_le_fixed (h : ℕ → ℤ × ℤ) :
    IsClosed {g : ℕ → ℤ × ℤ | AhlbergHoffman.Planar.rayCode g ≤
      AhlbergHoffman.Planar.rayCode h} := by
  rw [← isOpen_compl_iff]
  have heq : {g : ℕ → ℤ × ℤ | ¬ AhlbergHoffman.Planar.rayCode g ≤
      AhlbergHoffman.Planar.rayCode h} =
      {g | AhlbergHoffman.Planar.rayCode h < AhlbergHoffman.Planar.rayCode g} := by
    ext g
    exact not_le
  change IsOpen {g | ¬ AhlbergHoffman.Planar.rayCode g ≤ AhlbergHoffman.Planar.rayCode h}
  rw [heq]
  exact isOpen_rayCode_lt_fixed h

/-- Every nonempty compact set of rooted paths has a least ray in planar lexicographic order. -/
theorem exists_least_rayCode {s : Set (ℕ → ℤ × ℤ)} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ g ∈ s, ∀ h ∈ s, AhlbergHoffman.Planar.rayCode g ≤ AhlbergHoffman.Planar.rayCode h := by
  classical
  let T : s → Set (ℕ → ℤ × ℤ) := fun h =>
    {g | AhlbergHoffman.Planar.rayCode g ≤ AhlbergHoffman.Planar.rayCode h.1}
  have hT : ∀ h : s, IsClosed (T h) := fun h => isClosed_rayCode_le_fixed h.1
  have hfinite : ∀ u : Finset s, (s ∩ ⋂ i ∈ u, T i).Nonempty := by
    intro u
    by_cases hu : u.Nonempty
    ·
      let S : Finset (Lex (ℕ → Fin 4)) := u.image fun h : s => AhlbergHoffman.Planar.rayCode h.1
      have hS : S.Nonempty := Finset.image_nonempty.mpr hu
      let c := S.min' hS
      have hc : c ∈ S := Finset.min'_mem S hS
      obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp hc
      refine ⟨j.1, j.2, ?_⟩
      simp only [mem_iInter]
      intro k hk
      have hkc : c ≤ AhlbergHoffman.Planar.rayCode k.1 :=
        Finset.min'_le S _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      change AhlbergHoffman.Planar.rayCode j.1 ≤ AhlbergHoffman.Planar.rayCode k.1
      rw [hjc]
      exact hkc
    ·
      obtain ⟨g, hg⟩ := hne
      refine ⟨g, hg, ?_⟩
      simp only [mem_iInter]
      intro k hk
      exact (hu ⟨k, hk⟩).elim
  obtain ⟨g, hg, hgle⟩ := hs.inter_iInter_nonempty T hT hfinite
  refine ⟨g, hg, ?_⟩
  intro h hh
  exact Set.mem_iInter.mp hgle ⟨h, hh⟩

end AhlbergHoffman.A2.PartB
