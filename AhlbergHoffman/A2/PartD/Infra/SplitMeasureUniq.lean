/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Uniqueness of finite measures on `ℕ → α` from cylinder masses

A finite measure on `ℕ → α` (`α` countable with measurable singletons) is determined by its total
mass and its masses on the cylinders `{g | g 0 = a ∧ g (i+1) = l[i]}`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

section Uniq

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Basic cylinder: the first `n+1` coordinates are those of `h`. -/
def splitCyl (n : ℕ) (h : ℕ → α) : Set (ℕ → α) := {g | ∀ i ≤ n, g i = h i}

private theorem splitCyl_measurable (n : ℕ) (h : ℕ → α) : MeasurableSet (splitCyl n h) := by
  have : splitCyl n h = ⋂ i ∈ Finset.range (n + 1), {g : ℕ → α | g i = h i} := by
    ext g; simp [splitCyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const

private def splitCylFam : Set (Set (ℕ → α)) := {s | ∃ n h, s = splitCyl n h}

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem splitCylFam_isPiSystem : IsPiSystem (splitCylFam (α := α)) := by
  classical
  have key : ∀ (n n' : ℕ) (h h' : ℕ → α), n ≤ n' → (splitCyl n h ∩ splitCyl n' h').Nonempty →
      splitCyl n h ∩ splitCyl n' h' = splitCyl n' h' := by
    intro n n' h h' hn ⟨g, hg1, hg2⟩
    ext x
    refine ⟨fun hx => hx.2, fun hx => ⟨fun i hi => ?_, hx⟩⟩
    exact (hx i (hi.trans hn)).trans ((hg2 i (hi.trans hn)).symm.trans (hg1 i hi))
  intro s ⟨n, h, hs⟩ t ⟨n', h', ht⟩ hne
  subst hs ht
  rcases le_total n n' with hn | hn
  · exact ⟨n', h', (key n n' h h' hn hne).symm ▸ rfl⟩
  · rw [inter_comm] at hne ⊢
    exact ⟨n, h, (key n' n h' h hn hne).symm ▸ rfl⟩

private theorem splitCylFam_generate :
    (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom (splitCylFam (α := α)) := by
  classical
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro S _
    have hS : (fun g : ℕ → α => g i) ⁻¹' S =
        ⋃ (h' : Π j : Fin (i + 1), α) (_ : h' (Fin.last i) ∈ S),
          splitCyl i (fun j => if hj : j < i + 1 then h' ⟨j, hj⟩ else h' (Fin.last i)) := by
      ext g
      simp only [mem_preimage, mem_iUnion, splitCyl, Set.mem_ofPred_eq]
      constructor
      · intro hg
        refine ⟨fun j => g j, hg, fun j hj => ?_⟩
        simp [Nat.lt_succ_of_le hj]
      · rintro ⟨h', hh', hg⟩
        have := hg i le_rfl
        simp at this
        rw [this]; exact hh'
    show MeasurableSet[MeasurableSpace.generateFrom splitCylFam] _
    rw [hS]
    exact MeasurableSet.iUnion fun h' => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨i, _, rfl⟩
  · exact MeasurableSpace.generateFrom_le fun s ⟨n, h, hs⟩ => hs ▸ splitCyl_measurable n h

theorem measure_eq_of_cylinder_eq {m m' : Measure (ℕ → α)} [IsFiniteMeasure m]
    (huniv : m univ = m' univ)
    (hcyl : ∀ (a : α) (l : List α), m {g | g 0 = a ∧ ∀ i (hi : i < l.length), g (i + 1) = l[i]} =
      m' {g | g 0 = a ∧ ∀ i (hi : i < l.length), g (i + 1) = l[i]}) :
    m = m' := by
  refine ext_of_generate_finite splitCylFam splitCylFam_generate
    splitCylFam_isPiSystem ?_ huniv
  rintro s ⟨n, h, rfl⟩
  have key : splitCyl n h = {g : ℕ → α | g 0 = h 0 ∧ ∀ i (hi : i < ((List.range n).map fun j => h (j + 1)).length),
      g (i + 1) = ((List.range n).map fun j => h (j + 1))[i]} := by
    ext g
    simp [splitCyl]
    constructor
    · intro H; exact ⟨H 0 (Nat.zero_le _), fun i hi => H (i + 1) hi⟩
    · rintro ⟨h0, H⟩ i hi
      rcases i with _ | i
      · exact h0
      · exact H i (by omega)
  rw [key]; exact hcyl _ _

end Uniq

end AhlbergHoffman.A2.PartD
