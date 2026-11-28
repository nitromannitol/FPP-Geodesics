/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Select.Choice
public import AhlbergHoffman.Infra.RayGlue

/-! # Measurable selection from a closed family of lattice paths

For a configuration-dependent set `S ω` of paths from `v`, closed under prefix limits, whose finite
prefix events are measurable, the greedy choice of the first extendible neighbour is a measurable
selector of an element of `S ω` whenever `S ω` is nonempty.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartD

/-- The finite prefix `s[0, n]` extends to an element of `S ω`. -/
def DefmapExt (S : Config → Set (ℕ → ℤ × ℤ)) (n : ℕ) (s : ℕ → ℤ × ℤ) (ω : Config) : Prop :=
  ∃ g ∈ S ω, ∀ i ≤ n, g i = s i

theorem defmapExt_measurableSet_comp (S : Config → Set (ℕ → ℤ × ℤ))
    (hmeas : ∀ n (q : Fin (n + 1) → ℤ × ℤ),
      MeasurableSet {ω : Config | ∃ g ∈ S ω, ∀ i : Fin (n + 1), g i = q i})
    (n : ℕ) {t : Config → ℕ → ℤ × ℤ} (ht : Measurable t) :
    MeasurableSet {ω : Config | DefmapExt S n (t ω) ω} := by
  let u : Config → Fin (n + 1) → ℤ × ℤ := fun ω i => t ω i.val
  have hu : Measurable u := by
    apply measurable_pi_iff.2
    intro i
    exact (measurable_pi_apply i.val).comp ht
  have heq : {ω : Config | DefmapExt S n (t ω) ω} =
      ⋃ q : Fin (n + 1) → ℤ × ℤ,
        {ω : Config | u ω = q} ∩ {ω : Config | ∃ g ∈ S ω, ∀ i : Fin (n + 1), g i = q i} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, DefmapExt]
    constructor
    · rintro ⟨g, hg, h⟩
      exact ⟨u ω, rfl, g, hg, fun i => h i.val (by omega)⟩
    · rintro ⟨q, hq, g, hg, h⟩
      subst q
      exact ⟨g, hg, fun i hi => h ⟨i, by omega⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => (hu (measurableSet_singleton q)).inter (hmeas n q)

open AhlbergHoffman.A2.PartB.Transfer in
/-- The greedy stages. -/
noncomputable def defmapStage (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ) :
    ℕ → Config → ℕ → ℤ × ℤ
  | 0, _ => fun _ => v
  | r + 1, ω =>
    Function.update (defmapStage S v r ω) (r + 1)
      (defmapStage S v r ω r + unitVec (chooseCode false fun d =>
        DefmapExt S (r + 1) (Function.update (defmapStage S v r ω) (r + 1)
          (defmapStage S v r ω r + unitVec d)) ω))

/-- The selected path. -/
noncomputable def defmapSelect (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ) (ω : Config) :
    ℕ → ℤ × ℤ := fun k => defmapStage S v k ω k

theorem defmapStage_measurable (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ)
    (hmeas : ∀ n (q : Fin (n + 1) → ℤ × ℤ),
      MeasurableSet {ω : Config | ∃ g ∈ S ω, ∀ i : Fin (n + 1), g i = q i}) :
    ∀ r, Measurable (defmapStage S v r) := by
  intro r
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    have hd : Measurable (fun ω => PartB.Transfer.chooseCode false fun d =>
        DefmapExt S (r + 1) (Function.update (defmapStage S v r ω) (r + 1)
          (defmapStage S v r ω r + unitVec d)) ω) := by
      apply PartB.Transfer.measurable_chooseCode
      intro d
      apply defmapExt_measurableSet_comp S hmeas
      apply measurable_pi_iff.2
      intro i
      by_cases hi : i = r + 1
      · subst hi
        simp only [Function.update_self]
        have := (measurable_pi_apply r).comp ih
        fun_prop
      · simp only [Function.update_of_ne hi]
        exact (measurable_pi_apply i).comp ih
    apply measurable_pi_iff.2
    intro i
    by_cases hi : i = r + 1
    · subst hi
      simp only [defmapStage, Function.update_self]
      have h1 : Measurable (fun ω => defmapStage S v r ω r) := (measurable_pi_apply r).comp ih
      have h2 : Measurable (fun ω => unitVec (PartB.Transfer.chooseCode false fun d =>
          DefmapExt S (r + 1) (Function.update (defmapStage S v r ω) (r + 1)
            (defmapStage S v r ω r + unitVec d)) ω)) :=
        (Measurable.of_discrete (f := unitVec)).comp hd
      fun_prop
    · simp only [defmapStage, Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp ih

theorem defmapStage_stable (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ) (ω : Config) (r : ℕ)
    {i : ℕ} (hi : i ≤ r) : defmapStage S v (r + 1) ω i = defmapStage S v r ω i := by
  simp only [defmapStage]
  exact Function.update_of_ne (by omega) _ _

theorem defmapStage_stable' (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ) (ω : Config) {i n : ℕ}
    (hi : i ≤ n) : defmapStage S v n ω i = defmapStage S v i ω i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [defmapStage_stable S v ω n hn, ih]

theorem defmapStage_ext (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ) (ω : Config)
    (hS0 : ∀ g ∈ S ω, g 0 = v ∧ ∀ k, ∃ d : Fin 4, g (k + 1) = g k + unitVec d)
    (hne : ∃ g, g ∈ S ω) : ∀ r, DefmapExt S r (defmapStage S v r ω) ω := by
  classical
  intro r
  induction r with
  | zero =>
    obtain ⟨g, hg⟩ := hne
    exact ⟨g, hg, fun i hi => by
      have : i = 0 := by omega
      subst this
      exact (hS0 g hg).1⟩
  | succ r ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    obtain ⟨d, hd⟩ := (hS0 g hg).2 r
    have hchild : DefmapExt S (r + 1) (Function.update (defmapStage S v r ω) (r + 1)
        (defmapStage S v r ω r + unitVec d)) ω := by
      refine ⟨g, hg, fun i hi => ?_⟩
      by_cases h : i = r + 1
      · subst h
        rw [Function.update_self, hd, hgs r le_rfl]
      · rw [Function.update_of_ne h]
        exact hgs i (by omega)
    exact PartB.Transfer.chooseCode_mem false
      (fun d => DefmapExt S (r + 1) (Function.update (defmapStage S v r ω) (r + 1)
        (defmapStage S v r ω r + unitVec d)) ω) ⟨d, hchild⟩

/-- A measurable selector of a closed family of lattice paths. -/
theorem exists_measurable_selection_of_closed (S : Config → Set (ℕ → ℤ × ℤ)) (v : ℤ × ℤ)
    (hS0 : ∀ ω, ∀ g ∈ S ω, g 0 = v ∧ ∀ k, ∃ d : Fin 4, g (k + 1) = g k + unitVec d)
    (hclosed : ∀ ω w, (∀ n, DefmapExt S n w ω) → w ∈ S ω)
    (hmeas : ∀ n (q : Fin (n + 1) → ℤ × ℤ),
      MeasurableSet {ω : Config | ∃ g ∈ S ω, ∀ i : Fin (n + 1), g i = q i}) :
    ∃ w : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => w ω k) ∧
      ∀ ω, (∃ g, g ∈ S ω) → w ω ∈ S ω := by
  refine ⟨defmapSelect S v, fun k => ?_, fun ω hne => ?_⟩
  · exact (measurable_pi_apply k).comp (defmapStage_measurable S v hmeas k)
  · apply hclosed
    intro n
    obtain ⟨g, hg, hgs⟩ := defmapStage_ext S v ω (hS0 ω) hne n
    exact ⟨g, hg, fun i hi => by
      rw [hgs i hi]
      exact defmapStage_stable' S v ω hi⟩

end AhlbergHoffman.A2.PartD
