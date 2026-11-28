/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartC.Barrier.EndIntervals
public import AhlbergHoffman.A2.Core.Wedge

/-!
# Continuum many rays at another root from a quaternary tree

Source line 1214 (end of the cross-root transfer). For a nested quaternary family of cylinders
along a root `v`, all-root families `H σ`, and the closedness of rooted intervals at a second root
`u`, the rays at `u` have at least the cardinality of the continuum: for each binary sequence take a
prefix limit `g β` of `H (w β n) u`, which is separated from the limit of any other sequence by
the middle branches `1`, `2` of the tree.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- The word of length `n` with letters `0` (false) and `3` (true) read off `β`. -/
private def treeWord (β : ℕ → Bool) (n : ℕ) : List (Fin 4) :=
  (List.range n).map fun i => if β i then 3 else 0

private theorem treeWord_succ (β : ℕ → Bool) (n : ℕ) :
    treeWord β (n + 1) = treeWord β n ++ [if β n then 3 else 0] := by
  simp [treeWord, List.range_succ]

private theorem treeWord_ext (β : ℕ → Bool) (m k : ℕ) :
    ∃ ρ, treeWord β (m + 1 + k) = treeWord β m ++ [if β m then 3 else 0] ++ ρ := by
  induction k with
  | zero => exact ⟨[], by simp [treeWord_succ]⟩
  | succ k ih =>
    obtain ⟨ρ, hρ⟩ := ih
    refine ⟨ρ ++ [if β (m + 1 + k) then 3 else 0], ?_⟩
    rw [← Nat.add_assoc, treeWord_succ, hρ]
    simp

private theorem treeWord_congr {β β' : ℕ → Bool} {m : ℕ} (h : ∀ i < m, β i = β' i) :
    treeWord β m = treeWord β' m := by
  unfold treeWord
  refine List.map_congr_left fun i hi => ?_
  rw [h i (List.mem_range.1 hi)]

private theorem tree_prefix_mono {T : List (Fin 4) → List (ℤ × ℤ)}
    (hT : ∀ σ j, T σ <+: T (σ ++ [j])) (σ ρ : List (Fin 4)) : T σ <+: T (σ ++ ρ) := by
  induction ρ generalizing σ with
  | nil => simp
  | cons a ρ ih =>
    have := (hT σ a).trans (ih (σ ++ [a]))
    simpa using this

private theorem tree_cyl_mono {ω : Config} {v : ℤ × ℤ} {P P' : List (ℤ × ℤ)} (h : P <+: P')
    {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω v P') : g ∈ cyl ω v P :=
  ⟨hg.1, fun i hi => (hg.2 i (lt_of_lt_of_le hi h.length_le)).trans (h.getElem hi).symm⟩

private theorem tree_endsCCW_congr_right {a r b b' : ℕ → ℤ × ℤ} (h : Coalesce b b') :
    EndsCCW a r b ↔ EndsCCW a r b' := by
  constructor
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mp ho.rotate.rotate).rotate
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mpr ho.rotate.rotate).rotate

private theorem tree_endsCCW_congr_mid {a r r' b : ℕ → ℤ × ℤ} (h : Coalesce r r') :
    EndsCCW a r b ↔ EndsCCW a r' b := by
  constructor
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mp ho.rotate).rotate.rotate
  · intro ho
    exact ((PartA.endsCCW_congr_coalesce_aux h).mpr ho.rotate).rotate.rotate

/-- A cluster point of a sequence in a compact set belongs to every closed set containing a tail. -/
private theorem tree_exists_cluster {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} (hs : IsCompact s) (x : ℕ → X) (hx : ∀ n, x n ∈ s) :
    ∃ a ∈ s, ∀ S : Set X, IsClosed S → (∀ᶠ n in atTop, x n ∈ S) → a ∈ S := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hs.tendsto_subseq hx
  refine ⟨a, ha, fun S hS hev => ?_⟩
  exact hS.mem_of_tendsto hlim (hφ.tendsto_atTop.eventually hev)

private theorem tree_separate {ω : Config} (hω : IsMetricConfig ω) {u : ℤ × ℤ}
    {Eu g h1 h2 : ℕ → ℤ × ℤ} (hEu : Eu ∈ rays ω u) (hg : g ∈ rays ω u)
    (hh1 : h1 ∈ rays ω u) (hh2 : h2 ∈ rays ω u) (h12 : EndsCCW Eu h1 h2)
    (hA : EndsLE Eu g h1) (hB : EndsLE Eu h2 g) : False := by
  obtain ⟨-, hne1, -⟩ := h12.distinct
  rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB
  · have e1 := eq_of_coalesce_of_mem_rays hω hg hh1 hA
    have e2 := eq_of_coalesce_of_mem_rays hω hh2 hg hB
    exact hne1 (e1.symm.trans e2.symm)
  · have e2 := eq_of_coalesce_of_mem_rays hω hh2 hEu hB
    exact h12.left_ne_right e2.symm
  · have e1 := eq_of_coalesce_of_mem_rays hω hg hh1 hA
    rw [e1] at hB
    exact h12.not_swap hB
  · have e1 := eq_of_coalesce_of_mem_rays hω hg hEu hA
    have e2 := eq_of_coalesce_of_mem_rays hω hh2 hg hB
    exact h12.left_ne_right (e2.trans e1).symm
  · have e2 := eq_of_coalesce_of_mem_rays hω hh2 hEu hB
    exact h12.left_ne_right e2.symm
  · have e1 := eq_of_coalesce_of_mem_rays hω hg hEu hA
    rw [e1] at hB
    exact hB.left_ne_right rfl
  · have e2 := eq_of_coalesce_of_mem_rays hω hh2 hg hB
    rw [e2] at h12
    exact hA.not_swap h12
  · have e2 := eq_of_coalesce_of_mem_rays hω hh2 hEu hB
    exact h12.left_ne_right e2.symm
  · exact h12.not_swap (PartC.Barrier.endsCCW_trans_left hω hEu hh2 hg hh1 hB hA)

theorem continuum_le_card_rays_of_tree_of_closed {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {E : ℕ → ℤ × ℤ} {T : List (Fin 4) → List (ℤ × ℤ)}
    (hT : ∀ σ j, T σ <+: T (σ ++ [j]))
    (hord : ∀ σ (i j : Fin 4), i < j → ∀ g ∈ cyl ω v (T (σ ++ [i])),
      ∀ g' ∈ cyl ω v (T (σ ++ [j])), EndsCCW E g g')
    {H : List (Fin 4) → ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ σ, IsAllRootFamily ω (H σ))
    (hHv : ∀ σ, H σ v ∈ cyl ω v (T σ)) {u : ℤ × ℤ} {Eu Lu Uu : ℕ → ℤ × ℤ}
    (hEu : Eu ∈ rays ω u) (hLu : Lu ∈ rays ω u) (hUu : Uu ∈ rays ω u) (hEEu : Coalesce Eu E)
    (hEuLU : EndsCCW Eu Lu Uu) (hHu : ∀ σ, EndsCCW Lu (H σ u) Uu)
    (hclosed : ∀ g₁ g₂ : ℕ → ℤ × ℤ, g₁ ∈ rays ω u → g₂ ∈ rays ω u → EndsLE Eu g₁ g₂ →
      g₁ ≠ Eu → IsClosed {g | g ∈ rays ω u ∧ EndsLE Eu g₁ g ∧ EndsLE Eu g g₂}) :
    Cardinal.continuum ≤ Cardinal.mk (rays ω u) := by
  have hLeft : ∀ σ, EndsCCW Eu Lu (H σ u) := fun σ =>
    PartC.Barrier.endsCCW_initial_of_chain hω hEu hLu ((hH σ).1 u) hUu hEuLU (hHu σ)
  have hRight : ∀ σ, EndsCCW Eu (H σ u) Uu := fun σ =>
    PartC.Barrier.endsCCW_trans_right hω hEu hLu ((hH σ).1 u) hUu hEuLU (hHu σ)
  -- transfer of the order from `v` to `u`
  have tr : ∀ σ τ : List (Fin 4), EndsCCW E (H σ v) (H τ v) → EndsCCW Eu (H σ u) (H τ u) := by
    intro σ τ h
    have h1 : EndsCCW Eu (H σ v) (H τ v) := (PartA.endsCCW_congr_coalesce_aux hEEu).mpr h
    have h2 : EndsCCW Eu (H σ u) (H τ v) :=
      (tree_endsCCW_congr_mid ((hH σ).2 u v)).mpr h1
    exact (tree_endsCCW_congr_right ((hH τ).2 v u)).mp h2
  have hord_u : ∀ σ (i j : Fin 4) (σ₁ σ₂ : List (Fin 4)), i < j →
      H σ₁ v ∈ cyl ω v (T (σ ++ [i])) → H σ₂ v ∈ cyl ω v (T (σ ++ [j])) →
      EndsCCW Eu (H σ₁ u) (H σ₂ u) := fun σ i j σ₁ σ₂ hij h1 h2 =>
    tr σ₁ σ₂ (hord σ i j hij _ h1 _ h2)
  have hLne : Lu ≠ Eu := hEuLU.distinct.1.symm
  -- prefix limits
  have hcl : ∀ β : ℕ → Bool, ∃ g ∈ rays ω u, ∀ S : Set (ℕ → ℤ × ℤ), IsClosed S →
      (∀ᶠ n in atTop, H (treeWord β n) u ∈ S) → g ∈ S := fun β =>
    tree_exists_cluster (PartA.isCompact_rays ω u) _ fun n => (hH _).1 u
  choose g hgmem hgcl using hcl
  have sep : ∀ β β' : ℕ → Bool, ∀ m, (∀ i < m, β i = β' i) → β m = false → β' m = true →
      g β ≠ g β' := by
    intro β β' m hlt hβ hβ' heq
    set σ := treeWord β m with hσ
    have hσ' : treeWord β' m = σ := (treeWord_congr fun i hi => (hlt i hi).symm)
    have hmem1 : ∀ n ≥ m + 1, H (treeWord β n) v ∈ cyl ω v (T (σ ++ [0])) := by
      intro n hn
      obtain ⟨ρ, hρ⟩ := treeWord_ext β m (n - (m + 1))
      rw [show m + 1 + (n - (m + 1)) = n by omega, hβ] at hρ
      have hρ' : treeWord β n = σ ++ [0] ++ ρ := by rw [hρ]; simp [hσ]
      refine tree_cyl_mono ?_ (hHv (treeWord β n))
      rw [hρ']
      exact tree_prefix_mono hT (σ ++ [0]) ρ
    have hmem2 : ∀ n ≥ m + 1, H (treeWord β' n) v ∈ cyl ω v (T (σ ++ [3])) := by
      intro n hn
      obtain ⟨ρ, hρ⟩ := treeWord_ext β' m (n - (m + 1))
      rw [show m + 1 + (n - (m + 1)) = n by omega, hβ', hσ'] at hρ
      have hρ' : treeWord β' n = σ ++ [3] ++ ρ := by rw [hρ]; simp
      refine tree_cyl_mono ?_ (hHv (treeWord β' n))
      rw [hρ']
      exact tree_prefix_mono hT (σ ++ [3]) ρ
    have hv1 := hHv (σ ++ [1])
    have hv2 := hHv (σ ++ [2])
    have h12 : EndsCCW Eu (H (σ ++ [1]) u) (H (σ ++ [2]) u) :=
      hord_u σ 1 2 _ _ (by decide) hv1 hv2
    have hne1 : H (σ ++ [1]) u ≠ Eu := (hRight _).distinct.1.symm
    have hne2 : H (σ ++ [2]) u ≠ Eu := (hRight _).distinct.1.symm
    have c1 := hclosed Lu (H (σ ++ [1]) u) hLu ((hH _).1 u) (Or.inr (Or.inr (hLeft _))) hLne
    have c2 := hclosed (H (σ ++ [2]) u) Uu ((hH _).1 u) hUu (Or.inr (Or.inr (hRight _))) hne2
    have m1 := hgcl β _ c1 (by
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      exact ⟨(hH _).1 u, Or.inr (Or.inr (hLeft _)),
        Or.inr (Or.inr (hord_u σ 0 1 _ _ (by decide) (hmem1 n hn) hv1))⟩)
    have m2 := hgcl β' _ c2 (by
      filter_upwards [eventually_ge_atTop (m + 1)] with n hn
      exact ⟨(hH _).1 u, Or.inr (Or.inr (hord_u σ 2 3 _ _ (by decide) hv2 (hmem2 n hn))),
        Or.inr (Or.inr (hRight _))⟩)
    rw [heq] at m1
    exact tree_separate hω hEu m2.1 ((hH _).1 u) ((hH _).1 u) h12 m1.2.2 m2.2.1
  have hinj : Function.Injective fun β : ℕ → Bool => (⟨g β, hgmem β⟩ : rays ω u) := by
    intro β β' h
    have h' : g β = g β' := congrArg Subtype.val h
    by_contra hne
    have hex : ∃ m, β m ≠ β' m := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    classical
    let m := Nat.find hex
    have hlt : ∀ i < m, β i = β' i := fun i hi => by
      have := Nat.find_min hex hi
      push Not at this
      exact this
    have hm : β m ≠ β' m := Nat.find_spec hex
    cases hb : β m <;> cases hb' : β' m
    · exact hm (hb.trans hb'.symm)
    · exact sep β β' m hlt hb hb' h'
    · exact sep β' β m (fun i hi => (hlt i hi).symm) hb' hb h'.symm
    · exact hm (hb.trans hb'.symm)
  have := Cardinal.mk_le_of_injective hinj
  simpa using this

end AhlbergHoffman.A2.PartD
