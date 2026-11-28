/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ExcA.Order
public import AhlbergHoffman.Bigeo.Part1.ExcA.Relation

/-!
# A countable measurable cover of branching labels

For each root and pair of distinct first vertices there are at most two labels. Rational
intervals isolate each of them. The corresponding Borel relations have unique projected
labels, so analytic projection and measurable versions give the required countable list.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open MeasureTheory Set

/-- Labels realized through both prescribed first vertices. -/
def branchLabels {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)
    (ω : Config) (w a b : ℤ × ℤ) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | ρ ∈ J.arc ∧ (∃ g ∈ rays ω w, g 1 = a ∧ BusemannLinearTo ω g ρ) ∧
    (∃ h ∈ rays ω w, h 1 = b ∧ BusemannLinearTo ω h ρ)}

theorem exists_branch_isolating_interval {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (J : Chart μ D₀) (ω : Config) (w a b : ℤ × ℤ)
    (hbound : ∀ ρ₁ ρ₂ ρ₃ : Plane →L[ℝ] ℝ,
      (∀ ρ ∈ ({ρ₁, ρ₂, ρ₃} : Set (Plane →L[ℝ] ℝ)), ρ ∈ branchLabels J ω w a b) →
      J.r ρ₁ < J.r ρ₂ → J.r ρ₂ < J.r ρ₃ → False)
    {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ branchLabels J ω w a b) :
    ∃ l u : ℚ, (∃ z, (ω, ρ, z) ∈ branchRelation J w a b l u) ∧
      ∀ ρ', (∃ z, (ω, ρ', z) ∈ branchRelation J w a b l u) → ρ' = ρ := by
  let S := J.r '' branchLabels J ω w a b
  have hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False := by
    rintro _ ⟨ρ₁, h₁, rfl⟩ _ ⟨ρ₂, h₂, rfl⟩ _ ⟨ρ₃, h₃, rfl⟩ h12 h23
    apply hbound ρ₁ ρ₂ ρ₃ _ h12 h23
    intro ρ h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    exacts [h₁, h₂, h₃]
  obtain ⟨l, u, hl, hu, huniq⟩ := exists_rat_interval_unique hS ⟨ρ, hρ, rfl⟩
  obtain ⟨harc, ⟨g, hg, hga, hgl⟩, ⟨h, hh, hhb, hhl⟩⟩ := hρ
  refine ⟨l, u, ⟨(g, h), harc, hl, hu, hg, hh, hga, hhb, hgl, hhl⟩, ?_⟩
  rintro ρ' ⟨⟨g', h'⟩, harc', hl', hu', hg', hh', hga', hhb', hgl', hhl'⟩
  have hmem : ρ' ∈ branchLabels J ω w a b :=
    ⟨harc', ⟨g', hg', hga', hgl'⟩, ⟨h', hh', hhb', hhl'⟩⟩
  exact injOn_r_upperDual μ J.F harc'.1 harc.1 (huniq _ ⟨ρ', hmem, rfl⟩ hl' hu')

abbrev BranchIndex := ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × ℚ × ℚ

theorem exists_branching_cover (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∃ σ : ℕ → Config → Plane →L[ℝ] ℝ, (∀ m, Measurable (σ m)) ∧ (∀ m ω, σ m ω ∈ J.arc) ∧
      ∀ᵐ ω ∂P, ∀ ρ ∈ J.arc, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, ∃ h ∈ rays ω x, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ) → ρ ∈ Set.range fun m => σ m ω := by
  classical
  have hex := fun i : BranchIndex =>
    exists_branch_interval_map P J i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2
  choose F hFm hFa hFc using hex
  obtain ⟨e, he⟩ := exists_surjective_nat BranchIndex
  refine ⟨fun m => F (e m), fun m => hFm _, fun m ω => hFa _ ω, ?_⟩
  have hFall := (ae_all_iff.2 hFc)
  filter_upwards [ae_branching_bound P hP μ hμ D₀ J, hFall] with ω hb hf
  intro ρ hρ hbranch
  obtain ⟨x, g, hg, h, hh, hne, hgl, hhl⟩ := hbranch
  obtain ⟨j, hj, hnext⟩ := branching_suffix hg hh hne
  let w := g j
  let a := g (j + 1)
  let b := h (j + 1)
  have hg' : (fun n => g (j + n)) ∈ rays ω w := R418.Trap.mem_rays_suffix hg j
  have hh' : (fun n => h (j + n)) ∈ rays ω w := by
    rw [show w = h j from hj]
    exact R418.Trap.mem_rays_suffix hh j
  have hmem : ρ ∈ branchLabels J ω w a b :=
    ⟨hρ, ⟨_, hg', rfl, busemannLinearTo_suffix hgl j⟩,
      ⟨_, hh', rfl, busemannLinearTo_suffix hhl j⟩⟩
  obtain ⟨l, u, hex', huniq⟩ := exists_branch_isolating_interval J ω w a b (hb w a b hnext) hmem
  let i : BranchIndex := ((w, a, b), l, u)
  have hval : F i ω = ρ := hf i ρ hex' huniq
  obtain ⟨m, hm⟩ := he i
  exact ⟨m, by simpa only [hm] using hval⟩

end AhlbergHoffman.Bigeo.Part1
