/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Basics
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-! # A competing fork with arbitrarily small future defect (X3 S7) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- X3 S7: bounded defect gives a noncanonical first step with uniformly small remaining defect. -/
theorem exists_fork_of_bddAbove_defect {ω : Config} (hω : IsMetricConfig ω)
    {Gω : ℤ × ℤ → ℕ → ℤ × ℤ} (hGr : ∀ x, Gω x ∈ rays ω x)
    (hGc : ∀ x y, Coalesce (Gω x) (Gω y)) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω (Gω 0) B) {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v)
    (hne : g ≠ Gω v) (hbdd : BddAbove (Set.range (defect ω B v g))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ i : ℕ, g (i + 1) ≠ Gω (g i) 1 ∧ ∀ k, defect ω B (g i) g (i + k) ≤ ε := by
  classical
  let D := sSup (Set.range (defect ω B v g))
  obtain ⟨d, ⟨i₁, rfl⟩, hi₁⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty (defect ω B v g)) (show D - ε < D by linarith only [hε])
  obtain ⟨_, hmono, hadd⟩ := defect_nonneg_monotone_add hB hg
  have hsmall : ∀ i, i₁ ≤ i → ∀ k, defect ω B (g i) g (i + k) ≤ ε := by
    intro i hi k
    have h1 := hmono hi
    have h2 : defect ω B v g (i + k) ≤ D := le_csSup hbdd (Set.mem_range_self _)
    have h3 := hadd i (i + k) (by omega)
    linarith only [hi₁, h1, h2, h3]
  have hneq : (fun k => g (i₁ + k)) ≠ Gω (g i₁) := by
    intro heq
    have hc : Coalesce g (Gω (g i₁)) := ⟨i₁, 0, fun k => by
      simpa only [Nat.zero_add] using congrFun heq k⟩
    exact hne (eq_of_coalesce_of_mem_rays hω hg (hGr v)
      (PartA.coalesce_trans hc (hGc (g i₁) v)))
  have hex : ∃ k, g (i₁ + k) ≠ Gω (g i₁) k := by
    by_contra hn
    push Not at hn
    exact hneq (funext hn)
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hmpos : 0 < m := by
    by_contra hz
    have hm0 : m = 0 := by omega
    change g (i₁ + m) ≠ Gω (g i₁) m at hm
    rw [hm0, Nat.add_zero, (hGr (g i₁)).1] at hm
    exact hm rfl
  have hpre : g (i₁ + (m - 1)) = Gω (g i₁) (m - 1) :=
    not_not.mp (Nat.find_min hex (by omega : m - 1 < Nat.find hex))
  have htail := (PartA.coalescing_family_busemann hω hGr hGc hB).2.1 (g i₁) (m - 1) 1
  rw [← hpre, Nat.sub_add_cancel hmpos] at htail
  refine ⟨i₁ + (m - 1), ?_, hsmall _ (by omega)⟩
  rw [htail]
  have hind : i₁ + (m - 1) + 1 = i₁ + m := by omega
  rwa [hind]

end AhlbergHoffman.A2.PartD
