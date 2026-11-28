/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir

/-!
# General ingredients of the last occupied site of a direction

Generic lemmas for `ae_exists_lastOccupied_of_direction` (Part IV, Section 6):
coalescence is an equivalence relation; an equivalence relation on a set with no three pairwise
inequivalent members has at most two classes; a set of integers unbounded above has a class of two such
relations which is again unbounded above; a linear form whose contact arc is a singleton is dominated
by the norm; multiples of a lattice vector.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Coalescence is symmetric. -/
theorem retainedSites_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

/-- Coalescence is transitive. -/
theorem retainedSites_coalesce_trans {f g h : ℕ → ℤ × ℤ} (h₁ : Coalesce f g) (h₂ : Coalesce g h) :
    Coalesce f h := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, b + d, fun k => ?_⟩
  have e1 := hab (c + k)
  have e2 := hcd (b + k)
  have e3 : a + (c + k) = a + c + k := by ring
  have e4 : b + (d + k) = b + d + k := by ring
  have e5 : c + (b + k) = b + (c + k) := by ring
  have e6 : d + (b + k) = b + (d + k) := by ring
  calc f (a + c + k) = f (a + (c + k)) := by rw [e3]
    _ = g (b + (c + k)) := e1
    _ = g (c + (b + k)) := by rw [e5]
    _ = h (d + (b + k)) := e2
    _ = h (b + d + k) := by rw [e6, e4]

/-- An equivalence relation on a set in which every three members contain two equivalent ones has at most
two classes: it is given by a two-valued function. -/
theorem retainedSites_two_classes {α : Type*} (S : Set α) (E : α → α → Prop)
    (hsymm : ∀ x ∈ S, ∀ y ∈ S, E x y → E y x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y → E y z → E x z)
    (h3 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E x y ∨ E x z ∨ E y z) :
    ∃ cls : α → Bool, ∀ x ∈ S, ∀ y ∈ S, (E x y ↔ cls x = cls y) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases hall : ∀ y ∈ S, E a y
    · refine ⟨fun _ => true, fun x hx y hy => ?_⟩
      exact iff_of_true (htrans x hx a ha y hy (hsymm a ha x hx (hall x hx)) (hall y hy)) rfl
    · push Not at hall
      obtain ⟨b, hb, hab⟩ := hall
      refine ⟨fun x => decide (E a x), fun x hx y hy => ?_⟩
      have hcase : ∀ z ∈ S, E a z ∨ E b z := by
        intro z hz
        rcases h3 a ha b hb z hz with h | h | h
        · exact absurd h hab
        · exact Or.inl h
        · exact Or.inr h
      rw [decide_eq_decide]
      constructor
      · intro hxy
        exact ⟨fun hax => htrans a ha x hx y hy hax hxy,
          fun hay => htrans a ha y hy x hx hay (hsymm x hx y hy hxy)⟩
      · intro hiff
        by_cases hax : E a x
        · exact htrans x hx a ha y hy (hsymm a ha x hx hax) (hiff.1 hax)
        · have hay : ¬ E a y := fun h => hax (hiff.2 h)
          have hbx : E b x := (hcase x hx).resolve_left hax
          have hby : E b y := (hcase y hy).resolve_left hay
          exact htrans x hx b hb y hy (hsymm b hb x hx hbx) hby
  · exact ⟨fun _ => true, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- Two two-class functions on a set of integers unbounded above have a common class unbounded above. -/
theorem retainedSites_exists_class (S : Set ℤ) (hS : ∀ N : ℤ, ∃ j ∈ S, N < j) (E₁ E₂ : ℤ → ℤ → Prop)
    (h₁ : ∃ cls : ℤ → Bool, ∀ x ∈ S, ∀ y ∈ S, (E₁ x y ↔ cls x = cls y))
    (h₂ : ∃ cls : ℤ → Bool, ∀ x ∈ S, ∀ y ∈ S, (E₂ x y ↔ cls x = cls y)) :
    ∃ j₀ ∈ S, ∀ N : ℤ, ∃ j ∈ S, N < j ∧ E₁ j₀ j ∧ E₂ j₀ j := by
  classical
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  have hfreq : ∃ c : Bool × Bool, ∃ᶠ j : ℤ in atTop, j ∈ S ∧ (c₁ j, c₂ j) = c := by
    by_contra hcon
    simp only [not_exists, Filter.not_frequently] at hcon
    have hev : ∀ᶠ j : ℤ in atTop, ∀ c : Bool × Bool, ¬ (j ∈ S ∧ (c₁ j, c₂ j) = c) :=
      Filter.eventually_all.2 hcon
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨j, hjS, hjN⟩ := hS N
    exact hN j hjN.le (c₁ j, c₂ j) ⟨hjS, rfl⟩
  obtain ⟨c, hc⟩ := hfreq
  obtain ⟨j₀, hj₀S, hj₀c⟩ := hc.exists
  refine ⟨j₀, hj₀S, fun N => ?_⟩
  obtain ⟨j, hjN, hjS, hjc⟩ := Filter.frequently_atTop.1 hc (N + 1)
  have h1 : c₁ j₀ = c₁ j := by
    have := hj₀c.trans hjc.symm
    exact congrArg Prod.fst this
  have h2 : c₂ j₀ = c₂ j := by
    have := hj₀c.trans hjc.symm
    exact congrArg Prod.snd this
  exact ⟨j, hjS, by omega, (hc₁ j₀ hj₀S j hjS).2 h1, (hc₂ j₀ hj₀S j hjS).2 h2⟩

/-- A linear form whose contact arc with a norm is a singleton is dominated by the norm. -/
theorem retainedSites_le_of_contactArc_singleton (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (u : Plane)
    (h : contactArc μ r = {u}) (x : Plane) : r x ≤ μ.1 x := by
  have hu : u ∈ contactArc μ r := by rw [h]; rfl
  obtain ⟨hu1, hur⟩ := hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have hμu : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0
  by_contra hx
  push Not at hx
  have hxc : ∀ c : ℝ, 0 ≤ c → x ≠ c • u := by
    intro c hc hxe
    have : μ.1 x = r x := by
      rw [hxe, map_smul_eq_mul, map_smul, smul_eq_mul, hur, Real.norm_of_nonneg hc]
    linarith
  let z : ℝ → Plane := fun t => (1 - t) • x + t • (-u)
  have hzc : Continuous z := by fun_prop
  let g : ℝ → ℝ := fun t => μ.1 (z t) - r (z t)
  have hgc : Continuous g :=
    ((AhlbergHoffman.Convex.continuous_seminorm μ.1).comp hzc).sub (r.continuous.comp hzc)
  have hg0 : g 0 < 0 := by
    have : z 0 = x := by simp [z]
    simp only [g, this]
    linarith
  have hg1 : 0 < g 1 := by
    have : z 1 = -u := by simp [z]
    simp only [g, this]
    rw [map_neg_eq_map, map_neg, ← hur]
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (g 0) (g 1) from ⟨hg0.le, hg1.le⟩)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hg0.ne hgt
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hg1.ne' hgt
  have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hzu : ∃ c : ℝ, 0 ≤ c ∧ z t = c • u := by
    by_cases hz0 : z t = 0
    · exact ⟨0, le_rfl, by simp [hz0]⟩
    · refine ⟨‖z t‖, norm_nonneg _, ?_⟩
      have hzn : 0 < ‖z t‖ := norm_pos_iff.2 hz0
      have hμz : μ.1 (z t) = r (z t) := by
        have : μ.1 (z t) - r (z t) = 0 := hgt
        linarith
      have hw : ‖z t‖⁻¹ • z t ∈ contactArc μ r := by
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
        · rw [map_smul_eq_mul, map_smul, smul_eq_mul, norm_inv, norm_norm, hμz]
      rw [h] at hw
      have hw' : ‖z t‖⁻¹ • z t = u := hw
      rw [← hw', smul_inv_smul₀ hzn.ne']
  obtain ⟨c, hc0, hc⟩ := hzu
  have h1 : (1 - t) • x = (c + t) • u := by
    have h' : (1 - t) • x + t • (-u) = c • u := hc
    rw [smul_neg] at h'
    calc (1 - t) • x = ((1 - t) • x + -(t • u)) + t • u := by abel
      _ = c • u + t • u := by rw [h']
      _ = (c + t) • u := (add_smul _ _ _).symm
  have hne : (1 - t) ≠ 0 := sub_ne_zero.2 ht1.symm
  have h2 : x = ((1 - t)⁻¹ * (c + t)) • u := by
    rw [mul_smul, ← h1, inv_smul_smul₀ hne]
  exact hxc _ (mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith [ht.1])) h2

end AhlbergHoffman.A2.EndBoundary
