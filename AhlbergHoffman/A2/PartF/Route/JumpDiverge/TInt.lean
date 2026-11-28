/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge

/-!
# Ordered sites for the recurrent restriction

Uniqueness of the normalized ordered enumeration,
followed by choice of that enumeration wherever it exists.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- Normalized enumerations with strictly increasing first coordinates are unique. -/
theorem orderedEnumeration_unique {S : Set Vertex} {x y : ℤ → Vertex}
    (hx : IsOrderedEnumeration S x) (hy : IsOrderedEnumeration S y) : x = y := by
  have hxm : StrictMono (fun i => (x i).1) := strictMono_int_of_lt_succ hx.2.1
  have hym : StrictMono (fun i => (y i).1) := strictMono_int_of_lt_succ hy.2.1
  have hr : range x = range y := hx.2.2.trans hy.2.2.symm
  have next (a : ℤ) (ha : x a = y a) : x (a + 1) = y (a + 1) := by
    obtain ⟨j, hj⟩ := (hr ▸ mem_range_self (a + 1) : x (a + 1) ∈ range y)
    have haj : a < j := hym.lt_iff_lt.mp (by rw [hj, ← ha]; exact hx.2.1 a)
    obtain ⟨k, hk⟩ := (hr.symm ▸ mem_range_self (a + 1) : y (a + 1) ∈ range x)
    have hak : a < k := hxm.lt_iff_lt.mp (by rw [hk, ha]; exact hy.2.1 a)
    have hle : (x (a + 1)).1 ≤ (y (a + 1)).1 := by
      rw [← hk]; exact hxm.monotone (by omega)
    have hge : (y (a + 1)).1 ≤ (x (a + 1)).1 := by
      rw [← hj]; exact hym.monotone (by omega)
    have : j = a + 1 := hym.injective (by rw [hj]; exact le_antisymm hle hge)
    simpa only [this] using hj.symm
  have prev (a : ℤ) (ha : x a = y a) : x (a - 1) = y (a - 1) := by
    obtain ⟨j, hj⟩ := (hr ▸ mem_range_self (a - 1) : x (a - 1) ∈ range y)
    have hja : j < a := hym.lt_iff_lt.mp (by rw [hj, ← ha]; exact hxm (by omega))
    obtain ⟨k, hk⟩ := (hr.symm ▸ mem_range_self (a - 1) : y (a - 1) ∈ range x)
    have hka : k < a := hxm.lt_iff_lt.mp (by rw [hk, ha]; exact hym (by omega))
    have hle : (x (a - 1)).1 ≤ (y (a - 1)).1 := by
      rw [← hj]; exact hym.monotone (by omega)
    have hge : (y (a - 1)).1 ≤ (x (a - 1)).1 := by
      rw [← hk]; exact hxm.monotone (by omega)
    have : j = a - 1 := hym.injective (by rw [hj]; exact le_antisymm hle hge)
    simpa only [this] using hj.symm
  funext i
  exact Int.induction_on i (hx.1.trans hy.1.symm) (fun a ha => next a ha)
    (fun a ha => by simpa using prev (- (a : ℤ)) ha)

end JumpDivergeAux

theorem Route.F545 : Stmt.F545 := by
  classical
  intro P _ _ μ _ Q _ C _ J _ t₀ δ₀ γ _ H₀ _ Xint
  let Y : Config → Slope → ℤ → Vertex := fun ω ρ =>
    if h : ∃ y, IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) Xint ω ρ y then
      h.choose else fun _ => 0
  refine ⟨Y, ?_⟩
  intro ω ρ y hy
  change (if h : ∃ y, IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) Xint ω ρ y then
    h.choose else fun _ => 0) = y
  rw [dite_eq_left (show ∃ y, IsIntSiteEnumeration μ C J t₀ (H₀ : ℝ) Xint ω ρ y from ⟨y, hy⟩)]
  exact JumpDivergeAux.orderedEnumeration_unique (Exists.choose_spec _) hy

end AhlbergHoffman.A2.PartF
