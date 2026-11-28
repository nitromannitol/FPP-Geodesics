/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess

/-!
# At most `n` compulsory prefix bonds

Source: Part I, Section 9 (D_n = bonds among the first n steps from a to every sufficiently late terminal; |D_n| ≤ n).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **At most `n` compulsory prefix bonds** (Part I, Section 9). For a nonempty set `K` of unit vectors, a site `a` and
`n`, the set of bonds that lie among the first `n` steps of every geodesic walk from `a` to every sufficiently late
terminal `z → K` (a geodesic walk existing for those `z`) has at most `n` elements. -/
theorem encard_setOf_eventually_firstSteps_le {K : Set Plane} (hK : K.Nonempty) (hK1 : ∀ u ∈ K, ‖u‖ = 1)
    (ω : Config) (a : ℤ × ℤ) (n : ℕ) :
    {e : Edge | ∀ᶠ z in toContact K, (∃ p : grid.Walk a z, IsGeodesic ω p) ∧
      ∀ p : grid.Walk a z, IsGeodesic ω p →
        ∃ m < n, (e : Sym2 (ℤ × ℤ)) = s(p.getVert m, p.getVert (m + 1))}.encard ≤ n := by
  classical
  obtain ⟨u, hu⟩ := hK
  have : (toContact K).NeBot := toContact_neBot hu (hK1 u hu)
  by_contra hlt
  rw [not_le] at hlt
  -- `n + 1` distinct bonds in the set
  obtain ⟨t, hts, hteq⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hteq' : t.encard = ((n + 1 : ℕ) : ℕ∞) := by rw [hteq]; push_cast; rfl
  have hfin : t.Finite := Set.finite_of_encard_eq_coe hteq'
  have hcard : hfin.toFinset.card = n + 1 := by
    have h := hfin.encard_eq_coe_toFinset_card
    rw [hteq'] at h
    exact_mod_cast h.symm
  -- one terminal `z` works for all of them
  have hall : ∀ᶠ z in toContact K, ∀ e ∈ hfin.toFinset,
      (∃ p : grid.Walk a z, IsGeodesic ω p) ∧ ∀ p : grid.Walk a z, IsGeodesic ω p →
        ∃ m < n, (e : Sym2 (ℤ × ℤ)) = s(p.getVert m, p.getVert (m + 1)) :=
    (Filter.eventually_all_finset _).2 fun e he => hts (hfin.mem_toFinset.1 he)
  obtain ⟨z, hz⟩ := hall.exists
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (by omega : 0 < hfin.toFinset.card)
  obtain ⟨p, hp⟩ := (hz e₀ he₀).1
  choose! f hf using fun e he => (hz e he).2 p hp
  -- pigeonhole: the bonds inject into the `n` first steps of `p`
  have hle : hfin.toFinset.card ≤ (Finset.range n).card :=
    Finset.card_le_card_of_injOn f (fun e he => Finset.mem_range.2 (hf e he).1)
      (fun e he e' he' h => Subtype.ext (by rw [(hf e he).2, (hf e' he').2, h]))
  rw [hcard, Finset.card_range] at hle
  omega

end AhlbergHoffman.Ordinary
