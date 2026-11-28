/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift
public import AhlbergHoffman.Statements.Plane

/-!
# Helpers for `ae_rowRetained_successor`

The retained row sites of a fixed cell form a family of subsets of `ℤ` whose membership events are
Borel (occupation is Borel, the direction field and the cell index are Borel, and the quantifier
over later sites is countable) and which is covariant under the lattice shifts `θ_{kτ}` wherever
the direction field is covariant.  Finitely many later retained sites have directions different
from the direction of a retained site, hence are separated from it for large depth.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- The event that site `i` is retained and lies in the cell `c` of depth `m` is Borel. -/
theorem dyadicSuccessor_measurableSet_cell (d : Config → ℤ × ℤ → Plane)
    (hdm : ∀ z, Measurable fun ω => d ω z) (τ : ℤ × ℤ) (U : Set Plane) (hUm : MeasurableSet U)
    (κ : ℕ → Plane → ℕ) (hκm : ∀ m, Measurable (κ m)) (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ))
    (i : ℤ) (m c : ℕ) :
    MeasurableSet {ω : Config | Ret ω i ∧ κ m (d ω (i • τ)) = c} := by
  have key : {ω : Config | Ret ω i ∧ κ m (d ω (i • τ)) = c} =
      ({ω : Config | IsOccupied ω (i • τ)} ∩ ((fun ω => d ω (i • τ)) ⁻¹' U) ∩
        (⋂ l : ℤ, ⋂ (_ : i < l), ({ω : Config | IsOccupied ω (l • τ)}ᶜ ∪
          {ω : Config | d ω (l • τ) ≠ d ω (i • τ)}))) ∩
        ((fun ω => κ m (d ω (i • τ))) ⁻¹' {c}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union, mem_compl_iff,
      mem_singleton_iff, hRet ω i]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨⟨h1, h2⟩, fun l hl => ?_⟩, h4⟩
      by_cases h : IsOccupied ω (l • τ)
      · exact Or.inr (h3 l hl h)
      · exact Or.inl h
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨h1, h2, fun l hl h => ?_⟩, h4⟩
      rcases h3 l hl with h5 | h5
      · exact absurd h h5
      · exact h5
  rw [key]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (measurableSet_isOccupied _) (hdm _ hUm)) ?_) ((hκm m).comp (hdm _) (measurableSet_singleton c))
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_isOccupied _).compl.union (measurableSet_eq_fun (hdm _) (hdm _)).compl

/-- Along a configuration where the direction field is covariant, retention of site `i` in the
shifted configuration `θ_{kτ} ω` is retention of site `i + k` in `ω`, with the same direction. -/
theorem dyadicSuccessor_ret_shift (d : Config → ℤ × ℤ → Plane) (τ : ℤ × ℤ) (U : Set Plane)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ))
    (ω : Config)
    (hω : ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) → d (latticeShift w ω) z = d ω (z + w))
    (k i : ℤ) :
    (Ret (latticeShift (k • τ) ω) i ↔ Ret ω (i + k)) ∧
      (Ret ω (i + k) → d (latticeShift (k • τ) ω) (i • τ) = d ω ((i + k) • τ)) := by
  have hocc : ∀ l : ℤ, IsOccupied (latticeShift (k • τ) ω) (l • τ) ↔ IsOccupied ω ((l + k) • τ) := by
    intro l
    rw [(latticeShift_line_iff ω (k • τ)).2.2, add_smul]
  have hd : ∀ l : ℤ, IsOccupied ω ((l + k) • τ) →
      d (latticeShift (k • τ) ω) (l • τ) = d ω ((l + k) • τ) := by
    intro l hl
    rw [hω (k • τ) (l • τ) (by rwa [← add_smul])]
    rw [add_smul]
  have hRetω : ∀ l, Ret ω l → IsOccupied ω (l • τ) := fun l h => ((hRet ω l).1 h).1
  refine ⟨?_, fun h => hd i (hRetω _ h)⟩
  rw [hRet, hRet]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' := (hocc i).1 h1
    have e := hd i h1'
    refine ⟨h1', ?_, fun l hl hlo => ?_⟩
    · rw [← e]; exact h2
    · have hlo' : IsOccupied ω ((l - k + k) • τ) := by rwa [sub_add_cancel]
      have h4 := h3 (l - k) (by omega) ((hocc (l - k)).2 hlo')
      rw [hd (l - k) hlo', hd i h1', sub_add_cancel] at h4
      exact h4
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hocc i).2 h1, ?_, fun l hl hlo => ?_⟩
    · rw [hd i h1]; exact h2
    · have hlo' := (hocc l).1 hlo
      have h4 := h3 (l + k) (by omega) hlo'
      rw [hd l hlo', hd i h1]
      exact h4
/-- If `i` is retained, the retained sites `j ∈ (i, N]` have directions in `U` different from the
direction of `i`, so a deterministic cell index separates them from `i` for large depth. -/
theorem dyadicSuccessor_exists_depth (d : Config → ℤ × ℤ → Plane) (τ : ℤ × ℤ) (U : Set Plane)
    (κ : ℕ → Plane → ℕ) (hκsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ D : ℕ, ∀ m ≥ D, κ m u ≠ κ m v)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ))
    (ω : Config) (i N : ℤ) (hi : Ret ω i) :
    ∃ D : ℕ, ∀ m ≥ D, ∀ j : ℤ, i < j → j ≤ N → Ret ω j →
      κ m (d ω (j • τ)) ≠ κ m (d ω (i • τ)) := by
  have h : ∀ j : ℤ, ∃ D : ℕ, i < j → Ret ω j → ∀ m ≥ D, κ m (d ω (j • τ)) ≠ κ m (d ω (i • τ)) := by
    intro j
    by_cases hj : i < j ∧ Ret ω j
    · obtain ⟨hij, hjr⟩ := hj
      have hj' := (hRet ω j).1 hjr
      have hi' := (hRet ω i).1 hi
      obtain ⟨D, hD⟩ := hκsep _ hj'.2.1 _ hi'.2.1 (hi'.2.2 j hij hj'.1)
      exact ⟨D, fun _ _ => hD⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose D hD using h
  exact ⟨(Finset.Ioc i N).sup D, fun m hm j hij hjN hj =>
    hD j hij hj m (le_trans (Finset.le_sup (f := D) (Finset.mem_Ioc.2 ⟨hij, hjN⟩)) hm)⟩

end AhlbergHoffman.A2.EndBoundary
