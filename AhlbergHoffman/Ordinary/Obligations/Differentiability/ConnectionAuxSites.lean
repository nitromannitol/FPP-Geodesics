/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ConnectionAuxPaths

/-! # Lists of bypass sites and a uniform bound for all column entrances -/

@[expose] public section

namespace AhlbergHoffman.Ordinary.ConnectionAux

open R413

def base (y e : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  if 0 < e.1 + e.2 then y + k • e else y + (k + 1) • e

def bases (y e : ℤ × ℤ) (m : ℕ) : List (ℤ × ℤ) := (List.range m).map (base y e)

def hSites (y e : ℤ × ℤ) (m : ℕ) : List (ℤ × ℤ) := if e.2 = 0 then bases y e m else []
def vSites (y e : ℤ × ℤ) (m : ℕ) : List (ℤ × ℤ) := if e.2 = 0 then [] else bases y e m

noncomputable def columnSites (o : ℤ × ℤ) (w : ℕ) : List (ℤ × ℤ) :=
  ((Finset.Ico (-(8 * w : ℤ)) (8 * w)).toList).map (fun t => o + (0, t))

theorem sites_length (y e : ℤ × ℤ) (m : ℕ) :
    (hSites y e m).length + (vSites y e m).length = m := by
  by_cases he : e.2 = 0 <;> simp [hSites, vSites, he, bases]

theorem columnSites_length (o : ℤ × ℤ) (w : ℕ) : (columnSites o w).length = 16 * w := by
  simp only [columnSites, List.length_map, Finset.length_toList, Int.card_Ico]
  omega

theorem list_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Finset.sum_range_succ, ih]

theorem sites_cost (ω : Config) (y e : ℤ × ℤ) (m : ℕ) :
    ((hSites y e m).map fun t => (Shape.hCost ω t : ℝ)).sum +
    ((vSites y e m).map fun t => (Shape.vCost ω t : ℝ)).sum =
    ∑ k ∈ Finset.range m, if e.2 = 0 then (Shape.hCost ω (base y e k) : ℝ)
      else (Shape.vCost ω (base y e k) : ℝ) := by
  by_cases he : e.2 = 0 <;>
    simp [hSites, vSites, he, bases, list_sum_range]

theorem column_cost (ω : Config) (o : ℤ × ℤ) (w : ℕ) :
    ((columnSites o w).map fun t => (Shape.vCost ω t : ℝ)).sum =
      ∑ t ∈ Finset.Ico (-(8 * w : ℤ)) (8 * w), (Shape.vCost ω (o + (0, t)) : ℝ) := by
  simp [columnSites, List.map_map]

theorem partial_column_sum_le (f : ℤ → ℝ) (hf : ∀ t, 0 ≤ f t) (w : ℕ) (y : ℤ)
    (hy : |y| ≤ 8 * w) :
    (∑ k ∈ Finset.range y.natAbs, f (if 0 ≤ y then (k : ℤ) else -((k : ℤ) + 1))) ≤
      ∑ t ∈ Finset.Ico (-(8 * w : ℤ)) (8 * w), f t := by
  classical
  let g : ℕ → ℤ := fun k => if 0 ≤ y then (k : ℤ) else -((k : ℤ) + 1)
  have hinj : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    split_ifs at hij <;> omega
  have hmem : ∀ k ∈ Finset.range y.natAbs, g k ∈ Finset.Ico (-(8 * w : ℤ)) (8 * w) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have habs := Int.natCast_natAbs y
    simp only [Finset.mem_Ico]
    dsimp [g]
    split_ifs <;> omega
  change (∑ k ∈ Finset.range y.natAbs, f (g k)) ≤ _
  rw [← Finset.sum_image (fun i _ j _ hij => hinj hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hmem) (fun t _ _ => hf t)

theorem exists_column_run (ω : Config) (o : ℤ × ℤ) (w : ℕ) (y : ℤ)
    (hy : |y| ≤ 8 * w) :
    ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), IsLPath z l ∧ z 0 = o ∧ z l = o + (0, y) ∧
      (∀ i ≤ l, ∃ t : ℤ, |t| ≤ 8 * w ∧ |(z i).1 - (o + (0, t)).1| +
        |(z i).2 - (o + (0, t)).2| ≤ 9) ∧
      segCost ω z 0 l ≤ ((columnSites o w).map fun t => (Shape.vCost ω t : ℝ)).sum := by
  let e : ℤ × ℤ := if 0 ≤ y then (0, 1) else (0, -1)
  have he : unit e := by dsimp [e]; split_ifs <;> simp [unit]
  obtain ⟨z, l, hz, h0, hl, hnear, hcost⟩ := exists_isLPath_run ω o e he y.natAbs
  refine ⟨z, l, hz, h0, ?_, ?_, ?_⟩
  · convert hl using 2
    dsimp [e]
    split_ifs with h
    · ext <;> simp [Prod.smul_mk, Int.natAbs_of_nonneg h]
    · ext <;> simp [Prod.smul_mk, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
  · intro i hi
    obtain ⟨k, hk, hdist⟩ := hnear i hi
    refine ⟨if 0 ≤ y then (k : ℤ) else -(k : ℤ), ?_, ?_⟩
    · have habs := Int.natCast_natAbs y
      split_ifs <;> simp only [abs_neg, Int.abs_natCast] <;> omega
    · by_cases h : 0 ≤ y <;> simpa [e, h, Prod.smul_mk] using hdist
  · rw [column_cost]
    refine hcost.trans ?_
    have heq : ∀ k : ℕ,
        (if e.2 = 0 then (Shape.hCost ω (base o e k) : ℝ) else (Shape.vCost ω (base o e k) : ℝ)) =
        (Shape.vCost ω (o + (0, if 0 ≤ y then (k : ℤ) else -((k : ℤ) + 1))) : ℝ) := by
      intro k
      by_cases h : 0 ≤ y <;> simp [e, base, h, Prod.smul_mk, Nat.cast_add, neg_add_rev]
    change (∑ k ∈ Finset.range y.natAbs,
      if e.2 = 0 then (Shape.hCost ω (base o e k) : ℝ) else (Shape.vCost ω (base o e k) : ℝ)) ≤ _
    simp_rw [heq]
    exact partial_column_sum_le (fun t => (Shape.vCost ω (o + (0, t)) : ℝ))
      (fun _ => NNReal.coe_nonneg _) w y hy

end AhlbergHoffman.Ordinary.ConnectionAux
