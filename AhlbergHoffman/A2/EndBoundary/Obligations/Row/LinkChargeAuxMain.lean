/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.CcwDirections
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.LinkChargeAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.LinkChargeAuxGeometry
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.ToPlane

/-!
# Helpers for the link charge (B2-link-charge): the labeled list

The rays are labeled and listed by their angular keys. Pairs of labels with no other label
between them are consecutive in the list, so their differences are part of the cyclic variation
of the Busemann values, which is at most `4 T` by `A2.PartA.sum_abs_busemann_sub_le`.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.EndBoundary

/-- **Labeled link charge.** Rays with injective angular keys: the sum of the differences over
pairs of labels, with no label between the two members of a pair and with pairwise disjoint
pairs, is at most `4 T(x, y)`. -/
theorem linkCharge_labeled_le (ω : Config) (hω : IsMetricConfig ω) (n : ℤ × ℤ) (hn : n ≠ 0)
    {L P : Type} [Fintype L] [Fintype P] (g : L → ℕ → ℤ × ℤ)
    (B : L → ℤ × ℤ → ℤ × ℤ → ℝ) (v : L → Plane) (fl : L → Bool) (key : L → ℝ)
    (hkey : ∀ l, key l = linkChargeAng n (fl l) (v l))
    (hg : ∀ l, g l ∈ rays ω (g l 0)) (hB : ∀ l, IsBusemann ω (g l) (B l))
    (hd : ∀ l, dir (g l) = {linkChargeDir (fl l) (v l)})
    (hpos : ∀ l, 0 < (linkChargeRot n (v l)).re) (hinj : Function.Injective key)
    (a a' : P → L) (hne : ∀ p, a p ≠ a' p)
    (hbet : ∀ p d, ¬ (key (a p) < key d ∧ key d < key (a' p)) ∧
      ¬ (key (a' p) < key d ∧ key d < key (a p)))
    (hsep : ∀ p q, p ≠ q → a p ≠ a q ∧ a p ≠ a' q ∧ a' p ≠ a q ∧ a' p ≠ a' q) (x y : ℤ × ℤ) :
    ∑ p, |B (a' p) x y - B (a p) x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  classical
  let _ : LinearOrder L := LinearOrder.lift' key hinj
  let e : Fin (Fintype.card L) ≃o L := monoEquivOfFin L rfl
  have hlt : ∀ s t : L, s < t ↔ key s < key t := fun s t => Iff.rfl
  have hccw : ∀ i j l : Fin (Fintype.card L), i < j → j < l →
      EndsCCW (g (e i)) (g (e j)) (g (e l)) := by
    intro i j l hij hjl
    have h₁₂ : key (e i) < key (e j) := (hlt _ _).mp (e.lt_iff_lt.mpr hij)
    have h₂₃ : key (e j) < key (e l) := (hlt _ _).mp (e.lt_iff_lt.mpr hjl)
    rw [hkey, hkey] at h₁₂ h₂₃
    exact endsCCW_of_dir_argCCW ω hω _ _ _ (hg _) (hg _) (hg _) _ _ _ (hd _) (hd _) (hd _)
      (linkCharge_argCCW hn (hpos _) (hpos _) (hpos _) h₁₂ h₂₃)
  have hvar := PartA.sum_abs_busemann_sub_le hω (g := fun i => g (e i)) (fun i => hg (e i))
    hccw (B := fun i => B (e i)) (fun i => hB (e i)) x y
  let l₁ : P → L := fun p => if key (a p) < key (a' p) then a p else a' p
  let l₂ : P → L := fun p => if key (a p) < key (a' p) then a' p else a p
  have hl₁₂ : ∀ p, l₁ p < l₂ p := by
    intro p
    by_cases h : key (a p) < key (a' p)
    · simp only [l₁, l₂, h, ite_true]
      exact (hlt _ _).mpr h
    · have hne' : key (a' p) ≠ key (a p) := fun h' => hne p (hinj h').symm
      have : key (a' p) < key (a p) := lt_of_le_of_ne (not_lt.mp h) hne'
      simp only [l₁, l₂, h, ite_false]
      exact (hlt _ _).mpr this
  have hbet' : ∀ p d, ¬ (l₁ p < d ∧ d < l₂ p) := by
    intro p d
    by_cases h : key (a p) < key (a' p)
    · simpa [l₁, l₂, h, hlt] using (hbet p d).1
    · simpa [l₁, l₂, h, hlt] using (hbet p d).2
  have hmem : ∀ p, (l₁ p = a p ∨ l₁ p = a' p) := by
    intro p
    by_cases h : key (a p) < key (a' p) <;> simp [l₁, h]
  have hinj' : Function.Injective l₁ := by
    intro p q hpq
    by_contra hne'
    obtain ⟨h1, h2, h3, h4⟩ := hsep p q hne'
    rcases hmem p with hp | hp <;> rcases hmem q with hq | hq <;> rw [hp, hq] at hpq <;>
      first | exact h1 hpq | exact h2 hpq | exact h3 hpq | exact h4 hpq
  have habs : ∀ p, |B (a' p) x y - B (a p) x y| = |B (l₂ p) x y - B (l₁ p) x y| := by
    intro p
    by_cases h : key (a p) < key (a' p)
    · simp [l₁, l₂, h]
    · simp only [l₁, l₂, h, ite_false]
      exact abs_sub_comm _ _
  calc ∑ p, |B (a' p) x y - B (a p) x y| = ∑ p, |B (l₂ p) x y - B (l₁ p) x y| :=
        Finset.sum_congr rfl fun p _ => habs p
    _ ≤ ∑ i : Fin (Fintype.card L), |B (e (finRotate _ i)) x y - B (e i) x y| :=
        linkCharge_sum_le_cyclic e (fun l => B l x y) l₁ l₂ hl₁₂ hbet' hinj'
    _ ≤ 4 * (passageTime ω x y : ℝ) := hvar

end AhlbergHoffman.A2.EndBoundary
