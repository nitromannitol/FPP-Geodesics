/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAuxSquare
import Mathlib.Tactic.Order

/-!
# The circular order of rooted trees depends only on their tails

This uses the lattice polygon theorem through `treeSBtw_of_exit`. First exits
from a square containing all the finite changes agree for coalescing rays.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar

theorem treeSBtw_not_swap {a b c : ℕ → ℤ × ℤ} (h : TreeSBtw a b c) : ¬ TreeSBtw a c b := by
  rw [treeSBtw_iff_cyc] at h ⊢
  unfold Cyc at *
  intro h'
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> order

theorem treeSBtw_of_exit_angles {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) {r : ℤ} (hr : 0 < r)
    {M ta tb tg : ℕ}
    (hM : splitIndex a b < M ∧ splitIndex a g < M ∧ splitIndex g b < M)
    (hta : M < ta) (htb : M < tb) (htg : M < tg)
    (hain : ∀ k < ta, InBox r (a k)) (hbin : ∀ k < tb, InBox r (b k))
    (hgin : ∀ k < tg, InBox r (g k))
    (hacl : InClosedBox r (a ta)) (hanot : ¬ InBox r (a ta))
    (hbcl : InClosedBox r (b tb)) (hbnot : ¬ InBox r (b tb))
    (hgcl : InClosedBox r (g tg)) (hgnot : ¬ InBox r (g tg))
    (hθ : sbtw (latticeAngle (a ta)) (latticeAngle (g tg)) (latticeAngle (b tb))) :
    TreeSBtw a g b := by
  obtain ⟨s, Lg, La, hLg, hLa, -, hLg8, hLa8, hbs, hgs, has⟩ :=
    exists_boundary_positions hr ⟨hbcl, hbnot⟩ ⟨hgcl, hgnot⟩ ⟨hacl, hanot⟩
      (fun he => hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (by omega) he.symm)
      (fun he => hag.ne_of_lt_left hga.symm hag' (by omega) he.symm)
      (fun he => hab.ne_of_lt_left hba.symm hne (by omega) he.symm)
  have hLgLa : Lg < La := by
    rw [← hbs, ← hgs, ← has] at hθ
    have hrot := hθ.cyclic_right
    exact (sbtw_latticeAngle_sqPt_iff hr hLa hLg hLa8 hLg8).mp hrot
  exact treeSBtw_of_exit ha hg hb hga hba hag hgb hab hne hag' hgb' hr hM hta htb htg
    hain hbin hgin hLg hLgLa hLa8 hbs.symm has.symm hgs.symm

theorem treeSBtw_iff_exit_angles {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) {r : ℤ} (hr : 0 < r)
    {M ta tb tg : ℕ}
    (hM : splitIndex a b < M ∧ splitIndex a g < M ∧ splitIndex g b < M)
    (hta : M < ta) (htb : M < tb) (htg : M < tg)
    (hain : ∀ k < ta, InBox r (a k)) (hbin : ∀ k < tb, InBox r (b k))
    (hgin : ∀ k < tg, InBox r (g k))
    (hacl : InClosedBox r (a ta)) (hanot : ¬ InBox r (a ta))
    (hbcl : InClosedBox r (b tb)) (hbnot : ¬ InBox r (b tb))
    (hgcl : InClosedBox r (g tg)) (hgnot : ¬ InBox r (g tg)) :
    TreeSBtw a g b ↔ sbtw (latticeAngle (a ta)) (latticeAngle (g tg)) (latticeAngle (b tb)) := by
  refine ⟨fun ht => ?_, treeSBtw_of_exit_angles ha hg hb hga hba hag hgb hab hne hag' hgb'
    hr hM hta htb htg hain hbin hgin hacl hanot hbcl hbnot hgcl hgnot⟩
  rcases sbtw_latticeAngle_or_of_boundary hr ⟨hacl, hanot⟩ ⟨hgcl, hgnot⟩ ⟨hbcl, hbnot⟩
      (hag.ne_of_lt_left hga.symm hag' (by omega))
      (hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (by omega))
      (hab.ne_of_lt_left hba.symm hne (by omega)) with hθ | hθ
  · exact hθ
  · have hbg : TreeLike b g := fun i j he => by
      obtain ⟨hij, hp⟩ := hgb j i he.symm
      exact ⟨hij.symm, fun k hk => (hp k (by omega)).symm⟩
    have hswap := treeSBtw_of_exit_angles ha hb hg hba hga hab hbg hag hag' hne hgb'.symm hr
      ⟨hM.2.1, hM.1, by rw [splitIndex_comm (hga.trans hba.symm) hgb']; exact hM.2.2⟩
      hta htg htb hain hgin hbin hacl hanot hgcl hgnot hbcl hbnot hθ
    exact False.elim (treeSBtw_not_swap ht hswap)

/-- One square contains prescribed finite prefixes of a finite family of paths. -/
theorem exists_box_containing_prefixes {ι : Type*} [Finite ι]
    (F : ι → ℕ → ℤ × ℤ) (M : ℕ) :
    ∃ r : ℤ, 0 < r ∧ ∀ i k, k ≤ M → InBox r (F i k) := by
  have hfin : (⋃ i, F i '' Iic M).Finite := finite_iUnion fun i => (finite_Iic M).image (F i)
  obtain ⟨N, hN⟩ := exists_box_bound_of_finite hfin
  refine ⟨(N : ℤ) + 1, by omega, fun i k hk => ?_⟩
  have hb := hN (F i k) (mem_iUnion.mpr ⟨i, mem_image_of_mem (F i) hk⟩)
  have hmax : max |(F i k).1| |(F i k).2| < (N : ℤ) + 1 := by omega
  simpa only [InBox, max_lt_iff, abs_lt, and_assoc] using hmax

/-- First exits of paths with equal tails agree once both changed prefixes lie inside the box. -/
theorem first_exit_eq_of_equal_tails {f g : ℕ → ℤ × ℤ} {a b tf tg : ℕ} {r : ℤ}
    (htail : ∀ k, f (a + k) = g (b + k))
    (hfpre : ∀ k ≤ a, InBox r (f k)) (hgpre : ∀ k ≤ b, InBox r (g k))
    (hfin : ∀ k < tf, InBox r (f k)) (hfnot : ¬ InBox r (f tf))
    (hgin : ∀ k < tg, InBox r (g k)) (hgnot : ¬ InBox r (g tg)) : f tf = g tg := by
  have hat : a < tf := by by_contra h; exact hfnot (hfpre tf (by omega))
  have hbt : b < tg := by by_contra h; exact hgnot (hgpre tg (by omega))
  have he₁ : f tf = g (b + (tf - a)) := by
    simpa only [Nat.add_sub_of_le hat.le] using htail (tf - a)
  have he₂ : f (a + (tg - b)) = g tg := by
    simpa only [Nat.add_sub_of_le hbt.le] using htail (tg - b)
  have hle : tg ≤ b + (tf - a) := by
    by_contra h
    exact hfnot (he₁ ▸ hgin _ (by omega))
  have hle' : tf ≤ a + (tg - b) := by
    by_contra h
    exact hgnot (he₂ ▸ hfin _ (by omega))
  have he : b + (tf - a) = tg := by omega
  exact he ▸ he₁

/-- Changing the finite rooted tree while retaining each ordered tail preserves circular order. -/
theorem treeSBtw_congr_equal_tails {f₁ f₂ f₃ g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (hf₁ : Planar.IsRay squareLattice f₁) (hf₂ : Planar.IsRay squareLattice f₂)
    (hf₃ : Planar.IsRay squareLattice f₃)
    (hg₁ : Planar.IsRay squareLattice g₁) (hg₂ : Planar.IsRay squareLattice g₂)
    (hg₃ : Planar.IsRay squareLattice g₃)
    (hf₂₀ : f₂ 0 = f₁ 0) (hf₃₀ : f₃ 0 = f₁ 0)
    (hg₂₀ : g₂ 0 = g₁ 0) (hg₃₀ : g₃ 0 = g₁ 0)
    (hf₁₂ : TreeLike f₁ f₂) (hf₂₃ : TreeLike f₂ f₃) (hf₁₃ : TreeLike f₁ f₃)
    (hg₁₂ : TreeLike g₁ g₂) (hg₂₃ : TreeLike g₂ g₃) (hg₁₃ : TreeLike g₁ g₃)
    (hnf₁₂ : f₁ ≠ f₂) (hnf₂₃ : f₂ ≠ f₃) (hnf₁₃ : f₁ ≠ f₃)
    (hng₁₂ : g₁ ≠ g₂) (hng₂₃ : g₂ ≠ g₃) (hng₁₃ : g₁ ≠ g₃)
    (hc₁ : Coalesce f₁ g₁) (hc₂ : Coalesce f₂ g₂) (hc₃ : Coalesce f₃ g₃) :
    TreeSBtw f₁ f₂ f₃ ↔ TreeSBtw g₁ g₂ g₃ := by
  obtain ⟨a₁, b₁, hc₁⟩ := hc₁
  obtain ⟨a₂, b₂, hc₂⟩ := hc₂
  obtain ⟨a₃, b₃, hc₃⟩ := hc₃
  let M := splitIndex f₁ f₃ + splitIndex f₁ f₂ + splitIndex f₂ f₃ +
    splitIndex g₁ g₃ + splitIndex g₁ g₂ + splitIndex g₂ g₃ + a₁ + b₁ + a₂ + b₂ + a₃ + b₃ + 1
  obtain ⟨r, hr, hbox⟩ := exists_box_containing_prefixes ![f₁, f₂, f₃, g₁, g₂, g₃] M
  obtain ⟨t₁, hin₁, hcl₁, hnot₁⟩ := exists_exit hf₁ r (hbox 0 0 (Nat.zero_le M))
  obtain ⟨t₂, hin₂, hcl₂, hnot₂⟩ := exists_exit hf₂ r (hbox 1 0 (Nat.zero_le M))
  obtain ⟨t₃, hin₃, hcl₃, hnot₃⟩ := exists_exit hf₃ r (hbox 2 0 (Nat.zero_le M))
  obtain ⟨u₁, hgin₁, hgcl₁, hgnot₁⟩ := exists_exit hg₁ r (hbox 3 0 (Nat.zero_le M))
  obtain ⟨u₂, hgin₂, hgcl₂, hgnot₂⟩ := exists_exit hg₂ r (hbox 4 0 (Nat.zero_le M))
  obtain ⟨u₃, hgin₃, hgcl₃, hgnot₃⟩ := exists_exit hg₃ r (hbox 5 0 (Nat.zero_le M))
  have ht₁ : M < t₁ := by by_contra h; exact hnot₁ (hbox 0 t₁ (by omega))
  have ht₂ : M < t₂ := by by_contra h; exact hnot₂ (hbox 1 t₂ (by omega))
  have ht₃ : M < t₃ := by by_contra h; exact hnot₃ (hbox 2 t₃ (by omega))
  have hu₁ : M < u₁ := by by_contra h; exact hgnot₁ (hbox 3 u₁ (by omega))
  have hu₂ : M < u₂ := by by_contra h; exact hgnot₂ (hbox 4 u₂ (by omega))
  have hu₃ : M < u₃ := by by_contra h; exact hgnot₃ (hbox 5 u₃ (by omega))
  have hMf : splitIndex f₁ f₃ < M ∧ splitIndex f₁ f₂ < M ∧ splitIndex f₂ f₃ < M := by
    dsimp only [M]
    omega
  have hMg : splitIndex g₁ g₃ < M ∧ splitIndex g₁ g₂ < M ∧ splitIndex g₂ g₃ < M := by
    dsimp only [M]
    omega
  have he₁ : f₁ t₁ = g₁ u₁ := first_exit_eq_of_equal_tails hc₁
    (fun k hk => hbox 0 k (by dsimp only [M]; omega))
    (fun k hk => hbox 3 k (by dsimp only [M]; omega)) hin₁ hnot₁ hgin₁ hgnot₁
  have he₂ : f₂ t₂ = g₂ u₂ := first_exit_eq_of_equal_tails hc₂
    (fun k hk => hbox 1 k (by dsimp only [M]; omega))
    (fun k hk => hbox 4 k (by dsimp only [M]; omega)) hin₂ hnot₂ hgin₂ hgnot₂
  have he₃ : f₃ t₃ = g₃ u₃ := first_exit_eq_of_equal_tails hc₃
    (fun k hk => hbox 2 k (by dsimp only [M]; omega))
    (fun k hk => hbox 5 k (by dsimp only [M]; omega)) hin₃ hnot₃ hgin₃ hgnot₃
  calc
    TreeSBtw f₁ f₂ f₃ ↔
        sbtw (latticeAngle (f₁ t₁)) (latticeAngle (f₂ t₂)) (latticeAngle (f₃ t₃)) :=
      treeSBtw_iff_exit_angles hf₁ hf₂ hf₃ hf₂₀ hf₃₀ hf₁₂ hf₂₃ hf₁₃ hnf₁₃ hnf₁₂ hnf₂₃
        hr hMf ht₁ ht₃ ht₂ hin₁ hin₃ hin₂ hcl₁ hnot₁ hcl₃ hnot₃ hcl₂ hnot₂
    _ ↔ sbtw (latticeAngle (g₁ u₁)) (latticeAngle (g₂ u₂)) (latticeAngle (g₃ u₃)) := by
      rw [he₁, he₂, he₃]
    _ ↔ TreeSBtw g₁ g₂ g₃ :=
      (treeSBtw_iff_exit_angles hg₁ hg₂ hg₃ hg₂₀ hg₃₀ hg₁₂ hg₂₃ hg₁₃ hng₁₃ hng₁₂ hng₂₃
        hr hMg hu₁ hu₃ hu₂ hgin₁ hgin₃ hgin₂ hgcl₁ hgnot₁ hgcl₃ hgnot₃ hgcl₂ hgnot₂).symm

end AhlbergHoffman.A2.PartA
