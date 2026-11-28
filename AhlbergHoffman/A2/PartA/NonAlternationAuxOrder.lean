/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAuxStabilization

/-!
# Reading the order of ends in a rooted tree
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar

theorem coalesce_symmetric {f g : ℕ → ℤ × ℤ} (hfg : Coalesce f g) : Coalesce g f := by
  obtain ⟨a, b, ht⟩ := hfg
  exact ⟨b, a, fun t => (ht t).symm⟩

theorem coalesce_trans {f g h : ℕ → ℤ × ℤ} (hfg : Coalesce f g) (hgh : Coalesce g h) :
    Coalesce f h := by
  exact coalesce_of_coalesce_same_right hfg (coalesce_symmetric hgh)

theorem lastVisit_eq_of_equal_tails {f g : ℕ → ℤ × ℤ} {a b n k l : ℕ}
    (htail : ∀ t, f (a + t) = g (b + t))
    (hk : IsLastVisit f n k) (hl : IsLastVisit g n l) (ha : a ≤ k) (hb : b ≤ l) :
    f k = g l := by
  have h₁ : f k = g (b + (k - a)) := by
    simpa only [Nat.add_sub_of_le ha] using htail (k - a)
  have h₂ : f (a + (l - b)) = g l := by
    simpa only [Nat.add_sub_of_le hb] using htail (l - b)
  have hle : l ≤ b + (k - a) := by
    by_contra h
    have hafter := hk.2 (a + (l - b)) (by omega)
    rw [h₂] at hafter
    have hin := hl.1
    omega
  have hle' : k ≤ a + (l - b) := by
    by_contra h
    have hafter := hl.2 (b + (k - a)) (by omega)
    rw [← h₁] at hafter
    have hin := hk.1
    omega
  have he : b + (k - a) = l := by omega
  exact he ▸ h₁

theorem endsCCW_congr_coalesce_planar {f g h k : ℕ → ℤ × ℤ}
    (hf : Planar.IsRay squareLattice f) (hg : Planar.IsRay squareLattice g)
    (hc : Coalesce f g) : EndsCCW f h k ↔ EndsCCW g h k := by
  have forward : ∀ {f g h k : ℕ → ℤ × ℤ},
      Planar.IsRay squareLattice g → Coalesce f g → EndsCCW f h k → EndsCCW g h k := by
    intro f g h k hg hc ho
    obtain ⟨a, b, htail⟩ := hc
    filter_upwards [ho, eventually_exists_isLastVisit_of_injective hg.injective,
      eventually_le_isLastVisit f a, eventually_le_isLastVisit g b] with n hn hn' ha hb
    obtain ⟨i, j, l, hi, hj, hl, hθ⟩ := hn
    obtain ⟨i', hi'⟩ := hn'
    have he := lastVisit_eq_of_equal_tails htail hi hi' (ha i hi) (hb i' hi')
    rw [he] at hθ
    exact ⟨i', j, l, hi', hj, hl, hθ⟩
  refine ⟨forward hg hc, forward hf ?_⟩
  obtain ⟨a, b, ht⟩ := hc
  exact ⟨b, a, fun t => (ht t).symm⟩

theorem not_endsCCW_same {f h : ℕ → ℤ × ℤ} : ¬ EndsCCW f h f := by
  intro ho
  obtain ⟨n, i, j, k, hi, hj, hk, hθ⟩ := ho.exists
  obtain rfl := hi.unique hk
  exact hθ.not_swap hθ.rotate.rotate

theorem endsCCW_of_coalesce {f₁ f₂ f₃ g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (hf₁ : Planar.IsRay squareLattice f₁) (hf₂ : Planar.IsRay squareLattice f₂)
    (hf₃ : Planar.IsRay squareLattice f₃)
    (hg₁ : Planar.IsRay squareLattice g₁) (hg₂ : Planar.IsRay squareLattice g₂)
    (hg₃ : Planar.IsRay squareLattice g₃)
    (hc₁ : Coalesce f₁ g₁) (hc₂ : Coalesce f₂ g₂) (hc₃ : Coalesce f₃ g₃)
    (ho : EndsCCW f₁ f₂ f₃) : EndsCCW g₁ g₂ g₃ := by
  have h₁ := (endsCCW_congr_coalesce_planar hf₁ hg₁ hc₁).mp ho
  have h₂ := (endsCCW_congr_coalesce_planar hf₂ hg₂ hc₂).mp h₁.rotate
  exact ((endsCCW_congr_coalesce_planar hf₃ hg₃ hc₃).mp h₂.rotate).rotate

theorem not_coalesce_of_endsCCW {f g h : ℕ → ℤ × ℤ}
    (hf : Planar.IsRay squareLattice f) (hh : Planar.IsRay squareLattice h)
    (ho : EndsCCW f g h) : ¬ Coalesce f h := by
  intro hc
  exact not_endsCCW_same ((endsCCW_congr_coalesce_planar hf hh hc).mp ho)

theorem treeSBtw_of_endsCCW {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hg : Planar.IsRay squareLattice g)
    (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b)
    (hne : a ≠ b) (hag' : a ≠ g) (hgb' : g ≠ b) (ho : EndsCCW a g b) :
    TreeSBtw a g b := by
  let M := splitIndex a b + splitIndex a g + splitIndex g b + 1
  obtain ⟨n, hn, ho, hka, hkg, hkb⟩ :=
    (eventually_ge_atTop 1 |>.and (ho.and
      ((eventually_le_isLastVisit a M).and
        ((eventually_le_isLastVisit g M).and (eventually_le_isLastVisit b M))))).exists
  obtain ⟨ka, kg, kb, hka', hkg', hkb', hθ⟩ := ho
  have hMa := hka ka hka'
  have hMg := hkg kg hkg'
  have hMb := hkb kb hkb'
  have h₁₂ : ∀ i j, ka ≤ i → kg ≤ j → a i ≠ g j := by
    intro i j hi _
    exact hag.ne_of_lt_left hga.symm hag' (by dsimp only [M] at hMa; omega)
  have h₂₃ : ∀ i j, kg ≤ i → kb ≤ j → g i ≠ b j := by
    intro i j hi _
    exact hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (by dsimp only [M] at hMg; omega)
  have h₁₃ : ∀ i j, ka ≤ i → kb ≤ j → a i ≠ b j := by
    intro i j hi _
    exact hab.ne_of_lt_left hba.symm hne (by dsimp only [M] at hMa; omega)
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, hf₂₀, hf₃₀, hf₁₂, hf₂₃, hf₁₃,
    hnf₁₂, hnf₂₃, hnf₁₃, hc₁, hc₂, hc₃, horder⟩ :=
    exists_rooted_tree_of_lastVisits ha hg hb (by omega) hka' hkg' hkb' h₁₂ h₂₃ h₁₃
  have hf : TreeSBtw f₁ f₂ f₃ := horder.mpr
    ((argCCW_iff_sbtw_latticeAngle (hka'.ne_zero ha.adj (by omega))
      (hkg'.ne_zero hg.adj (by omega)) (hkb'.ne_zero hb.adj (by omega))).mp hθ)
  exact (treeSBtw_congr_equal_tails hf₁ hf₂ hf₃ ha hg hb hf₂₀ hf₃₀ hga hba
    hf₁₂ hf₂₃ hf₁₃ hag hgb hab hnf₁₂ hnf₂₃ hnf₁₃ hag' hgb' hne hc₁ hc₂ hc₃).mp hf

end AhlbergHoffman.A2.PartA
