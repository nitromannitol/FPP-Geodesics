/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Angles

/-!
# Replacing the third end without passing across an ordered pair
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartA

theorem cyc_replace_third {α : Type*} [LinearOrder α] {a b c d : α}
    (habd : Planar.Cyc a b d)
    (hcross : (Planar.Cyc a d c ∧ Planar.Cyc b d c) ∨
      (Planar.Cyc a c d ∧ Planar.Cyc b c d)) : Planar.Cyc a b c := by
  unfold Planar.Cyc at *
  grind

theorem argCCW_replace_third {a b c d : ℂ} (habd : ArgCCW a b d)
    (hcross : (ArgCCW a d c ∧ ArgCCW b d c) ∨
      (ArgCCW a c d ∧ ArgCCW b c d)) : ArgCCW a b c := by
  have hc : c ≠ 0 := by
    rcases hcross with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.2.2.1
    · exact h.2.1
  refine ⟨habd.1, habd.2.1, hc, cyc_replace_third habd.2.2.2 ?_⟩
  exact hcross.imp (fun h => ⟨h.1.2.2.2, h.2.2.2.2⟩)
    (fun h => ⟨h.1.2.2.2, h.2.2.2.2⟩)

theorem endsCCW_replace_third {a b c d : ℕ → ℤ × ℤ} (habd : EndsCCW a b d)
    (hcross : (EndsCCW a d c ∧ EndsCCW b d c) ∨
      (EndsCCW a c d ∧ EndsCCW b c d)) : EndsCCW a b c := by
  rcases hcross with ⟨hadc, hbdc⟩ | ⟨hacd, hbcd⟩
  · filter_upwards [habd, hadc, hbdc] with n hn₁ hn₂ hn₃
    obtain ⟨i, j, l, hi, hj, hl, ho₁⟩ := hn₁
    obtain ⟨i', l', k, hi', hl', hk, ho₂⟩ := hn₂
    obtain ⟨j', l'', k', hj', hl'', hk', ho₃⟩ := hn₃
    obtain rfl := hi.unique hi'
    obtain rfl := hj.unique hj'
    obtain rfl := hl.unique hl'
    obtain rfl := hl.unique hl''
    obtain rfl := hk.unique hk'
    exact ⟨i, j, k, hi, hj, hk, argCCW_replace_third ho₁ (Or.inl ⟨ho₂, ho₃⟩)⟩
  · filter_upwards [habd, hacd, hbcd] with n hn₁ hn₂ hn₃
    obtain ⟨i, j, l, hi, hj, hl, ho₁⟩ := hn₁
    obtain ⟨i', k, l', hi', hk, hl', ho₂⟩ := hn₂
    obtain ⟨j', k', l'', hj', hk', hl'', ho₃⟩ := hn₃
    obtain rfl := hi.unique hi'
    obtain rfl := hj.unique hj'
    obtain rfl := hl.unique hl'
    obtain rfl := hl.unique hl''
    obtain rfl := hk.unique hk'
    exact ⟨i, j, k, hi, hj, hk, argCCW_replace_third ho₁ (Or.inr ⟨ho₂, ho₃⟩)⟩

end AhlbergHoffman.A2.PartA
