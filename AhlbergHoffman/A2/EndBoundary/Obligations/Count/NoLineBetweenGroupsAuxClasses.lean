/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.NoLineBetweenGroupsAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.NoLineBetweenGroupsAuxGeometry
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.CoalescingArms

/-! # Bounding marked row sites by the pairs of their end classes -/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Selected lines in two prescribed end groups have bounded marked indices on a transverse row. -/
theorem noLine_bddAbove_marks (ω : Config) (hω : IsMetricConfig ω)
    (q : ℤ → ℤ → ℤ × ℤ) (o τ : ℤ × ℤ) (hτ : τ ≠ 0) (M : Set ℤ)
    (hql : ∀ i ∈ M, q i 0 = o + i • τ ∧ IsBigeodesic ω (q i))
    (hf : ∀ i ∈ M, unitDir τ ∉ dir (fun k : ℕ => q i k))
    (hb : ∀ i ∈ M, unitDir τ ∉ dir (fun k : ℕ => q i (-(k : ℤ))))
    (h₁ : ∀ f : Fin 3 → ℤ, (∀ i, f i ∈ M) →
      ¬ (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q (f i) k) (fun k : ℕ => q (f j) k)))
    (h₂ : ∀ f : Fin 3 → ℤ, (∀ i, f i ∈ M) →
      ¬ (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q (f i) (-(k : ℤ)))
        (fun k : ℕ => q (f j) (-(k : ℤ))))) : BddAbove M := by
  let R₁ (i j : ℤ) := Coalesce (fun k : ℕ => q i k) (fun k : ℕ => q j k)
  let R₂ (i j : ℤ) := Coalesce (fun k : ℕ => q i (-(k : ℤ))) (fun k : ℕ => q j (-(k : ℤ)))
  have hs₁ : ∀ a b, R₁ a b → R₁ b a := fun _ _ => noLine_coalesce_symm
  have hs₂ : ∀ a b, R₂ a b → R₂ b a := fun _ _ => noLine_coalesce_symm
  apply noLine_bddAbove_of_two_relations M R₁ R₂ hs₁ hs₂
    (fun _ _ _ => noLine_coalesce_trans) (fun _ _ _ => noLine_coalesce_trans)
    (noLine_triple_or M R₁ hs₁ h₁) (noLine_triple_or M R₂ hs₂ h₂)
  intro c hc
  apply (noLine_bddAbove_row_visits (q c) o τ hτ (hf c hc) (hb c hc)).mono
  rintro i ⟨hi, hi₁, hi₂⟩
  have hr := EndBoundary.range_eq_of_coalescing_arms ω hω (q i) (q c)
    (hql i hi).2 (hql c hc).2 hi₁ hi₂
  rw [← hr]
  exact ⟨0, (hql i hi).1⟩

end AhlbergHoffman.A2.Prescribed
