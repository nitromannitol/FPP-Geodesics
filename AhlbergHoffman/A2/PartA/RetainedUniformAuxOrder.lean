/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# Consecutive finite brackets for a supporting functional

The chart is cut at the functional being bracketed. Its first and last finite
elements give the bracket, including an arc crossing any previously chosen cut.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

/-- A supporting functional outside a finite set with two distinct elements has
a consecutive circular bracket. Every remaining finite element is on the exterior arc. -/
theorem exists_consecutive_slope_bracket {μ : PlaneNorm}
    (S : Finset (Plane →L[ℝ] ℝ)) (hS : ∀ s ∈ S, IsSupporting μ s)
    {p q : Plane →L[ℝ] ℝ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) (hrS : r ∉ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ SlopeCCW a r b ∧
      (∀ c ∈ S, ¬ SlopeCCW a c b) ∧
      ∀ c ∈ S, c ≠ a → c ≠ b → SlopeCCW b c a := by
  have hne : S.Nonempty := ⟨p, hp⟩
  have hrr : ∀ s ∈ S, r ≠ s := fun s hs he => hrS (he ▸ hs)
  obtain ⟨b, hb, hfirst⟩ := exists_finset_min_of_trans
    (fun a b => SlopeCCW r a b)
    (fun a ho => (slopeCCW_pairwise_ne ho).2.1 rfl)
    (fun _ _ _ h₁ h₂ => slopeCCW_trans h₁ h₂) S hne
  obtain ⟨a, ha, hlast⟩ := exists_finset_min_of_trans
    (fun a b => SlopeCCW r b a)
    (fun a ho => (slopeCCW_pairwise_ne ho).2.1 rfl)
    (fun _ _ _ h₁ h₂ => slopeCCW_trans h₂ h₁) S hne
  have hab : a ≠ b := by
    intro he
    have hall : ∀ s ∈ S, s = a := by
      intro s hs
      by_contra hsa
      rcases slopeCCW_or_slopeCCW_of_supporting hr (hS a ha) (hS s hs)
          (hrr a ha) (Ne.symm hsa) (hrr s hs) with ho | ho
      · exact hlast s hs ho
      · exact hfirst s hs (he ▸ ho)
    exact hpq ((hall p hp).trans (hall q hq).symm)
  have harb : SlopeCCW a r b := by
    rcases slopeCCW_or_slopeCCW_of_supporting hr (hS a ha) (hS b hb)
        (hrr a ha) hab (hrr b hb) with ho | ho
    · exact (hlast b hb ho).elim
    · exact ho.rotate.rotate
  have hout : ∀ c ∈ S, c ≠ a → c ≠ b → SlopeCCW b c a := by
    intro c hc hca hcb
    have hrbc : SlopeCCW r b c := by
      rcases slopeCCW_or_slopeCCW_of_supporting hr (hS b hb) (hS c hc)
          (hrr b hb) hcb.symm (hrr c hc) with ho | ho
      · exact ho
      · exact (hfirst c hc ho).elim
    have hrca : SlopeCCW r c a := by
      rcases slopeCCW_or_slopeCCW_of_supporting hr (hS c hc) (hS a ha)
          (hrr c hc) hca (hrr a ha) with ho | ho
      · exact ho
      · exact (hlast c hc ho).elim
    exact (slopeCCW_trans hrca.rotate hrbc.rotate.rotate).rotate.rotate
  refine ⟨a, ha, b, hb, hab, harb, ?_, hout⟩
  intro c hc ho
  obtain ⟨hac, hcb, _⟩ := slopeCCW_pairwise_ne ho
  exact (hout c hc hac.symm hcb).not_swap ho.rotate.rotate

end AhlbergHoffman.A2.PartA
