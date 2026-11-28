/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux6

/-!
# Helpers for the expected edge–label multiplicity: the gain bound for two consecutive marked edges (deterministic part)
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The pointwise statement of `gainBound_of_increase` for a pair of environments `X`, `Y`. -/
def GainStmt (J : Chart μ D₀) (α β : Plane →L[ℝ] ℝ) (X Y : Config) : Prop :=
  ∀ (k y : ℤ × ℤ) (R : ℕ) (Hp Hc b : ℝ), 1 ≤ R → 0 < b → J.x2 k = J.x2 y →
      J.x1 k < J.x1 y → (∀ e, X e ≤ Y e) →
      (∀ e : Edge, (∃ w ∈ (e : Sym2 (ℤ × ℤ)), (R : ℝ) < ‖w - k‖) → Y e = X e) →
      (∃ p : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic Y p ∧ p 0 = k ∧
        (∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm p) ρ) ∧
        (∀ n : ℕ, toPlane (upperArm p n) ∈ upperCone J k Hp) ∧
        (∀ n : ℕ, toPlane (lowerArm p n) ∈ lowerCone J k Hp) ∧
        ∃ i j : ℕ, (∀ n ≤ i, ‖upperArm p n - k‖ ≤ R) ∧ (∀ n ≤ j, ‖lowerArm p n - k‖ ≤ R) ∧
          b ≤ ∑ᶠ e ∈ segEdges (upperArm p) i ∪ segEdges (lowerArm p) j, ((Y e : ℝ) - X e)) →
      (∀ g ∈ rays X y, BusemannLinearTo X g α → ∀ n, toPlane (g n) ∈ upperCone J y Hc) →
      (∀ g ∈ rays X y, BusemannLinearTo X g (-β) → ∀ n, toPlane (g n) ∈ lowerCone J y Hc) →
      max ((R : ℝ) + (R + Hc) / J.s) ((Hp + Hc) / J.s) < J.x1 y - J.x1 k →
      GainBound X α β y k b

theorem pair_gain
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g)
    (J : Chart μ D₀) (α β : Plane →L[ℝ] ℝ) (hα : α ∈ J.arc) (hβ : β ∈ J.arc) {H : ℝ} (hH : 1 ≤ H)
    {a₀ b₀ : ℝ≥0} (hab : a₀ < b₀) {k k' y y' : ℤ × ℤ} {e1 e1' : Edge}
    (he1 : (e1 : Sym2 (ℤ × ℤ)) = s(k, k')) (he1' : (e1' : Sym2 (ℤ × ℤ)) = s(y, y'))
    (hk : grid.Adj k k') (hy : grid.Adj y y') (hkk' : ‖k' - k‖ ≤ 1)
    {X Y Y' : Config} (hXe1 : X e1 ≤ a₀) (hYe1 : b₀ ≤ Y e1) (hYeq : ∀ e, e ≠ e1 → Y e = X e)
    (hXe1' : X e1' ≤ a₀) (hYe1' : b₀ ≤ Y' e1') (hY'eq : ∀ e, e ≠ e1' → Y' e = X e)
    (hGain : GainStmt J α β X Y)
    (hexY : ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic Y g ∧ Traverses g e1 ∧
      ∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm g) ρ)
    (hconfY : Confined J Y k H)
    (hlabY : ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic Y g →
      ∃ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo Y (upperArm g) ρ ∧ BusemannLinearTo Y (lowerArm g) (-ρ))
    (hconfY1 : Confined J Y' y H) (hconfY2 : Confined J Y' y' H)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic X p)
    (hx : J.x2 k = J.x2 y) (hlt : J.x1 k < J.x1 y)
    (hsep : max ((1 : ℝ) + (1 + (H + 1 + J.s)) / J.s) ((H + (H + 1 + J.s)) / J.s) <
      J.x1 y - J.x1 k) :
    GainBound X α β y k (b₀ - a₀) := by
  have hb : (0 : ℝ) < (b₀ : ℝ) - a₀ := sub_pos.2 (by exact_mod_cast hab)
  have hle : ∀ e, X e ≤ Y e := by
    intro e
    by_cases h : e = e1
    · subst h; exact hXe1.trans (hab.le.trans hYe1)
    · rw [hYeq e h]
  have hle' : ∀ e, X e ≤ Y' e := by
    intro e
    by_cases h : e = e1'
    · subst h; exact hXe1'.trans (hab.le.trans hYe1')
    · rw [hY'eq e h]
  have hgain : (b₀ : ℝ) - a₀ ≤ (Y e1 : ℝ) - X e1 := by
    have h1 : (b₀ : ℝ) ≤ Y e1 := by exact_mod_cast hYe1
    have h2 : (X e1 : ℝ) ≤ a₀ := by exact_mod_cast hXe1
    linarith
  have hfar : ∀ e : Edge, (∃ w ∈ (e : Sym2 (ℤ × ℤ)), ((1 : ℕ) : ℝ) < ‖w - k‖) → Y e = X e := by
    rintro e ⟨w, hw, hlt1⟩
    apply hYeq
    rintro rfl
    rw [he1] at hw
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact absurd hlt1 (by simp)
    · exact absurd hkk' (by simpa using hlt1.not_ge)
  refine hGain k y 1 H (H + 1 + J.s) _ le_rfl hb hx hlt hle hfar ?_ ?_ ?_ (by simpa using hsep)
  · exact reindexed_bigeodesic he1 (by simpa using hkk') hconfY hlabY hgain hexY
  · intro g hg hl n
    have hz : ∀ z, (z = y ∨ z = y') → ∀ g : ℕ → ℤ × ℤ, g 0 = z → Function.Injective g →
        IsRay Y' g → BusemannLinearTo Y' g α → ∀ n, toPlane (g n) ∈ upperCone J z H := by
      intro z hz g hg0 hi hr hbl n
      rcases hz with rfl | rfl
      · exact hconfY1.1 g ⟨hg0, hr⟩ ⟨hi, hr, α, hα, hbl⟩ n
      · exact hconfY2.1 g ⟨hg0, hr⟩ ⟨hi, hr, α, hα, hbl⟩ n
    refine base_ray_confined h05 h07 hu (X := X) (Y := Y') hle' hy e1' he1'
      (fun e he => hY'eq e he) (fun z H' => upperCone J z H') H (H + 1 + J.s) α
      (upperCone_adj_subset J hy H) (upperCone_mono J y (by linarith [J.s_pos])) ?_ hz hg.1 hg.2 hl n
    simp only [mem_upperCone, sub_self, inner_zero_right, abs_zero, mul_zero, zero_sub]
    linarith [J.s_pos]
  · intro g hg hl n
    have hz : ∀ z, (z = y ∨ z = y') → ∀ g : ℕ → ℤ × ℤ, g 0 = z → Function.Injective g →
        IsRay Y' g → BusemannLinearTo Y' g (-β) → ∀ n, toPlane (g n) ∈ lowerCone J z H := by
      intro z hz g hg0 hi hr hbl n
      rcases hz with rfl | rfl
      · exact hconfY1.2 g ⟨hg0, hr⟩ ⟨hi, hr, β, hβ, hbl⟩ n
      · exact hconfY2.2 g ⟨hg0, hr⟩ ⟨hi, hr, β, hβ, hbl⟩ n
    refine base_ray_confined h05 h07 hu (X := X) (Y := Y') hle' hy e1' he1'
      (fun e he => hY'eq e he) (fun z H' => lowerCone J z H') H (H + 1 + J.s) (-β)
      (lowerCone_adj_subset J hy H) (lowerCone_mono J y (by linarith [J.s_pos])) ?_ hz hg.1 hg.2 hl n
    simp only [mem_lowerCone, sub_self, inner_zero_right, abs_zero, mul_zero, zero_sub, neg_zero]
    linarith [J.s_pos]

end AhlbergHoffman.Bigeo.Part2
