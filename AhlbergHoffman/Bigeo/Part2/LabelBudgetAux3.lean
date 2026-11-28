/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux
public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux2

/-!
# Label budget helpers: the pathwise bound

On a configuration carrying two coalescing families of rays with labels `α` and `-β`, the gain bound between
consecutive marks gives `b m_N ≤ (w l + ε) N + C`.
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418 AhlbergHoffman.Bigeo

namespace AhlbergHoffman.Bigeo.Part2.LabelBudget

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

theorem pathwise_count_bound (α β : Plane →L[ℝ] ℝ) (hαβ : J.r α < J.r β) (ω : Config)
    (Ga Gb : ℤ × ℤ → ℕ → ℤ × ℤ) (hGa : ∀ x, Ga x ∈ rays ω x ∧ BusemannLinearTo ω (Ga x) α)
    (hGb : ∀ x, Gb x ∈ rays ω x ∧ BusemannLinearTo ω (Gb x) (-β))
    (hca : ∀ x y, Coalesce (Ga x) (Ga y)) (hcb : ∀ x y, Coalesce (Gb x) (Gb y)) (l : ℕ)
    (hl : 1 ≤ l) (b : ℝ) (hb : 0 < b) (M : ℤ → Prop)
    (hcons : ∀ m m' : ℤ, m < m' → M m → M m' → (∀ i : ℤ, m < i → i < m' → ¬ M i) →
      GainBound ω α β (J.site (m' * l)) (J.site (m * l)) b) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, b * (cnt M N : ℝ) ≤ ((J.r β - J.r α) * l + ε) * N + C := by
  obtain ⟨Ba, hBa, hlinA⟩ := (hGa 0).2
  obtain ⟨Bb, hBb, hlinB⟩ := (hGb 0).2
  have hBaAll : ∀ x, IsBusemann ω (Ga x) Ba := fun x => IsBusemann.of_coalesce hBa (hca 0 x)
  have hBbAll : ∀ x, IsBusemann ω (Gb x) Bb := fun x => IsBusemann.of_coalesce hBb (hcb 0 x)
  let a : ℤ → ℝ := fun m => Ba 0 (J.site (m * l)) + Bb 0 (J.site (m * l))
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hv : 0 ≤ (J.r β - J.r α) * l := by
    have := sub_pos.2 hαβ
    positivity
  refine count_bound M a b _ hb hv ?_ ?_ ε hε
  · intro m m' hmm' hm hm' hbet
    have h := hcons m m' hmm' hm hm' hbet (Ga _) (hGa _).1 (hGa _).2 (Gb _) (hGb _).1 (hGb _).2 Ba Bb
      (hBaAll _) (hBbAll _)
    have e1 := isBusemann_add hBa 0 (J.site (m' * l)) (J.site (m * l))
    have e2 := isBusemann_add hBb 0 (J.site (m' * l)) (J.site (m * l))
    simp only [a]
    linarith
  · intro δ hδ
    have hA := busemann_site J hBa (hGa 0).2 l hl (δ / 2) (by positivity)
    have hB := busemann_site J hBb (hGb 0).2 l hl (δ / 2) (by positivity)
    filter_upwards [hA, hB] with m hmA hmB
    have hr : J.r (-β) = - J.r β := by simp [Chart.r]
    rw [hr] at hmB
    simp only [a]
    rw [abs_le] at hmA hmB ⊢
    constructor <;> nlinarith [hmA.1, hmA.2, hmB.1, hmB.2]
end AhlbergHoffman.Bigeo.Part2.LabelBudget
