/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.NormExcessAuxTail
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.NormExcessAuxGeometry

/-!
# Near and far strips of the mean norm excess

Source: Part I, Section 3 (choice of M and D).

Let `s ≥ 1`, `M, D, G, l` natural numbers and `V` a lattice vector with `x(V) = D s` in the strip number `l`
(`r(V)` within `R s + 1` of `σ M s ± l ⌈(2R + 4) s⌉`).

* near strips (`l < G`, `M ≥ (2R + 5) G + R + 1`): `0 ≤ σ r(V) ≤ 2 M s`, so the one-sided estimate gives
  `μ(V) - F(V) ≤ ε' (2 M) s` (`excess_le_near`), provided `2 M ≤ δ D`;
* far strips (`l ≥ G`, `M < (2R + 5) G + R + 2`): the linear bound gives `μ(V) - F(V) ≤ C · 2 (2R + 5) (l + 1) s`
  (`excess_le_far`), `C = μ(e₂) + |a|`;

and `sum_weighted_le` bounds the weighted sums of the resulting numbers `ν_l`.
-/

@[expose] public section

open AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace AhlbergHoffman.Ordinary.NormExcessAux

theorem abs_sigma_mul_sub {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (r x : ℝ) :
    |σ * r - x| = |r - σ * x| := by
  rcases hσ with rfl | rfl
  · simp
  · rw [show (-1 : ℝ) * r - x = -(r - (-1) * x) by ring, abs_neg]

/-- **Near strips** (Part I, Section 3): for `l < G` the excess is at most `ε' (2 M) s`. -/
theorem excess_le_near {μ : Seminorm ℝ ℝ²} {b a σ R ε' δ : ℝ} (hR : 0 < R)
    (hσ : (σ = 1 ∧ a = R413.aRight μ b) ∨ (σ = -1 ∧ a = R413.aLeft μ b)) (hε' : 0 ≤ ε')
    (hδ' : ∀ q : ℝ², 0 < q 0 →
      (0 < q 1 - b * q 0 → q 1 - b * q 0 ≤ δ * q 0 →
        μ q - R413.suppFun μ b (R413.aRight μ b) q ≤ ε' * (q 1 - b * q 0)) ∧
      (q 1 - b * q 0 < 0 → -(q 1 - b * q 0) ≤ δ * q 0 →
        μ q - R413.suppFun μ b (R413.aLeft μ b) q ≤ ε' * (-(q 1 - b * q 0))))
    {s M D G l : ℕ} (hs : 1 ≤ s) (hlG : l < G) (hM : (2 * R + 5) * G + R + 1 ≤ M) (hD0 : 0 < D)
    (hD : 2 * (M : ℝ) ≤ δ * D) {V : ℤ × ℤ} (hV : V.1 = ((D * s : ℕ) : ℤ))
    (hstrip : |R413.rc b V - (σ * M * s + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1 ∨
      |R413.rc b V - (σ * M * s - ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1) :
    μ (AhlbergHoffman.toPlane V) - R413.linZ (μ (R413.dirVec b)) a b V ≤ ε' * (2 * M) * s := by
  have hσ' : σ = 1 ∨ σ = -1 := by rcases hσ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hDs : 0 < D * s := Nat.mul_pos hD0 hs
  have hVpos : 0 < V.1 := by rw [hV]; exact Int.natCast_pos.2 hDs
  have hVr : (V.1 : ℝ) = D * s := by rw [hV]; push_cast; ring
  have hsub := abs_sub_le_of_strip hR hs M l (σ := σ) hstrip
  have hlG' : (l : ℝ) + 1 ≤ G := by exact_mod_cast hlG
  have hprod := mul_le_mul_of_nonneg_right hlG' (by positivity : (0 : ℝ) ≤ 2 * R + 5)
  have hle : (l * (2 * R + 5) + R + 1) * s ≤ M * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs0
  have hsub' : |σ * R413.rc b V - M * s| ≤ M * s := by
    rw [abs_sigma_mul_sub hσ', ← mul_assoc]
    exact hsub.trans hle
  have hbd := abs_le.1 hsub'
  have h0 : 0 ≤ σ * R413.rc b V := by linarith [hbd.1]
  have h2 : σ * R413.rc b V ≤ 2 * M * s := by linarith [hbd.2]
  have hδV : σ * R413.rc b V ≤ δ * V.1 := by
    rw [hVr]
    calc σ * R413.rc b V ≤ 2 * M * s := h2
      _ ≤ δ * D * s := mul_le_mul_of_nonneg_right hD hs0
      _ = δ * (D * s) := by ring
  have hex := excess_le_of_slope μ b a σ hσ hδ' hVpos h0 hδV
  calc μ (AhlbergHoffman.toPlane V) - R413.linZ (μ (R413.dirVec b)) a b V
      ≤ ε' * (σ * R413.rc b V) := hex
    _ ≤ ε' * (2 * M * s) := mul_le_mul_of_nonneg_left h2 hε'
    _ = ε' * (2 * M) * s := by ring

/-- **Far strips** (Part I, Section 3): for `l ≥ G` the linear bound gives
`μ(V) - F(V) ≤ (μ(e₂) + |a|) · 2 (2R + 5) (l + 1) s`. -/
theorem excess_le_far {μ : Seminorm ℝ ℝ²} {b a σ R : ℝ} (hR : 0 < R) (hσ : σ = 1 ∨ σ = -1)
    {s M D G l : ℕ} (hs : 1 ≤ s) (hGl : G ≤ l) (hM : (M : ℝ) < (2 * R + 5) * G + R + 1 + 1)
    (hD0 : 0 < D) {V : ℤ × ℤ} (hV : V.1 = ((D * s : ℕ) : ℤ))
    (hstrip : |R413.rc b V - (σ * M * s + ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1 ∨
      |R413.rc b V - (σ * M * s - ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ))| ≤ R * s + 1) :
    μ (AhlbergHoffman.toPlane V) - R413.linZ (μ (R413.dirVec b)) a b V ≤
      (μ e1 + |a|) * (2 * (2 * R + 5)) * (l + 1) * s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hDs : 0 < D * s := Nat.mul_pos hD0 hs
  have hVpos : 0 < V.1 := by rw [hV]; exact Int.natCast_pos.2 hDs
  have hsub := abs_sub_le_of_strip hR hs M l (σ := σ) hstrip
  have hGl' : (G : ℝ) ≤ l := by exact_mod_cast hGl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlin := excess_le_linear μ b a (V := V) hVpos.le
  have hC0 : 0 ≤ μ e1 + |a| := add_nonneg (apply_nonneg _ _) (abs_nonneg _)
  have h1 : |R413.rc b V| ≤ |R413.rc b V - σ * M * s| + |σ * M * s| := by
    have := abs_add_le (R413.rc b V - σ * M * s) (σ * M * s)
    rwa [sub_add_cancel] at this
  have habs : |σ| = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have h2 : |σ * M * s| = M * s := by
    rw [abs_mul, abs_mul, habs, one_mul, abs_of_nonneg (Nat.cast_nonneg M), abs_of_nonneg hs0]
  have hprod := mul_le_mul_of_nonneg_right hGl' (by positivity : (0 : ℝ) ≤ 2 * R + 5)
  have h3 : (M : ℝ) * s ≤ ((2 * R + 5) * l + R + 2) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs0
  have h4 : |R413.rc b V| ≤ ((2 * R + 5) * l + R + 2) * s + (l * (2 * R + 5) + R + 1) * s := by
    linarith
  have h5 : |R413.rc b V| ≤ 2 * (2 * R + 5) * (l + 1) * s := by
    have : ((2 * R + 5) * l + R + 2) * s + (l * (2 * R + 5) + R + 1) * s ≤
        2 * (2 * R + 5) * (l + 1) * s := by
      have : (2 * R + 3) * s ≤ (2 * (2 * R + 5)) * s :=
        mul_le_mul_of_nonneg_right (by linarith) hs0
      linarith
    linarith
  calc μ (AhlbergHoffman.toPlane V) - R413.linZ (μ (R413.dirVec b)) a b V
      ≤ (μ e1 + |a|) * |R413.rc b V| := hlin
    _ ≤ (μ e1 + |a|) * (2 * (2 * R + 5) * (l + 1) * s) := mul_le_mul_of_nonneg_left h5 hC0
    _ = (μ e1 + |a|) * (2 * (2 * R + 5)) * (l + 1) * s := by ring

/-- **The weighted sums** (Part I, Section 3): with `ν_l = ε₁ s` for `l < G` and `ν_l = K (l + 1) s` for `l ≥ G`,
`ε₁ = ε / (2 (G + 1))`, and `G` from the geometric tail, `∑_{l<L} q^l ν_l ≤ ε s`. -/
theorem sum_weighted_le {q ε ε₁ K : ℝ} {G s : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε)
    (hK : 0 ≤ K) (hε₁ : ε₁ = ε / (2 * (G + 1)))
    (hG : ∀ L : ℕ, ∑ l ∈ Finset.range L, (if G ≤ l then q ^ l * ((l : ℝ) + 1) else 0) ≤
      ε / (2 * (K + 1))) (L : ℕ) :
    ∑ l ∈ Finset.range L, q ^ l * (if l < G then ε₁ * (s : ℝ) else K * (l + 1) * s) ≤ ε * s := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hsplit : ∀ l : ℕ, q ^ l * (if l < G then ε₁ * (s : ℝ) else K * (l + 1) * s) =
      (if l < G then q ^ l * (ε₁ * s) else 0) +
        K * s * (if G ≤ l then q ^ l * ((l : ℝ) + 1) else 0) := by
    intro l
    by_cases h : l < G
    · simp [h, not_le.2 h]
    · simp only [h, ite_false, not_lt.1 h, ite_true]
      ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : ∑ l ∈ Finset.range L, (if l < G then q ^ l * (ε₁ * s) else 0) ≤ G * (ε₁ * s) := by
    rw [← Finset.sum_filter]
    calc ∑ l ∈ (Finset.range L).filter (fun l => l < G), q ^ l * (ε₁ * s)
        ≤ ∑ l ∈ Finset.range G, q ^ l * (ε₁ * s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => by positivity
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
          exact hl.2
      _ ≤ ∑ l ∈ Finset.range G, (ε₁ * s) := by
          refine Finset.sum_le_sum fun l _ => ?_
          calc q ^ l * (ε₁ * s) ≤ 1 * (ε₁ * s) :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le) (by positivity)
            _ = ε₁ * s := one_mul _
      _ = G * (ε₁ * s) := by simp
  have hB := hG L
  have hA' : (G : ℝ) * (ε₁ * s) ≤ ε * s / 2 := by
    rw [hε₁]
    have : (G : ℝ) / (G + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (G : ℝ) * (ε / (2 * (G + 1)) * s) = ((G : ℝ) / (G + 1)) * (ε * s / 2) := by
          field_simp
      _ ≤ 1 * (ε * s / 2) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε * s / 2 := one_mul _
  have hB' : K * s * (∑ l ∈ Finset.range L, if G ≤ l then q ^ l * ((l : ℝ) + 1) else 0) ≤
      ε * s / 2 := by
    calc K * s * (∑ l ∈ Finset.range L, if G ≤ l then q ^ l * ((l : ℝ) + 1) else 0)
        ≤ K * s * (ε / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = (K / (K + 1)) * (ε * s / 2) := by field_simp
      _ ≤ 1 * (ε * s / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith
      _ = ε * s / 2 := one_mul _
  linarith

end AhlbergHoffman.Ordinary.NormExcessAux
