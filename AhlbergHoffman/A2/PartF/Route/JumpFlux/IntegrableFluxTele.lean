/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableSites
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableTelescope

/-!
# The telescoping inequality for one slope

The deterministic core for one slope
`ρ`. The `ρ`-summands `F m` of `g_K(θ_{m ℓ e₁} ω)`, `m` in the window, are nonnegative and each nonzero
one is bounded by the increment `(B_{ρ+} - B_{ρ-})(a, a')` between the site `a = m ℓ e₁` and the next site
`a'` (to the right at distance at most `K`); the increments over consecutive sites in the window telescope
to at most `(B_{ρ+} - B_{ρ-})(0, N e₁)`, by monotonicity of `(B_{ρ+} - B_{ρ-})(0, ·)` on the window.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

/-- The window sum of the `ρ`-summands is at most the total increment of `(B_{ρ+} - B_{ρ-})(0, ·)`. -/
theorem sum_summands_le {ch : Vertex → EReal} {Δ : Vertex → Vertex → ℝ}
    (hcoc : ∀ x y z, Δ x z = Δ x y + Δ y z)
    (hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
      ch x ≤ (H : EReal) → ch y ≤ (H : EReal) → 0 ≤ Δ x y)
    {H₀ H₁ : ℝ} (hH₀ : 1 ≤ H₀) (hH : H₀ ≤ H₁) (S : Set Vertex)
    (hSlat : ∀ y ∈ S, y ∈ horizLattice H₀) (hSh : ∀ y ∈ S, ch y ≤ (H₀ : EReal))
    (K M : ℕ) (hM : 2 * ell H₁ + K < ell H₀ * M)
    (h0 : ch ((0 : ℤ), (0 : ℤ)) ≤ (H₁ : EReal))
    (hN : ch (((ell H₀ : ℤ) * (M : ℤ), 0)) ≤ (H₁ : EReal)) (F : ℕ → ℝ)
    (hF : ∀ m : ℕ, ⌈((ell H₁ : ℕ) : ℝ) / ((ell H₀ : ℕ) : ℝ)⌉₊ ≤ m →
      m ≤ M - ⌈(((ell H₁ : ℕ) : ℝ) + K) / ((ell H₀ : ℕ) : ℝ)⌉₊ →
        0 ≤ F m ∧ (F m ≠ 0 → (((ell H₀ : ℤ) * (m : ℤ), (0 : ℤ)) ∈ S ∧
          ∃ a' ∈ S, (ell H₀ : ℤ) * (m : ℤ) < a'.1 ∧ a'.2 = 0 ∧
            a'.1 - (ell H₀ : ℤ) * (m : ℤ) ≤ K ∧
            (∀ y ∈ S, (ell H₀ : ℤ) * (m : ℤ) < y.1 → a'.1 ≤ y.1) ∧
            F m ≤ Δ (((ell H₀ : ℤ) * (m : ℤ), (0 : ℤ))) a'))) :
    ∑ m ∈ Finset.Icc ⌈((ell H₁ : ℕ) : ℝ) / ((ell H₀ : ℕ) : ℝ)⌉₊
        (M - ⌈(((ell H₁ : ℕ) : ℝ) + K) / ((ell H₀ : ℕ) : ℝ)⌉₊), F m ≤
      Δ 0 (((ell H₀ : ℤ) * (M : ℤ), 0)) := by
  classical
  set ℓ : ℕ := ell H₀ with hℓ
  set L : ℕ := ell H₁ with hL
  have hℓpos : 0 < ℓ := by
    have := two_le_ell_flux H₀
    omega
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
  set m₀ : ℕ := ⌈((L : ℕ) : ℝ) / ((ℓ : ℕ) : ℝ)⌉₊ with hm₀
  set c : ℕ := ⌈(((L : ℕ) : ℝ) + K) / ((ℓ : ℕ) : ℝ)⌉₊ with hc
  have hLK : L + K ≤ ℓ * M := by omega
  have hcM : c ≤ M := by
    rw [hc, Nat.ceil_le, div_le_iff₀ hℓR]
    have : ((L + K : ℕ) : ℝ) ≤ ((ℓ * M : ℕ) : ℝ) := by exact_mod_cast hLK
    push_cast at this
    linarith
  have hm0 : ∀ m : ℕ, m₀ ≤ m → L ≤ ℓ * m := by
    intro m hm
    have h1 : ((L : ℕ) : ℝ) / ((ℓ : ℕ) : ℝ) ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hℓR] at h1
    have : (L : ℝ) ≤ ((ℓ * m : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hcge : L + K ≤ ℓ * c := by
    have h1 : (((L : ℕ) : ℝ) + K) / ((ℓ : ℕ) : ℝ) ≤ c := Nat.le_ceil _
    rw [div_le_iff₀ hℓR] at h1
    have : ((L + K : ℕ) : ℝ) ≤ ((ℓ * c : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hm1 : ∀ m : ℕ, m ≤ M - c → ℓ * m + (L + K) ≤ ℓ * M := by
    intro m hm
    have h1 : m + c ≤ M := by omega
    have h2 : ℓ * (m + c) ≤ ℓ * M := Nat.mul_le_mul_left ℓ h1
    rw [Nat.mul_add] at h2
    omega
  set SS : Set ℤ := {t | ((t, (0 : ℤ)) : Vertex) ∈ S} with hSS
  have hlat : ∀ t ∈ SS, ∃ k : ℤ, t = (ell H₀ : ℤ) * k := fun t ht => by
    obtain ⟨k, hk⟩ := hSlat _ ht
    exact ⟨k, congrArg Prod.fst hk⟩
  have hsh : ∀ t ∈ SS, ch (t, 0) ≤ (H₀ : EReal) := fun t ht => hSh _ ht
  set N : ℤ := (ℓ : ℤ) * (M : ℤ) with hNdef
  have hLN : (ell H₁ : ℤ) ≤ N := by
    have : L ≤ ℓ * M := by omega
    have h' : (L : ℤ) ≤ N := by
      rw [hNdef]
      exact_mod_cast this
    exact h'
  have hwin := nonneg_increment_window hcoc hnn hH₀ hH SS hlat hsh N h0 hN hLN
  set φ : ℤ → ℝ := fun t => Δ 0 (t, 0) with hφdef
  have hself : ∀ x, Δ x x = 0 := fun x => by
    have := hcoc x x x
    linarith
  have hφ : ∀ u v : ℤ, Δ (u, 0) (v, 0) = φ v - φ u := fun u v => by
    have := hcoc 0 (u, 0) (v, 0)
    simp only [hφdef]
    linarith
  set P : Set ℤ := insert (0 : ℤ) (insert N {t | t ∈ SS ∧ (ell H₁ : ℤ) ≤ t ∧ t ≤ N - (ell H₁ : ℤ)})
    with hP
  have hmono : ∀ u ∈ P, ∀ v ∈ P, u ≤ v → φ u ≤ φ v := fun u hu v hv huv => by
    have := hwin u hu v hv huv
    rw [hφ] at this
    linarith
  have h0P : (0 : ℤ) ∈ P := Set.mem_insert _ _
  have hNP : N ∈ P := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hex : ∀ m : ℕ, ∃ a' : Vertex, (m₀ ≤ m → m ≤ M - c → F m ≠ 0 →
      ((ℓ : ℤ) * (m : ℤ), (0 : ℤ)) ∈ S ∧ a' ∈ S ∧ (ℓ : ℤ) * (m : ℤ) < a'.1 ∧ a'.2 = 0 ∧
        a'.1 - (ℓ : ℤ) * (m : ℤ) ≤ K ∧ (∀ y ∈ S, (ℓ : ℤ) * (m : ℤ) < y.1 → a'.1 ≤ y.1) ∧
        F m ≤ Δ (((ℓ : ℤ) * (m : ℤ), (0 : ℤ))) a') := by
    intro m
    by_cases h : m₀ ≤ m ∧ m ≤ M - c ∧ F m ≠ 0
    · obtain ⟨hmS, a', h1, h2, h3, h4, h5, h6⟩ := (hF m h.1 h.2.1).2 h.2.2
      exact ⟨a', fun _ _ _ => ⟨hmS, h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose vv hvv using hex
  set s : Finset ℕ := (Finset.Icc m₀ (M - c)).filter (fun m => F m ≠ 0) with hs
  have hms : ∀ m ∈ s, m₀ ≤ m ∧ m ≤ M - c ∧ F m ≠ 0 := fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 h1
    exact ⟨h3, h4, h2⟩
  have hprop : ∀ m ∈ s, ((ℓ : ℤ) * (m : ℤ), (0 : ℤ)) ∈ S ∧ vv m ∈ S ∧
      (ℓ : ℤ) * (m : ℤ) < (vv m).1 ∧ (vv m).2 = 0 ∧ (vv m).1 - (ℓ : ℤ) * (m : ℤ) ≤ K ∧
      (∀ y ∈ S, (ℓ : ℤ) * (m : ℤ) < y.1 → (vv m).1 ≤ y.1) ∧
      F m ≤ Δ (((ℓ : ℤ) * (m : ℤ), (0 : ℤ))) (vv m) := fun m hm =>
    hvv m (hms m hm).1 (hms m hm).2.1 (hms m hm).2.2
  have hbounds : ∀ m ∈ s, (L : ℤ) ≤ (ℓ : ℤ) * (m : ℤ) ∧
      (ℓ : ℤ) * (m : ℤ) + ((L : ℤ) + K) ≤ N := fun m hm => by
    obtain ⟨h1, h2, -⟩ := hms m hm
    have e1 := hm0 m h1
    have e2 := hm1 m h2
    constructor
    · exact_mod_cast e1
    · rw [hNdef]
      exact_mod_cast e2
  have hu : ∀ m ∈ s, (ℓ : ℤ) * (m : ℤ) ∈ P ∧ 0 ≤ (ℓ : ℤ) * (m : ℤ) := fun m hm => by
    obtain ⟨h1, h2⟩ := hbounds m hm
    refine ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨(hprop m hm).1, ?_, ?_⟩), by positivity⟩
    · exact h1
    · linarith [(show (0 : ℤ) ≤ K from by positivity)]
  have hvmem : ∀ m ∈ s, (vv m).1 ∈ SS := fun m hm => by
    have h := (hprop m hm).2.1
    have e : vv m = ((vv m).1, (0 : ℤ)) := Prod.ext rfl (hprop m hm).2.2.2.1
    show (((vv m).1, (0 : ℤ)) : Vertex) ∈ S
    rw [← e]
    exact h
  have hv : ∀ m ∈ s, (vv m).1 ∈ P := fun m hm => by
    obtain ⟨h1, h2⟩ := hbounds m hm
    obtain ⟨-, -, h3, -, h4, -⟩ := hprop m hm
    refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hvmem m hm, ?_, ?_⟩)
    · linarith
    · linarith
  have huv : ∀ m ∈ s, (ℓ : ℤ) * (m : ℤ) ≤ (vv m).1 := fun m hm => (hprop m hm).2.2.1.le
  have hord : ∀ m ∈ s, ∀ m' ∈ s, m < m' → (vv m).1 ≤ (ℓ : ℤ) * (m' : ℤ) := by
    intro m hm m' hm' hmm'
    have hlt : (ℓ : ℤ) * (m : ℤ) < (ℓ : ℤ) * (m' : ℤ) := by
      have : (m : ℤ) < m' := by exact_mod_cast hmm'
      exact mul_lt_mul_of_pos_left this (by exact_mod_cast hℓpos)
    exact (hprop m hm).2.2.2.2.2.1 _ (hprop m' hm').1 hlt
  have hvN : ∀ m ∈ s, (vv m).1 ≤ N := fun m hm => by
    obtain ⟨h1, h2⟩ := hbounds m hm
    obtain ⟨-, -, -, -, h4, -⟩ := hprop m hm
    linarith [(show (0 : ℤ) ≤ L from by positivity)]
  have key := sum_increments_le hmono h0P s (fun m => (ℓ : ℤ) * (m : ℤ)) (fun m => (vv m).1) hu hv
    huv hord N hNP (by positivity) hvN
  calc ∑ m ∈ Finset.Icc m₀ (M - c), F m = ∑ m ∈ s, F m := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ m ∈ s, (φ (vv m).1 - φ ((ℓ : ℤ) * (m : ℤ))) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have h6 := (hprop m hm).2.2.2.2.2.2
      have e : vv m = ((vv m).1, (0 : ℤ)) := Prod.ext rfl (hprop m hm).2.2.2.1
      rw [e, hφ] at h6
      exact h6
    _ ≤ φ N - φ 0 := key
    _ = Δ 0 ((ℓ : ℤ) * (M : ℤ), 0) := by
      have := hself 0
      simp only [hφdef, hNdef]
      have e : ((0 : ℤ), (0 : ℤ)) = (0 : Vertex) := rfl
      rw [e, this]
      ring

end JumpFluxAux

end AhlbergHoffman.A2.PartF
