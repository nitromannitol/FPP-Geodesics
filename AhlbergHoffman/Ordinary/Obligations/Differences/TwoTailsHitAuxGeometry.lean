/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Geometry.Slope

/-!
# The line formed by two tails in disjoint slope cones

Two injective lattice paths from a common site, eventually in slope cones `[θ₁, θ₂]` and `[θ₃, θ₄]`
with `θ₂ < θ₃`, have finitely many common sites. The tails after the last common site form a
proper simple line (`exists_line_sides`), with the remote sites outside `[θ₁, θ₄]` on its left and
the remote sites strictly between the cones on its right. Hence every lattice walk from such a
left site to such a right site visits a site of one of the two paths (`exists_mem_support_of_tails`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Ordinary.TwoTailsHitAux

theorem not_mem_both_cones {θ₁ θ₂ θ₃ θ₄ : ℝ} (h23 : θ₂ < θ₃) {x : ℤ × ℤ}
    (h1 : x ∈ Planar.slopeCone θ₁ θ₂) (h2 : x ∈ Planar.slopeCone θ₃ θ₄) : False := by
  obtain ⟨hs, -, hb⟩ := h1
  obtain ⟨-, hc, -⟩ := h2
  have hs' : (0 : ℝ) < x.1 := by exact_mod_cast hs
  nlinarith

/-- Only finitely many sites of the first path lie on the second. -/
theorem finite_common_indices {a b : ℕ → ℤ × ℤ} (ha : Function.Injective a)
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (h23 : θ₂ < θ₃) (hac : ∀ᶠ k in atTop, a k ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, b k ∈ Planar.slopeCone θ₃ θ₄) :
    {i : ℕ | ∃ j, a i = b j}.Finite := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hac
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hbc
  have hfin : (a ⁻¹' (b '' Set.Iio j₀)).Finite :=
    ((Set.finite_Iio j₀).image b).preimage ha.injOn
  refine ((Set.finite_Iio i₀).union hfin).subset ?_
  rintro i ⟨j, hij⟩
  by_cases hi : i < i₀
  · exact Or.inl hi
  · right
    refine ⟨j, ?_, hij.symm⟩
    by_contra hj
    exact not_mem_both_cones h23 (hi₀ i (not_lt.1 hi)) (hij ▸ hj₀ j (not_lt.1 hj))

/-- The last common site of two such paths. -/
theorem exists_last_common {a b : ℕ → ℤ × ℤ} (ha : Function.Injective a) (h0 : a 0 = b 0)
    {θ₁ θ₂ θ₃ θ₄ : ℝ} (h23 : θ₂ < θ₃) (hac : ∀ᶠ k in atTop, a k ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, b k ∈ Planar.slopeCone θ₃ θ₄) :
    ∃ N M : ℕ, a N = b M ∧ ∀ i j, a i = b j → i ≤ N := by
  have hfin := finite_common_indices ha h23 hac hbc
  have hne : {i : ℕ | ∃ j, a i = b j}.Nonempty := ⟨0, 0, h0⟩
  have hbdd := hfin.bddAbove
  obtain ⟨M, hM⟩ := Nat.sSup_mem hne hbdd
  exact ⟨sSup _, M, hM, fun i j hij => le_csSup hbdd ⟨j, hij⟩⟩

theorem lineOfRays_neg_eventually {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (a k)) :
    ∀ᶠ n : ℕ in atTop, p (Planar.lineOfRays a b (-(n : ℤ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  rw [Planar.lineOfRays_neg a b (by omega)]
  exact hN _ (by omega)

theorem lineOfRays_pos_eventually {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (b k)) :
    ∀ᶠ n : ℕ in atTop, p (Planar.lineOfRays a b (n : ℤ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Planar.lineOfRays_natCast]
  exact hN _ (by omega)

theorem lineOfRays_eventually_atBot {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (a k)) : ∀ᶠ n in atBot, p (Planar.lineOfRays a b n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lineOfRays_neg_eventually (b := b) h)
  filter_upwards [eventually_le_atBot (-(N : ℤ))] with n hn
  have := hN n.natAbs (by omega)
  rwa [show (-(n.natAbs : ℤ)) = n by omega] at this

theorem lineOfRays_eventually_atTop {a b : ℕ → ℤ × ℤ} {p : ℤ × ℤ → Prop}
    (h : ∀ᶠ k in atTop, p (b k)) : ∀ᶠ n in atTop, p (Planar.lineOfRays a b n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (lineOfRays_pos_eventually (a := a) h)
  filter_upwards [eventually_ge_atTop (N : ℤ)] with n hn
  have := hN n.toNat (by omega)
  rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this

theorem slopeCone_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    Planar.slopeCone a b ⊆ Planar.slopeCone a' b' := by
  rintro z ⟨h0, h1, h2⟩
  have h0' : (0 : ℝ) < z.1 := by exact_mod_cast h0
  exact ⟨h0, by nlinarith, by nlinarith⟩

theorem le_of_eventually_slopeCone {f : ℕ → ℤ × ℤ} {a b : ℝ}
    (h : ∀ᶠ n in atTop, f n ∈ Planar.slopeCone a b) : a ≤ b := by
  obtain ⟨n, h0, h1, h2⟩ := h.exists
  have h0' : (0 : ℝ) < (f n).1 := by exact_mod_cast h0
  nlinarith

/-- **The line of two tails.** Two injective lattice paths from a common site, eventually in the
disjoint slope cones `[θ₁, θ₂]` and `[θ₃, θ₄]`, determine a proper line in their union whose
remote left and right sides are as stated. -/
theorem exists_line_sides {a b : ℕ → ℤ × ℤ} (ha : Planar.IsRay Planar.squareLattice a)
    (hb : Planar.IsRay Planar.squareLattice b) (h0 : a 0 = b 0) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h23 : θ₂ < θ₃) (hac : ∀ᶠ k in atTop, a k ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, b k ∈ Planar.slopeCone θ₃ θ₄) :
    ∃ ℓ : ℤ → ℤ × ℤ, Planar.IsLine Planar.squareLattice ℓ ∧ Planar.ColumnFinite ℓ ∧
      Set.range ℓ ⊆ Set.range a ∪ Set.range b ∧
      (∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ |z.1| + |z.2| → z ∉ Planar.slopeCone θ₁ θ₄ →
        Planar.IsLeftOf ℓ z) ∧
      (∃ R : ℤ, ∀ z : ℤ × ℤ, R ≤ z.1 → θ₂ * z.1 < z.2 → (z.2 : ℝ) < θ₃ * z.1 →
        Planar.IsRightOf ℓ z) := by
  obtain ⟨N, M, hNM, hmax⟩ := exists_last_common ha.injective h0 h23 hac hbc
  set a' : ℕ → ℤ × ℤ := fun k => a (N + k) with ha'def
  set b' : ℕ → ℤ × ℤ := fun k => b (M + k) with hb'def
  have ha' : Planar.IsRay Planar.squareLattice a' :=
    ⟨fun k => ha.adj (N + k), fun x y h => by have := ha.injective h; omega⟩
  have hb' : Planar.IsRay Planar.squareLattice b' :=
    ⟨fun k => hb.adj (M + k), fun x y h => by have := hb.injective h; omega⟩
  have h0' : a' 0 = b' 0 := by simpa [a', b'] using hNM
  have hTree : Planar.TreeLike a' b' := by
    intro i j hij
    have hi : i = 0 := by have := hmax (N + i) (M + j) hij; omega
    subst hi
    have hj : j = 0 := by
      have h1 : b (M + j) = b (M + 0) := hij.symm.trans h0'
      have := hb.injective h1
      omega
    subst hj
    exact ⟨rfl, fun k hk => by
      have : k = 0 := by omega
      subst this; exact h0'⟩
  have hne : a' ≠ b' := by
    intro h
    have := hmax (N + 1) (M + 1) (congrFun h 1)
    omega
  have hL := Planar.isLine_lineOfRays ha' hb' h0' hTree hne
  have hac' : ∀ᶠ k in atTop, a' k ∈ Planar.slopeCone θ₁ θ₂ := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hac
    exact eventually_atTop.2 ⟨K, fun k hk => hK (N + k) (by omega)⟩
  have hbc' : ∀ᶠ k in atTop, b' k ∈ Planar.slopeCone θ₃ θ₄ := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hbc
    exact eventually_atTop.2 ⟨K, fun k hk => hK (M + k) (by omega)⟩
  have h12 : θ₁ ≤ θ₂ := le_of_eventually_slopeCone hac'
  have h34 : θ₃ ≤ θ₄ := le_of_eventually_slopeCone hbc'
  have hrayneg : Planar.IsRay Planar.squareLattice
      (fun n : ℕ => Planar.lineOfRays a' b' (-(n : ℤ))) := by
    refine ⟨fun n => ?_, fun m n hmn => ?_⟩
    · have := hL.adj (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at this
      push_cast
      exact this.symm
    · have := hL.injective hmn
      omega
  have hraypos : Planar.IsRay Planar.squareLattice
      (fun n : ℕ => Planar.lineOfRays a' b' (n : ℤ)) := by
    refine ⟨fun n => by push_cast; exact hL.adj n, fun m n hmn => ?_⟩
    have := hL.injective hmn
    omega
  have hneg := lineOfRays_neg_eventually (b := b') hac'
  have hposc := lineOfRays_pos_eventually (a := a') hbc'
  have hcf : Planar.ColumnFinite (Planar.lineOfRays a' b') :=
    Planar.columnFinite_of_tendsto
      (Planar.tendsto_fst_of_eventually_mem_slopeCone hrayneg.injective hneg)
      (Planar.tendsto_fst_of_eventually_mem_slopeCone hraypos.injective hposc)
  have hsub : Set.range (Planar.lineOfRays a' b') ⊆ Set.range a ∪ Set.range b := by
    intro x hx
    rcases Planar.range_lineOfRays_subset a' b' hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ⟨N + k, rfl⟩
    · exact Or.inr ⟨M + k, rfl⟩
  refine ⟨Planar.lineOfRays a' b', hL, hcf, hsub, ?_,
    Planar.exists_isRightOf_of_slopeCone hL (lineOfRays_eventually_atBot hac')
      (lineOfRays_eventually_atTop hbc')⟩
  have hac'' : ∀ᶠ k in atTop, a' k ∈ Planar.slopeCone θ₁ θ₄ :=
    hac'.mono fun k hk => slopeCone_mono le_rfl (by linarith) hk
  have hbc'' : ∀ᶠ k in atTop, b' k ∈ Planar.slopeCone θ₁ θ₄ :=
    hbc'.mono fun k hk => slopeCone_mono (by linarith) le_rfl hk
  exact Planar.exists_isLeftOf_of_slopeCone hL (lineOfRays_eventually_atBot hac'')
    (lineOfRays_eventually_atTop hbc'')
    (R418.eventuallyBelow_of_slopeCone hrayneg hraypos h23 hneg hposc)

/-- **A walk from a remote left site to a remote right site meets one of the two tails.** -/
theorem exists_mem_support_of_tails {a b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hb : Planar.IsRay Planar.squareLattice b)
    (h0 : a 0 = b 0) {θ₁ θ₂ θ₃ θ₄ : ℝ} (h23 : θ₂ < θ₃)
    (hac : ∀ᶠ k in atTop, a k ∈ Planar.slopeCone θ₁ θ₂)
    (hbc : ∀ᶠ k in atTop, b k ∈ Planar.slopeCone θ₃ θ₄) :
    ∃ R : ℤ, ∀ x y : ℤ × ℤ, R ≤ |x.1| + |x.2| → x ∉ Planar.slopeCone θ₁ θ₄ → R ≤ y.1 →
      θ₂ * y.1 < y.2 → (y.2 : ℝ) < θ₃ * y.1 →
      ∀ W : Planar.squareLattice.Walk x y, ∃ v ∈ W.support, v ∈ Set.range a ∨ v ∈ Set.range b := by
  obtain ⟨ℓ, hL, hcf, hsub, ⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := exists_line_sides ha hb h0 h23 hac hbc
  refine ⟨max R₁ R₂, fun x y hx hxc hy hy1 hy2 W => ?_⟩
  have hxl : Planar.IsLeftOf ℓ x := hR₁ x (le_trans (le_max_left _ _) hx) hxc
  have hyr : Planar.IsRightOf ℓ y := hR₂ y (le_trans (le_max_right _ _) hy) hy1 hy2
  obtain ⟨v, hv, hvℓ⟩ := Planar.exists_mem_range_of_isLeftOf_of_isRightOf hL hcf hxl hyr W
  exact ⟨v, hv, hsub hvℓ⟩

end AhlbergHoffman.Ordinary.TwoTailsHitAux
