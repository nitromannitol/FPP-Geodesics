/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone

/-!
# Sites along the horizontal lattice

The geometry of the horizontal sites.
The next site after a site `a` of `S(ρ; ω)` is `a + x₁` for the sites `x_m` of `S(ρ; θ_a ω)`
(by covariance and the description of the sites), and a function with nonnegative increments between points of a window
(by the jump lower defect) is monotone on the window.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

variable {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H : ℝ}

/-- A site of `S(ρ; ω)` lies on the horizontal lattice. -/
theorem mem_horizLattice_of_mem_horizontalSet {ρ : Slope} {ω : Config} {y : Vertex}
    (h : y ∈ horizontalSet μ C J t₀ H 0 ρ ω) : y ∈ horizLattice H := by
  simpa only [sub_zero] using h.1

/-- The horizontal set from a lattice point `a` is the horizontal set from `0`. -/
theorem horizontalSet_eq_of_mem_horizLattice {a : Vertex} (ha : a ∈ horizLattice H) (ρ : Slope)
    (ω : Config) : horizontalSet μ C J t₀ H a ρ ω = horizontalSet μ C J t₀ H 0 ρ ω := by
  obtain ⟨k, rfl⟩ := ha
  ext y
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j + k, ?_⟩
    have h1 : y.1 - (ell H : ℤ) * k = (ell H : ℤ) * j := congrArg Prod.fst hj
    have h2 : y.2 - 0 = 0 := congrArg Prod.snd hj
    ext
    · simp only [sub_zero]; linarith
    · simpa using h2
  · rintro ⟨j, hj⟩
    refine ⟨j - k, ?_⟩
    have h1 : y.1 - 0 = (ell H : ℤ) * j := congrArg Prod.fst hj
    have h2 : y.2 - 0 = 0 := congrArg Prod.snd hj
    ext
    · simp only [Prod.fst_sub] at h1 ⊢; linarith
    · simpa using h2

/-- The structure of the next site: if `a ∈ S(ρ; ω)` and the sites of `S(ρ; θ_a ω)` are `x_m`
(`S(ρ; ω) = S(ρ; θ_a ω) + a`), then `a + x₁` lies in `S(ρ; ω)` on the same row, to the right of `a`,
and no site of `S(ρ; ω)` lies strictly between. -/
theorem next_site_structure {ρ : Slope} {ω ω' : Config} {a : Vertex} {x : ℤ → Vertex}
    (ha : a ∈ horizontalSet μ C J t₀ H 0 ρ ω)
    (hcov : horizontalSet μ C J t₀ H a ρ ω =
      (fun y : Vertex => y + a) '' horizontalSet μ C J t₀ H 0 ρ ω')
    (hen : IsOrderedEnumeration (horizontalSet μ C J t₀ H 0 ρ ω') x) :
    a + x 1 ∈ horizontalSet μ C J t₀ H 0 ρ ω ∧ a.1 < (a + x 1).1 ∧ (x 1).2 = 0 ∧
      ∀ y ∈ horizontalSet μ C J t₀ H 0 ρ ω, a.1 < y.1 → (a + x 1).1 ≤ y.1 := by
  have hS : horizontalSet μ C J t₀ H 0 ρ ω = (fun y : Vertex => y + a) '' range x := by
    rw [← horizontalSet_eq_of_mem_horizLattice (mem_horizLattice_of_mem_horizontalSet ha) ρ ω,
      hcov, ← hen.2.2]
  have hmono : StrictMono (fun m : ℤ => (x m).1) := strictMono_int_of_lt_succ hen.2.1
  have h01 : (0 : ℤ) < (x 1).1 := by
    have := hen.2.1 0
    rwa [hen.1] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hS]
    exact ⟨x 1, mem_range_self 1, add_comm _ _⟩
  · simp only [Prod.fst_add]
    omega
  · have h1 : x 1 ∈ horizontalSet μ C J t₀ H 0 ρ ω' := by
      rw [← hen.2.2]
      exact mem_range_self 1
    obtain ⟨k, hk⟩ := mem_horizLattice_of_mem_horizontalSet h1
    exact congrArg Prod.snd hk
  · intro y hy hay
    rw [hS] at hy
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hy
    have hk : (0 : ℤ) < (x k).1 := by
      simp only [Prod.fst_add] at hay
      omega
    have hk1 : (1 : ℤ) ≤ k := by
      by_contra h
      have hk0 : k ≤ 0 := by omega
      have h2 : (x k).1 ≤ (x 0).1 := hmono.monotone hk0
      rw [hen.1] at h2
      simp only [Prod.fst_zero] at h2
      omega
    have h3 : (x 1).1 ≤ (x k).1 := hmono.monotone hk1
    simp only [Prod.fst_add]
    omega

theorem two_le_ell_flux (H : ℝ) : 2 ≤ ell H := by
  unfold ell
  omega

/-- A site of `S(ρ; ω)` has cone height at most `H`. -/
theorem coneHeight_le_of_mem_horizontalSet {ρ : Slope} {ω : Config} {y : Vertex}
    (h : y ∈ horizontalSet μ C J t₀ H 0 ρ ω) : coneHeight C J ω y ≤ (H : EReal) :=
  h.2.1.1 y (by simp [mem_boxK, mem_cubeK])

/-- Nonnegative increment between two sites of a set `S ⊆ Λ` of sites of height at most `H₀`. -/
theorem nonneg_increment_of_sites {ch : Vertex → EReal} {Δ : Vertex → Vertex → ℝ}
    (hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
      ch x ≤ (H : EReal) → ch y ≤ (H : EReal) → 0 ≤ Δ x y)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) (S : Set Vertex) (hSlat : ∀ y ∈ S, y ∈ horizLattice H₀)
    (hSh : ∀ y ∈ S, ch y ≤ (H₀ : EReal)) {x y : Vertex} (hx : x ∈ S) (hy : y ∈ S)
    (hlt : x.1 < y.1) : 0 ≤ Δ x y := by
  have hell : (0 : ℤ) < (ell H₀ : ℤ) := by
    have := two_le_ell_flux H₀
    omega
  obtain ⟨k, hk⟩ := hSlat x hx
  obtain ⟨k', hk'⟩ := hSlat y hy
  have h1 : x.1 = (ell H₀ : ℤ) * k := congrArg Prod.fst hk
  have h2 : y.1 = (ell H₀ : ℤ) * k' := congrArg Prod.fst hk'
  have hkk : k < k' := by
    by_contra h
    have : k' ≤ k := by omega
    have := mul_le_mul_of_nonneg_left this hell.le
    omega
  have : (ell H₀ : ℤ) ≤ y.1 - x.1 := by
    have : (ell H₀ : ℤ) * (k' - k) ≥ (ell H₀ : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left (by omega) hell.le
    nlinarith
  have hy2 : y.2 = x.2 := by
    rw [congrArg Prod.snd hk, congrArg Prod.snd hk']
  exact hnn H₀ hH₀ x y hy2 this (hSh x hx) (hSh y hy)

/-- Nonnegative increments between two sites. -/
theorem nonneg_increment_sites {ch : Vertex → EReal} {Δ : Vertex → Vertex → ℝ}
    (hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
      ch x ≤ (H : EReal) → ch y ≤ (H : EReal) → 0 ≤ Δ x y)
    {H₀ : ℝ} (hH₀ : 1 ≤ H₀) (SS : Set ℤ) (hlat : ∀ t ∈ SS, ∃ k : ℤ, t = (ell H₀ : ℤ) * k)
    (hsh : ∀ t ∈ SS, ch (t, 0) ≤ (H₀ : EReal)) {u v : ℤ} (hu : u ∈ SS) (hv : v ∈ SS) (hlt : u < v) :
    0 ≤ Δ (u, 0) (v, 0) := by
  have hell : (0 : ℤ) < (ell H₀ : ℤ) := by
    have := two_le_ell_flux H₀
    omega
  obtain ⟨k, hk⟩ := hlat u hu
  obtain ⟨k', hk'⟩ := hlat v hv
  have hkk : k < k' := by
    by_contra h
    have : k' ≤ k := by omega
    have := mul_le_mul_of_nonneg_left this hell.le
    omega
  have : (ell H₀ : ℤ) ≤ v - u := by
    have : (ell H₀ : ℤ) * (k' - k) ≥ (ell H₀ : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left (by omega) hell.le
    nlinarith
  exact hnn H₀ hH₀ _ _ rfl this (hsh u hu) (hsh v hv)

/-- Nonnegative increments between the points of a window: `0`, `N` and the sites in `[L, N - L]`,
with `L = ℓ(H₁)`. The ends and the sites have cone height at most `H₁`, consecutive sites are at
distance at least `ℓ(H₀)` with cone height at most `H₀ ≤ H₁`. -/
theorem nonneg_increment_window {ch : Vertex → EReal} {Δ : Vertex → Vertex → ℝ}
    (hcoc : ∀ x y z, Δ x z = Δ x y + Δ y z)
    (hnn : ∀ H : ℝ, 1 ≤ H → ∀ x y : Vertex, y.2 = x.2 → (ell H : ℤ) ≤ y.1 - x.1 →
      ch x ≤ (H : EReal) → ch y ≤ (H : EReal) → 0 ≤ Δ x y)
    {H₀ H₁ : ℝ} (hH₀ : 1 ≤ H₀) (hH : H₀ ≤ H₁) (SS : Set ℤ)
    (hlat : ∀ t ∈ SS, ∃ k : ℤ, t = (ell H₀ : ℤ) * k) (hsh : ∀ t ∈ SS, ch (t, 0) ≤ (H₀ : EReal))
    (N : ℤ) (hN0 : ch ((0 : ℤ), (0 : ℤ)) ≤ (H₁ : EReal)) (hNN : ch (N, 0) ≤ (H₁ : EReal))
    (hL : (ell H₁ : ℤ) ≤ N) :
    ∀ u ∈ insert (0 : ℤ) (insert N {t | t ∈ SS ∧ (ell H₁ : ℤ) ≤ t ∧ t ≤ N - (ell H₁ : ℤ)}),
      ∀ v ∈ insert (0 : ℤ) (insert N {t | t ∈ SS ∧ (ell H₁ : ℤ) ≤ t ∧ t ≤ N - (ell H₁ : ℤ)}),
        u ≤ v → 0 ≤ Δ (u, 0) (v, 0) := by
  have hH₁ : 1 ≤ H₁ := hH₀.trans hH
  have hL0 : (0 : ℤ) ≤ (ell H₁ : ℤ) := by positivity
  have hcoe : ∀ t ∈ SS, ch (t, 0) ≤ (H₁ : EReal) := fun t ht =>
    (hsh t ht).trans (by exact_mod_cast hH)
  have hself : ∀ x, Δ x x = 0 := fun x => by
    have := hcoc x x x
    linarith
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | hlt
  · rw [hself]
  simp only [mem_insert_iff, mem_ofPred_eq] at hu hv
  rcases hu with hu0 | huN | ⟨huS, huL, huN⟩ <;> rcases hv with hv0 | hvN | ⟨hvS, hvL, hvN⟩
  · omega
  · subst hu0 hvN
    exact hnn H₁ hH₁ _ _ rfl (by show (ell H₁ : ℤ) ≤ v - 0; omega) hN0 hNN
  · subst hu0
    exact hnn H₁ hH₁ _ _ rfl (by show (ell H₁ : ℤ) ≤ v - 0; omega) hN0 (hcoe v hvS)
  · omega
  · omega
  · omega
  · omega
  · subst hvN
    exact hnn H₁ hH₁ _ _ rfl (by show (ell H₁ : ℤ) ≤ v - u; omega) (hcoe u huS) hNN
  · exact nonneg_increment_sites hnn hH₀ SS hlat hsh huS hvS hlt

end JumpFluxAux

end AhlbergHoffman.A2.PartF
