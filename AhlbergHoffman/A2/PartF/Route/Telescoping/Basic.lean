/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.Shape.Basic
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# The first return along the horizontal lattice

The first return `y_I(x)` exists almost surely on `B_I(x)`.
`T = θ_{ℓe₁}` preserves the probability measure `P`, hence is conservative, and Poincaré recurrence applied to
`θ_x ω ∈ B_I(0)` for the countably many `x ∈ Λ` gives infinitely many returns; the first one is found by `Nat.find`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

theorem two_le_ell (H₀ : ℝ) : 2 ≤ ell H₀ := by
  unfold ell
  omega

theorem zero_mem_horizLattice (H₀ : ℝ) : (0 : Vertex) ∈ horizLattice H₀ :=
  ⟨0, by ext <;> simp⟩

theorem mem_horizLattice_mk (H₀ : ℝ) (k : ℤ) : (((ell H₀ : ℤ) * k, 0) : Vertex) ∈ horizLattice H₀ :=
  ⟨k, rfl⟩

/-- Covariance of the event family: `ω ∈ B x ↔ θ_x ω ∈ B 0` for `x ∈ Λ`. -/
theorem mem_iff_latticeShift_mem {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ}
    {B : Vertex → Set Config} (hB : IsBinEventFamily C J H₀ I B) {x : Vertex}
    (hx : x ∈ horizLattice H₀) {ω : Config} : ω ∈ B x ↔ latticeShift x ω ∈ B 0 := by
  rw [(hB x hx).2.2]
  rfl

theorem iterate_latticeShift (z : Vertex) (n : ℕ) (ω : Config) :
    (latticeShift z)^[n] ω = latticeShift (n • z) ω := by
  induction n generalizing ω with
  | zero => simp [latticeShift_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, latticeShift_latticeShift, succ_nsmul, add_comm z]

/-- The `n`-th iterate of `θ_{ℓe₁}` applied to `θ_{ℓk e₁} ω` is the shift by `ℓ(k + n) e₁`. -/
theorem iterate_ell_latticeShift (H₀ : ℝ) (k : ℤ) (n : ℕ) (ω : Config) :
    (latticeShift (((ell H₀ : ℤ), 0) : Vertex))^[n] (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω) =
      latticeShift (((ell H₀ : ℤ) * (k + n), 0) : Vertex) ω := by
  rw [iterate_latticeShift, latticeShift_latticeShift]
  congr 1
  ext <;> simp
  ring

theorem measurePreserving_latticeShift {P : Measure Config} (hP : AssumptionA2 P) (z : Vertex) :
    MeasurePreserving (latticeShift z) P P :=
  hP.ergodic.1 z

/-- Almost surely, at a fixed lattice point `x = ℓk e₁`, the first return exists on `B x`. -/
theorem ae_exists_isFirstReturn_at (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ} {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ I B) (k : ℤ) :
    ∀ᵐ ω ∂P, ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) →
      ∃ y : Vertex, IsFirstReturn H₀ B (((ell H₀ : ℤ) * k, 0) : Vertex) ω y ∧
        ((ell H₀ : ℕ) : ℤ) ≤ y.1 - ((ell H₀ : ℤ) * k : ℤ) := by
  have hcons := (measurePreserving_latticeShift hP (((ell H₀ : ℤ), 0) : Vertex)).conservative
  have hs : MeasurableSet (B 0) := (hB 0 (zero_mem_horizLattice H₀)).1
  have hrec := hcons.ae_mem_imp_frequently_image_mem hs.nullMeasurableSet
  have hx := mem_horizLattice_mk H₀ k
  filter_upwards [(measurePreserving_latticeShift hP
    (((ell H₀ : ℤ) * k, 0) : Vertex)).quasiMeasurePreserving.ae hrec] with ω hω hωx
  have hfreq := hω ((mem_iff_latticeShift_mem hB hx).1 hωx)
  have hell := two_le_ell H₀
  have hmem : ∀ n : ℕ, (latticeShift (((ell H₀ : ℤ), 0) : Vertex))^[n]
      (latticeShift (((ell H₀ : ℤ) * k, 0) : Vertex) ω) ∈ B 0 →
      ω ∈ B (((ell H₀ : ℤ) * (k + n), 0) : Vertex) := by
    intro n hn
    rw [iterate_ell_latticeShift] at hn
    exact (mem_iff_latticeShift_mem hB (mem_horizLattice_mk H₀ _)).2 hn
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ ω ∈ B (((ell H₀ : ℤ) * (k + m), 0) : Vertex) := by
    obtain ⟨m, hm1, hm⟩ := (frequently_atTop.1 hfreq) 1
    exact ⟨m, hm1, hmem m hm⟩
  have hm0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hmB := (Nat.find_spec hex).2
  refine ⟨((ell H₀ : ℤ) * (k + (Nat.find hex : ℕ)), 0), ⟨mem_horizLattice_mk H₀ _, ?_, hmB, ?_⟩, ?_⟩
  · show (ell H₀ : ℤ) * k < (ell H₀ : ℤ) * (k + (Nat.find hex : ℕ))
    have : (0 : ℤ) < (Nat.find hex : ℕ) := by exact_mod_cast hm0
    have : (0 : ℤ) < (ell H₀ : ℕ) := by exact_mod_cast (by omega : 0 < ell H₀)
    nlinarith
  · rintro y' ⟨k', rfl⟩ hlt hy'B
    have hkk : k < k' := by
      have hpos : (0 : ℤ) < (ell H₀ : ℕ) := by exact_mod_cast (by omega : 0 < ell H₀)
      by_contra hcon
      push Not at hcon
      have : (ell H₀ : ℤ) * k' ≤ (ell H₀ : ℤ) * k := mul_le_mul_of_nonneg_left hcon hpos.le
      exact absurd hlt (not_lt.2 this)
    have hmin := Nat.find_min' hex (m := (k' - k).toNat)
      ⟨by omega, by
        have h : k + (((k' - k).toNat : ℕ) : ℤ) = k' := by omega
        rw [h]
        exact hy'B⟩
    show (ell H₀ : ℤ) * (k + (Nat.find hex : ℕ)) ≤ (ell H₀ : ℤ) * k'
    have hpos : (0 : ℤ) < (ell H₀ : ℕ) := by exact_mod_cast (by omega : 0 < ell H₀)
    have hle : k + (Nat.find hex : ℕ) ≤ k' := by omega
    exact mul_le_mul_of_nonneg_left hle hpos.le
  · show ((ell H₀ : ℕ) : ℤ) ≤ (ell H₀ : ℤ) * (k + (Nat.find hex : ℕ)) - (ell H₀ : ℤ) * k
    have : (1 : ℤ) ≤ (Nat.find hex : ℕ) := by exact_mod_cast hm0
    have : (0 : ℤ) < (ell H₀ : ℕ) := by exact_mod_cast (by omega : 0 < ell H₀)
    nlinarith

end TelescopingAux

theorem Route.F310 : Stmt.F310 := by
  intro P _ hP C J I H₀ _ B hB
  have hall : ∀ᵐ ω ∂P, ∀ k : ℤ, ω ∈ B (((ell H₀ : ℤ) * k, 0) : Vertex) →
      ∃ y : Vertex, IsFirstReturn H₀ B (((ell H₀ : ℤ) * k, 0) : Vertex) ω y ∧
        ((ell H₀ : ℕ) : ℤ) ≤ y.1 - ((ell H₀ : ℤ) * k : ℤ) :=
    ae_all_iff.2 fun k => TelescopingAux.ae_exists_isFirstReturn_at P hP hB k
  filter_upwards [hall] with ω hω x hx hωx
  obtain ⟨k, rfl⟩ := hx
  exact hω k hωx

end AhlbergHoffman.A2.PartF
