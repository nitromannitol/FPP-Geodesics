/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.Infra.Planar.TreeAngle
/-!
# The sup norm along lattice rays
-/
@[expose] public section
open Filter AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

/-- The sup norm of a lattice point. -/
def nrm (z : ℤ × ℤ) : ℤ := max |z.1| |z.2|

theorem nrm_adj_le {z z' : ℤ × ℤ} (h : squareLattice.Adj z z') : nrm z' ≤ nrm z + 1 := by
  rw [squareLattice_adj_iff] at h
  unfold nrm
  simp only [abs_eq_max_neg] at h ⊢
  omega

theorem exists_isRay_ge {f : ℕ → ℤ × ℤ} (hf : IsRay squareLattice f) (S : ℤ) :
    ∃ k, S ≤ nrm (f k) := by
  by_contra hcon
  push Not at hcon
  have hfin : {z : ℤ × ℤ | nrm z < S}.Finite :=
    ((Set.finite_Icc (-S) S).prod (Set.finite_Icc (-S) S)).subset fun z hz => by
      have hz' : nrm z < S := hz
      unfold nrm at hz'
      simp only [abs_eq_max_neg] at hz'
      simp only [Set.mem_prod, Set.mem_Icc]
      omega
  obtain ⟨n, hn⟩ := Filter.Eventually.exists (f := atTop)
    (hf.tendsto_cofinite hfin.compl_mem_cofinite)
  exact hn (hcon n)

theorem isRay_shift' {f : ℕ → ℤ × ℤ} (hf : IsRay squareLattice f) (k₀ : ℕ) :
    IsRay squareLattice (fun j => f (k₀ + j)) :=
  ⟨fun n => by simpa [add_assoc] using hf.adj (k₀ + n),
    fun a b h => by have := hf.injective h; omega⟩

theorem exists_first_eq_aux {f : ℕ → ℤ × ℤ} (hf : IsRay squareLattice f) {S : ℤ}
    (h0 : nrm (f 0) < S) :
    ∃ k, 0 < k ∧ nrm (f k) = S ∧ ∀ j, j < k → nrm (f j) < S := by
  classical
  have hex : ∃ k, S ≤ nrm (f k) := exists_isRay_ge hf S
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k := ⟨_, rfl⟩
  have hspec : S ≤ nrm (f k) := by rw [← hk]; exact Nat.find_spec hex
  have hmin : ∀ j < k, nrm (f j) < S := fun j hj =>
    not_le.mp (Nat.find_min hex (by rw [hk]; exact hj))
  have hk0 : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst this
    omega
  refine ⟨k, hk0, ?_, fun j hj => hmin j hj⟩
  have h1 := hmin (k - 1) (by omega)
  have h2 := nrm_adj_le (hf.adj (k - 1))
  rw [Nat.sub_add_cancel (by omega)] at h2
  omega

/-- The first index after `k₀` at which a ray reaches the sup norm `S`. -/
theorem exists_first_eq {f : ℕ → ℤ × ℤ} (hf : IsRay squareLattice f) {S : ℤ} {k₀ : ℕ}
    (hk₀ : nrm (f k₀) < S) :
    ∃ k, k₀ < k ∧ nrm (f k) = S ∧ ∀ j, k₀ ≤ j → j < k → nrm (f j) < S := by
  obtain ⟨j, hj0, hjS, hjm⟩ := exists_first_eq_aux (isRay_shift' hf k₀) (S := S) (by simpa using hk₀)
  refine ⟨k₀ + j, by omega, hjS, fun i hi hik => ?_⟩
  have := hjm (i - k₀) (by omega)
  rwa [show k₀ + (i - k₀) = i by omega] at this

/-- The last index at which a ray is within the sup norm `n`. -/
theorem exists_last_eq {f : ℕ → ℤ × ℤ} (hf : IsRay squareLattice f) {n : ℤ}
    (h0 : nrm (f 0) ≤ n) : ∃ k, nrm (f k) = n ∧ ∀ j, k < j → n < nrm (f j) := by
  classical
  have hfin : {k : ℕ | nrm (f k) ≤ n}.Finite := by
    have : {k : ℕ | nrm (f k) ≤ n} = f ⁻¹' {z : ℤ × ℤ | nrm z ≤ n} := rfl
    rw [this]
    refine Set.Finite.preimage hf.injective.injOn ?_
    exact ((Set.finite_Icc (-n) n).prod (Set.finite_Icc (-n) n)).subset fun z hz => by
      have hz' : nrm z ≤ n := hz
      unfold nrm at hz'
      simp only [abs_eq_max_neg] at hz'
      simp only [Set.mem_prod, Set.mem_Icc]
      omega
  have hne : {k : ℕ | nrm (f k) ≤ n}.Nonempty := ⟨0, h0⟩
  obtain ⟨k, hk, hmax⟩ := hfin.exists_maximalFor id _ hne
  have hgt : ∀ j, k < j → n < nrm (f j) := by
    intro j hj
    by_contra hcon
    exact absurd (hmax (show j ∈ {k : ℕ | nrm (f k) ≤ n} from not_lt.mp hcon) hj.le) (by simp; omega)
  refine ⟨k, ?_, hgt⟩
  have h1 := hgt (k + 1) (by omega)
  have h2 := nrm_adj_le (hf.adj k)
  have h3 : nrm (f k) ≤ n := hk
  omega

end AhlbergHoffman.A2.PartB.Late
