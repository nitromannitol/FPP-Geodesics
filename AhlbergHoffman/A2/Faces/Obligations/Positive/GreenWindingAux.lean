/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.Algebra.FiniteSupport.Basic

/-!
# The discrete Green identity: helper lemmas

Summation by parts over the unit faces of the square lattice. The boundary sum of an antisymmetric
edge function `ι` over the counterclockwise boundary of the face `c` is a discrete curl
(`greenWinding_boundary_sum`); the jump relations of a winding pair turn the sum against `W` into a
sum of `N · ι` over the edges pointing east and north (`greenWinding_lhs`); the sum over all
directed edges is twice that sum (`greenWinding_rhs`).
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

/-- The value of `ι` on the eastward edge from `x`. -/
def greenWindingH (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (x : ℤ × ℤ) : ℤ := ι x (x + (1, 0))

/-- The value of `ι` on the northward edge from `x`. -/
def greenWindingV (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (x : ℤ × ℤ) : ℤ := ι x (x + (0, 1))

/-- Reindexing a sum over the lattice by a translation. -/
theorem greenWinding_finsum_shift (f : ℤ × ℤ → ℤ) (v : ℤ × ℤ) :
    ∑ᶠ c, f (c + v) = ∑ᶠ c, f c :=
  finsum_comp_equiv (Equiv.addRight v)

/-- Reindexing a sum of a product, with a translation in one factor. -/
theorem greenWinding_finsum_shift_mul (g h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) :
    ∑ᶠ c, g c * h (c + v) = ∑ᶠ c, g (c - v) * h c := by
  rw [← greenWinding_finsum_shift (fun c => g (c - v) * h c) v]
  exact finsum_congr fun c => by simp

/-- The set of lattice points whose image under an injective map is a pair on which `ι` is nonzero
is finite. -/
theorem greenWinding_finite_support (ι : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite)
    (f : ℤ × ℤ → (ℤ × ℤ) × (ℤ × ℤ)) (hf : Function.Injective f) :
    {x : ℤ × ℤ | ι (f x).1 (f x).2 ≠ 0}.Finite :=
  hfin.preimage hf.injOn

theorem greenWinding_H_finite (ι : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    (greenWindingH ι).HasFiniteSupport :=
  greenWinding_finite_support ι hfin (fun x => (x, x + (1, 0))) fun _ _ h =>
    (Prod.ext_iff.1 h).1

theorem greenWinding_V_finite (ι : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    (greenWindingV ι).HasFiniteSupport :=
  greenWinding_finite_support ι hfin (fun x => (x, x + (0, 1))) fun _ _ h =>
    (Prod.ext_iff.1 h).1

theorem greenWinding_shift_finite {f : ℤ × ℤ → ℤ} (hf : f.HasFiniteSupport) (v : ℤ × ℤ) :
    (fun c => f (c + v)).HasFiniteSupport :=
  Set.Finite.preimage (add_left_injective v).injOn hf

/-- The counterclockwise boundary sum of an antisymmetric edge function is a discrete curl. -/
theorem greenWinding_boundary_sum (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (hι : ∀ x y, ι x y = - ι y x)
    (c : ℤ × ℤ) :
    (((unitFace c).zip ((unitFace c).rotate 1)).map fun q => ι q.1 q.2).sum =
      (greenWindingH ι c - greenWindingH ι (c + (0, 1))) +
        (greenWindingV ι (c + (1, 0)) - greenWindingV ι c) := by
  obtain ⟨c1, c2⟩ := c
  have h1 := hι (c1 + 1, c2 + 1) (c1, c2 + 1)
  have h2 := hι (c1, c2 + 1) (c1, c2)
  simp [unitFace, axisFace, rotZ, greenWindingH, greenWindingV]
  linarith

/-- The two jump relations of a winding pair, in the form used for the sum by parts. -/
theorem greenWinding_jump_H {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ} (hWN : IsWindingPair W N)
    (c : ℤ × ℤ) : W c - W (c - (0, 1)) = N c (c + (1, 0)) := by
  have h := hWN.up (c - (0, 1))
  have e1 : c - (0, 1) + (0, 1) = c := by abel
  have e2 : c - (0, 1) + (1, 1) = c + (1, 0) := by ext <;> simp
  rw [e1, e2, hWN.antisymm (c + (1, 0)) c] at h
  linarith

theorem greenWinding_jump_V {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ} (hWN : IsWindingPair W N)
    (c : ℤ × ℤ) : W (c - (1, 0)) - W c = N c (c + (0, 1)) := by
  have h := hWN.right (c - (1, 0))
  have e1 : c - (1, 0) + (1, 0) = c := by abel
  have e2 : c - (1, 0) + (1, 1) = c + (0, 1) := by ext <;> simp
  rw [e1, e2] at h
  exact h

/-- Summation by parts: the face sum of `W` against the boundary sums is the sum of `N · ι` over
the eastward and northward edges. -/
theorem greenWinding_lhs (W : ℤ × ℤ → ℤ) (N : ℤ × ℤ → ℤ × ℤ → ℤ) (hWN : IsWindingPair W N)
    (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (hι : ∀ x y, ι x y = - ι y x)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    ∑ᶠ c : ℤ × ℤ, W c * (((unitFace c).zip ((unitFace c).rotate 1)).map fun q => ι q.1 q.2).sum =
      ∑ᶠ c : ℤ × ℤ, (N c (c + (1, 0)) * ι c (c + (1, 0)) + N c (c + (0, 1)) * ι c (c + (0, 1))) := by
  have hH := greenWinding_H_finite ι hfin
  have hV := greenWinding_V_finite ι hfin
  have hH' := greenWinding_shift_finite hH (0, 1)
  have hV' := greenWinding_shift_finite hV (1, 0)
  have f1 : (fun c => W c * greenWindingH ι c).HasFiniteSupport := by fun_prop
  have f2 : (fun c => W c * greenWindingH ι (c + (0, 1))).HasFiniteSupport := by fun_prop
  have f3 : (fun c => W c * greenWindingV ι (c + (1, 0))).HasFiniteSupport := by fun_prop
  have f4 : (fun c => W c * greenWindingV ι c).HasFiniteSupport := by fun_prop
  have g1 : (fun c => W (c - (0, 1)) * greenWindingH ι c).HasFiniteSupport := by fun_prop
  have g2 : (fun c => W (c - (1, 0)) * greenWindingV ι c).HasFiniteSupport := by fun_prop
  have e1 : ∀ c, W c * (((unitFace c).zip ((unitFace c).rotate 1)).map fun q => ι q.1 q.2).sum =
      (W c * greenWindingH ι c - W c * greenWindingH ι (c + (0, 1))) +
        (W c * greenWindingV ι (c + (1, 0)) - W c * greenWindingV ι c) := by
    intro c
    rw [greenWinding_boundary_sum ι hι c]
    ring
  simp_rw [e1]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), finsum_sub_distrib f1 f2,
    finsum_sub_distrib f3 f4, greenWinding_finsum_shift_mul W (greenWindingH ι) (0, 1),
    greenWinding_finsum_shift_mul W (greenWindingV ι) (1, 0)]
  have e2 : ∀ c, N c (c + (1, 0)) * ι c (c + (1, 0)) + N c (c + (0, 1)) * ι c (c + (0, 1)) =
      ((W c * greenWindingH ι c - W (c - (0, 1)) * greenWindingH ι c) +
        (W (c - (1, 0)) * greenWindingV ι c - W c * greenWindingV ι c)) := by
    intro c
    rw [← greenWinding_jump_H hWN c, ← greenWinding_jump_V hWN c]
    simp only [greenWindingH, greenWindingV]
    ring
  simp_rw [e2]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), finsum_sub_distrib f1 g1,
    finsum_sub_distrib g2 f4]

theorem greenWinding_edges_finite {g : (ℤ × ℤ) × (ℤ × ℤ) → ℤ} (hg : g.HasFiniteSupport)
    (d : ℤ × ℤ) : (fun x => g (x, x + d)).HasFiniteSupport :=
  Set.Finite.preimage (f := fun x : ℤ × ℤ => (x, x + d)) (fun _ _ _ _ h => (Prod.ext_iff.1 h).1) hg

/-- A symmetric function of finite support on pairs of adjacent lattice points sums to twice the sum
over the eastward and northward edges. -/
theorem greenWinding_sum_edges (g : (ℤ × ℤ) × (ℤ × ℤ) → ℤ) (hg : g.HasFiniteSupport)
    (hadj : ∀ p, g p ≠ 0 → squareLattice.Adj p.1 p.2) (hsymm : ∀ x y, g (x, y) = g (y, x)) :
    ∑ᶠ p, g p = 2 * ∑ᶠ c : ℤ × ℤ, (g (c, c + (1, 0)) + g (c, c + (0, 1))) := by
  classical
  have hE1 : (fun x => g (x, x + (1, 0))).HasFiniteSupport := greenWinding_edges_finite hg _
  have hE2 : (fun x => g (x, x + (0, 1))).HasFiniteSupport := greenWinding_edges_finite hg _
  have hE3 : (fun x => g (x, x + (-1, 0))).HasFiniteSupport := greenWinding_edges_finite hg _
  have hE4 : (fun x => g (x, x + (0, -1))).HasFiniteSupport := greenWinding_edges_finite hg _
  have hinner : ∀ x, ∑ᶠ y, g (x, y) =
      (g (x, x + (1, 0)) + g (x, x + (0, 1))) + (g (x, x + (-1, 0)) + g (x, x + (0, -1))) := by
    intro x
    rw [finsum_eq_sum_of_support_subset (s := {x + (1, 0), x + (0, 1), x + (-1, 0), x + (0, -1)})
      _ ?_]
    · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
          Prod.fst_add, Prod.snd_add]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
          Prod.fst_add, Prod.snd_add]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.ext_iff,
          Prod.fst_add, Prod.snd_add]; omega),
        Finset.sum_singleton]
      ring
    · intro y hy
      have hxy : squareLattice.Adj x y := hadj (x, y) hy
      rw [squareLattice_adj_iff] at hxy
      rw [Finset.mem_coe]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
        Prod.snd_add]
      omega
  rw [finsum_curry g hg, finsum_congr hinner,
    finsum_add_distrib (hE1.fun_add hE2) (hE3.fun_add hE4), finsum_add_distrib hE1 hE2,
    finsum_add_distrib hE3 hE4]
  have s3 : ∑ᶠ x, g (x, x + (-1, 0)) = ∑ᶠ x, g (x, x + (1, 0)) := by
    rw [← greenWinding_finsum_shift (fun x => g (x, x + (1, 0))) (-1, 0)]
    refine finsum_congr fun x => ?_
    have e : x + (-1, 0) + (1, 0) = x := by ext <;> simp
    simp only [e]
    exact hsymm x _
  have s4 : ∑ᶠ x, g (x, x + (0, -1)) = ∑ᶠ x, g (x, x + (0, 1)) := by
    rw [← greenWinding_finsum_shift (fun x => g (x, x + (0, 1))) (0, -1)]
    refine finsum_congr fun x => ?_
    have e : x + (0, -1) + (0, 1) = x := by ext <;> simp
    simp only [e]
    exact hsymm x _
  rw [s3, s4]
  ring

/-- The sum over all directed edges is twice the sum over the eastward and northward edges. -/
theorem greenWinding_rhs (N : ℤ × ℤ → ℤ × ℤ → ℤ) (hN : ∀ x y, N x y = - N y x)
    (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (hι : ∀ x y, ι x y = - ι y x)
    (hadj : ∀ x y, ι x y ≠ 0 → squareLattice.Adj x y)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), N p.1 p.2 * ι p.1 p.2 =
      2 * ∑ᶠ c : ℤ × ℤ, (N c (c + (1, 0)) * ι c (c + (1, 0)) +
        N c (c + (0, 1)) * ι c (c + (0, 1))) := by
  refine greenWinding_sum_edges (fun p => N p.1 p.2 * ι p.1 p.2) ?_ ?_ ?_
  · refine Set.Finite.subset hfin fun p hp => ?_
    intro h
    exact hp (by simp [h])
  · intro p hp
    exact hadj p.1 p.2 fun h => hp (by simp [h])
  · intro x y
    simp only
    rw [hN x y, hι x y]
    ring

/-- The discrete Green identity. -/
theorem greenWinding_two_mul (W : ℤ × ℤ → ℤ) (N : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hWN : IsWindingPair W N) (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (hι : ∀ x y, ι x y = - ι y x)
    (hadj : ∀ x y, ι x y ≠ 0 → squareLattice.Adj x y)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    2 * ∑ᶠ c : ℤ × ℤ, W c * (((unitFace c).zip ((unitFace c).rotate 1)).map fun q => ι q.1 q.2).sum =
      ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), N p.1 p.2 * ι p.1 p.2 := by
  rw [greenWinding_lhs W N hWN ι hι hfin, greenWinding_rhs N hWN.antisymm ι hι hadj hfin]

end AhlbergHoffman.A2.Faces
