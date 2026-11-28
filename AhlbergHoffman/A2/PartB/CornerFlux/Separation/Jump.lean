/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Contour.Local
public import AhlbergHoffman.Infra.Planar.LineWinding

/-!
# Jumps of the dual winding number across primal edges

A dual line `ℓ` through lattice squares, with unit steps `ℓ (n + 1) = ℓ n + step (ι n)`, crosses
the primal edge `dualEdge ℓ ι n` at its `n`-th step.  The winding number of `ℓ` at the dual
square with lower-left cell `x - (1,1)` is a function of the primal vertex `x`; it jumps across
a primal edge by the signed number of crossings of that edge.
-/

@[expose] public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.CornerFlux.Separation

open AhlbergHoffman.A2.PartB.CornerFlux Contour

/-- The primal edge crossed by the `n`-th step of the dual line. -/
def dualEdge (ℓ : ℤ → Vertex) (ι : ℤ → Fin 4) (n : ℤ) : Vertex × Vertex :=
  (corner (ℓ n) (ι n), corner (ℓ n) (ι n + 1))

/-- The winding number of the dual line at the primal vertex `x`. -/
noncomputable def primalWinding (ℓ : ℤ → Vertex) (x : Vertex) : ℤ :=
  lineWinding ℓ (x - (1, 1))

/-- The signed number of crossings of the primal edge between `x` and `y`. -/
noncomputable def edgeCount (ℓ : ℤ → Vertex) (ι : ℤ → Fin 4) (x y : Vertex) : ℤ :=
  ∑ᶠ n : ℤ, ((if dualEdge ℓ ι n = (y, x) then 1 else 0) -
    (if dualEdge ℓ ι n = (x, y) then 1 else 0))

theorem stepNet_horiz (x q : Vertex) (i : Fin 4) :
    stepNet (x - (1, 1) + (1, 0)) (x - (1, 1) + (1, 1)) q (q + step i) =
      (if (corner q i, corner q (i + 1)) = (x + (1, 0), x) then 1 else 0) -
        (if (corner q i, corner q (i + 1)) = (x, x + (1, 0)) then 1 else 0) := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨x1, x2⟩ := x
  fin_cases i <;>
    simp only [stepNet, corner, step, Prod.mk_add_mk, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
      Fin.isValue] <;> (try simp [Matrix.cons_val]) <;> split_ifs <;> omega

theorem stepNet_vert (x q : Vertex) (i : Fin 4) :
    stepNet (x - (1, 1) + (1, 1)) (x - (1, 1) + (0, 1)) q (q + step i) =
      (if (corner q i, corner q (i + 1)) = (x + (0, 1), x) then 1 else 0) -
        (if (corner q i, corner q (i + 1)) = (x, x + (0, 1)) then 1 else 0) := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨x1, x2⟩ := x
  fin_cases i <;>
    simp only [stepNet, corner, step, Prod.mk_add_mk, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
      Fin.isValue] <;> (try simp [Matrix.cons_val]) <;> split_ifs <;> omega

variable {ℓ : ℤ → Vertex} {ι : ℤ → Fin 4}

/-- The jump of the winding number across a primal edge is the signed crossing count. -/
theorem primalWinding_sub (hstep : ∀ n, ℓ (n + 1) = ℓ n + step (ι n))
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (hc : ColumnFinite ℓ) {x y : Vertex}
    (hxy : y = x + (1, 0) ∨ y = x + (0, 1)) :
    primalWinding ℓ x - primalWinding ℓ y = edgeCount ℓ ι x y := by
  have hP := isWindingPair_line hadj hc
  rcases hxy with rfl | rfl
  · have h := hP.right (x - (1, 1))
    have e : x + (1, 0) - (1, 1) = x - (1, 1) + (1, 0) := by ext <;> simp
    unfold primalWinding edgeCount
    rw [e, h, lineNet]
    refine finsum_congr fun n => ?_
    rw [hstep n, stepNet_horiz]
    rfl
  · have h := hP.up (x - (1, 1))
    have e : x + (0, 1) - (1, 1) = x - (1, 1) + (0, 1) := by ext <;> simp
    unfold primalWinding edgeCount
    rw [e, h, lineNet]
    refine finsum_congr fun n => ?_
    rw [hstep n, stepNet_vert]
    rfl

theorem edgeCount_swap (x y : Vertex) : edgeCount ℓ ι y x = - edgeCount ℓ ι x y := by
  unfold edgeCount
  rw [← finsum_neg_distrib]
  exact finsum_congr fun n => by ring

/-- Adjacent primal vertices with no crossing of their edge have the same winding number. -/
theorem primalWinding_eq_of_adj (hstep : ∀ n, ℓ (n + 1) = ℓ n + step (ι n))
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (hc : ColumnFinite ℓ) {x y : Vertex}
    (hxy : squareLattice.Adj x y) (h1 : ∀ n, dualEdge ℓ ι n ≠ (x, y))
    (h2 : ∀ n, dualEdge ℓ ι n ≠ (y, x)) : primalWinding ℓ x = primalWinding ℓ y := by
  have hz : edgeCount ℓ ι x y = 0 := by
    unfold edgeCount
    rw [finsum_eq_zero_of_forall_eq_zero]
    intro n
    simp [h1 n, h2 n]
  rw [squareLattice_adj_iff] at hxy
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hxy
  rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := primalWinding_sub hstep hadj hc (x := (x1, x2)) (y := (y1, y2))
      (Or.inl (by ext <;> simp [h, h']))
    omega
  · have := primalWinding_sub hstep hadj hc (x := (x1, x2)) (y := (y1, y2))
      (Or.inr (by ext <;> simp [h, h']))
    omega
  · have := primalWinding_sub hstep hadj hc (x := (y1, y2)) (y := (x1, x2))
      (Or.inl (by ext <;> simp [h, h'] ))
    rw [edgeCount_swap] at this
    omega
  · have := primalWinding_sub hstep hadj hc (x := (y1, y2)) (y := (x1, x2))
      (Or.inr (by ext <;> simp [h, h'] ))
    rw [edgeCount_swap] at this
    omega

theorem finite_dualEdge_eq (hc : ColumnFinite ℓ) (e : Vertex × Vertex) :
    {n : ℤ | dualEdge ℓ ι n = e}.Finite := by
  refine ((hc e.1.1).union (hc (e.1.1 - 1))).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  have h := congrArg (fun p => p.1.1) hn
  simp only [dualEdge] at h
  generalize ι n = i at h
  fin_cases i <;> simp [corner] at h <;> omega

theorem one_le_finsum_ind {e : Vertex × Vertex} (hfin : {n : ℤ | dualEdge ℓ ι n = e}.Finite) {m : ℤ}
    (hm : dualEdge ℓ ι m = e) :
    1 ≤ ∑ᶠ n : ℤ, (if dualEdge ℓ ι n = e then (1 : ℤ) else 0) := by
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  · have := Finset.single_le_sum (f := fun n : ℤ => if dualEdge ℓ ι n = e then (1 : ℤ) else 0)
      (fun n _ => by split_ifs <;> norm_num) (Set.Finite.mem_toFinset hfin |>.2 hm)
    simpa [hm] using this
  · intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    simpa using hn.1

theorem adj_corner (q : Vertex) (i : Fin 4) : squareLattice.Adj (corner q i) (corner q (i + 1)) := by
  obtain ⟨q1, q2⟩ := q
  rw [squareLattice_adj_iff]
  fin_cases i <;> simp [corner]

/-- The two ends of a crossed primal edge have different winding numbers, when no primal edge
is crossed in both directions. -/
theorem primalWinding_ne_of_crossed (hstep : ∀ n, ℓ (n + 1) = ℓ n + step (ι n))
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (hc : ColumnFinite ℓ)
    (hopp : ∀ n m, dualEdge ℓ ι n ≠ (dualEdge ℓ ι m).swap) (m : ℤ) :
    primalWinding ℓ (dualEdge ℓ ι m).1 ≠ primalWinding ℓ (dualEdge ℓ ι m).2 := by
  have hA : squareLattice.Adj (dualEdge ℓ ι m).1 (dualEdge ℓ ι m).2 := adj_corner (ℓ m) (ι m)
  generalize hx : (dualEdge ℓ ι m).1 = x at hA ⊢
  generalize hy : (dualEdge ℓ ι m).2 = y at hA ⊢
  have hxy : dualEdge ℓ ι m = (x, y) := by rw [← hx, ← hy]
  have hnoswap : ∀ n, dualEdge ℓ ι n ≠ (y, x) := fun n => by
    have := hopp n m
    rwa [hxy] at this
  have hfin := finite_dualEdge_eq (ι := ι) hc (x, y)
  have hone := one_le_finsum_ind hfin hxy
  have hfin' := finite_dualEdge_eq (ι := ι) hc (y, x)
  have hzero : ∑ᶠ n : ℤ, (if dualEdge ℓ ι n = (y, x) then (1 : ℤ) else 0) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun n => by simp [hnoswap n]
  have hcount : edgeCount ℓ ι x y = - ∑ᶠ n : ℤ, (if dualEdge ℓ ι n = (x, y) then (1 : ℤ) else 0) := by
    unfold edgeCount
    rw [← finsum_neg_distrib]
    refine finsum_congr fun n => ?_
    simp [hnoswap n]
  rw [squareLattice_adj_iff] at hA
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  try simp only at hA
  rcases hA with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := primalWinding_sub hstep hadj hc (x := (x1, x2)) (y := (y1, y2))
      (Or.inl (by ext <;> simp [h, h']))
    omega
  · have := primalWinding_sub hstep hadj hc (x := (x1, x2)) (y := (y1, y2))
      (Or.inr (by ext <;> simp [h, h']))
    omega
  · have := primalWinding_sub hstep hadj hc (x := (y1, y2)) (y := (x1, x2))
      (Or.inl (by ext <;> simp [h, h']))
    rw [edgeCount_swap] at this
    omega
  · have := primalWinding_sub hstep hadj hc (x := (y1, y2)) (y := (x1, x2))
      (Or.inr (by ext <;> simp [h, h']))
    rw [edgeCount_swap] at this
    omega

end AhlbergHoffman.A2.PartB.CornerFlux.Separation
