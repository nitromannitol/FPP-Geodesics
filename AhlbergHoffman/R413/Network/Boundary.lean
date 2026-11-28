/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Fill

/-!
# The exterior boundary of a filled star-connected set is connected

This is the planar fact behind the detours: if `B` is a finite star-connected set, any two
vertices outside `fill B` adjacent to `fill B` are joined by a nearest-neighbour walk of length at
most `8 |B|` that stays outside `fill B` and within sup distance one of `B`.

**Proof.** A *boundary pair* of `S = fill B` is `(b, z)` with `b ∈ S`, `z ∉ S` adjacent; it is a
side of the unit square of `b` seen from outside (we identify the vertex `b` with the unit square
with lower-left corner `b`, whose boundary sides are lattice edges `btail → bhead`, oriented with
`S` on the left). With `r` the left rotation of `z - b`, the successor of `(b, z)` turns around the
corner `bhead` keeping the exterior vertex as long as possible:
`(z + r, z)` if `z + r ∈ S`, else `(b + r, z + r)` if `b + r ∈ S`, else `(b, b + r)`. This pairs the
boundary sides at every corner, splicing at diagonal pinches through the common exterior vertex,
and it is injective (`bpred_bsucc`), so the orbit of a pair is a closed walk of the
dual lattice. Its winding number `W` jumps by `[(u, v) ∈ orbit] - [(v, u) ∈ orbit]` across the side
between `u` and `v`. Hence `W` vanishes on escaping vertices, is constant along star steps inside
`S` (at a pinch the two sides at the common exterior vertex are consecutive in the orbit), and so
equals `1` on `S`. Every boundary pair `(b, z)` then has `W b - W z = 1`, so it lies on the orbit:
there is a single orbit. Consecutive exterior vertices along the orbit are joined by at most two
steps outside `S`.

* `exists_exterior_walk`: the conclusion above.
-/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

/-! ### Boundary pairs and their successors -/

section Pairs

variable (S : Set (ℤ × ℤ))

/-- A boundary pair `(b, z)`: `b ∈ S`, `z ∉ S`, and `b, z` adjacent. -/
def IsBPair (x : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  x.1 ∈ S ∧ x.2 ∉ S ∧ squareLattice.Adj x.1 x.2

/-- The left rotation `(p, q) ↦ (-q, p)`. -/
def rot (d : ℤ × ℤ) : ℤ × ℤ := (-d.2, d.1)

open Classical in
/-- The successor of a boundary pair. -/
noncomputable def bsucc (x : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if x.2 + rot (x.2 - x.1) ∈ S then (x.2 + rot (x.2 - x.1), x.2)
  else if x.1 + rot (x.2 - x.1) ∈ S then (x.1 + rot (x.2 - x.1), x.2 + rot (x.2 - x.1))
  else (x.1, x.1 + rot (x.2 - x.1))

open Classical in
/-- The predecessor of a boundary pair. -/
noncomputable def bpred (x : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  if x.2 - rot (x.2 - x.1) ∈ S then (x.2 - rot (x.2 - x.1), x.2)
  else if x.1 - rot (x.2 - x.1) ∈ S then (x.1 - rot (x.2 - x.1), x.2 - rot (x.2 - x.1))
  else (x.1, x.1 - rot (x.2 - x.1))

variable {S}

theorem adj_iff_coord {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔ (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
      (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1) := squareLattice_adj_iff

theorem adj_add_rot {b z : ℤ × ℤ} (h : squareLattice.Adj b z) (u : ℤ × ℤ) :
    squareLattice.Adj u (u + rot (z - b)) := by
  rw [adj_iff_coord] at h ⊢
  simp only [rot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

theorem adj_add_sub {b z : ℤ × ℤ} (h : squareLattice.Adj b z) (u : ℤ × ℤ) :
    squareLattice.Adj u (u + (z - b)) := by
  rw [adj_iff_coord] at h ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

theorem bsucc_isBPair {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair S x) : IsBPair S (bsucc S x) := by
  obtain ⟨hb, hz, hadj⟩ := hx
  unfold bsucc
  split_ifs with h1 h2
  · exact ⟨h1, hz, (adj_add_rot hadj x.2).symm⟩
  · refine ⟨h2, h1, ?_⟩
    have := adj_add_sub hadj (x.1 + rot (x.2 - x.1))
    convert this using 1
    abel
  · exact ⟨hb, h2, adj_add_rot hadj x.1⟩

theorem rot_rot (d : ℤ × ℤ) : rot (rot d) = -d := by
  ext <;> simp [rot]

theorem bpred_bsucc {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair S x) : bpred S (bsucc S x) = x := by
  obtain ⟨hb, hz, -⟩ := hx
  obtain ⟨b, z⟩ := x
  simp only at hb hz
  unfold bsucc
  split_ifs with h1 h2
  · unfold bpred
    have e : z - rot (z - (z + rot (z - b))) = b := by
      ext <;> simp [rot]
    simp only [e, hb, ite_true]
  · unfold bpred
    have e1 : z + rot (z - b) - rot (z + rot (z - b) - (b + rot (z - b))) = z := by
      ext <;> simp [rot]
    have e2 : b + rot (z - b) - rot (z + rot (z - b) - (b + rot (z - b))) = b := by
      ext <;> simp [rot]
    simp only [e1, e2, hz, hb, ite_false, ite_true]
  · unfold bpred
    have e1 : b + rot (z - b) - rot (b + rot (z - b) - b) = z + rot (z - b) := by
      ext <;> simp [rot] <;> ring
    have e2 : b - rot (b + rot (z - b) - b) = z := by
      ext <;> simp [rot]
    simp only [e1, e2, h1, hz, ite_false]

/-- At a diagonal pinch the two sides at a common exterior neighbour are consecutive. -/
theorem bsucc_pinch {u v c : ℤ × ℤ} (hu : u ∈ S) (hv : v ∈ S)
    (huc : squareLattice.Adj u c) (hvc : squareLattice.Adj v c)
    (huv : |u.1 - v.1| = 1 ∧ |u.2 - v.2| = 1) :
    bsucc S (u, c) = (v, c) ∨ bsucc S (v, c) = (u, c) := by
  by_cases hcase : c + rot (c - u) = v
  · left
    unfold bsucc
    simp only [hcase, hv, ite_true]
  · right
    have hcase' : c + rot (c - v) = u := by
      obtain ⟨u1, u2⟩ := u
      obtain ⟨v1, v2⟩ := v
      obtain ⟨c1, c2⟩ := c
      rw [adj_iff_coord] at huc hvc
      simp only [rot, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
        at hcase huv huc hvc ⊢
      rw [abs_eq (by norm_num), abs_eq (by norm_num)] at huv
      omega
    unfold bsucc
    simp only [hcase', hu, ite_true]

/-! ### Dual sides -/

/-- The tail of the side between the unit squares of `x.1` and `x.2`, oriented with `x.1` on
the left. -/
def btail (x : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  (x.1.1 + (1 + (x.2.1 - x.1.1) + (x.2.2 - x.1.2)) / 2,
    x.1.2 + (1 - (x.2.1 - x.1.1) + (x.2.2 - x.1.2)) / 2)

/-- The head of that side. -/
def bhead (x : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  (x.1.1 + (1 - (x.2.2 - x.1.2) + (x.2.1 - x.1.1)) / 2,
    x.1.2 + (1 + (x.2.2 - x.1.2) + (x.2.1 - x.1.1)) / 2)

theorem adj_btail_bhead {x : (ℤ × ℤ) × (ℤ × ℤ)} (h : squareLattice.Adj x.1 x.2) :
    squareLattice.Adj (btail x) (bhead x) := by
  rw [adj_iff_coord] at h ⊢
  simp only [btail, bhead]
  omega

theorem bhead_eq_btail_bsucc {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair S x) :
    bhead x = btail (bsucc S x) := by
  obtain ⟨-, -, hadj⟩ := hx
  rw [adj_iff_coord] at hadj
  unfold bsucc
  split_ifs <;>
  · simp only [btail, bhead, rot, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub]
    omega

theorem eq_of_btail_bhead {x y : (ℤ × ℤ) × (ℤ × ℤ)} (hx : squareLattice.Adj x.1 x.2)
    (hy : squareLattice.Adj y.1 y.2) (h1 : btail x = btail y) (h2 : bhead x = bhead y) : x = y := by
  have := adj_iff_coord.1 hx
  have := adj_iff_coord.1 hy
  simp only [btail, bhead, Prod.ext_iff] at h1 h2 ⊢
  omega

theorem eq_swap_of_btail_bhead {x y : (ℤ × ℤ) × (ℤ × ℤ)} (hx : squareLattice.Adj x.1 x.2)
    (hy : squareLattice.Adj y.1 y.2) (h1 : btail x = bhead y) (h2 : bhead x = btail y) :
    y = (x.2, x.1) := by
  have := adj_iff_coord.1 hx
  have := adj_iff_coord.1 hy
  simp only [btail, bhead, Prod.ext_iff] at h1 h2 ⊢
  omega

theorem btail_swap {u v : ℤ × ℤ} (h : squareLattice.Adj u v) :
    btail (v, u) = bhead (u, v) ∧ bhead (v, u) = btail (u, v) := by
  have := adj_iff_coord.1 h
  simp only [btail, bhead, Prod.ext_iff]
  omega

/-- The jump of a winding number across a side. -/
theorem windingPair_jump {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ} (hP : IsWindingPair W N)
    {u v : ℤ × ℤ} (h : squareLattice.Adj u v) : W u - W v = N (btail (u, v)) (bhead (u, v)) := by
  rw [adj_iff_coord] at h
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst v1 v2
  · have := hP.right (u1, u2)
    convert this using 2 <;> simp [btail, bhead]
  · have := hP.up (u1, u2)
    convert this using 2 <;> simp [btail, bhead]
  · have := hP.right (u1 - 1, u2)
    rw [hP.antisymm] at this
    have e1 : ((u1 - 1, u2) : ℤ × ℤ) + (1, 0) = (u1, u2) := by ext <;> simp
    rw [e1] at this
    have e2 : btail ((u1, u2), (u1 - 1, u2)) = ((u1 - 1, u2) : ℤ × ℤ) + (1, 1) := by
      simp [btail]
    have e3 : bhead ((u1, u2), (u1 - 1, u2)) = ((u1 - 1, u2) : ℤ × ℤ) + (1, 0) := by
      simp [bhead]
    rw [e2, e3, e1]
    linarith
  · have := hP.up (u1, u2 - 1)
    rw [hP.antisymm] at this
    have e1 : ((u1, u2 - 1) : ℤ × ℤ) + (0, 1) = (u1, u2) := by ext <;> simp
    rw [e1] at this
    have e2 : btail ((u1, u2), (u1, u2 - 1)) = ((u1, u2 - 1) : ℤ × ℤ) + (0, 1) := by
      simp [btail]
    have e3 : bhead ((u1, u2), (u1, u2 - 1)) = ((u1, u2 - 1) : ℤ × ℤ) + (1, 1) := by
      simp [bhead]
    rw [e2, e3, e1]
    linarith

end Pairs

end AhlbergHoffman.R413
