/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Equal.Meet

/-!+# A subdivision for diagonal forward cones

The lattice map is `(x,y) ↦ (4(x+y),4(y-x))`. East and north edges are
replaced by eight-step staircases, and west and south edges by their reversals.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

def compareDiagonal (z : ℤ × ℤ) : ℤ × ℤ :=
  (4 * (z.1 + z.2), 4 * (z.2 - z.1))

theorem compareDiagonal_injective : Function.Injective compareDiagonal := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [compareDiagonal] at h₁ h₂
  apply Prod.ext <;> omega

def compareDiagonalEast : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, -1)
  | 3 => (2, -1)
  | 4 => (2, -2)
  | 5 => (3, -2)
  | 6 => (3, -3)
  | 7 => (3, -4)
  | _ => (4, -4)

def compareDiagonalNorth : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (2, 2)
  | 5 => (2, 3)
  | 6 => (3, 3)
  | 7 => (4, 3)
  | _ => (4, 4)

def compareDiagonalEdge (a b : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  if a.1 < b.1 then compareDiagonal a + compareDiagonalEast k
  else if b.1 < a.1 then compareDiagonal b + compareDiagonalEast (8 - k)
  else if a.2 < b.2 then compareDiagonal a + compareDiagonalNorth k
  else compareDiagonal b + compareDiagonalNorth (8 - k)

def compareDiagonalPath (g : ℕ → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  compareDiagonalEdge (g (k / 8)) (g (k / 8 + 1)) (k % 8)

theorem compareDiagonal_sub (x y : ℤ × ℤ) :
    compareDiagonal (x - y) = compareDiagonal x - compareDiagonal y := by
  ext <;> simp only [compareDiagonal, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem compareDiagonalEdge_zero {a b : ℤ × ℤ} (h : Planar.squareLattice.Adj a b) :
    compareDiagonalEdge a b 0 = compareDiagonal a := by
  rw [Planar.squareLattice_adj_iff] at h
  rcases h with h | h | h | h
  all_goals
    simp only [compareDiagonalEdge]
    split_ifs <;>
      simp only [Nat.sub_zero, compareDiagonalEast, compareDiagonalNorth]
    all_goals ext <;> simp only [compareDiagonal, Prod.fst_add, Prod.snd_add] <;> omega

theorem compareDiagonalEdge_eight {a b : ℤ × ℤ} (h : Planar.squareLattice.Adj a b) :
    compareDiagonalEdge a b 8 = compareDiagonal b := by
  rw [Planar.squareLattice_adj_iff] at h
  rcases h with h | h | h | h
  all_goals
    simp only [compareDiagonalEdge]
    split_ifs <;>
      simp only [Nat.sub_self, compareDiagonalEast, compareDiagonalNorth]
    all_goals ext <;> simp only [compareDiagonal, Prod.fst_add, Prod.snd_add] <;> omega

theorem compareDiagonalEast_adj {k : ℕ} (hk : k < 8) :
    Planar.squareLattice.Adj (compareDiagonalEast k) (compareDiagonalEast (k + 1)) := by
  interval_cases k <;> norm_num [compareDiagonalEast, Planar.squareLattice_adj_iff]

theorem compareDiagonalNorth_adj {k : ℕ} (hk : k < 8) :
    Planar.squareLattice.Adj (compareDiagonalNorth k) (compareDiagonalNorth (k + 1)) := by
  interval_cases k <;> norm_num [compareDiagonalNorth, Planar.squareLattice_adj_iff]

theorem compareDiagonalEdge_adj (a b : ℤ × ℤ) {k : ℕ} (hk : k < 8) :
    Planar.squareLattice.Adj (compareDiagonalEdge a b k) (compareDiagonalEdge a b (k + 1)) := by
  have hadd {u v : ℤ × ℤ} (h : Planar.squareLattice.Adj u v) (z : ℤ × ℤ) :
      Planar.squareLattice.Adj (z + u) (z + v) := by
    rw [Planar.squareLattice_adj_iff] at h ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have he := compareDiagonalEast_adj hk
  have hn := compareDiagonalNorth_adj hk
  have he' := (compareDiagonalEast_adj (k := 8 - (k + 1)) (by omega)).symm
  have hn' := (compareDiagonalNorth_adj (k := 8 - (k + 1)) (by omega)).symm
  rw [show 8 - (k + 1) + 1 = 8 - k by omega] at he' hn'
  simp only [compareDiagonalEdge]
  split_ifs
  · exact hadd he _
  · exact hadd he' _
  · exact hadd hn _
  · exact hadd hn' _

theorem compareDiagonalPath_zero {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) :
    compareDiagonalPath g 0 = compareDiagonal (g 0) :=
  compareDiagonalEdge_zero (hg 0)

theorem compareDiagonalPath_adj {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (k : ℕ) :
    Planar.squareLattice.Adj (compareDiagonalPath g k) (compareDiagonalPath g (k + 1)) := by
  have hk : k % 8 < 8 := Nat.mod_lt k (by omega)
  by_cases h : k % 8 = 7
  · have hq : (k + 1) / 8 = k / 8 + 1 := by omega
    have hr : (k + 1) % 8 = 0 := by omega
    simp only [compareDiagonalPath, hq, hr, compareDiagonalEdge_zero (hg _)]
    rw [h]
    have he := compareDiagonalEdge_adj (g (k / 8)) (g (k / 8 + 1)) (k := 7) (by omega)
    rwa [compareDiagonalEdge_eight (hg _)] at he
  · have hq : (k + 1) / 8 = k / 8 := by omega
    have hr : (k + 1) % 8 = k % 8 + 1 := by omega
    simp only [compareDiagonalPath, hq, hr]
    exact compareDiagonalEdge_adj _ _ hk

theorem compareDiagonalEdge_sub (a b z : ℤ × ℤ) (k : ℕ) :
    compareDiagonalEdge (a - z) (b - z) k = compareDiagonalEdge a b k - compareDiagonal z := by
  simp only [compareDiagonalEdge, Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right,
    compareDiagonal_sub]
  split_ifs <;> abel

theorem compareDiagonalPath_sub (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) (k : ℕ) :
    compareDiagonalPath (fun j => g j - z) k = compareDiagonalPath g k - compareDiagonal z :=
  compareDiagonalEdge_sub _ _ z _

theorem compareDiagonalPath_coalesce {g h : ℕ → ℤ × ℤ} (hc : R418.Coalesce g h) :
    R418.Coalesce (compareDiagonalPath g) (compareDiagonalPath h) := by
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨8 * a, 8 * b, fun k => ?_⟩
  have ha : (8 * a + k) / 8 = a + k / 8 := by omega
  have hb : (8 * b + k) / 8 = b + k / 8 := by omega
  have ha' : (8 * a + k) % 8 = k % 8 := by omega
  have hb' : (8 * b + k) % 8 = k % 8 := by omega
  simp only [compareDiagonalPath, ha, hb, ha', hb', Nat.add_assoc, hab]

/-- Eastern staircase: coordinate difference is the index, coordinate sum is within one. -/
private theorem compareDiagonalEast_spec {k : ℕ} (hk : k ≤ 8) :
    (compareDiagonalEast k).1 - (compareDiagonalEast k).2 = k ∧
    -1 ≤ (compareDiagonalEast k).1 + (compareDiagonalEast k).2 ∧
    (compareDiagonalEast k).1 + (compareDiagonalEast k).2 ≤ 1 := by
  interval_cases k <;> decide

/-- Northern staircase: coordinate sum is the index, coordinate difference is within one. -/
private theorem compareDiagonalNorth_spec {k : ℕ} (hk : k ≤ 8) :
    (compareDiagonalNorth k).1 + (compareDiagonalNorth k).2 = k ∧
    -1 ≤ (compareDiagonalNorth k).2 - (compareDiagonalNorth k).1 ∧
    (compareDiagonalNorth k).2 - (compareDiagonalNorth k).1 ≤ 1 := by
  interval_cases k <;> decide

theorem compareDiagonal_collision_east_east {a c : ℤ × ℤ} {k l : ℕ}
    (hk : k ≤ 8) (hl : l ≤ 8)
    (he : compareDiagonal a + compareDiagonalEast k = compareDiagonal c + compareDiagonalEast l) :
    a = c ∨ a = c + (1, 0) ∨ a + (1, 0) = c := by
  rcases a with ⟨ax, ay⟩
  rcases c with ⟨cx, cy⟩
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  simp only [compareDiagonal, Prod.fst_add, Prod.snd_add] at h₁ h₂
  have hk' := compareDiagonalEast_spec hk
  have hl' := compareDiagonalEast_spec hl
  omega

theorem compareDiagonal_collision_east_north {a c : ℤ × ℤ} {k l : ℕ}
    (hk : k ≤ 8) (hl : l ≤ 8)
    (he : compareDiagonal a + compareDiagonalEast k = compareDiagonal c + compareDiagonalNorth l) :
    a = c ∨ a = c + (0, 1) ∨ a + (1, 0) = c ∨ a + (1, 0) = c + (0, 1) := by
  rcases a with ⟨ax, ay⟩
  rcases c with ⟨cx, cy⟩
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  simp only [compareDiagonal, Prod.fst_add, Prod.snd_add] at h₁ h₂
  have hk' := compareDiagonalEast_spec hk
  have hl' := compareDiagonalNorth_spec hl
  omega

theorem compareDiagonal_collision_north_north {a c : ℤ × ℤ} {k l : ℕ}
    (hk : k ≤ 8) (hl : l ≤ 8)
    (he : compareDiagonal a + compareDiagonalNorth k = compareDiagonal c + compareDiagonalNorth l) :
    a = c ∨ a = c + (0, 1) ∨ a + (0, 1) = c := by
  rcases a with ⟨ax, ay⟩
  rcases c with ⟨cx, cy⟩
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  simp only [compareDiagonal, Prod.fst_add, Prod.snd_add] at h₁ h₂
  have hk' := compareDiagonalNorth_spec hk
  have hl' := compareDiagonalNorth_spec hl
  omega

theorem compareDiagonalEdge_rep {a b : ℤ × ℤ}
    (hab : Planar.squareLattice.Adj a b) {k : ℕ} (hk : k ≤ 8) :
    ∃ u v : ℤ × ℤ, ∃ j : ℕ, j ≤ 8 ∧
      ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
      ((v = u + (1, 0) ∧ compareDiagonalEdge a b k = compareDiagonal u + compareDiagonalEast j) ∨
       (v = u + (0, 1) ∧ compareDiagonalEdge a b k = compareDiagonal u + compareDiagonalNorth j)) := by
  have h := Planar.squareLattice_adj_iff.mp hab
  by_cases h₁ : a.1 < b.1
  · refine ⟨a, b, k, hk, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    · simp only [compareDiagonalEdge, h₁, ite_true]
  · by_cases h₂ : b.1 < a.1
    · refine ⟨b, a, 8 - k, by omega, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
      · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      · simp only [compareDiagonalEdge, h₁, h₂, ite_false, ite_true]
    · by_cases h₃ : a.2 < b.2
      · refine ⟨a, b, k, hk, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
        · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
        · simp only [compareDiagonalEdge, h₁, h₂, h₃, ite_false, ite_true]
      · refine ⟨b, a, 8 - k, by omega, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
        · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
        · simp only [compareDiagonalEdge, h₁, h₂, h₃, ite_false]

theorem compareDiagonalEdge_collision {a b c d : ℤ × ℤ}
    (hab : Planar.squareLattice.Adj a b) (hcd : Planar.squareLattice.Adj c d)
    {k l : ℕ} (hk : k ≤ 8) (hl : l ≤ 8)
    (he : compareDiagonalEdge a b k = compareDiagonalEdge c d l) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  obtain ⟨u, v, i, hi, hab', hform⟩ := compareDiagonalEdge_rep hab hk
  obtain ⟨u', v', j, hj, hcd', hform'⟩ := compareDiagonalEdge_rep hcd hl
  have hshare : u = u' ∨ u = v' ∨ v = u' ∨ v = v' := by
    rcases hform with ⟨hv, hp⟩ | ⟨hv, hp⟩ <;>
      rcases hform' with ⟨hv', hp'⟩ | ⟨hv', hp'⟩
    all_goals rw [hp, hp'] at he
    · rcases compareDiagonal_collision_east_east hi hj he with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans hv'.symm))
      · exact Or.inr (Or.inr (Or.inl (hv.trans h)))
    · rcases compareDiagonal_collision_east_north hi hj he with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans hv'.symm))
      · exact Or.inr (Or.inr (Or.inl (hv.trans h)))
      · exact Or.inr (Or.inr (Or.inr (hv.trans (h.trans hv'.symm))))
    · rcases compareDiagonal_collision_east_north hj hi he.symm with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl (hv.trans h.symm)))
      · exact Or.inr (Or.inl (h.symm.trans hv'.symm))
      · exact Or.inr (Or.inr (Or.inr (hv.trans (h.symm.trans hv'.symm))))
    · rcases compareDiagonal_collision_north_north hi hj he with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans hv'.symm))
      · exact Or.inr (Or.inr (Or.inl (hv.trans h)))
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hshare with h | h | h | h
  all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) |
    exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h))

theorem compareDiagonalPath_meet {g h : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hh : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1))) {k l : ℕ}
    (he : compareDiagonalPath g k = compareDiagonalPath h l) :
    ∃ i j, k / 8 ≤ i ∧ l / 8 ≤ j ∧ g i = h j := by
  rcases compareDiagonalEdge_collision (hg _) (hh _)
    (Nat.mod_lt k (by omega)).le (Nat.mod_lt l (by omega)).le he with he | he | he | he
  · exact ⟨_, _, le_rfl, le_rfl, he⟩
  · exact ⟨_, _, le_rfl, Nat.le_succ _, he⟩
  · exact ⟨_, _, Nat.le_succ _, le_rfl, he⟩
  · exact ⟨_, _, Nat.le_succ _, Nat.le_succ _, he⟩

theorem compareDiagonalPath_mul_eight {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (k : ℕ) :
    compareDiagonalPath g (8 * k) = compareDiagonal (g k) := by
  have hq : 8 * k / 8 = k := by omega
  have hr : 8 * k % 8 = 0 := by omega
  simp only [compareDiagonalPath, hq, hr, compareDiagonalEdge_zero (hg _)]

theorem compareDiagonalPath_ne {g h : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hh : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1))) (hne : g ≠ h) :
    compareDiagonalPath g ≠ compareDiagonalPath h := by
  intro he
  apply hne
  funext k
  apply compareDiagonal_injective
  simpa only [compareDiagonalPath_mul_eight hg, compareDiagonalPath_mul_eight hh] using
    congrFun he (8 * k)

theorem compareDiagonalEdge_fst_bound {a b : ℤ × ℤ}
    (hab : Planar.squareLattice.Adj a b) {k : ℕ} (hk : k ≤ 8) :
    |(compareDiagonalEdge a b k).1 - (compareDiagonal a).1| ≤ 4 := by
  rw [Planar.squareLattice_adj_iff] at hab
  have hE := compareDiagonalEast_spec hk
  have hE' := compareDiagonalEast_spec (k := 8 - k) (by omega)
  have hN := compareDiagonalNorth_spec hk
  have hN' := compareDiagonalNorth_spec (k := 8 - k) (by omega)
  simp only [compareDiagonalEdge]
  split_ifs
  all_goals
    simp only [compareDiagonal, Prod.fst_add, abs_le]
    omega

theorem compareDiagonalPath_tendsto {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hs : Tendsto (fun k => (compareDiagonal (g k)).1) atTop atTop) :
    Tendsto (fun k => (compareDiagonalPath g k).1) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually (eventually_ge_atTop (M + 4)))
  refine eventually_atTop.2 ⟨8 * N, fun k hk => ?_⟩
  have hb := abs_le.mp (compareDiagonalEdge_fst_bound (hg (k / 8))
    (Nat.mod_lt k (by omega)).le)
  have h := hN (k / 8) (by omega)
  change M ≤ (compareDiagonalEdge (g (k / 8)) (g (k / 8 + 1)) (k % 8)).1
  omega

end AhlbergHoffman.A2.PartA
