/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarAxial

/-!
# Strip crossing for diagonal normals (DEFL5)

For `n ∈ {(±1, ±1)}` the map `x ↦ (n · x, τ · x)` sends the steps of the square lattice to the diagonal
steps of the sublattice of even points. Each diagonal step is replaced by a two-step walk in the square
lattice (horizontal then vertical, through the point `Ψ L + (1, 0)` above the left endpoint `L`), so that
a common vertex of two refined walks is the image of a common vertex or a midpoint of steps with a common
left endpoint, which is a common vertex of the original walks.
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- The four diagonal normals. -/
def IsDiag (n : ℤ × ℤ) : Prop := n = (1, 1) ∨ n = (1, -1) ∨ n = (-1, 1) ∨ n = (-1, -1)

theorem IsDiag.of_axialOrDiagonal {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (h : n.1 ≠ 0 ∧ n.2 ≠ 0) : IsDiag n := by
  obtain ⟨-, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  simp only [abs_le] at h1 h2
  simp only [IsDiag, Prod.mk.injEq]
  obtain ⟨ha, hb⟩ := h
  simp only at ha hb
  omega

/-- The coordinates `(n · x, τ · x)`. -/
def nCoordPsi (n x : ℤ × ℤ) : ℤ × ℤ := (nCoord n x, tCoord n x)

theorem diag_step_facts {n : ℤ × ℤ} (hn : IsDiag n) {u w : ℤ × ℤ} (h : grid.Adj u w) :
    (nCoord n w = nCoord n u + 1 ∨ nCoord n w = nCoord n u - 1) ∧
      (tCoord n w = tCoord n u + 1 ∨ tCoord n w = tCoord n u - 1) := by
  rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff] at h
  simp only [nCoord, tCoord]
  rcases hn with rfl | rfl | rfl | rfl <;> omega

/-- The two-step walk replacing a diagonal step. -/
def diagStep {n : ℤ × ℤ} (hn : IsDiag n) {u w : ℤ × ℤ} (h : grid.Adj u w) :
    Planar.squareLattice.Walk (nCoordPsi n u) (nCoordPsi n w) :=
  if hlt : nCoord n u < nCoord n w then
    have hf := diag_step_facts hn h
    have a1 : Planar.squareLattice.Adj (nCoordPsi n u) (nCoord n w, tCoord n u) := by
      rw [Planar.squareLattice_adj_iff]; simp only [nCoordPsi, and_true]; omega
    have a2 : Planar.squareLattice.Adj (nCoord n w, tCoord n u) (nCoordPsi n w) := by
      rw [Planar.squareLattice_adj_iff]; simp only [nCoordPsi, true_and]; omega
    Walk.cons a1 (Walk.cons a2 Walk.nil)
  else
    have hf := diag_step_facts hn h
    have a1 : Planar.squareLattice.Adj (nCoordPsi n u) (nCoord n u, tCoord n w) := by
      rw [Planar.squareLattice_adj_iff]; simp only [nCoordPsi, true_and]; omega
    have a2 : Planar.squareLattice.Adj (nCoord n u, tCoord n w) (nCoordPsi n w) := by
      rw [Planar.squareLattice_adj_iff]; simp only [nCoordPsi, and_true]; omega
    Walk.cons a1 (Walk.cons a2 Walk.nil)

/-- The refinement of a walk of the square lattice into a walk in the `(s, u)` coordinates. -/
def refineWalk {n : ℤ × ℤ} (hn : IsDiag n) :
    ∀ {u v : ℤ × ℤ}, grid.Walk u v → Planar.squareLattice.Walk (nCoordPsi n u) (nCoordPsi n v)
  | _, _, .nil => .nil
  | _, _, .cons h p => (diagStep hn h).append (refineWalk hn p)

theorem support_diagStep {n : ℤ × ℤ} (hn : IsDiag n) {u w : ℤ × ℤ} (h : grid.Adj u w) {y : ℤ × ℤ}
    (hy : y ∈ (diagStep hn h).support) :
    y = nCoordPsi n u ∨ y = nCoordPsi n w ∨ (y = nCoordPsi n u + (1, 0) ∧ nCoord n u < nCoord n w) ∨
      (y = nCoordPsi n w + (1, 0) ∧ ¬ nCoord n u < nCoord n w) := by
  unfold diagStep at hy
  split_ifs at hy with hlt
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    have := diag_step_facts hn h
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inl ⟨?_, hlt⟩))
      simp only [nCoordPsi, Prod.mk_add_mk]
      ext <;> simp
      omega
    · exact Or.inr (Or.inl rfl)
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    have := diag_step_facts hn h
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inr ⟨?_, hlt⟩))
      simp only [nCoordPsi, Prod.mk_add_mk]
      ext <;> simp
      omega
    · exact Or.inr (Or.inl rfl)

theorem mem_support_refineWalk {n : ℤ × ℤ} (hn : IsDiag n) {u v : ℤ × ℤ} (P : grid.Walk u v)
    {y : ℤ × ℤ} (hy : y ∈ (refineWalk hn P).support) :
    (∃ w ∈ P.support, y = nCoordPsi n w) ∨
      (∃ L ∈ P.support, ∃ R ∈ P.support, nCoord n R = nCoord n L + 1 ∧ y = nCoordPsi n L + (1, 0)) := by
  induction P with
  | nil => exact Or.inl ⟨_, Walk.start_mem_support _, by simpa [refineWalk] using hy⟩
  | @cons a b c h p ih =>
    simp only [refineWalk, Walk.mem_support_append_iff] at hy
    rcases hy with hy | hy
    · have hfacts := diag_step_facts hn h
      have hb : b ∈ (Walk.cons h p).support := by simp [Walk.support_cons]
      have ha : a ∈ (Walk.cons h p).support := by simp [Walk.support_cons]
      rcases support_diagStep hn h hy with rfl | rfl | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨a, ha, b, hb, by omega, rfl⟩
      · exact Or.inr ⟨b, hb, a, ha, by omega, rfl⟩
    · rcases ih hy with ⟨w, hw, rfl⟩ | ⟨L, hL, R, hR, h1, rfl⟩
      · exact Or.inl ⟨w, by simp [Walk.support_cons, hw], rfl⟩
      · exact Or.inr ⟨L, by simp [Walk.support_cons, hL], R, by simp [Walk.support_cons, hR], h1, rfl⟩

theorem diag_inj {n : ℤ × ℤ} (hn : IsDiag n) (x y : ℤ × ℤ) (h1 : nCoord n x = nCoord n y)
    (h2 : tCoord n x = tCoord n y) : x = y := by
  simp only [nCoord, tCoord] at h1 h2
  rcases hn with rfl | rfl | rfl | rfl <;> (ext <;> simp_all <;> omega)

theorem diag_parity {n : ℤ × ℤ} (hn : IsDiag n) (x : ℤ × ℤ) : (nCoord n x + tCoord n x) % 2 = 0 := by
  simp only [nCoord, tCoord]
  rcases hn with rfl | rfl | rfl | rfl <;> omega

theorem stripData_diag {n : ℤ × ℤ} (hn : IsDiag n) : StripData (nCoord n) (tCoord n) where
  inj := diag_inj hn
  step := by
    intro x y hxy
    have := diag_step_facts hn hxy
    omega
  strip := by
    intro p p' q q' P Q N M hP hQ hp hq hp' hq' hpq hqp'
    have key : ∀ {a b : ℤ × ℤ} (W : grid.Walk a b), (∀ v ∈ W.support, N ≤ nCoord n v ∧ nCoord n v ≤ M) →
        ∀ y ∈ (refineWalk hn W).support, N ≤ y.1 ∧ y.1 ≤ M := by
      intro a b W hW y hy
      rcases mem_support_refineWalk hn W hy with ⟨w, hw, rfl⟩ | ⟨L, hL, R, hR, h1, rfl⟩
      · exact hW w hw
      · have := hW R hR
        simp only [nCoordPsi, Prod.mk_add_mk, add_zero, nCoord] at this ⊢
        simp only [nCoord] at h1
        omega
    obtain ⟨v, hvP, hvQ⟩ := Planar.exists_mem_support_of_strip (refineWalk hn P) (refineWalk hn Q)
      (key P hP) (key Q hQ) hp hq hp' hq' hpq hqp'
    rcases mem_support_refineWalk hn P hvP with ⟨a, ha, rfl⟩ | ⟨L, hL, R, hR, h1, rfl⟩ <;>
      rcases mem_support_refineWalk hn Q hvQ with ⟨b, hb, hab⟩ | ⟨L', hL', R', hR', h1', hab⟩
    · have hab' := diag_inj hn a b (congrArg Prod.fst hab) (congrArg Prod.snd hab)
      exact ⟨a, ha, hab' ▸ hb⟩
    · exfalso
      have e1 := congrArg Prod.fst hab
      have e2 := congrArg Prod.snd hab
      have := diag_parity hn a
      have := diag_parity hn L'
      simp only [nCoordPsi, Prod.mk_add_mk] at e1 e2
      omega
    · exfalso
      have e1 := congrArg Prod.fst hab
      have e2 := congrArg Prod.snd hab
      have := diag_parity hn b
      have := diag_parity hn L
      simp only [nCoordPsi, Prod.mk_add_mk] at e1 e2
      omega
    · have e1 := congrArg Prod.fst hab
      have e2 := congrArg Prod.snd hab
      simp only [nCoordPsi, Prod.mk_add_mk] at e1 e2
      have := diag_inj hn L L' (by omega) (by omega)
      exact ⟨L, hL, this ▸ hL'⟩

end AhlbergHoffman.A2.PartD
