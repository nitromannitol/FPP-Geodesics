/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.CompareAuxDiagonal
public import AhlbergHoffman.R418.Three.Planar

/-! # Separation above axial and staircase cuts -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem meet_of_halfPlane_between {A B C : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    {N : ℤ} (hA0 : (A 0).1 = N) (hB0 : (B 0).1 = N) (hC0 : (C 0).1 = N)
    (hab : (A 0).2 < (B 0).2) (hbc : (B 0).2 < (C 0).2)
    (hAs : ∀ k, N ≤ (A k).1) (hBs : ∀ k, N ≤ (B k).1)
    (hCs : ∀ k, N ≤ (C k).1)
    (hBt : Tendsto (fun k => (B k).1) atTop atTop)
    {i j : ℕ} (hAC : A i = C j) :
    (∃ k l, B k = A l) ∨ (∃ k l, B k = C l) := by
  let f : Z2 → Z2 := fun z => z + (-N, 0)
  have hadj {x y : Z2} (h : Planar.squareLattice.Adj x y) :
      Planar.squareLattice.Adj (f x) (f y) := Planar.squareLattice_adj_add_iff.2 h
  have hf (z : Z2) (hz : z.1 = N) : f z = (0, z.2) := by
    apply Prod.ext <;> simp [f, hz]
  have hBt' : Tendsto (fun k => (f (B k)).1) atTop atTop := by
    change Tendsto (fun k => (B k).1 + -N) atTop atTop
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hBt.eventually (eventually_ge_atTop (M + N))] with k hk
    omega
  obtain ⟨k, ⟨l, _, h⟩ | ⟨l, _, h⟩⟩ := R418.Three.exists_meet_of_between
    (fun k => hadj (hA k)) (fun k => hadj (hB k)) (fun k => hadj (hC k))
    (hf _ hA0) (hf _ hB0) (hf _ hC0) hab hbc
    (fun k => by change 0 ≤ (A k).1 + -N; have := hAs k; omega)
    (fun k => by change 0 ≤ (B k).1 + -N; have := hBs k; omega)
    (fun k => by change 0 ≤ (C k).1 + -N; have := hCs k; omega)
    hBt' (congrArg f hAC)
  · exact Or.inl ⟨k, l, add_right_cancel h⟩
  · exact Or.inr ⟨k, l, add_right_cancel h⟩

private theorem diagonalEdge_fst_ge {a b : Z2} {k : ℕ} (hk : k ≤ 8)
    {N : ℤ} (ha : N ≤ (compareDiagonal a).1) (hb : N ≤ (compareDiagonal b).1) :
    N ≤ (compareDiagonalEdge a b k).1 := by
  simp only [compareDiagonalEdge]
  split_ifs
  all_goals
    interval_cases k <;>
      norm_num [compareDiagonal, compareDiagonalEast, compareDiagonalNorth, Prod.fst_add] at * <;>
      omega

private theorem meet_of_diagonal_between {A B C : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    {N : ℤ}
    (hA0 : (A 0).1 + (A 0).2 = N)
    (hB0 : (B 0).1 + (B 0).2 = N)
    (hC0 : (C 0).1 + (C 0).2 = N)
    (hab : (A 0).2 - (A 0).1 < (B 0).2 - (B 0).1)
    (hbc : (B 0).2 - (B 0).1 < (C 0).2 - (C 0).1)
    (hAs : ∀ k, N ≤ (A k).1 + (A k).2)
    (hBs : ∀ k, N ≤ (B k).1 + (B k).2)
    (hCs : ∀ k, N ≤ (C k).1 + (C k).2)
    (hBt : Tendsto (fun k => (B k).1 + (B k).2) atTop atTop)
    {i j : ℕ} (hAC : A i = C j) :
    (∃ k l, B k = A l) ∨ (∃ k l, B k = C l) := by
  have hge {g : ℕ → Z2}
      (hs : ∀ k, N ≤ (g k).1 + (g k).2) (k : ℕ) :
      4 * N ≤ (compareDiagonalPath g k).1 := by
    apply diagonalEdge_fst_ge (Nat.mod_lt k (by omega)).le
    · change 4 * N ≤ 4 * ((g (k / 8)).1 + (g (k / 8)).2)
      have := hs (k / 8)
      omega
    · change 4 * N ≤ 4 * ((g (k / 8 + 1)).1 + (g (k / 8 + 1)).2)
      have := hs (k / 8 + 1)
      omega
  have ht : Tendsto (fun k => (compareDiagonalPath B k).1) atTop atTop := by
    apply compareDiagonalPath_tendsto hB
    change Tendsto (fun k => 4 * ((B k).1 + (B k).2)) atTop atTop
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hBt.eventually (eventually_ge_atTop (max M 0))] with k hk
    omega
  have he : compareDiagonalPath A (8 * i) = compareDiagonalPath C (8 * j) := by
    rw [compareDiagonalPath_mul_eight hA, compareDiagonalPath_mul_eight hC, hAC]
  have h := meet_of_halfPlane_between
    (compareDiagonalPath_adj hA) (compareDiagonalPath_adj hB) (compareDiagonalPath_adj hC)
    (N := 4 * N)
    (by rw [compareDiagonalPath_zero hA]; change 4 * ((A 0).1 + (A 0).2) = 4 * N; omega)
    (by rw [compareDiagonalPath_zero hB]; change 4 * ((B 0).1 + (B 0).2) = 4 * N; omega)
    (by rw [compareDiagonalPath_zero hC]; change 4 * ((C 0).1 + (C 0).2) = 4 * N; omega)
    (by rw [compareDiagonalPath_zero hA, compareDiagonalPath_zero hB];
        change 4 * ((A 0).2 - (A 0).1) < 4 * ((B 0).2 - (B 0).1); omega)
    (by rw [compareDiagonalPath_zero hB, compareDiagonalPath_zero hC];
        change 4 * ((B 0).2 - (B 0).1) < 4 * ((C 0).2 - (C 0).1); omega)
    (hge hAs) (hge hBs) (hge hCs) ht he
  rcases h with ⟨k, l, h⟩ | ⟨k, l, h⟩
  · obtain ⟨k', l', _, _, h'⟩ := compareDiagonalPath_meet hB hA h
    exact Or.inl ⟨k', l', h'⟩
  · obtain ⟨k', l', _, _, h'⟩ := compareDiagonalPath_meet hB hC h
    exact Or.inr ⟨k', l', h'⟩

private theorem exists_cut_frame {n : Z2} (hn : n ∈ eightNormals) :
    ∃ F : R418.Frame,
      (cutThickness n = 0 ∧ ∀ z : Z2,
        (F.R z).1 = normalCoord n z ∧ (F.R z).2 = transverseCoord n z) ∨
      (cutThickness n = 1 ∧ ∀ z : Z2,
        (F.R z).1 + (F.R z).2 = normalCoord n z ∧
        (F.R z).2 - (F.R z).1 = transverseCoord n z) := by
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨R418.Frame.std, Or.inl ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.std, normalCoord, transverseCoord]
  · refine ⟨R418.Frame.std.turn.turn.turn, Or.inl ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.turn, R418.Frame.std, normalCoord, transverseCoord]
  · refine ⟨R418.Frame.std.turn.turn, Or.inl ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.turn, R418.Frame.std, normalCoord, transverseCoord]
  · refine ⟨R418.Frame.std.turn, Or.inl ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.turn, R418.Frame.std, normalCoord, transverseCoord]
  · refine ⟨R418.Frame.std, Or.inr ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.std, normalCoord, transverseCoord, sub_eq_add_neg, add_comm]
  · refine ⟨R418.Frame.std.turn, Or.inr ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.turn, R418.Frame.std, normalCoord, transverseCoord]
    ring
  · refine ⟨R418.Frame.std.turn.turn.turn, Or.inr ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.turn, R418.Frame.std, normalCoord, transverseCoord] <;> ring
  · refine ⟨R418.Frame.std.turn.turn, Or.inr ⟨by norm_num [cutThickness], ?_⟩⟩
    intro z; constructor <;> simp [R418.Frame.turn, R418.Frame.std, normalCoord, transverseCoord]
    ring

/-- A ray between two meeting paths above an axial or diagonal cut meets one of them. -/
theorem exists_meet_of_cut_between {n : Z2} (hn : n ∈ eightNormals)
    {A B C : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hB0 : normalCoord n (B 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hab : transverseCoord n (A 0) < transverseCoord n (B 0))
    (hbc : transverseCoord n (B 0) < transverseCoord n (C 0))
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hBs : ∀ k, cutThickness n ≤ normalCoord n (B k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (hBt : Tendsto (fun k => normalCoord n (B k)) atTop atTop)
    {i j : ℕ} (hAC : A i = C j) :
    (∃ k l, B k = A l) ∨ (∃ k l, B k = C l) := by
  obtain ⟨F, ⟨_, hF⟩ | ⟨_, hF⟩⟩ := exists_cut_frame hn
  · have h := meet_of_halfPlane_between (fun k => F.adj (hA k))
      (fun k => F.adj (hB k)) (fun k => F.adj (hC k))
      (N := cutThickness n)
      ((hF _).1.trans hA0) ((hF _).1.trans hB0) ((hF _).1.trans hC0)
      (by simpa only [(hF _).2, (hF _).2] using hab)
      (by simpa only [(hF _).2, (hF _).2] using hbc)
      (fun k => by simpa only [(hF _).1] using hAs k)
      (fun k => by simpa only [(hF _).1] using hBs k)
      (fun k => by simpa only [(hF _).1] using hCs k)
      (by simpa only [(hF _).1] using hBt) (congrArg F.R hAC)
    rcases h with ⟨k, l, h⟩ | ⟨k, l, h⟩
    · exact Or.inl ⟨k, l, F.injective h⟩
    · exact Or.inr ⟨k, l, F.injective h⟩
  · have h := meet_of_diagonal_between (fun k => F.adj (hA k))
      (fun k => F.adj (hB k)) (fun k => F.adj (hC k))
      (N := cutThickness n)
      ((hF _).1.trans hA0) ((hF _).1.trans hB0) ((hF _).1.trans hC0)
      (by simpa only [(hF _).2, (hF _).2] using hab)
      (by simpa only [(hF _).2, (hF _).2] using hbc)
      (fun k => by simpa only [(hF _).1] using hAs k)
      (fun k => by simpa only [(hF _).1] using hBs k)
      (fun k => by simpa only [(hF _).1] using hCs k)
      (by simpa only [(hF _).1] using hBt) (congrArg F.R hAC)
    rcases h with ⟨k, l, h⟩ | ⟨k, l, h⟩
    · exact Or.inl ⟨k, l, F.injective h⟩
    · exact Or.inr ⟨k, l, F.injective h⟩

end AhlbergHoffman.A2.PartA
