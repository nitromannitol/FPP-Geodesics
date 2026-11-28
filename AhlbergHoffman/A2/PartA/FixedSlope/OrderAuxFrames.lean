/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxPlanar
public import AhlbergHoffman.R418.Trap.Shift

/-! # Normal coordinates and separation for all eight half-planes -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_cut_frame {n : Z2} (hn : n ∈ eightNormals) :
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

theorem fixedCoords_sub (n : Z2) (g : ℕ → Z2) (a : Z2) :
    fixedCoords n (fun k => g k - a) =
      fun k => fixedCoords n g k + (-(normalCoord n a), -(transverseCoord n a)) := by
  funext k
  apply Prod.ext <;> dsimp [fixedCoords, normalCoord, transverseCoord] <;> ring

theorem fixed_below_sub_iff (n : Z2) (g h : ℕ → Z2) (a : Z2) :
    Planar.EventuallyBelow (fixedCoords n (fun k => g k - a))
      (fixedCoords n (fun k => h k - a)) ↔
      Planar.EventuallyBelow (fixedCoords n g) (fixedCoords n h) := by
  rw [fixedCoords_sub, fixedCoords_sub]
  exact R418.Trap.eventuallyBelow_add_iff _ _ _

theorem fixed_below_total {n : Z2} (hn : n ∈ eightNormals) {g h : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hh : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1)))
    (hgs : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hhs : Tendsto (fun k => normalCoord n (h k)) atTop atTop)
    (hdisj : ∃ K, ∀ i j, K ≤ i → K ≤ j → g i ≠ h j) :
    Planar.EventuallyBelow (fixedCoords n g) (fixedCoords n h) ∨
      Planar.EventuallyBelow (fixedCoords n h) (fixedCoords n g) := by
  obtain ⟨F, ⟨_, hF⟩ | ⟨_, hF⟩⟩ := fixed_cut_frame hn
  · have he (f : ℕ → Z2) : fixedCoords n f = F.R ∘ f := by
      funext k
      exact Prod.ext (hF _).1.symm (hF _).2.symm
    rw [he, he]
    apply Planar.eventuallyBelow_or_eventuallyBelow (fun k => F.adj (hg k)) (fun k => F.adj (hh k))
    · simpa only [Function.comp_apply, (hF _).1] using hgs
    · simpa only [Function.comp_apply, (hF _).1] using hhs
    · obtain ⟨K, hK⟩ := hdisj
      exact ⟨K, fun i j hi hj he => hK i j hi hj (F.injective he)⟩
  · have he (f : ℕ → Z2) : fixedCoords n f = fixedCoords (1, 1) (F.R ∘ f) := by
      rw [fixedCoords_diagonal]
      funext k
      exact Prod.ext (hF _).1.symm (hF _).2.symm
    rw [he, he]
    apply fixed_diagonal_below_total (fun k => F.adj (hg k)) (fun k => F.adj (hh k))
    · simpa only [Function.comp_apply, (hF _).1] using hgs
    · simpa only [Function.comp_apply, (hF _).1] using hhs
    · obtain ⟨K, hK⟩ := hdisj
      exact ⟨K, fun i j hi hj he => hK i j hi hj (F.injective he)⟩

/-- Reversed boundary and end orders force a meeting above any of the eight cuts. -/
theorem fixed_meet_boundary {n : Z2} (hn : n ∈ eightNormals) (a : Z2)
    {up lo : ℕ → Z2}
    (hup : ∀ k, Planar.squareLattice.Adj (up k) (up (k + 1)))
    (hlo : ∀ k, Planar.squareLattice.Adj (lo k) (lo (k + 1)))
    (hupH : ∀ k, normalCoord n a ≤ normalCoord n (up k))
    (hloH : ∀ k, normalCoord n a ≤ normalCoord n (lo k))
    (hup0 : normalCoord n (up 0) = normalCoord n a + cutThickness n)
    (hlo0 : normalCoord n (lo 0) = normalCoord n a + cutThickness n)
    (hord : transverseCoord n (up 0) < transverseCoord n (lo 0))
    (hups : Tendsto (fun k => normalCoord n (up k)) atTop atTop)
    (hlos : Tendsto (fun k => normalCoord n (lo k)) atTop atTop)
    (hbelow : Planar.EventuallyBelow (fixedCoords n lo) (fixedCoords n up)) :
    ∃ i j, up i = lo j := by
  let U := fun k => up k - a
  let L := fun k => lo k - a
  have hUa : ∀ k, Planar.squareLattice.Adj (U k) (U (k + 1)) := by
    intro k
    dsimp only [U]
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact Planar.squareLattice_adj_add_iff.mpr (hup k)
  have hLa : ∀ k, Planar.squareLattice.Adj (L k) (L (k + 1)) := by
    intro k
    dsimp only [L]
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact Planar.squareLattice_adj_add_iff.mpr (hlo k)
  have hnsub (z : Z2) : normalCoord n (z - a) = normalCoord n z - normalCoord n a := by
    dsimp [normalCoord]; ring
  have htsub (z : Z2) : transverseCoord n (z - a) = transverseCoord n z - transverseCoord n a := by
    dsimp [transverseCoord]; ring
  have hUs : Tendsto (fun k => normalCoord n (U k)) atTop atTop := by
    simp only [U, hnsub]
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hups.eventually (eventually_ge_atTop (M + normalCoord n a))] with k hk
    omega
  have hLs : Tendsto (fun k => normalCoord n (L k)) atTop atTop := by
    simp only [L, hnsub]
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hlos.eventually (eventually_ge_atTop (M + normalCoord n a))] with k hk
    omega
  have hbel : Planar.EventuallyBelow (fixedCoords n L) (fixedCoords n U) :=
    (fixed_below_sub_iff n lo up a).mpr hbelow
  obtain ⟨F, ⟨hthick, hF⟩ | ⟨hthick, hF⟩⟩ := fixed_cut_frame hn
  · have he (f : ℕ → Z2) : fixedCoords n f = F.R ∘ f := by
      funext k
      exact Prod.ext (hF _).1.symm (hF _).2.symm
    have hmeet := R418.Equal.exists_meet (F := F)
      (x := U 0) (y := L 0) (up := U) (lo := L) rfl rfl
      (fun k => Glue.grid_eq_squareLattice ▸ hUa k)
      (fun k => Glue.grid_eq_squareLattice ▸ hLa k)
      (by simpa only [(hF _).1] using hUs)
      (by simpa only [(hF _).1] using hLs)
      (by simpa only [R418.Trap.Below, he] using hbel)
      (R := 0)
      (fun k => by
        simp only [R418.Equal.Bnd, (hF _).1, (hF _).2, U, hnsub, htsub]
        have := hupH k
        rw [hthick] at hup0
        exact ⟨by omega, fun h => by omega⟩)
      (fun k => by
        simp only [R418.Equal.Bnd, (hF _).1, (hF _).2, L, hnsub, htsub]
        have := hloH k
        rw [hthick] at hlo0
        exact ⟨by omega, fun h => by omega⟩)
      (by simp only [(hF _).1, U, L, hnsub]; omega)
      (by simp only [(hF _).2, U, L, htsub]; omega)
    obtain ⟨i, j, hij⟩ := hmeet
    exact ⟨i, j, by simpa only [U, L, sub_left_inj] using hij⟩
  · have he (f : ℕ → Z2) : fixedCoords n f = fixedCoords (1, 1) (F.R ∘ f) := by
      rw [fixedCoords_diagonal]
      funext k
      exact Prod.ext (hF _).1.symm (hF _).2.symm
    have hmeet := fixed_diagonal_meet_boundary (fun k => F.adj (hUa k)) (fun k => F.adj (hLa k))
      (fun k => by simpa only [(hF _).1, U, hnsub] using sub_nonneg.mpr (hupH k))
      (fun k => by simpa only [(hF _).1, L, hnsub] using sub_nonneg.mpr (hloH k))
      (by simp only [(hF _).1, U, hnsub]; omega)
      (by simp only [(hF _).1, L, hnsub]; omega)
      (by simp only [(hF _).2, U, L, htsub]; omega)
      (by simpa only [Function.comp_apply, (hF _).1] using hUs)
      (by simpa only [Function.comp_apply, (hF _).1] using hLs)
      (by simpa only [he, Function.comp_def] using hbel)
    obtain ⟨i, j, hij⟩ := hmeet
    exact ⟨i, j, by simpa only [U, L, sub_left_inj] using F.injective hij⟩

end AhlbergHoffman.A2.PartA
