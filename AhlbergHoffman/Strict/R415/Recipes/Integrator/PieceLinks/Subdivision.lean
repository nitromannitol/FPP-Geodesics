module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.WallPartition

/-! # Integer-indexed subdivision with the original endpoint occurrences

The wall occurrence is chosen once per cut and
is shared by the two incident subpaths. Repeated vertices are allowed.
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

theorem exists_subdivision (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (hn : 0 < n) (ρ : ℝ) (hρ : 2 * ρ < 1)
    (W : ℤ → ParametrizedWalk) (offset : ℤ → ℝ)
    (hW : ∀ j : ℤ, TrackedWall frame n j (offset j) ρ (W j))
    {x y : ℤ × ℤ} (q : grid.Walk x y) (j : ℤ) (m : ℕ) (hm : 0 < m)
    (a b : ℤ) (hx : x = (W j).1.1 a) (hy : y = (W (j + m)).1.1 b) :
    ∃ k : ℕ → ℕ, ∃ r : ℕ → ℤ,
      Monotone k ∧ k 0 = 0 ∧ k m = q.length ∧ r 0 = a ∧ r m = b ∧
      (∀ ν ≤ m, k ν ≤ q.length ∧ q.getVert (k ν) = (W (j + ν)).1.1 (r ν)) := by
  obtain ⟨kf, hmono, hk0, hkm, hspec, _⟩ := regular_wall_partition frame n hn j ρ hρ ⟨m, hm⟩
    (fun i => offset (j + i.val)) (fun i => W (j + i.val))
    (fun i => by simpa only [Int.cast_add, Int.cast_natCast] using hW (j + i.val)) q a b
    (by simpa only [Fin.val_zero, Nat.cast_zero, add_zero] using hx)
    (by change y = (W (j + (m : ℤ))).1.1 b; exact hy)
  let idx (ν : ℕ) : Fin (m + 1) := ⟨min ν m, by omega⟩
  let k (ν : ℕ) := kf (idx ν)
  let r (ν : ℕ) := if ν = 0 then a else if ν = m then b
    else Classical.choose (hspec (idx ν)).2
  have hi0 : idx 0 = 0 := Fin.ext (by simp [idx])
  have him : idx m = Fin.last m := Fin.ext (by simp [idx])
  have hr0 : r 0 = a := by simp only [r, ite_true]
  have hrm : r m = b := by simp only [r, hm.ne', ite_false, ite_true]
  refine ⟨k, r, ?_, (by change kf (idx 0) = 0; rw [hi0]; exact hk0), (by change kf (idx m) = q.length; rw [him]; exact hkm), hr0, hrm, ?_⟩
  · intro ν ν' hν
    exact hmono.monotone (Fin.mk_le_mk.mpr (min_le_min hν le_rfl))
  · intro ν hν
    have hi : (idx ν).val = ν := min_eq_left hν
    refine ⟨(hspec (idx ν)).1, ?_⟩
    by_cases h0 : ν = 0
    · subst ν
      rw [show k 0 = 0 from (by change kf (idx 0) = 0; rw [hi0]; exact hk0), hr0, SimpleGraph.Walk.getVert_zero]
      simpa only [Nat.cast_zero, add_zero] using hx
    by_cases he : ν = m
    · subst ν
      rw [show k m = q.length from (by change kf (idx m) = q.length; rw [him]; exact hkm), hrm, SimpleGraph.Walk.getVert_length]
      exact hy
    · have hh := Classical.choose_spec (hspec (idx ν)).2
      simpa only [k, r, h0, he, ite_false, hi] using hh

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
