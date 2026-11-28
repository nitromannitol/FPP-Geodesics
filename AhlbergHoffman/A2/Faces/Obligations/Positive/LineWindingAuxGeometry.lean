/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.LineWindingAux

public section

open Filter SimpleGraph

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

private theorem lineWinding_support {u : ℤ × ℤ} {ℓ : ℤ → ℤ × ℤ}
    {c : squareLattice.Walk u u} {r : ℤ} (hc : c.IsCycle)
    (hlocal : ∀ d ∈ c.darts, InBox r d.fst ∨ InBox r d.snd →
      ∃ m : ℤ, d.toProd = (ℓ m, ℓ (m + 1)))
    {v : ℤ × ℤ} (hvBox : InBox r v) (hv : v ∈ c.support) : v ∈ Set.range ℓ := by
  have hstart : v ∈ c.darts.map (·.fst) := by
    have heq := Walk.map_fst_darts_append c
    rw [← heq] at hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hv
    · cases c with
      | nil => exact absurd hc.not_nil (by simp)
      | cons hadj p => simp
  obtain ⟨d, hd, hdfst⟩ := List.mem_map.mp hstart
  obtain ⟨m, hm⟩ := hlocal d hd (Or.inl (by simpa [hdfst] using hvBox))
  exact ⟨m, (congrArg Prod.fst hm).symm.trans hdfst⟩

/-- Normalized polygon windings with traversal numbers eventually agreeing at each edge. -/
theorem lineWinding_approximants {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) :
    let ℓ := lineOfRays Rm Rp
    ∃ (F : ℕ → ℤ × ℤ → ℤ) (N : ℕ → ℤ × ℤ → ℤ × ℤ → ℤ),
      (∀ n, IsWindingPair (F n) (N n)) ∧
      (∀ n z, F n z = 0 ∨ F n z = -1) ∧
      (∀ z i, ∀ᶠ n in atTop, N n z (z + unitVec i) = lineNet ℓ z (z + unitVec i)) ∧
      (∀ᶠ n in atTop, F n (leftFace (ℓ 0) (ℓ 1)) = 0) := by
  classical
  dsimp only
  let ℓ := lineOfRays Rm Rp
  have hℓ : IsLine squareLattice ℓ :=
    isLine_lineOfRays (Glue.isRay_planar hω.1 hRm.2) (Glue.isRay_planar hω.1 hRp.2)
      (hRm.1.trans hRp.1.symm) (Glue.treeLike_of_mem_rays hω.2.2 hRm hRp) hne
  choose u c hc hwindow hlocal using
    (fun n : ℕ => AhlbergHoffman.A2.PartC.exists_isCycle_lineOfRays hω hRm hRp hne n (n : ℤ))
  choose k hvals hleft using (fun n => lineWinding_cycle_values (hc n))
  let F : ℕ → ℤ × ℤ → ℤ := fun n z => winding (c n) z - k n
  refine ⟨F, fun n => walkNet (c n), ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, (isWindingPair_winding (c n)).antisymm⟩
    · intro z
      have := (isWindingPair_winding (c n)).up z
      dsimp [F]
      omega
    · intro z
      have := (isWindingPair_winding (c n)).right z
      dsimp [F]
      omega
  · intro n z
    rcases hvals n z with h | h <;> dsimp [F] <;> omega
  · intro z i
    have hbox : ∀ᶠ n : ℕ in atTop, InBox (n : ℤ) z := by
      filter_upwards [eventually_ge_atTop (Int.natAbs z.1 + Int.natAbs z.2 + 1)] with n hn
      have h1 := Int.natCast_natAbs z.1
      have h2 := Int.natCast_natAbs z.2
      have ha := abs_nonneg z.1
      have hb := abs_nonneg z.2
      have hh : (Int.natAbs z.1 : ℤ) + Int.natAbs z.2 + 1 ≤ n := by exact_mod_cast hn
      rcases abs_le.mp (le_refl (abs z.1)) with ⟨_, _⟩
      rcases abs_le.mp (le_refl (abs z.2)) with ⟨_, _⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
    by_cases hz : z ∈ Set.range ℓ
    · obtain ⟨m, rfl⟩ := hz
      filter_upwards [eventually_ge_atTop (m.natAbs + 1)] with n hn
      have hm : -(n : ℤ) < m ∧ m < n := by
        have habs := Int.natCast_natAbs m
        have hh : (m.natAbs : ℤ) + 1 ≤ n := by exact_mod_cast hn
        have := neg_abs_le m
        have := le_abs_self m
        omega
      have hprev := hwindow n (m - 1) (by omega) (by omega)
      rw [sub_add_cancel] at hprev
      have hnext := hwindow n m (by omega) (by omega)
      rw [IsCycle.walkNet_unitVec (hc n) hprev hnext, lineNet_unitVec hℓ]
    · filter_upwards [hbox] with n hn
      have hz' : z ∉ (c n).support := fun h =>
        hz (lineWinding_support (hc n) (hlocal n) hn h)
      rw [walkNet_eq_zero_of_notMem hz', lineNet_eq_zero_of_notMem hz]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := hwindow n 0 (by omega) (by omega)
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    have hh := hleft n d hd
    rw [show d.fst = ℓ 0 from congrArg Prod.fst he,
      show d.snd = ℓ 1 from congrArg Prod.snd he] at hh
    simpa [F, ℓ] using sub_eq_zero.mpr hh

end AhlbergHoffman.A2.Faces
