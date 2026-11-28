/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxDiagonal

/-! # Crossings from peaks of a diagonal half-plane boundary -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem diagonalEdge_meets_peak {x y q : Z2}
    (hxy : Planar.squareLattice.Adj x y) (hx : 0 ≤ x.1 + x.2) (hy : 0 ≤ y.1 + y.2)
    (hq : q.1 + q.2 = 1) {k : ℕ} (hk : k ≤ 8)
    (hfst : (compareDiagonalEdge x y k).1 < 4)
    (hsnd : (compareDiagonalEdge x y k).2 = 4 * (q.2 - q.1)) : x = q ∨ y = q := by
  have hcoord : (x.1 = q.1 ∧ x.2 = q.2) ∨ (y.1 = q.1 ∧ y.2 = q.2) := by
    rw [Planar.squareLattice_adj_iff] at hxy
    simp only [compareDiagonalEdge] at hfst hsnd
    split_ifs at hfst hsnd
    all_goals
      interval_cases k <;>
        norm_num [compareDiagonal, compareDiagonalEast, compareDiagonalNorth,
          Prod.fst_add, Prod.snd_add] at hfst hsnd <;> omega
  exact hcoord.imp (fun h => Prod.ext h.1 h.2) (fun h => Prod.ext h.1 h.2)

private theorem diagonal_prefix_bounds {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hH : ∀ k, 0 ≤ (g k).1 + (g k).2) {μ : ℕ} {M : ℤ}
    (hμ : (g μ).1 + (g μ).2 = M) (hpre : ∀ k < μ, (g k).1 + (g k).2 < M)
    {k : ℕ} (hk : k ≤ 8 * μ) :
    0 ≤ (compareDiagonalPath g k).1 ∧ (compareDiagonalPath g k).1 ≤ 4 * M := by
  by_cases he : k = 8 * μ
  · rw [he, compareDiagonalPath_mul_eight hg]
    change 0 ≤ 4 * ((g μ).1 + (g μ).2) ∧ 4 * ((g μ).1 + (g μ).2) ≤ 4 * M
    have := hH μ
    omega
  have h₁ : (g (k / 8)).1 + (g (k / 8)).2 ≤ M := (hpre _ (by omega)).le
  have h₂ : (g (k / 8 + 1)).1 + (g (k / 8 + 1)).2 ≤ M := by
    by_cases he' : k / 8 + 1 = μ
    · rw [he', hμ]
    · exact (hpre _ (by omega)).le
  have hb := fixed_diagonalEdge_fst_bounds (hg (k / 8)) (Nat.mod_lt k (by omega)).le
  have h₃ := hH (k / 8)
  have h₄ := hH (k / 8 + 1)
  change min (4 * ((g (k / 8)).1 + (g (k / 8)).2))
      (4 * ((g (k / 8 + 1)).1 + (g (k / 8 + 1)).2)) ≤
      (compareDiagonalPath g k).1 ∧
    (compareDiagonalPath g k).1 ≤ max (4 * ((g (k / 8)).1 + (g (k / 8)).2))
      (4 * ((g (k / 8 + 1)).1 + (g (k / 8 + 1)).2)) at hb
  omega

/-- Forward walks with reversed peak and end orders in the diagonal half-plane meet. -/
theorem fixed_diagonal_meet_boundary {up lo : ℕ → Z2}
    (hup : ∀ k, Planar.squareLattice.Adj (up k) (up (k + 1)))
    (hlo : ∀ k, Planar.squareLattice.Adj (lo k) (lo (k + 1)))
    (hupH : ∀ k, 0 ≤ (up k).1 + (up k).2)
    (hloH : ∀ k, 0 ≤ (lo k).1 + (lo k).2)
    (hup0 : (up 0).1 + (up 0).2 = 1) (hlo0 : (lo 0).1 + (lo 0).2 = 1)
    (hord : (up 0).2 - (up 0).1 < (lo 0).2 - (lo 0).1)
    (hups : Tendsto (fun k => (up k).1 + (up k).2) atTop atTop)
    (hlos : Tendsto (fun k => (lo k).1 + (lo k).2) atTop atTop)
    (hbelow : Planar.EventuallyBelow (fixedCoords (1, 1) lo) (fixedCoords (1, 1) up)) :
    ∃ i j, up i = lo j := by
  have hstep {g : ℕ → Z2} (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) :
      ∀ k, (g (k + 1)).1 + (g (k + 1)).2 ≤ (g k).1 + (g k).2 + 1 := by
    intro k
    have h := hg k
    rw [Planar.squareLattice_adj_iff] at h
    omega
  obtain ⟨M, hM, hM0⟩ := (hbelow.and (eventually_ge_atTop (1 : ℤ))).exists
  obtain ⟨μ, hμ, hμM, hμpre⟩ := fixed_firstHit_spec
    (f := fun k => ((up k).1 + (up k).2, (up k).2 - (up k).1))
    (hstep hup) hups (by change _ + _ ≤ M; omega)
  obtain ⟨ν, hν, hνM, hνpre⟩ := fixed_firstHit_spec
    (f := fun k => ((lo k).1 + (lo k).2, (lo k).2 - (lo k).1))
    (hstep hlo) hlos (by change _ + _ ≤ M; omega)
  simp only [fixedCoords_diagonal, hμ, hν] at hM
  let U := compareDiagonalPath up
  let L := compareDiagonalPath lo
  have hUa := compareDiagonalPath_adj hup
  have hLa := compareDiagonalPath_adj hlo
  have hU0 : (U 0).1 = 4 ∧ (U 0).2 = 4 * ((up 0).2 - (up 0).1) := by
    dsimp only [U]
    rw [compareDiagonalPath_zero hup]
    exact ⟨by change 4 * (_ + _) = 4; omega, rfl⟩
  have hL0 : (L 0).1 = 4 ∧ (L 0).2 = 4 * ((lo 0).2 - (lo 0).1) := by
    dsimp only [L]
    rw [compareDiagonalPath_zero hlo]
    exact ⟨by change 4 * (_ + _) = 4; omega, rfl⟩
  let P := R418.Equal.prep 5 U
  let Q := R418.Equal.prep 5 L
  have hPa := R418.Equal.prep_adj 5 hUa
  have hQa := R418.Equal.prep_adj 5 hLa
  have hP0 := R418.Equal.prep_zero 5 U
  have hQ0 := R418.Equal.prep_zero 5 L
  have hPend : P (5 + 8 * μ) = compareDiagonal (up μ) := by
    dsimp only [P, U]
    rw [R418.Equal.prep_of_ge 5 _ (by omega), Nat.add_sub_cancel_left,
      compareDiagonalPath_mul_eight hup]
  have hQend : Q (5 + 8 * ν) = compareDiagonal (lo ν) := by
    dsimp only [Q, L]
    rw [R418.Equal.prep_of_ge 5 _ (by omega), Nat.add_sub_cancel_left,
      compareDiagonalPath_mul_eight hlo]
  have hbound {g : ℕ → Z2} (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
      (hH : ∀ k, 0 ≤ (g k).1 + (g k).2) (hg0 : (g 0).1 + (g 0).2 = 1)
      {m : ℕ} (hm : (g m).1 + (g m).2 = M)
      (hpre : ∀ k < m, (g k).1 + (g k).2 < M) :
      ∀ k ≤ 5 + 8 * m, -1 ≤ (R418.Equal.prep 5 (compareDiagonalPath g) k).1 ∧
        (R418.Equal.prep 5 (compareDiagonalPath g) k).1 ≤ 4 * M := by
    intro k hk
    by_cases hk5 : k < 5
    · rw [R418.Equal.prep_of_lt 5 _ hk5, compareDiagonalPath_zero hg]
      change -1 ≤ 4 * ((g 0).1 + (g 0).2) - 5 + k ∧
        4 * ((g 0).1 + (g 0).2) - 5 + k ≤ 4 * M
      omega
    · rw [R418.Equal.prep_of_ge 5 _ (by omega)]
      have h := diagonal_prefix_bounds hg hH hm hpre (k := k - 5) (by omega)
      exact ⟨by omega, h.2⟩
  have hPs : ∀ v ∈ (Planar.seqWalk P hPa 0 (5 + 8 * μ)).support,
      -1 ≤ v.1 ∧ v.1 ≤ 4 * M := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff _ _ _ _).mp hv
    simpa only [P, U, Nat.zero_add] using hbound hup hupH hup0 hμM hμpre k hk
  have hQs : ∀ v ∈ (Planar.seqWalk Q hQa 0 (5 + 8 * ν)).support,
      -1 ≤ v.1 ∧ v.1 ≤ 4 * M := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff _ _ _ _).mp hv
    simpa only [Q, L, Nat.zero_add] using hbound hlo hloH hlo0 hνM hνpre k hk
  obtain ⟨v, hvP, hvQ⟩ := Planar.exists_mem_support_of_strip
    (Planar.seqWalk P hPa 0 (5 + 8 * μ)) (Planar.seqWalk Q hQa 0 (5 + 8 * ν))
    hPs hQs (by dsimp only [P]; omega) (by dsimp only [Q]; omega)
    (by rw [Nat.zero_add, hPend]; change 4 * (_ + _) = 4 * M; omega)
    (by rw [Nat.zero_add, hQend]; change 4 * (_ + _) = 4 * M; omega)
    (by dsimp only [P, Q]; omega)
    (by rw [Nat.zero_add, Nat.zero_add, hPend, hQend];
        change 4 * (_ - _) < 4 * (_ - _); omega)
  obtain ⟨i, _, hiv⟩ := (Planar.mem_support_seqWalk_iff _ _ _ _).mp hvP
  obtain ⟨j, _, hjv⟩ := (Planar.mem_support_seqWalk_iff _ _ _ _).mp hvQ
  have he : P i = Q j := by simpa only [Nat.zero_add] using hiv.trans hjv.symm
  by_cases hi : i < 5 <;> by_cases hj : j < 5
  · dsimp only [P, Q] at he
    rw [R418.Equal.prep_of_lt 5 _ hi, R418.Equal.prep_of_lt 5 _ hj] at he
    have ht := congrArg Prod.snd he
    omega
  · dsimp only [P, Q] at he
    rw [R418.Equal.prep_of_lt 5 _ hi, R418.Equal.prep_of_ge 5 _ (by omega)] at he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have hh := diagonalEdge_meets_peak (hlo ((j - 5) / 8))
      (hloH _) (hloH _) hup0 (Nat.mod_lt (j - 5) (by omega)).le
      (by change (L (j - 5)).1 < 4; dsimp only at h₁; omega)
      (by change (L (j - 5)).2 = _; dsimp only at h₂; omega)
    rcases hh with hh | hh
    · exact ⟨0, (j - 5) / 8, hh.symm⟩
    · exact ⟨0, (j - 5) / 8 + 1, hh.symm⟩
  · dsimp only [P, Q] at he
    rw [R418.Equal.prep_of_ge 5 _ (by omega), R418.Equal.prep_of_lt 5 _ hj] at he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have hh := diagonalEdge_meets_peak (hup ((i - 5) / 8))
      (hupH _) (hupH _) hlo0 (Nat.mod_lt (i - 5) (by omega)).le
      (by change (U (i - 5)).1 < 4; dsimp only at h₁; omega)
      (by change (U (i - 5)).2 = _; dsimp only at h₂; omega)
    rcases hh with hh | hh
    · exact ⟨(i - 5) / 8, 0, hh⟩
    · exact ⟨(i - 5) / 8 + 1, 0, hh⟩
  · dsimp only [P, Q] at he
    rw [R418.Equal.prep_of_ge 5 _ (by omega), R418.Equal.prep_of_ge 5 _ (by omega)] at he
    obtain ⟨k, l, _, _, hkl⟩ := compareDiagonalPath_meet hup hlo he
    exact ⟨k, l, hkl⟩

end AhlbergHoffman.A2.PartA
