/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.CompareAuxDiagonal

/-! # First hits and end order in diagonal coordinates -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

@[simp] theorem fixedCoords_diagonal (g : ℕ → Z2) :
    fixedCoords (1, 1) g = fun k => ((g k).1 + (g k).2, (g k).2 - (g k).1) := by
  funext k
  simp [fixedCoords, normalCoord, transverseCoord, sub_eq_add_neg, add_comm]

theorem fixed_firstHit_spec {f : ℕ → Z2}
    (hf : ∀ k, (f (k + 1)).1 ≤ (f k).1 + 1)
    (hs : Tendsto (fun k => (f k).1) atTop atTop) {M : ℤ} (hM : (f 0).1 ≤ M) :
    ∃ μ, Planar.firstHit f M = f μ ∧ (f μ).1 = M ∧ ∀ k < μ, (f k).1 < M := by
  have hivt : ∀ j, M ≤ (f j).1 → ∃ k ≤ j, (f k).1 = M := by
    intro j
    induction j with
    | zero => intro h; exact ⟨0, le_rfl, le_antisymm hM h⟩
    | succ j ih =>
      intro h
      by_cases hj : M ≤ (f j).1
      · obtain ⟨k, hk, he⟩ := ih hj
        exact ⟨k, by omega, he⟩
      · exact ⟨j + 1, le_rfl, by have := hf j; omega⟩
  obtain ⟨j, hj⟩ := (hs.eventually (eventually_ge_atTop M)).exists
  obtain ⟨k, _, hk⟩ := hivt j hj
  have hne : {k | (f k).1 = M}.Nonempty := ⟨k, hk⟩
  refine ⟨sInf {k | (f k).1 = M}, rfl, Nat.sInf_mem hne, ?_⟩
  intro j hj
  by_contra h
  obtain ⟨k, hk, he⟩ := hivt j (by omega)
  exact Nat.notMem_of_lt_sInf (hk.trans_lt hj) he

theorem fixed_diagonalEdge_fst_bounds {x y : Z2} (hxy : Planar.squareLattice.Adj x y)
    {k : ℕ} (hk : k ≤ 8) :
    min (compareDiagonal x).1 (compareDiagonal y).1 ≤ (compareDiagonalEdge x y k).1 ∧
      (compareDiagonalEdge x y k).1 ≤ max (compareDiagonal x).1 (compareDiagonal y).1 := by
  have hE (j : ℕ) (hj : j ≤ 8) :
      0 ≤ (compareDiagonalEast j).1 ∧ (compareDiagonalEast j).1 ≤ 4 := by
    interval_cases j <;> norm_num [compareDiagonalEast]
  have hN (j : ℕ) (hj : j ≤ 8) :
      0 ≤ (compareDiagonalNorth j).1 ∧ (compareDiagonalNorth j).1 ≤ 4 := by
    interval_cases j <;> norm_num [compareDiagonalNorth]
  have he := hE k hk
  have hn := hN k hk
  have he' := hE (8 - k) (by omega)
  have hn' := hN (8 - k) (by omega)
  rw [Planar.squareLattice_adj_iff] at hxy
  simp only [compareDiagonalEdge]
  split_ifs <;> simp only [compareDiagonal, Prod.fst_add] <;> omega

/-- Coordinates of the staircases before their last step. -/
private theorem fixed_diagonal_staircase_facts {k : ℕ} (hk : k ≤ 7) :
    (compareDiagonalEast k).1 ≤ 3 ∧ (compareDiagonalNorth k).1 ≤ 4 ∧
      ((compareDiagonalNorth k).1 = 4 → (compareDiagonalNorth k).2 = 3) := by
  interval_cases k <;> decide

theorem fixed_diagonal_firstHit_bounds {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hs : Tendsto (fun k => (g k).1 + (g k).2) atTop atTop) :
    ∀ᶠ M : ℤ in atTop,
      4 * (Planar.firstHit (fixedCoords (1, 1) g) M).2 - 1 ≤
        (Planar.firstHit (compareDiagonalPath g) (4 * M)).2 ∧
      (Planar.firstHit (compareDiagonalPath g) (4 * M)).2 ≤
        4 * (Planar.firstHit (fixedCoords (1, 1) g) M).2 := by
  have hstep : ∀ k, (g (k + 1)).1 + (g (k + 1)).2 ≤ (g k).1 + (g k).2 + 1 := by
    intro k
    have h := hg k
    rw [Planar.squareLattice_adj_iff] at h
    omega
  have hd := compareDiagonalPath_tendsto hg (show
      Tendsto (fun k => (compareDiagonal (g k)).1) atTop atTop from
        tendsto_atTop.2 fun M => by
          filter_upwards [hs.eventually (eventually_ge_atTop (max M 0))] with k hk
          change M ≤ 4 * ((g k).1 + (g k).2)
          omega)
  filter_upwards [eventually_ge_atTop ((g 0).1 + (g 0).2 + 1)] with M hM
  obtain ⟨μ, hμ, hμM, hpre⟩ := fixed_firstHit_spec
    (f := fun k => ((g k).1 + (g k).2, (g k).2 - (g k).1))
    hstep hs (by change _ + _ ≤ M; omega)
  change (g μ).1 + (g μ).2 = M at hμM
  have hμpos : 0 < μ := by
    by_contra h
    have hzero : μ = 0 := by omega
    rw [hzero] at hμM
    omega
  obtain ⟨ν, hν, hνM, hνpre⟩ := Planar.firstHit_spec (compareDiagonalPath_adj hg) hd
    (M := 4 * M) (by rw [compareDiagonalPath_zero hg]; change 4 * (_ + _) ≤ 4 * M; omega)
  have hupper : ν ≤ 8 * μ := by
    by_contra h
    have h := hνpre (8 * μ) (by omega)
    rw [compareDiagonalPath_mul_eight hg] at h
    change 4 * ((g μ).1 + (g μ).2) < 4 * M at h
    omega
  have hlower : 8 * (μ - 1) ≤ ν := by
    by_contra h
    have h₁ := hpre (ν / 8) (by omega)
    have h₂ := hpre (ν / 8 + 1) (by omega)
    change (g (ν / 8)).1 + (g (ν / 8)).2 < M at h₁
    change (g (ν / 8 + 1)).1 + (g (ν / 8 + 1)).2 < M at h₂
    have hb := (fixed_diagonalEdge_fst_bounds (hg (ν / 8))
      (k := ν % 8) (Nat.mod_lt ν (by omega)).le).2
    change (compareDiagonalPath g ν).1 ≤
      max (4 * ((g (ν / 8)).1 + (g (ν / 8)).2))
        (4 * ((g (ν / 8 + 1)).1 + (g (ν / 8 + 1)).2)) at hb
    omega
  simp only [fixedCoords_diagonal]
  rw [hμ, hν]
  change 4 * ((g μ).2 - (g μ).1) - 1 ≤ (compareDiagonalPath g ν).2 ∧
    (compareDiagonalPath g ν).2 ≤ 4 * ((g μ).2 - (g μ).1)
  by_cases he : ν = 8 * μ
  · rw [he, compareDiagonalPath_mul_eight hg]
    change 4 * (_ - _) - 1 ≤ 4 * (_ - _) ∧ 4 * (_ - _) ≤ 4 * (_ - _)
    omega
  have hdiv : ν / 8 = μ - 1 := by omega
  have hnext : μ - 1 + 1 = μ := by omega
  have hprev := hpre (μ - 1) (by omega)
  change (g (μ - 1)).1 + (g (μ - 1)).2 < M at hprev
  have ha := hg (μ - 1)
  rw [hnext, Planar.squareLattice_adj_iff] at ha
  change (compareDiagonalEdge (g (ν / 8)) (g (ν / 8 + 1)) (ν % 8)).1 = 4 * M at hνM
  simp only [compareDiagonalPath, hdiv, hnext] at hνM ⊢
  have hr : ν % 8 ≤ 7 := by omega
  obtain ⟨hE1, hN1, hN2⟩ := fixed_diagonal_staircase_facts hr
  rcases ha with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  all_goals
    simp only [compareDiagonalEdge] at hνM ⊢
    split_ifs at hνM ⊢
    all_goals
      simp only [compareDiagonal, Prod.fst_add, Prod.snd_add] at hνM ⊢
      omega

theorem fixed_diagonal_below_total {g h : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hh : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1)))
    (hgs : Tendsto (fun k => (g k).1 + (g k).2) atTop atTop)
    (hhs : Tendsto (fun k => (h k).1 + (h k).2) atTop atTop)
    (hdisj : ∃ K, ∀ i j, K ≤ i → K ≤ j → g i ≠ h j) :
    Planar.EventuallyBelow (fixedCoords (1, 1) g) (fixedCoords (1, 1) h) ∨
      Planar.EventuallyBelow (fixedCoords (1, 1) h) (fixedCoords (1, 1) g) := by
  obtain ⟨K, hK⟩ := hdisj
  have hds {f : ℕ → Z2} (hf : ∀ k, Planar.squareLattice.Adj (f k) (f (k + 1)))
      (hs : Tendsto (fun k => (f k).1 + (f k).2) atTop atTop) :
      Tendsto (fun k => (compareDiagonalPath f k).1) atTop atTop := by
    apply compareDiagonalPath_tendsto hf
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (max M 0))] with k hk
    change M ≤ 4 * ((f k).1 + (f k).2)
    omega
  have hdisj' : ∃ L, ∀ i j, L ≤ i → L ≤ j →
      compareDiagonalPath g i ≠ compareDiagonalPath h j := by
    refine ⟨8 * K, fun i j hi hj he => ?_⟩
    obtain ⟨k, l, hk, hl, hkl⟩ := compareDiagonalPath_meet hg hh he
    exact hK k l (by omega) (by omega) hkl
  have himp {f f' : ℕ → Z2}
      (hf : ∀ k, Planar.squareLattice.Adj (f k) (f (k + 1)))
      (hf' : ∀ k, Planar.squareLattice.Adj (f' k) (f' (k + 1)))
      (hs : Tendsto (fun k => (f k).1 + (f k).2) atTop atTop)
      (hs' : Tendsto (fun k => (f' k).1 + (f' k).2) atTop atTop)
      (hne : ∀ i j, K ≤ i → K ≤ j → f i ≠ f' j)
      (hb : Planar.EventuallyBelow (compareDiagonalPath f) (compareDiagonalPath f')) :
      Planar.EventuallyBelow (fixedCoords (1, 1) f) (fixedCoords (1, 1) f') := by
    obtain ⟨B, hB⟩ := Planar.exists_bound_range (fun k => (f k).1 + (f k).2) K
    obtain ⟨B', hB'⟩ := Planar.exists_bound_range (fun k => (f' k).1 + (f' k).2) K
    have ht : Tendsto (fun M : ℤ => 4 * M) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      filter_upwards [eventually_ge_atTop (max M 0)] with k hk
      omega
    filter_upwards [fixed_diagonal_firstHit_bounds hf hs,
      fixed_diagonal_firstHit_bounds hf' hs', ht.eventually hb,
      eventually_ge_atTop (max B B')] with M h₁ h₂ h₃ h₄
    have hstep {u : ℕ → Z2} (hu : ∀ k, Planar.squareLattice.Adj (u k) (u (k + 1))) :
        ∀ k, (u (k + 1)).1 + (u (k + 1)).2 ≤ (u k).1 + (u k).2 + 1 := by
      intro k
      have h := hu k
      rw [Planar.squareLattice_adj_iff] at h
      omega
    obtain ⟨i, hi, hiM, _⟩ := fixed_firstHit_spec (f := fun k => ((f k).1 + (f k).2, (f k).2 - (f k).1))
      (hstep hf) hs (by change _ + _ ≤ M; have := hB 0 (Nat.zero_le _); omega)
    obtain ⟨j, hj, hjM, _⟩ := fixed_firstHit_spec (f := fun k => ((f' k).1 + (f' k).2, (f' k).2 - (f' k).1))
      (hstep hf') hs' (by change _ + _ ≤ M; have := hB' 0 (Nat.zero_le _); omega)
    have hiK : K ≤ i := by
      by_contra h
      have := hB i (by omega)
      change (f i).1 + (f i).2 = M at hiM
      omega
    have hjK : K ≤ j := by
      by_contra h
      have := hB' j (by omega)
      change (f' j).1 + (f' j).2 = M at hjM
      omega
    have hneq : (Planar.firstHit (fixedCoords (1, 1) f) M).2 ≠
        (Planar.firstHit (fixedCoords (1, 1) f') M).2 := by
      intro he
      simp only [fixedCoords_diagonal] at he
      rw [hi, hj] at he
      exact hne i j hiK hjK (Prod.ext (by
        change (f i).1 + (f i).2 = M at hiM
        change (f' j).1 + (f' j).2 = M at hjM
        change (f i).2 - (f i).1 = (f' j).2 - (f' j).1 at he
        omega) (by
        change (f i).1 + (f i).2 = M at hiM
        change (f' j).1 + (f' j).2 = M at hjM
        change (f i).2 - (f i).1 = (f' j).2 - (f' j).1 at he
        omega))
    omega
  rcases Planar.eventuallyBelow_or_eventuallyBelow (compareDiagonalPath_adj hg)
    (compareDiagonalPath_adj hh) (hds hg hgs) (hds hh hhs) hdisj' with hb | hb
  · exact Or.inl (himp hg hh hgs hhs hK hb)
  · exact Or.inr (himp hh hg hhs hgs (fun i j hi hj he => hK j i hj hi he.symm) hb)

end AhlbergHoffman.A2.PartA
