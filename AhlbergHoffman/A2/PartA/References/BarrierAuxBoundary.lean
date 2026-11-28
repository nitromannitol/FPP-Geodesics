/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxProtection
public import AhlbergHoffman.A2.PartA.References.CutAux
public import AhlbergHoffman.A2.PartA.References.BarrierAuxFinite
public import AhlbergHoffman.A2.PartA.References.BarrierAuxCost

/-! # Boundary walks and their costs for the finite barrier -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_transverse_step_bound {n x y : Z2} (hn : n ∈ eightNormals)
    (hadj : Planar.squareLattice.Adj x y) :
    |transverseCoord n y - transverseCoord n x| ≤ 1 := by
  have hrot : (-n.2, n.1) ∈ eightNormals := by
    simp only [eightNormals, mem_insert_iff, mem_singleton_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  simpa only [transverseCoord, normalCoord] using
    (barrier_normal_step_bound (n := (-n.2, n.1)) hrot hadj)

theorem barrier_cut_transverse_step
    (n : ℤ × ℤ) (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → ℤ × ℤ) (ell : ℤ)
    (hell : 1 ≤ ell ∧ ell ≤ 2)
    (hperiod : ∀ m j, c m (j + ell) = c m j + (-n.2, n.1))
    (hdistance : ∀ m i j, i ≤ j →
      |(c m j).1 - (c m i).1| + |(c m j).2 - (c m i).2| = j - i)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m)) :
    ∀ m j, transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1 := by
  have hellnorm : ell = |n.1| + |n.2| := by
    have h := hdistance 0 0 ell (by omega)
    have hp := hperiod 0 0
    have hp' : c 0 ell = c 0 0 + (-n.2, n.1) := by simpa using hp
    rw [hp'] at h
    simp only [Prod.fst_add, Prod.snd_add] at h
    have hx : (c 0 0).1 + -n.2 - (c 0 0).1 = -n.2 := by ring
    have hy : (c 0 0).2 + n.1 - (c 0 0).2 = n.1 := by ring
    rw [hx, hy, abs_neg] at h
    simpa only [add_comm, sub_zero] using h.symm
  have hquad : |n.1| + |n.2| = n.1 * n.1 + n.2 * n.2 := by
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hellq : ell = n.1 * n.1 + n.2 * n.2 := hellnorm.trans hquad
  intro m j
  have hperiodT : transverseCoord n (c m (j + ell)) - transverseCoord n (c m j) = ell := by
    rw [hperiod m j]
    simp only [Prod.fst_add, Prod.snd_add, transverseCoord]
    rw [hellq]
    ring
  have hstep (k : ℤ) :
      |transverseCoord n (c m (k + 1)) - transverseCoord n (c m k)| ≤ 1 :=
    barrier_transverse_step_bound (n := n) hn ((hline m).adj k)
  rcases (show ell = 1 ∨ ell = 2 by omega) with he | he
  · subst ell
    have hnabs : |n.1| + |n.2| = 1 := by omega
    rw [hnabs] at hperiodT
    omega
  · subst ell
    have hnabs : |n.1| + |n.2| = 2 := by omega
    rw [hnabs] at hperiodT
    have h01 := hstep j
    have h12 := hstep (j + 1)
    have h12' : |transverseCoord n (c m (j + 2)) -
        transverseCoord n (c m (j + 1))| ≤ 1 := by
      simpa only [show j + 1 + 1 = j + 2 by omega] using h12
    have hsum :
        (transverseCoord n (c m (j + 1)) - transverseCoord n (c m j)) +
          (transverseCoord n (c m (j + 2)) - transverseCoord n (c m (j + 1))) = 2 := by
      calc
        _ = transverseCoord n (c m (j + 2)) - transverseCoord n (c m j) := by ring
        _ = 2 := by simpa only [show j + 1 + 1 = j + 2 by omega] using hperiodT
    rw [abs_le] at h01 h12'
    omega

theorem barrier_cut_transverse_coord
    (n : ℤ × ℤ) (c : ℤ → ℤ → ℤ × ℤ) (hstep : ∀ m j,
      transverseCoord n (c m (j + 1)) - transverseCoord n (c m j) = 1)
    (m j : ℤ) :
    transverseCoord n (c m j) = transverseCoord n (c m 0) + j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    have hs := hstep m (j : ℤ)
    calc
      transverseCoord n (c m ((j + 1 : ℕ) : ℤ)) =
          transverseCoord n (c m (j : ℤ)) + 1 := by
            have hi : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by simp
            rw [hi]
            omega
      _ = transverseCoord n (c m 0) + (j : ℤ) + 1 := by rw [ih]
      _ = transverseCoord n (c m 0) + ((j + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
  | pred j ih =>
    have hs := hstep m (-(j : ℤ) - 1)
    rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by omega] at hs
    calc
      transverseCoord n (c m (-(j : ℤ) - 1)) =
          transverseCoord n (c m (-(j : ℤ))) - 1 := by linarith
      _ = transverseCoord n (c m 0) + (-(j : ℤ)) - 1 := by rw [ih]
      _ = transverseCoord n (c m 0) + (-(j : ℤ) - 1) := by ring


/-- The coordinate length of a lattice displacement. -/
abbrev barrierL1 (a b : Z2) : ℤ := |b.1 - a.1| + |b.2 - a.2|

theorem barrierL1_symm (a b : Z2) : barrierL1 a b = barrierL1 b a := by
  simp only [barrierL1, abs_sub_comm]

theorem barrierL1_triangle (a b c : Z2) : barrierL1 a c ≤ barrierL1 a b + barrierL1 b c := by
  have hx := abs_sub_le c.1 b.1 a.1
  have hy := abs_sub_le c.2 b.2 a.2
  dsimp only [barrierL1]
  linarith only [hx, hy]

theorem barrier_normal_le_length {n : Z2} (hn : n ∈ eightNormals) (a b : Z2) :
    |normalCoord n b - normalCoord n a| ≤ barrierL1 a b := by
  have hx := abs_le.mp (le_refl |b.1 - a.1|)
  have hy := abs_le.mp (le_refl |b.2 - a.2|)
  rw [abs_le]
  simp only [eightNormals, mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [normalCoord, barrierL1]
    constructor <;> omega

/-- Cost of the interval of a minimal lattice cut between its indicated indices. -/
noncomputable def barrierCutCost (c : ℤ → ℤ → Z2) (ω : Config) (m a b : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (b - a).toNat,
    R418.Exist.wt ω (c m (a + k)) (c m (a + k + 1))

theorem barrierCutCost_mono (c : ℤ → ℤ → Z2) (ω : Config) (m a : ℤ)
    {b d : ℤ} (hbd : b ≤ d) : barrierCutCost c ω m a b ≤ barrierCutCost c ω m a d := by
  unfold barrierCutCost
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.range_mono
    omega
  · intro k _ _
    exact R418.Shield.wt_nonneg ω _ _

theorem barrierCutCost_le (c : ℤ → ℤ → Z2) (ω : Config)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    {M : ℝ} (hM : ∀ e : Edge, (ω e : ℝ) ≤ M) (m a b : ℤ) (hab : a ≤ b) :
    barrierCutCost c ω m a b ≤ M * (b - a) := by
  unfold barrierCutCost
  calc
    _ ≤ ∑ _k ∈ Finset.range (b - a).toNat, M := Finset.sum_le_sum fun k _ => by
      have hadj : grid.Adj (c m (a + k)) (c m (a + k + 1)) :=
        Glue.grid_eq_squareLattice ▸ (hline m).adj (a + k)
      simp only [R418.Exist.wt, hadj, dite_true]
      exact hM _
    _ = M * (b - a) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show (((b - a).toNat : ℕ) : ℝ) = (b - a : ℤ) from by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hab)]
      push_cast
      ring

/-- The cost of the complete unchanged competitor along the base, lower ray, and top. -/
noncomputable def barrierBoundaryCost (c : ℤ → ℤ → Z2) (ω : Config)
    (m a b j k : ℤ) : ℝ :=
  barrierCutCost c ω 0 a b + (passageTime ω (c 0 a) (c m j) : ℝ) +
    barrierCutCost c ω m j k

theorem barrier_wt_eq {n : Z2} {m R : ℤ} {A C : ℕ → Z2} {F : Finset Edge}
    {ω ω' : Config} (hF : ∀ e ∈ F, e ∈ barrierEdgeSet n m R A C)
    (heq : ∀ e, e ∉ F → ω' e = ω e) {u v : Z2} (h : grid.Adj u v)
    (hno : ¬ barrierInteriorEdge n m R A C u v) :
    R418.Exist.wt ω' u v = R418.Exist.wt ω u v := by
  have hout : (⟨s(u, v), h⟩ : Edge) ∉ F := fun hh =>
    hno ((barrier_mem_edges_iff h).1 (hF _ hh))
  simp only [R418.Exist.wt, h, dite_true, heq _ hout]

theorem barrier_cut_not_interior (n : Z2) (m R : ℤ) (A C : ℕ → Z2)
    (c : ℤ → ℤ → Z2)
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n}) (t j : ℤ) (ht : t = 0 ∨ t = m) :
    ¬ barrierInteriorEdge n m R A C (c t j) (c t (j + 1)) := by
  have hu : t ≤ normalCoord n (c t j) ∧ normalCoord n (c t j) ≤ t + cutThickness n := by
    have hh : c t j ∈ range (c t) := ⟨j, rfl⟩
    rwa [hrange] at hh
  have hv : t ≤ normalCoord n (c t (j + 1)) ∧ normalCoord n (c t (j + 1)) ≤ t + cutThickness n := by
    have hh : c t (j + 1) ∈ range (c t) := ⟨j + 1, rfl⟩
    rwa [hrange] at hh
  intro hb
  rcases ht with rfl | rfl
  · exact hb.2.2.1 ⟨by omega, by omega⟩
  · exact hb.2.2.2 ⟨hu.1, hv.1⟩

theorem barrier_passageTime_cut {n : Z2} {m R : ℤ} {A C : ℕ → Z2} {F : Finset Edge}
    {ω ω' : Config} (hF : ∀ e ∈ F, e ∈ barrierEdgeSet n m R A C)
    (heq : ∀ e, e ∉ F → ω' e = ω e) (c : ℤ → ℤ → Z2)
    (hline : ∀ t, Planar.IsLine Planar.squareLattice (c t))
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    (t a b : ℤ) (ht : t = 0 ∨ t = m) (hab : a ≤ b) :
    (passageTime ω' (c t a) (c t b) : ℝ) ≤ barrierCutCost c ω t a b := by
  have hadj (k : ℕ) : grid.Adj (c t (a + k)) (c t (a + (k + 1))) := by
    rw [Glue.grid_eq_squareLattice]
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (hline t).adj (a + k)
  have hbound := R418.Trap.passageTime_le_sum ω' (g := fun k : ℕ => c t (a + k)) hadj
    0 (b - a).toNat
  simp only [Nat.zero_add, Nat.cast_zero, add_zero] at hbound
  rw [show a + ((b - a).toNat : ℤ) = b by omega] at hbound
  apply hbound.trans_eq
  unfold barrierCutCost
  apply Finset.sum_congr rfl
  intro k _
  have he := barrier_wt_eq hF heq (hadj k)
    (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      barrier_cut_not_interior n m R A C c hrange t (a + k) ht)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using he

/-- The whole boundary competitor retains its cost under the prescribed modification. -/
theorem barrier_passageTime_boundary {n : Z2} {m R : ℤ} {A C : ℕ → Z2} {F : Finset Edge}
    {ω ω' : Config} (hF : ∀ e ∈ F, e ∈ barrierEdgeSet n m R A C)
    (heq : ∀ e, e ∉ F → ω' e = ω e) (c : ℤ → ℤ → Z2)
    (hline : ∀ t, Planar.IsLine Planar.squareLattice (c t))
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    {a b j k ip iq : ℤ} (hapi : a ≤ ip) (hipb : ip ≤ b)
    (hjqi : j ≤ iq) (hiqk : iq ≤ k)
    (hAgeo : IsRay ω A) {ia : ℕ} (hA0 : A 0 = c 0 a) (hAi : A ia = c m j) :
    (passageTime ω' (c 0 ip) (c m iq) : ℝ) ≤ barrierBoundaryCost c ω m a b j k := by
  have hbase : (passageTime ω' (c 0 ip) (c 0 a) : ℝ) ≤ barrierCutCost c ω 0 a b := by
    rw [Shape.passageTime_symm]
    exact (barrier_passageTime_cut hF heq c hline hrange 0 a ip (Or.inl rfl) hapi).trans
      (barrierCutCost_mono c ω 0 a hipb)
  have htop : (passageTime ω' (c m j) (c m iq) : ℝ) ≤ barrierCutCost c ω m j k :=
    (barrier_passageTime_cut hF heq c hline hrange m j iq (Or.inr rfl) hjqi).trans
      (barrierCutCost_mono c ω m j hiqk)
  have hcal := ((R418.Exist.isRay_iff ω A).1 hAgeo).2 0 ia
  have hpre := R418.Trap.passageTime_le_sum ω' (g := A) hAgeo.1 0 ia
  simp only [Nat.zero_add] at hcal hpre
  have hpreEq : (∑ i ∈ Finset.range ia, R418.Exist.wt ω' (A i) (A (i + 1))) =
      ∑ i ∈ Finset.range ia, R418.Exist.wt ω (A i) (A (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply barrier_wt_eq hF heq (hAgeo.1 i)
    intro hb
    exact hb.1.2.2.2.1 ⟨i, rfl⟩
  rw [hpreEq, ← hcal, hA0, hAi] at hpre
  have htri1 : (passageTime ω' (c 0 ip) (c m iq) : ℝ) ≤
      passageTime ω' (c 0 ip) (c 0 a) + passageTime ω' (c 0 a) (c m iq) := by
    exact_mod_cast Shape.passageTime_triangle ω' (c 0 ip) (c 0 a) (c m iq)
  have htri2 : (passageTime ω' (c 0 a) (c m iq) : ℝ) ≤
      passageTime ω' (c 0 a) (c m j) + passageTime ω' (c m j) (c m iq) := by
    exact_mod_cast Shape.passageTime_triangle ω' (c 0 a) (c m j) (c m iq)
  unfold barrierBoundaryCost
  linarith only [hbase, htop, hpre, htri1, htri2]

end AhlbergHoffman.A2.PartA
