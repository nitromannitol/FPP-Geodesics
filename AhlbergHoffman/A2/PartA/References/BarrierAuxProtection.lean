/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxCrossing
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxTails

/-! # Deterministic cost obstruction for a path entering the barrier -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- The edges strictly crossing the finite strip, excluding the outer rays and cut edges. -/
def barrierInteriorEdge (n : Z2) (m R : ℤ) (A C : ℕ → Z2) (u v : Z2) : Prop :=
  (cutThickness n ≤ normalCoord n u ∧ normalCoord n u ≤ m ∧
    |transverseCoord n u| ≤ R ∧ u ∉ range A ∧ u ∉ range C) ∧
  (cutThickness n ≤ normalCoord n v ∧ normalCoord n v ≤ m ∧
    |transverseCoord n v| ≤ R ∧ v ∉ range A ∧ v ∉ range C) ∧
  ¬ (normalCoord n u ≤ cutThickness n ∧ normalCoord n v ≤ cutThickness n) ∧
  ¬ (m ≤ normalCoord n u ∧ m ≤ normalCoord n v)

theorem barrier_coordinates_injective {n : Z2} (hn : n ∈ eightNormals) {x y : Z2}
    (hs : normalCoord n x = normalCoord n y)
    (ht : transverseCoord n x = transverseCoord n y) : x = y := by
  simp only [eightNormals, mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [normalCoord, transverseCoord] at hs ht
    apply Prod.ext <;> omega

theorem barrier_first_hit {f : ℕ → ℤ} (hf : ∀ k, |f (k + 1) - f k| ≤ 1)
    (ht : Tendsto f atTop atTop) {m : ℤ} (h0 : f 0 ≤ m) :
    ∃ j, f j = m ∧ ∀ k < j, f k < m := by
  obtain ⟨j, _, hj, hpre⟩ := fixed_firstHit_spec (f := fun k => (f k, (0 : ℤ)))
    (fun k => by have := (abs_le.mp (hf k)).2; dsimp; omega) ht h0
  exact ⟨j, hj, hpre⟩

theorem barrier_last_hit {f : ℕ → ℤ} (hf : ∀ k, |f (k + 1) - f k| ≤ 1)
    (ht : Tendsto f atTop atTop) {m : ℤ} (hex : ∃ j, f j = m) :
    ∃ j, f j = m ∧ ∀ k, j < k → m < f k := by
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (m + 1)))
  have hjT : j₀ ≤ T := by
    by_contra h
    have := hT j₀ (by omega)
    omega
  let j := Nat.findGreatest (fun k => f k ≤ m) T
  have hj : f j ≤ m := Nat.findGreatest_spec (P := fun k => f k ≤ m) hjT hj₀.le
  have hafter (k : ℕ) (hjk : j < k) : m < f k := by
    by_contra hk
    have hkT : k ≤ T := by
      by_contra h
      have := hT k (by omega)
      omega
    exact Nat.findGreatest_is_greatest (P := fun k => f k ≤ m) hjk hkT (by omega)
  refine ⟨j, ?_, hafter⟩
  have hnext := hafter (j + 1) (by omega)
  have hstep := abs_le.mp (hf j)
  omega

theorem barrier_coalesce_meets_tail {G B : ℕ → Z2} (hc : Coalesce G B) (k : ℕ) :
    ∃ i j, G (k + i) = B j := by
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b + k, by simpa only [Nat.add_comm k a] using hab k⟩

/-- A path reaching the middle ray from outside the finite slab visits the base level. -/
theorem barrier_exists_base_hit {n : Z2} (hn : n ∈ eightNormals)
    {A B C G : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hG : ∀ k, Planar.squareLattice.Adj (G k) (G (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hB0 : normalCoord n (B 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hab : transverseCoord n (A 0) < transverseCoord n (B 0))
    (hbc : transverseCoord n (B 0) < transverseCoord n (C 0))
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hBs : ∀ k, cutThickness n ≤ normalCoord n (B k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop)
    (htG : Tendsto (fun k => normalCoord n (G k)) atTop atTop)
    (hAB : ∀ i j, A i ≠ B j) (hCB : ∀ i j, C i ≠ B j)
    (hAG : ∀ i j, A i ≠ G j) (hCG : ∀ i j, C i ≠ G j)
    (hGB : Coalesce G B) {N R₀ : ℤ} (hN : cutThickness n ≤ N)
    (hRA : ∀ k, normalCoord n (A k) ≤ N → |transverseCoord n (A k)| ≤ R₀)
    (hRC : ∀ k, normalCoord n (C k) ≤ N → |transverseCoord n (C k)| ≤ R₀)
    (hGN : normalCoord n (G 0) ≤ N)
    (hout : ¬ (cutThickness n ≤ normalCoord n (G 0) ∧
      |transverseCoord n (G 0)| ≤ R₀ + (N - cutThickness n))) :
    ∃ j, normalCoord n (G j) = cutThickness n := by
  have hstep : ∀ k, |normalCoord n (G (k + 1)) - normalCoord n (G k)| ≤ 1 :=
    fun k => barrier_normal_step_bound hn (hG k)
  by_contra hno
  have hstay (k : ℕ) : cutThickness n < normalCoord n (G k) := by
    by_contra hk
    obtain ⟨j, hj, _⟩ := barrier_first_hit (f := fun j => normalCoord n (G (k + j)))
      (fun j => by simpa only [Nat.add_assoc] using hstep (k + j))
      (htG.comp ((tendsto_add_atTop_nat k).congr fun j => Nat.add_comm j k)) (by simpa using (not_lt.mp hk))
    exact hno ⟨k + j, hj⟩
  have hbound := barrier_transverse_bound hn hA hB hC hG hA0 hB0 hC0 hab hbc
    hAs hBs hCs (fun k => (hstay k).le) htA htC hAB hCB hAG hCG
    (by simpa only [Nat.zero_add] using barrier_coalesce_meets_tail hGB 0) hN hRA hRC hGN
  exact hout ⟨(hstay 0).le, hbound⟩

/-- The exit of a crossing lies between the first exits of the two outer rays. -/
theorem barrier_exit_between {n : Z2} (hn : n ∈ eightNormals)
    {A C H : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hH : ∀ k, Planar.squareLattice.Adj (H k) (H (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hH0 : normalCoord n (H 0) = cutThickness n)
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (hAH : ∀ i j, A i ≠ H j) (hCH : ∀ i j, C i ≠ H j)
    (hpa : transverseCoord n (A 0) ≤ transverseCoord n (H 0))
    (hpc : transverseCoord n (H 0) ≤ transverseCoord n (C 0))
    {m : ℤ} (hm : cutThickness n < m)
    {ia ic iq : ℕ} (hia : normalCoord n (A ia) = m) (hic : normalCoord n (C ic) = m)
    (hiq : normalCoord n (H iq) = m)
    (hpreA : ∀ k < ia, normalCoord n (A k) < m)
    (hpreC : ∀ k < ic, normalCoord n (C k) < m)
    (hHs : ∀ k ≤ iq, cutThickness n ≤ normalCoord n (H k) ∧ normalCoord n (H k) ≤ m) :
    transverseCoord n (A ia) ≤ transverseCoord n (H iq) ∧
      transverseCoord n (H iq) ≤ transverseCoord n (C ic) := by
  have hpaStrict : transverseCoord n (A 0) < transverseCoord n (H 0) := by
    refine lt_of_le_of_ne hpa ?_
    intro he
    exact hAH 0 0 (barrier_coordinates_injective hn (hA0.trans hH0.symm) he)
  have hpcStrict : transverseCoord n (H 0) < transverseCoord n (C 0) := by
    refine lt_of_le_of_ne hpc ?_
    intro he
    exact hCH 0 0 (barrier_coordinates_injective hn (hC0.trans hH0.symm) he.symm)
  let p := Planar.seqWalk H hH 0 iq
  have hp (z : Z2) (hz : z ∈ p.support) :
      cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m := by
    obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff H hH 0 iq).1 hz
    simpa only [Nat.zero_add] using hHs k hk
  have hprefixA (z : Z2) (hz : z ∈ (Planar.seqWalk A hA 0 ia).support) :
      cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m := by
    obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff A hA 0 ia).1 hz
    simp only [Nat.zero_add]
    refine ⟨hAs _, ?_⟩
    rcases hk.lt_or_eq with hk | rfl
    · exact (hpreA _ hk).le
    · exact hia.le
  have hprefixC (z : Z2) (hz : z ∈ (Planar.seqWalk C hC 0 ic).support) :
      cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m := by
    obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff C hC 0 ic).1 hz
    simp only [Nat.zero_add]
    refine ⟨hCs _, ?_⟩
    rcases hk.lt_or_eq with hk | rfl
    · exact (hpreC _ hk).le
    · exact hic.le
  have hqa : transverseCoord n (A ia) ≤ transverseCoord n (H iq) := by
    by_contra hnot
    obtain ⟨z, hza, hzp⟩ := barrier_strip_meet hn (Planar.seqWalk A hA 0 ia) p hm
      hprefixA hp hA0 hH0 (by simpa using hia) (by simpa using hiq) hpaStrict
      (by simpa using lt_of_not_ge hnot)
    obtain ⟨i, _, rfl⟩ := (Planar.mem_support_seqWalk_iff A hA 0 ia).1 hza
    obtain ⟨j, _, hj⟩ := (Planar.mem_support_seqWalk_iff H hH 0 iq).1 hzp
    exact hAH i j (by simpa only [Nat.zero_add] using hj.symm)
  have hqc : transverseCoord n (H iq) ≤ transverseCoord n (C ic) := by
    by_contra hnot
    obtain ⟨z, hzp, hzc⟩ := barrier_strip_meet hn p (Planar.seqWalk C hC 0 ic) hm
      hp hprefixC hH0 hC0 (by simpa using hiq) (by simpa using hic) hpcStrict
      (by simpa using lt_of_not_ge hnot)
    obtain ⟨i, _, rfl⟩ := (Planar.mem_support_seqWalk_iff H hH 0 iq).1 hzp
    obtain ⟨j, _, hj⟩ := (Planar.mem_support_seqWalk_iff C hC 0 ic).1 hzc
    exact hCH j i (by simpa only [Nat.zero_add] using hj)
  exact ⟨hqa, hqc⟩

/-- A geodesic coalescing with the middle ray cannot enter from outside the finite strip
after all its interior edges have been made more expensive than the unchanged boundary walk. -/
theorem barrier_crossing_impossible {n : Z2} (hn : n ∈ eightNormals)
    {ω : Config} {A B C G : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hGgeo : IsRay ω G)
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hB0 : normalCoord n (B 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hab : transverseCoord n (A 0) < transverseCoord n (B 0))
    (hbc : transverseCoord n (B 0) < transverseCoord n (C 0))
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hBs : ∀ k, cutThickness n ≤ normalCoord n (B k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htB : Tendsto (fun k => normalCoord n (B k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop)
    (hAB : ∀ i j, A i ≠ B j) (hCB : ∀ i j, C i ≠ B j)
    (hAG : ∀ i j, A i ≠ G j) (hCG : ∀ i j, C i ≠ G j)
    (hGB : Coalesce G B)
    {m N R₀ : ℤ} (hm : cutThickness n < m) (hmN : m ≤ N)
    (hRA : ∀ k, normalCoord n (A k) ≤ N → |transverseCoord n (A k)| ≤ R₀)
    (hRC : ∀ k, normalCoord n (C k) ≤ N → |transverseCoord n (C k)| ≤ R₀)
    {ia ic : ℕ} (hia : normalCoord n (A ia) = m) (hic : normalCoord n (C ic) = m)
    (hpreA : ∀ k < ia, normalCoord n (A k) < m)
    (hpreC : ∀ k < ic, normalCoord n (C k) < m)
    {lam : ℝ} (hlam : 0 < lam)
    (hraise : ∀ u v (h : grid.Adj u v),
      barrierInteriorEdge n m (R₀ + (N - cutThickness n)) A C u v → lam ≤ (ω ⟨s(u, v), h⟩ : ℝ))
    (hcheap : ∀ p q : Z2,
      normalCoord n p = cutThickness n → normalCoord n q = m →
      transverseCoord n (A 0) ≤ transverseCoord n p →
      transverseCoord n p ≤ transverseCoord n (C 0) →
      transverseCoord n (A ia) ≤ transverseCoord n q →
      transverseCoord n q ≤ transverseCoord n (C ic) →
      (passageTime ω p q : ℝ) < lam *
        ((|q.1 - p.1| + |q.2 - p.2| : ℤ) : ℝ))
    (hGN : normalCoord n (G 0) ≤ N)
    (hout : ¬ (cutThickness n ≤ normalCoord n (G 0) ∧
      |transverseCoord n (G 0)| ≤ R₀ + (N - cutThickness n))) : False := by
  have hG : ∀ k, Planar.squareLattice.Adj (G k) (G (k + 1)) :=
    fun k => Glue.grid_eq_squareLattice ▸ hGgeo.1 k
  have hstep : ∀ k, |normalCoord n (G (k + 1)) - normalCoord n (G k)| ≤ 1 :=
    fun k => barrier_normal_step_bound hn (hG k)
  have htG := fixed_normal_tendsto_of_coalesce n htB (R418.Coalesce.symm hGB)
  have hbase := barrier_exists_base_hit hn hA hB hC hG hA0 hB0 hC0 hab hbc
    hAs hBs hCs htA htC htG hAB hCB hAG hCG hGB (hm.le.trans hmN) hRA hRC hGN hout
  obtain ⟨ip, hip, hafter⟩ := barrier_last_hit (f := fun k => normalCoord n (G k))
    (m := cutThickness n) hstep htG hbase
  let H : ℕ → Z2 := fun k => G (ip + k)
  have hH : ∀ k, Planar.squareLattice.Adj (H k) (H (k + 1)) :=
    fun k => by simpa only [H, Nat.add_assoc] using hG (ip + k)
  have hHs (k : ℕ) : cutThickness n ≤ normalCoord n (H k) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hip.ge
    · exact (hafter (ip + k) (by omega)).le
  have hAH : ∀ i j, A i ≠ H j := fun i j => hAG i (ip + j)
  have hCH : ∀ i j, C i ≠ H j := fun i j => hCG i (ip + j)
  have hHB : ∃ i j, H i = B j := barrier_coalesce_meets_tail hGB ip
  obtain ⟨hpa, hpc⟩ := barrier_root_between hn hA hB hC hH hA0 hB0 hC0
    hip hab hbc hAs hBs hCs hHs htA htC hAB hCB hAH hCH hHB
  change transverseCoord n (A 0) ≤ transverseCoord n (G ip) at hpa
  change transverseCoord n (G ip) ≤ transverseCoord n (C 0) at hpc
  obtain ⟨iq, hiq, hbefore⟩ := barrier_first_hit
    (f := fun k => normalCoord n (H k))
    (fun k => barrier_normal_step_bound hn (hH k))
    (htG.comp ((tendsto_add_atTop_nat ip).congr fun j => Nat.add_comm j ip)) (by simpa only [H, Nat.add_zero] using hip.le.trans hm.le)
  have hiqpos : 0 < iq := by
    by_contra h
    have he : iq = 0 := by omega
    rw [he] at hiq
    change normalCoord n (G (ip + 0)) = m at hiq
    simp only [Nat.add_zero] at hiq
    omega
  have hin (k : ℕ) (hk : k ≤ iq) :
      cutThickness n ≤ normalCoord n (H k) ∧ normalCoord n (H k) ≤ m ∧
        |transverseCoord n (H k)| ≤ R₀ + (N - cutThickness n) := by
    have hkm : normalCoord n (H k) ≤ m := by
      rcases hk.lt_or_eq with hk | rfl
      · exact (hbefore k hk).le
      · exact hiq.le
    have hs : ∀ j, cutThickness n ≤ normalCoord n (H (k + j)) := fun j => hHs _
    have hb := barrier_transverse_bound hn hA hB hC
      (fun j => by simpa only [Nat.add_assoc] using hH (k + j)) hA0 hB0 hC0 hab hbc hAs hBs hCs hs htA htC
      hAB hCB (fun i j => hAH i (k + j)) (fun i j => hCH i (k + j))
      (by simpa only [H, Nat.add_assoc] using barrier_coalesce_meets_tail hGB (ip + k))
      (hm.le.trans hmN) hRA hRC (by simpa only [Nat.add_zero] using hkm.trans hmN)
    exact ⟨hHs k, hkm, by simpa only [Nat.add_zero] using hb⟩
  obtain ⟨hqa, hqc⟩ := barrier_exit_between hn hA hC hH hA0 hC0 hip hAs hCs hAH hCH
    hpa hpc hm hia hic hiq hpreA hpreC (fun k hk => ⟨(hin k hk).1, (hin k hk).2.1⟩)
  have hedge (k : ℕ) (hk : k < iq) :
      barrierInteriorEdge n m (R₀ + (N - cutThickness n)) A C (H k) (H (k + 1)) := by
    have hu := hin k hk.le
    have hv := hin (k + 1) hk
    refine ⟨⟨hu.1, hu.2.1, hu.2.2, ?_, ?_⟩,
      ⟨hv.1, hv.2.1, hv.2.2, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨i, hi⟩; exact hAH i k hi
    · rintro ⟨i, hi⟩; exact hCH i k hi
    · rintro ⟨i, hi⟩; exact hAH i (k + 1) hi
    · rintro ⟨i, hi⟩; exact hCH i (k + 1) hi
    · intro hh
      have hstrict : cutThickness n < normalCoord n (H (k + 1)) :=
        hafter (ip + (k + 1)) (by omega)
      exact (not_le_of_gt hstrict) hh.2
    · intro hh
      have := hbefore k hk
      omega
  have hcmp := hcheap (H 0) (H iq) hip hiq hpa hpc hqa hqc
  have hsum := ((R418.Exist.isRay_iff ω G).1 hGgeo).2 ip iq
  have hsum' : (passageTime ω (H 0) (H iq) : ℝ) =
      ∑ k ∈ Finset.range iq, R418.Exist.wt ω (H k) (H (k + 1)) := by
    simpa only [H, Nat.add_zero, Nat.add_assoc] using hsum
  have hlow : (iq : ℝ) * lam ≤ (passageTime ω (H 0) (H iq) : ℝ) := by
    rw [hsum']
    calc
      (iq : ℝ) * lam = ∑ k ∈ Finset.range iq, lam := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
        have hkg : grid.Adj (H k) (H (k + 1)) := Glue.grid_eq_squareLattice ▸ hH k
        simp only [R418.Exist.wt, hkg, dite_true]
        exact hraise _ _ hkg (hedge k (Finset.mem_range.1 hk))
  have hsteps := R418.Shield.abs_add_abs_le_steps hH 0 iq
  simp only [Nat.zero_add] at hsteps
  have hsteps' : ((|(H iq).1 - (H 0).1| + |(H iq).2 - (H 0).2| : ℤ) : ℝ) ≤ iq :=
    by exact_mod_cast hsteps
  have hmul := mul_le_mul_of_nonneg_left hsteps' hlam.le
  linarith only [hcmp, hlow, hmul]

end AhlbergHoffman.A2.PartA
