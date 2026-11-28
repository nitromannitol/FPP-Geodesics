/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxMeasurable

/-! # The protection implication carried by a finite barrier record -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_arrow_coalesce_of_meet (d : Z2 → Z2) (x y : Z2) {i j : ℕ}
    (h : arrowPath d x i = arrowPath d y j) : Coalesce (arrowPath d x) (arrowPath d y) := by
  refine ⟨i, j, fun k => ?_⟩
  rw [← arrowPath_add, ← arrowPath_add, h]

theorem barrier_finiteEvent_protection {Ω : Type*}
    (d : Ω → Z2 → Z2) (π : Ω → Config) (n : Z2) (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → Z2)
    (hline : ∀ t, Planar.IsLine Planar.squareLattice (c t))
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    (hcoord : ∀ t j, transverseCoord n (c t j) = transverseCoord n (c t 0) + j)
    (a b : ℤ) (u : Z2)
    (hrootA : normalCoord n (c 0 a) = cutThickness n)
    (hrootB : normalCoord n u = cutThickness n)
    (hrootC : normalCoord n (c 0 b) = cutThickness n)
    (hab : transverseCoord n (c 0 a) < transverseCoord n u)
    (hbc : transverseCoord n u < transverseCoord n (c 0 b))
    (m : ℤ) (hm : cutThickness n < m) (ia ic : ℕ) (j k : ℤ)
    (lv : ℕ) (x : Z2) (R : ℤ) (F : Finset Edge) (lam : ℝ) (hlam : 0 < lam)
    (K : Finset Z2)
    (hK : ∀ z, z ∈ K ↔ cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m + 1 ∧
      |transverseCoord n z| ≤ R + (m + 1 - cutThickness n))
    (w : Ω) (hgeo : ∀ z, arrowPath (d w) z ∈ rays (π w) z)
    (ht : ∀ z, Tendsto (fun l => normalCoord n (arrowPath (d w) z l)) atTop atTop)
    (htrip : w ∈ barrierTripleEvent d n (c 0 a) u (c 0 b))
    (hrec : w ∈ barrierFiniteEvent d π n c a b u m ia ic j k lv x R F lam) :
    (∀ z ∈ ({c 0 a, c 0 b, x} : Set Z2), avoidsEdges (arrowPath (d w)) F z) ∧
    ∀ (ω' : Config) (d' : Z2 → Z2),
      (∀ z, arrowPath d' z ∈ rays ω' z) →
      (∀ e, e ∉ F → ω' e = π w e) → (∀ e ∈ F, lam ≤ (ω' e : ℝ)) →
      (∀ z ∈ ({c 0 a, c 0 b, x} : Set Z2), arrowPath d' z = arrowPath (d w) z) →
      ∀ l : ℕ, ∀ z ∈ ancestors (arrowPath d') (arrowPath d' x l),
        normalCoord n z ≤ m + 1 → z ∈ K := by
  classical
  let A := arrowPath (d w) (c 0 a)
  let B := arrowPath (d w) u
  let C := arrowPath (d w) (c 0 b)
  obtain ⟨hABd, hBCd, hACd, hs⟩ := htrip
  obtain ⟨hx, hBlv, hlast, hAi, hCi, hia, hic, hpreA, hpreC, hRA, hRC, hF, hcheap⟩ := hrec
  have hFsub : ∀ e ∈ F, e ∈ barrierEdgeSet n m (R + (m + 1 - cutThickness n)) A C :=
    fun e he => (hF e).1 he
  have hXeq (l : ℕ) : arrowPath (d w) x l = B (lv + l) := by
    rw [← hBlv, arrowPath_add]
  have hXN (l : ℕ) : m + 1 ≤ normalCoord n (arrowPath (d w) x l) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact hx.ge
    · rw [hXeq]
      exact (hlast (lv + l) (by omega)).le
  have havoid (z : Z2)
      (hno : ∀ l, ¬ barrierInteriorEdge n m (R + (m + 1 - cutThickness n)) A C
        (arrowPath (d w) z l) (arrowPath (d w) z (l + 1))) :
      avoidsEdges (arrowPath (d w)) F z := by
    intro l e he heq
    have hadj := (hgeo z).2.1 l
    have heq' : e = ⟨s(arrowPath (d w) z l, arrowPath (d w) z (l + 1)), hadj⟩ :=
      Subtype.ext heq.symm
    rw [heq'] at he
    exact hno l ((barrier_mem_edges_iff hadj).1 (hFsub _ he))
  have havoidA : avoidsEdges (arrowPath (d w)) F (c 0 a) := havoid _ fun l hb =>
    hb.1.2.2.2.1 ⟨l, rfl⟩
  have havoidC : avoidsEdges (arrowPath (d w)) F (c 0 b) := havoid _ fun l hb =>
    hb.1.2.2.2.2 ⟨l, rfl⟩
  have havoidX : avoidsEdges (arrowPath (d w)) F x := havoid _ fun l hb => by
    have hle := hb.1.2.1
    have hge := hXN l
    omega
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact havoidA
    · exact havoidC
    · exact havoidX
  intro ω' d' hgeo' heq hraise hpres l z hz hzN
  have hpresA : arrowPath d' (c 0 a) = A := hpres _ (by simp)
  have hpresC : arrowPath d' (c 0 b) = C := hpres _ (by simp)
  have hpresX : arrowPath d' x = arrowPath (d w) x := hpres _ (by simp)
  obtain ⟨iz, hiz⟩ := hz
  have hGB : Coalesce (arrowPath d' z) B := by
    have hc := barrier_arrow_coalesce_of_meet d' z x hiz
    have hxB : Coalesce (arrowPath d' x) B :=
      ⟨0, lv, fun q => by simpa only [Nat.zero_add] using (congrFun hpresX q).trans (hXeq q)⟩
    exact R418.Coalesce.trans hc hxB
  have hAB : ∀ p q, A p ≠ B q := by
    intro p q he
    exact (Set.disjoint_left.1 hABd) ⟨p, rfl⟩ ⟨q, he.symm⟩
  have hCB : ∀ p q, C p ≠ B q := by
    intro p q he
    exact (Set.disjoint_left.1 hBCd.symm) ⟨p, rfl⟩ ⟨q, he.symm⟩
  have hAG : ∀ p q, A p ≠ arrowPath d' z q := by
    intro p q he
    have he' : arrowPath d' (c 0 a) p = arrowPath d' z q := by rw [hpresA]; exact he
    have hc := R418.Coalesce.trans (barrier_arrow_coalesce_of_meet d' (c 0 a) z he') hGB
    rw [hpresA] at hc
    obtain ⟨i, j, hij⟩ := hc
    exact hAB i j (by simpa only [Nat.add_zero] using hij 0)
  have hCG : ∀ p q, C p ≠ arrowPath d' z q := by
    intro p q he
    have he' : arrowPath d' (c 0 b) p = arrowPath d' z q := by rw [hpresC]; exact he
    have hc := R418.Coalesce.trans (barrier_arrow_coalesce_of_meet d' (c 0 b) z he') hGB
    rw [hpresC] at hc
    obtain ⟨i, j, hij⟩ := hc
    exact hCB i j (by simpa only [Nat.add_zero] using hij 0)
  have hAs (q : ℕ) : cutThickness n ≤ normalCoord n (A q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact hrootA.ge
    · exact (hs _ (by simp) q hq).le
  have hBs (q : ℕ) : cutThickness n ≤ normalCoord n (B q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact hrootB.ge
    · exact (hs _ (by simp) q hq).le
  have hCs (q : ℕ) : cutThickness n ≤ normalCoord n (C q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact hrootC.ge
    · exact (hs _ (by simp) q hq).le
  have hcomp : ∀ p q : Z2,
      normalCoord n p = cutThickness n → normalCoord n q = m →
      transverseCoord n (A 0) ≤ transverseCoord n p → transverseCoord n p ≤ transverseCoord n (C 0) →
      transverseCoord n (A ia) ≤ transverseCoord n q → transverseCoord n q ≤ transverseCoord n (C ic) →
      (passageTime ω' p q : ℝ) < lam * (barrierL1 p q : ℝ) := by
    intro p q hp hq hpa hpc hqa hqc
    have hpBand : p ∈ range (c 0) := by
      rw [hrange]
      exact ⟨by rw [hp]; exact (barrier_thickness_bounds n).1, by omega⟩
    have hqBand : q ∈ range (c m) := by
      rw [hrange]
      exact ⟨hq.ge, by rw [hq]; have := (barrier_thickness_bounds n).1; omega⟩
    obtain ⟨ip, hip⟩ := hpBand
    obtain ⟨iq, hiq⟩ := hqBand
    have hapi : a ≤ ip := by
      change transverseCoord n (c 0 a) ≤ transverseCoord n p at hpa
      rw [← hip] at hpa
      have ha := hcoord 0 a
      have hi := hcoord 0 ip
      omega
    have hipb : ip ≤ b := by
      change transverseCoord n p ≤ transverseCoord n (c 0 b) at hpc
      rw [← hip] at hpc
      have hb := hcoord 0 b
      have hi := hcoord 0 ip
      omega
    have hjqi : j ≤ iq := by
      have hAi' : A ia = c m j := hAi
      rw [hAi', ← hiq] at hqa
      have hj := hcoord m j
      have hi := hcoord m iq
      omega
    have hiqk : iq ≤ k := by
      have hCi' : C ic = c m k := hCi
      rw [hCi', ← hiq] at hqc
      have hk := hcoord m k
      have hi := hcoord m iq
      omega
    have hbound := barrier_passageTime_boundary hFsub heq c hline hrange hapi hipb hjqi hiqk
      (hgeo (c 0 a)).2 (by rfl) hAi
    rw [hip, hiq] at hbound
    have hstrict := hcheap ip iq hapi hipb hjqi hiqk
    rw [hip, hiq] at hstrict
    exact hbound.trans_lt hstrict
  by_contra hzK
  have hout : ¬ (cutThickness n ≤ normalCoord n z ∧
      |transverseCoord n z| ≤ R + (m + 1 - cutThickness n)) := by
    intro hh
    exact hzK ((hK z).2 ⟨hh.1, hzN, hh.2⟩)
  apply barrier_crossing_impossible (A := A) (B := B) (C := C) (G := arrowPath d' z) hn
    (fun q => Glue.grid_eq_squareLattice ▸ (hgeo (c 0 a)).2.1 q)
    (fun q => Glue.grid_eq_squareLattice ▸ (hgeo u).2.1 q)
    (fun q => Glue.grid_eq_squareLattice ▸ (hgeo (c 0 b)).2.1 q)
    (hgeo' z).2 hrootA hrootB hrootC hab hbc hAs hBs hCs (ht _) (ht _) (ht _)
    hAB hCB hAG hCG hGB hm (by omega) hRA hRC hia hic hpreA hpreC hlam
    (fun p q hpq hbar => hraise _ ((hF _).2 ((barrier_mem_edges_iff hpq).2 hbar)))
    hcomp (by simpa only [arrowPath_zero] using hzN)
    (by simpa only [arrowPath_zero] using hout)

end AhlbergHoffman.A2.PartA
