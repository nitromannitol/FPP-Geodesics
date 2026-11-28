/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxEvent
public import AhlbergHoffman.A2.PartA.References.BarrierAuxLevels

/-! # Countable selection of a deterministic finite barrier record -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_exists_selected_record {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {d : Ω → Z2 → Z2} (hd : ∀ z, Measurable fun w => d w z)
    {π : Ω → Config} (hπ : Measurable π) (n : Z2) (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → Z2) (a b : ℤ) (u : Z2)
    (hrootA : normalCoord n (c 0 a) = cutThickness n)
    (hrootB : normalCoord n u = cutThickness n)
    (hrootC : normalCoord n (c 0 b) = cutThickness n)
    (Good : Set Ω) (hGood : MeasurableSet Good)
    (hgeo : ∀ w ∈ Good, ∀ z, arrowPath (d w) z ∈ rays (π w) z)
    (ht : ∀ w ∈ Good, ∀ z, Tendsto (fun l => normalCoord n (arrowPath (d w) z l)) atTop atTop)
    (hpos : 0 < Q (Good ∩ barrierTripleEvent d n (c 0 a) u (c 0 b)))
    (lam : ℕ → ℝ)
    (hlevels : ∀ w ∈ Good, w ∈ barrierTripleEvent d n (c 0 a) u (c 0 b) →
      ∃ (t m : ℕ) (j k : ℤ), cutThickness n < m ∧
        c m j = barrierHit n (arrowPath (d w) (c 0 a)) m ∧
        c m k = barrierHit n (arrowPath (d w) (c 0 b)) m ∧
        barrierCheap c (π w) m a b j k (lam t)) :
    ∃ (m : ℤ) (ia ic : ℕ) (j k : ℤ) (lv : ℕ) (x : Z2) (R : ℤ) (F : Finset Edge) (t : ℕ),
      let E := Good ∩ (barrierTripleEvent d n (c 0 a) u (c 0 b) ∩
        {w | cutThickness n < m ∧ w ∈ barrierFiniteEvent d π n c a b u m ia ic j k lv x R F (lam t)})
      MeasurableSet E ∧ 0 < Q E := by
  classical
  let I := ℤ × ℕ × ℕ × ℤ × ℤ × ℕ × Z2 × ℤ × Finset Edge × ℕ
  let S : I → Set Ω := fun q => Good ∩ (barrierTripleEvent d n (c 0 a) u (c 0 b) ∩
    {w | cutThickness n < q.1 ∧ w ∈ barrierFiniteEvent d π n c a b u
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
      q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.1 (lam q.2.2.2.2.2.2.2.2.2)})
  have hcover : Good ∩ barrierTripleEvent d n (c 0 a) u (c 0 b) ⊆ ⋃ q : I, S q := by
    intro w hw
    obtain ⟨t, m, j, k, hm, hj, hk, hcheap⟩ := hlevels w hw.1 hw.2
    have hadj (z : Z2) (l : ℕ) :
        Planar.squareLattice.Adj (arrowPath (d w) z l) (arrowPath (d w) z (l + 1)) :=
      Glue.grid_eq_squareLattice ▸ (hgeo w hw.1 z).2.1 l
    have hsA := barrierHit_spec hn (hadj (c 0 a)) (ht w hw.1 (c 0 a))
      (by simpa only [arrowPath_zero] using hrootA.le.trans hm.le)
    have hsC := barrierHit_spec hn (hadj (c 0 b)) (ht w hw.1 (c 0 b))
      (by simpa only [arrowPath_zero] using hrootC.le.trans hm.le)
    let ia : ℕ := sInf {l : ℕ | normalCoord n (arrowPath (d w) (c 0 a) l) = (m : ℤ)}
    let ic : ℕ := sInf {l : ℕ | normalCoord n (arrowPath (d w) (c 0 b) l) = (m : ℤ)}
    have hstepB : ∀ l, |normalCoord n (arrowPath (d w) u (l + 1)) -
        normalCoord n (arrowPath (d w) u l)| ≤ 1 := fun l => barrier_normal_step_bound hn (hadj u l)
    obtain ⟨firstB, hfirstB, _⟩ := barrier_first_hit
      (f := fun l => normalCoord n (arrowPath (d w) u l)) hstepB (ht w hw.1 u)
      (m := (m : ℤ) + 1) (by simpa only [arrowPath_zero] using hrootB.le.trans (by omega))
    obtain ⟨lv, hlv, hlast⟩ := barrier_last_hit
      (f := fun l => normalCoord n (arrowPath (d w) u l)) hstepB (ht w hw.1 u) ⟨firstB, hfirstB⟩
    let x := arrowPath (d w) u lv
    obtain ⟨R, hRA, hRC⟩ := barrier_exists_transverse_bound
      (n := n) (ht w hw.1 (c 0 a)) (ht w hw.1 (c 0 b)) ((m : ℤ) + 1)
    let F := (barrier_finite_edges hn (m : ℤ) (R + ((m : ℤ) + 1 - cutThickness n))
      (arrowPath (d w) (c 0 a)) (arrowPath (d w) (c 0 b))).toFinset
    have hF : ∀ e : Edge, e ∈ F ↔ e ∈ barrierEdgeSet n m (R + ((m : ℤ) + 1 - cutThickness n))
        (arrowPath (d w) (c 0 a)) (arrowPath (d w) (c 0 b)) := by
      intro e
      exact Set.Finite.mem_toFinset _
    refine mem_iUnion.2 ⟨((m : ℤ), ia, ic, j, k, lv, x, R, F, t), hw.1, hw.2, hm, ?_⟩
    exact ⟨hlv, rfl, hlast, hj.symm, hk.symm, hsA.1, hsC.1, hsA.2, hsC.2, hRA, hRC, hF, hcheap⟩
  obtain ⟨q, hq⟩ : ∃ q : I, 0 < Q (S q) := by
    by_contra hnone
    have hz (q : I) : Q (S q) = 0 := by
      exact le_antisymm (not_lt.1 (fun hh => hnone ⟨q, hh⟩)) bot_le
    exact hpos.ne' (measure_mono_null hcover (measure_iUnion_null hz))
  obtain ⟨m, ia, ic, j, k, lv, x, R, F, t⟩ := q
  refine ⟨m, ia, ic, j, k, lv, x, R, F, t, ?_, hq⟩
  exact hGood.inter ((barrier_measurableSet_triple hd n (c 0 a) u (c 0 b)).inter
    ((MeasurableSet.const _).inter
      (barrier_measurableSet_finiteEvent hd hπ n c a b u m ia ic j k lv x R F (lam t))))

end AhlbergHoffman.A2.PartA
