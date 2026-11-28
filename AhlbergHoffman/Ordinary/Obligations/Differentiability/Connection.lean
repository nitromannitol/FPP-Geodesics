/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
import AhlbergHoffman.Ordinary.Obligations.Differentiability.ConnectionAuxSites

/-!
# The continuation from a vertex through a translated narrow trial

Source: Part I, Section 5 (continuation from v: ten raw steps, detour routes, translated trial; F(y) - F(v) >= 12 w gamma).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The continuation from a vertex through a translated narrow trial** (Part I, Section 5). Let `F = linZ m₀ a b`,
`|b| ≤ 1`, `m₀ > 0`, `K ≥ 0`, `21 w ≤ h*` and a column `J` with `x(v) + h* ≤ J ≤ x(v) + 2h*`. There are a point `o`
(`o = v + 20 w e`), a length `n` with `h* ≤ n + 20 w`, `n ≤ 2h* + 20 w`, `J = x(o) + n`, ten raw edges, and at most
`36 w` bypass base sites such that, whenever the translated trial `o + E(w, n)` occurs, the ten raw edges cost at most
`w` and the chosen bypass costs add up to at most `C' w`, there is a path from `v` to column `J`, within displacement
`2h* + C w` longitudinally and `C w` transversally of `v`, using only bonds with an endpoint strictly above the level
`F(v)`, with defect at most `C w`, where `C = C' + K + 16|a| + 100`. -/
theorem exists_subset_contEvent_of_crossing (m₀ a b K : ℝ) (hb : |b| ≤ 1) (hm₀ : 0 < m₀) (hK : 0 ≤ K)
    (w hstar : ℕ) (hw : 1 ≤ w) (hh : 21 * w ≤ hstar) (v : ℤ × ℤ) (J : ℤ) (hJ₁ : v.1 + hstar ≤ J)
    (hJ₂ : J ≤ v.1 + 2 * hstar) :
    ∃ (o : ℤ × ℤ) (n : ℕ) (Eraw : Finset Edge) (Sh Sv : List (ℤ × ℤ)),
      hstar ≤ n + 20 * w ∧ n ≤ 2 * hstar + 20 * w ∧ J = o.1 + n ∧ Eraw.card ≤ 10 ∧
      Sh.length + Sv.length ≤ 36 * w ∧
      ∀ C' : ℝ, 0 ≤ C' →
        {ω : Config | ω ∘ ⇑(Bridge.edgeShift o) ∈ crossingEvent m₀ b K w n} ∩
          {ω : Config | ∑ e ∈ Eraw, (ω e : ℝ) ≤ w} ∩
          {ω : Config | (Sh.map fun y => (Shape.hCost ω y : ℝ)).sum +
            (Sv.map fun y => (Shape.vCost ω y : ℝ)).sum ≤ C' * w} ⊆
        {ω : Config | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ z 0 = v ∧ (z l).1 = J ∧
        (∀ k < l, R413.linZ m₀ a b v < R413.linZ m₀ a b (z k) ∨
          R413.linZ m₀ a b v < R413.linZ m₀ a b (z (k + 1))) ∧
        (∀ k ≤ l, |(((z k).1 - v.1 : ℤ) : ℝ)| ≤ 2 * hstar + (C' + K + 16 * |a| + 100) * w ∧
          |R413.rc b (z k) - R413.rc b v| ≤ (C' + K + 16 * |a| + 100) * w) ∧
        R413.segCost ω z 0 l ≤ R413.linZ m₀ a b (z l) - R413.linZ m₀ a b v + (C' + K + 16 * |a| + 100) * w} := by
  classical
  obtain ⟨e, he, heF, hgamma⟩ := ConnectionAux.exists_unit_max m₀ a b hm₀
  let y : ℤ × ℤ := v + 10 • e
  let o : ℤ × ℤ := v + (20 * w) • e
  let m : ℕ := 20 * w - 10
  let n : ℕ := (J - o.1).toNat
  let raw : ℕ → ℤ × ℤ := fun k => v + k • e
  let Eraw := R413.segEdges raw 0 10
  let Sh := ConnectionAux.hSites y e m
  let Sv := ConnectionAux.vSites y e m ++ ConnectionAux.columnSites o w
  have h20 : 10 ≤ 20 * w := by omega
  have ho : |o.1 - v.1| ≤ (20 * w : ℕ) := by
    have hh := (ConnectionAux.ray_bounds hb he v (20 * w)).1
    exact_mod_cast hh
  have ho' := abs_le.mp ho
  have hnonneg : 0 ≤ J - o.1 := by omega
  have hn : (n : ℤ) = J - o.1 := Int.toNat_of_nonneg hnonneg
  have hn1 : hstar ≤ n + 20 * w := by omega
  have hn2 : n ≤ 2 * hstar + 20 * w := by omega
  have hnJ : J = o.1 + n := by omega
  have hcard : Eraw.card ≤ 10 := by
    calc
      _ ≤ (Finset.Ico 0 10).card := Finset.card_image_le
      _ = 10 := by decide
  have hlength : Sh.length + Sv.length ≤ 36 * w := by
    dsimp [Sh, Sv]
    rw [List.length_append, ← Nat.add_assoc, ConnectionAux.sites_length,
      ConnectionAux.columnSites_length]
    dsimp [m]
    omega
  refine ⟨o, n, Eraw, Sh, Sv, hn1, hn2, hnJ, hcard, hlength, ?_⟩
  intro C' hC' ω hω
  obtain ⟨⟨htrial, hraw⟩, hsites⟩ := hω
  obtain ⟨z, l, hz, hz0, hzl, hwindow, hcost⟩ := htrial
  have hentrance : |(z 0).2| ≤ (8 * w : ℤ) := by
    have h := (hwindow 0 (Nat.zero_le _)).2.2
    have h' : |((z 0).2 : ℝ)| ≤ 8 * w := by simpa [R413.rc, hz0] using h
    exact_mod_cast h'
  obtain ⟨zH, lH, hzH, hH0, hHl, hHnear, hHcost⟩ := exists_isLPath_run ω y e he m
  have hHl' : zH lH = o := by
    rw [hHl]
    dsimp [y, o]
    rw [add_assoc, ← add_nsmul]
    rw [show 10 + m = 20 * w by dsimp [m]; omega]
  obtain ⟨zV, lV, hzV, hV0, hVl, hVnear, hVcost⟩ :=
    ConnectionAux.exists_column_run ω o w (z 0).2 hentrance
  let zT : ℕ → ℤ × ℤ := fun k => o + z k
  have hzT : R413.IsLPath zT l := by
    intro k hk
    simpa only [zT, add_comm o] using (R413.grid_adj_add_iff o).mpr (hz k hk)
  have hT0 : zV lV = zT 0 := by
    rw [hVl]
    congr 1
    exact Prod.ext hz0.symm rfl
  have hTcost : R413.segCost ω zT 0 l < m₀ * n + K * w := by
    have hc := R413.segCost_comp_edgeShift ω o zT (i := 0) (l := l)
      (fun k hk => by simpa only [Nat.zero_add] using hzT k hk)
    have heq : (fun k => zT (0 + k) - o) = z := by
      funext k
      simp [zT]
    rw [heq] at hc
    simp only [Nat.zero_add] at hc
    rw [← hc]
    exact hcost
  let P : ℤ × ℤ → Prop := fun q =>
    |(((q.1 - v.1 : ℤ)) : ℝ)| ≤ 2 * hstar + 100 * w ∧
      |R413.rc b q - R413.rc b v| ≤ 100 * w
  let Q : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun q r =>
    R413.linZ m₀ a b v < R413.linZ m₀ a b q ∨ R413.linZ m₀ a b v < R413.linZ m₀ a b r
  have hP {q : ℤ × ℤ} (hq : |(((q.1 - v.1 : ℤ)) : ℝ)| ≤ 100 * w ∧
      |R413.rc b q - R413.rc b v| ≤ 100 * w) : P q :=
    ⟨hq.1.trans (by have := (Nat.cast_nonneg hstar : (0 : ℝ) ≤ hstar); linarith), hq.2⟩
  have hrawP : ∀ k ≤ 10, P (raw k) := by
    intro k hk
    have h := ConnectionAux.ray_bounds hb he v k
    have hk' : (k : ℝ) ≤ 10 := by exact_mod_cast hk
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
    exact hP ⟨by linarith only [h.1, hk', hw'], by linarith only [h.2, hk', hw']⟩
  have hrawQ : ∀ k < 10, Q (raw k) (raw (k + 1)) := by
    intro k _
    right
    dsimp [raw]
    rw [ConnectionAux.linZ_add, ConnectionAux.linZ_nsmul, heF]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith only [hk, hgamma]
  have hHsafe : ∀ i ≤ lH, R413.linZ m₀ a b v < R413.linZ m₀ a b (zH i) ∧ P (zH i) := by
    intro i hi
    obtain ⟨k, hk, hnear⟩ := hHnear i hi
    have hline : y + k • e = v + (10 + k) • e := by
      change (v + 10 • e) + k • e = _
      rw [add_assoc, ← add_nsmul]
    rw [hline] at hnear
    have hs := ConnectionAux.ray_safe m₀ a b hb hgamma he heF w hw v (zH i)
      (10 + k) (by omega) (by dsimp [m] at hk; omega) hnear
    exact ⟨hs.1, hP hs.2⟩
  have hVsafe : ∀ i ≤ lV, R413.linZ m₀ a b v < R413.linZ m₀ a b (zV i) ∧ P (zV i) := by
    intro i hi
    obtain ⟨t, ht, hnear⟩ := hVnear i hi
    have hs := ConnectionAux.column_safe m₀ a b hb hgamma he heF w hw v (zV i) t ht hnear
    exact ⟨hs.1, hP hs.2⟩
  have hTsafe : ∀ i ≤ l, R413.linZ m₀ a b v < R413.linZ m₀ a b (zT i) ∧ P (zT i) := by
    intro i hi
    have hs := ConnectionAux.crossing_control m₀ a b hb hm₀ hgamma he heF w hstar n hw hn2 v (z i)
      (hwindow i hi)
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hTF : m₀ * n ≤ R413.linZ m₀ a b (zT l) - R413.linZ m₀ a b v := by
    have hs := ConnectionAux.crossing_control m₀ a b hb hm₀ hgamma he heF w hstar n hw hn2 v (z l)
      (hwindow l le_rfl)
    simpa only [hzl, Int.cast_natCast] using hs.2.2.2
  have hrawcost : R413.segCost ω raw 0 10 ≤ w := by
    rw [← R413.sum_segEdges (ConnectionAux.straight_path he v 10)
      (ConnectionAux.straight_simple he v 10) ω (le_refl 10)]
    exact hraw
  have hsum : R413.segCost ω zH 0 lH + R413.segCost ω zV 0 lV ≤ C' * w := by
    have hHC : R413.segCost ω zH 0 lH ≤
        ((ConnectionAux.hSites y e m).map fun q => (Shape.hCost ω q : ℝ)).sum +
        ((ConnectionAux.vSites y e m).map fun q => (Shape.vCost ω q : ℝ)).sum := by
      rw [ConnectionAux.sites_cost]
      exact hHcost
    have hsites' :
        ((ConnectionAux.hSites y e m).map fun q => (Shape.hCost ω q : ℝ)).sum +
        ((ConnectionAux.vSites y e m).map fun q => (Shape.vCost ω q : ℝ)).sum +
        ((ConnectionAux.columnSites o w).map fun q => (Shape.vCost ω q : ℝ)).sum ≤ C' * w := by
      simpa only [Sh, Sv, List.map_append, List.sum_append, ← add_assoc, Set.mem_ofPred_eq] using hsites
    linarith only [hHC, hVcost, hsites']
  let z1 := ConnectionAux.join raw zH 10
  let z2 := ConnectionAux.join z1 zV (10 + lH)
  let z3 := ConnectionAux.join z2 zT (10 + lH + lV)
  have h01 : raw 10 = zH 0 := hH0.symm
  have h12 : z1 (10 + lH) = zV 0 := by
    dsimp only [z1]
    rw [ConnectionAux.join_right h01, hHl', hV0]
  have h23 : z2 (10 + lH + lV) = zT 0 := by
    dsimp only [z2]
    rw [ConnectionAux.join_right h12, hT0]
  have hz1 : R413.IsLPath z1 (10 + lH) :=
    ConnectionAux.join_path (ConnectionAux.straight_path he v 10) hzH h01
  have hz2 : R413.IsLPath z2 (10 + lH + lV) := ConnectionAux.join_path hz1 hzV h12
  have hz3 : R413.IsLPath z3 (10 + lH + lV + l) := ConnectionAux.join_path hz2 hzT h23
  have h3l : z3 (10 + lH + lV + l) = zT l := ConnectionAux.join_right h23 l
  refine ⟨z3, 10 + lH + lV + l, hz3, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [z3, z2, z1, ConnectionAux.join, Nat.zero_le, ite_true, raw, zero_smul, add_zero]
  · rw [h3l]
    dsimp [zT]
    rw [Prod.fst_add, hzl]
    exact hnJ.symm
  · exact ConnectionAux.join_edges h23
      (ConnectionAux.join_edges h12
        (ConnectionAux.join_edges h01 hrawQ (fun k hk => Or.inl (hHsafe k hk.le).1))
        (fun k hk => Or.inl (hVsafe k hk.le).1))
      (fun k hk => Or.inl (hTsafe k hk.le).1)
  · intro k hk
    have hkP : P (z3 k) := ConnectionAux.join_vertices
      (ConnectionAux.join_vertices (ConnectionAux.join_vertices hrawP (fun i hi => (hHsafe i hi).2))
        (fun i hi => (hVsafe i hi).2)) (fun i hi => (hTsafe i hi).2) k hk
    have hC : 100 * (w : ℝ) ≤ (C' + K + 16 * |a| + 100) * w := by
      have hnonneg : 0 ≤ C' + K + 16 * |a| := by positivity
      nlinarith only [mul_nonneg hnonneg (Nat.cast_nonneg w)]
    exact ⟨hkP.1.trans (by linarith only [hC]), hkP.2.trans hC⟩
  · rw [h3l]
    dsimp only [z3]
    rw [ConnectionAux.join_cost ω h23]
    dsimp only [z2]
    rw [ConnectionAux.join_cost ω h12]
    dsimp only [z1]
    rw [ConnectionAux.join_cost ω h01]
    have hallow : (1 + C' + K) * (w : ℝ) ≤ (C' + K + 16 * |a| + 100) * w := by
      have := mul_nonneg (abs_nonneg a) (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
      nlinarith only [this, (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
    linarith only [hrawcost, hsum, hTcost, hTF, hallow]


end AhlbergHoffman.Ordinary
