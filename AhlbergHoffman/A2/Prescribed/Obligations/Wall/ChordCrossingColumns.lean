/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.ChordCrossingColumnsAux

/-!
# Interleaved chords of a chord-free column-finite line meet
Part II, Section 3.1 (proof of (3.1): alternating boundary endpoints force an intersection by Jordan separation).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Interleaved chords of a chord-free column-finite line meet** (Part II, Section 3.1). Let `ℓ` be a
proper simple column-finite line of the square lattice with no chords (adjacent vertices have consecutive indices). If a
walk `P` from `ℓ p` to `ℓ p'` and a walk `Q` from `ℓ q` to `ℓ q'`, `p < q < p' < q'`, lie in the closed right side of `ℓ`
and touch `ℓ` only at their endpoints, then `P` and `Q` have a common vertex. -/
theorem exists_mem_support_of_interleaved_chords_columnFinite (ℓ : ℤ → ℤ × ℤ)
    (hℓ : Planar.IsLine Planar.squareLattice ℓ) (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ m n : ℤ, Planar.squareLattice.Adj (ℓ m) (ℓ n) → n = m + 1 ∨ m = n + 1)
    {p q p' q' : ℤ} (hpq : p < q) (hqp' : q < p') (hp'q' : p' < q')
    (P : Planar.squareLattice.Walk (ℓ p) (ℓ p')) (Q : Planar.squareLattice.Walk (ℓ q) (ℓ q'))
    (hP : ∀ v ∈ P.support, v ∈ Set.range ℓ → v = ℓ p ∨ v = ℓ p')
    (hQ : ∀ v ∈ Q.support, v ∈ Set.range ℓ → v = ℓ q ∨ v = ℓ q')
    (hPr : ∀ v ∈ P.support, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v)
    (hQr : ∀ v ∈ Q.support, v ∈ Set.range ℓ ∨ Planar.IsRightOf ℓ v) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  classical
  open SimpleGraph in
  by_contra hmeet
  have hdis : ∀ v ∈ P.support, v ∉ Q.support := by
    intro v hv hv'
    exact hmeet ⟨v, hv, hv'⟩
  let P₀ := P.bypass
  have hP₀ : P₀.IsPath := P.bypass_isPath
  have hsub : ∀ v ∈ P₀.support, v ∈ P.support := fun _ hv =>
    P.support_bypass_subset_support hv
  have htouch : ∀ v ∈ P₀.support, v ∈ Set.range ℓ → v = ℓ p ∨ v = ℓ p' :=
    fun v hv => hP v (hsub v hv)
  let C := P₀.append (chordLineWalk ℓ hℓ p p' (by omega)).reverse
  have hC : C.IsCycle := chord_cycle hℓ (by omega) P₀ hP₀ htouch
  have hCs : ∀ v, v ∈ C.support ↔
      v ∈ P₀.support ∨ ∃ n, p ≤ n ∧ n ≤ p' ∧ ℓ n = v :=
    chord_cycle_support hℓ (by omega) P₀
  have htail : ∀ n, p' < n → ℓ n ∉ C.support := by
    intro n hn hv
    rcases (hCs _).1 hv with hv | ⟨j, _, hj, he⟩
    · rcases htouch _ hv ⟨n, rfl⟩ with he | he <;>
        have := hℓ.injective he <;> omega
    · have := hℓ.injective he
      omega
  have hzero : ∀ n, p' < n → Planar.winding C (ℓ n) = 0 := by
    intro n hn
    exact chord_winding_tail ℓ hℓ C n (fun j hj => htail j (by omega))
  obtain ⟨k, -, -, hk⟩ := Planar.exists_winding_of_isCycle hC
  have hends : ℓ p' ≠ ℓ p := fun he => by
    have := hℓ.injective he
    omega
  obtain ⟨a, ha, R, hR⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hends P₀.reverse
  have haP : a ∈ P₀.support := by
    have hm : a ∈ P₀.reverse.support := by rw [hR]; simp
    simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hm
  have haℓ : a ∉ Set.range ℓ := by
    intro hm
    rcases htouch a haP hm with he | he
    · have hadj : Planar.squareLattice.Adj (ℓ p') (ℓ p) := he ▸ ha
      rcases hchord p' p hadj with hh | hh <;> omega
    · exact ha.ne he.symm
  have har : Planar.CcwSBtw (ℓ (p' - 1) - ℓ p') (a - ℓ p')
      (ℓ (p' + 1) - ℓ p') :=
    (Planar.isRightOf_iff hℓ hc ha haℓ).1
      ((hPr a (hsub a haP)).resolve_left haℓ)
  have hadart : (a, ℓ p') ∈ C.darts.map (·.toProd) := by
    have hd : (ℓ p', a) ∈ P₀.reverse.darts.map (·.toProd) := by rw [hR]; simp
    have hd' := chord_reverse_dart _ hd
    rw [SimpleGraph.Walk.reverse_reverse] at hd'
    change (a, ℓ p') ∈ (P₀.append _).darts.map (·.toProd)
    rw [SimpleGraph.Walk.darts_append, List.map_append, List.mem_append]
    exact Or.inl hd'
  have hpdart : (ℓ p', ℓ (p' - 1)) ∈ C.darts.map (·.toProd) := by
    simpa only [sub_add_cancel] using
      chord_cycle_reverse_line_dart hℓ (by omega) P₀ (p' - 1) (by omega) (by omega)
  have hnturn : ¬ Planar.CcwSBtw (ℓ (p' - 1) - ℓ p')
      (ℓ (p' + 1) - ℓ p') (a - ℓ p') := by
    intro hh
    exact sbtw_asymm har (sbtw_cyclic_left hh)
  have hkone : k = 1 := by
    have he := hk a (ℓ p') (ℓ (p' - 1)) (ℓ (p' + 1)) hadart hpdart
      (hℓ.adj p') (htail _ (by omega))
    rw [ite_eq_right hnturn, hzero _ (by omega)] at he
    omega
  have hQends : ℓ q ≠ ℓ q' := fun he => by
    have := hℓ.injective he
    omega
  obtain ⟨y, hy, S, hS⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hQends Q.bypass
  have hQpath := Q.bypass_isPath
  rw [hS] at hQpath
  have hSmem : ∀ v ∈ S.support, v ∈ Q.support := by
    intro v hv
    apply Q.support_bypass_subset_support
    rw [hS]
    exact List.mem_cons_of_mem _ hv
  have hyℓ : y ∉ Set.range ℓ := by
    intro hm
    rcases hQ y (hSmem y S.start_mem_support) hm with he | he
    · exact hy.ne he.symm
    · have hadj : Planar.squareLattice.Adj (ℓ q) (ℓ q') := he ▸ hy
      rcases hchord q q' hadj with hh | hh <;> omega
  have hSavoid : ∀ v ∈ S.support, v ∉ C.support := by
    intro v hv hvC
    rcases (hCs v).1 hvC with hvP | ⟨n, hn, hn', he⟩
    · exact hdis v (hsub v hvP) (hSmem v hv)
    · rcases hQ v (hSmem v hv) ⟨n, he⟩ with hvq | hvq'
      · have hnq : n = q := hℓ.injective (he.trans hvq)
        have hnot := chord_path_start_not_tail hQpath
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnot
        exact hnot (hvq ▸ hv)
      · have hnq' := hℓ.injective (he.trans hvq')
        omega
  have hyr : Planar.CcwSBtw (ℓ (q - 1) - ℓ q) (y - ℓ q) (ℓ (q + 1) - ℓ q) :=
    (Planar.isRightOf_iff hℓ hc hy hyℓ).1
      ((hQr y (hSmem y S.start_mem_support)).resolve_left hyℓ)
  have hqdart : (ℓ (q + 1), ℓ q) ∈ C.darts.map (·.toProd) :=
    chord_cycle_reverse_line_dart hℓ (by omega) P₀ q (by omega) hqp'
  have hqpdart : (ℓ q, ℓ (q - 1)) ∈ C.darts.map (·.toProd) := by
    simpa only [sub_add_cancel] using
      chord_cycle_reverse_line_dart hℓ (by omega) P₀ (q - 1) (by omega) (by omega)
  have hyone := hk (ℓ (q + 1)) (ℓ q) (ℓ (q - 1)) y hqdart hqpdart hy
    (hSavoid y S.start_mem_support)
  rw [ite_eq_left hyr, hkone] at hyone
  have hyzero := Planar.winding_eq_of_walk C S hSavoid
  rw [hzero q' hp'q', hyone] at hyzero
  omega

end AhlbergHoffman.A2.Prescribed
