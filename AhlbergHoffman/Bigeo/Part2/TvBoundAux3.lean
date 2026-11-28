/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux
public import Mathlib.Analysis.PSeries

/-!
# Finiteness of the widening regions

Proved geometric preliminaries for the finite density computation in P2-11.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem tv_vertex_height_le {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (e : Edge) (w : ℤ × ℤ) (hw : w ∈ (e : Sym2 (ℤ × ℤ))) :
    (S.J.x2 w).natAbs ≤ S.height e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [PertSetup.height, Sym2.lift_mk]
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem tv_region_finite {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (k : ℤ) (R : ℕ) : (S.region k R).Finite := by
  let B : ℝ := 1 + ((R : ℝ) + S.H₀) / S.J.s
  let N : ℤ := ⌈B⌉
  let V : Set (ℤ × ℤ) := S.J.F.R.symm ''
    (Icc (k - N) (k + N) ×ˢ Icc (-(R : ℤ)) (R : ℤ))
  have hV : V.Finite := ((finite_Icc _ _).prod (finite_Icc _ _)).image _
  have hv (e : Edge) (he : e ∈ S.region k R) (w : ℤ × ℤ)
      (hw : w ∈ (e : Sym2 (ℤ × ℤ))) : w ∈ V := by
    have hh : (S.J.x2 w).natAbs ≤ R := (tv_vertex_height_le S e w hw).trans he.1
    have hx : |(S.J.x1 w : ℝ) - k| ≤ (N : ℝ) := by
      calc
        _ ≤ 1 + ((S.height e : ℝ) + S.H₀) / S.J.s := he.2 w hw
        _ ≤ B := by
          dsimp only [B]
          gcongr
          · exact S.J.s_pos.le
          · exact he.1
        _ ≤ (N : ℝ) := Int.le_ceil B
    have hx' : |S.J.x1 w - k| ≤ N := by exact_mod_cast hx
    have hy : |S.J.x2 w| ≤ (R : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    refine ⟨S.J.F.R w, ⟨?_, ?_⟩, S.J.F.R.symm_apply_apply w⟩
    · change k - N ≤ S.J.x1 w ∧ S.J.x1 w ≤ k + N
      constructor <;> linarith only [(abs_le.1 hx').1, (abs_le.1 hx').2]
    · exact abs_le.1 hy
  have hE : ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => s(p.1, p.2)) '' (V ×ˢ V)).Finite :=
    (hV.prod hV).image _
  apply (hE.preimage Subtype.val_injective.injOn).subset
  intro e he
  rcases e with ⟨e, heGrid⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact ⟨(u, v), ⟨hv _ he u (Sym2.mem_mk_left _ _),
      hv _ he v (Sym2.mem_mk_right _ _)⟩, rfl⟩

theorem tv_union_region_finite {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (k y : ℤ) (R : ℕ) :
    (S.region k R ∪ S.region y R).Finite :=
  (tv_region_finite S k R).union (tv_region_finite S y R)

end AhlbergHoffman.Bigeo.Part2
