/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.A2.Faces.Core.Colors
public import Mathlib.Algebra.FiniteSupport.Basic

/-!
# A face with three strict colours: helper lemmas (edge function and line sum)

The antisymmetric edge function `ι` of the three-colour argument counts the transitions
`0 → 2` minus `2 → 0` on lattice edges with both endpoints in a set `U`
(`threeColourFaceIota`); it has finite support when `U` has finitely many sites of colour `2`
(`threeColourFaceIota_finite`). The sum of `lineNet ℓ · ι` over all directed edges is twice the
sum of `ι` along the line (`threeColourFaceAux_lineNet_sum`). On a face with all four vertices in
`U` the counterclockwise boundary sum of `ι` is the signed transition count
(`threeColourFaceIota_boundary`).
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

open scoped Classical in
/-- The signed `0 → 2` transition count of an edge with both endpoints in `U`. -/
noncomputable def threeColourFaceIota (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3)
    (x y : ℤ × ℤ) : ℤ :=
  if squareLattice.Adj x y ∧ x ∈ U ∧ y ∈ U then
    ((if col x = 0 ∧ col y = 2 then 1 else 0) - (if col x = 2 ∧ col y = 0 then 1 else 0) : ℤ)
  else 0

theorem threeColourFaceIota_antisymm (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3) (x y : ℤ × ℤ) :
    threeColourFaceIota U col x y = - threeColourFaceIota U col y x := by
  by_cases h : squareLattice.Adj x y ∧ x ∈ U ∧ y ∈ U
  · have h' : squareLattice.Adj y x ∧ y ∈ U ∧ x ∈ U := ⟨h.1.symm, h.2.2, h.2.1⟩
    have e1 : (col y = 0 ∧ col x = 2) ↔ (col x = 2 ∧ col y = 0) := and_comm
    have e2 : (col y = 2 ∧ col x = 0) ↔ (col x = 0 ∧ col y = 2) := and_comm
    simp only [threeColourFaceIota, h, h', and_self, ite_true, e1, e2]
    ring
  · have h' : ¬ (squareLattice.Adj y x ∧ y ∈ U ∧ x ∈ U) := fun h' =>
      h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
    simp only [threeColourFaceIota, h, h', ite_false, neg_zero]

theorem threeColourFaceIota_adj (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3) (x y : ℤ × ℤ)
    (h : threeColourFaceIota U col x y ≠ 0) : squareLattice.Adj x y := by
  by_contra hn
  exact h (by simp [threeColourFaceIota, hn])

theorem threeColourFaceIota_of_mem (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3) {x y : ℤ × ℤ}
    (hxy : squareLattice.Adj x y) (hx : x ∈ U) (hy : y ∈ U) :
    threeColourFaceIota U col x y =
      ((if col x = 0 ∧ col y = 2 then 1 else 0) - (if col x = 2 ∧ col y = 0 then 1 else 0) : ℤ) := by
  simp [threeColourFaceIota, hxy, hx, hy]

theorem threeColourFaceIota_ne_zero (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3) {x y : ℤ × ℤ}
    (h : threeColourFaceIota U col x y ≠ 0) :
    squareLattice.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ (col x = 2 ∨ col y = 2) := by
  by_cases hc : squareLattice.Adj x y ∧ x ∈ U ∧ y ∈ U
  · refine ⟨hc.1, hc.2.1, hc.2.2, ?_⟩
    rw [threeColourFaceIota_of_mem U col hc.1 hc.2.1 hc.2.2] at h
    by_contra hn
    push Not at hn
    apply h
    have h1 : ¬ (col x = 0 ∧ col y = 2) := fun h => hn.2 h.2
    have h2 : ¬ (col x = 2 ∧ col y = 0) := fun h => hn.1 h.1
    simp [h1, h2]
  · exact absurd (by simp [threeColourFaceIota, hc]) h

/-- The edge function has finite support when `U` has finitely many sites of colour `2`. -/
theorem threeColourFaceIota_finite (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3)
    (hD : {z : ℤ × ℤ | z ∈ U ∧ col z = 2}.Finite) :
    {p : (ℤ × ℤ) × (ℤ × ℤ) | threeColourFaceIota U col p.1 p.2 ≠ 0}.Finite := by
  classical
  let E : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}
  have hE : E.Finite := by simp [E]
  have hmem : ∀ x y : ℤ × ℤ, squareLattice.Adj x y → ∃ e ∈ E, y = x + e := by
    intro x y hxy
    rw [squareLattice_adj_iff] at hxy
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(1, 0), by simp [E], by ext <;> simp <;> omega⟩
    · exact ⟨(0, 1), by simp [E], by ext <;> simp <;> omega⟩
    · exact ⟨(-1, 0), by simp [E], by ext <;> simp <;> omega⟩
    · exact ⟨(0, -1), by simp [E], by ext <;> simp <;> omega⟩
  have hF1 : ((fun q : (ℤ × ℤ) × (ℤ × ℤ) => (q.1, q.1 + q.2)) ''
      ({z : ℤ × ℤ | z ∈ U ∧ col z = 2} ×ˢ E)).Finite := (hD.prod hE).image _
  have hF2 : ((fun q : (ℤ × ℤ) × (ℤ × ℤ) => (q.1 + q.2, q.1)) ''
      ({z : ℤ × ℤ | z ∈ U ∧ col z = 2} ×ˢ E)).Finite := (hD.prod hE).image _
  refine (hF1.union hF2).subset fun p hp => ?_
  obtain ⟨hadj, hx, hy, hc⟩ := threeColourFaceIota_ne_zero U col hp
  obtain ⟨e, he, hye⟩ := hmem _ _ hadj
  rcases hc with hc | hc
  · left
    exact ⟨(p.1, e), ⟨⟨hx, hc⟩, he⟩, Prod.ext rfl hye.symm⟩
  · right
    refine ⟨(p.2, -e), ⟨⟨hy, hc⟩, ?_⟩, ?_⟩
    · have : -e ∈ E := by
        rcases he with rfl | rfl | rfl | rfl <;> simp [E]
      exact this
    · exact Prod.ext (by show p.2 + -e = p.1; rw [hye]; abel) rfl

/-- For a line, the sum of `lineNet ℓ · ι` over all directed edges is twice the sum of `ι` along
the line. -/
theorem threeColourFaceAux_lineNet_sum {ℓ : ℤ → ℤ × ℤ} (hℓ : IsLine squareLattice ℓ)
    (ι : ℤ × ℤ → ℤ × ℤ → ℤ) (hι : ∀ x y, ι x y = - ι y x)
    (hfin : {p : (ℤ × ℤ) × (ℤ × ℤ) | ι p.1 p.2 ≠ 0}.Finite) :
    ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), lineNet ℓ p.1 p.2 * ι p.1 p.2 =
      2 * ∑ᶠ n : ℤ, ι (ℓ n) (ℓ (n + 1)) := by
  classical
  have hne : ∀ n, ℓ n ≠ ℓ (n + 1) := fun n => (hℓ.adj n).ne
  have hT : {n : ℤ | ι (ℓ n) (ℓ (n + 1)) ≠ 0}.Finite :=
    hfin.preimage (f := fun n : ℤ => (ℓ n, ℓ (n + 1))) (fun a _ b _ h =>
      hℓ.injective (Prod.ext_iff.1 h).1)
  set T := hT.toFinset with hTdef
  have hmemT : ∀ n, n ∈ T ↔ ι (ℓ n) (ℓ (n + 1)) ≠ 0 := fun n => by simp [hTdef]
  -- the function summed over the edges
  have hrow : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), lineNet ℓ p.1 p.2 * ι p.1 p.2 =
      ∑ n ∈ T, stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) * ι p.1 p.2 := by
    intro p
    by_cases hp : ι p.1 p.2 = 0
    · simp [hp]
    · rw [← Finset.sum_mul, lineNet]
      congr 1
      refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
      rw [Finset.mem_coe, hmemT]
      have hn' : stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) ≠ 0 := hn
      unfold stepNet at hn'
      by_cases h1 : ℓ n = p.1 ∧ ℓ (n + 1) = p.2
      · rw [h1.1, h1.2]; exact hp
      · by_cases h2 : ℓ n = p.2 ∧ ℓ (n + 1) = p.1
        · rw [h2.1, h2.2, hι p.2 p.1]; exact neg_ne_zero.2 hp
        · exact absurd (by simp [h1, h2]) hn'
  have hcol : ∀ n : ℤ, ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) * ι p.1 p.2 =
      2 * ι (ℓ n) (ℓ (n + 1)) := by
    intro n
    have hab : ((ℓ n, ℓ (n + 1)) : (ℤ × ℤ) × (ℤ × ℤ)) ≠ (ℓ (n + 1), ℓ n) := fun h =>
      hne n (Prod.ext_iff.1 h).1
    rw [finsum_eq_sum_of_support_subset (s := {(ℓ n, ℓ (n + 1)), (ℓ (n + 1), ℓ n)}),
      Finset.sum_pair hab]
    · have e1 : stepNet (ℓ n) (ℓ (n + 1)) (ℓ n) (ℓ (n + 1)) = 1 := by
        simp [stepNet, hne n, (hne n).symm]
      have e2 : stepNet (ℓ (n + 1)) (ℓ n) (ℓ n) (ℓ (n + 1)) = -1 := by
        simp [stepNet, hne n, (hne n).symm]
      simp only [e1, e2]
      rw [hι (ℓ (n + 1)) (ℓ n)]
      ring
    · intro p hp
      have hp' : stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) ≠ 0 := fun h => hp (by simp [h])
      unfold stepNet at hp'
      by_cases h1 : ℓ n = p.1 ∧ ℓ (n + 1) = p.2
      · simp [Prod.ext_iff, h1.1, h1.2]
      · by_cases h2 : ℓ n = p.2 ∧ ℓ (n + 1) = p.1
        · simp [Prod.ext_iff, h2.1, h2.2]
        · exact absurd (by simp [h1, h2]) hp'
  have hcolfin : ∀ n ∈ T, (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) * ι p.1 p.2).HasFiniteSupport := by
    intro n _
    refine (Set.toFinite {(ℓ n, ℓ (n + 1)), (ℓ (n + 1), ℓ n)}).subset fun p hp => ?_
    have hp' : stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) ≠ 0 := fun h => hp (by simp [h])
    unfold stepNet at hp'
    by_cases h1 : ℓ n = p.1 ∧ ℓ (n + 1) = p.2
    · simp [Prod.ext_iff, h1.1, h1.2]
    · by_cases h2 : ℓ n = p.2 ∧ ℓ (n + 1) = p.1
      · simp [Prod.ext_iff, h2.1, h2.2]
      · exact absurd (by simp [h1, h2]) hp'
  calc ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), lineNet ℓ p.1 p.2 * ι p.1 p.2
      = ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), ∑ n ∈ T, stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) * ι p.1 p.2 :=
        finsum_congr hrow
    _ = ∑ n ∈ T, ∑ᶠ p : (ℤ × ℤ) × (ℤ × ℤ), stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) * ι p.1 p.2 :=
        finsum_sum_comm T (fun (p : (ℤ × ℤ) × (ℤ × ℤ)) (n : ℤ) =>
          stepNet p.1 p.2 (ℓ n) (ℓ (n + 1)) * ι p.1 p.2) hcolfin
    _ = ∑ n ∈ T, 2 * ι (ℓ n) (ℓ (n + 1)) := Finset.sum_congr rfl fun n _ => hcol n
    _ = 2 * ∑ᶠ n : ℤ, ι (ℓ n) (ℓ (n + 1)) := by
        rw [← Finset.mul_sum, finsum_eq_sum_of_support_subset (s := T)]
        intro n hn
        rw [Finset.mem_coe, hmemT]
        exact hn

/-- The counterclockwise sum of a function over the four edges of a face listed by four vertices. -/
theorem threeColourFaceAux_sum_four (f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ) (a b c d : ℤ × ℤ) :
    (([a, b, c, d].zip ([a, b, c, d].rotate 1)).map f).sum =
      f (a, b) + f (b, c) + f (c, d) + f (d, a) := by
  have : [a, b, c, d].rotate 1 = [b, c, d, a] := rfl
  rw [this]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

/-- On a face with all four vertices in `U`, the counterclockwise boundary sum of the edge
function is the signed `0 → 2` transition count. -/
theorem threeColourFaceIota_boundary (U : Set (ℤ × ℤ)) (col : ℤ × ℤ → Fin 3) (c : ℤ × ℤ)
    (h : ∀ w ∈ unitFace c, w ∈ U) :
    (((unitFace c).zip ((unitFace c).rotate 1)).map fun q =>
        threeColourFaceIota U col q.1 q.2).sum = signedTransitions col 0 2 (unitFace c) := by
  have h0 : c ∈ U := h _ (by simp [mem_unitFace])
  have h1 : c + (1, 0) ∈ U := h _ (by simp [mem_unitFace])
  have h2 : c + (1, 1) ∈ U := h _ (by simp [mem_unitFace])
  have h3 : c + (0, 1) ∈ U := h _ (by simp [mem_unitFace])
  have a01 : squareLattice.Adj c (c + (1, 0)) := by
    rw [squareLattice_adj_iff]; simp
  have a12 : squareLattice.Adj (c + (1, 0)) (c + (1, 1)) := by
    rw [squareLattice_adj_iff]; simp
  have a23 : squareLattice.Adj (c + (1, 1)) (c + (0, 1)) := by
    rw [squareLattice_adj_iff]; simp
  have a30 : squareLattice.Adj (c + (0, 1)) c := by
    rw [squareLattice_adj_iff]; simp
  rw [signedTransitions, unitFace_eq, threeColourFaceAux_sum_four, threeColourFaceAux_sum_four]
  simp only [threeColourFaceIota_of_mem U col a01 h0 h1, threeColourFaceIota_of_mem U col a12 h1 h2,
    threeColourFaceIota_of_mem U col a23 h2 h3, threeColourFaceIota_of_mem U col a30 h3 h0]

end AhlbergHoffman.A2.Faces
