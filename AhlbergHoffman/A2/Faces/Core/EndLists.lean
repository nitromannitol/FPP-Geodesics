/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import Mathlib.Basic.ENNReal.Basic

/-!
# Cyclic lists of ends, list sums on a face, the face supremum, ranges and cyclic variations

Part II, Sections 5.1 and 5.2.
A collection of ends is given by an index type `ι`, a representative family `H i : ℤ² → ℕ → ℤ²`
(`H i x` the representative from `x`) and a field `B i` (its Busemann function). The planar order of
ends is `EndsCCW`, read on the representatives from the origin.

* `IsCCWEndList L`: the rays in `L` have pairwise distinct ends and are listed in counterclockwise
  cyclic order (every increasing triple is counterclockwise).
* `listSum ω fs W = Σ_i ∮_W f_i df_{i+1}` (indices modulo the length; `P(f)` of Part II, Section 5.2).
* `faceSup ω H B W = H_F`: the supremum over counterclockwise lists of distinct members of the list sums
  on the face listed by `W`, with potentials `f_i = B_i(0, ·)`.
* `busemannRange B x y = R(x, y)`: the range of `B_i(x, y)` over the collection (zero if it is empty).
* `cyclicVariation H B x y = V_C(x, y)`: the supremum over counterclockwise lists of distinct members of
  `Σ_i |B_{i+1}(x, y) - B_i(x, y)|` (cyclic).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The rays in `L` represent pairwise distinct ends and are listed in counterclockwise cyclic order:
no two coalesce, and every increasing triple of positions is in strict counterclockwise order. -/
def IsCCWEndList (L : List (ℕ → ℤ × ℤ)) : Prop :=
  L.Pairwise (fun g h => ¬ Coalesce g h) ∧
    ∀ i j k : ℕ, ∀ (hij : i < j) (hjk : j < k) (hk : k < L.length),
      EndsCCW (L[i]'(hij.trans (hjk.trans hk))) (L[j]'(hjk.trans hk)) L[k]

/-- The list sum `P(f) = Σ_i ∮_W f_i df_{i+1}` with indices modulo the length of `fs`
(Part II, Section 5.1; Part II, Section 5.2). -/
noncomputable def listSum (ω : Config) (fs : List (ℤ × ℤ → ℝ)) (W : List (ℤ × ℤ)) : ℝ :=
  ((fs.zip (fs.rotate 1)).map fun p => loopIntegral ω p.1 p.2 W).sum

/-- The face supremum `H_F` of a collection (Part II, Section 5.1): the supremum, over
finite lists of members whose representatives from the origin are distinct ends in counterclockwise
order, of the list sums on the face listed by `W` with potentials `B_i(0, ·)`. -/
noncomputable def faceSup (ω : Config) {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) : ENNReal :=
  ⨆ (l : List ι) (_ : IsCCWEndList (l.map fun i => H i 0)),
    ENNReal.ofReal (listSum ω (l.map fun i => B i 0) W)

/-- The range `R(x, y)` of `B_i(x, y)` over the collection (Part II, Section 5.2),
`sup_{i, j} (B_i(x, y) - B_j(x, y))`; zero for an empty collection. -/
noncomputable def busemannRange {ι : Type*} (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) : ENNReal :=
  ⨆ (i : ι) (j : ι), ENNReal.ofReal (B i x y - B j x y)

/-- The cyclic variation `V_C(x, y)` (Part II, Section 5.2): the supremum,
over finite lists of members with distinct ends in counterclockwise order, of
`Σ_i |B_{i+1}(x, y) - B_i(x, y)|` with indices modulo the length. -/
noncomputable def cyclicVariation {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) : ENNReal :=
  ⨆ (l : List ι) (_ : IsCCWEndList (l.map fun i => H i 0)),
    ENNReal.ofReal (((l.zip (l.rotate 1)).map fun p => |B p.2 x y - B p.1 x y|).sum)

/-- The empty list of ends is in counterclockwise order. -/
theorem IsCCWEndList.nil : IsCCWEndList [] := by
  refine ⟨List.Pairwise.nil, fun i j k _ _ hk => ?_⟩
  simp at hk

/-- A single ray is a counterclockwise list of ends. -/
theorem IsCCWEndList.singleton (g : ℕ → ℤ × ℤ) : IsCCWEndList [g] := by
  refine ⟨List.pairwise_singleton _ _, fun i j k hij hjk hk => ?_⟩
  simp at hk
  omega

/-- Two rays form a counterclockwise list of ends exactly when they do not coalesce. -/
theorem isCCWEndList_pair {g h : ℕ → ℤ × ℤ} : IsCCWEndList [g, h] ↔ ¬ Coalesce g h := by
  refine ⟨fun H => by simpa using H.1, fun H => ⟨by simpa using H, fun i j k hij hjk hk => ?_⟩⟩
  simp at hk
  omega

/-- The rays of a counterclockwise list of ends pairwise do not coalesce. -/
theorem IsCCWEndList.pairwise {L : List (ℕ → ℤ × ℤ)} (h : IsCCWEndList L) :
    L.Pairwise (fun g h => ¬ Coalesce g h) :=
  h.1

/-- Every increasing triple of positions of a counterclockwise list of ends is counterclockwise. -/
theorem IsCCWEndList.endsCCW {L : List (ℕ → ℤ × ℤ)} (h : IsCCWEndList L) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    EndsCCW (L[i]'(hij.trans (hjk.trans hk))) (L[j]'(hjk.trans hk)) L[k] :=
  h.2 i j k hij hjk hk

/-- The list sum over the empty list of potentials vanishes. -/
@[simp] theorem listSum_nil (ω : Config) (W : List (ℤ × ℤ)) : listSum ω [] W = 0 := by
  simp [listSum]

/-- The list sum over a single potential is the closed integral `∮_W f df`. -/
@[simp] theorem listSum_singleton (ω : Config) (f : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) :
    listSum ω [f] W = loopIntegral ω f f W := by
  simp [listSum]

/-- The list sum along the empty face vanishes. -/
@[simp] theorem listSum_face_nil (ω : Config) (fs : List (ℤ × ℤ → ℝ)) : listSum ω fs [] = 0 := by
  simp [listSum, loopIntegral_nil]

/-- Each pair of members is bounded by the range. -/
theorem le_busemannRange {ι : Type*} (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) (i j : ι) :
    ENNReal.ofReal (B i x y - B j x y) ≤ busemannRange B x y :=
  le_iSup₂ (f := fun i j => ENNReal.ofReal (B i x y - B j x y)) i j

/-- The range of an empty collection is zero. -/
theorem busemannRange_of_isEmpty {ι : Type*} [IsEmpty ι] (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (x y : ℤ × ℤ) : busemannRange B x y = 0 := by
  simp [busemannRange]

/-- The range of a collection with at most one member is zero. -/
theorem busemannRange_of_subsingleton {ι : Type*} [Subsingleton ι] (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (x y : ℤ × ℤ) : busemannRange B x y = 0 := by
  refine le_antisymm (iSup₂_le fun i j => ?_) zero_le
  rw [Subsingleton.elim j i]
  simp

/-- Each counterclockwise list of distinct ends gives a lower bound for the face supremum. -/
theorem le_faceSup (ω : Config) {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) (l : List ι)
    (hl : IsCCWEndList (l.map fun i => H i 0)) :
    ENNReal.ofReal (listSum ω (l.map fun i => B i 0) W) ≤ faceSup ω H B W :=
  le_iSup₂ (f := fun (l : List ι) (_ : IsCCWEndList (l.map fun i => H i 0)) =>
    ENNReal.ofReal (listSum ω (l.map fun i => B i 0) W)) l hl

/-- The face supremum of an empty collection is zero. -/
theorem faceSup_of_isEmpty (ω : Config) {ι : Type*} [IsEmpty ι] (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (W : List (ℤ × ℤ)) : faceSup ω H B W = 0 := by
  refine le_antisymm (iSup₂_le fun l _ => ?_) zero_le
  cases l with
  | nil => simp
  | cons a _ => exact (IsEmpty.false a).elim

/-- Each counterclockwise list of distinct ends gives a lower bound for the cyclic variation. -/
theorem le_cyclicVariation {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) (l : List ι)
    (hl : IsCCWEndList (l.map fun i => H i 0)) :
    ENNReal.ofReal (((l.zip (l.rotate 1)).map fun p => |B p.2 x y - B p.1 x y|).sum) ≤
      cyclicVariation H B x y :=
  le_iSup₂ (f := fun (l : List ι) (_ : IsCCWEndList (l.map fun i => H i 0)) =>
    ENNReal.ofReal (((l.zip (l.rotate 1)).map fun p => |B p.2 x y - B p.1 x y|).sum)) l hl

/-- The cyclic variation of an empty collection is zero. -/
theorem cyclicVariation_of_isEmpty {ι : Type*} [IsEmpty ι] (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (x y : ℤ × ℤ) : cyclicVariation H B x y = 0 := by
  refine le_antisymm (iSup₂_le fun l _ => ?_) zero_le
  cases l with
  | nil => simp
  | cons a _ => exact (IsEmpty.false a).elim

end AhlbergHoffman.A2
