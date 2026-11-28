/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Charges
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Partition
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.WalkChain

/-! # Physical primary pieces, successful replacements and the output chain

`ReplacementPieces` is the pathwise output consumed by the replacement: the primary
endpoint vertices `c_i`, the actual primary walks `c_i ⟶ c_{i+1}`, one spare road, and the
incoming/outgoing transition records, which are queried **only** with a proof that their
success test holds (unsuccessful transitions are never assigned fabricated paths).

* `replacement`: the merged two-transition replacement of an accepted cluster, from
  `c_{a-B}` to `c_{b+B+1}`.
* `blockPath`, `outputChain`: the actual block paths and their two-sided concatenation
  along the replacement partition.
* `primaryCost`, `replacementCost`, `localCharge`: the normalized costs and the
  stationary output charge of these actual paths (the abstract `outputCharge` of
  `Charges.lean` instantiated with them).
* `sum_localCharge_block`, `outputChain_path_cost`, `outputChain_whole_cost`: the
  whole-block identity for the actual paths, and after **any** proper physical clock
  and the first-cut normalization, in original physical cost units.

The charge is stated without a sample space.
-/

@[expose] public noncomputable section

open Filter
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-- Actual local paths before replacement. Transition records are queried only with a
proof that their numerical success test holds. -/
structure ReplacementPieces (Um Up : ℤ → Prop) (T : ℤ) where
  vertex : ℤ → ℤ × ℤ
  primary : ∀ i, grid.Walk (vertex i) (vertex (i + 1))
  spare : ParametrizedWalk
  incoming : ∀ i, Um i → SpareArrival spare (vertex i) (cutParameter spare (i + T : ℤ))
  outgoing : ∀ i, Up i →
    SpareDeparture spare (cutParameter spare (i + 1 - T : ℤ)) (vertex (i + 1))

namespace ReplacementPieces

variable {F Um Up : ℤ → Prop} {G L B T : ℤ} (S : ReplacementPieces Um Up T)

/-- The merged replacement of the accepted cluster `[a, b]`: incoming transition at
`a-B`, spare road from parameter `a-B+T` to `b+B+1-T`, outgoing transition at `b+B`. -/
def replacement (hT : 1 ≤ T) (hBT : T < B) (a b : ℤ)
    (hab : AcceptedCluster F Um Up G L B a b) :
    grid.Walk (S.vertex (a - B)) (S.vertex (b + B + 1)) :=
  (replacementWalk (S.incoming (a - B) hab.2.1) (S.outgoing (b + B) hab.2.2)
    (P1.cutParameter_mono S.spare (by exact_mod_cast
      (replacement_marked_cut_bounds hab.1.1 hT hBT).2.1))).copy rfl
    (congrArg S.vertex (by omega))

/-- The actual path of the block containing slot `i`: the replacement of its accepted
cluster, or the primary piece of `i` when uncovered. -/
def blockPath (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B) (i : ℤ) :
    grid.Walk (S.vertex (replacementBlock F Um Up G L B i).1)
      (S.vertex (replacementBlock F Um Up G L B i).2) := by
  by_cases hi : Covered F Um Up G L B i
  · let a := ((covered_iff_exists_accepted F Um Up G L B i).mp hi).choose
    let b := ((covered_iff_exists_accepted F Um Up G L B i).mp hi).choose_spec.choose
    have hab := ((covered_iff_exists_accepted F Um Up G L B i).mp hi).choose_spec.choose_spec
    have he : replacementBlock F Um Up G L B i = (a - B, b + B + 1) :=
      replacementBlock_accepted hG hab.1 hab.2
    exact (S.replacement hT hBT a b hab.1).copy
      (congrArg (fun p : ℤ × ℤ => S.vertex p.1) he).symm
      (congrArg (fun p : ℤ × ℤ => S.vertex p.2) he).symm
  · have he := replacementBlock_uncovered hi
    exact (S.primary i).copy (congrArg (fun p : ℤ × ℤ => S.vertex p.1) he).symm
      (congrArg (fun p : ℤ × ℤ => S.vertex p.2) he).symm

/-- Block paths have positive length when the primary endpoints are distinct. -/
theorem blockPath_positive (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hv : Function.Injective S.vertex) (i : ℤ) :
    0 < (S.blockPath (F := F) (L := L) hG hT hBT i).length := by
  apply Nat.pos_of_ne_zero
  intro he
  have hh := hv (SimpleGraph.Walk.eq_of_length_eq_zero he)
  have hb := replacementBlock_bounds F Um Up G L B i hG hB hL
  omega

/-- The two-sided output chain of block paths along the replacement partition. -/
def outputChain (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hv : Function.Injective S.vertex) : WalkChain := by
  let P := replacementPartition F Um Up G L B hG hB hL
  refine {
    endpoint := fun k => S.vertex (P.boundary k)
    path := fun k => (S.blockPath (F := F) (L := L) hG hT hBT (P.boundary k)).copy ?_ ?_
    positive_length := ?_ }
  · exact congrArg S.vertex (P.boundary_left k)
  · exact congrArg S.vertex (P.boundary_add_one k).symm
  · intro k
    rw [SimpleGraph.Walk.length_copy]
    exact S.blockPath_positive (F := F) hG hT hBT hB hL hv (P.boundary k)

/-! ### Normalized costs and the actual local charge -/

/-- The normalized corrected cost `Z_i` of the primary piece of slot `i`. -/
def primaryCost (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (i : ℤ) : ℝ :=
  correctedPathCost h ω (S.primary i) (g i) (g (i + 1)) / β

/-- The normalized corrected cost `C(a,b)` of the actual replacement, `0` if `[a, b]`
is not accepted. -/
def replacementCost (hT : 1 ≤ T) (hBT : T < B)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (a b : ℤ) : ℝ :=
  if hab : AcceptedCluster F Um Up G L B a b then
    correctedPathCost h ω (S.replacement hT hBT a b hab) (g (a - B)) (g (b + B + 1)) / β
  else 0

/-- The stationary output charge of the actual paths. -/
def localCharge (hT : 1 ≤ T) (hBT : T < B)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (i : ℤ) : ℝ :=
  outputCharge F Um Up (fun j => S.primaryCost h ω g β j)
    (fun a b => S.replacementCost (F := F) (G := G) (L := L) hT hBT h ω g β a b) G L B i

theorem blockPath_cost_uncovered (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (i : ℤ)
    (hi : ¬Covered F Um Up G L B i) :
    correctedPathCost h ω (S.blockPath (F := F) (L := L) hG hT hBT i)
      (g (replacementBlock F Um Up G L B i).1) (g (replacementBlock F Um Up G L B i).2) / β =
      S.primaryCost h ω g β i := by
  simp only [blockPath, dite_eq_right hi, correctedPathCost_copy,
    replacementBlock_uncovered hi, primaryCost]

theorem blockPath_cost_accepted (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (i a b : ℤ)
    (hab : AcceptedCluster F Um Up G L B a b) (hi : i ∈ replacementInterval B a b) :
    correctedPathCost h ω (S.blockPath (F := F) (L := L) hG hT hBT i)
      (g (replacementBlock F Um Up G L B i).1) (g (replacementBlock F Um Up G L B i).2) / β =
      S.replacementCost (F := F) (G := G) (L := L) hT hBT h ω g β a b := by
  have hc := (covered_iff_exists_accepted F Um Up G L B i).mpr ⟨a, b, hab, hi⟩
  let hex := (covered_iff_exists_accepted F Um Up G L B i).mp hc
  have hab' := hex.choose_spec.choose_spec
  have he := accepted_containing_unique hG hab'.1 hab hab'.2 hi
  have hea : hex.choose = a := congrArg Prod.fst he
  have heb : hex.choose_spec.choose = b := congrArg Prod.snd he
  unfold blockPath
  rw [dite_eq_left hc, correctedPathCost_copy]
  simp only [replacementCost, dite_eq_left hab, replacementBlock_accepted hG hab hi]
  subst a
  subst b
  rfl

/-- Whole-block identity for the actual paths: the actual local charges of a block sum
to the normalized corrected cost of its actual path, including the uncovered primary
case. -/
theorem sum_localCharge_block (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B) (hB : 0 ≤ B)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (i : ℤ) :
    (∑ j ∈ Finset.Ico (replacementBlock F Um Up G L B i).1 (replacementBlock F Um Up G L B i).2,
      S.localCharge (F := F) (G := G) (L := L) hT hBT h ω g β j) =
      correctedPathCost h ω (S.blockPath (F := F) (L := L) hG hT hBT i)
        (g (replacementBlock F Um Up G L B i).1) (g (replacementBlock F Um Up G L B i).2) / β := by
  rcases replacementBlock_cases F Um Up G L B i hG with ⟨hi, he⟩ | ⟨a, b, hab, hi, he⟩
  · rw [S.blockPath_cost_uncovered hG hT hBT h ω g β i hi, he]
    have hs : Finset.Ico i (i + 1) = {i} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hs, Finset.sum_singleton]
    exact outputCharge_uncovered F Um Up _ _ hB hi
  · rw [S.blockPath_cost_accepted hG hT hBT h ω g β i a b hab hi, he]
    exact sum_outputCharge_accepted F Um Up _ _ hG hB hab

/-! ### Whole pieces of the output chain -/

theorem outputChain_path_cost (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hv : Function.Injective S.vertex)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (k : ℤ) :
    correctedPathCost h ω ((S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).path k)
        (g ((replacementPartition F Um Up G L B hG hB hL).boundary k))
        (g ((replacementPartition F Um Up G L B hG hB hL).boundary (k + 1))) / β =
      ∑ j ∈ Finset.Ico ((replacementPartition F Um Up G L B hG hB hL).boundary k)
          ((replacementPartition F Um Up G L B hG hB hL).boundary (k + 1)),
        S.localCharge (F := F) (G := G) (L := L) hT hBT h ω g β j := by
  let P := replacementPartition F Um Up G L B hG hB hL
  have he := S.sum_localCharge_block (F := F) (L := L) hG hT hBT hB h ω g β (P.boundary k)
  change (∑ j ∈ Finset.Ico (P.block (P.boundary k)).1 (P.block (P.boundary k)).2,
    S.localCharge (F := F) (G := G) (L := L) hT hBT h ω g β j) =
      correctedPathCost h ω (S.blockPath (F := F) (L := L) hG hT hBT (P.boundary k))
        (g (P.block (P.boundary k)).1) (g (P.block (P.boundary k)).2) / β at he
  rw [P.boundary_block] at he
  have hc : correctedPathCost h ω
      ((S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).path k)
      (g (P.boundary k)) (g (P.boundary (k + 1))) =
      correctedPathCost h ω (S.blockPath (F := F) (L := L) hG hT hBT (P.boundary k))
        (g (P.boundary k)) (g (P.boundary (k + 1))) :=
    correctedPathCost_copy h ω _ _ _ _ _
  rw [hc]
  exact he.symm

/-- The whole-block identity after **any** continuous, monotone, proper physical clock
and the first-cut normalization: the raw occurrence cost of the `k`-th output block,
corrected by its endpoint gauges, is `β` times the sum of the actual local charges of
its old slots (all physical cost units retained). -/
theorem outputChain_whole_cost (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hv : Function.Injective S.vertex)
    (c : C(ℝ, ℝ)) (hm : Monotone c) (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (β : ℝ) (hβ : β ≠ 0) (k : ℤ) :
    P2.rawOccurrenceCost h ω
        ((S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).withClock c hm hb ht)
        ((Roads.blockStart (S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).lengths k : ℝ) -
          (S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).origin c hm hb ht)
        ((Roads.blockStart (S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).lengths (k + 1) :
          ℝ) - (S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).origin c hm hb ht) -
      g ((replacementPartition F Um Up G L B hG hB hL).boundary (k + 1)) +
        g ((replacementPartition F Um Up G L B hG hB hL).boundary k) =
      β * ∑ j ∈ Finset.Ico ((replacementPartition F Um Up G L B hG hB hL).boundary k)
          ((replacementPartition F Um Up G L B hG hB hL).boundary (k + 1)),
        S.localCharge (F := F) (G := G) (L := L) hT hBT h ω g β j := by
  rw [WalkChain.complete_piece_withClock _ c hm hb ht h ω
    (fun j => g ((replacementPartition F Um Up G L B hG hB hL).boundary j)) k]
  have he := S.outputChain_path_cost (F := F) hG hT hBT hB hL hv h ω g β k
  exact (div_eq_iff hβ).mp he |>.trans (mul_comm _ _)

end ReplacementPieces

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
