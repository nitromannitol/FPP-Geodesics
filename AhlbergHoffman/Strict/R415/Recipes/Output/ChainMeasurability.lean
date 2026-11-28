/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainLocality
import Mathlib.Tactic

/-! # Measurability of the output chain from the measurability of its pieces

The improved road is a deterministic function of the flags,
tests and pieces through the replacement partition, the block paths and the block clocks.

Everything discrete is handled through countable selections (`measurable_select'`):
* `PiecesMeasurable S`: the tests, vertices, primary walks (length and vertices), spare road
  vertices and transitions (occurrence, length and vertices, read with a default off their
  tests) are measurable in the parameter;
* `measurable_replacementBlock`, `measurable_partition_boundary`: the replacement partition of
  measurable flags and tests is measurable block by block and boundary by boundary.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SimpleGraph
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots Deterministic.Replacement
  Recipes.Primary

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability through a countable discrete selector. -/
theorem measurable_select' {β α : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace α] {φ : Ω → β} (hφ : Measurable φ)
    {F : β → Ω → α} (hF : ∀ b, Measurable (F b)) : Measurable fun ω => F (φ ω) ω :=
  (measurable_from_prod_countable_right (f := fun q : β × Ω => F q.1 q.2) hF).comp
    (hφ.prodMk measurable_id)

/-- **Measurability of the pieces**, coordinate by coordinate: tests, vertices, primary walks
(length and vertices), spare road vertices and transitions (occurrence, length and vertices,
with a default off their tests). -/
structure PiecesMeasurable {Um Up : Ω → ℤ → Prop} {T : ℤ}
    (S : ∀ ω, ReplacementPieces (Um ω) (Up ω) T) : Prop where
  Um_meas : ∀ j, Measurable fun ω => Um ω j
  Up_meas : ∀ j, Measurable fun ω => Up ω j
  vertex : ∀ j, Measurable fun ω => (S ω).vertex j
  primary_length : ∀ j, Measurable fun ω => ((S ω).primary j).length
  primary_vertex : ∀ j m, Measurable fun ω => ((S ω).primary j).getVert m
  spare : ∀ q, Measurable fun ω => (S ω).spare.1.1 q
  incoming_occurrence : ∀ j,
    Measurable fun ω => if h : Um ω j then ((S ω).incoming j h).occurrence else 0
  incoming_length : ∀ j,
    Measurable fun ω => if h : Um ω j then ((S ω).incoming j h).path.length else 0
  incoming_vertex : ∀ j m,
    Measurable fun ω => if h : Um ω j then ((S ω).incoming j h).path.getVert m else 0
  outgoing_occurrence : ∀ j,
    Measurable fun ω => if h : Up ω j then ((S ω).outgoing j h).occurrence else 0
  outgoing_length : ∀ j,
    Measurable fun ω => if h : Up ω j then ((S ω).outgoing j h).suffix.length else 0
  outgoing_vertex : ∀ j m,
    Measurable fun ω => if h : Up ω j then ((S ω).outgoing j h).suffix.getVert m else 0

/-! ### The replacement partition -/

theorem measurable_replacementBlock {F Um Up : Ω → ℤ → Prop}
    (hF : ∀ j, Measurable fun ω => F ω j) (hUm : ∀ j, Measurable fun ω => Um ω j)
    (hUp : ∀ j, Measurable fun ω => Up ω j) {G L B : ℤ} (hG : 2 * B ≤ G) (j : ℤ) :
    Measurable fun ω => replacementBlock (F ω) (Um ω) (Up ω) G L B j := by
  apply measurable_to_countable'
  intro cd
  have hset : (fun ω => replacementBlock (F ω) (Um ω) (Up ω) G L B j) ⁻¹' {cd} =
      (⋃ a : ℤ, ⋃ b : ℤ, {ω | AcceptedCluster (F ω) (Um ω) (Up ω) G L B a b ∧
        (j ∈ replacementInterval B a b ∧ (a - B, b + B + 1) = cd)}) ∪
        {ω | ¬Covered (F ω) (Um ω) (Up ω) G L B j ∧ (j, j + 1) = cd} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hc : Covered (F ω) (Um ω) (Up ω) G L B j
      · obtain ⟨a, b, hab, hi⟩ := (covered_iff_exists_accepted _ _ _ G L B j).mp hc
        exact Or.inl ⟨a, b, hab, hi, by rw [← h, replacementBlock_accepted hG hab hi]⟩
      · exact Or.inr ⟨hc, by rw [← h, replacementBlock_uncovered hc]⟩
    · rintro (⟨a, b, hab, hi, he⟩ | ⟨hc, he⟩)
      · rw [replacementBlock_accepted hG hab hi, he]
      · rw [replacementBlock_uncovered hc, he]
  rw [hset]
  have hA := measurable_acceptedCluster (F := fun j ω => F ω j) (Um := fun j ω => Um ω j)
    (Up := fun j ω => Up ω j) hF hUm hUp G L B
  have hC := measurable_covered (F := fun j ω => F ω j) (Um := fun j ω => Um ω j)
    (Up := fun j ω => Up ω j) hF hUm hUp G L B j
  refine MeasurableSet.union (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_) ?_
  · exact measurableSet_setOfPred.mpr ((hA a b).and measurable_const)
  · exact measurableSet_setOfPred.mpr (hC.not.and measurable_const)

theorem measurable_partition_boundary {F Um Up : Ω → ℤ → Prop}
    (hF : ∀ j, Measurable fun ω => F ω j) (hUm : ∀ j, Measurable fun ω => Um ω j)
    (hUp : ∀ j, Measurable fun ω => Up ω j) {G L B : ℤ} (hG : 2 * B ≤ G) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (k : ℤ) :
    Measurable fun ω => (replacementPartition (F ω) (Um ω) (Up ω) G L B hG hB hL).boundary k := by
  have hblk (i : ℤ) : Measurable fun ω =>
      (replacementPartition (F ω) (Um ω) (Up ω) G L B hG hB hL).block i :=
    measurable_replacementBlock hF hUm hUp hG i
  induction k using Int.induction_on with
  | zero =>
    simp only [SlotPartition.boundary_zero]
    exact measurable_fst.comp (hblk 0)
  | succ k ih =>
    simp only [SlotPartition.boundary_add_one, SlotPartition.next]
    exact measurable_select' ih fun i => measurable_snd.comp (hblk i)
  | pred k ih =>
    simp only [SlotPartition.boundary_pred, SlotPartition.prev]
    exact measurable_select' ih fun i => measurable_fst.comp (hblk (i - 1))

end Measurability

/-! ### Explicit coordinates of the merged replacements and block paths -/

section Coordinates

variable {Um Up : ℤ → Prop} {T : ℤ}

/-- The transition coordinates, with a default off their tests. -/
def inOcc (S : ReplacementPieces Um Up T) (j : ℤ) : ℤ :=
  if h : Um j then (S.incoming j h).occurrence else 0

def inLen (S : ReplacementPieces Um Up T) (j : ℤ) : ℕ :=
  if h : Um j then (S.incoming j h).path.length else 0

def inVert (S : ReplacementPieces Um Up T) (j : ℤ) (m : ℕ) : ℤ × ℤ :=
  if h : Um j then (S.incoming j h).path.getVert m else 0

def outOcc (S : ReplacementPieces Um Up T) (j : ℤ) : ℤ :=
  if h : Up j then (S.outgoing j h).occurrence else 0

def outLen (S : ReplacementPieces Um Up T) (j : ℤ) : ℕ :=
  if h : Up j then (S.outgoing j h).suffix.length else 0

def outVert (S : ReplacementPieces Um Up T) (j : ℤ) (m : ℕ) : ℤ × ℤ :=
  if h : Up j then (S.outgoing j h).suffix.getVert m else 0

/-- The length of the spare portion of the merged replacement of `[a, b]`. -/
def portionLen (S : ReplacementPieces Um Up T) (B a b : ℤ) : ℕ :=
  (outOcc S (b + B) - inOcc S (a - B)).toNat

/-- The length of the merged replacement of `[a, b]`. -/
def replacementLength (S : ReplacementPieces Um Up T) (B a b : ℤ) : ℕ :=
  inLen S (a - B) + portionLen S B a b + outLen S (b + B)

/-- The vertices of the merged replacement of `[a, b]`. -/
def replacementVertex (S : ReplacementPieces Um Up T) (B a b : ℤ) (m : ℕ) : ℤ × ℤ :=
  if m < inLen S (a - B) + portionLen S B a b then
    (if m < inLen S (a - B) then inVert S (a - B) m
      else S.spare.1.1 (inOcc S (a - B) + ((m - inLen S (a - B) : ℕ) : ℤ)))
  else outVert S (b + B) (m - (inLen S (a - B) + portionLen S B a b))

variable {F : ℤ → Prop} {G L B : ℤ}

theorem replacement_coordinates (S : ReplacementPieces Um Up T) (hT : 1 ≤ T) (hBT : T < B)
    {a b : ℤ} (hab : AcceptedCluster F Um Up G L B a b) :
    (S.replacement hT hBT a b hab).length = replacementLength S B a b ∧
      ∀ m, (S.replacement hT hBT a b hab).getVert m = replacementVertex S B a b m := by
  have hi : inLen S (a - B) = (S.incoming (a - B) hab.2.1).path.length := by
    simp only [inLen, hab.2.1, ↓reduceDIte]
  have hio : inOcc S (a - B) = (S.incoming (a - B) hab.2.1).occurrence := by
    simp only [inOcc, hab.2.1, ↓reduceDIte]
  have hiv (m : ℕ) : inVert S (a - B) m = (S.incoming (a - B) hab.2.1).path.getVert m := by
    simp only [inVert, hab.2.1, ↓reduceDIte]
  have ho : outLen S (b + B) = (S.outgoing (b + B) hab.2.2).suffix.length := by
    simp only [outLen, hab.2.2, ↓reduceDIte]
  have hoo : outOcc S (b + B) = (S.outgoing (b + B) hab.2.2).occurrence := by
    simp only [outOcc, hab.2.2, ↓reduceDIte]
  have hov (m : ℕ) : outVert S (b + B) m = (S.outgoing (b + B) hab.2.2).suffix.getVert m := by
    simp only [outVert, hab.2.2, ↓reduceDIte]
  have hp : portionLen S B a b =
      ((S.outgoing (b + B) hab.2.2).occurrence - (S.incoming (a - B) hab.2.1).occurrence).toNat := by
    rw [portionLen, hoo, hio]
  unfold ReplacementPieces.replacement replacementWalk
  refine ⟨?_, fun m => ?_⟩
  · rw [Walk.length_copy, Walk.length_append, Walk.length_append,
      Deterministic.Replacement.forwardPortion_length, replacementLength, hi, hp, ho]
  · rw [Walk.getVert_copy, Walk.getVert_append, Walk.getVert_append, Walk.length_append,
      Deterministic.Replacement.forwardPortion_length, replacementVertex, hi, hp]
    split_ifs with h1 h2
    · exact (hiv m).symm
    · rw [Deterministic.Replacement.forwardPortion_getVert _ _ _ _ _ (by omega), hio]
    · exact (hov _).symm

/-- The coordinates of the block path of slot `j`. -/
theorem blockPath_coordinates (S : ReplacementPieces Um Up T) (hG : 2 * B ≤ G) (hT : 1 ≤ T)
    (hBT : T < B) (j : ℤ) :
    (S.blockPath (F := F) (L := L) hG hT hBT j).length =
        (if Covered F Um Up G L B j then
          replacementLength S B ((replacementBlock F Um Up G L B j).1 + B)
            ((replacementBlock F Um Up G L B j).2 - B - 1)
        else (S.primary j).length) ∧
      ∀ m, (S.blockPath (F := F) (L := L) hG hT hBT j).getVert m =
        (if Covered F Um Up G L B j then
          replacementVertex S B ((replacementBlock F Um Up G L B j).1 + B)
            ((replacementBlock F Um Up G L B j).2 - B - 1) m
        else (S.primary j).getVert m) := by
  by_cases hc : Covered F Um Up G L B j
  · obtain ⟨a, b, hab, hi⟩ := (covered_iff_exists_accepted F Um Up G L B j).mp hc
    have hblk := replacementBlock_accepted hG hab hi
    have ha : (replacementBlock F Um Up G L B j).1 + B = a := by rw [hblk]; ring
    have hb : (replacementBlock F Um Up G L B j).2 - B - 1 = b := by rw [hblk]; ring
    have hw := blockPath_walkShift_replacement S hG hT hBT hab hi
    have hco := replacement_coordinates S hT hBT hab
    simp only [hc, ↓reduceIte, ha, hb]
    exact ⟨hw.1.trans hco.1, fun m => (hw.2 m).trans (by rw [add_zero, hco.2 m])⟩
  · have hw := blockPath_walkShift_primary S hG hT hBT hc
    simp only [hc, ↓reduceIte]
    exact ⟨hw.1, fun m => (hw.2 m).trans (add_zero _)⟩

end Coordinates

/-! ### Measurability of the merged replacements and block paths -/

section BlockPaths

variable {Ω : Type*} [MeasurableSpace Ω] {Um Up : Ω → ℤ → Prop} {T : ℤ}
  {S : ∀ ω, ReplacementPieces (Um ω) (Up ω) T}

theorem measurable_of_discrete₂ {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable α] [Countable β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (h : α → β → γ) {f : Ω → α} {g : Ω → β} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun ω => h (f ω) (g ω) :=
  measurable_select' hf fun _ => measurable_select' hg fun _ => measurable_const

theorem PiecesMeasurable.measurable_replacementLength (hS : PiecesMeasurable S) (B a b : ℤ) :
    Measurable fun ω => replacementLength (S ω) B a b := by
  have h1 : Measurable fun ω => inLen (S ω) (a - B) := hS.incoming_length _
  have h2 : Measurable fun ω => outOcc (S ω) (b + B) := hS.outgoing_occurrence _
  have h3 : Measurable fun ω => inOcc (S ω) (a - B) := hS.incoming_occurrence _
  have h4 : Measurable fun ω => outLen (S ω) (b + B) := hS.outgoing_length _
  have h23 : Measurable fun ω => portionLen (S ω) B a b :=
    measurable_of_discrete₂ (fun x y : ℤ => (x - y).toNat) h2 h3
  exact measurable_of_discrete₂ (· + ·) (measurable_of_discrete₂ (· + ·) h1 h23) h4

theorem PiecesMeasurable.measurable_replacementVertex (hS : PiecesMeasurable S) (B a b : ℤ) (m : ℕ) :
    Measurable fun ω => replacementVertex (S ω) B a b m := by
  have h1 : Measurable fun ω => inLen (S ω) (a - B) := hS.incoming_length _
  have h3 : Measurable fun ω => inOcc (S ω) (a - B) := hS.incoming_occurrence _
  have h23 : Measurable fun ω => portionLen (S ω) B a b :=
    measurable_of_discrete₂ (fun x y : ℤ => (x - y).toNat) (hS.outgoing_occurrence _) h3
  have key := measurable_select' (h1.prodMk (h3.prodMk h23))
    (F := fun (q : ℕ × ℤ × ℕ) ω' =>
      if m < q.1 + q.2.2 then
        (if m < q.1 then inVert (S ω') (a - B) m
          else (S ω').spare.1.1 (q.2.1 + ((m - q.1 : ℕ) : ℤ)))
      else outVert (S ω') (b + B) (m - (q.1 + q.2.2))) fun q => by
      split_ifs
      · exact hS.incoming_vertex _ _
      · exact hS.spare _
      · exact hS.outgoing_vertex _ _
  exact key

variable {F : Ω → ℤ → Prop} {G L B : ℤ}

theorem PiecesMeasurable.blockPath_length (hS : PiecesMeasurable S)
    (hF : ∀ j, Measurable fun ω => F ω j) (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B) (j : ℤ) :
    Measurable fun ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT j).length := by
  have he : (fun ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT j).length) = fun ω =>
      if Covered (F ω) (Um ω) (Up ω) G L B j then
        replacementLength (S ω) B ((replacementBlock (F ω) (Um ω) (Up ω) G L B j).1 + B)
          ((replacementBlock (F ω) (Um ω) (Up ω) G L B j).2 - B - 1)
      else ((S ω).primary j).length :=
    funext fun ω => (blockPath_coordinates (S ω) hG hT hBT j).1
  rw [he]
  have hC := measurable_covered (F := fun j ω => F ω j) (Um := fun j ω => Um ω j)
    (Up := fun j ω => Up ω j) hF hS.Um_meas hS.Up_meas G L B j
  exact Measurable.ite (measurableSet_setOfPred.mpr hC)
    (measurable_select' (measurable_replacementBlock hF hS.Um_meas hS.Up_meas hG j)
      (F := fun c ω => replacementLength (S ω) B (c.1 + B) (c.2 - B - 1))
      fun c => hS.measurable_replacementLength B _ _)
    (hS.primary_length j)

theorem PiecesMeasurable.blockPath_vertex (hS : PiecesMeasurable S)
    (hF : ∀ j, Measurable fun ω => F ω j) (hG : 2 * B ≤ G) (hT : 1 ≤ T) (hBT : T < B) (j : ℤ)
    (m : ℕ) :
    Measurable fun ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT j).getVert m := by
  have he : (fun ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT j).getVert m) = fun ω =>
      if Covered (F ω) (Um ω) (Up ω) G L B j then
        replacementVertex (S ω) B ((replacementBlock (F ω) (Um ω) (Up ω) G L B j).1 + B)
          ((replacementBlock (F ω) (Um ω) (Up ω) G L B j).2 - B - 1) m
      else ((S ω).primary j).getVert m :=
    funext fun ω => (blockPath_coordinates (S ω) hG hT hBT j).2 m
  rw [he]
  have hC := measurable_covered (F := fun j ω => F ω j) (Um := fun j ω => Um ω j)
    (Up := fun j ω => Up ω j) hF hS.Um_meas hS.Up_meas G L B j
  exact Measurable.ite (measurableSet_setOfPred.mpr hC)
    (measurable_select' (measurable_replacementBlock hF hS.Um_meas hS.Up_meas hG j)
      (F := fun c ω => replacementVertex (S ω) B (c.1 + B) (c.2 - B - 1) m)
      fun c => hS.measurable_replacementVertex B _ _ m)
    (hS.primary_vertex j m)

end BlockPaths

/-! ### Measurability of the output chain -/

section Chain

variable {Ω : Type*} [MeasurableSpace Ω] {Um Up F : Ω → ℤ → Prop} {T G L B : ℤ}
  {S : ∀ ω, ReplacementPieces (Um ω) (Up ω) T}

theorem measurable_finset_sum_int {ι : Type*} (s : Finset ι) {f : ι → Ω → ℤ}
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => ∑ i ∈ s, f i ω := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact measurable_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact measurable_of_discrete₂ (· + ·) (hf i) ih

variable (hS : PiecesMeasurable S) (hF : ∀ j, Measurable fun ω => F ω j) (hG : 2 * B ≤ G)
  (hT : 1 ≤ T) (hBT : T < B) (hB : 0 ≤ B) (hL : 0 ≤ L)
  (hv : ∀ ω, Function.Injective (S ω).vertex)
include hS hF

theorem measurable_chain_path_length (k : ℤ) :
    Measurable fun ω => (((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).path
      k).length := by
  have he : (fun ω => (((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).path
      k).length) = fun ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT
        ((replacementPartition (F ω) (Um ω) (Up ω) G L B hG hB hL).boundary k)).length :=
    funext fun ω => Walk.length_copy _ _ _
  rw [he]
  exact measurable_select' (measurable_partition_boundary hF hS.Um_meas hS.Up_meas hG hB hL k)
    (F := fun i ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT i).length)
    fun i => hS.blockPath_length hF hG hT hBT i

theorem measurable_chain_path_vertex (k : ℤ) (m : ℕ) :
    Measurable fun ω => (((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).path
      k).getVert m := by
  have he : (fun ω => (((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).path
      k).getVert m) = fun ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT
        ((replacementPartition (F ω) (Um ω) (Up ω) G L B hG hB hL).boundary k)).getVert m :=
    funext fun ω => Walk.getVert_copy _ _ _ _
  rw [he]
  exact measurable_select' (measurable_partition_boundary hF hS.Um_meas hS.Up_meas hG hB hL k)
    (F := fun i ω => ((S ω).blockPath (F := F ω) (L := L) hG hT hBT i).getVert m)
    fun i => hS.blockPath_vertex hF hG hT hBT i m

theorem measurable_chain_blockStart (k : ℤ) :
    Measurable fun ω => Roads.blockStart
      ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).lengths k := by
  have hl (j : ℤ) : Measurable fun ω =>
      ((((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).lengths j : ℕ) : ℤ) :=
    (measurable_from_top (f := fun n : ℕ => (n : ℤ))).comp
      (measurable_chain_path_length hS hF hG hT hBT hB hL hv j)
  unfold Roads.blockStart
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    exact measurable_finset_sum_int _ fun j => hl j
  · simp only [hk, ↓reduceIte]
    exact (measurable_from_top (f := fun n : ℤ => -n)).comp (measurable_finset_sum_int _ fun j => hl j)

theorem measurable_chain_blockIndex (q : ℤ) :
    Measurable fun ω => Roads.blockIndex
      ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).lengths q := by
  apply measurable_to_countable'
  intro k
  have hset : (fun ω => Roads.blockIndex
      ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).lengths q) ⁻¹' {k} =
      {ω | Roads.blockStart ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL
          (hv ω)).lengths k ≤ q} ∩
        {ω | q < Roads.blockStart ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL
          (hv ω)).lengths (k + 1)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact Roads.blockIndex_eq_iff _ q k
  rw [hset]
  exact (measurableSet_le (measurable_chain_blockStart hS hF hG hT hBT hB hL hv k)
    measurable_const).inter
    (measurableSet_lt measurable_const (measurable_chain_blockStart hS hF hG hT hBT hB hL hv _))

theorem measurable_chain_vertex (q : ℤ) :
    Measurable fun ω => ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).vertex q := by
  unfold WalkChain.vertex
  refine measurable_select' (measurable_chain_blockIndex hS hF hG hT hBT hB hL hv q)
    (F := fun k ω => (((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).path
      k).getVert (q - Roads.blockStart ((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL
        (hv ω)).lengths k).toNat) fun k => ?_
  exact measurable_select'
    ((measurable_from_top (f := fun n : ℤ => (q - n).toNat)).comp
      (measurable_chain_blockStart hS hF hG hT hBT hB hL hv k))
    (F := fun m ω => (((S ω).outputChain (F := F ω) (L := L) hG hT hBT hB hL (hv ω)).path
      k).getVert m) fun m => measurable_chain_path_vertex hS hF hG hT hBT hB hL hv k m

end Chain

end AhlbergHoffman.Strict.R415.Recipes.Output
