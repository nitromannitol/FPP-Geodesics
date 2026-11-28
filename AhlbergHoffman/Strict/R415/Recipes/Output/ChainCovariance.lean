/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.CarrierTracking
import Mathlib.Tactic

/-! # Covariance of the output from the covariance of its pieces

The improved road is built from the pieces by the
replacement partition and the block clocks; translation of all inputs translates it.

* `WalkShift p q z`: `p` is `q` translated by `z` (equal lengths, vertices shifted by `z`),
  closed under copies, concatenation, reversal of the roles and composition; forward portions
  of reindexed translated roads are shifted (`walkShift_forwardPortion`).
* `PiecesShift S S' i z m`: the replacement pieces `S'` are the pieces `S` re-indexed by `i`
  slots and translated by `-z` (spare occurrences re-indexed by `m`). Then the block paths
  (`walkShift_blockPath`) and the pieces of the output chain (`outputChain_walkShift`) are
  shifted.
* `blockClock_shift`, `chainClock_shift`: the block clocks of `Carrier.lean` and the glued clock
  translate exactly when the horizontal coordinate does.
* `covariance_of_blockClocks`: `withClock_covariance` for block-clocked chains.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SimpleGraph
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots Deterministic.Replacement
  Recipes.Primary

/-! ### Shifted walks -/

/-- `p` is `q` translated by `z`: equal lengths, and every vertex of `p` is the corresponding
vertex of `q` plus `z`. -/
def WalkShift {x y x' y' : ℤ × ℤ} (p : grid.Walk x y) (q : grid.Walk x' y') (z : ℤ × ℤ) :
    Prop :=
  p.length = q.length ∧ ∀ m : ℕ, p.getVert m = q.getVert m + z

namespace WalkShift

theorem refl {x y : ℤ × ℤ} (p : grid.Walk x y) : WalkShift p p 0 :=
  ⟨rfl, fun _ => (add_zero _).symm⟩

theorem symm {x y x' y' : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'} {z : ℤ × ℤ}
    (h : WalkShift p q z) : WalkShift q p (-z) :=
  ⟨h.1.symm, fun m => by rw [h.2 m]; abel⟩

theorem trans {x y x' y' x'' y'' : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'}
    {r : grid.Walk x'' y''} {z z' : ℤ × ℤ} (h : WalkShift p q z) (h' : WalkShift q r z') :
    WalkShift p r (z' + z) :=
  ⟨h.1.trans h'.1, fun m => by rw [h.2 m, h'.2 m]; abel⟩

theorem congr_shift {x y x' y' : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'}
    {z z' : ℤ × ℤ} (h : WalkShift p q z) (hz : z = z') : WalkShift p q z' :=
  hz ▸ h

theorem copy_left {x y x' y' x₁ y₁ : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'}
    {z : ℤ × ℤ} (hx : x = x₁) (hy : y = y₁) :
    WalkShift (p.copy hx hy) q z ↔ WalkShift p q z := by
  simp only [WalkShift, Walk.length_copy, Walk.getVert_copy]

theorem copy_right {x y x' y' x₁ y₁ : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'}
    {z : ℤ × ℤ} (hx : x' = x₁) (hy : y' = y₁) :
    WalkShift p (q.copy hx hy) z ↔ WalkShift p q z := by
  simp only [WalkShift, Walk.length_copy, Walk.getVert_copy]

theorem append {x y w x' y' w' : ℤ × ℤ} {p₁ : grid.Walk x y} {p₂ : grid.Walk y w}
    {q₁ : grid.Walk x' y'} {q₂ : grid.Walk y' w'} {z : ℤ × ℤ} (h₁ : WalkShift p₁ q₁ z)
    (h₂ : WalkShift p₂ q₂ z) : WalkShift (p₁.append p₂) (q₁.append q₂) z := by
  refine ⟨by simp only [Walk.length_append, h₁.1, h₂.1], fun m => ?_⟩
  rw [Walk.getVert_append, Walk.getVert_append, h₁.1]
  split_ifs
  · exact h₁.2 m
  · exact h₂.2 _

end WalkShift

/-- Forward portions of a road and of its re-indexed translate are shifted. -/
theorem walkShift_forwardPortion (R R' : ParametrizedWalk) (m : ℤ) (z : ℤ × ℤ)
    (hv : ∀ q, R.1.1 (q + m) = R'.1.1 q + z) {a b a₁ b₁ : ℤ} (ha : a₁ = a + m)
    (hb : b₁ = b + m) (hab₁ : a₁ ≤ b₁) (hab : a ≤ b) :
    WalkShift (Deterministic.Replacement.forwardPortion R a₁ b₁ hab₁)
      (Deterministic.Replacement.forwardPortion R' a b hab) z := by
  subst ha hb
  have hd : b + m - (a + m) = b - a := by ring
  refine ⟨by rw [Deterministic.Replacement.forwardPortion_length,
    Deterministic.Replacement.forwardPortion_length, hd], fun k => ?_⟩
  by_cases hk : k ≤ (b - a).toNat
  · rw [Deterministic.Replacement.forwardPortion_getVert _ _ _ _ k (by rw [hd]; exact hk),
      Deterministic.Replacement.forwardPortion_getVert _ _ _ _ k hk,
      show a + m + (k : ℤ) = (a + k) + m by ring, hv]
  · have hk' : (b - a).toNat < k := not_le.mp hk
    rw [Walk.getVert_of_length_le _
        (by rw [Deterministic.Replacement.forwardPortion_length, hd]; exact hk'.le),
      Walk.getVert_of_length_le _
        (by rw [Deterministic.Replacement.forwardPortion_length]; exact hk'.le), hv]

/-- Merged replacements of shifted transitions on a re-indexed translated spare road are
shifted. -/
theorem walkShift_replacementWalk {S S' : ParametrizedWalk} {x y x' y' : ℤ × ℤ}
    {u v u' v' : ℝ} (A : SpareArrival S x u) (D : SpareDeparture S v y) (huv : u ≤ v)
    (A' : SpareArrival S' x' u') (D' : SpareDeparture S' v' y') (huv' : u' ≤ v') (m : ℤ)
    (z : ℤ × ℤ) (hv : ∀ q, S.1.1 (q + m) = S'.1.1 q + z)
    (hA : A.occurrence = A'.occurrence + m ∧ WalkShift A.path A'.path z)
    (hD : D.occurrence = D'.occurrence + m ∧ WalkShift D.suffix D'.suffix z) :
    WalkShift (replacementWalk A D huv) (replacementWalk A' D' huv') z := by
  unfold replacementWalk
  exact (hA.2.append (walkShift_forwardPortion S S' m z hv hA.1 hD.1 _ _)).append hD.2

/-! ### Shifted pieces -/

/-- The pieces `S'` are the pieces `S` re-indexed by `i` slots and translated by `-z`, with the
spare occurrences re-indexed by `m`. Indices are related by equations, so that no dependent
rewriting is needed. -/
structure PiecesShift {Um Up Um' Up' : ℤ → Prop} {T : ℤ} (S : ReplacementPieces Um Up T)
    (S' : ReplacementPieces Um' Up' T) (i : ℤ) (z : ℤ × ℤ) (m : ℤ) : Prop where
  Um_iff : ∀ j, Um' j ↔ Um (j + i)
  Up_iff : ∀ j, Up' j ↔ Up (j + i)
  vertex : ∀ j, S.vertex (j + i) = S'.vertex j + z
  primary : ∀ j j', j = j' + i → WalkShift (S.primary j) (S'.primary j') z
  spare : ∀ q, S.spare.1.1 (q + m) = S'.spare.1.1 q + z
  incoming : ∀ j j' (h : Um j) (h' : Um' j'), j = j' + i →
    (S.incoming j h).occurrence = (S'.incoming j' h').occurrence + m ∧
      WalkShift (S.incoming j h).path (S'.incoming j' h').path z
  outgoing : ∀ j j' (h : Up j) (h' : Up' j'), j = j' + i →
    (S.outgoing j h).occurrence = (S'.outgoing j' h').occurrence + m ∧
      WalkShift (S.outgoing j h).suffix (S'.outgoing j' h').suffix z

section Pieces

variable {F Um Up : ℤ → Prop} {G L B T : ℤ}

theorem walkShift_replacement_congr (S : ReplacementPieces Um Up T) (hT : 1 ≤ T)
    (hBT : T < B) {a b a₀ b₀ : ℤ} (h₀ : AcceptedCluster F Um Up G L B a₀ b₀)
    (h : AcceptedCluster F Um Up G L B a b) (ha : a₀ = a) (hb : b₀ = b) :
    WalkShift (S.replacement hT hBT a₀ b₀ h₀) (S.replacement hT hBT a b h) 0 := by
  subst ha hb
  exact WalkShift.refl _

/-- In a covered slot, the block path is the replacement of any accepted cluster containing
it. -/
theorem blockPath_walkShift_replacement (S : ReplacementPieces Um Up T) (hG : 2 * B ≤ G)
    (hT : 1 ≤ T) (hBT : T < B) {a b i : ℤ} (hab : AcceptedCluster F Um Up G L B a b)
    (hi : i ∈ replacementInterval B a b) :
    WalkShift (S.blockPath (F := F) (L := L) hG hT hBT i) (S.replacement hT hBT a b hab) 0 := by
  have hc : Covered F Um Up G L B i :=
    (covered_iff_exists_accepted F Um Up G L B i).mpr ⟨a, b, hab, hi⟩
  have hw := (covered_iff_exists_accepted F Um Up G L B i).mp hc
  have huniq := accepted_containing_unique hG hw.choose_spec.choose_spec.1 hab
    hw.choose_spec.choose_spec.2 hi
  unfold ReplacementPieces.blockPath
  rw [dite_eq_left hc]
  exact (WalkShift.copy_left _ _).mpr (walkShift_replacement_congr S hT hBT _ hab
    (congrArg Prod.fst huniq) (congrArg Prod.snd huniq))

/-- In an uncovered slot, the block path is the primary piece. -/
theorem blockPath_walkShift_primary (S : ReplacementPieces Um Up T) (hG : 2 * B ≤ G)
    (hT : 1 ≤ T) (hBT : T < B) {i : ℤ} (hi : ¬Covered F Um Up G L B i) :
    WalkShift (S.blockPath (F := F) (L := L) hG hT hBT i) (S.primary i) 0 := by
  unfold ReplacementPieces.blockPath
  rw [dite_eq_right hi]
  exact (WalkShift.copy_left _ _).mpr (WalkShift.refl _)

/-- **Block paths of shifted pieces are shifted.** -/
theorem walkShift_blockPath {F' Um' Up' : ℤ → Prop} (S : ReplacementPieces Um Up T)
    (S' : ReplacementPieces Um' Up' T) {i : ℤ} {z : ℤ × ℤ} {m : ℤ}
    (hS : PiecesShift S S' i z m) (hF : ∀ j, F' j ↔ F (j + i)) (hG : 2 * B ≤ G)
    (hT : 1 ≤ T) (hBT : T < B) (j j' : ℤ) (hj : j = j' + i) :
    WalkShift (S.blockPath (F := F) (L := L) hG hT hBT j)
      (S'.blockPath (F := F') (L := L) hG hT hBT j') z := by
  obtain rfl : F' = fun j => F (j + i) := funext fun j => propext (hF j)
  obtain rfl : Um' = fun j => Um (j + i) := funext fun j => propext (hS.Um_iff j)
  obtain rfl : Up' = fun j => Up (j + i) := funext fun j => propext (hS.Up_iff j)
  subst hj
  by_cases hc' : Covered (fun j => F (j + i)) (fun j => Um (j + i)) (fun j => Up (j + i))
      G L B j'
  · obtain ⟨a', b', hab', hi'⟩ := (covered_iff_exists_accepted _ _ _ G L B j').mp hc'
    have hab := (acceptedCluster_translate F Um Up G L B a' b' i).mp hab'
    have hi : j' + i ∈ replacementInterval B (a' + i) (b' + i) := by
      simp only [replacementInterval, Set.mem_Icc] at hi' ⊢
      omega
    have hrep : WalkShift (S.replacement hT hBT (a' + i) (b' + i) hab)
        (S'.replacement hT hBT a' b' hab') z := by
      unfold ReplacementPieces.replacement
      rw [WalkShift.copy_left, WalkShift.copy_right]
      exact walkShift_replacementWalk _ _ _ _ _ _ m z hS.spare
        (hS.incoming _ _ _ _ (by ring)) (hS.outgoing _ _ _ _ (by ring))
    exact (((blockPath_walkShift_replacement S hG hT hBT hab hi).trans hrep).trans
      (blockPath_walkShift_replacement S' hG hT hBT hab' hi').symm).congr_shift (by simp)
  · have hc : ¬Covered F Um Up G L B (j' + i) := fun h =>
      hc' ((covered_translate F Um Up G L B j' i).mpr h)
    exact (((blockPath_walkShift_primary S hG hT hBT hc).trans (hS.primary _ _ rfl)).trans
      (blockPath_walkShift_primary S' hG hT hBT hc').symm).congr_shift (by simp)

/-- **The pieces of the output chain of shifted pieces are shifted**, after the rebase of the
block enumeration by the block index of slot `i`. -/
theorem outputChain_walkShift {F' Um' Up' : ℤ → Prop} (S : ReplacementPieces Um Up T)
    (S' : ReplacementPieces Um' Up' T) {i : ℤ} {z : ℤ × ℤ} {m : ℤ}
    (hS : PiecesShift S S' i z m) (hF : ∀ j, F' j ↔ F (j + i)) (hG : 2 * B ≤ G) (hT : 1 ≤ T)
    (hBT : T < B) (hB : 0 ≤ B) (hL : 0 ≤ L) (hv : Function.Injective S.vertex)
    (hv' : Function.Injective S'.vertex) (k : ℤ) :
    WalkShift ((S.outputChain (F := F) (L := L) hG hT hBT hB hL hv).path
        (k + (replacementPartition F Um Up G L B hG hB hL).index i))
      ((S'.outputChain (F := F') (L := L) hG hT hBT hB hL hv').path k) z := by
  have hbd : (replacementPartition F' Um' Up' G L B hG hB hL).boundary k =
      (replacementPartition F Um Up G L B hG hB hL).boundary
        (k + (replacementPartition F Um Up G L B hG hB hL).index i) - i := by
    obtain rfl : F' = fun j => F (j + i) := funext fun j => propext (hF j)
    obtain rfl : Um' = fun j => Um (j + i) := funext fun j => propext (hS.Um_iff j)
    obtain rfl : Up' = fun j => Up (j + i) := funext fun j => propext (hS.Up_iff j)
    exact replacementPartition_translate_boundary F Um Up G L B i hG hB hL k
  exact (WalkShift.copy_left _ _).mpr ((WalkShift.copy_right _ _).mpr
    (walkShift_blockPath S S' hS hF hG hT hBT _ _ (by rw [hbd]; ring)))

/-- The block boundaries of shifted flags and tests, rebased. -/
theorem replacementPartition_boundary_shift {F' Um' Up' : ℤ → Prop} {i : ℤ}
    (hF : ∀ j, F' j ↔ F (j + i)) (hUm : ∀ j, Um' j ↔ Um (j + i))
    (hUp : ∀ j, Up' j ↔ Up (j + i)) (hG : 2 * B ≤ G) (hB : 0 ≤ B) (hL : 0 ≤ L) (k : ℤ) :
    (replacementPartition F Um Up G L B hG hB hL).boundary
        (k + (replacementPartition F Um Up G L B hG hB hL).index i) =
      (replacementPartition F' Um' Up' G L B hG hB hL).boundary k + i := by
  obtain rfl : F' = fun j => F (j + i) := funext fun j => propext (hF j)
  obtain rfl : Um' = fun j => Um (j + i) := funext fun j => propext (hUm j)
  obtain rfl : Up' = fun j => Up (j + i) := funext fun j => propext (hUp j)
  rw [replacementPartition_translate_boundary F Um Up G L B i hG hB hL k]
  ring

end Pieces

/-! ### Shifted clocks -/

theorem pieceMaximum_shift (x y : C(ℝ, ℝ)) (c d : ℝ) (hxy : ∀ v, x (v + c) = y v + d)
    (a u : ℝ) : pieceMaximum x (a + c) (u + c) = pieceMaximum y a u + d := by
  unfold pieceMaximum
  have himg : (fun t : unitInterval => x (a + c + (t : ℝ) * (u + c - (a + c)))) '' univ =
      (fun r => r + d) '' ((fun t : unitInterval => y (a + (t : ℝ) * (u - a))) '' univ) := by
    rw [Set.image_image]
    congr 1
    funext t
    rw [show a + c + (t : ℝ) * (u + c - (a + c)) = (a + (t : ℝ) * (u - a)) + c by ring, hxy]
  rw [himg]
  have hne : ((fun t : unitInterval => y (a + (t : ℝ) * (u - a))) '' univ).Nonempty :=
    Set.image_nonempty.mpr Set.univ_nonempty
  have hbdd : BddAbove ((fun t : unitInterval => y (a + (t : ℝ) * (u - a))) '' univ) :=
    (isCompact_univ.image (by fun_prop)).bddAbove
  exact ((OrderIso.addRight d).map_csSup' hne hbdd).symm

theorem adjustedClock_shift (x y : C(ℝ, ℝ)) (c d : ℝ) (hxy : ∀ v, x (v + c) = y v + d)
    (a b t₀ t₁ u : ℝ) :
    adjustedClock x (a + c) (b + c) (t₀ + d) (t₁ + d) (u + c) =
      adjustedClock y a b t₀ t₁ u + d := by
  unfold adjustedClock
  rw [pieceMaximum_shift x y c d hxy, pieceMaximum_shift x y c d hxy, hxy]
  ring

/-- The block clocks translate exactly with the horizontal coordinate. -/
theorem blockClock_shift (x y : C(ℝ, ℝ)) (c d : ℝ) (hxy : ∀ v, x (v + c) = y v + d)
    (a b t₀ t₁ u : ℝ) :
    blockClock x (a + c) (b + c) (t₀ + d) (t₁ + d) (u + c) = blockClock y a b t₀ t₁ u + d := by
  have hcond : x (a + c) < x (b + c) ↔ y a < y b := by
    rw [hxy, hxy]
    exact add_lt_add_iff_right d
  unfold blockClock
  by_cases h : y a < y b
  · simp only [hcond.mpr h, h, ↓reduceIte, ContinuousMap.coe_mk]
    exact adjustedClock_shift x y c d hxy a b t₀ t₁ u
  · simp only [mt hcond.mp h, h, ↓reduceIte, linearClock, ContinuousMap.coe_mk]
    have hden : b + c - (a + c) = b - a := by ring
    rw [hden, show u + c - (a + c) = u - a by ring]
    ring

/-- The glued clock translates when the pieces do, after the block rebase. -/
theorem chainClock_shift (A S : WalkChain) (P Q : SlotPartition) (c e : ℤ → C(ℝ, ℝ))
    (hc0 : ∀ j, c j (A.starts j) = (P.boundary j : ℝ))
    (hc1 : ∀ j, c j (A.starts (j + 1)) = (P.boundary (j + 1) : ℝ))
    (he0 : ∀ j, e j (S.starts j) = (Q.boundary j : ℝ))
    (he1 : ∀ j, e j (S.starts (j + 1)) = (Q.boundary (j + 1) : ℝ)) (kb : ℤ) (d : ℝ)
    (hl : ∀ j, A.lengths (j + kb) = S.lengths j)
    (hpieces : ∀ j, ∀ u ∈ Icc (S.starts j) (S.starts (j + 1)),
      c (j + kb) (u + Roads.blockStart A.lengths kb) = e j u + d) (u : ℝ) :
    A.chainClock P c hc0 hc1 (u + Roads.blockStart A.lengths kb) =
      S.chainClock Q e he0 he1 u + d := by
  have hcover := piece_intervals_cover S.starts S.starts_strictMono S.starts_atBot
    S.starts_atTop
  obtain ⟨j, hj⟩ := mem_iUnion.mp
    (show u ∈ ⋃ j, Icc (S.starts j) (S.starts (j + 1)) from hcover ▸ mem_univ u)
  have hs (j : ℤ) : A.starts (j + kb) = S.starts j + Roads.blockStart A.lengths kb := by
    change (Roads.blockStart A.lengths (j + kb) : ℝ) = (Roads.blockStart S.lengths j : ℝ) + _
    exact_mod_cast Roads.blockStart_reindex kb hl j
  have hAu : u + (Roads.blockStart A.lengths kb : ℝ) ∈
      Icc (A.starts (j + kb)) (A.starts (j + kb + 1)) := by
    rw [hs, show j + kb + 1 = (j + 1) + kb by ring, hs]
    exact ⟨add_le_add hj.1 le_rfl, add_le_add hj.2 le_rfl⟩
  rw [A.chainClock_eq P c hc0 hc1 hAu, S.chainClock_eq Q e he0 he1 hj]
  exact hpieces j u hj

/-- **Covariance of block-clocked chains**: if the pieces of `A` from the block `kb` on are the
pieces of `A'` translated by `z`, the levels are shifted by `i`, and `z` has horizontal
coordinate `i`, the two normalized roads have the exact covariance shape of H7. -/
theorem covariance_of_blockClocks {μ : PlaneNorm} {f : FlatFace μ} (G : RoadGeometry f)
    {n : ℝ} (A A' : WalkChain) (P P' : SlotPartition) (x x' : C(ℝ, ℝ))
    (hx : ∀ v, x v =
      Roads.interpolateSequence (fun j => G.frame ((1 / n) • toPlane (A.vertex j)) 0) v)
    (hx' : ∀ v, x' v =
      Roads.interpolateSequence (fun j => G.frame ((1 / n) • toPlane (A'.vertex j)) 0) v)
    (hs : ∀ k, blockClock x (A.starts k) (A.starts (k + 1)) (P.boundary k) (P.boundary (k + 1))
      (A.starts k) = (P.boundary k : ℝ))
    (he : ∀ k, blockClock x (A.starts k) (A.starts (k + 1)) (P.boundary k) (P.boundary (k + 1))
      (A.starts (k + 1)) = (P.boundary (k + 1) : ℝ))
    (hm : Monotone (A.chainClock P (fun k => blockClock x (A.starts k) (A.starts (k + 1))
      (P.boundary k) (P.boundary (k + 1))) hs he))
    (hb : Tendsto (A.chainClock P (fun k => blockClock x (A.starts k) (A.starts (k + 1))
      (P.boundary k) (P.boundary (k + 1))) hs he) atBot atBot)
    (ht : Tendsto (A.chainClock P (fun k => blockClock x (A.starts k) (A.starts (k + 1))
      (P.boundary k) (P.boundary (k + 1))) hs he) atTop atTop)
    (hs' : ∀ k, blockClock x' (A'.starts k) (A'.starts (k + 1)) (P'.boundary k)
      (P'.boundary (k + 1)) (A'.starts k) = (P'.boundary k : ℝ))
    (he' : ∀ k, blockClock x' (A'.starts k) (A'.starts (k + 1)) (P'.boundary k)
      (P'.boundary (k + 1)) (A'.starts (k + 1)) = (P'.boundary (k + 1) : ℝ))
    (hm' : Monotone (A'.chainClock P' (fun k => blockClock x' (A'.starts k) (A'.starts (k + 1))
      (P'.boundary k) (P'.boundary (k + 1))) hs' he'))
    (hb' : Tendsto (A'.chainClock P' (fun k => blockClock x' (A'.starts k)
      (A'.starts (k + 1)) (P'.boundary k) (P'.boundary (k + 1))) hs' he') atBot atBot)
    (ht' : Tendsto (A'.chainClock P' (fun k => blockClock x' (A'.starts k)
      (A'.starts (k + 1)) (P'.boundary k) (P'.boundary (k + 1))) hs' he') atTop atTop)
    (kb : ℤ) (z : ℤ × ℤ) (i : ℤ)
    (hl : ∀ j, A.lengths (j + kb) = A'.lengths j)
    (hp : ∀ j m, (A.path (j + kb)).getVert m = (A'.path j).getVert m + z)
    (hP : ∀ j, P.boundary (j + kb) = P'.boundary j + i)
    (hz : G.frame ((1 / n) • toPlane z) 0 = i) :
    ∃ l : ℤ, (∀ j, (A.withClock _ hm hb ht).1.1 (j + l) = (A'.withClock _ hm' hb' ht').1.1 j + z) ∧
      ∀ u : ℝ, (A.withClock _ hm hb ht).1.2 (u + l) =
        (A'.withClock _ hm' hb' ht').1.2 u + i := by
  have hvert (q : ℤ) : A.vertex (q + Roads.blockStart A.lengths kb) = A'.vertex q + z :=
    A.vertex_rebase A' kb z hl hp q
  have hxx (v : ℝ) : x (v + Roads.blockStart A.lengths kb) = x' v + i := by
    rw [hx, hx']
    refine Roads.interpolateSequence_reindex _ _ _ _ (fun q => ?_) v
    rw [hvert, R418.toPlane_add, smul_add, map_add, Pi.add_apply, hz]
  have hstarts (j : ℤ) : A.starts (j + kb) = A'.starts j + Roads.blockStart A.lengths kb := by
    change (Roads.blockStart A.lengths (j + kb) : ℝ) = (Roads.blockStart A'.lengths j : ℝ) + _
    exact_mod_cast Roads.blockStart_reindex kb hl j
  have hc : ∀ u : ℝ, A.chainClock P (fun k => blockClock x (A.starts k) (A.starts (k + 1))
      (P.boundary k) (P.boundary (k + 1))) hs he (u + Roads.blockStart A.lengths kb) =
      A'.chainClock P' (fun k => blockClock x' (A'.starts k) (A'.starts (k + 1))
        (P'.boundary k) (P'.boundary (k + 1))) hs' he' u + i := by
    refine chainClock_shift A A' P P' _ _ hs he hs' he' kb i hl (fun j u _ => ?_)
    rw [show j + kb + 1 = (j + 1) + kb by ring, hstarts, hstarts, hP, hP]
    push_cast
    exact blockClock_shift x x' _ _ hxx _ _ _ _ u
  exact A.withClock_covariance A' _ _ hm hb ht hm' hb' ht' kb z i hl hp hc

/-! ### The output on the world roads -/

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}

/-- A lattice vector `n i dir` has horizontal coordinate `i` in the frame of its geometry. -/
theorem frame_period_coordinate (I : Run P p S) (o : Fin 2) (i : ℤ) (z : ℤ × ℤ)
    (hz : toPlane z = (I.n : ℝ) • ((i : ℝ) • outputDirection I.plan.g o)) :
    (geometry I o).frame ((1 / (I.n : ℝ)) • toPlane z) 0 = i := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [hz, smul_smul, one_div_mul_cancel hn, one_smul, outputDirection_eq, map_smul,
    frame_directionA]
  simp

end AhlbergHoffman.Strict.R415.Recipes.Output
