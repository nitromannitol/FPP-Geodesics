/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainCovariance
import Mathlib.Tactic

/-! # Locality of the output from the locality of its pieces

The flag and test radii of the replacement mask, the block clocks and the window locality of
the improved road are the ingredients.

* `records_eq_of_blockClocks_local`: locally agreeing block-clocked chains have equal window
  records.
* When the pieces agree on a slot window `[s₀, s₁]`, the spare roads agree on an occurrence
  window `[q₀, q₁]` containing every transition occurrence of the slot window, and the flags
  also agree on `[s₀, s₁]`, the block paths of every slot at distance at least `L + B + G` from
  the ends agree. `Closure.Output.walkShift_blockPath_offset` proves this, also up to a
  renumbering of the spare road (using `covered_congr_of_local`,
  `replacementBlock_congr_of_local`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SimpleGraph
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots Deterministic.Replacement
  Recipes.Primary

/-! ### Local agreement of walks -/

/-! ### Pieces agreeing on a window -/

section Pieces

variable {F Um Up F' Um' Up' : ℤ → Prop} {G L B T : ℤ}

end Pieces

/-! ### Partitions agreeing on a window -/

/-- Two slot partitions with the same blocks on `[w₀, w₁]` enumerate the block starts of the
window with a constant offset, from any block start of the window upwards. -/
theorem boundary_offset_of_local (P P' : SlotPartition) {w₀ w₁ : ℤ}
    (hblk : ∀ j ∈ Icc w₀ w₁, P.block j = P'.block j) (j₁ : ℤ)
    (hj₁ : P'.boundary j₁ ∈ Icc w₀ w₁) (n : ℕ)
    (hn : ∀ m : ℕ, m < n → P'.boundary (j₁ + m) ∈ Icc w₀ w₁) :
    P.boundary (j₁ + n + (P.index (P'.boundary j₁) - j₁)) = P'.boundary (j₁ + n) := by
  induction n with
  | zero =>
    have hb := hblk _ hj₁
    have h1 : (P.block (P'.boundary j₁)).1 = P'.boundary j₁ := by
      rw [hb]
      exact P'.boundary_left j₁
    rw [Nat.cast_zero, add_zero, show j₁ + (P.index (P'.boundary j₁) - j₁) =
      P.index (P'.boundary j₁) by ring, P.boundary_index_eq_left, h1]
  | succ n ih =>
    have ih' := ih fun m hm => hn m (by omega)
    have hmem := hn n (by omega)
    rw [show j₁ + ((n + 1 : ℕ) : ℤ) + (P.index (P'.boundary j₁) - j₁) =
        (j₁ + n + (P.index (P'.boundary j₁) - j₁)) + 1 by push_cast; ring,
      P.boundary_add_one, ih', show j₁ + ((n + 1 : ℕ) : ℤ) = (j₁ + n) + 1 by push_cast; ring,
      P'.boundary_add_one]
    simp only [SlotPartition.next]
    rw [hblk _ hmem]

/-! ### Local agreement of block clocks -/

theorem interpolateSequence_congr_shift (f g : ℤ → ℝ) (off : ℤ) {m₀ m₁ : ℤ}
    (hfg : ∀ q ∈ Icc m₀ m₁, f (q + off) = g q) {v : ℝ} (hv : v ∈ Icc (m₀ : ℝ) m₁) :
    Roads.interpolateSequence f (v + off) = Roads.interpolateSequence g v := by
  have hfl : ⌊v + (off : ℝ)⌋ = ⌊v⌋ + off := Int.floor_add_intCast v off
  have h0 : m₀ ≤ ⌊v⌋ := Int.le_floor.mpr hv.1
  have h1 : ⌊v⌋ ≤ m₁ := by
    have := Int.floor_mono hv.2
    rwa [Int.floor_intCast] at this
  unfold Roads.interpolateSequence
  rw [hfl, show v + (off : ℝ) - ((⌊v⌋ + off : ℤ) : ℝ) = v - ⌊v⌋ by push_cast; ring,
    hfg _ ⟨h0, h1⟩]
  by_cases h2 : ⌊v⌋ + 1 ≤ m₁
  · rw [show ⌊v⌋ + off + 1 = (⌊v⌋ + 1) + off by ring, hfg _ ⟨by omega, h2⟩]
  · have he : ⌊v⌋ = m₁ := by omega
    have hv' : v = m₁ := le_antisymm hv.2 (by rw [← he]; exact Int.floor_le v)
    have hz : v - (⌊v⌋ : ℝ) = 0 := by
      rw [he, hv']
      ring
    rw [hz]
    ring

theorem pieceMaximum_congr_shift (x y : C(ℝ, ℝ)) (c : ℝ) {a b u : ℝ}
    (hxy : ∀ v ∈ Icc a b, x (v + c) = y v) (hu : u ∈ Icc a b) :
    pieceMaximum x (a + c) (u + c) = pieceMaximum y a u := by
  unfold pieceMaximum
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  have hmem (t : unitInterval) : a + (t : ℝ) * (u - a) ∈ Icc a b := by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hua : 0 ≤ u - a := sub_nonneg.mpr hu.1
    have hm1 := mul_nonneg ht0 hua
    have hm2 := mul_le_mul_of_nonneg_right ht1 hua
    exact ⟨by linarith, by linarith [hu.2]⟩
  have he (t : unitInterval) : x (a + c + (t : ℝ) * (u + c - (a + c))) =
      y (a + (t : ℝ) * (u - a)) := by
    rw [show a + c + (t : ℝ) * (u + c - (a + c)) = (a + (t : ℝ) * (u - a)) + c by ring,
      hxy _ (hmem t)]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (he t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, he t⟩

/-- Block clocks of horizontal coordinates agreeing on the block after a shift agree. -/
theorem blockClock_congr_shift (x y : C(ℝ, ℝ)) (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hxy : ∀ v ∈ Icc a b, x (v + c) = y v) (t₀ t₁ : ℝ) {u : ℝ} (hu : u ∈ Icc a b) :
    blockClock x (a + c) (b + c) t₀ t₁ (u + c) = blockClock y a b t₀ t₁ u := by
  have ha := hxy a ⟨le_rfl, hab⟩
  have hb := hxy b ⟨hab, le_rfl⟩
  have hcond : x (a + c) < x (b + c) ↔ y a < y b := by rw [ha, hb]
  unfold blockClock
  by_cases h : y a < y b
  · simp only [hcond.mpr h, h, ↓reduceIte, ContinuousMap.coe_mk]
    unfold adjustedClock
    rw [pieceMaximum_congr_shift x y c hxy hu, pieceMaximum_congr_shift x y c hxy ⟨hab, le_rfl⟩,
      ha]
  · simp only [mt hcond.mp h, h, ↓reduceIte, linearClock, ContinuousMap.coe_mk]
    rw [show b + c - (a + c) = b - a by ring, show u + c - (a + c) = u - a by ring]

/-! ### Window records of block-clocked chains -/

/-- **Locally agreeing block-clocked chains have equal window records** (det9's
`chain_records_eq_of_local_pieces`, with the block clocks agreeing by
`blockClock_congr_shift`). -/
theorem records_eq_of_blockClocks_local {μ : PlaneNorm} {f : FlatFace μ} (G : RoadGeometry f)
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
    (k a b : ℤ) (hab : a < b)
    (hl : ∀ j, a ≤ j → j < b → A.lengths (j + k) = A'.lengths j)
    (hp : ∀ j, a ≤ j → j < b → ∀ m, (A.path (j + k)).getVert m = (A'.path j).getVert m)
    (hP : ∀ j, a ≤ j → j ≤ b → P.boundary (j + k) = P'.boundary j)
    (xx yy : ℝ) (hxy : xx ≤ yy) (hxx : (P'.boundary a : ℝ) < xx)
    (hyy : yy < (P'.boundary (b - 1) : ℝ)) :
    roadRecord (A.withClock _ hm hb ht) xx yy hxy =
      roadRecord (A'.withClock _ hm' hb' ht') xx yy hxy := by
  have hcm : ∀ j, MonotoneOn (blockClock x (A.starts j) (A.starts (j + 1)) (P.boundary j)
      (P.boundary (j + 1))) (Icc (A.starts j) (A.starts (j + 1))) := fun j =>
    monotoneOn_blockClock x (A.starts_strictMono (by omega))
      (by exact_mod_cast (P.boundary_strictMono (by omega : j < j + 1)).le)
  have hdm : ∀ j, MonotoneOn (blockClock x' (A'.starts j) (A'.starts (j + 1)) (P'.boundary j)
      (P'.boundary (j + 1))) (Icc (A'.starts j) (A'.starts (j + 1))) := fun j =>
    monotoneOn_blockClock x' (A'.starts_strictMono (by omega))
      (by exact_mod_cast (P'.boundary_strictMono (by omega : j < j + 1)).le)
  have hpieces : ∀ j, a ≤ j → j < b → ∀ u ∈ Icc (A'.starts j) (A'.starts (j + 1)),
      blockClock x (A.starts (j + k)) (A.starts (j + k + 1)) (P.boundary (j + k))
        (P.boundary (j + k + 1)) (u + A.localOffset A' k a) =
      blockClock x' (A'.starts j) (A'.starts (j + 1)) (P'.boundary j) (P'.boundary (j + 1)) u := by
    intro j hja hjb u hu
    have hs1 : A.starts (j + k) = A'.starts j + A.localOffset A' k a := by
      change (Roads.blockStart A.lengths (j + k) : ℝ) = (Roads.blockStart A'.lengths j : ℝ) + _
      exact_mod_cast A.blockStart_eq_of_local_lengths A' k a b hl j ⟨hja, hjb.le⟩
    have hs2 : A.starts (j + k + 1) = A'.starts (j + 1) + A.localOffset A' k a := by
      rw [show j + k + 1 = (j + 1) + k by ring]
      change (Roads.blockStart A.lengths ((j + 1) + k) : ℝ) =
        (Roads.blockStart A'.lengths (j + 1) : ℝ) + _
      exact_mod_cast A.blockStart_eq_of_local_lengths A' k a b hl (j + 1) ⟨by omega, by omega⟩
    have hlo : (Roads.blockStart A'.lengths a : ℝ) ≤ A'.starts j := by
      change (Roads.blockStart A'.lengths a : ℝ) ≤ (Roads.blockStart A'.lengths j : ℝ)
      exact_mod_cast (Roads.blockStart_strictMono A'.lengths).monotone hja
    have hhi : A'.starts (j + 1) ≤ (Roads.blockStart A'.lengths b : ℝ) := by
      change (Roads.blockStart A'.lengths (j + 1) : ℝ) ≤ (Roads.blockStart A'.lengths b : ℝ)
      exact_mod_cast (Roads.blockStart_strictMono A'.lengths).monotone (show j + 1 ≤ b by omega)
    have hxv : ∀ v ∈ Icc (A'.starts j) (A'.starts (j + 1)),
        x (v + A.localOffset A' k a) = x' v := by
      intro v hv
      rw [hx, hx']
      refine interpolateSequence_congr_shift _ _ _ (m₀ := Roads.blockStart A'.lengths a)
        (m₁ := Roads.blockStart A'.lengths b) (fun q hq => ?_) ⟨hlo.trans hv.1, hv.2.trans hhi⟩
      rw [A.vertex_eq_of_local_paths_closed A' k a b hab hl hp q ⟨hq.1, hq.2⟩]
    rw [hs1, hs2, hP j hja hjb.le, show j + k + 1 = (j + 1) + k by ring,
      hP (j + 1) (by omega) (by omega)]
    exact blockClock_congr_shift x x' _ (A'.starts_strictMono (by omega)).le hxv _ _ hu
  exact A.chain_records_eq_of_local_pieces A' P P' _ _ hs he hs' he' hcm hdm k a b hab hl hp
    hpieces xx yy hxy hxx hyy

/-! ### The output on the world roads -/

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}

/-- The radius of the replacement mask (flags `L + B + G`, tests `L + 2B`). -/
abbrev maskRadius (R : ℕ) : ℤ := clusterLength R + clusterMargin R + clusterGap R

/-- The span bound of a replacement block. -/
abbrev spanBound (R : ℕ) : ℤ := clusterLength R + 2 * clusterMargin R + 1

end AhlbergHoffman.Strict.R415.Recipes.Output
