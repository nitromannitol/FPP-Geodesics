/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Walks
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Normalization
public import AhlbergHoffman.Strict.Roads.BlockClock
public import AhlbergHoffman.Strict.Roads.CostReindex
public import AhlbergHoffman.Strict.R415.P1.Coding.Rebase
import Mathlib.Tactic.Ring

/-! # Concatenation of finite walks with varying endpoints

A `WalkChain` is a two-sided sequence of actual finite lattice walks of positive length
whose endpoints match. Its vertex sequence retains every traversal of every piece,
including repetitions and zero-weight edges; lengths count occurrences, not passage cost.

* `WalkChain.vertex`, `vertex_adjacent`, `path_occurrences`: the concatenated adjacent
  vertex sequence and the exact identification of every piece occurrence.
* `WalkChain.withClock`: the normalized `ParametrizedWalk` for **any** supplied
  continuous, monotone, proper physical clock (the running-maximum clock is built
  separately).
* `complete_piece_correctedCost`, `complete_piece_withClock`: after any clock and
  normalization, the raw occurrence cost between two piece endpoints is the corrected
  walk cost of that piece; all physical cost units are retained.
* `vertex_eq_of_local_paths(_closed)`: agreement of finitely many pieces and lengths
  gives local vertex agreement after one integer rebase.
* `vertex_rebase`, `withClock_covariance`: lattice translation of all pieces and a
  shifted clock give the exact `RoadWithInputRadius.covariance` shape (vertex shift by
  `z`, clock shift by `t`, one integer relabelling `l`).
-/

@[expose] public noncomputable section

open Filter SimpleGraph

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-- Raw occurrence costs are invariant under an integer relabelling and lattice
translation of a road, with the configuration translated accordingly. -/
theorem rawOccurrenceCost_rebase (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R S : ParametrizedWalk) (l : ℤ) (z : ℤ × ℤ)
    (hv : ∀ j, R.1.1 (j + l) = S.1.1 j + z) (u v : ℝ) :
    P2.rawOccurrenceCost h ω R (u + l) (v + l) =
      P2.rawOccurrenceCost h (Shape.shift z ω) S u v := by
  have he (j : ℤ) : Roads.costPrimitive ω R (j + l) =
      Roads.costPrimitive (Shape.shift z ω) S j + Roads.costPrimitive ω R l :=
    Roads.integerPrimitive_reindex _ _ l (Roads.edgeWeight_reindex ω l z hv) j
  simp only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive,
    Roads.interpolateSequence_reindex _ _ l _ he, P1.walkPoint_rebase R S l z hv, map_add]
  ring

/-- A two-sided chain of actual finite walks of positive length with matching endpoints. -/
structure WalkChain where
  endpoint : ℤ → ℤ × ℤ
  path : ∀ k, grid.Walk (endpoint k) (endpoint (k + 1))
  positive_length : ∀ k, 0 < (path k).length

namespace WalkChain

/-- The piece lengths as positive naturals. -/
def lengths (A : WalkChain) (k : ℤ) : ℕ+ := ⟨(A.path k).length, A.positive_length k⟩

/-- The concatenated vertex sequence. -/
def vertex (A : WalkChain) (i : ℤ) : ℤ × ℤ :=
  (A.path (Roads.blockIndex A.lengths i)).getVert
    (i - Roads.blockStart A.lengths (Roads.blockIndex A.lengths i)).toNat

theorem vertex_start (A : WalkChain) (k : ℤ) :
    A.vertex (Roads.blockStart A.lengths k) = A.endpoint k := by
  simp only [vertex, Roads.blockIndex_start, sub_self, Int.toNat_zero, Walk.getVert_zero]

theorem vertex_on_interval (A : WalkChain) (k i : ℤ)
    (hi : Roads.blockStart A.lengths k ≤ i ∧ i ≤ Roads.blockStart A.lengths (k + 1)) :
    A.vertex i = (A.path k).getVert (i - Roads.blockStart A.lengths k).toNat := by
  by_cases he : i = Roads.blockStart A.lengths (k + 1)
  · rw [he, vertex_start, Roads.blockStart_add_one]
    change A.endpoint (k + 1) = (A.path k).getVert
      (Roads.blockStart A.lengths k + ((A.path k).length : ℤ) -
        Roads.blockStart A.lengths k).toNat
    rw [add_sub_cancel_left, Int.toNat_natCast, Walk.getVert_length]
  · have hk := (Roads.blockIndex_eq_iff A.lengths i k).mpr ⟨hi.1, lt_of_le_of_ne hi.2 he⟩
    unfold vertex
    rw [hk]

theorem vertex_adjacent (A : WalkChain) (i : ℤ) : grid.Adj (A.vertex i) (A.vertex (i + 1)) := by
  let k := Roads.blockIndex A.lengths i
  have h0 := Roads.blockStart_blockIndex_le A.lengths i
  have h1 := Roads.lt_blockStart_blockIndex_add_one A.lengths i
  change Roads.blockStart A.lengths k ≤ i at h0
  change i < Roads.blockStart A.lengths (k + 1) at h1
  rw [A.vertex_on_interval k i ⟨h0, h1.le⟩,
    A.vertex_on_interval k (i + 1) ⟨by omega, by omega⟩]
  have hlt : (i - Roads.blockStart A.lengths k).toNat < (A.path k).length := by
    have hb := Roads.blockOffset_bounds A.lengths i
    change 0 ≤ i - Roads.blockStart A.lengths k ∧
      i - Roads.blockStart A.lengths k < ((A.path k).length : ℤ) at hb
    omega
  have hoff : (i + 1 - Roads.blockStart A.lengths k).toNat =
      (i - Roads.blockStart A.lengths k).toNat + 1 := by omega
  rw [hoff]
  exact (A.path k).adj_getVert_succ hlt

/-- A coding clock for inspecting this occurrence sequence. The physical tracking clock
is supplied separately. -/
def occurrenceWalk (A : WalkChain) : ParametrizedWalk :=
  ⟨(A.vertex, Roads.blockClock A.lengths), A.vertex_adjacent,
    (Roads.blockClock_strictMono _).monotone, Roads.blockClock_tendsto_atBot _,
    Roads.blockClock_tendsto_atTop _, Roads.blockClock_finite_occurrences _, by
      have he : Roads.blockClock A.lengths 0 = 0 := by
        simpa only [Roads.blockStart_zero, Int.cast_zero] using Roads.blockClock_start A.lengths 0
      constructor
      · rw [← he]
        exact Roads.blockClock_strictMono _ (by norm_num)
      · exact he.ge⟩

/-- The unnormalized road carried by the chain and a supplied clock. -/
def raw (A : WalkChain) (c : C(ℝ, ℝ)) (hm : Monotone c)
    (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop) : UnnormalizedWalk :=
  ⟨(A.vertex, c), A.vertex_adjacent, hm, hb, ht⟩

/-- The normalized road for a supplied continuous, monotone, proper physical clock. -/
def withClock (A : WalkChain) (c : C(ℝ, ℝ)) (hm : Monotone c)
    (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop) : ParametrizedWalk :=
  normalizeWalk (A.raw c hm hb ht)

/-- The integer origin subtracted by the normalization. -/
def origin (A : WalkChain) (c : C(ℝ, ℝ)) (hm : Monotone c)
    (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop) : ℤ :=
  normalizationIndex (A.raw c hm hb ht)

/-- Every original occurrence of every piece appears in the concatenation. -/
theorem path_occurrences (A : WalkChain) (k : ℤ) (j : ℕ) (hj : j ≤ (A.path k).length) :
    A.vertex (Roads.blockStart A.lengths k + j) = (A.path k).getVert j := by
  have hji : Roads.blockStart A.lengths k + j ≤ Roads.blockStart A.lengths (k + 1) := by
    rw [Roads.blockStart_add_one]
    change Roads.blockStart A.lengths k + j ≤ Roads.blockStart A.lengths k + (A.path k).length
    exact add_le_add le_rfl (by exact_mod_cast hj)
  rw [A.vertex_on_interval k _ ⟨by omega, hji⟩, add_sub_cancel_left, Int.toNat_natCast]

/-! ### Whole-piece costs -/

/-- The piece `k`, retyped at its occurrence endpoints in the concatenation. -/
def pathAt (A : WalkChain) (k : ℤ) :
    grid.Walk (A.occurrenceWalk.1.1 (Roads.blockStart A.lengths k))
      (A.occurrenceWalk.1.1 (Roads.blockStart A.lengths k + (A.path k).length)) :=
  (A.path k).copy (A.vertex_start k).symm (by
    have he := A.vertex_start (k + 1)
    rw [Roads.blockStart_add_one] at he
    exact he.symm)

theorem pathAt_length (A : WalkChain) (k : ℤ) : (A.pathAt k).length = (A.path k).length :=
  Walk.length_copy _ _ _

theorem pathAt_getVert (A : WalkChain) (k : ℤ) (j : ℕ) :
    (A.pathAt k).getVert j = (A.path k).getVert j := Walk.getVert_copy _ _ _ _

theorem occurrenceWalk_eq_pathAt (A : WalkChain) (k : ℤ) :
    P1.occurrenceWalk A.occurrenceWalk (Roads.blockStart A.lengths k) (A.path k).length =
      A.pathAt k := by
  apply Walk.ext_getVert_le_length
  · rw [P1.occurrenceWalk_length, A.pathAt_length]
  · intro j hj
    rw [P1.occurrenceWalk_length] at hj
    rw [P1.occurrenceWalk_getVert _ _ _ _ hj, A.pathAt_getVert]
    exact A.path_occurrences k j hj

/-- The cost primitive of the concatenation increases over piece `k` by the literal
walk cost of that piece. -/
theorem complete_piece_cost (A : WalkChain) (ω : Config) (k : ℤ) :
    Roads.costPrimitive ω A.occurrenceWalk (Roads.blockStart A.lengths (k + 1)) -
      Roads.costPrimitive ω A.occurrenceWalk (Roads.blockStart A.lengths k) =
        (walkCost ω (A.path k) : ℝ) := by
  have hc := Roads.occurrenceWalk_cost ω A.occurrenceWalk (Roads.blockStart A.lengths k)
    (A.path k).length
  rw [A.occurrenceWalk_eq_pathAt] at hc
  rw [Roads.blockStart_add_one]
  have he : walkCost ω (A.pathAt k) = walkCost ω (A.path k) := walkCost_copy_eq ω _ _ _
  rw [he] at hc
  exact hc.symm

/-- Whole-piece corrected cost in the coding clock. -/
theorem complete_piece_correctedCost (A : WalkChain) (ω : Config) (h : Plane →L[ℝ] ℝ)
    (g : ℤ → ℝ) (k : ℤ) :
    P2.rawOccurrenceCost h ω A.occurrenceWalk (Roads.blockStart A.lengths k)
        (Roads.blockStart A.lengths (k + 1)) - g (k + 1) + g k =
      correctedPathCost h ω (A.path k) (g k) (g (k + 1)) := by
  simp only [P2.rawOccurrenceCost, P2.signedOccurrencePrimitive,
    Roads.interpolateSequence_int, Roads.walkPoint_int, correctedPathCost,
    show A.occurrenceWalk.1.1 = A.vertex from rfl, A.vertex_start, map_sub]
  rw [show Roads.costPrimitive ω A.occurrenceWalk (Roads.blockStart A.lengths (k + 1)) -
    h (toPlane (A.endpoint (k + 1))) -
      (Roads.costPrimitive ω A.occurrenceWalk (Roads.blockStart A.lengths k) -
        h (toPlane (A.endpoint k))) =
      (Roads.costPrimitive ω A.occurrenceWalk (Roads.blockStart A.lengths (k + 1)) -
        Roads.costPrimitive ω A.occurrenceWalk (Roads.blockStart A.lengths k)) -
          h (toPlane (A.endpoint (k + 1))) + h (toPlane (A.endpoint k)) by ring]
  rw [A.complete_piece_cost]
  ring

/-- Whole-piece corrected cost after **any** supplied physical clock and the first-cut
normalization: normalization subtracts the actual integer origin from both endpoints. -/
theorem complete_piece_withClock (A : WalkChain) (c : C(ℝ, ℝ)) (hm : Monotone c)
    (hb : Tendsto c atBot atBot) (ht : Tendsto c atTop atTop)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g : ℤ → ℝ) (k : ℤ) :
    P2.rawOccurrenceCost h ω (A.withClock c hm hb ht)
        ((Roads.blockStart A.lengths k : ℝ) - A.origin c hm hb ht)
        ((Roads.blockStart A.lengths (k + 1) : ℝ) - A.origin c hm hb ht) - g (k + 1) + g k =
      correctedPathCost h ω (A.path k) (g k) (g (k + 1)) := by
  have hv (j : ℤ) : A.occurrenceWalk.1.1 (j + A.origin c hm hb ht) =
      (A.withClock c hm hb ht).1.1 j + (0 : ℤ × ℤ) := by
    rw [add_zero]
    rfl
  have he := rawOccurrenceCost_rebase h ω A.occurrenceWalk (A.withClock c hm hb ht)
    (A.origin c hm hb ht) 0 hv
    ((Roads.blockStart A.lengths k : ℝ) - A.origin c hm hb ht)
    ((Roads.blockStart A.lengths (k + 1) : ℝ) - A.origin c hm hb ht)
  rw [sub_add_cancel, sub_add_cancel, Shape.shift_zero] at he
  rw [← he]
  exact A.complete_piece_correctedCost ω h g k

/-! ### Local agreement -/

/-- The integer offset between two chains that agree on pieces `a, …`. -/
def localOffset (A S : WalkChain) (k a : ℤ) : ℤ :=
  Roads.blockStart A.lengths (a + k) - Roads.blockStart S.lengths a

theorem blockStart_eq_of_local_lengths (A S : WalkChain) (k a b : ℤ)
    (hl : ∀ j, a ≤ j → j < b → A.lengths (j + k) = S.lengths j)
    (j : ℤ) (hj : a ≤ j ∧ j ≤ b) :
    Roads.blockStart A.lengths (j + k) =
      Roads.blockStart S.lengths j + A.localOffset S k a := by
  have hn : ∀ n : ℕ, (n : ℤ) ≤ b - a →
      Roads.blockStart A.lengths (a + n + k) =
        Roads.blockStart S.lengths (a + n) + A.localOffset S k a := by
    intro n
    induction n with
    | zero => intro _; simp only [Nat.cast_zero, add_zero, localOffset]; omega
    | succ n ih =>
      intro hn
      have hn' : (n : ℤ) ≤ b - a := by omega
      have he := ih hn'
      have hlen := hl (a + n) (by omega) (by omega)
      rw [Nat.cast_succ, show a + ((n : ℤ) + 1) + k = (a + n + k) + 1 by omega,
        show a + ((n : ℤ) + 1) = (a + n) + 1 by omega,
        Roads.blockStart_add_one, Roads.blockStart_add_one, he, hlen]
      omega
  have hh : a + ((j - a).toNat : ℤ) = j := by rw [Int.toNat_of_nonneg (by omega)]; omega
  have he := hn (j - a).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  simpa only [hh] using he

/-- Agreement of pieces `a, …, b-1` (lengths and vertices) gives agreement of the
concatenated vertex sequences on the half-open occurrence window, after one rebase. -/
theorem vertex_eq_of_local_paths (A S : WalkChain) (k a b : ℤ)
    (hl : ∀ j, a ≤ j → j < b → A.lengths (j + k) = S.lengths j)
    (hp : ∀ j, a ≤ j → j < b → ∀ m, (A.path (j + k)).getVert m = (S.path j).getVert m)
    (i : ℤ) (hi : Roads.blockStart S.lengths a ≤ i ∧ i < Roads.blockStart S.lengths b) :
    A.vertex (i + A.localOffset S k a) = S.vertex i := by
  let j := Roads.blockIndex S.lengths i
  have h0 := Roads.blockStart_blockIndex_le S.lengths i
  have h1 := Roads.lt_blockStart_blockIndex_add_one S.lengths i
  change Roads.blockStart S.lengths j ≤ i at h0
  change i < Roads.blockStart S.lengths (j + 1) at h1
  have hja : a ≤ j := by
    by_contra hh
    have hle := (Roads.blockStart_strictMono S.lengths).monotone (show j + 1 ≤ a by omega)
    omega
  have hjb : j < b := by
    by_contra hh
    have hle := (Roads.blockStart_strictMono S.lengths).monotone (le_of_not_gt hh)
    omega
  have hs := A.blockStart_eq_of_local_lengths S k a b hl j ⟨hja, hjb.le⟩
  have hs' := A.blockStart_eq_of_local_lengths S k a b hl (j + 1) ⟨by omega, by omega⟩
  have hk : Roads.blockIndex A.lengths (i + A.localOffset S k a) = j + k := by
    apply (Roads.blockIndex_eq_iff A.lengths _ _).mpr
    rw [hs, show j + k + 1 = (j + 1) + k by omega, hs']
    omega
  change (A.path (Roads.blockIndex A.lengths (i + A.localOffset S k a))).getVert _ =
    (S.path j).getVert _
  rw [hk, hs, show i + A.localOffset S k a -
    (Roads.blockStart S.lengths j + A.localOffset S k a) =
      i - Roads.blockStart S.lengths j by omega]
  exact hp j hja hjb _

/-- The closed-window version, including the terminal vertex of piece `b-1`. -/
theorem vertex_eq_of_local_paths_closed (A S : WalkChain) (k a b : ℤ) (hab : a < b)
    (hl : ∀ j, a ≤ j → j < b → A.lengths (j + k) = S.lengths j)
    (hp : ∀ j, a ≤ j → j < b → ∀ m, (A.path (j + k)).getVert m = (S.path j).getVert m)
    (i : ℤ) (hi : Roads.blockStart S.lengths a ≤ i ∧ i ≤ Roads.blockStart S.lengths b) :
    A.vertex (i + A.localOffset S k a) = S.vertex i := by
  by_cases he : i = Roads.blockStart S.lengths b
  · have hs := A.blockStart_eq_of_local_lengths S k a b hl (b - 1) ⟨by omega, by omega⟩
    have hs' := A.blockStart_eq_of_local_lengths S k a b hl b ⟨hab.le, le_rfl⟩
    have hrS : i ≤ Roads.blockStart S.lengths (b - 1 + 1) := by
      rw [sub_add_cancel]; exact hi.2
    have hlS : Roads.blockStart S.lengths (b - 1) ≤ i := by
      rw [he]
      exact (Roads.blockStart_strictMono S.lengths).monotone (by omega)
    have hA : Roads.blockStart A.lengths (b - 1 + k) ≤ i + A.localOffset S k a ∧
        i + A.localOffset S k a ≤ Roads.blockStart A.lengths (b - 1 + k + 1) := by
      rw [hs, show b - 1 + k + 1 = b + k by omega, hs']
      omega
    rw [A.vertex_on_interval (b - 1 + k) _ hA, S.vertex_on_interval (b - 1) i ⟨hlS, hrS⟩,
      hs, show i + A.localOffset S k a -
        (Roads.blockStart S.lengths (b - 1) + A.localOffset S k a) =
          i - Roads.blockStart S.lengths (b - 1) by omega]
    exact hp (b - 1) (by omega) (by omega) _
  · exact A.vertex_eq_of_local_paths S k a b hl hp i ⟨hi.1, lt_of_le_of_ne hi.2 he⟩

/-! ### Lattice covariance -/

theorem vertex_rebase (A S : WalkChain) (k : ℤ) (z : ℤ × ℤ)
    (hl : ∀ j, A.lengths (j + k) = S.lengths j)
    (hp : ∀ j m, (A.path (j + k)).getVert m = (S.path j).getVert m + z) (i : ℤ) :
    A.vertex (i + Roads.blockStart A.lengths k) = S.vertex i + z := by
  unfold vertex
  rw [Roads.blockIndex_reindex k hl, Roads.blockStart_reindex k hl]
  rw [show i + Roads.blockStart A.lengths k -
    (Roads.blockStart S.lengths (Roads.blockIndex S.lengths i) + Roads.blockStart A.lengths k) =
      i - Roads.blockStart S.lengths (Roads.blockIndex S.lengths i) by omega]
  exact hp _ _

/-- If every piece of `A` from index `k` on is the corresponding piece of `S` translated
by `z`, and the clocks agree up to the occurrence offset and a level shift `t`, then
the two normalized roads have the exact `RoadWithInputRadius.covariance` shape. -/
theorem withClock_covariance (A S : WalkChain) (c d : C(ℝ, ℝ))
    (hcm : Monotone c) (hcb : Tendsto c atBot atBot) (hct : Tendsto c atTop atTop)
    (hdm : Monotone d) (hdb : Tendsto d atBot atBot) (hdt : Tendsto d atTop atTop)
    (k : ℤ) (z : ℤ × ℤ) (t : ℝ)
    (hl : ∀ j, A.lengths (j + k) = S.lengths j)
    (hp : ∀ j m, (A.path (j + k)).getVert m = (S.path j).getVert m + z)
    (hc : ∀ u : ℝ, c (u + Roads.blockStart A.lengths k) = d u + t) :
    ∃ l : ℤ,
      (∀ j : ℤ, (A.withClock c hcm hcb hct).1.1 (j + l) =
        (S.withClock d hdm hdb hdt).1.1 j + z) ∧
      ∀ u : ℝ, (A.withClock c hcm hcb hct).1.2 (u + l) =
        (S.withClock d hdm hdb hdt).1.2 u + t := by
  let nA := A.origin c hcm hcb hct
  let nS := S.origin d hdm hdb hdt
  refine ⟨Roads.blockStart A.lengths k + nS - nA, ?_, ?_⟩
  · intro j
    change A.vertex (j + (Roads.blockStart A.lengths k + nS - nA) + nA) = S.vertex (j + nS) + z
    rw [show j + (Roads.blockStart A.lengths k + nS - nA) + nA =
      (j + nS) + Roads.blockStart A.lengths k by omega]
    exact A.vertex_rebase S k z hl hp _
  · intro u
    change c (u + ((Roads.blockStart A.lengths k + nS - nA : ℤ) : ℝ) + (nA : ℝ)) =
      d (u + nS) + t
    have he : u + ((Roads.blockStart A.lengths k + nS - nA : ℤ) : ℝ) + (nA : ℝ) =
        (u + nS) + Roads.blockStart A.lengths k := by push_cast; ring
    rw [he, hc]

end WalkChain

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
