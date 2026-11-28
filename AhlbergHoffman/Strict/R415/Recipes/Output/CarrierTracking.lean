/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Carrier
public import AhlbergHoffman.Strict.R415.Recipes.Output.LinkExistence
import Mathlib.Tactic

/-! # Tracking of the output from the geometry of its chain

The physical clock of a block is the running maximum of the
horizontal coordinate along the block, affinely adjusted to the old-slot levels; its tracking
error is the endpoint tolerance plus the drawdown.

`tracking_of_blockClocks`: a chain clocked by the block clocks of `Carrier.lean` tracks the
direction `directionA G` of a geometry `G` within `max (E + d) (V + s (E + d))` as soon as the
block-start vertices have horizontal coordinate within `E < 1/2` of their levels, every block
has drawdown at most `d`, and every vertex lies within `V` of the line of slope `s` through the
origin of the frame (using `adjustedClock_tracking` and `chainClock_tracking`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots Deterministic.Replacement
  Recipes.Primary

/-! ### Interpolated coordinates -/

theorem abs_interpolateSequence_le (f : ℤ → ℝ) {V : ℝ} (hf : ∀ j, |f j| ≤ V) (v : ℝ) :
    |Roads.interpolateSequence f v| ≤ V := by
  unfold Roads.interpolateSequence
  have h0 : 0 ≤ v - ⌊v⌋ := sub_nonneg.mpr (Int.floor_le v)
  have h1 : v - ⌊v⌋ ≤ 1 := by linarith [Int.lt_floor_add_one v]
  exact abs_convex_le h0 h1 (hf _) (hf _)

/-- The frame coordinates of a point of a clocked chain are the interpolated vertex
coordinates, at the parameter shifted by the normalization origin. -/
theorem frame_walkPoint_withClock {μ : PlaneNorm} {f : FlatFace μ} (G : RoadGeometry f)
    (n : ℝ) (A : WalkChain) (c : C(ℝ, ℝ)) (hm : Monotone c) (hb : Tendsto c atBot atBot)
    (ht : Tendsto c atTop atTop) (u : ℝ) (i : Fin 2) :
    G.frame ((1 / n) • walkPoint (A.withClock c hm hb ht) u) i =
      Roads.interpolateSequence (fun j => G.frame ((1 / n) • toPlane (A.vertex j)) i)
        (u + A.origin c hm hb ht) := by
  have hfl : ⌊u + (A.origin c hm hb ht : ℝ)⌋ = ⌊u⌋ + A.origin c hm hb ht :=
    Int.floor_add_intCast u _
  have hθ : u + (A.origin c hm hb ht : ℝ) - ((⌊u⌋ + A.origin c hm hb ht : ℤ) : ℝ) =
      u - ⌊u⌋ := by
    push_cast
    ring
  unfold Roads.interpolateSequence
  rw [hfl, hθ, show ⌊u⌋ + A.origin c hm hb ht + 1 = ⌊u⌋ + 1 + A.origin c hm hb ht by ring]
  change G.frame ((1 / n) • ((1 - (u - ⌊u⌋)) • toPlane (A.vertex (⌊u⌋ + A.origin c hm hb ht)) +
    (u - ⌊u⌋) • toPlane (A.vertex (⌊u⌋ + 1 + A.origin c hm hb ht)))) i = _
  simp only [smul_add, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem frame_directionA {μ : PlaneNorm} {f : FlatFace μ} (G : RoadGeometry f) :
    G.frame (Roads.directionA G) = Pi.single 0 1 + (G.s : ℝ) • Pi.single 1 1 := by
  simp only [Roads.directionA, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-! ### Tracking of block-clocked chains -/

/-- **Tracking of a chain clocked by block clocks.** -/
theorem tracking_of_blockClocks {μ : PlaneNorm} {f : FlatFace μ} (G : RoadGeometry f) {n : ℝ}
    (A : WalkChain) (P : SlotPartition) (x : C(ℝ, ℝ))
    (hx : ∀ v, x v =
      Roads.interpolateSequence (fun j => G.frame ((1 / n) • toPlane (A.vertex j)) 0) v)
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
    {E d V : ℝ} (hE1 : 2 * E < 1) (hd : 0 ≤ d)
    (hE : ∀ k, |x (A.starts k) - P.boundary k| ≤ E)
    (hdraw : ∀ k, ∀ v ∈ Icc (A.starts k) (A.starts (k + 1)),
      pieceMaximum x (A.starts k) v - x v ≤ d)
    (hV : ∀ j, |G.frame ((1 / n) • toPlane (A.vertex j)) 1 -
      (G.s : ℝ) * G.frame ((1 / n) • toPlane (A.vertex j)) 0| ≤ V)
    (u : ℝ) :
    ‖G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u -
        (A.withClock _ hm hb ht).1.2 u • Roads.directionA G)‖ ≤
      max (E + d) (V + (G.s : ℝ) * (E + d)) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hs0 : (0 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos.le
  have hblock : ∀ k, ∀ v ∈ Icc (A.starts k) (A.starts (k + 1)),
      |blockClock x (A.starts k) (A.starts (k + 1)) (P.boundary k) (P.boundary (k + 1)) v -
        x v| ≤ E + d := by
    intro k v hv
    have hab : A.starts k < A.starts (k + 1) := A.starts_strictMono (by omega)
    have hb1 : P.boundary k + 1 ≤ P.boundary (k + 1) :=
      P.boundary_strictMono (show k < k + 1 by omega)
    have hb2 : (P.boundary k : ℝ) + 1 ≤ (P.boundary (k + 1) : ℝ) := by exact_mod_cast hb1
    obtain ⟨h0l, h0u⟩ := abs_le.mp (hE k)
    obtain ⟨h1l, h1u⟩ := abs_le.mp (hE (k + 1))
    have hfwd : x (A.starts k) < x (A.starts (k + 1)) := by linarith
    have hval : blockClock x (A.starts k) (A.starts (k + 1)) (P.boundary k) (P.boundary (k + 1))
        v = adjustedClock x (A.starts k) (A.starts (k + 1)) (P.boundary k)
          (P.boundary (k + 1)) v := by
      simp only [blockClock, hfwd, ↓reduceIte, ContinuousMap.coe_mk]
    rw [hval]
    exact adjustedClock_tracking x hab.le hfwd hd (by rw [abs_sub_comm]; exact hE k)
      (by rw [abs_sub_comm]; exact hE (k + 1)) (hdraw k) hv
  set N := A.origin _ hm hb ht
  have hclock := A.chainClock_tracking P _ hs he x (E + d) hblock (u + N)
  have hX := frame_walkPoint_withClock G n A _ hm hb ht u 0
  have hY := frame_walkPoint_withClock G n A _ hm hb ht u 1
  have hW : (A.withClock _ hm hb ht).1.2 u = A.chainClock P (fun k => blockClock x (A.starts k)
      (A.starts (k + 1)) (P.boundary k) (P.boundary (k + 1))) hs he (u + N) := rfl
  have hint := abs_interpolateSequence_le _ hV (u + N)
  have hlin : Roads.interpolateSequence
      (fun j => G.frame ((1 / n) • toPlane (A.vertex j)) 1 -
        (G.s : ℝ) * G.frame ((1 / n) • toPlane (A.vertex j)) 0) (u + N) =
      Roads.interpolateSequence (fun j => G.frame ((1 / n) • toPlane (A.vertex j)) 1) (u + N) -
        (G.s : ℝ) *
          Roads.interpolateSequence (fun j => G.frame ((1 / n) • toPlane (A.vertex j)) 0)
            (u + N) := by
    unfold Roads.interpolateSequence
    ring
  rw [hlin] at hint
  rw [← hx] at hX hint
  obtain ⟨cl, cu⟩ := abs_le.mp hclock
  obtain ⟨il, iu⟩ := abs_le.mp hint
  have m1 := mul_le_mul_of_nonneg_left cu hs0
  have m2 := mul_le_mul_of_nonneg_left cl hs0
  have hsplit : G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u -
      (A.withClock _ hm hb ht).1.2 u • Roads.directionA G) =
      G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) -
        (A.withClock _ hm hb ht).1.2 u • (Pi.single 0 1 + (G.s : ℝ) • Pi.single 1 1) := by
    rw [map_sub, map_smul G.frame ((A.withClock _ hm hb ht).1.2 u) (Roads.directionA G),
      frame_directionA]
  rw [hsplit]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (by linarith))).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · have e : (G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) -
        (A.withClock _ hm hb ht).1.2 u • (Pi.single 0 1 + (G.s : ℝ) • Pi.single 1 1 :
          Fin 2 → ℝ)) 0 =
        G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) 0 -
          (A.withClock _ hm hb ht).1.2 u := by
      simp
    change |(G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) -
        (A.withClock _ hm hb ht).1.2 u • (Pi.single 0 1 + (G.s : ℝ) • Pi.single 1 1 :
          Fin 2 → ℝ)) 0| ≤ _
    rw [e, hX, hW]
    refine le_max_of_le_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have e : (G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) -
        (A.withClock _ hm hb ht).1.2 u • (Pi.single 0 1 + (G.s : ℝ) • Pi.single 1 1 :
          Fin 2 → ℝ)) 1 =
        G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) 1 -
          (A.withClock _ hm hb ht).1.2 u * (G.s : ℝ) := by
      simp
    change |(G.frame ((1 / n) • walkPoint (A.withClock _ hm hb ht) u) -
        (A.withClock _ hm hb ht).1.2 u • (Pi.single 0 1 + (G.s : ℝ) • Pi.single 1 1 :
          Fin 2 → ℝ)) 1| ≤ _
    rw [e, hY, hW]
    refine le_max_of_le_right (abs_le.mpr ⟨by linarith, by linarith⟩)

/-! ### The output on the world roads -/

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}

/-- The output direction is the `directionA` of the direction's geometry. -/
theorem outputDirection_eq (I : Run P p S) (o : Fin 2) :
    outputDirection I.plan.g o = Roads.directionA (geometry I o) := by
  fin_cases o
  · change Roads.directionA I.plan.g = Roads.directionA (geometry I 0)
    unfold geometry
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · change Roads.directionB I.plan.g = Roads.directionA (geometry I 1)
    unfold geometry
    split_ifs with h
    · exact absurd h (by decide)
    · exact (directionA_swapGeometry _).symm

end AhlbergHoffman.Strict.R415.Recipes.Output
