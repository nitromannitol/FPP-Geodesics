/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.ChainVertical
import Mathlib.Tactic

/-! # Drawdown along walks (helper for U9d)

`WalkDrawdown f d w`: in traversal order, `f` never drops by more than `d` along `w`. It survives
`copy`. It survives `append` when every vertex of the first walk is at most `d` above every vertex
of the second (`WalkDrawdown.append`). It bounds every vertex by the last one plus `d`, and by the
first one minus `d`.

The horizontal position `xpos` of a vertex is the first frame coordinate of its scaled position.
With `r = s/1000`:
* a tracked road has `xpos = clock + s h ± r`, and a tracked wall `j` has
  `xpos = j + s (θ − j s + clock) ± r`; so forward portions of both have drawdown at most `2r`;
* in the link coordinates `(x, y)` of a world started at `i • period`, `xpos = i + x + s y`; so a
  selected link has drawdown at most `s/20 + s²/25` (its drawdown in `x`, and its band in `y`), and
  its vertices lie in its band and strip (`selectedLink_vertex_coords`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Drawdown along a walk -/

/-- The drawdown of `f` along a walk is at most `d`. -/
def WalkDrawdown (f : ℤ × ℤ → ℝ) (d : ℝ) {x y : ℤ × ℤ} (w : grid.Walk x y) : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ w.length → f (w.getVert a) - f (w.getVert b) ≤ d

namespace WalkDrawdown

variable {f : ℤ × ℤ → ℝ} {d : ℝ}

theorem copy_iff {x y x' y' : ℤ × ℤ} (w : grid.Walk x y) (hx : x = x') (hy : y = y') :
    WalkDrawdown f d (w.copy hx hy) ↔ WalkDrawdown f d w := by
  subst hx hy
  rfl

theorem mono {x y : ℤ × ℤ} {w : grid.Walk x y} {d' : ℝ} (h : WalkDrawdown f d w)
    (hd : d ≤ d') : WalkDrawdown f d' w := fun a b hab hb => (h a b hab hb).trans hd

theorem le_finish {x y : ℤ × ℤ} {w : grid.Walk x y} (h : WalkDrawdown f d w) :
    ∀ v ∈ w.support, f v ≤ f y + d := by
  intro v hv
  obtain ⟨a, rfl, ha⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  have h1 := h a w.length ha le_rfl
  rw [SimpleGraph.Walk.getVert_length] at h1
  linarith

theorem start_le {x y : ℤ × ℤ} {w : grid.Walk x y} (h : WalkDrawdown f d w) :
    ∀ v ∈ w.support, f x - d ≤ f v := by
  intro v hv
  obtain ⟨a, rfl, ha⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  have h1 := h 0 a (Nat.zero_le a) ha
  rw [SimpleGraph.Walk.getVert_zero] at h1
  linarith

theorem append {x y z : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk y z}
    (hp : WalkDrawdown f d p) (hq : WalkDrawdown f d q)
    (hpq : ∀ u ∈ p.support, ∀ v ∈ q.support, f u - f v ≤ d) :
    WalkDrawdown f d (p.append q) := by
  intro a b hab hb
  rw [SimpleGraph.Walk.length_append] at hb
  rw [SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.getVert_append]
  by_cases ha : a < p.length
  · by_cases hb' : b < p.length
    · simp only [ha, hb', ↓reduceIte]
      exact hp a b hab hb'.le
    · simp only [ha, hb', ↓reduceIte]
      exact hpq _ (SimpleGraph.Walk.getVert_mem_support _ _) _
        (SimpleGraph.Walk.getVert_mem_support _ _)
  · have hb' : ¬ b < p.length := by omega
    simp only [ha, hb', ↓reduceIte]
    exact hq _ _ (by omega) (by omega)

end WalkDrawdown

theorem slots_forwardPortion_getVert (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) (k : ℕ)
    (hk : k ≤ (j - i).toNat) : (forwardPortion R i j hij).getVert k = R.1.1 (i + k) := by
  rw [forwardPortion, SimpleGraph.Walk.getVert_copy, P1.occurrenceWalk_getVert _ _ _ _ hk]

/-- A forward portion along which `f` drops by at most `d` between ordered occurrences. -/
theorem forwardPortion_drawdown (f : ℤ × ℤ → ℝ) (d : ℝ) (R : ParametrizedWalk) (i j : ℤ)
    (hij : i ≤ j) (hR : ∀ m m' : ℤ, i ≤ m → m ≤ m' → m' ≤ j → f (R.1.1 m) - f (R.1.1 m') ≤ d) :
    WalkDrawdown f d (forwardPortion R i j hij) := by
  intro a b hab hb
  rw [forwardPortion_length] at hb
  rw [slots_forwardPortion_getVert R i j hij a (hab.trans hb),
    slots_forwardPortion_getVert R i j hij b hb]
  have he := Int.toNat_of_nonneg (sub_nonneg.mpr hij)
  exact hR _ _ (by omega) (by omega) (by omega)

/-! ### Horizontal positions -/

/-- The horizontal position of a lattice point: the first frame coordinate of its scaled position. -/
def xpos (I : Run P p S) (o : Fin 2) (v : ℤ × ℤ) : ℝ :=
  (Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • toPlane v) 0

theorem frame0_near (I : Run P p S) (o : Fin 2) (Y : Plane) (c h ρ : ℝ)
    (hY : ‖(Recipes.Primary.geometry I o).frame (Y -
      (c • Roads.directionA (Recipes.Primary.geometry I o) +
        h • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ ρ) :
    |(Recipes.Primary.geometry I o).frame Y 0 - (c + Recipes.Primary.slope I * h)| ≤ ρ := by
  have e := (norm_le_pi_norm ((Recipes.Primary.geometry I o).frame (Y -
    (c • Roads.directionA (Recipes.Primary.geometry I o) +
      h • Roads.directionB (Recipes.Primary.geometry I o)))) 0).trans hY
  rw [Real.norm_eq_abs, map_sub, map_add, map_smul, map_smul, Roads.frame_directionA,
    Roads.frame_directionB, Recipes.Primary.geometry_s_real] at e
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at e
  rw [abs_le] at e ⊢
  constructor <;> linarith [e.1, e.2]

/-- **Road vertices**: a road tracked at height `h` has `xpos = clock + s h ± r`. -/
theorem xpos_road (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk) (h : ℝ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        h • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ Recipes.Primary.slope I / 1000)
    (m : ℤ) :
    |xpos I o (R.1.1 m) - (R.1.2 m + Recipes.Primary.slope I * h)| ≤
      Recipes.Primary.slope I / 1000 := by
  have e := frame0_near I o _ _ _ _ (hR m)
  rw [P1.walkPoint_int] at e
  exact e

/-- **Wall vertices**: a tracked wall `j` has `xpos = j + s (θ − j s + clock) ± r`. -/
theorem xpos_wall (I : Run P p S) (o : Fin 2) (W : ParametrizedWalk) (j : ℤ) (θ : ℝ)
    (hW : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint W u -
      ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        θ • Roads.directionB (Recipes.Primary.geometry I o) +
        W.1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000)
    (m : ℤ) :
    |xpos I o (W.1.1 m) - ((j : ℝ) + Recipes.Primary.slope I *
      (θ - j * Recipes.Primary.slope I + W.1.2 m))| ≤ Recipes.Primary.slope I / 1000 := by
  have hsb := slopedFrame_symm_baseline (Recipes.Primary.geometry I o)
  rw [slopedFrame_symm_vertical, Recipes.Primary.geometry_s_real] at hsb
  have heq : (j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
      θ • Roads.directionB (Recipes.Primary.geometry I o) +
      W.1.2 m • Roads.directionB (Recipes.Primary.geometry I o) =
      (j : ℝ) • Roads.directionA (Recipes.Primary.geometry I o) +
        (θ - j * Recipes.Primary.slope I + W.1.2 m) •
          Roads.directionB (Recipes.Primary.geometry I o) := by
    rw [eq_sub_of_add_eq hsb]
    module
  have e := frame0_near I o ((1 / (I.n : ℝ)) • walkPoint W m) (j : ℝ)
    (θ - j * Recipes.Primary.slope I + W.1.2 m) (Recipes.Primary.slope I / 1000)
    (by rw [← heq]; exact hW m)
  rw [P1.walkPoint_int] at e
  exact e

/-- Forward portions of a tracked road have drawdown at most `2r`. -/
theorem road_drawdown (I : Run P p S) (o : Fin 2) (R : ParametrizedWalk) (h : ℝ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint R u -
      (R.1.2 u • Roads.directionA (Recipes.Primary.geometry I o) +
        h • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤ Recipes.Primary.slope I / 1000)
    (a b : ℤ) (hab : a ≤ b) :
    WalkDrawdown (xpos I o) (2 * (Recipes.Primary.slope I / 1000)) (forwardPortion R a b hab) := by
  refine forwardPortion_drawdown _ _ R a b hab (fun m m' _ hmm' _ => ?_)
  have e := abs_le.mp (xpos_road I o R h hR m)
  have e' := abs_le.mp (xpos_road I o R h hR m')
  have hc : R.1.2 m ≤ R.1.2 m' := R.2.2.1 (by exact_mod_cast hmm')
  linarith [e.1, e.2, e'.1, e'.2]

/-- Forward portions of a tracked wall have drawdown at most `2r`. -/
theorem wall_drawdown (I : Run P p S) (o : Fin 2) (W : ParametrizedWalk) (j : ℤ) (θ : ℝ)
    (hW : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint W u -
      ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
        θ • Roads.directionB (Recipes.Primary.geometry I o) +
        W.1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
      Recipes.Primary.slope I / 1000)
    (a b : ℤ) (hab : a ≤ b) :
    WalkDrawdown (xpos I o) (2 * (Recipes.Primary.slope I / 1000)) (forwardPortion W a b hab) := by
  refine forwardPortion_drawdown _ _ W a b hab (fun m m' _ hmm' _ => ?_)
  have e := abs_le.mp (xpos_wall I o W j θ hW m)
  have e' := abs_le.mp (xpos_wall I o W j θ hW m')
  have hc : W.1.2 m ≤ W.1.2 m' := W.2.2.1 (by exact_mod_cast hmm')
  have hs := Recipes.Primary.slope_nonneg I
  have k := mul_le_mul_of_nonneg_left hc hs
  linarith [e.1, e.2, e'.1, e'.2]

/-- In the link coordinates of a world started at `i • period`, `xpos = i + x + s y`. -/
theorem xpos_coordinates (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) (v : ℤ × ℤ) :
    xpos I o v = (i' : ℝ) +
      (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) (toPlane v)).1 +
      (I.plan.g.s : ℝ) *
        (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o)) (toPlane v)).2 := by
  obtain ⟨h1, h2⟩ := PilotPrimary.coordinates_worldKey I kind o i' (toPlane v)
  rw [h1, h2]
  unfold xpos
  ring

/-! ### Selected links -/

theorem segmentPoint_get (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) {x y : ℤ × ℤ} (q : grid.Walk x y)
    (hseg : Links.segments c.path = Closure.Output.walkSegments q) (k : ℕ) (hk : k < q.length)
    (θ : unitInterval) :
    ∃ k' : Fin (Links.segments c.path).length, (k' : ℕ) = k ∧
      Links.segmentPoint ((Links.segments c.path).get k') θ = finiteWalkPoint q ⟨k, hk⟩ θ := by
  have hlen : k < (Links.segments c.path).length := by
    rw [hseg, Closure.Output.walkSegments, List.length_map, SimpleGraph.Walk.length_darts]
    exact hk
  refine ⟨⟨k, hlen⟩, rfl, ?_⟩
  have key : ∀ (l : List (Plane × Plane)) (hl : l = Closure.Output.walkSegments q)
      (h : k < l.length),
      l.get ⟨k, h⟩ = (toPlane (q.getVert k), toPlane (q.getVert (k + 1))) := by
    intro l hl h
    subst hl
    have hk' : k < q.darts.length := by
      rw [SimpleGraph.Walk.length_darts]
      exact hk
    simp only [List.get_eq_getElem, Closure.Output.walkSegments, List.getElem_map]
    rw [SimpleGraph.Walk.darts_getElem_eq_getVert _ hk']
  rw [key _ hseg hlen]
  rfl

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Band and strip of a selected link's vertices.** -/
theorem selectedLink_vertex_coords (I : Run P p S) (w : WorldKey) (J : ℤ) (row : ℝ) (ω : I.Ω)
    {a b : ℤ} {q : SIPath}
    (hq : Closure.Output.selectedLink hPF hp hMoment hμ I w J row ω = some ((a, b), q)) :
    ∀ v ∈ q.walk.support,
      |(Links.coordinates I w (toPlane v)).2 - row| ≤ (I.plan.g.s : ℝ) / 50 ∧
        Links.columnCoordinate I w J * (1 - (I.plan.g.s : ℝ) ^ 2) - (I.plan.g.s : ℝ) / 20 ≤
          (Links.coordinates I w (toPlane v)).1 ∧
        (Links.coordinates I w (toPlane v)).1 ≤
          (Links.columnCoordinate I w J + 1) * (1 - (I.plan.g.s : ℝ) ^ 2) +
            (I.plan.g.s : ℝ) / 20 := by
  unfold Closure.Output.selectedLink at hq
  obtain ⟨κ, -, hκ⟩ := Option.bind_eq_some_iff.mp hq
  split_ifs at hκ with hel
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hκ)
  obtain ⟨c, -, -, hcr, hseg⟩ := hel.choose_spec
  intro v hv
  obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  rcases lt_or_eq_of_le hk with hk | hk
  · obtain ⟨k', -, hk'⟩ := segmentPoint_get I _ J row ω c hel.choose hseg k hk 0
    rw [PilotPrimary.finiteWalkPoint_zero] at hk'
    rw [← hk']
    exact ⟨c.band k' 0, c.strip k' 0⟩
  · have hend : toPlane (hel.choose.getVert k) =
        walkPoint (Links.wall I w (J + 1) ω) c.rightOccurrence := by
      rw [hk, SimpleGraph.Walk.getVert_length, hcr, P1.walkPoint_int]
    rw [hend]
    exact ⟨c.endpoint_band _ (by simp), c.endpoint_strip _ (by simp)⟩

/-- **A selected link has drawdown at most `s/20 + s²/25`.** -/
theorem selectedLink_drawdown (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' J : ℤ)
    (row : ℝ) (ω : I.Ω) {a b : ℤ} {q : SIPath}
    (hq : Closure.Output.selectedLink hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i' • I.periods o)) J row ω = some ((a, b), q)) :
    WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 20 + (I.plan.g.s : ℝ) ^ 2 / 25) q.walk := by
  have hs : (0 : ℝ) < (I.plan.g.s : ℝ) := by exact_mod_cast I.plan.g.s_pos
  unfold Closure.Output.selectedLink at hq
  obtain ⟨κ, -, hκ⟩ := Option.bind_eq_some_iff.mp hq
  split_ifs at hκ with hel
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hκ)
  obtain ⟨c, -, -, -, hseg⟩ := hel.choose_spec
  -- every position `k ≤ length` is a point of the crossing, `(k, 0)` or `(length - 1, 1)`
  have hpt : ∀ k : ℕ, k ≤ hel.choose.length → 0 < hel.choose.length →
      ∃ (k' : Fin (Links.segments c.path).length) (θ : unitInterval),
        ((k' : ℕ) = k ∧ θ = 0 ∧ k < hel.choose.length ∨
          (k' : ℕ) + 1 = k ∧ θ = 1 ∧ k = hel.choose.length) ∧
        Links.segmentPoint ((Links.segments c.path).get k') θ = toPlane (hel.choose.getVert k) := by
    intro k hk hpos
    rcases lt_or_eq_of_le hk with hk | hk
    · obtain ⟨k', hkv, hk'⟩ := segmentPoint_get I _ J row ω c hel.choose hseg k hk 0
      rw [PilotPrimary.finiteWalkPoint_zero] at hk'
      exact ⟨k', 0, Or.inl ⟨hkv, rfl, hk⟩, hk'⟩
    · obtain ⟨k', hkv, hk'⟩ := segmentPoint_get I _ J row ω c hel.choose hseg
        (hel.choose.length - 1) (by omega) 1
      rw [PilotPrimary.finiteWalkPoint_one] at hk'
      refine ⟨k', 1, Or.inr ⟨by omega, rfl, hk⟩, ?_⟩
      rw [hk']
      simp only
      congr 2
      omega
  intro a' b' hab hb
  change b' ≤ hel.choose.length at hb
  change xpos I o (hel.choose.getVert a') - xpos I o (hel.choose.getVert b') ≤ _
  rcases Nat.eq_zero_or_pos hel.choose.length with h0 | hpos
  · have ha0 : a' = b' := by omega
    subst ha0
    simp only [sub_self]
    positivity
  obtain ⟨k₁, θ₁, h₁, e₁⟩ := hpt a' (hab.trans hb) hpos
  obtain ⟨k₂, θ₂, h₂, e₂⟩ := hpt b' hb hpos
  have hord : (k₁ : ℕ) < k₂ ∨ (k₁ = k₂ ∧ θ₁ ≤ θ₂) := by
    rcases h₁ with ⟨hk₁, rfl, hl₁⟩ | ⟨hk₁, rfl, hl₁⟩ <;>
      rcases h₂ with ⟨hk₂, rfl, hl₂⟩ | ⟨hk₂, rfl, hl₂⟩
    · rcases lt_or_eq_of_le hab with hlt | heq
      · exact Or.inl (by omega)
      · exact Or.inr ⟨Fin.ext (by omega), le_rfl⟩
    · rcases lt_or_eq_of_le (show (k₁ : ℕ) ≤ k₂ by omega) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨Fin.ext heq, zero_le_one⟩
    · omega
    · exact Or.inr ⟨Fin.ext (by omega), le_rfl⟩
  have hdd := c.drawdown k₁ k₂ θ₁ θ₂ hord
  have hb₁ := abs_le.mp (c.band k₁ θ₁)
  have hb₂ := abs_le.mp (c.band k₂ θ₂)
  rw [xpos_coordinates I kind o i' (hel.choose.getVert a'),
    xpos_coordinates I kind o i' (hel.choose.getVert b'), ← e₁, ← e₂]
  have k1 := mul_le_mul_of_nonneg_left (show
    (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o))
      (Links.segmentPoint ((Links.segments c.path).get k₁) θ₁)).2 -
    (Links.coordinates I (Gauges.worldKey kind o (i' • I.periods o))
      (Links.segmentPoint ((Links.segments c.path).get k₂) θ₂)).2 ≤ (I.plan.g.s : ℝ) / 25 by
    linarith [hb₁.2, hb₂.1]) hs.le
  linarith [hdd, k1]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
