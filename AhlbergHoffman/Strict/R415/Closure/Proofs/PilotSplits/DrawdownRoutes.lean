/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits.DrawdownBasics
import Mathlib.Tactic

/-! # Drawdown of the transition chains (helper for U9d)

Concatenating walks of drawdown `d₁` and `d₂` gives drawdown `d₁ + d₂` (`appendSI_drawdown`),
since every vertex of the first walk is at most `d₁` above their common vertex and every vertex of
the second at least `d₂` below it.

That bound is too weak along the 62 links of a transition, so the chain is controlled through
column ranges instead (`tChain_drawdown`). The transition world starts at `i • period`. Set
`T_J = i + (J − i)(1 − s²) + s row_J`, the position of wall `J` at the row of link `J`. Then:
* link `J` lies in `[T_J − s/20 − s²/50, T_J + (1 − s²) + s/20 + s²/50]`, by its strip and band;
* the arm on wall `J + 1` lies in
  `[T_J + (1 − s²) − ρ − s²/50 − 2sρ, T_{J+1} + ρ + s²/50 + 2sρ]`, by the wall tracking in link
  coordinates (`ρ = (1+s) s/1000`) and the bands of the two links it joins;
* rows step by at least `s/2`.
So every vertex is at most `s/10` above every later vertex.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Concatenations -/

theorem appendSI_mem {p q r : SIPath} (h : Recipes.Output.appendSI p q = some r) {v : ℤ × ℤ}
    (hv : v ∈ r.walk.support) : v ∈ p.walk.support ∨ v ∈ q.walk.support := by
  unfold Recipes.Output.appendSI at h
  split_ifs at h with he
  obtain rfl := Option.some.inj h
  dsimp only at hv
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · exact Or.inl hv
  · exact Or.inr (mem_support_of_copy hv)

/-- Drawdown of a concatenation, with the cross pairs given. -/
theorem appendSI_drawdown_of {f : ℤ × ℤ → ℝ} {d : ℝ} {p q r : SIPath}
    (h : Recipes.Output.appendSI p q = some r) (hp : WalkDrawdown f d p.walk)
    (hq : WalkDrawdown f d q.walk)
    (hpq : ∀ u ∈ p.walk.support, ∀ v ∈ q.walk.support, f u - f v ≤ d) :
    WalkDrawdown f d r.walk := by
  unfold Recipes.Output.appendSI at h
  split_ifs at h with he
  obtain rfl := Option.some.inj h
  exact WalkDrawdown.append hp ((WalkDrawdown.copy_iff _ _ _).mpr hq)
    (fun u hu v hv => hpq u hu v (mem_support_of_copy hv))

/-- **Drawdown of a concatenation**: `d₁ + d₂` through the common vertex. -/
theorem appendSI_drawdown {f : ℤ × ℤ → ℝ} {d₁ d₂ d : ℝ} {p q r : SIPath}
    (h : Recipes.Output.appendSI p q = some r) (hp : WalkDrawdown f d₁ p.walk)
    (hq : WalkDrawdown f d₂ q.walk) (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d) (h₁₂ : d₁ + d₂ ≤ d) :
    WalkDrawdown f d r.walk := by
  have he : p.finish = q.start := by
    unfold Recipes.Output.appendSI at h
    split_ifs at h with he
    exact he
  refine appendSI_drawdown_of h (hp.mono h₁) (hq.mono h₂) (fun u hu v hv => ?_)
  have hu' := hp.le_finish u hu
  have hv' := hq.start_le v hv
  rw [he] at hu'
  linarith

/-! ### The chain of transition links -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Drawdown of the chain of links from column ranges.** Link `k + 1 + m` lies in
`[bot m, top m]`, the arm before link `k + 2 + m` lies in `[armbot m, armtop m]`, all pieces have
drawdown at most `dd`, and the ranges are ordered up to `dd`. -/
theorem tChain_drawdown (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ) (ω : I.Ω)
    (dd : ℝ) (top bot armbot armtop : ℕ → ℝ)
    (hL : ∀ m : ℕ, m ≤ 61 → ∀ (ab : ℤ × ℤ) (q : SIPath),
      Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + m) (row (k + 1 + m)) ω =
          some (ab, q) →
        WalkDrawdown (xpos I o) dd q.walk ∧
          ∀ v ∈ q.walk.support, bot m ≤ xpos I o v ∧ xpos I o v ≤ top m)
    (hAD : ∀ (J x y : ℤ) (hxy : x ≤ y),
      WalkDrawdown (xpos I o) dd (forwardPortion (transitionWall I o side i J ω) x y hxy))
    (hA : ∀ m : ℕ, m + 1 ≤ 61 → ∀ (ab₁ ab₂ : ℤ × ℤ) (q₁ q₂ : SIPath),
      Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + m) (row (k + 1 + m)) ω =
          some (ab₁, q₁) →
      Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + ((m + 1 : ℕ) : ℤ))
          (row (k + 1 + ((m + 1 : ℕ) : ℤ))) ω = some (ab₂, q₂) →
      ∀ u : ℤ, ab₁.2 ≤ u → u ≤ ab₂.1 →
        armbot m ≤ xpos I o
            ((transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1 u) ∧
          xpos I o ((transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1 u) ≤
            armtop m)
    (h1 : ∀ m, top m - armbot m ≤ dd) (h2 : ∀ m, top m - bot (m + 1) ≤ dd)
    (h3 : ∀ m, armtop m - bot (m + 1) ≤ dd) (h4 : ∀ m, top m ≤ top (m + 1))
    (h5 : ∀ m, armtop m ≤ top (m + 1)) :
    ∀ m : ℕ, m ≤ 61 → ∀ (x y : ℤ × ℤ) (path : SIPath),
      Closure.Output.tChain hPF hp hMoment hμ I o side i k row ω m = some (x, y, path) →
        (∃ q, Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1) (row (k + 1)) ω =
            some (x, q)) ∧
          (∃ q, Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + m)
            (row (k + 1 + m)) ω = some (y, q)) ∧
          WalkDrawdown (xpos I o) dd path.walk ∧ ∀ v ∈ path.walk.support, xpos I o v ≤ top m := by
  intro m
  induction m with
  | zero =>
    intro _ x y path h
    simp only [Closure.Output.tChain, Option.map_eq_some_iff] at h
    obtain ⟨⟨ab, q⟩, hl, hxyp⟩ := h
    simp only [Prod.mk.injEq] at hxyp
    obtain ⟨rfl, rfl, rfl⟩ := hxyp
    have hl0 : Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + ((0 : ℕ) : ℤ))
        (row (k + 1 + ((0 : ℕ) : ℤ))) ω = some (ab, q) := by
      rw [Nat.cast_zero, add_zero]
      exact hl
    obtain ⟨hD, hR⟩ := hL 0 (by omega) _ _ hl0
    exact ⟨⟨q, hl⟩, ⟨q, hl0⟩, hD, fun v hv => (hR v hv).2⟩
  | succ m ih =>
    intro hm x y path h
    simp only [Closure.Output.tChain] at h
    obtain ⟨⟨x', ⟨ya, yb⟩, cp⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨la, lb⟩, lq⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arm, hcarm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨path', hpath', hxyp⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hxyp
    obtain ⟨rfl, rfl, rfl⟩ := hxyp
    obtain ⟨⟨q₁, hq₁⟩, ⟨qm, hqm⟩, hcD, hcT⟩ := ih (by omega) _ _ _ hc
    refine ⟨⟨q₁, hq₁⟩, ⟨lq, hl⟩, ?_⟩
    unfold Recipes.Output.forwardSI at hcarm
    split_ifs at hcarm with hyl
    obtain rfl := Option.some.inj hcarm
    have hAx := hA m (by omega) _ _ _ _ hqm hl
    obtain ⟨hlD, hlR⟩ := hL (m + 1) hm _ _ hl
    have harmR : ∀ v ∈ (forwardPortion (transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω)
        yb la hyl).support, armbot m ≤ xpos I o v ∧ xpos I o v ≤ armtop m := by
      intro v hv
      obtain ⟨u, hu1, hu2, rfl⟩ := mem_forwardPortion_support hv
      exact hAx u hu1 hu2
    simp only [Recipes.Output.chainSI] at hpath'
    obtain ⟨pa, hpa, hpath'⟩ := Option.bind_eq_some_iff.mp hpath'
    obtain ⟨pb, hpb, hpb'⟩ := Option.bind_eq_some_iff.mp hpath'
    obtain rfl := Option.some.inj hpb'
    have hpaD : WalkDrawdown (xpos I o) dd pa.walk :=
      appendSI_drawdown_of hpa hcD (hAD (k + 1 + ((m + 1 : ℕ) : ℤ)) yb la hyl) (fun u hu v hv => by
        have := hcT u hu
        have := (harmR v hv).1
        have := h1 m
        linarith)
    have hpaT : ∀ v ∈ pa.walk.support, xpos I o v ≤ top m ∨ xpos I o v ≤ armtop m := by
      intro v hv
      rcases appendSI_mem hpa hv with hv | hv
      · exact Or.inl (hcT v hv)
      · exact Or.inr (harmR v hv).2
    refine ⟨appendSI_drawdown_of hpb hpaD hlD (fun u hu v hv => ?_), fun v hv => ?_⟩
    · have hv' := (hlR v hv).1
      rcases hpaT u hu with hu' | hu'
      · have := h2 m
        linarith
      · have := h3 m
        linarith
    · rcases appendSI_mem hpb hv with hv | hv
      · rcases hpaT v hv with hv' | hv'
        · exact hv'.trans (h4 m)
        · exact hv'.trans (h5 m)
      · exact (hlR v hv).2

/-- The numbers of the column ranges. -/
theorem column_numbers {s : ℝ} (hs : 0 < s) (hs1 : s < 1 / 4) :
    s ^ 2 / 50 + s ^ 2 / 50 + (1 + s) * (s / 1000) + 2 * s * ((1 + s) * (s / 1000)) ≤ s / 20 ∧
      (1 + s) * (s / 1000) + s ^ 2 / 50 + 2 * s * ((1 + s) * (s / 1000)) ≤
        (1 - s ^ 2) + s / 20 + s ^ 2 / 50 ∧
      s ^ 2 / 25 ≤ s * (s / 2) ∧ 0 ≤ 1 - s ^ 2 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The chain of a transition world has drawdown at most `s/10`** on the tracking event of the
world's walls. -/
theorem tChain_drawdown_world (I : Run P p S) (o side : Fin 2) (i k : ℤ) (ω : I.Ω)
    (hph : Recipes.Primary.PhaseExact I o)
    (hTW : ∀ (J : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω) u -
        ((J : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((J : ℝ) * Recipes.Primary.slope I +
            ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey
              (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
              (i • I.periods o)) J) ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Links.wall I (Gauges.worldKey
            (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o
            (i • I.periods o)) J ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000)
    (x y : ℤ × ℤ) (path : SIPath)
    (h : Closure.Output.tChain hPF hp hMoment hμ I o side i k
      (Closure.Improvement.transitionRow I side i) ω 61 = some (x, y, path)) :
    (∃ q, Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1)
        (Closure.Improvement.transitionRow I side i (k + 1)) ω = some (x, q)) ∧
      (∃ q, Closure.Output.tLink hPF hp hMoment hμ I o side i (k + 1 + ((61 : ℕ) : ℤ))
        (Closure.Improvement.transitionRow I side i (k + 1 + ((61 : ℕ) : ℤ))) ω = some (y, q)) ∧
      WalkDrawdown (xpos I o) ((I.plan.g.s : ℝ) / 10) path.walk := by
  have hs := PilotPrimary.slope_pos I
  have hs1 := PilotPrimary.slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  obtain ⟨hn1, hn2, hn3, hn4⟩ := column_numbers hs hs1
  have hss : (I.plan.g.s : ℝ) ^ 2 ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  have hcolK : ∀ J : ℤ, Links.columnCoordinate I (transitionKey I o side i) J = (J : ℝ) - i :=
    fun J => Links.columnCoordinate_transitionWorld I o side i J
  have hXK : ∀ v : ℤ × ℤ, xpos I o v = (i : ℝ) +
      (Links.coordinates I (transitionKey I o side i) (toPlane v)).1 +
      (I.plan.g.s : ℝ) * (Links.coordinates I (transitionKey I o side i) (toPlane v)).2 :=
    fun v => xpos_coordinates I (if side = 0 then WorldKind.incoming else WorldKind.outgoing) o i v
  have hstep : ∀ m : ℕ, (I.plan.g.s : ℝ) / 2 ≤
      Closure.Improvement.transitionRow I side i (k + 1 + ((m + 1 : ℕ) : ℤ)) -
        Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ)) := by
    intro m
    have := PilotPrimary.transitionRow_step I side i (k + 1 + (m : ℤ))
    rwa [show k + 1 + (m : ℤ) + 1 = k + 1 + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hcast : ∀ m : ℕ, (((k + 1 + ((m + 1 : ℕ) : ℤ) : ℤ)) : ℝ) =
      ((k + 1 + (m : ℤ) : ℤ) : ℝ) + 1 := fun m => by push_cast; ring
  refine (tChain_drawdown hPF hp hMoment hμ I o side i k
    (Closure.Improvement.transitionRow I side i) ω ((I.plan.g.s : ℝ) / 10)
    (fun m => (i : ℝ) + (((k + 1 + (m : ℤ) : ℤ) : ℝ) - i) * (1 - (I.plan.g.s : ℝ) ^ 2) +
      (I.plan.g.s : ℝ) * Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ)) +
      (1 - (I.plan.g.s : ℝ) ^ 2) + (I.plan.g.s : ℝ) / 20 + (I.plan.g.s : ℝ) ^ 2 / 50)
    (fun m => (i : ℝ) + (((k + 1 + (m : ℤ) : ℤ) : ℝ) - i) * (1 - (I.plan.g.s : ℝ) ^ 2) +
      (I.plan.g.s : ℝ) * Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ)) -
      (I.plan.g.s : ℝ) / 20 - (I.plan.g.s : ℝ) ^ 2 / 50)
    (fun m => (i : ℝ) + (((k + 1 + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) - i) * (1 - (I.plan.g.s : ℝ) ^ 2) +
      (I.plan.g.s : ℝ) * Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ)) -
      (1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000) - (I.plan.g.s : ℝ) ^ 2 / 50 -
      2 * (I.plan.g.s : ℝ) * ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000)))
    (fun m => (i : ℝ) + (((k + 1 + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) - i) * (1 - (I.plan.g.s : ℝ) ^ 2) +
      (I.plan.g.s : ℝ) * Closure.Improvement.transitionRow I side i (k + 1 + ((m + 1 : ℕ) : ℤ)) +
      (1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000) + (I.plan.g.s : ℝ) ^ 2 / 50 +
      2 * (I.plan.g.s : ℝ) * ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 61 le_rfl x y path h).imp id (fun h' => ⟨h'.1, h'.2.1⟩)
  · -- links
    intro m _ ab q hq
    obtain ⟨a, b⟩ := ab
    refine ⟨(selectedLink_drawdown hPF hp hMoment hμ I _ o i _ _ ω hq).mono (by linarith),
      fun v hv => ?_⟩
    obtain ⟨hband, hst1, hst2⟩ := selectedLink_vertex_coords hPF hp hMoment hμ I _ _ _ ω hq v hv
    rw [hcolK] at hst1 hst2
    rw [hXK v]
    have hb := abs_le.mp hband
    have k1 := mul_le_mul_of_nonneg_left hb.1 hs.le
    have k2 := mul_le_mul_of_nonneg_left hb.2 hs.le
    constructor <;> linarith
  · -- arms: drawdown
    intro J x y hxy
    have h2r : 2 * (Recipes.Primary.slope I / 1000) ≤ (I.plan.g.s : ℝ) / 10 := by
      rw [hsl]
      linarith
    exact (wall_drawdown I o (transitionWall I o side i J ω) J _ (hTW J) x y hxy).mono h2r
  · -- arms: ranges
    intro m _ ab₁ ab₂ q₁ q₂ hq₁ hq₂ u hu1 hu2
    obtain ⟨a₁, b₁⟩ := ab₁
    obtain ⟨a₂, b₂⟩ := ab₂
    have hJ : k + 1 + (m : ℤ) + 1 = k + 1 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have he₁ := (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hq₁).2
    rw [hJ] at he₁
    have he₂ := (selectedLink_ends hPF hp hMoment hμ I _ _ _ ω hq₂).1
    have hc₁ := abs_le.mp (selectedLink_vertex_coords hPF hp hMoment hμ I _ _ _ ω hq₁ _ he₁).1
    have hc₂ := abs_le.mp (selectedLink_vertex_coords hPF hp hMoment hμ I _ _ _ ω hq₂ _ he₂).1
    have hCT : Recipes.Output.CoordinateTracking I (transitionKey I o side i)
        (k + 1 + ((m + 1 : ℕ) : ℤ)) ω
        ((((k + 1 + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) - i) * (1 - (I.plan.g.s : ℝ) ^ 2))
        ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000)) :=
      PilotPrimary.coordinateTracking_of_tracking I _ o i hph ω _ (hTW _)
    have tu := hCT u
    have tb := hCT b₁
    have ta := hCT a₂
    rw [P1.walkPoint_int] at tu tb ta
    have cl1 : (Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.2 b₁ ≤
        (Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.2 u :=
      (Links.wall I (transitionKey I o side i) _ ω).2.2.1 (by exact_mod_cast hu1)
    have cl2 : (Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.2 u ≤
        (Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.2 a₂ :=
      (Links.wall I (transitionKey I o side i) _ ω).2.2.1 (by exact_mod_cast hu2)
    have tu1 := abs_le.mp tu.1
    have tu2 := abs_le.mp tu.2
    have tb2 := abs_le.mp tb.2
    have ta2 := abs_le.mp ta.2
    have lo : Closure.Improvement.transitionRow I side i (k + 1 + (m : ℤ)) -
        (I.plan.g.s : ℝ) / 50 - 2 * ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000)) ≤
        (Links.coordinates I (transitionKey I o side i)
          (toPlane ((Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1
            u))).2 := by
      linarith [tu2.1, tb2.2, hc₁.1]
    have hi : (Links.coordinates I (transitionKey I o side i)
          (toPlane ((Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1
            u))).2 ≤
        Closure.Improvement.transitionRow I side i (k + 1 + ((m + 1 : ℕ) : ℤ)) +
          (I.plan.g.s : ℝ) / 50 + 2 * ((1 + (I.plan.g.s : ℝ)) * ((I.plan.g.s : ℝ) / 1000)) := by
      linarith [tu2.2, ta2.1, hc₂.2]
    have k1 := mul_le_mul_of_nonneg_left lo hs.le
    have k2 := mul_le_mul_of_nonneg_left hi hs.le
    change _ ≤ xpos I o
        ((Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1 u) ∧
      xpos I o ((Links.wall I (transitionKey I o side i) (k + 1 + ((m + 1 : ℕ) : ℤ)) ω).1.1 u) ≤ _
    rw [hXK]
    constructor <;> linarith [tu1.1, tu1.2]
  · intro m
    rw [hcast m]
    linarith
  · intro m
    rw [hcast m]
    have k := mul_le_mul_of_nonneg_left (hstep m) hs.le
    linarith
  · intro m
    linarith
  · intro m
    rw [hcast m]
    have k := mul_le_mul_of_nonneg_left (hstep m) hs.le
    have k' : 0 ≤ (I.plan.g.s : ℝ) * ((I.plan.g.s : ℝ) / 2) := by positivity
    linarith
  · intro m
    linarith

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSplits
