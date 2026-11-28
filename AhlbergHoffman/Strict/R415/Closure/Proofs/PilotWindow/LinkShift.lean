/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.WindowData
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.LinkData
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GraphShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessTransport
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.LocalSelection
import Mathlib.Tactic

/-! # Links under window shifts of their walls

Two walls agreeing on the clock window `[−3, 3]` up to index shifts `d₀, d₁`, with equal height
offsets, have their centers at clock `row − θ ∈ [−2, 2]` moved by `d₀, d₁`. Every crossing of the
class has its occurrences at clocks within `s/25 < 1` of the centers, hence inside the window, so
moving the occurrences by `d₀, d₁` and keeping the path is a crossing of the shifted class with the
same cost (`LinkShift.map`, `LinkShift.cost_map`): raw costs, walk points and interpolated gauges
move with the shift (`WindowShift.rawOccurrenceCost_eq`, `walkPoint_eq_of_windowShift`,
`interpolatedGauge_shift`), and the gauges are read at marks in `[−2, 3]`. The symmetric shift gives
the converse, so the infima agree (`LinkShift.infOf_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
  (WindowShift CrossingOf costOf infOf copyWalk walkCost_copy segments_copy)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Window shifts -/

theorem windowShift_symm {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) : WindowShift R' R A B (-d) := by
  have hfl : ⌊cutParameter R' A⌋ = ⌊cutParameter R A⌋ + d := by
    rw [hw.left, Int.floor_add_intCast]
  have hce : ⌈P1.lastParameter R' B⌉ = ⌈P1.lastParameter R B⌉ + d := by
    rw [hw.right, Int.ceil_add_intCast]
  refine ⟨by rw [hw.left]; push_cast; ring, by rw [hw.right]; push_cast; ring, fun k hk1 hk2 => ?_,
    fun u hu1 hu2 => ?_⟩
  · have e := hw.pos (k - d) (by omega) (by omega)
    rw [show k - d + d = k by ring] at e
    rw [show k + -d = k - d by ring, e]
  · rw [hw.left] at hu1
    rw [hw.right] at hu2
    have e := hw.clock (u - d) (by linarith) (by linarith)
    rw [sub_add_cancel] at e
    push_cast
    rw [← sub_eq_add_neg, e]

theorem lt_lastParameter_of_clock_lt (R : ParametrizedWalk) {t u : ℝ} (h : R.1.2 u < t) :
    u < P1.lastParameter R t := by
  by_contra hc
  have := P1.clock_monotone R (not_lt.mp hc)
  rw [P1.clock_lastParameter] at this
  linarith

theorem cutParameter_lt_of_lt_clock (R : ParametrizedWalk) {t u : ℝ} (h : t < R.1.2 u) :
    cutParameter R t < u := by
  by_contra hc
  have := P1.clock_monotone R (not_lt.mp hc)
  rw [P1.clock_cutParameter] at this
  linarith

/-- An occurrence whose clock is inside `(−3, 3)` lies in the shift range of the window `[−3, 3]`. -/
theorem range_of_clock (R : ParametrizedWalk) {u : ℝ} (h1 : -3 < R.1.2 u) (h2 : R.1.2 u < 3) :
    ⌊cutParameter R (-3)⌋ ≤ ⌊u⌋ ∧ ⌊u⌋ + 1 ≤ ⌈P1.lastParameter R 3⌉ ∧
      cutParameter R (-3) ≤ u ∧ u ≤ P1.lastParameter R 3 ∧
      (⌊cutParameter R (-3)⌋ : ℝ) ≤ u ∧ u ≤ ⌈P1.lastParameter R 3⌉ := by
  have hc := (cutParameter_lt_of_lt_clock R h1).le
  have hl := lt_lastParameter_of_clock_lt R h2
  have hf : ⌊cutParameter R (-3)⌋ ≤ ⌊u⌋ := Int.floor_mono hc
  have hu : (⌊u⌋ : ℝ) < ⌈P1.lastParameter R 3⌉ :=
    ((Int.floor_le u).trans_lt hl).trans_le (Int.le_ceil _)
  have hu' : ⌊u⌋ < ⌈P1.lastParameter R 3⌉ := by exact_mod_cast hu
  exact ⟨hf, by omega, hc, hl.le, (Int.floor_le _).trans hc, hl.le.trans (Int.le_ceil _)⟩

theorem segments_get_copy {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y) (hx : x = x')
    (hy : y = y') (i : Fin (Links.segments (copyWalk p hx hy)).length) :
    ∃ i₀ : Fin (Links.segments p).length, i₀.val = i.val ∧
      (Links.segments (copyWalk p hx hy)).get i = (Links.segments p).get i₀ := by
  subst hx hy
  exact ⟨i, rfl, rfl⟩

/-! ### Shifted crossings -/

/-- Two pairs of walls agreeing on the clock window `[−3, 3]` up to `d₀, d₁`, with centers moved by
the shifts and center clocks in `[−2, 2]`. -/
structure LinkShift (W₀ W₁ W₀' W₁' : ParametrizedWalk) (c₀ c₁ c₀' c₁' : ℝ) (d₀ d₁ : ℤ) : Prop where
  shift₀ : WindowShift W₀ W₀' (-3) 3 d₀
  shift₁ : WindowShift W₁ W₁' (-3) 3 d₁
  center₀ : c₀' = c₀ + d₀
  center₁ : c₁' = c₁ + d₁
  clock₀ : |W₀.1.2 c₀| ≤ 2
  clock₁ : |W₁.1.2 c₁| ≤ 2

namespace LinkShift

variable {W₀ W₁ W₀' W₁' : ParametrizedWalk} {c₀ c₁ c₀' c₁' : ℝ} {d₀ d₁ : ℤ}

/-- A clock within `1/2` of a center clock is inside the window. -/
theorem near₀ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) {u : ℝ}
    (hu : |W₀.1.2 u - W₀.1.2 c₀| ≤ 1 / 2) : -3 < W₀.1.2 u ∧ W₀.1.2 u < 3 := by
  have h1 := abs_le.mp hs.clock₀
  have h2 := abs_le.mp hu
  constructor <;> linarith

theorem near₁ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) {u : ℝ}
    (hu : |W₁.1.2 u - W₁.1.2 c₁| ≤ 1 / 2) : -3 < W₁.1.2 u ∧ W₁.1.2 u < 3 := by
  have h1 := abs_le.mp hs.clock₁
  have h2 := abs_le.mp hu
  constructor <;> linarith

theorem clock_shift₀ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) {u : ℝ}
    (hu : -3 < W₀.1.2 u ∧ W₀.1.2 u < 3) : W₀'.1.2 (u + d₀) = W₀.1.2 u := by
  obtain ⟨-, -, h1, h2, -, -⟩ := range_of_clock W₀ hu.1 hu.2
  exact hs.shift₀.clock u h1 h2

theorem clock_shift₁ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) {u : ℝ}
    (hu : -3 < W₁.1.2 u ∧ W₁.1.2 u < 3) : W₁'.1.2 (u + d₁) = W₁.1.2 u := by
  obtain ⟨-, -, h1, h2, -, -⟩ := range_of_clock W₁ hu.1 hu.2
  exact hs.shift₁.clock u h1 h2

theorem center_in₀ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) :
    -3 < W₀.1.2 c₀ ∧ W₀.1.2 c₀ < 3 :=
  hs.near₀ (by rw [sub_self, abs_zero]; norm_num)

theorem center_in₁ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) :
    -3 < W₁.1.2 c₁ ∧ W₁.1.2 c₁ < 3 :=
  hs.near₁ (by rw [sub_self, abs_zero]; norm_num)

theorem symm (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) :
    LinkShift W₀' W₁' W₀ W₁ c₀' c₁' c₀ c₁ (-d₀) (-d₁) where
  shift₀ := windowShift_symm hs.shift₀
  shift₁ := windowShift_symm hs.shift₁
  center₀ := by rw [hs.center₀]; push_cast; ring
  center₁ := by rw [hs.center₁]; push_cast; ring
  clock₀ := by rw [hs.center₀, hs.clock_shift₀ hs.center_in₀]; exact hs.clock₀
  clock₁ := by rw [hs.center₁, hs.clock_shift₁ hs.center_in₁]; exact hs.clock₁

variable {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ}

theorem window_left (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    -3 < W₀.1.2 c.leftOccurrence ∧ W₀.1.2 c.leftOccurrence < 3 := by
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr I.plan.g.s_lt
    simpa using h
  have hs0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  exact hs.near₀ (c.left_window.trans (by linarith))

theorem window_right (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    -3 < W₁.1.2 c.rightOccurrence ∧ W₁.1.2 c.rightOccurrence < 3 := by
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr I.plan.g.s_lt
    simpa using h
  have hs0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  exact hs.near₁ (c.right_window.trans (by linarith))

theorem walkPoint_left (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    walkPoint W₀' (c.leftOccurrence + d₀) = walkPoint W₀ c.leftOccurrence := by
  obtain ⟨h1, h2, -⟩ := range_of_clock W₀ (hs.window_left c).1 (hs.window_left c).2
  exact PilotAccess.walkPoint_eq_of_windowShift hs.shift₀ h1 h2

theorem walkPoint_right (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    walkPoint W₁' (c.rightOccurrence + d₁) = walkPoint W₁ c.rightOccurrence := by
  obtain ⟨h1, h2, -⟩ := range_of_clock W₁ (hs.window_right c).1 (hs.window_right c).2
  exact PilotAccess.walkPoint_eq_of_windowShift hs.shift₁ h1 h2

theorem graph_left (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    Roads.walkPointGraph W₀ c.leftOccurrence = Roads.walkPointGraph W₀' (c.leftOccurrence + d₀) :=
  (Subtype.ext (hs.walkPoint_left c)).symm

theorem graph_right (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    Roads.walkPointGraph W₁ c.rightOccurrence = Roads.walkPointGraph W₁' (c.rightOccurrence + d₁) :=
  (Subtype.ext (hs.walkPoint_right c)).symm

/-- **The shifted crossing**: occurrences moved by `d₀, d₁`, the same path. -/
def map (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) : CrossingOf I w j row W₀' W₁' c₀' c₁' where
  leftOccurrence := c.leftOccurrence + d₀
  rightOccurrence := c.rightOccurrence + d₁
  left_window := by
    rw [hs.clock_shift₀ (hs.window_left c), hs.center₀, hs.clock_shift₀ hs.center_in₀]
    exact c.left_window
  right_window := by
    rw [hs.clock_shift₁ (hs.window_right c), hs.center₁, hs.clock_shift₁ hs.center_in₁]
    exact c.right_window
  path := copyWalk c.path (hs.graph_left c) (hs.graph_right c)
  endpoint_band := by
    intro x hx
    rw [hs.walkPoint_left c, hs.walkPoint_right c] at hx
    exact c.endpoint_band x hx
  endpoint_strip := by
    intro x hx
    rw [hs.walkPoint_left c, hs.walkPoint_right c] at hx
    exact c.endpoint_strip x hx
  endpoint_drawdown := by
    rw [hs.walkPoint_left c, hs.walkPoint_right c]
    exact c.endpoint_drawdown
  band := by
    intro i θ
    obtain ⟨i₀, -, hi⟩ := segments_get_copy c.path (hs.graph_left c) (hs.graph_right c) i
    rw [hi]
    exact c.band i₀ θ
  strip := by
    intro i θ
    obtain ⟨i₀, -, hi⟩ := segments_get_copy c.path (hs.graph_left c) (hs.graph_right c) i
    rw [hi]
    exact c.strip i₀ θ
  drawdown := by
    intro i k θ φ hik
    obtain ⟨i₀, hi₀, hi⟩ := segments_get_copy c.path (hs.graph_left c) (hs.graph_right c) i
    obtain ⟨k₀, hk₀, hk⟩ := segments_get_copy c.path (hs.graph_left c) (hs.graph_right c) k
    rw [hi, hk]
    have hik₀ : i₀.val < k₀.val ∨ (i₀ = k₀ ∧ θ ≤ φ) := by
      rcases hik with h | ⟨h, hθ⟩
      · left; omega
      · right
        refine ⟨Fin.ext ?_, hθ⟩
        rw [hi₀, hk₀, h]
    exact c.drawdown i₀ k₀ θ φ hik₀

theorem map_left (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    (hs.map c).leftOccurrence = c.leftOccurrence + d₀ := rfl

theorem map_right (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    (hs.map c).rightOccurrence = c.rightOccurrence + d₁ := rfl

theorem segments_map (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁)
    (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    Links.segments (hs.map c).path = Links.segments c.path :=
  segments_copy c.path _ _

/-- The interpolated gauge at a center moves with the shift. -/
theorem gauge₀ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (h : Plane →L[ℝ] ℝ)
    (env : Config) {g g' : ℤ → ℝ} (hg : ∀ k ∈ Icc (-4 : ℤ) 4, g' k = g k) :
    P2.interpolatedGauge h env W₀' g' c₀' = P2.interpolatedGauge h env W₀ g c₀ := by
  have hc := abs_le.mp hs.clock₀
  have hf0 : (-2 : ℤ) ≤ ⌊W₀.1.2 c₀⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hf1 : ⌊W₀.1.2 c₀⌋ ≤ 2 := Int.floor_le_iff.mpr (by push_cast; linarith)
  rw [hs.center₀]
  exact PilotAccess.interpolatedGauge_shift h hs.shift₀ (fun _ _ _ => rfl)
    (by exact_mod_cast (by omega : (-3 : ℤ) ≤ ⌊W₀.1.2 c₀⌋))
    (by exact_mod_cast (by omega : ⌊W₀.1.2 c₀⌋ + 1 ≤ 3))
    (hg _ ⟨by omega, by omega⟩) (hg _ ⟨by omega, by omega⟩)

theorem gauge₁ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (h : Plane →L[ℝ] ℝ)
    (env : Config) {g g' : ℤ → ℝ} (hg : ∀ k ∈ Icc (-4 : ℤ) 4, g' k = g k) :
    P2.interpolatedGauge h env W₁' g' c₁' = P2.interpolatedGauge h env W₁ g c₁ := by
  have hc := abs_le.mp hs.clock₁
  have hf0 : (-2 : ℤ) ≤ ⌊W₁.1.2 c₁⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hf1 : ⌊W₁.1.2 c₁⌋ ≤ 2 := Int.floor_le_iff.mpr (by push_cast; linarith)
  rw [hs.center₁]
  exact PilotAccess.interpolatedGauge_shift h hs.shift₁ (fun _ _ _ => rfl)
    (by exact_mod_cast (by omega : (-3 : ℤ) ≤ ⌊W₁.1.2 c₁⌋))
    (by exact_mod_cast (by omega : ⌊W₁.1.2 c₁⌋ + 1 ≤ 3))
    (hg _ ⟨by omega, by omega⟩) (hg _ ⟨by omega, by omega⟩)

/-- A raw cost of the left wall between two occurrences of the window moves with the shift. -/
theorem raw₀ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (h : Plane →L[ℝ] ℝ)
    (env : Config) {u v : ℝ} (hu : -3 < W₀.1.2 u ∧ W₀.1.2 u < 3)
    (hv : -3 < W₀.1.2 v ∧ W₀.1.2 v < 3) :
    P2.rawOccurrenceCost h env W₀' (u + d₀) (v + d₀) = P2.rawOccurrenceCost h env W₀ u v := by
  obtain ⟨-, -, -, -, hu1, hu2⟩ := range_of_clock W₀ hu.1 hu.2
  obtain ⟨-, -, -, -, hv1, hv2⟩ := range_of_clock W₀ hv.1 hv.2
  exact hs.shift₀.rawOccurrenceCost_eq h env hu1 hu2 hv1 hv2

theorem raw₁ (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (h : Plane →L[ℝ] ℝ)
    (env : Config) {u v : ℝ} (hu : -3 < W₁.1.2 u ∧ W₁.1.2 u < 3)
    (hv : -3 < W₁.1.2 v ∧ W₁.1.2 v < 3) :
    P2.rawOccurrenceCost h env W₁' (u + d₁) (v + d₁) = P2.rawOccurrenceCost h env W₁ u v := by
  obtain ⟨-, -, -, -, hu1, hu2⟩ := range_of_clock W₁ hu.1 hu.2
  obtain ⟨-, -, -, -, hv1, hv2⟩ := range_of_clock W₁ hv.1 hv.2
  exact hs.shift₁.rawOccurrenceCost_eq h env hu1 hu2 hv1 hv2

/-- **The shifted crossing has the same cost.** -/
theorem cost_map (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (env : Config)
    {g₀ g₁ g₀' g₁' : ℤ → ℝ} (hg₀ : ∀ k ∈ Icc (-4 : ℤ) 4, g₀' k = g₀ k)
    (hg₁ : ∀ k ∈ Icc (-4 : ℤ) 4, g₁' k = g₁ k) (c : CrossingOf I w j row W₀ W₁ c₀ c₁) :
    costOf I w j row env g₀' g₁' W₀' W₁' c₀' c₁' (hs.map c) =
      costOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ c := by
  have e1 : P2.rawOccurrenceCost I.f.h env W₀' c₀' (hs.map c).leftOccurrence =
      P2.rawOccurrenceCost I.f.h env W₀ c₀ c.leftOccurrence := by
    rw [map_left, hs.center₀]
    exact hs.raw₀ I.f.h env hs.center_in₀ (hs.window_left c)
  have e2 : P2.rawOccurrenceCost I.f.h env W₁' (hs.map c).rightOccurrence c₁' =
      P2.rawOccurrenceCost I.f.h env W₁ c.rightOccurrence c₁ := by
    rw [map_right, hs.center₁]
    exact hs.raw₁ I.f.h env (hs.window_right c) hs.center_in₁
  have e3 : metricGraphWalkCost env (hs.map c).path = metricGraphWalkCost env c.path :=
    walkCost_copy env c.path _ _
  have e4 : walkPoint W₁' (hs.map c).rightOccurrence - walkPoint W₀' (hs.map c).leftOccurrence =
      walkPoint W₁ c.rightOccurrence - walkPoint W₀ c.leftOccurrence := by
    rw [map_left, map_right, hs.walkPoint_left c, hs.walkPoint_right c]
  simp only [costOf]
  rw [e1, e2, e3, e4, hs.gauge₀ I.f.h env hg₀, hs.gauge₁ I.f.h env hg₁]

theorem infOf_le (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (env : Config)
    {g₀ g₁ g₀' g₁' : ℤ → ℝ} (hg₀ : ∀ k ∈ Icc (-4 : ℤ) 4, g₀' k = g₀ k)
    (hg₁ : ∀ k ∈ Icc (-4 : ℤ) 4, g₁' k = g₁ k) :
    infOf I w j row env g₀' g₁' W₀' W₁' c₀' c₁' ≤ infOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ := by
  unfold infOf
  refine le_iInf fun c => ?_
  rw [← hs.cost_map env hg₀ hg₁ c]
  exact iInf_le (fun c' => (costOf I w j row env g₀' g₁' W₀' W₁' c₀' c₁' c' : EReal)) (hs.map c)

/-- **Window-shifted link data have equal infima.** -/
theorem infOf_eq (hs : LinkShift W₀ W₁ W₀' W₁' c₀ c₁ c₀' c₁' d₀ d₁) (env : Config)
    {g₀ g₁ g₀' g₁' : ℤ → ℝ} (hg₀ : ∀ k ∈ Icc (-4 : ℤ) 4, g₀' k = g₀ k)
    (hg₁ : ∀ k ∈ Icc (-4 : ℤ) 4, g₁' k = g₁ k) :
    infOf I w j row env g₀' g₁' W₀' W₁' c₀' c₁' = infOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ :=
  le_antisymm (hs.infOf_le env hg₀ hg₁)
    (hs.symm.infOf_le env (fun k hk => (hg₀ k hk).symm) (fun k hk => (hg₁ k hk).symm))

end LinkShift

/-! ### Two samples whose walls agree near their origins -/

theorem center_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Links.center I w j row ω = cutParameter (Links.wall I w j ω) (row - wallHeight I w j ω) := rfl

/-- **The link-shift data of two samples whose walls agree on `[−3, 3]`.** -/
theorem linkShift_of_agree (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω ω' : I.Ω)
    (d₀ d₁ : ℤ)
    (h0 : Output.WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀)
    (h1 : Output.WindowAgree (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁)
    (hh0 : wallHeight I w j ω = wallHeight I w j ω')
    (hh1 : wallHeight I w (j + 1) ω = wallHeight I w (j + 1) ω')
    (hr0 : |row - wallHeight I w j ω| ≤ 2) (hr1 : |row - wallHeight I w (j + 1) ω| ≤ 2) :
    LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁ := by
  have hs0 : WindowShift (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀ :=
    ⟨h0.left, h0.right, h0.pos, h0.clock⟩
  have hs1 : WindowShift (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁ :=
    ⟨h1.left, h1.right, h1.pos, h1.clock⟩
  have a0 := abs_le.mp hr0
  have a1 := abs_le.mp hr1
  refine ⟨hs0, hs1, ?_, ?_, ?_, ?_⟩
  · rw [center_eq, center_eq, ← hh0]
    exact hs0.cutParameter_eq (by linarith) (by linarith)
  · rw [center_eq, center_eq, ← hh1]
    exact hs1.cutParameter_eq (by linarith) (by linarith)
  · rw [center_eq, P1.clock_cutParameter]; exact hr0
  · rw [center_eq, P1.clock_cutParameter]; exact hr1

/-- Equal environments on a box give equal masked environments. -/
theorem maskedEnvironment_eq (I : Run P p S) (w : WorldKey) (T : Set Edge) {ω ω' : I.Ω}
    (h : ∀ e ∈ T, Gauges.environment I w ω e = Gauges.environment I w ω' e) :
    maskedEnvironment I w T ω' = maskedEnvironment I w T ω := by
  funext e
  unfold maskedEnvironment
  split_ifs with he
  · exact (h e he).symm
  · rfl

/-! ### Vertex-ended crossings and codes -/

section Codes

variable {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω ω' : I.Ω} {d₀ d₁ : ℤ}

/-- A vertex-ended crossing of `ω` gives one of `ω'` with occurrences moved by the shifts. -/
theorem vertexCrossing_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁)
    {a b : ℤ} {vs : List (ℤ × ℤ)} (h : Output.VertexCrossing I w j row ω a b vs) :
    Output.VertexCrossing I w j row ω' (a + d₀) (b + d₁) vs := by
  obtain ⟨q, c, hq, ha, hb, hseg⟩ := h
  set c₀ := PilotReplacement.crossingEquiv I w j row ω c
  have hla : c₀.leftOccurrence = (a : ℝ) := ha
  have hrb : c₀.rightOccurrence = (b : ℝ) := hb
  obtain ⟨-, -, -, -, ha1, ha2⟩ := range_of_clock _ (hs.window_left c₀).1 (hs.window_left c₀).2
  obtain ⟨-, -, -, -, hb1, hb2⟩ := range_of_clock _ (hs.window_right c₀).1 (hs.window_right c₀).2
  rw [hla] at ha1 ha2
  rw [hrb] at hb1 hb2
  have hx : (Links.wall I w j ω).1.1 a = (Links.wall I w j ω').1.1 (a + d₀) :=
    (hs.shift₀.pos a (by exact_mod_cast ha1) (by exact_mod_cast ha2)).symm
  have hy : (Links.wall I w (j + 1) ω).1.1 b = (Links.wall I w (j + 1) ω').1.1 (b + d₁) :=
    (hs.shift₁.pos b (by exact_mod_cast hb1) (by exact_mod_cast hb2)).symm
  refine ⟨q.copy hx hy, (PilotReplacement.crossingEquiv I w j row ω').symm (hs.map c₀), ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.support_copy, hq]
  · change c₀.leftOccurrence + d₀ = ((a + d₀ : ℤ) : ℝ)
    rw [hla]; push_cast; ring
  · change c₀.rightOccurrence + d₁ = ((b + d₁ : ℤ) : ℝ)
    rw [hrb]; push_cast; ring
  · change Links.segments (hs.map c₀).path = _
    rw [hs.segments_map]
    change Links.segments c.path = _
    rw [hseg]
    simp only [Output.walkSegments, SimpleGraph.Walk.darts_copy]

/-- The occurrence of an eligible code on the left wall is inside the window. -/
theorem code_window
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁)
    {a b : ℤ} {vs : List (ℤ × ℤ)} (h : Output.VertexCrossing I w j row ω a b vs) :
    (-3 < (Links.wall I w j ω).1.2 a ∧ (Links.wall I w j ω).1.2 a < 3) ∧
      (-3 < (Links.wall I w (j + 1) ω).1.2 b ∧ (Links.wall I w (j + 1) ω).1.2 b < 3) := by
  obtain ⟨q, c, hq, ha, hb, hseg⟩ := h
  set c₀ := PilotReplacement.crossingEquiv I w j row ω c
  have hla : c₀.leftOccurrence = (a : ℝ) := ha
  have hrb : c₀.rightOccurrence = (b : ℝ) := hb
  have h1 := hs.window_left c₀
  have h2 := hs.window_right c₀
  rw [hla] at h1
  rw [hrb] at h2
  exact ⟨h1, h2⟩

theorem LinkShift.leftBase_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁) :
    Output.leftBase I w j row ω' = Output.leftBase I w j row ω + d₀ := by
  unfold Output.leftBase
  rw [hs.center₀, Int.floor_add_intCast]

theorem LinkShift.rightBase_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁) :
    Output.rightBase I w j row ω' = Output.rightBase I w j row ω + d₁ := by
  unfold Output.rightBase
  rw [hs.center₁, Int.floor_add_intCast]

theorem LinkShift.baseVertex_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁) :
    Output.baseVertex I w j row ω' = Output.baseVertex I w j row ω := by
  obtain ⟨h1, h2, -⟩ := range_of_clock _ hs.center_in₀.1 hs.center_in₀.2
  have hlb : Output.leftBase I w j row ω = ⌊Links.center I w j row ω⌋ := rfl
  unfold Output.baseVertex
  rw [hs.leftBase_shift, hlb]
  exact hs.shift₀.pos _ h1 (by omega)

theorem LinkShift.absCode_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁) (κ : Output.RelCode) :
    Output.absCode I w j row ω' κ = ((Output.absCode I w j row ω κ).1 + d₀,
      (Output.absCode I w j row ω κ).2.1 + d₁, (Output.absCode I w j row ω κ).2.2) := by
  simp only [Output.absCode, hs.leftBase_shift, hs.rightBase_shift, hs.baseVertex_shift]
  refine Prod.ext (by ring) (Prod.ext (by ring) rfl)

theorem LinkShift.eligible_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁) (κ : Output.RelCode) :
    Output.VertexEligible I w j row ω' κ ↔ Output.VertexEligible I w j row ω κ := by
  unfold Output.VertexEligible
  rw [hs.absCode_shift]
  constructor
  · intro h
    have h' := vertexCrossing_shift hs.symm h
    simpa only [add_neg_cancel_right] using h'
  · exact vertexCrossing_shift hs

end Codes

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable {I : Run P p S} {w : WorldKey} {j : ℤ} {row : ℝ} {ω ω' : I.Ω} {d₀ d₁ : ℤ}

theorem vertexCost_shift
    (hs : LinkShift (Links.wall I w j ω) (Links.wall I w (j + 1) ω) (Links.wall I w j ω')
      (Links.wall I w (j + 1) ω') (Links.center I w j row ω) (Links.center I w (j + 1) row ω)
      (Links.center I w j row ω') (Links.center I w (j + 1) row ω') d₀ d₁)
    (henv : maskedEnvironment I w (linkBox I w j row) ω' =
      maskedEnvironment I w (linkBox I w j row) ω)
    (hg₀ : ∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w j ω' k =
      phasedMarkedGauge hPF hp hMoment hμ I w j ω k)
    (hg₁ : ∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k =
      phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k) (κ : Output.RelCode) :
    Output.localVertexCost hPF hp hMoment hμ I w j row ω' κ =
      Output.localVertexCost hPF hp hMoment hμ I w j row ω κ := by
  by_cases hκ : Output.VertexEligible I w j row ω κ
  · have hκ' := (hs.eligible_shift κ).mpr hκ
    rw [PilotPrimary.localVertexCost_eq hPF hp hMoment hμ I w j row ω' κ hκ',
      PilotPrimary.localVertexCost_eq hPF hp hMoment hμ I w j row ω κ hκ]
    obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := code_window hs hκ
    obtain ⟨hfa1, hfa2, -⟩ := range_of_clock _ ha1 ha2
    obtain ⟨hfb1, hfb2, -⟩ := range_of_clock _ hb1 hb2
    have hab := hs.absCode_shift κ
    have hcost : PilotPrimary.localReducedCost I w j row ω' κ =
        PilotPrimary.localReducedCost I w j row ω κ := by
      unfold PilotPrimary.localReducedCost
      rw [henv, hab]
      simp only
      push_cast
      rw [hs.center₀, hs.center₁, hs.raw₀ I.f.h _ hs.center_in₀ ⟨ha1, ha2⟩,
        hs.raw₁ I.f.h _ ⟨hb1, hb2⟩ hs.center_in₁,
        PilotAccess.walkPoint_eq_of_windowShift hs.shift₀ (by simpa using hfa1) (by simpa using hfa2),
        PilotAccess.walkPoint_eq_of_windowShift hs.shift₁ (by simpa using hfb1) (by simpa using hfb2)]
    have hgauge : PilotPrimary.localCenterGauges hPF hp hMoment hμ I w j row ω' =
        PilotPrimary.localCenterGauges hPF hp hMoment hμ I w j row ω := by
      unfold PilotPrimary.localCenterGauges localInterpolatedGauge
      rw [henv, hs.gauge₀ I.f.h _ hg₀, hs.gauge₁ I.f.h _ hg₁]
    rw [hcost, hgauge]
  · have hκ' : ¬ Output.VertexEligible I w j row ω' κ := fun h => hκ ((hs.eligible_shift κ).mp h)
    unfold Output.localVertexCost
    rw [dite_eq_right hκ, dite_eq_right hκ']

theorem siPath_eq_of_support {x y x' y' : ℤ × ℤ} (q : grid.Walk x y) (q' : grid.Walk x' y')
    (hx : x = x') (hy : y = y') (hs : q.support = q'.support) :
    (⟨x, y, q⟩ : SIPath) = ⟨x', y', q'⟩ := by
  subst hx hy
  rw [SimpleGraph.Walk.ext_support hs]

/-- **The link under window shifts of its walls.** Walls agreeing near their origins up to
renumberings `d₀, d₁`, with equal heights, marked gauges and link-box environment, have the same
localized link infimum, and the selected link agrees with occurrences moved by `d₀, d₁` and the same
lattice walk. -/
theorem localCrossing_agree_of (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω ω' : I.Ω)
    (d₀ d₁ : ℤ)
    (h0 : Output.WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀)
    (h1 : Output.WindowAgree (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁)
    (hh0 : wallHeight I w j ω = wallHeight I w j ω')
    (hh1 : wallHeight I w (j + 1) ω = wallHeight I w (j + 1) ω')
    (hr0 : |row - wallHeight I w j ω| ≤ 2) (hr1 : |row - wallHeight I w (j + 1) ω| ≤ 2)
    (hg0 : ∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w j ω k =
      phasedMarkedGauge hPF hp hMoment hμ I w j ω' k)
    (hg1 : ∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k =
      phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k)
    (henv : ∀ e ∈ linkBox I w j row, Gauges.environment I w ω e = Gauges.environment I w ω' e) :
    localInfimum hPF hp hMoment hμ I w j row ω' = localInfimum hPF hp hMoment hμ I w j row ω ∧
      Output.localSelectedLink hPF hp hMoment hμ I w j row ω' =
        (Output.localSelectedLink hPF hp hMoment hμ I w j row ω).map
          fun q => ((q.1.1 + d₀, q.1.2 + d₁), q.2) := by
  have hs := linkShift_of_agree I w j row ω ω' d₀ d₁ h0 h1 hh0 hh1 hr0 hr1
  have hm := maskedEnvironment_eq I w (linkBox I w j row) henv
  have hg0' : ∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w j ω' k =
      phasedMarkedGauge hPF hp hMoment hμ I w j ω k := fun k hk => (hg0 k hk).symm
  have hg1' : ∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k =
      phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k := fun k hk => (hg1 k hk).symm
  constructor
  · rw [PilotReplacement.localInfimum_eq_infOf, PilotReplacement.localInfimum_eq_infOf, hm]
    exact hs.infOf_eq _ hg0' hg1'
  · have hcode : Output.localSelectedCode hPF hp hMoment hμ I w j row ω' =
        Output.localSelectedCode hPF hp hMoment hμ I w j row ω := by
      unfold Output.localSelectedCode
      have he : Output.VertexEligible I w j row ω' = Output.VertexEligible I w j row ω :=
        funext fun κ => propext (hs.eligible_shift κ)
      have hc : Output.localVertexCost hPF hp hMoment hμ I w j row ω' =
          Output.localVertexCost hPF hp hMoment hμ I w j row ω :=
        funext fun κ => vertexCost_shift hPF hp hMoment hμ hs hm hg0' hg1' κ
      rw [he, hc]
    unfold Output.localSelectedLink
    rw [hcode]
    cases Output.localSelectedCode hPF hp hMoment hμ I w j row ω with
    | none => rfl
    | some κ =>
      simp only [Option.bind_some]
      by_cases hκ : Output.VertexEligible I w j row ω κ
      · have hκ' := (hs.eligible_shift κ).mpr hκ
        rw [dite_eq_left hκ, dite_eq_left hκ', Option.map_some]
        have hab := hs.absCode_shift κ
        obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := code_window hs hκ
        obtain ⟨-, -, -, -, hfa1, hfa2⟩ := range_of_clock _ ha1 ha2
        obtain ⟨-, -, -, -, hfb1, hfb2⟩ := range_of_clock _ hb1 hb2
        have hx : (Links.wall I w j ω').1.1 (Output.absCode I w j row ω' κ).1 =
            (Links.wall I w j ω).1.1 (Output.absCode I w j row ω κ).1 := by
          rw [hab]
          exact hs.shift₀.pos _ (by exact_mod_cast hfa1) (by exact_mod_cast hfa2)
        have hy : (Links.wall I w (j + 1) ω').1.1 (Output.absCode I w j row ω' κ).2.1 =
            (Links.wall I w (j + 1) ω).1.1 (Output.absCode I w j row ω κ).2.1 := by
          rw [hab]
          exact hs.shift₁.pos _ (by exact_mod_cast hfb1) (by exact_mod_cast hfb2)
        have hsup : hκ'.choose.support = hκ.choose.support := by
          rw [hκ'.choose_spec.choose_spec.1, hκ.choose_spec.choose_spec.1, hab]
        have e1 : (Output.absCode I w j row ω' κ).1 = (Output.absCode I w j row ω κ).1 + d₀ := by
          rw [hab]
        have e2 : (Output.absCode I w j row ω' κ).2.1 = (Output.absCode I w j row ω κ).2.1 + d₁ := by
          rw [hab]
        have hfst : ((Output.absCode I w j row ω' κ).1, (Output.absCode I w j row ω' κ).2.1) =
            ((Output.absCode I w j row ω κ).1 + d₀, (Output.absCode I w j row ω κ).2.1 + d₁) :=
          Prod.ext e1 e2
        exact congrArg some (Prod.ext hfst (siPath_eq_of_support _ _ hx hy hsup))
      · have hκ' : ¬ Output.VertexEligible I w j row ω' κ := fun h =>
          hκ ((hs.eligible_shift κ).mp h)
        rw [dite_eq_right hκ, dite_eq_right hκ']
        rfl

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
