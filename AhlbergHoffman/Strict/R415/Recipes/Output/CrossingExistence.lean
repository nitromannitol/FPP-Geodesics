/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.LinkExistence
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Routes
import Mathlib.Tactic

/-! # The integrator's crossing class is nonempty on tracked walls

This concerns the crossing class between consecutive walls at a row, with the
bounded windows of `Recipes.Links.Crossing`.

`Recipes.Links.infimum` is `⊤` on an empty crossing class; attainment is proved on every
nonempty class, so what remains is nonemptiness on tracked inputs. Here: if the
walls `j` and `j + 1` of a world track, in the link coordinates `Links.coordinates`, vertical
lines at positions `h₀ < h₁`, with heights offset by the wall clocks from the wall heights read
by `Links.center` (`CoordinateTracking`), then the crossing class at every row is nonempty
(`nonempty_crossing`) once the lattice padding is below the margins, so the infimum is below
`⊤`. The crossing joins the wall vertices at the integer parts of
the two centers by the digital segment, realized as the metric-graph walk of its full edge
steps (`fullSteps`, `compatible_fullSteps`, `segmentPoint_realize_fullSteps`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Deterministic.Slots AhlbergHoffman.Strict.R415.Integrator

/-! ### Lattice walks as metric-graph walks -/

/-- The full-edge steps of a lattice walk. -/
def fullSteps {x y : ℤ × ℤ} (q : grid.Walk x y) : List Recipes.Integrator.LinkCoding.StepDescription :=
  q.darts.map fun d => (⟨d.toProd, d.adj⟩, 0, 1)

theorem edgePoint_zero (e : Recipes.Integrator.LinkCoding.OrientedEdge) :
    Recipes.Integrator.LinkCoding.edgePoint e 0 = MetricGraph.vertex e.val.1 := by
  apply Subtype.ext
  change (1 - ((0 : unitInterval) : ℝ)) • toPlane e.val.1 +
    ((0 : unitInterval) : ℝ) • toPlane e.val.2 = toPlane e.val.1
  simp

theorem edgePoint_one (e : Recipes.Integrator.LinkCoding.OrientedEdge) :
    Recipes.Integrator.LinkCoding.edgePoint e 1 = MetricGraph.vertex e.val.2 := by
  apply Subtype.ext
  change (1 - ((1 : unitInterval) : ℝ)) • toPlane e.val.1 +
    ((1 : unitInterval) : ℝ) • toPlane e.val.2 = toPlane e.val.2
  simp

theorem compatible_fullSteps {x y : ℤ × ℤ} (q : grid.Walk x y) :
    Recipes.Integrator.LinkCoding.Compatible (MetricGraph.vertex x) (MetricGraph.vertex y) (fullSteps q) := by
  induction q with
  | nil => exact rfl
  | @cons a b c h q ih =>
    have e : fullSteps (SimpleGraph.Walk.cons h q) = (⟨(a, b), h⟩, 0, 1) :: fullSteps q := rfl
    rw [e]
    refine And.intro (edgePoint_zero ⟨(a, b), h⟩).symm ?_
    change Recipes.Integrator.LinkCoding.Compatible (Recipes.Integrator.LinkCoding.edgePoint ⟨(a, b), h⟩ 1) (MetricGraph.vertex c)
      (fullSteps q)
    rw [edgePoint_one]
    exact ih

theorem segments_realize_fullSteps {x y : ℤ × ℤ} (q : grid.Walk x y) {X Y : MetricGraphPoint}
    (h : Recipes.Integrator.LinkCoding.Compatible X Y (fullSteps q)) :
    Links.segments (Recipes.Integrator.LinkCoding.realize (fullSteps q) h) =
      q.darts.map fun d => (toPlane d.fst, toPlane d.snd) := by
  rw [Recipes.Integrator.LinkCoding.segments_realize, fullSteps, List.map_map]
  apply List.map_congr_left
  intro d _
  change ((Recipes.Integrator.LinkCoding.edgePoint ⟨d.toProd, d.adj⟩ 0).val,
    (Recipes.Integrator.LinkCoding.edgePoint ⟨d.toProd, d.adj⟩ 1).val) = _
  rw [edgePoint_zero, edgePoint_one]
  rfl

/-- The points of the realized walk are the points of the lattice walk. -/
theorem segmentPoint_realize_fullSteps {x y : ℤ × ℤ} (q : grid.Walk x y)
    {X Y : MetricGraphPoint} (h : Recipes.Integrator.LinkCoding.Compatible X Y (fullSteps q))
    (i : Fin (Links.segments (Recipes.Integrator.LinkCoding.realize (fullSteps q) h)).length) (θ : unitInterval) :
    ∃ hi : (i : ℕ) < q.length,
      Links.segmentPoint ((Links.segments (Recipes.Integrator.LinkCoding.realize (fullSteps q) h)).get i) θ =
        finiteWalkPoint q ⟨i, hi⟩ θ := by
  have hs := segments_realize_fullSteps q h
  have hlen : (Links.segments (Recipes.Integrator.LinkCoding.realize (fullSteps q) h)).length = q.length := by
    rw [hs, List.length_map, SimpleGraph.Walk.length_darts]
  have hi : (i : ℕ) < q.length := hlen ▸ i.2
  refine ⟨hi, ?_⟩
  rw [finiteWalkPoint_eq_dartPoint, List.get_eq_getElem, List.getElem_of_eq hs i.2,
    List.getElem_map]
  rfl

/-! ### The link coordinates -/

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The linear part of the first link coordinate. -/
def positionMap (I : Run P p S) (w : WorldKey) : Plane →L[ℝ] ℝ :=
  (1 / (I.n : ℝ)) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (Gauges.orientation w) -
        (I.plan.g.s : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
          (Gauges.transverse (Gauges.orientation w))).comp
      (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)))

/-- The linear part of the second link coordinate (the height). -/
def heightMap (I : Run P p S) (w : WorldKey) : Plane →L[ℝ] ℝ :=
  (1 / (I.n : ℝ)) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
        (Gauges.transverse (Gauges.orientation w))).comp
      (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)))

theorem coordinates_fst (I : Run P p S) (w : WorldKey) (x : Plane) :
    (Links.coordinates I w x).1 =
      positionMap I w x - positionMap I w (toPlane (Gauges.origin w)) := by
  simp only [Links.coordinates, positionMap, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, map_smul, map_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem coordinates_snd (I : Run P p S) (w : WorldKey) (x : Plane) :
    (Links.coordinates I w x).2 =
      heightMap I w x - heightMap I w (toPlane (Gauges.origin w)) := by
  simp only [Links.coordinates, heightMap, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The digital segment in the link coordinates. -/
theorem coordinates_digitalSegment (I : Run P p S) (w : WorldKey) {x₀ x₁ : ℤ × ℤ}
    (ha : 0 < directionLength (toPlane (x₁ - x₀)))
    (k : Fin (digitalSegment x₀ x₁ ha).length) (θ : unitInterval) :
    |(Links.coordinates I w (finiteWalkPoint (digitalSegment x₀ x₁ ha) k θ)).1 -
        ((1 - ((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) *
            (Links.coordinates I w (toPlane x₀)).1 +
          (((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) *
            (Links.coordinates I w (toPlane x₁)).1)| ≤ 2 * ‖positionMap I w‖ ∧
    |(Links.coordinates I w (finiteWalkPoint (digitalSegment x₀ x₁ ha) k θ)).2 -
        ((1 - ((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) *
            (Links.coordinates I w (toPlane x₀)).2 +
          (((k : ℝ) + θ) / directionLength (toPlane (x₁ - x₀))) *
            (Links.coordinates I w (toPlane x₁)).2)| ≤ 2 * ‖heightMap I w‖ := by
  have h₁ := digitalSegment_point_clm (positionMap I w) ha k θ
  have h₂ := digitalSegment_point_clm (heightMap I w) ha k θ
  simp only [coordinates_fst, coordinates_snd]
  constructor
  · convert h₁ using 2
    ring
  · convert h₂ using 2
    ring

/-! ### Nonemptiness -/

/-- The height of wall `j` read by `Links.center`. -/
abbrev wallHeight (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ℝ :=
  (Links.coordinates I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω))).2

/-- Tracking of wall `j` in the link coordinates: the vertical line at position `h`, with height
the wall height plus the wall clock, both within `ρ`. -/
abbrev CoordinateTracking (I : Run P p S) (w : WorldKey) (j : ℤ) (ω : I.Ω) (h ρ : ℝ) : Prop :=
  ∀ u : ℝ, |(Links.coordinates I w (walkPoint (Links.wall I w j ω) u)).1 - h| ≤ ρ ∧
    |(Links.coordinates I w (walkPoint (Links.wall I w j ω) u)).2 -
      (wallHeight I w j ω + (Links.wall I w j ω).1.2 u)| ≤ ρ

/-- On a tracked wall, the vertex at the integer part of the center is near the line, near the
row, and its clock is near the center's clock. -/
theorem wall_floor_center (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    {h ρ : ℝ} (hW : CoordinateTracking I w j ω h ρ) :
    |(Links.coordinates I w
        (toPlane ((Links.wall I w j ω).1.1 ⌊Links.center I w j row ω⌋))).1 - h| ≤ ρ ∧
    |(Links.coordinates I w
        (toPlane ((Links.wall I w j ω).1.1 ⌊Links.center I w j row ω⌋))).2 - row| ≤
      ρ + ‖heightMap I w‖ ∧
    |(Links.wall I w j ω).1.2 (⌊Links.center I w j row ω⌋ : ℝ) -
        (Links.wall I w j ω).1.2 (Links.center I w j row ω)| ≤ 2 * ρ + ‖heightMap I w‖ := by
  set W := Links.wall I w j ω
  set u := Links.center I w j row ω
  have hc : W.1.2 u = row - wallHeight I w j ω := P1.clock_cutParameter _ _
  have hl := hW (⌊u⌋ : ℝ)
  rw [P1.walkPoint_int] at hl
  have hu := (hW u).2
  rw [hc] at hu
  have hv : |(Links.coordinates I w (toPlane (W.1.1 ⌊u⌋))).2 -
      (Links.coordinates I w (walkPoint W u)).2| ≤ ‖heightMap I w‖ := by
    rw [coordinates_snd, coordinates_snd, sub_sub_sub_cancel_right, ← map_sub]
    calc |heightMap I w (toPlane (W.1.1 ⌊u⌋) - walkPoint W u)| ≤
          ‖heightMap I w‖ * ‖toPlane (W.1.1 ⌊u⌋) - walkPoint W u‖ := by
          simpa only [Real.norm_eq_abs] using (heightMap I w).le_opNorm _
      _ ≤ ‖heightMap I w‖ * 1 := by
          gcongr
          exact norm_toPlane_floor_sub_walkPoint_le W u
      _ = ‖heightMap I w‖ := mul_one _
  have a := abs_le.mp hu
  have b := abs_le.mp hv
  have c := abs_le.mp hl.2
  refine ⟨hl.1, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [hc, abs_le]
    constructor <;> linarith

/-- **The crossing class is nonempty** at every row, for walls tracking vertical lines
`h₀ < h₁` in the link coordinates, once the lattice padding `E` is below the margins of the
windows, band, strip and drawdown of `Links.Crossing`. -/
theorem nonempty_crossing (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    {h₀ h₁ ρ E : ℝ} (hW₀ : CoordinateTracking I w j ω h₀ ρ)
    (hW₁ : CoordinateTracking I w (j + 1) ω h₁ ρ)
    (hE₁ : 2 * ‖positionMap I w‖ ≤ E) (hE₂ : 2 * ‖heightMap I w‖ ≤ E)
    (hsep : h₀ + ρ < h₁ - ρ)
    (hwindow : 2 * ρ + ‖heightMap I w‖ ≤ (I.plan.g.s : ℝ) / 25)
    (hband : ρ + ‖heightMap I w‖ + E ≤ (I.plan.g.s : ℝ) / 50)
    (hleft : (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ) ^ 2) - (I.plan.g.s : ℝ) / 20 + E ≤ h₀ - ρ)
    (hright : h₁ + ρ + E ≤ ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ) ^ 2) + (I.plan.g.s : ℝ) / 20)
    (hd : 2 * E ≤ (I.plan.g.s : ℝ) / 20) :
    Nonempty (Links.Crossing I w j row ω) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hW₀ 0).1
  have hK₂ := norm_nonneg (heightMap I w)
  obtain ⟨a₀1, a₀2, a₀3⟩ := wall_floor_center I w j row ω hW₀
  obtain ⟨a₁1, a₁2, a₁3⟩ := wall_floor_center I w (j + 1) row ω hW₁
  set l := ⌊Links.center I w j row ω⌋ with hl
  set r := ⌊Links.center I w (j + 1) row ω⌋ with hr
  set v₀ := (Links.wall I w j ω).1.1 l with hv₀
  set v₁ := (Links.wall I w (j + 1) ω).1.1 r with hv₁
  obtain ⟨p₀l, p₀u⟩ := abs_le.mp a₀1
  obtain ⟨p₁l, p₁u⟩ := abs_le.mp a₁1
  obtain ⟨q₀l, q₀u⟩ := abs_le.mp a₀2
  obtain ⟨q₁l, q₁u⟩ := abs_le.mp a₁2
  have hmono : (Links.coordinates I w (toPlane v₀)).1 ≤
      (Links.coordinates I w (toPlane v₁)).1 := by linarith
  have hne : v₁ - v₀ ≠ 0 := by
    intro hz
    have he : v₁ = v₀ := sub_eq_zero.mp hz
    rw [he] at p₁l
    linarith
  have ha : 0 < directionLength (toPlane (v₁ - v₀)) := by
    apply directionLength_pos_of_ne_zero
    intro hzero
    exact hne (MetricGraph.toPlane_injective (hzero.trans R418.toPlane_zero'.symm))
  have hcomp : Recipes.Integrator.LinkCoding.Compatible (Roads.walkPointGraph (Links.wall I w j ω) (l : ℝ))
      (Roads.walkPointGraph (Links.wall I w (j + 1) ω) (r : ℝ))
      (fullSteps (digitalSegment v₀ v₁ ha)) := by
    rw [Roads.walkPointGraph_int, Roads.walkPointGraph_int]
    exact compatible_fullSteps _
  -- the two coordinates along the segment
  have along (k : Fin (digitalSegment v₀ v₁ ha).length) (θ : unitInterval) :
      (1 - ((k : ℝ) + θ) / directionLength (toPlane (v₁ - v₀))) *
            (Links.coordinates I w (toPlane v₀)).1 +
          (((k : ℝ) + θ) / directionLength (toPlane (v₁ - v₀))) *
            (Links.coordinates I w (toPlane v₁)).1 - E ≤
        (Links.coordinates I w (finiteWalkPoint (digitalSegment v₀ v₁ ha) k θ)).1 ∧
      (Links.coordinates I w (finiteWalkPoint (digitalSegment v₀ v₁ ha) k θ)).1 ≤
        (1 - ((k : ℝ) + θ) / directionLength (toPlane (v₁ - v₀))) *
            (Links.coordinates I w (toPlane v₀)).1 +
          (((k : ℝ) + θ) / directionLength (toPlane (v₁ - v₀))) *
            (Links.coordinates I w (toPlane v₁)).1 + E ∧
      |(Links.coordinates I w (finiteWalkPoint (digitalSegment v₀ v₁ ha) k θ)).2 - row| ≤
        (I.plan.g.s : ℝ) / 50 := by
    obtain ⟨t0, t1, -⟩ := finiteWalkPoint_digitalSegment ha k θ
    obtain ⟨c1, c2⟩ := coordinates_digitalSegment I w ha k θ
    obtain ⟨c1l, c1u⟩ := abs_le.mp c1
    obtain ⟨c2l, c2u⟩ := abs_le.mp c2
    obtain ⟨hcl, hcu⟩ := abs_le.mp (abs_convex_le t0 t1 a₀2 a₁2)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  refine ⟨{
    leftOccurrence := l
    rightOccurrence := r
    left_window := a₀3.trans hwindow
    right_window := a₁3.trans hwindow
    path := Recipes.Integrator.LinkCoding.realize (fullSteps (digitalSegment v₀ v₁ ha)) hcomp
    endpoint_band := ?_
    endpoint_strip := ?_
    endpoint_drawdown := ?_
    band := ?_
    strip := ?_
    drawdown := ?_ }⟩
  · rintro x (rfl | rfl)
    · rw [P1.walkPoint_int, ← hv₀]
      exact a₀2.trans (by linarith)
    · rw [P1.walkPoint_int, ← hv₁]
      exact a₁2.trans (by linarith)
  · rintro x (rfl | rfl)
    · rw [P1.walkPoint_int, ← hv₀]
      constructor <;> linarith
    · rw [P1.walkPoint_int, ← hv₁]
      constructor <;> linarith
  · rw [P1.walkPoint_int, P1.walkPoint_int, ← hv₀, ← hv₁]
    linarith
  · intro i θ
    obtain ⟨hi, hpt⟩ := segmentPoint_realize_fullSteps _ hcomp i θ
    rw [hpt]
    exact (along ⟨i, hi⟩ θ).2.2
  · intro i θ
    obtain ⟨hi, hpt⟩ := segmentPoint_realize_fullSteps _ hcomp i θ
    rw [hpt]
    obtain ⟨lo, up, -⟩ := along ⟨i, hi⟩ θ
    obtain ⟨t0, t1, -⟩ := finiteWalkPoint_digitalSegment ha ⟨i, hi⟩ θ
    have m0 := mul_nonneg t0 (sub_nonneg.mpr hmono)
    have m1 := mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr hmono)
    constructor <;> linarith
  · intro i k θ φ hik
    obtain ⟨hi, hpi⟩ := segmentPoint_realize_fullSteps _ hcomp i θ
    obtain ⟨hk, hpk⟩ := segmentPoint_realize_fullSteps _ hcomp k φ
    rw [hpi, hpk]
    obtain ⟨-, up_i, -⟩ := along ⟨i, hi⟩ θ
    obtain ⟨lo_k, -, -⟩ := along ⟨k, hk⟩ φ
    have hτ : ((((⟨i, hi⟩ : Fin (digitalSegment v₀ v₁ ha).length) : ℕ) : ℝ) + θ) /
          directionLength (toPlane (v₁ - v₀)) ≤
        ((((⟨k, hk⟩ : Fin (digitalSegment v₀ v₁ ha).length) : ℕ) : ℝ) + φ) /
          directionLength (toPlane (v₁ - v₀)) := by
      apply div_le_div_of_nonneg_right _ ha.le
      show ((i : ℕ) : ℝ) + θ ≤ ((k : ℕ) : ℝ) + φ
      rcases hik with hlt | ⟨heq, hθφ⟩
      · have h1 : (i : ℕ) + 1 ≤ (k : ℕ) := hlt
        have h2 : ((i : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast h1
        linarith [θ.2.2, φ.2.1]
      · rw [heq]
        exact add_le_add le_rfl hθφ
    have m := mul_nonneg (sub_nonneg.mpr hτ) (sub_nonneg.mpr hmono)
    linarith

end AhlbergHoffman.Strict.R415.Recipes.Output
