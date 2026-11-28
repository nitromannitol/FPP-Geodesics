module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Pieces
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CrossingReduction

/-! # Lifting an actual occurrence piece without changing its cost

Endpoint casts change only descriptions of the
same metric-graph points. Every vertex and repeated traversal is retained.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open AhlbergHoffman.Strict MetricGraph LinkCoding

def copyPath {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') : MetricGraphWalk x' y' := hx ▸ hy ▸ p

theorem copyPath_cost (env : Config) {x y x' y' : MetricGraphPoint}
    (p : MetricGraphWalk x y) (hx : x = x') (hy : y = y') :
    metricGraphWalkCost env (copyPath p hx hy) = metricGraphWalkCost env p := by
  subst hx hy
  rfl

theorem copyPath_pointSupport {x y x' y' : MetricGraphPoint}
    (p : MetricGraphWalk x y) (hx : x = x') (hy : y = y') :
    pointSupport (copyPath p hx hy) = pointSupport p := by
  subst hx hy
  rfl

theorem pointSupport_liftWalk {x y : ℤ × ℤ} (p : grid.Walk x y) :
    pointSupport (liftWalk p) = p.support.map toPlane := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [liftWalk, pointSupport_cons, SimpleGraph.Walk.support_cons,
      List.map_cons, ih]; rfl

theorem walkPiece_getVert {x y : ℤ × ℤ} (p : grid.Walk x y) {a b : ℕ}
    (hab : a ≤ b) (i : ℕ) (hi : i ≤ b - a) :
    (Geometry.walkPiece p hab).getVert i = p.getVert (a + i) := by
  simp only [Geometry.walkPiece, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
    min_eq_right hi, SimpleGraph.Walk.drop_getVert]

theorem end_drawdown_pointSupport (u : Plane → ℝ) {back : ℝ} (hback : 0 ≤ back)
    {x y : MetricGraphPoint} (q : MetricGraphWalk x y)
    (h : (pointSupport q).Pairwise (fun a b => u a - back ≤ u b)) :
    ∀ a ∈ pointSupport q, u a - back ≤ u y.val := by
  induction q with
  | nil =>
    intro a ha
    have he : a = _ := List.mem_singleton.mp ha
    subst a
    linarith only [hback]
  | @cons x z y step tail ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hh y.val (List.mem_map.mpr ⟨y, MetricGraph.end_mem_support tail, rfl⟩)
    · exact ih ht a ha

variable {P : MeasureTheory.Measure Config} [MeasureTheory.IsProbabilityMeasure P]
  {p : ℝ} {μ : PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

/-- A vertex-described competitor satisfies the entire fractional crossing
class. The strip follows from ordered drawdown and endpoint tracking. -/
def crossingOfVertexBounds (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
    (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (a b : ℝ) (q : MetricGraphWalk (Roads.walkPointGraph (Links.wall I w j ω) a)
      (Roads.walkPointGraph (Links.wall I w (j + 1) ω) b))
    (ε draw : ℝ) (hε : 0 ≤ ε) (hdraw : 0 ≤ draw)
    (hallow : ε + draw ≤ (I.plan.g.s : ℝ) / 20)
    (ha : |(Links.wall I w j ω).1.2 a -
      (Links.wall I w j ω).1.2 (Links.center I w j row ω)| ≤ (I.plan.g.s : ℝ) / 25)
    (hb : |(Links.wall I w (j + 1) ω).1.2 b -
      (Links.wall I w (j + 1) ω).1.2 (Links.center I w (j + 1) row ω)| ≤ (I.plan.g.s : ℝ) / 25)
    (hleft : |(Links.coordinates I w (walkPoint (Links.wall I w j ω) a)).1 -
      Links.columnCoordinate I w j * (1 - (I.plan.g.s : ℝ)^2)| ≤ ε)
    (hright : |(Links.coordinates I w (walkPoint (Links.wall I w (j + 1) ω) b)).1 -
      (Links.columnCoordinate I w j + 1) * (1 - (I.plan.g.s : ℝ)^2)| ≤ ε)
    (hband : ∀ x ∈ pointSupport q,
      |(Links.coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50)
    (hpair : (pointSupport q).Pairwise (fun x y =>
      (Links.coordinates I w x).1 - draw ≤ (Links.coordinates I w y).1)) :
    Links.Crossing I w j row ω := by
  have hback : draw ≤ (I.plan.g.s : ℝ) / 20 := by linarith only [hε, hallow]
  have hs := start_drawdown_pointSupport (fun x => (Links.coordinates I w x).1) hdraw q hpair
  have he := end_drawdown_pointSupport (fun x => (Links.coordinates I w x).1) hdraw q hpair
  simp only [Roads.walkPointGraph] at hs he
  have hregion : ∀ x ∈ pointSupport q, x ∈ crossingRegion I w j row := by
    intro x hx
    have hsx := hs x hx
    have hex := he x hx
    have hl := (abs_le.mp hleft).1
    have hr := (abs_le.mp hright).2
    exact ⟨hband x hx, by linarith only [hsx, hl, hallow],
      by linarith only [hex, hr, hallow]⟩
  have hstart := hregion _ (start_mem_pointSupport q)
  have hend := hregion _ (List.mem_map.mpr ⟨_, MetricGraph.end_mem_support q, rfl⟩)
  refine {
    leftOccurrence := a, rightOccurrence := b, left_window := ha, right_window := hb,
    path := q,
    endpoint_band := ?_, endpoint_strip := ?_, endpoint_drawdown := ?_,
    band := ?_, strip := ?_, drawdown := ?_ }
  · intro x hx
    rcases hx with rfl | hx
    · exact hstart.1
    · exact Set.mem_singleton_iff.mp hx ▸ hend.1
  · intro x hx
    rcases hx with rfl | hx
    · exact hstart.2
    · exact Set.mem_singleton_iff.mp hx ▸ hend.2
  · have hh := hs _ (List.mem_map.mpr ⟨_, MetricGraph.end_mem_support q, rfl⟩)
    simp only [Roads.walkPointGraph] at hh
    linarith only [hh, hback]
  · intro i θ
    exact (segmentPoint_mem_crossingRegion I w j row
      (hregion _ (segment_endpoints_mem_pointSupport q i).1)
      (hregion _ (segment_endpoints_mem_pointSupport q i).2) θ).1
  · intro i θ
    exact (segmentPoint_mem_crossingRegion I w j row
      (hregion _ (segment_endpoints_mem_pointSupport q i).1)
      (hregion _ (segment_endpoints_mem_pointSupport q i).2) θ).2
  · have hd := drawdown_of_pairwise_pointSupport (fun x => (Links.coordinates I w x).1)
      hdraw (fun a b θ => congrArg Prod.fst (coordinates_segmentPoint I w a b θ)) q hpair
    intro i k θ φ hik
    have hh := hd i k θ φ hik
    linarith only [hh, hback]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
