module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Lift

/-! # A lattice subpath gives an actual fractional link competitor

Vertex band and ordered drawdown suffice for
the entire fractional trace. The cost is exactly the original walk cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open AhlbergHoffman.Strict MetricGraph LinkCoding
open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem exists_crossing_of_lattice_path (I : Run P p S) (w : WorldKey)
    (j : ℤ) (row : ℝ) (ω : I.Ω) {x y : ℤ × ℤ} (q : grid.Walk x y) (a b : ℤ)
    (hx : x = (Links.wall I w j ω).1.1 a)
    (hy : y = (Links.wall I w (j + 1) ω).1.1 b)
    (ε draw : ℝ) (hε : 0 ≤ ε) (hd : 0 ≤ draw)
    (hallow : ε + draw ≤ (I.plan.g.s : ℝ) / 20)
    (hleft : |(Links.coordinates I w (walkPoint (Links.wall I w j ω) a)).1 -
      Links.columnCoordinate I w j * (1 - (I.plan.g.s : ℝ)^2)| ≤ ε)
    (hright : |(Links.coordinates I w (walkPoint (Links.wall I w (j + 1) ω) b)).1 -
      (Links.columnCoordinate I w j + 1) * (1 - (I.plan.g.s : ℝ)^2)| ≤ ε)
    (hclock : ∀ (v : ℤ) (t : ℤ),
      |(Links.coordinates I w (walkPoint (Links.wall I w v ω) t)).2 - row| ≤ (I.plan.g.s : ℝ) / 50 →
      |(Links.wall I w v ω).1.2 t - (Links.wall I w v ω).1.2
        (Links.center I w v row ω)| ≤ (I.plan.g.s : ℝ) / 25)
    (hband : ∀ i ≤ q.length,
      |(Links.coordinates I w (toPlane (q.getVert i))).2 - row| ≤ (I.plan.g.s : ℝ) / 50)
    (hdraw : ∀ i k, i ≤ k → k ≤ q.length →
      (Links.coordinates I w (toPlane (q.getVert i))).1 - draw ≤
        (Links.coordinates I w (toPlane (q.getVert k))).1) :
    ∃ c : Links.Crossing I w j row ω,
      c.leftOccurrence = a ∧ c.rightOccurrence = b ∧
      metricGraphWalkCost (Gauges.environment I w ω) c.path =
        walkCost (Gauges.environment I w ω) q := by
  have hxa : vertex x = Roads.walkPointGraph (Links.wall I w j ω) a := by
    rw [Roads.walkPointGraph_int, ← hx]
  have hyb : vertex y = Roads.walkPointGraph (Links.wall I w (j + 1) ω) b := by
    rw [Roads.walkPointGraph_int, ← hy]
  let r := copyPath (liftWalk q) hxa hyb
  have hs : pointSupport r = q.support.map toPlane := by
    rw [copyPath_pointSupport, pointSupport_liftWalk]
  have hb : ∀ x ∈ pointSupport r,
      |(Links.coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50 := by
    intro v hv
    rw [hs] at hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    exact hband i hi
  have hp : (pointSupport r).Pairwise (fun x y =>
      (Links.coordinates I w x).1 - draw ≤ (Links.coordinates I w y).1) := by
    rw [hs, List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk hik
    simp only [SimpleGraph.Walk.support_getElem_eq_getVert]
    exact hdraw i k hik.le (by rw [q.length_support] at hk; omega)
  have hb0 := hband 0 (Nat.zero_le _)
  have hb1 := hband q.length le_rfl
  simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length, hx, hy,
    ← Roads.walkPoint_int] at hb0 hb1
  let c := crossingOfVertexBounds I w j row ω a b r ε draw hε hd hallow
    (hclock j a hb0) (hclock (j + 1) b hb1) hleft hright hb hp
  refine ⟨c, rfl, rfl, ?_⟩
  change metricGraphWalkCost _ (copyPath (liftWalk q) hxa hyb) = _
  rw [copyPath_cost, walkCost_liftWalk]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
