/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLineAux
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Shape.MomentsAux
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Helpers for the stationarity of the side distances

Measurability of `ω ↦ sideDist ω S a b` (a countable infimum of coordinate sums), covariance of the
side distance under the lattice shift (a walk in `{v | v + z ∈ S}` for the weights `θ_z ω` is the
translate of a walk in `S` for `ω`), the shifted closed sides of a staircase, and finiteness of the
expected cost of a walk under A2 (ii) (Part II, Section 3.1).
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

private instance sideStatCountableWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

/-! ### Measurability -/

/-- The side distance is a measurable function of the environment. -/
theorem sideStat_measurable_sideDist (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) :
    Measurable fun ω : Config => sideDist ω S a b := by
  unfold sideDist
  refine Measurable.iInf fun p => Measurable.iInf_Prop _ ?_
  exact (AhlbergHoffman.Shape.measurable_walkCost p).coe_nnreal_ennreal

/-! ### Covariance -/

/-- The cost of a walk for the shifted weights is the cost of its translate for the original ones. -/
theorem sideStat_walkCost_latticeShift (z : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    walkCost (latticeShift z ω) p = walkCost ω (p.map (gridTranslate z).toHom) := by
  simp only [walkCost, SimpleGraph.Walk.darts_map, List.map_map]
  congr 1

/-- Covariance of the intrinsic distance: for the weights `θ_z ω` the distance inside
`{v | v + z ∈ S}` between `a` and `b` is the distance inside `S` for `ω` between `a + z` and
`b + z`. -/
theorem sideStat_sideDist_latticeShift (z : ℤ × ℤ) (S : Set (ℤ × ℤ)) (ω : Config)
    (a b : ℤ × ℤ) :
    sideDist (latticeShift z ω) {v | v + z ∈ S} a b = sideDist ω S (a + z) (b + z) := by
  let e : grid.Walk a b ≃ grid.Walk (a + z) (b + z) :=
    Bridge.walkEquivOfIso (gridTranslate z) a b
  unfold sideDist
  refine Eq.trans ?_ (e.iInf_comp (g := fun q : grid.Walk (a + z) (b + z) =>
    ⨅ (_ : ∀ v ∈ q.support, v ∈ S), ((walkCost ω q : NNReal) : ENNReal)))
  refine iInf_congr fun p => ?_
  have hsupp : (e p).support = p.support.map (fun v => v + z) :=
    Bridge.support_walkEquivOfIso (gridTranslate z) p
  have hiff : (∀ v ∈ p.support, v ∈ {v | v + z ∈ S}) ↔ ∀ v ∈ (e p).support, v ∈ S := by
    constructor
    · intro h v hv
      rw [hsupp, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact h u hu
    · intro h v hv
      exact h (v + z) (by rw [hsupp]; exact List.mem_map.2 ⟨v, hv, rfl⟩)
  have hc : walkCost (latticeShift z ω) p = walkCost ω (e p) :=
    sideStat_walkCost_latticeShift z ω p
  rw [hc]
  exact iInf_congr_Prop hiff fun _ => rfl

/-- Shifting the base point of a staircase translates it. -/
theorem sideStat_staircaseLine_add (x z : ℤ × ℤ) (w : List (ℤ × ℤ)) (n : ℤ) :
    staircaseLine (x + z) w n = staircaseLine x w n + z := by
  simp only [staircaseLine]
  abel

/-- The right translate of a closed left side is the closed left side of the translated line. -/
theorem sideStat_closedLeftSide_eq (x z : ℤ × ℤ) (w : List (ℤ × ℤ)) :
    closedLeftSide (staircaseLine x w) =
      {v | v + z ∈ closedLeftSide (staircaseLine (x + z) w)} := by
  have hℓ : staircaseLine (x + z) w = fun n => staircaseLine x w n + z :=
    funext (sideStat_staircaseLine_add x z w)
  rw [hℓ]
  ext v
  simp only [closedLeftSide, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, add_left_inj,
    Planar.isLeftOf_add_iff]

/-- A right translate of a right side is the right side of the translated line. -/
theorem sideStat_isRightOf_add_iff {ℓ : ℤ → ℤ × ℤ} {z v : ℤ × ℤ} :
    Planar.IsRightOf (fun n => ℓ n + v) (z + v) ↔ Planar.IsRightOf ℓ z := by
  rw [← Planar.isLeftOf_neg_iff (ℓ := fun n => ℓ n + v), ← Planar.isLeftOf_neg_iff (ℓ := ℓ)]
  exact Planar.isLeftOf_add_iff (ℓ := fun n => ℓ (-n))

/-- The right translate of a closed right side is the closed right side of the translated line. -/
theorem sideStat_closedRightSide_eq (x z : ℤ × ℤ) (w : List (ℤ × ℤ)) :
    closedRightSide (staircaseLine x w) =
      {v | v + z ∈ closedRightSide (staircaseLine (x + z) w)} := by
  have hℓ : staircaseLine (x + z) w = fun n => staircaseLine x w n + z :=
    funext (sideStat_staircaseLine_add x z w)
  rw [hℓ]
  ext v
  simp only [closedRightSide, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, add_left_inj,
    sideStat_isRightOf_add_iff]

/-! ### Integrability -/

/-- Under A2 (ii) a walk has finite expected cost. -/
theorem sideStat_lintegral_walkCost_lt_top (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {u v : ℤ × ℤ} (q : grid.Walk u v) :
    ∫⁻ ω, ((walkCost ω q : NNReal) : ENNReal) ∂P < ⊤ := by
  induction q with
  | nil => simp [AhlbergHoffman.Shape.walkCost_nil]
  | @cons u v w h p ih =>
    simp only [AhlbergHoffman.Shape.walkCost_cons, ENNReal.coe_add]
    rw [lintegral_add_left (measurable_pi_apply (⟨s(u, v), h⟩ : Edge)).coe_nnreal_ennreal]
    refine ENNReal.add_lt_top.2 ⟨?_, ih⟩
    have h1 := (integrable_weight hP.moment ⟨s(u, v), h⟩).lintegral_lt_top
    simpa [ENNReal.ofReal_coe_nnreal] using h1

/-- Consecutive vertices of a staircase are adjacent. -/
theorem sideStat_staircaseLine_adj (x : ℤ × ℤ) (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (n : ℤ) :
    grid.Adj (staircaseLine x w n) (staircaseLine x w (n + 1)) := by
  obtain ⟨s, hs, hstep⟩ := staircaseLine_step_exists (x := x) hw.ne_nil n
  obtain ⟨-, ⟨σ₁, σ₂, h1, h2, hws⟩, -⟩ := hw
  have hg : grid = Planar.squareLattice := Planar.squareLattice_eq_fromRel.symm
  rw [hg, Planar.squareLattice_adj_iff, hstep]
  rcases hws s hs with rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;>
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega

/-- A line whose consecutive vertices are adjacent is joined between any two of its vertices by a
walk inside its range. -/
theorem sideStat_exists_walk_range {ℓ : ℤ → ℤ × ℤ} (hℓ : ∀ n, grid.Adj (ℓ n) (ℓ (n + 1)))
    (m n : ℤ) : ∃ p : grid.Walk (ℓ m) (ℓ n), ∀ v ∈ p.support, v ∈ Set.range ℓ := by
  have key : ∀ m n : ℤ, m ≤ n →
      ∃ p : grid.Walk (ℓ m) (ℓ n), ∀ v ∈ p.support, v ∈ Set.range ℓ := by
    intro m n hmn
    induction n, hmn using Int.leInduction with
    | base => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ n hmn ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.concat (hℓ n), ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
      rcases hv with hv | hv
      · exact hp v hv
      · rw [List.mem_singleton] at hv
        exact ⟨n + 1, hv.symm⟩
  rcases le_total m n with h | h
  · exact key m n h
  · obtain ⟨p, hp⟩ := key n m h
    refine ⟨p.reverse, fun v hv => hp v ?_⟩
    simpa using hv

/-- Between two vertices of a staircase the expected side distance (left or right) is finite: the
staircase itself is a walk inside both closed sides, of finite expected cost. -/
theorem sideStat_lintegral_sideDist_lt_top (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (x : ℤ × ℤ) (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (m n : ℤ) :
    ∫⁻ ω, sideDist ω (closedLeftSide (staircaseLine x w)) (staircaseLine x w m)
        (staircaseLine x w n) ∂P < ⊤ ∧
      ∫⁻ ω, sideDist ω (closedRightSide (staircaseLine x w)) (staircaseLine x w m)
        (staircaseLine x w n) ∂P < ⊤ := by
  obtain ⟨p, hp⟩ := sideStat_exists_walk_range (sideStat_staircaseLine_adj x w hw) m n
  have hfin := sideStat_lintegral_walkCost_lt_top P hP p
  constructor
  · refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hfin
    exact sideDist_le_walkCost ω _ p fun v hv => range_subset_closedLeftSide _ (hp v hv)
  · refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hfin
    exact sideDist_le_walkCost ω _ p fun v hv => range_subset_closedRightSide _ (hp v hv)

end AhlbergHoffman.A2.Prescribed
