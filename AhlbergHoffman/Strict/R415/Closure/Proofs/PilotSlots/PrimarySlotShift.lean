/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.CrossingShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedShift
public import AhlbergHoffman.Strict.R415.Closure.Output.Carrier
import Mathlib.Tactic

/-! # The primary pieces under the slot shift

Let `θ` be the slot shift by `k` periods, `z = k • period o`, and let the baseline at `ω` be the
reindexed translate of the baseline at `θ ω` (index shift `m`, clock raised by `k`). The primary
world has a fixed key, so at every sample its walls move by one slot per period, translated by
`z` with the same clocks, its wall heights by `k s`, and its environment by `z` (the
`PilotReplacement` lemmas). The selected code is covariant at every sample, with the same
relative code, the same wall occurrences and a translated vertex list
(`PilotOutput.SelectedShift`); a selected walk is determined by its support, so the selected
links are translated (`primaryRoute_reindex`). By `CrossingShift.lean` the cut vertices, both
candidates and their costs then correspond, and so does the tie-rule walk
(`selectedPrimary_reindex`). When every cut vertex lies in its slot region and every selected walk
in its slot's edges, at `ω` and at `θ ω`, the bounded vertices and paths are the actual ones
(`primaryPieces_slotShift_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Deterministic.Slots AhlbergHoffman.Strict.R415.Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The primary walls and offsets -/

theorem walls_reindex (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (i₁ i : ℤ) (hi : i₁ = i + k)
    (u : ℤ) :
    (Closure.Output.walls I o ω i₁).1.1 u =
      (Closure.Output.walls I o (Recipes.Output.slotShift I o k ω) i).1.1 u + k • I.periods o := by
  subst hi
  simp only [Closure.Output.walls, Closure.Improvement.primaryWall]
  rw [PilotReplacement.wall_primary_slotShift I o k i ω]
  simp only [P1.translateRoad, neg_add_cancel_right]

theorem walls_clock (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (i₁ i : ℤ) (hi : i₁ = i + k) :
    (Closure.Output.walls I o ω i₁).1.2 =
      (Closure.Output.walls I o (Recipes.Output.slotShift I o k ω) i).1.2 := by
  subst hi
  simp only [Closure.Output.walls, Closure.Improvement.primaryWall]
  rw [PilotReplacement.wall_primary_slotShift I o k i ω]
  rfl

theorem offsets_reindex (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (i₁ i : ℤ)
    (hi : i₁ = i + k) :
    Closure.Output.offsets I o ω i₁ =
      Closure.Output.offsets I o (Recipes.Output.slotShift I o k ω) i +
        (k : ℝ) * Recipes.Primary.slope I := by
  subst hi
  exact PilotReplacement.wallHeight_primary_slotShift I o k i ω

/-! ### The selected primary links -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The selected primary links are translated**: the same wall occurrences and translated
walks, or absent on both sides. -/
theorem primaryRoute_reindex (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (i₁ i : ℤ)
    (hi : i₁ = i + k) :
    (Closure.Output.primaryRoute hPF hp hMoment hμ I o i₁ ω = none ∧
        Closure.Output.primaryRoute hPF hp hMoment hμ I o i
          (Recipes.Output.slotShift I o k ω) = none) ∨
      ∃ a b P P', Closure.Output.primaryRoute hPF hp hMoment hμ I o i₁ ω = some ((a, b), P) ∧
        Closure.Output.primaryRoute hPF hp hMoment hμ I o i
          (Recipes.Output.slotShift I o k ω) = some ((a, b), P') ∧
        WalkShift P.walk P'.walk (k • I.periods o) := by
  subst hi
  have hkey : PilotOutput.keyShift I o k (Closure.Improvement.primaryKey o) =
      Closure.Improvement.primaryKey o :=
    Recipes.Output.transitionKeyShift_global WorldKind.primary (by decide) o 0 _
  have ho : Gauges.orientation (Closure.Improvement.primaryKey o) = o :=
    Gauges.orientation_worldKey _ _ _
  have ho' : Gauges.orientation (PilotOutput.keyShift I o k (Closure.Improvement.primaryKey o)) = o := by
    rw [hkey]; exact ho
  have horigin : Gauges.origin (PilotOutput.keyShift I o k (Closure.Improvement.primaryKey o)) =
      Gauges.origin (Closure.Improvement.primaryKey o) + (k - k) • I.periods o := by
    rw [hkey, sub_self, zero_smul, add_zero]
  have hkind : (PilotOutput.keyShift I o k (Closure.Improvement.primaryKey o)).1 =
      (Closure.Improvement.primaryKey o).1 := by
    rw [hkey]
  have hrow : Recipes.Primary.primaryRow I i + (I.plan.g.s : ℝ) * k =
      Recipes.Primary.primaryRow I (i + k) := by
    rw [← PilotReplacement.primaryRow_add I i k]
    ring
  have hsel := PilotOutput.selectedCode_slotShift I o k k ho ho' horigin hkind hPF hp hMoment hμ i
    (Recipes.Primary.primaryRow I i) ω
  rw [hkey, hrow] at hsel
  have helig : ∀ κ, Closure.Output.VertexEligible I (Closure.Improvement.primaryKey o) i
      (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) κ ↔
      Closure.Output.VertexEligible I (Closure.Improvement.primaryKey o) (i + k)
        (Recipes.Primary.primaryRow I (i + k)) ω κ := by
    intro κ
    have h := PilotOutput.vertexEligible_slotShift I o k k ho ho' horigin hkind i
      (Recipes.Primary.primaryRow I i) ω κ
    rwa [hkey, hrow] at h
  have habs : ∀ κ, Closure.Output.absCode I (Closure.Improvement.primaryKey o) i
      (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) κ =
      ((Closure.Output.absCode I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω κ).1,
        (Closure.Output.absCode I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω κ).2.1,
        (Closure.Output.absCode I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω κ).2.2.map (· + -(k • I.periods o))) := by
    intro κ
    have h := PilotOutput.absCode_slotShift I o k k ho ho' horigin hkind i
      (Recipes.Primary.primaryRow I i) ω κ
    rwa [hkey, hrow] at h
  unfold Closure.Output.primaryRoute Closure.Output.selectedLink
  rw [hsel]
  rcases Closure.Output.selectedCode hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) (i + k)
      (Recipes.Primary.primaryRow I (i + k)) ω with _ | κ
  · exact Or.inl ⟨rfl, rfl⟩
  simp only [Option.bind_some]
  by_cases he : Closure.Output.VertexEligible I (Closure.Improvement.primaryKey o) (i + k)
      (Recipes.Primary.primaryRow I (i + k)) ω κ
  · have he' := (helig κ).mpr he
    rw [dite_eq_left he, dite_eq_left he']
    have hpair : ((Closure.Output.absCode I (Closure.Improvement.primaryKey o) i
          (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) κ).1,
        (Closure.Output.absCode I (Closure.Improvement.primaryKey o) i
          (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) κ).2.1) =
        ((Closure.Output.absCode I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω κ).1,
        (Closure.Output.absCode I (Closure.Improvement.primaryKey o) (i + k)
          (Recipes.Primary.primaryRow I (i + k)) ω κ).2.1) := by
      rw [habs κ]
    refine Or.inr ⟨_, _, _, _, rfl, by rw [hpair], ?_⟩
    apply walkShift_of_support
    rw [he.choose_spec.choose_spec.1, he'.choose_spec.choose_spec.1, habs κ, List.map_map]
    conv_lhs => rw [← List.map_id (Closure.Output.absCode I (Closure.Improvement.primaryKey o) (i + k)
      (Recipes.Primary.primaryRow I (i + k)) ω κ).2.2]
    congr 1
    funext v
    simp only [Function.comp_apply, id, neg_add_cancel_right]
  · have he' : ¬Closure.Output.VertexEligible I (Closure.Improvement.primaryKey o) i
        (Recipes.Primary.primaryRow I i) (Recipes.Output.slotShift I o k ω) κ :=
      fun h => he ((helig κ).mp h)
    exact Or.inl ⟨dite_eq_right he, dite_eq_right he'⟩

/-! ### The tie-rule walk -/

section Shift

variable (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (m : ℤ)
  (hv : ∀ i, (Closure.Improvement.baselineRoad I o ω).1.1 (i + m) =
    (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω)).1.1 i +
      k • I.periods o)
  (hc : ∀ t : ℝ, (Closure.Improvement.baselineRoad I o ω).1.2 (t + m) =
    (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω)).1.2 t + k)
include hv hc

/-- The cut vertices are translated. -/
theorem cutVertex_reindex (j : ℤ) :
    Closure.Output.cutVertex I o (j + k) ω =
      Closure.Output.cutVertex I o j (Recipes.Output.slotShift I o k ω) + k • I.periods o :=
  totalPrimaryVertex_reindex (R := Closure.Improvement.baselineRoad I o ω)
    (R' := Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω))
    (W := Closure.Output.walls I o ω)
    (W' := Closure.Output.walls I o (Recipes.Output.slotShift I o k ω))
    (o := Closure.Output.offsets I o ω)
    (o' := Closure.Output.offsets I o (Recipes.Output.slotShift I o k ω)) m k (k • I.periods o)
    (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I) hv hc
    (fun i₁ i hi u => walls_reindex I o k ω i₁ i hi u) (fun i₁ i hi => walls_clock I o k ω i₁ i hi)
    (fun i₁ i hi => offsets_reindex I o k ω i₁ i hi) (j + k) j rfl

/-- **The tie-rule walks are translated.** -/
theorem selectedPrimary_reindex (i₁ i : ℤ) (hi : i₁ = i + k) :
    WalkShift (Closure.Output.selectedPrimary hPF hp hMoment hμ I o i₁ ω)
      (Closure.Output.selectedPrimary hPF hp hMoment hμ I o i (Recipes.Output.slotShift I o k ω))
      (k • I.periods o) := by
  have hb : WalkShift (Closure.Output.baselinePiece I o i₁ ω)
      (Closure.Output.baselinePiece I o i (Recipes.Output.slotShift I o k ω)) (k • I.periods o) :=
    walkShift_totalPrimaryBaseline (R := Closure.Improvement.baselineRoad I o ω)
      (R' := Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω))
      (W := Closure.Output.walls I o ω)
      (W' := Closure.Output.walls I o (Recipes.Output.slotShift I o k ω))
      (o := Closure.Output.offsets I o ω)
      (o' := Closure.Output.offsets I o (Recipes.Output.slotShift I o k ω)) m k (k • I.periods o)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Recipes.Output.two_cutRadius_lt_one I) hv hc
      (fun i₁ i hi u => walls_reindex I o k ω i₁ i hi u)
      (fun i₁ i hi => walls_clock I o k ω i₁ i hi)
      (fun i₁ i hi => offsets_reindex I o k ω i₁ i hi) i₁ i hi
  have hx : WalkShift (Closure.Output.crossingPiece hPF hp hMoment hμ I o i₁ ω)
      (Closure.Output.crossingPiece hPF hp hMoment hμ I o i (Recipes.Output.slotShift I o k ω))
      (k • I.periods o) :=
    walkShift_totalPrimaryCrossing (R := Closure.Improvement.baselineRoad I o ω)
      (R' := Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω))
      (W := Closure.Output.walls I o ω)
      (W' := Closure.Output.walls I o (Recipes.Output.slotShift I o k ω))
      (o := Closure.Output.offsets I o ω)
      (o' := Closure.Output.offsets I o (Recipes.Output.slotShift I o k ω)) m k (k • I.periods o)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Recipes.Output.two_cutRadius_lt_one I) hv hc
      (fun i₁ i hi u => walls_reindex I o k ω i₁ i hi u)
      (fun i₁ i hi => walls_clock I o k ω i₁ i hi)
      (fun i₁ i hi => offsets_reindex I o k ω i₁ i hi) i₁ i hi _ _
      (primaryRoute_reindex hPF hp hMoment hμ I o k ω i₁ i hi)
  have henv := PilotReplacement.primaryEnvironment_slotShift I o k ω
  have cb : walkCost (Closure.Improvement.primaryEnvironment I o ω)
      (Closure.Output.baselinePiece I o i₁ ω) =
      walkCost (Closure.Improvement.primaryEnvironment I o (Recipes.Output.slotShift I o k ω))
        (Closure.Output.baselinePiece I o i (Recipes.Output.slotShift I o k ω)) := by
    rw [henv]
    exact walkCost_of_walkShift _ hb
  have cx : walkCost (Closure.Improvement.primaryEnvironment I o ω)
      (Closure.Output.crossingPiece hPF hp hMoment hμ I o i₁ ω) =
      walkCost (Closure.Improvement.primaryEnvironment I o (Recipes.Output.slotShift I o k ω))
        (Closure.Output.crossingPiece hPF hp hMoment hμ I o i
          (Recipes.Output.slotShift I o k ω)) := by
    rw [henv]
    exact walkCost_of_walkShift _ hx
  unfold Closure.Output.selectedPrimary selectPrimary
  rw [cb, cx]
  split_ifs
  · exact hb
  · exact hx

/-- **The primary pieces under the slot shift**: when every cut vertex lies in its slot region and
every selected walk in its slot's edges, at `ω` and at the shifted sample, the bounded primary
vertices and paths are translated. -/
theorem primaryPieces_slotShift_of
    (hgood : ∀ j : ℤ, Closure.Output.cutVertex I o j ω ∈ Recipes.Output.slotRegion I o j ∧
      ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω).darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j)
    (hgood' : ∀ j : ℤ,
      Closure.Output.cutVertex I o j (Recipes.Output.slotShift I o k ω) ∈
          Recipes.Output.slotRegion I o j ∧
        ∀ d ∈ (Closure.Output.selectedPrimary hPF hp hMoment hμ I o j
            (Recipes.Output.slotShift I o k ω)).darts,
          (⟨d.edge, d.edge_mem⟩ : Edge) ∈ Recipes.Output.slotEdges I o j) :
    (∀ j : ℤ, (Closure.Output.primaryVertex I o (j + k) ω).val =
        (Closure.Output.primaryVertex I o j (Recipes.Output.slotShift I o k ω)).val +
          k • I.periods o) ∧
      ∀ j : ℤ, WalkShift
        (Closure.Output.primaryPath hPF hp hMoment hμ I o (j + k) ω)
        (Closure.Output.primaryPath hPF hp hMoment hμ I o j (Recipes.Output.slotShift I o k ω))
        (k • I.periods o) := by
  have hpv : ∀ (ω' : I.Ω) (j : ℤ),
      Closure.Output.cutVertex I o j ω' ∈ Recipes.Output.slotRegion I o j →
        (Closure.Output.primaryVertex I o j ω').val = Closure.Output.cutVertex I o j ω' :=
    fun ω' j h => boundedVertex_eq _ _ _ h
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [hpv ω (j + k) (hgood (j + k)).1, hpv _ j (hgood' j).1]
    exact cutVertex_reindex I o k ω m hv hc j
  · have e1 := boundedSlotPath_agrees (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
      (Recipes.Output.slotEdges I o) (fun _ u v => latticeSegment u.val v.val)
      (fun j => Closure.Output.cutVertex I o j ω)
      (fun j => ⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o j ω⟩) (j + k)
      (hgood (j + k)).1 (hgood (j + k + 1)).1 ⟨rfl, rfl, (hgood (j + k)).2⟩
    have e2 := boundedSlotPath_agrees (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
      (Recipes.Output.slotEdges I o) (fun _ u v => latticeSegment u.val v.val)
      (fun j => Closure.Output.cutVertex I o j (Recipes.Output.slotShift I o k ω))
      (fun j => ⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o j
        (Recipes.Output.slotShift I o k ω)⟩) j
      (hgood' j).1 (hgood' (j + 1)).1 ⟨rfl, rfl, (hgood' j).2⟩
    exact (((walkShift_of_eq e1.2.2).trans
      (selectedPrimary_reindex hPF hp hMoment hμ I o k ω m hv hc (j + k) j rfl)).trans
      (walkShift_of_eq e2.2.2).symm).congr_shift (by simp)

end Shift

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
