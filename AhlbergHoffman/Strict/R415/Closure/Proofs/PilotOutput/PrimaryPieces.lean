/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.Routes
import Mathlib.Tactic

/-! # Measurability of the aligned primary walks

The baseline candidate is a forward portion of the baseline between two measurable total cuts.
The crossing candidate is read through its endpoints and support (`pathData`): either the
baseline, or, when both cut windows are nonempty and the selected link passes the attachment
tests, the left forward wall arm, the link and the right forward wall arm; each test and each
piece is a measurable function of the selected link (fibre-measurable, `Routes.lean`) and of
the canonical window pairs (`Recipes.Primary.meetPair`). The tie rule compares two measurable
physical costs, and the bounded primary walk is a deterministic function of the two cut
vertices and the selected walk.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

/-! ### The total crossing through its observable (deterministic) -/

theorem pathData_totalPrimaryBaseline (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (o : ℤ → ℝ) (hε : 2 * ε < 1) (i : ℤ) :
    pathData ⟨_, _, Deterministic.Slots.totalPrimaryBaseline R W s ε δ o hε i⟩ =
      forwardData R (Deterministic.Slots.primaryCutOccurrence R (W i) i s (o i) ε δ)
        (Deterministic.Slots.primaryCutOccurrence R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ) :=
  pathData_forwardPortion R _ _ _

/-- The attachment tests of the total crossing, with the canonical window pairs read through
`meetPair`. -/
def CrossingOK (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (s ε δ : ℝ) (o : ℤ → ℝ)
    (i a b : ℤ) (p : SIPath) : Prop :=
  (∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - o i - δ) (i * s - o i + δ)
      (R, W i) l r) ∧
    (∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ) (R, W (i + 1)) l r) ∧
    p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧
    (Recipes.Primary.meetPair R (W i) ((i : ℝ) - ε) (i + ε) (i * s - o i - δ)
      (i * s - o i + δ)).2 ≤ a ∧
    b ≤ (Recipes.Primary.meetPair R (W (i + 1)) ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)).2

/-- The observable of the attached crossing. -/
def crossingData (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (s ε δ : ℝ) (o : ℤ → ℝ)
    (i a b : ℤ) (p : SIPath) : (ℤ × ℤ) × (ℤ × ℤ) × List (ℤ × ℤ) :=
  (R.1.1 (Deterministic.Slots.primaryCutOccurrence R (W i) i s (o i) ε δ),
    R.1.1 (Deterministic.Slots.primaryCutOccurrence R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ),
    ((forwardData (W i) (Recipes.Primary.meetPair R (W i) ((i : ℝ) - ε) (i + ε)
        (i * s - o i - δ) (i * s - o i + δ)).2 a).2.2 ++ p.walk.support.tail) ++
      (forwardData (W (i + 1)) b (Recipes.Primary.meetPair R (W (i + 1)) ((i + 1 : ℤ) - ε)
        ((i + 1 : ℤ) + ε) ((i + 1 : ℤ) * s - o (i + 1) - δ)
        ((i + 1 : ℤ) * s - o (i + 1) + δ)).2).2.2.tail)

theorem pathData_totalPrimaryCrossing (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (o : ℤ → ℝ) (hε : 2 * ε < 1) (i a b : ℤ) (p : SIPath) :
    pathData ⟨_, _, Deterministic.Slots.totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p))⟩ =
      if CrossingOK R W s ε δ o i a b p then crossingData R W s ε δ o i a b p
      else forwardData R (Deterministic.Slots.primaryCutOccurrence R (W i) i s (o i) ε δ)
        (Deterministic.Slots.primaryCutOccurrence R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ) := by
  unfold Deterministic.Slots.totalPrimaryCrossing
  dsimp only
  by_cases h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - o i - δ)
      (i * s - o i + δ) (R, W i) l r
  · rw [dite_eq_left h₀]
    by_cases h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
        ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ) (R, W (i + 1)) l r
    · rw [dite_eq_left h₁]
      have hl : (Recipes.Primary.meetPair R (W i) ((i : ℝ) - ε) (i + ε) (i * s - o i - δ)
          (i * s - o i + δ)).2 = (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 := by
        unfold Recipes.Primary.meetPair
        rw [dite_eq_left h₀]
      have hr : (Recipes.Primary.meetPair R (W (i + 1)) ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
          ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)).2 =
          (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2 := by
        unfold Recipes.Primary.meetPair
        rw [dite_eq_left h₁]
      by_cases ht : p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧
          (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 ≤ a ∧
          b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2
      · rw [dite_eq_left ht, ite_eq_left ⟨h₀, h₁, ht.1, ht.2.1, hl ▸ ht.2.2.1, hr ▸ ht.2.2.2⟩]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        refine (SimpleGraph.Walk.support_copy _ _ _).trans ?_
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
          SimpleGraph.Walk.support_copy, support_forwardPortion, support_forwardPortion]
        simp only [crossingData, forwardData, hl, hr]
      · rw [dite_eq_right ht, ite_eq_right (fun hc => ht ⟨hc.2.2.1, hc.2.2.2.1,
          hl ▸ hc.2.2.2.2.1, hr ▸ hc.2.2.2.2.2⟩)]
        exact pathData_totalPrimaryBaseline R W s ε δ o hε i
    · rw [dite_eq_right h₁, ite_eq_right (fun hc => h₁ hc.2.1)]
      exact pathData_totalPrimaryBaseline R W s ε δ o hε i
  · rw [dite_eq_right h₀, ite_eq_right (fun hc => h₀ hc.1)]
    exact pathData_totalPrimaryBaseline R W s ε δ o hε i

/-! ### Measurability on the world -/

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem measurable_offsets (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (fun ω => Closure.Output.offsets I o ω i) :=
  measurable_wallHeight I _ i

theorem measurableSet_windowExists {Ω : Type*} [MeasurableSpace Ω] {R W : Ω → ParametrizedWalk}
    (hR : Measurable R) (hW : Measurable W) (a b : ℝ) {c d : Ω → ℝ} (hc : Measurable c)
    (hd : Measurable d) :
    MeasurableSet {ω | ∃ l r, P1.windowMeeting a b (c ω) (d ω) (R ω, W ω) l r} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun r =>
    Recipes.Primary.measurableSet_windowMeeting' hR hW measurable_const measurable_const hc hd l r

theorem fiberMeasurable_baselinePiece (I : Run P p S) (o : Fin 2) (i : ℤ) :
    FiberMeasurable (fun ω => (⟨_, _, Closure.Output.baselinePiece I o i ω⟩ : SIPath)) := by
  intro P
  have he : {ω | (⟨_, _, Closure.Output.baselinePiece I o i ω⟩ : SIPath) = P} =
      {ω | forwardData (Closure.Improvement.baselineRoad I o ω) (Closure.Output.totalCut I o i ω)
        (Closure.Output.totalCut I o (i + 1) ω) = pathData P} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← pathData_injective.eq_iff]
    exact iff_of_eq (congrArg (· = pathData P) (pathData_totalPrimaryBaseline _ _ _ _ _ _ _ i))
  rw [he]
  exact fiberMeasurable_forwardData (measurable_baselineRoad I o) (measurable_totalCut I o i)
    (measurable_totalCut I o (i + 1)) _

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem fiberMeasurable_crossingPiece (I : Run P p S) (o : Fin 2) (i : ℤ) :
    FiberMeasurable (fun ω =>
      (⟨_, _, Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω⟩ : SIPath)) := by
  have hR := measurable_baselineRoad I o
  have hW (k : ℤ) := measurable_wall I (Closure.Improvement.primaryKey o) k
  have hoff (k : ℤ) := measurable_offsets I o k
  refine (fiberMeasurable_selectedLink hPF hp hMoment hμ I (Closure.Improvement.primaryKey o) i
    (Recipes.Primary.primaryRow I i)).select
    (g := fun q ω => (⟨_, _, Deterministic.Slots.totalPrimaryCrossing
      (Closure.Improvement.baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i q⟩ : SIPath))
    fun q => ?_
  rcases q with _ | ⟨⟨a, b⟩, P₀⟩
  · exact fiberMeasurable_baselinePiece I o i
  · intro Q
    have he : {ω | (⟨_, _, Deterministic.Slots.totalPrimaryCrossing
        (Closure.Improvement.baselineRoad I o ω) (Closure.Output.walls I o ω)
        (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
        (Closure.Output.offsets I o ω) (Recipes.Output.two_cutRadius_lt_one I) i
        (some ((a, b), P₀))⟩ : SIPath) = Q} =
        {ω | (if CrossingOK (Closure.Improvement.baselineRoad I o ω) (Closure.Output.walls I o ω)
            (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
            (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀
          then crossingData (Closure.Improvement.baselineRoad I o ω) (Closure.Output.walls I o ω)
            (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
            (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀
          else forwardData (Closure.Improvement.baselineRoad I o ω)
            (Closure.Output.totalCut I o i ω) (Closure.Output.totalCut I o (i + 1) ω)) =
          pathData Q} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [← pathData_injective.eq_iff, pathData_totalPrimaryCrossing]
      rfl
    rw [he]
    -- the window parameters
    have hc (k : ℤ) : Measurable fun ω => (k : ℝ) * Recipes.Primary.slope I -
        Closure.Output.offsets I o ω k - Recipes.Primary.heightRadius I :=
      (measurable_const.sub (hoff k)).sub measurable_const
    have hd (k : ℤ) : Measurable fun ω => (k : ℝ) * Recipes.Primary.slope I -
        Closure.Output.offsets I o ω k + Recipes.Primary.heightRadius I :=
      (measurable_const.sub (hoff k)).add measurable_const
    have hm (k : ℤ) := Recipes.Primary.measurable_meetPair hR (hW k)
      (measurable_const (a := (k : ℝ) - Recipes.Primary.cutRadius I))
      (measurable_const (a := (k : ℝ) + Recipes.Primary.cutRadius I)) (hc k) (hd k)
    have hok : MeasurableSet {ω | CrossingOK (Closure.Improvement.baselineRoad I o ω)
        (Closure.Output.walls I o ω) (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
        (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀} := by
      simp only [CrossingOK, Set.ofPred_and]
      refine (measurableSet_windowExists hR (hW i) _ _ (hc i) (hd i)).inter
        ((measurableSet_windowExists hR (hW (i + 1)) _ _ (hc (i + 1)) (hd (i + 1))).inter
          ((measurableSet_eq_fun measurable_const
            (Recipes.Primary.measurable_vertex (hW i) measurable_const)).inter
          ((measurableSet_eq_fun measurable_const
            (Recipes.Primary.measurable_vertex (hW (i + 1)) measurable_const)).inter
          ((measurableSet_le_int (hm i).snd measurable_const).inter
            (measurableSet_le_int measurable_const (hm (i + 1)).snd)))))
    have hX : FiberMeasurable fun ω => crossingData (Closure.Improvement.baselineRoad I o ω)
        (Closure.Output.walls I o ω) (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I)
        (Recipes.Primary.heightRadius I) (Closure.Output.offsets I o ω) i a b P₀ := by
      have h1 := fiberMeasurable_forwardData (hW i) (hm i).snd (measurable_const (a := a))
      have h2 := fiberMeasurable_forwardData (hW (i + 1)) (measurable_const (a := b))
        (hm (i + 1)).snd
      exact (FiberMeasurable.of_measurable (measurable_cutVertex I o i)).prodMk
        ((FiberMeasurable.of_measurable (measurable_cutVertex I o (i + 1))).prodMk
          ((h1.prodMk h2).comp fun x => (x.1.2.2 ++ P₀.walk.support.tail) ++ x.2.2.2.tail))
    exact (FiberMeasurable.ite hok hX
      (fiberMeasurable_forwardData hR (measurable_totalCut I o i)
        (measurable_totalCut I o (i + 1)))) _

theorem fiberMeasurable_selectedPrimary (I : Run P p S) (o : Fin 2) (i : ℤ) :
    FiberMeasurable (fun ω =>
      (⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω⟩ : SIPath)) := by
  have he : Measurable (Closure.Improvement.primaryEnvironment I o) :=
    World.measurable_environment _ _
  have hcost {f : I.Ω → SIPath} (hf : FiberMeasurable f) :
      Measurable fun ω => Recipes.Primary.listCost (Closure.Improvement.primaryEnvironment I o ω)
        (f ω).walk.support :=
    hf.measurable_select (g := fun P ω => Recipes.Primary.listCost
      (Closure.Improvement.primaryEnvironment I o ω) P.walk.support)
      fun P => Recipes.Primary.measurable_listCost he _
  have hB := hcost (fiberMeasurable_baselinePiece I o i)
  have hL := hcost (fiberMeasurable_crossingPiece hPF hp hMoment hμ I o i)
  have hfun : (fun ω => (⟨_, _, Closure.Output.selectedPrimary hPF hp hMoment hμ I o i ω⟩ :
      SIPath)) = fun ω => if Recipes.Primary.listCost
          (Closure.Improvement.primaryEnvironment I o ω)
          (Closure.Output.baselinePiece I o i ω).support ≤
        Recipes.Primary.listCost (Closure.Improvement.primaryEnvironment I o ω)
          (Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω).support
      then (⟨_, _, Closure.Output.baselinePiece I o i ω⟩ : SIPath)
      else ⟨_, _, Closure.Output.crossingPiece hPF hp hMoment hμ I o i ω⟩ := by
    funext ω
    unfold Closure.Output.selectedPrimary Deterministic.Slots.selectPrimary
    rw [Recipes.Primary.walkCost_eq_listCost, Recipes.Primary.walkCost_eq_listCost]
    split_ifs <;> rfl
  rw [hfun]
  exact FiberMeasurable.ite (measurableSet_le hB hL) (fiberMeasurable_baselinePiece I o i)
    (fiberMeasurable_crossingPiece hPF hp hMoment hμ I o i)

/-- The bounded primary walk as a deterministic function of the two cut vertices and the
selected walk. -/
def boundedPrimary (I : Run P p S) (o : Fin 2) (i : ℤ) (x : (ℤ × ℤ) × (ℤ × ℤ) × SIPath) :
    SIPath :=
  ⟨_, _, Deterministic.Slots.boundedCandidate (Recipes.Output.slotEdges I o i)
    (Deterministic.Slots.boundedVertex (Recipes.Output.slotRegion I o i)
      (Recipes.Output.slotAnchor I o i) x.1).val
    (Deterministic.Slots.boundedVertex (Recipes.Output.slotRegion I o (i + 1))
      (Recipes.Output.slotAnchor I o (i + 1)) x.2.1).val
    (Deterministic.Slots.latticeSegment _ _) x.2.2⟩

theorem fiberMeasurable_primaryPath (I : Run P p S) (o : Fin 2) (i : ℤ) :
    FiberMeasurable (fun ω =>
      (⟨_, _, Closure.Output.primaryPath hPF hp hMoment hμ I o i ω⟩ : SIPath)) :=
  ((FiberMeasurable.of_measurable (measurable_cutVertex I o i)).prodMk
    ((FiberMeasurable.of_measurable (measurable_cutVertex I o (i + 1))).prodMk
      (fiberMeasurable_selectedPrimary hPF hp hMoment hμ I o i))).comp (boundedPrimary I o i)

/-- **U5, proved.** The bounded primary vertices and walks are measurable. -/
theorem primaryPieces_measurable (I : Run P p S) (o : Fin 2) (j : ℤ) :
    Measurable (fun ω => (Closure.Output.pieces hPF hp hMoment hμ I o ω).vertex j) ∧
      Measurable (fun ω => ((Closure.Output.pieces hPF hp hMoment hμ I o ω).primary j).length) ∧
      ∀ m : ℕ, Measurable (fun ω =>
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).primary j).getVert m) :=
  ⟨measurable_primaryVertex I o j,
    ((fiberMeasurable_primaryPath hPF hp hMoment hμ I o j).comp fun P => P.walk.length).measurable,
    fun m => ((fiberMeasurable_primaryPath hPF hp hMoment hμ I o j).comp
      fun P => P.walk.getVert m).measurable⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
