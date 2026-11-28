/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary
public import AhlbergHoffman.Strict.R415.P1.Coding.Records
public import AhlbergHoffman.Strict.Roads.Measurable
import Mathlib.MeasureTheory.Function.Floor

/-! # Measurability of the primary slot fields on the common world

Local optimizations and selectors are measurable from their local inputs. All maps are
functions on `I.Ω` with its product sigma-algebra. Phase-dependent wall shifts and window
bounds take finitely many values, and are handled by a countable selector
(`measurable_select`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

/-! ### Generic measurability on an arbitrary measurable space -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability through a countable discrete selector. -/
theorem measurable_select {β α : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace α] {φ : Ω → β} (hφ : Measurable φ)
    {F : β → Ω → α} (hF : ∀ b, Measurable (F b)) : Measurable (fun ω => F (φ ω) ω) :=
  (measurable_from_prod_countable_right (f := fun q : β × Ω => F q.1 q.2) hF).comp
    (hφ.prodMk measurable_id)

variable {R : Ω → ParametrizedWalk}

theorem measurable_vertex (hR : Measurable R) {k : Ω → ℤ} (hk : Measurable k) :
    Measurable (fun ω => (R ω).1.1 (k ω)) :=
  P1.measurable_vertex_eval.comp (hR.prodMk hk)

theorem measurable_clock (hR : Measurable R) {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => (R ω).1.2 (u ω)) :=
  P1.measurable_clock_joint.comp (hR.prodMk hu)

/-- The face functional at a walk point, through its two vertex values. -/
theorem measurable_form_walkPoint (h : Plane →L[ℝ] ℝ) (hR : Measurable R) {u : Ω → ℝ}
    (hu : Measurable u) : Measurable (fun ω => h (walkPoint (R ω) (u ω))) := by
  have hfl : Measurable (fun ω => ⌊u ω⌋) := Int.measurable_floor.comp hu
  have hc : Measurable (fun ω => u ω - ((⌊u ω⌋ : ℤ) : ℝ)) :=
    hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hfl)
  have hv (k : Ω → ℤ) (hk : Measurable k) :
      Measurable (fun ω => h (toPlane ((R ω).1.1 (k ω)))) :=
    (measurable_of_countable (fun z : ℤ × ℤ => h (toPlane z))).comp (measurable_vertex hR hk)
  have he : (fun ω => h (walkPoint (R ω) (u ω))) = fun ω =>
      (1 - (u ω - ((⌊u ω⌋ : ℤ) : ℝ))) * h (toPlane ((R ω).1.1 ⌊u ω⌋)) +
        (u ω - ((⌊u ω⌋ : ℤ) : ℝ)) * h (toPlane ((R ω).1.1 (⌊u ω⌋ + 1))) := by
    funext ω
    simp only [walkPoint, map_add, map_smul, smul_eq_mul]
  rw [he]
  exact ((measurable_const.sub hc).mul (hv _ hfl)).add (hc.mul (hv _ (hfl.add_const 1)))

/-- The weight of a lattice step, zero for a non-edge. -/
def edgeWeight (c : Config) (x y : ℤ × ℤ) : ℝ :=
  if h : grid.Adj x y then (c ⟨s(x, y), h⟩ : ℝ) else 0

theorem measurable_edgeWeight {e : Ω → Config} (he : Measurable e) {x y : Ω → ℤ × ℤ}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => edgeWeight (e ω) (x ω) (y ω)) := by
  refine measurable_select (φ := fun ω => (x ω, y ω)) (hx.prodMk hy)
    (F := fun q ω => edgeWeight (e ω) q.1 q.2) (fun q => ?_)
  unfold edgeWeight
  split_ifs with h
  · exact measurable_coe_nnreal_real.comp ((measurable_pi_apply _).comp he)
  · exact measurable_const

theorem costPrimitive_eq (c : Config) (R : ParametrizedWalk) :
    Roads.costPrimitive c R =
      Roads.integerPrimitive (fun j => edgeWeight c (R.1.1 j) (R.1.1 (j + 1))) := by
  unfold Roads.costPrimitive
  congr 1
  funext j
  simp only [edgeWeight, R.2.1 j, dite_true]

theorem measurable_costPrimitive {e : Ω → Config} (he : Measurable e) (hR : Measurable R)
    {k : Ω → ℤ} (hk : Measurable k) :
    Measurable (fun ω => Roads.costPrimitive (e ω) (R ω) (k ω)) := by
  simp only [costPrimitive_eq]
  refine measurable_select hk (F := fun k ω => Roads.integerPrimitive
    (fun j => edgeWeight (e ω) ((R ω).1.1 j) ((R ω).1.1 (j + 1))) k) (fun k => ?_)
  have hw (j : ℤ) : Measurable (fun ω => edgeWeight (e ω) ((R ω).1.1 j) ((R ω).1.1 (j + 1))) :=
    measurable_edgeWeight he (measurable_vertex hR measurable_const)
      (measurable_vertex hR measurable_const)
  unfold Roads.integerPrimitive
  split_ifs
  · exact Finset.measurable_sum _ fun j _ => hw j
  · exact (Finset.measurable_sum _ fun j _ => hw j).neg

theorem measurable_interpolateSequence {f : Ω → ℤ → ℝ} (hf : ∀ k, Measurable (fun ω => f ω k))
    {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => Roads.interpolateSequence (f ω) (u ω)) := by
  have hfl : Measurable (fun ω => ⌊u ω⌋) := Int.measurable_floor.comp hu
  have hc : Measurable (fun ω => u ω - ((⌊u ω⌋ : ℤ) : ℝ)) :=
    hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hfl)
  have h0 : Measurable (fun ω => f ω ⌊u ω⌋) :=
    measurable_select hfl (F := fun k ω => f ω k) hf
  have h1 : Measurable (fun ω => f ω (⌊u ω⌋ + 1)) :=
    measurable_select hfl (F := fun k ω => f ω (k + 1)) (fun k => hf (k + 1))
  unfold Roads.interpolateSequence
  exact ((measurable_const.sub hc).mul h0).add (hc.mul h1)

theorem measurable_signedOccurrencePrimitive (h : Plane →L[ℝ] ℝ) {e : Ω → Config}
    (he : Measurable e) (hR : Measurable R) {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => P2.signedOccurrencePrimitive h (e ω) (R ω) (u ω)) := by
  unfold P2.signedOccurrencePrimitive
  exact (measurable_interpolateSequence
    (fun k => measurable_costPrimitive he hR measurable_const) hu).sub
    (measurable_form_walkPoint h hR hu)

theorem measurable_rawOccurrenceCost (h : Plane →L[ℝ] ℝ) {e : Ω → Config}
    (he : Measurable e) (hR : Measurable R) {u v : Ω → ℝ} (hu : Measurable u)
    (hv : Measurable v) :
    Measurable (fun ω => P2.rawOccurrenceCost h (e ω) (R ω) (u ω) (v ω)) :=
  (measurable_signedOccurrencePrimitive h he hR hv).sub
    (measurable_signedOccurrencePrimitive h he hR hu)

theorem measurable_cutParameter_int (hR : Measurable R) {k : Ω → ℤ} (hk : Measurable k) :
    Measurable (fun ω => cutParameter (R ω) (k ω)) :=
  measurable_select hk (F := fun k ω => cutParameter (R ω) (k : ℝ))
    (fun k => Roads.measurable_cutParameter (measurable_subtype_coe.comp hR) (k : ℝ))

theorem measurable_cutParameter_succ (hR : Measurable R) {k : Ω → ℤ} (hk : Measurable k) :
    Measurable (fun ω => cutParameter (R ω) ((k ω : ℝ) + 1)) := by
  have hh := measurable_cutParameter_int hR (hk.add_const 1)
  simpa only [Int.cast_add, Int.cast_one] using hh

/-- Selected values of a family of measurable sequences. -/
theorem measurable_seq {g : Ω → ℤ → ℝ} (hg : ∀ k, Measurable (fun ω => g ω k))
    {k : Ω → ℤ} (hk : Measurable k) : Measurable (fun ω => g ω (k ω)) :=
  measurable_select hk (F := fun k ω => g ω k) hg

theorem measurable_correctedPeriod (h : Plane →L[ℝ] ℝ) {e : Ω → Config} (he : Measurable e)
    (hR : Measurable R) {g : Ω → ℤ → ℝ} (hg : ∀ k, Measurable (fun ω => g ω k))
    {k : Ω → ℤ} (hk : Measurable k) :
    Measurable (fun ω => P2.correctedPeriod h (e ω) (R ω) (g ω) (k ω)) := by
  unfold P2.correctedPeriod
  exact ((measurable_rawOccurrenceCost h he hR (measurable_cutParameter_int hR hk)
    (measurable_cutParameter_succ hR hk)).sub
      (measurable_seq hg (hk.add_const 1))).add (measurable_seq hg hk)

theorem measurable_interpolatedGauge (h : Plane →L[ℝ] ℝ) {e : Ω → Config} (he : Measurable e)
    (hR : Measurable R) {g : Ω → ℤ → ℝ} (hg : ∀ k, Measurable (fun ω => g ω k))
    {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (fun ω => P2.interpolatedGauge h (e ω) (R ω) (g ω) (u ω)) := by
  have hk : Measurable (fun ω => ⌊(R ω).1.2 (u ω)⌋) :=
    Int.measurable_floor.comp (measurable_clock hR hu)
  unfold P2.interpolatedGauge P2.gaugeInPeriod
  exact ((measurable_seq hg hk).add (measurable_rawOccurrenceCost h he hR
    (measurable_cutParameter_int hR hk) hu)).sub
    (((measurable_clock hR hu).sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hk)).mul
      (measurable_correctedPeriod h he hR hg hk))

theorem measurable_correctedOccurrenceCost (h : Plane →L[ℝ] ℝ) {e : Ω → Config}
    (he : Measurable e) (hR : Measurable R) {g : Ω → ℤ → ℝ}
    (hg : ∀ k, Measurable (fun ω => g ω k)) {u v : Ω → ℝ} (hu : Measurable u)
    (hv : Measurable v) :
    Measurable (fun ω => correctedOccurrenceCost h (e ω) (R ω) (g ω) (u ω) (v ω)) := by
  unfold correctedOccurrenceCost
  exact ((measurable_rawOccurrenceCost h he hR hu hv).sub
    (measurable_interpolatedGauge h he hR hg hv)).add (measurable_interpolatedGauge h he hR hg hu)

theorem measurableSet_windowMeeting' {W : Ω → ParametrizedWalk} (hR : Measurable R)
    (hW : Measurable W) {a b c d : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) (i j : ℤ) :
    MeasurableSet {ω | P1.windowMeeting (a ω) (b ω) (c ω) (d ω) (R ω, W ω) i j} := by
  have hRi : Measurable (fun ω => (R ω).1.2 (i : ℝ)) := measurable_clock hR measurable_const
  have hWj : Measurable (fun ω => (W ω).1.2 (j : ℝ)) := measurable_clock hW measurable_const
  simp only [P1.windowMeeting, Set.ofPred_and]
  exact (measurableSet_le ha hRi).inter ((measurableSet_le hRi hb).inter
    ((measurableSet_le hc hWj).inter ((measurableSet_le hWj hd).inter
      (measurableSet_eq_fun (measurable_vertex hR measurable_const)
        (measurable_vertex hW measurable_const)))))

theorem measurable_meetPair {W : Ω → ParametrizedWalk} (hR : Measurable R) (hW : Measurable W)
    {a b c d : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hd : Measurable d) :
    Measurable (fun ω => meetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω)) := by
  set E : Ω → ℤ → ℤ → Prop := fun ω i j => P1.windowMeeting (a ω) (b ω) (c ω) (d ω) (R ω, W ω) i j
  have hE : ∀ i j, MeasurableSet {ω | E ω i j} :=
    measurableSet_windowMeeting' hR hW ha hb hc hd
  have hex : MeasurableSet {ω | ∃ i j, E ω i j} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => hE i j
  apply measurable_to_countable'
  intro q
  have hpre : (fun ω => meetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω)) ⁻¹' {q} =
      ({ω | ∃ i j, E ω i j} ∩ {ω | P1.FirstPair (E ω) q.1 q.2}) ∪
        ({ω | ∃ i j, E ω i j}ᶜ ∩ {_ω | q = (0, 0)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases h : ∃ i j, E ω i j
    · have he : meetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω) =
          P1.canonicalWindowPair (a ω) (b ω) (c ω) (d ω) ⟨(R ω, W ω), h⟩ := by
        unfold meetPair
        simp only [E] at h
        simp only [h, dite_true]
      rw [he, P1.canonicalWindowPair_eq_iff]
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      rfl
    · have he : meetPair (R ω) (W ω) (a ω) (b ω) (c ω) (d ω) = (0, 0) := by
        unfold meetPair
        simp only [E] at h
        simp only [h, dite_false]
      rw [he]
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
      exact eq_comm
  rw [hpre]
  exact (hex.inter (P1.measurableSet_firstPair E hE q.1 q.2)).union
    (hex.compl.inter (MeasurableSet.const _))

end General

/-! ### The roads of the construction -/

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  (I : Run P p S)

/-! ### Cuts, centers, gauges and the two primary fields -/

end AhlbergHoffman.Strict.R415.Recipes.Primary

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}
  {I : Run P p S}

/-! ### The fixed label gauges are measurable -/

end AhlbergHoffman.Strict.R415.Recipes.Primary
