/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Network_CalibratedCost
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Selection_RecordFormula

/-! # Actual signed occurrence costs computed from a finite record

Full weights in the initial
cropped entry cancel between the two prefix sums. The retained interval
between eligible vertex occurrences is charged with its multiplicities.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology
open scoped Classical

namespace AhlbergHoffman.Strict.R415.P1

abbrev EntryLabel := (ℤ × ℤ) × (ℤ × ℤ)

instance : MeasurableSpace (List EntryLabel) := borel _
instance : BorelSpace (List EntryLabel) := ⟨rfl⟩

def labelWeight (ω : Config) (p : EntryLabel) : ℝ :=
  if h : grid.Adj p.1 p.2 then (ω ⟨s(p.1,p.2),h⟩ : ℝ) else 0

theorem measurable_labelWeight : Measurable (fun x : Config × EntryLabel => labelWeight x.1 x.2) := by
  apply measurable_from_prod_countable_left
  intro p
  by_cases hp : grid.Adj p.1 p.2
  · simp only [labelWeight,hp,dite_true]
    exact (measurable_pi_apply (⟨s(p.1,p.2),hp⟩ : Edge)).coe_nnreal_real
  · simp only [labelWeight,hp,dite_false]
    exact measurable_const

theorem continuous_list_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) : Continuous (List.map f) := by
  apply continuous_iff_continuousAt.mpr
  apply List.tendsto_nhds
  · exact tendsto_pure_nhds _ _
  · intro xs x ih
    exact (Filter.Tendsto.comp hf.continuousAt tendsto_fst).cons (Filter.Tendsto.comp ih tendsto_snd)

def entryLabels (xs : List RoadEntry) : List EntryLabel := xs.map Prod.fst

theorem measurable_entryLabels : Measurable entryLabels :=
  (continuous_list_map Prod.fst continuous_fst).measurable

def labelPrefixCost (ω : Config) (xs : List EntryLabel) (k : ℕ) : ℝ :=
  ((xs.take k).map (labelWeight ω)).sum

theorem measurable_labelPrefixCost :
    Measurable (fun x : Config × (List EntryLabel × ℕ) => labelPrefixCost x.1 x.2.1 x.2.2) := by
  have hf (xs : List EntryLabel) : Measurable (fun ω : Config => (xs.map (labelWeight ω)).sum) := by
    induction xs with
    | nil => exact measurable_const
    | cons p xs ih =>
      change Measurable (fun ω : Config => labelWeight ω p+(xs.map (labelWeight ω)).sum)
      exact (measurable_labelWeight.comp (measurable_id.prodMk (measurable_const (a := p)))).fun_add ih
  exact measurable_from_prod_countable_left (fun p => hf (p.1.take p.2))

def recordSignedCost (h : Plane →L[ℝ] ℝ) (ω : Config) (xs : List RoadEntry) (a b : ℤ) : ℝ :=
  labelPrefixCost ω (entryLabels xs) b.toNat-labelPrefixCost ω (entryLabels xs) a.toNat-
    h (toPlane (recordEntry xs b.toNat).1.1-toPlane (recordEntry xs a.toNat).1.1)

theorem measurable_recordSignedCost (h : Plane →L[ℝ] ℝ) :
    Measurable (fun x : (Config × List RoadEntry) × (ℤ × ℤ) =>
      recordSignedCost h x.1.1 x.1.2 x.2.1 x.2.2) := by
  have ha : Measurable (fun x : (Config × List RoadEntry) × (ℤ × ℤ) => x.2.1.toNat) :=
    (measurable_of_countable Int.toNat).comp (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun x : (Config × List RoadEntry) × (ℤ × ℤ) => x.2.2.toNat) :=
    (measurable_of_countable Int.toNat).comp (measurable_snd.comp measurable_snd)
  have he : Measurable (fun x : (Config × List RoadEntry) × (ℤ × ℤ) => entryLabels x.1.2) :=
    measurable_entryLabels.comp (measurable_snd.comp measurable_fst)
  have cost (k : (Config × List RoadEntry) × (ℤ × ℤ) → ℕ) (hk : Measurable k) :
      Measurable (fun x : (Config × List RoadEntry) × (ℤ × ℤ) => labelPrefixCost x.1.1 (entryLabels x.1.2) (k x)) :=
    measurable_labelPrefixCost.comp ((measurable_fst.comp measurable_fst).prodMk (he.prodMk hk))
  have lookup : Measurable (fun x : List RoadEntry × ℕ => recordEntry x.1 x.2) :=
    measurable_from_prod_countable_left measurable_recordEntry
  have vert (k : (Config × List RoadEntry) × (ℤ × ℤ) → ℕ) (hk : Measurable k) :
      Measurable (fun x : (Config × List RoadEntry) × (ℤ × ℤ) => toPlane (recordEntry x.1.2 (k x)).1.1) :=
    (measurable_of_countable toPlane).comp (measurable_fst.comp (measurable_fst.comp
      (lookup.comp ((measurable_snd.comp measurable_fst).prodMk hk))))
  exact ((cost _ hb).fun_sub (cost _ ha)).fun_sub
    (h.continuous.measurable.comp ((vert _ hb).fun_sub (vert _ ha)))

theorem labelPrefixCost_congr (ω ω' : Config) (xs : List EntryLabel) (k : ℕ)
    (h : ∀ p ∈ xs, labelWeight ω p = labelWeight ω' p) :
    labelPrefixCost ω xs k = labelPrefixCost ω' xs k := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact h p (List.mem_of_mem_take hp)

theorem recordSignedCost_congr (h : Plane →L[ℝ] ℝ) (ω ω' : Config) (xs : List RoadEntry)
    (a b : ℤ) (he : ∀ e ∈ xs, labelWeight ω e.1 = labelWeight ω' e.1) :
    recordSignedCost h ω xs a b = recordSignedCost h ω' xs a b := by
  have hl (p : EntryLabel) (hp : p ∈ entryLabels xs) : labelWeight ω p = labelWeight ω' p := by
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hp
    exact he e he'
  rw [recordSignedCost,recordSignedCost,labelPrefixCost_congr ω ω' _ _ hl,
    labelPrefixCost_congr ω ω' _ _ hl]

theorem recordEntry_labelWeight (ω : Config) (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (k : ℕ) (hk : k < (roadRecord R a b hab.le).2.length) :
    labelWeight ω (recordEntry (roadRecord R a b hab.le).2 k).1 =
      (ω ⟨s(R.1.1 (⌊cutParameter R a⌋+k),R.1.1 (⌊cutParameter R a⌋+k+1)),R.2.1 _⟩ : ℝ) := by
  rw [roadRecord_length R hab] at hk
  rw [recordEntry_roadRecord R hab k hk]
  change labelWeight ω (R.1.1 (⌊cutParameter R a⌋+k),R.1.1 (⌊cutParameter R a⌋+k+1)) = _
  exact dite_eq_left (R.2.1 _)

theorem labelPrefixCost_roadRecord (ω : Config) (R : ParametrizedWalk) {a b : ℝ} (hab : a < b)
    (k : ℕ) (hk : k ≤ (roadRecord R a b hab.le).2.length) :
    labelPrefixCost ω (entryLabels (roadRecord R a b hab.le).2) k =
      Roads.costPrimitive ω R (⌊cutParameter R a⌋+k)-Roads.costPrimitive ω R ⌊cutParameter R a⌋ := by
  induction k with
  | zero => simp only [labelPrefixCost,List.take_zero,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero,sub_self]
  | succ k ih =>
    have hk' : k < (roadRecord R a b hab.le).2.length := by omega
    have hlen : k < (entryLabels (roadRecord R a b hab.le).2).length := by
      simpa only [entryLabels,List.length_map] using hk'
    rw [labelPrefixCost,List.take_succ_eq_append_getElem hlen,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,entryLabels,List.getElem_map]
    change labelPrefixCost ω (entryLabels (roadRecord R a b hab.le).2) k+
      labelWeight ω ((roadRecord R a b hab.le).2[k]).1 = _
    rw [ih (by omega),← recordEntry_eq_getElem _ k hk',recordEntry_labelWeight ω R hab k hk']
    rw [show (⌊cutParameter R a⌋+(k+1 : ℕ) : ℤ) = (⌊cutParameter R a⌋+(k : ℤ))+1 by push_cast; omega]
    rw [Roads.costPrimitive,Roads.integerPrimitive_add_one]
    change Roads.costPrimitive ω R (⌊cutParameter R a⌋+k)-Roads.costPrimitive ω R ⌊cutParameter R a⌋+_ =
      (Roads.costPrimitive ω R (⌊cutParameter R a⌋+k)+_)-Roads.costPrimitive ω R ⌊cutParameter R a⌋
    ring

/-- The local prefix formula recovers the genuine signed raw cost exactly. -/
theorem recordSignedCost_roadRecord (h : Plane →L[ℝ] ℝ) (ω : Config)
    (R : ParametrizedWalk) {a b : ℝ} (hab : a < b) {A B C D : ℝ} (i j : ℤ)
    (hi : recordEligible A B (roadRecord R a b hab.le).2 i)
    (hj : recordEligible C D (roadRecord R a b hab.le).2 j) :
    recordSignedCost h ω (roadRecord R a b hab.le).2 i j =
      vertexSignedCost h ω R (i+⌊cutParameter R a⌋) (j+⌊cutParameter R a⌋) := by
  rw [recordSignedCost,labelPrefixCost_roadRecord ω R hab _ hj.2.1.le,
    labelPrefixCost_roadRecord ω R hab _ hi.2.1.le,record_vertex_eq R hab i hi,record_vertex_eq R hab j hj]
  rw [Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1]
  simp only [vertexSignedCost,add_comm]
  ring

end AhlbergHoffman.Strict.R415.P1
