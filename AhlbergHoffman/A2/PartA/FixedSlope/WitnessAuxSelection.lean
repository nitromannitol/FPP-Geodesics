/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Almost everywhere right inverses of continuous maps from Baire space

Finite-prefix projections are enclosed in measurable sets of the same measure,
intersected with their closures. Outside countably many null remainders, choosing
the first child produces a measurable branch. Continuity identifies its image.
-/

@[expose] public section

open MeasureTheory Filter Set Function TopologicalSpace
open scoped Topology

namespace AhlbergHoffman.A2.PartA.FixedWitness

variable {X : Type*}

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

private theorem child_exists (M : List ℕ → Set X) (s : List ℕ) (x : X) :
    ∃ k : ℕ, x ∉ ⋃ i : ℕ, M (i :: s) ∨ x ∈ M (k :: s) := by
  classical
  by_cases hx : x ∈ ⋃ i : ℕ, M (i :: s)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, Or.inr hi⟩
  · exact ⟨0, Or.inl hx⟩

private noncomputable def child (M : List ℕ → Set X) (s : List ℕ) (x : X) : ℕ := by
  classical
  exact Nat.find (child_exists M s x)

variable [MeasurableSpace X]

private theorem measurable_child (M : List ℕ → Set X)
    (hM : ∀ s, MeasurableSet (M s)) (s : List ℕ) : Measurable (child M s) := by
  classical
  exact measurable_find (child_exists M s) fun k =>
    ((MeasurableSet.iUnion fun i : ℕ => hM (i :: s)).compl).union (hM (k :: s))

omit [MeasurableSpace X] in
private theorem child_mem (M : List ℕ → Set X) (s : List ℕ) (x : X)
    (hx : x ∈ ⋃ i : ℕ, M (i :: s)) : x ∈ M (child M s x :: s) := by
  classical
  exact (Nat.find_spec (child_exists M s x)).resolve_left (not_not.mpr hx)

-- `PiNat.res` records the most recent coordinate first.
private noncomputable def codePrefix (M : List ℕ → Set X) (x : X) : ℕ → List ℕ
  | 0 => []
  | n + 1 => child M (codePrefix M x n) x :: codePrefix M x n

private noncomputable def branch (M : List ℕ → Set X) (x : X) (n : ℕ) : ℕ :=
  child M (codePrefix M x n) x

private theorem measurable_codePrefix (M : List ℕ → Set X)
    (hM : ∀ s, MeasurableSet (M s)) (n : ℕ) :
    Measurable (fun x => codePrefix M x n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hc : Measurable (fun q : List ℕ × X => child M q.1 q.2) :=
      measurable_from_prod_countable_right (measurable_child M hM)
    exact (measurable_of_countable (fun q : ℕ × List ℕ => q.1 :: q.2)).comp
      ((hc.comp (ih.prodMk measurable_id)).prodMk ih)

private theorem measurable_branch (M : List ℕ → Set X)
    (hM : ∀ s, MeasurableSet (M s)) : Measurable (branch M) := by
  apply Measurable.of_eval
  intro n
  have hc : Measurable (fun q : List ℕ × X => child M q.1 q.2) :=
    measurable_from_prod_countable_right (measurable_child M hM)
  exact hc.comp ((measurable_codePrefix M hM n).prodMk measurable_id)

omit [MeasurableSpace X] in
private theorem res_branch (M : List ℕ → Set X) (x : X) (n : ℕ) :
    PiNat.res (branch M x) n = codePrefix M x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change branch M x n :: PiNat.res (branch M x) n =
      child M (codePrefix M x n) x :: codePrefix M x n
    rw [ih]
    rfl

omit [MeasurableSpace X] in
private theorem length_codePrefix (M : List ℕ → Set X) (x : X) (n : ℕ) :
    (codePrefix M x n).length = n := by
  rw [← res_branch]
  exact PiNat.res_length _ _

private def projectedCylinder (F : (ℕ → ℕ) → X) (s : List ℕ) : Set X :=
  F '' {b | PiNat.res b s.length = s}

omit [MeasurableSpace X] in
private theorem projectedCylinder_nil (F : (ℕ → ℕ) → X) :
    projectedCylinder F [] = range F := by
  simp only [projectedCylinder, List.length_nil, PiNat.res_zero,
    ofPred_true, image_univ]

omit [MeasurableSpace X] in
private theorem projectedCylinder_children (F : (ℕ → ℕ) → X) (s : List ℕ) :
    projectedCylinder F s = ⋃ i : ℕ, projectedCylinder F (i :: s) := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine mem_iUnion.mpr ⟨b s.length, b, ?_, rfl⟩
    change PiNat.res b (s.length + 1) = b s.length :: s
    rw [PiNat.res_succ, hb]
  · intro hx
    obtain ⟨i, b, hb, rfl⟩ := mem_iUnion.mp hx
    refine ⟨b, ?_, rfl⟩
    change PiNat.res b (s.length + 1) = i :: s at hb
    exact (List.cons.inj hb).2

variable [TopologicalSpace X]

private noncomputable def envelope (P : Measure X) (F : (ℕ → ℕ) → X)
    (s : List ℕ) : Set X :=
  toMeasurable P (projectedCylinder F s) ∩ closure (projectedCylinder F s)

variable [BorelSpace X]

private theorem measurableSet_envelope (P : Measure X) (F : (ℕ → ℕ) → X)
    (s : List ℕ) : MeasurableSet (envelope P F s) :=
  (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet

omit [BorelSpace X] in
private theorem subset_envelope (P : Measure X) (F : (ℕ → ℕ) → X)
    (s : List ℕ) : projectedCylinder F s ⊆ envelope P F s :=
  fun _ hx => ⟨subset_toMeasurable _ _ hx, subset_closure hx⟩

omit [BorelSpace X] in
private theorem measure_envelope (P : Measure X) (F : (ℕ → ℕ) → X)
    (s : List ℕ) : P (envelope P F s) = P (projectedCylinder F s) := by
  apply le_antisymm
  · exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable _)
  · exact measure_mono (subset_envelope P F s)

private theorem ae_envelope_children (P : Measure X) [IsFiniteMeasure P]
    (F : (ℕ → ℕ) → X) (s : List ℕ) :
    ∀ᵐ x ∂P, x ∈ envelope P F s → x ∈ ⋃ i : ℕ, envelope P F (i :: s) := by
  let A := projectedCylinder F s
  let M := envelope P F s
  let U := ⋃ i : ℕ, envelope P F (i :: s)
  have hAU : A ⊆ U := by
    change projectedCylinder F s ⊆ U
    rw [projectedCylinder_children]
    exact iUnion_mono (fun i => subset_envelope P F (i :: s))
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun i => measurableSet_envelope P F (i :: s))
  have hAM : P A = P M := (measure_envelope P F s).symm
  -- Every measurable superset of the raw projection covers its envelope almost everywhere.
  have hInter : P (M ∩ U) = P M := by
    rw [← P.measure_inter_eq_of_measure_eq hU hAM (subset_envelope P F s)
      (measure_ne_top P A), inter_eq_left.mpr hAU, hAM]
  apply ae_le_set.mpr
  have hsum := measure_inter_add_sdiff (μ := P) M hU
  rw [hInter] at hsum
  exact (ENNReal.add_right_inj (measure_ne_top P M)).mp (hsum.trans (add_zero _).symm)

variable [T2Space X]

omit [BorelSpace X] in
private theorem branch_identifies (P : Measure X) (F : (ℕ → ℕ) → X)
    (hF : Continuous F) (x : X)
    (hx : ∀ n, x ∈ envelope P F (codePrefix (envelope P F) x n)) :
    F (branch (envelope P F) x) = x := by
  by_contra hne
  obtain ⟨u, v, hu, hv, hbu, hxv, huv⟩ := t2_separation hne
  obtain ⟨w, ⟨b, n, rfl⟩, hbw, hw⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      hbu (hu.preimage hF)
  rw [← PiNat.mem_cylinder_iff_eq.mp hbw] at hw
  have hproj : projectedCylinder F (codePrefix (envelope P F) x n) ⊆ u := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := hy
    apply hw
    rw [PiNat.cylinder_eq_res, res_branch]
    change PiNat.res c n = codePrefix (envelope P F) x n
    simpa only [length_codePrefix, mem_ofPred_eq] using hc
  -- The selected cylinder maps into `u`, while its closure must contain `x ∈ v`.
  have hxcl : x ∈ closure u := closure_mono hproj (hx n).2
  exact disjoint_left.mp (huv.closure_left hv) hxcl hxv

/-- A continuous map from Baire space has a measurable right inverse almost
 everywhere on its range, and its range is measurable in the completion. -/
theorem exists_measurable_ae_inverse (P : Measure X) [IsFiniteMeasure P]
    (F : (ℕ → ℕ) → X) (hF : Continuous F) :
    NullMeasurableSet (range F) P ∧
      ∃ g : X → (ℕ → ℕ), Measurable g ∧
        ∀ᵐ x ∂P, x ∈ range F → F (g x) = x := by
  let M := envelope P F
  have hM : ∀ s, MeasurableSet (M s) := measurableSet_envelope P F
  have hselect : ∀ᵐ x ∂P, x ∈ M [] → F (branch M x) = x := by
    filter_upwards [ae_all_iff.mpr (ae_envelope_children P F)] with x hx hroot
    apply branch_identifies P F hF x
    intro n
    induction n with
    | zero => exact hroot
    | succ n ih =>
      exact child_mem M (codePrefix M x n) x (hx (codePrefix M x n) ih)
  have hsub : range F ⊆ M [] := by
    rw [← projectedCylinder_nil F]
    exact subset_envelope P F []
  have heq : M [] =ᵐ[P] range F := by
    filter_upwards [hselect] with x hx
    exact propext ⟨fun hm => ⟨branch M x, hx hm⟩, fun hr => hsub hr⟩
  refine ⟨(hM []).nullMeasurableSet.congr heq, branch M, measurable_branch M hM, ?_⟩
  filter_upwards [hselect] with x hx hr
  exact hx (hsub hr)

end AhlbergHoffman.A2.PartA.FixedWitness
