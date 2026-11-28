/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.BoundedRegion
import AhlbergHoffman.Strict.Roads.Tracking

/-! # A finite cost-covering family of physical route codes

Route length
and incident lattice edges are bounded deterministically. The closed wall
windows bound the two occurrence indices separately at every sample.
Fractional attachments and all physical competitors remain covered.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}

open AhlbergHoffman.Strict.R415.Integrator

def regionBound (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) : ℕ :=
  Nat.find (exists_crossingRegion_norm_bound I w j row)

theorem regionBound_spec (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) :
    ∀ x ∈ crossingRegion I w j row, ‖x‖ ≤ (regionBound I w j row : ℝ) :=
  Nat.find_spec (exists_crossingRegion_norm_bound I w j row)

def regionVertices (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) : Finset (ℤ × ℤ) :=
  Calibration.vertexBox (regionBound I w j row + 1)

def boundedEligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) (q : Code) : Prop :=
  eligible I w j row ω q ∧ q.2.2.1 ≤ (regionVertices I w j row).card + 1 ∧
    ∀ i, (q.2.2.2 i).val.1 ∈ regionVertices I w j row ∧
      (q.2.2.2 i).val.2 ∈ regionVertices I w j row

theorem eligible_index_bounds (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (q : Code) (hq : eligible I w j row ω q) :
    q.1 ∈ Finset.Icc (⌊Links.lowerOccurrence I w j row ω⌋ - 1) ⌊Links.upperOccurrence I w j row ω⌋ ∧
    q.2.1 ∈ Finset.Icc (⌊Links.lowerOccurrence I w (j + 1) row ω⌋ - 1)
      ⌊Links.upperOccurrence I w (j + 1) row ω⌋ := by
  obtain ⟨t, ht⟩ := hq
  let c := crossing I w j row ω q t ((constraint_eq_zero_iff _ _ _ _ _ _ _).mp ht)
  have hl : ⌊Links.lowerOccurrence I w j row ω⌋ ≤ q.1 + 1 := by
    have h : Links.lowerOccurrence I w j row ω ≤ (q.1 : ℝ) + 1 :=
      c.left_occurrence_bounds.1.trans (add_le_add le_rfl t.1.property.2)
    simpa only [Int.floor_add_one, Int.floor_intCast] using Int.floor_mono h
  have hr : ⌊Links.lowerOccurrence I w (j + 1) row ω⌋ ≤ q.2.1 + 1 := by
    have h : Links.lowerOccurrence I w (j + 1) row ω ≤ (q.2.1 : ℝ) + 1 :=
      c.right_occurrence_bounds.1.trans (add_le_add le_rfl t.2.1.property.2)
    simpa only [Int.floor_add_one, Int.floor_intCast] using Int.floor_mono h
  have hlu : q.1 ≤ ⌊Links.upperOccurrence I w j row ω⌋ := Int.le_floor.mpr
    ((le_add_of_nonneg_right t.1.property.1).trans c.left_occurrence_bounds.2)
  have hru : q.2.1 ≤ ⌊Links.upperOccurrence I w (j + 1) row ω⌋ := Int.le_floor.mpr
    ((le_add_of_nonneg_right t.2.1.property.1).trans c.right_occurrence_bounds.2)
  simp only [Finset.mem_Icc]
  exact ⟨⟨by omega, hlu⟩, ⟨by omega, hru⟩⟩

/-- The restricted code family is finite at every sample. The two wall
windows, rather than simplicity of arbitrary physical walks, bound the
occurrence labels. -/
theorem finite_boundedEligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    {q | boundedEligible I w j row ω q}.Finite := by
  let V := regionVertices I w j row
  let L := V.card + 1
  let IL := Finset.Icc (⌊Links.lowerOccurrence I w j row ω⌋ - 1) ⌊Links.upperOccurrence I w j row ω⌋
  let IR := Finset.Icc (⌊Links.lowerOccurrence I w (j + 1) row ω⌋ - 1)
    ⌊Links.upperOccurrence I w (j + 1) row ω⌋
  let E := {e : OrientedEdge // e.val.1 ∈ V ∧ e.val.2 ∈ V}
  let edgeVertices (e : E) : V × V := (⟨e.val.val.1, e.property.1⟩, ⟨e.val.val.2, e.property.2⟩)
  have hinj : Function.Injective edgeVertices := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : V × V => x.1.val) h)
      (congrArg (fun x : V × V => x.2.val) h)
  let : Finite E := Finite.of_injective edgeVertices hinj
  let T := IL × IR × (Σ n : Fin (L + 1), Fin n.val → E)
  let encode (t : T) : Code :=
    (t.1.val, t.2.1.val, ⟨t.2.2.1.val, fun i => (t.2.2.2 i).val⟩)
  apply (Set.finite_range encode).subset
  intro q hq
  have hi := eligible_index_bounds I w j row ω q hq.1
  let t : T := (⟨q.1, hi.1⟩, ⟨q.2.1, hi.2⟩,
    ⟨⟨q.2.2.1, Nat.lt_succ_of_le hq.2.1⟩, fun i => ⟨q.2.2.2 i, hq.2.2 i⟩⟩)
  exact ⟨t, rfl⟩

theorem describe_length {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    (describe p).length = routeLength p := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [describe, List.length_cons, routeLength, ih]

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem cover_boundedEligible (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (c : Links.Crossing I w j row ω) :
    ∃ q : {q // boundedEligible I w j row ω q}, value hPF hp hMoment hμ I w j row q.val ω ≤
      Links.cost hPF hp hMoment hμ I w j row ω c := by
  obtain ⟨d, _, _, hnd, hcost, hver⟩ := exists_reduced_crossing hPF hp hMoment hμ I w j row ω c
  have hV : ∀ z : ℤ × ℤ, toPlane z ∈ crossingRegion I w j row → z ∈ regionVertices I w j row := by
    intro z hz
    apply Roads.mem_vertexBox_of_norm_le
    exact (regionBound_spec I w j row _ hz).trans (by push_cast; linarith)
  have hlen := pointSupport_length_bound d _ hV hnd hver
  let q := codeOfCrossing d
  have he : eligible I w j row ω q := ⟨fractionsOfCrossing d, constraint_codeOfCrossing d⟩
  have hbounded : boundedEligible I w j row ω q := by
    refine ⟨he, ?_, ?_⟩
    · change (describe d.path).length ≤ _
      rw [describe_length]
      exact hlen
    · intro i
      exact description_edge_endpoints_mem_box d _ (regionBound_spec I w j row)
        ((describe d.path).get i) (List.get_mem _ _)
  have hvalue := ((optimizer_spec hPF hp hMoment hμ I w j row ω ⟨q, he⟩).2.2
    (fractionsOfCrossing d) (constraint_codeOfCrossing d)).trans_eq
      (objective_codeOfCrossing hPF hp hMoment hμ d)
  exact ⟨⟨q, hbounded⟩, hvalue.trans hcost⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding
