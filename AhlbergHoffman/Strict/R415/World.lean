/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.Translation
public import AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
public import AhlbergHoffman.Strict.Roads.Inputs
public import AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The common probability space for the construction

Original edges,
private exterior edges, road seeds and spatially stored finite phases are
disjoint coordinates of ONE product. `d` is the pair of microscopic lattice
periods, and `m` clears the finitely many rational phase increments.

All later random variables are functions on `World U d m`. In particular a
hybrid environment is a coordinate projection here, never a new space.
Private samples retain their arbitrary measurable spaces. The finite phase
alphabet is `Fin m`; interpretation as residues modulo one is deterministic.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical

namespace AhlbergHoffman.Strict.R415

/-- The source's distinct completed environments and baseline completions. -/
abbrev WorldKind := Fin 7

namespace WorldKind
def primary : WorldKind := 0
def spare : WorldKind := 1
def incoming : WorldKind := 2
def outgoing : WorldKind := 3
def primaryBaseline : WorldKind := 4
def spareBaseline : WorldKind := 5
def access : WorldKind := 6
end WorldKind

/-- A translated world start, in microscopic coordinates. -/
abbrev WorldKey := WorldKind × (ℤ × ℤ)

/-- All physical road roles; occurrences and attachment labels are separate. -/
abbrev RoadKind := Fin 6

namespace RoadKind
def wall : RoadKind := 0
def comparison : RoadKind := 1
def primary : RoadKind := 3
def spare : RoadKind := 4
end RoadKind

abbrev RoadPosition (d : ℤ × ℤ) := (ℤ × ℤ) ⧸ AddSubgroup.zmultiples d

instance (d : ℤ × ℤ) : Countable (RoadPosition d) :=
  (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples d)).countable

/-- The offset, structural role and origin modulo the relevant road period.
Canonical walls use offset zero in every comparison mesh. -/
abbrev RoadCopy (d : Fin 2 → ℤ × ℤ) (m : ℕ+) :=
  (WorldKey × Fin (m : ℕ) × RoadKind) × (RoadPosition (d 0) ⊕ RoadPosition (d 1))

/-- A single countable label class: comparison world, physical road copy,
and marked occurrence/attachment index. An inserted baseline keeps its
physical copy when it is labeled in a different comparison world. -/
abbrev Label (d : Fin 2 → ℤ × ℤ) (m : ℕ+) := WorldKey × RoadCopy d m × ℤ × ℕ

def labelWorld {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (l : Label d m) : WorldKey := l.1

abbrev Primitive (U : PrivateField) (d : Fin 2 → ℤ × ℤ) (m : ℕ+) :=
  (Option WorldKey × Edge) ⊕ ((RoadCopy d m × U.Index) ⊕ (WorldKey × (ℤ × ℤ)))

def Sample (U : PrivateField) {d : Fin 2 → ℤ × ℤ} {m : ℕ+} : Primitive U d m → Type
  | .inl _ => ℝ≥0
  | .inr (.inl _) => U.Sample
  | .inr (.inr _) => Fin (m : ℕ)

instance sampleMeasurable (U : PrivateField) {d : Fin 2 → ℤ × ℤ} {m : ℕ+}
    (i : Primitive U d m) : MeasurableSpace (Sample U i) :=
  match i with
  | .inl _ => inferInstanceAs (MeasurableSpace ℝ≥0)
  | .inr (.inl _) => U.sampleMeasurable
  | .inr (.inr _) => ⊤

abbrev World (U : PrivateField) (d : Fin 2 → ℤ × ℤ) (m : ℕ+) :=
  ∀ i : Primitive U d m, Sample U i

namespace World

variable (U : PrivateField) (d : Fin 2 → ℤ × ℤ) (m : ℕ+)

def phaseLaw : Measure (Fin (m : ℕ)) :=
  letI : Nonempty (Fin (m : ℕ)) := ⟨⟨0, m.pos⟩⟩
  (PMF.uniformOfFintype (Fin (m : ℕ))).toMeasure

instance : IsProbabilityMeasure (phaseLaw m) := by
  unfold phaseLaw
  infer_instance

def coordinateLaw (F : Measure ℝ≥0) : (i : Primitive U d m) → Measure (Sample U i)
  | .inl _ => F
  | .inr (.inl (_, i)) => U.law i
  | .inr (.inr _) => phaseLaw m

instance (F : Measure ℝ≥0) [IsProbabilityMeasure F] (i : Primitive U d m) :
    IsProbabilityMeasure (coordinateLaw U d m F i) := by
  cases i with
  | inl _ => exact inferInstanceAs (IsProbabilityMeasure F)
  | inr i =>
    cases i with
    | inl p => exact U.probability p.2
    | inr _ => exact inferInstanceAs (IsProbabilityMeasure (phaseLaw m))

def law (F : Measure ℝ≥0) : Measure (World U d m) :=
  Measure.infinitePi (coordinateLaw U d m F)

instance (F : Measure ℝ≥0) [IsProbabilityMeasure F] : IsProbabilityMeasure (law U d m F) := by
  unfold law
  infer_instance

variable {U d m}

def weights (ω : World U d m) : Config := fun e => ω (.inl (none, e))

def environmentCoordinate (T : Set Edge) (w : WorldKey) (e : Edge) : Primitive U d m :=
  .inl (if e ∈ T then none else some w, e)

/-- Retain actual weights on the deterministic set T and read the world's
own private exterior elsewhere. Worlds may share retained coordinates. -/
def environment (T : Set Edge) (w : WorldKey) (ω : World U d m) : Config :=
  fun e => ω (environmentCoordinate T w e)

def seeds (r : RoadCopy d m) (ω : World U d m) : U.Index → U.Sample :=
  fun i => ω (.inr (.inl (r, i)))

def phases (w : WorldKey) (ω : World U d m) : (ℤ × ℤ) → Fin (m : ℕ) :=
  fun x => ω (.inr (.inr (w, x)))

theorem measurable_weights : Measurable (weights : World U d m → Config) :=
  measurable_pi_iff.mpr fun e => measurable_pi_apply (Sum.inl (none, e) : Primitive U d m)

theorem measurable_environment (T : Set Edge) (w : WorldKey) :
    Measurable (environment (U := U) (d := d) (m := m) T w) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem measurable_seeds (r : RoadCopy d m) :
    letI := U.sampleMeasurable
    Measurable (seeds (U := U) r) := by
  let := U.sampleMeasurable
  exact measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr (Sum.inl (r, i)) : Primitive U d m)

theorem environment_retained (T : Set Edge) (w : WorldKey) (ω : World U d m)
    {e : Edge} (he : e ∈ T) : environment T w ω e = weights ω e := by
  change ω (.inl (if e ∈ T then none else some w, e)) = ω (.inl (none, e))
  rw [ite_eq_left_iff.mpr (fun h => (h he).elim)]

theorem iid_eq_product {P : Measure Config} {F : Measure ℝ≥0} (hPF : IsIIDWeights P F) :
    P = Measure.infinitePi (fun _ : Edge => F) := by
  have h := hPF.1.map_fun_eq_infinitePi_map (fun e => measurable_pi_apply e)
  change P.map id = _ at h
  rw [Measure.map_id] at h
  rw [show (fun e => P.map (fun ω : Config => ω e)) = (fun _ : Edge => F) from
    funext (fun e => (hPF.2 e).map_eq)] at h
  exact h

theorem map_weights (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    (law U d m F).map weights = Measure.infinitePi (fun _ : Edge => F) :=
  Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)

theorem environmentCoordinate_injective (T : Set Edge) (w : WorldKey) :
    Function.Injective (environmentCoordinate (U := U) (d := d) (m := m) T w) := by
  intro e f h
  exact (Prod.mk.inj (Sum.inl.inj h)).2

theorem map_environment (F : Measure ℝ≥0) [IsProbabilityMeasure F] (T : Set Edge) (w : WorldKey) :
    (law U d m F).map (environment T w) = Measure.infinitePi (fun _ : Edge => F) :=
  Measure.map_infinitePi_infinitePi_of_inj (environmentCoordinate_injective T w)

theorem map_seeds (F : Measure ℝ≥0) [IsProbabilityMeasure F] (r : RoadCopy d m) :
    letI := U.sampleMeasurable
    (law U d m F).map (seeds r) = Measure.infinitePi U.law := by
  let := U.sampleMeasurable
  exact Measure.map_infinitePi_infinitePi_of_inj
    (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)

theorem measurable_phases (w : WorldKey) :
    Measurable (phases (U := U) (d := d) (m := m) w) :=
  measurable_pi_iff.mpr fun x =>
    measurable_pi_apply (Sum.inr (Sum.inr (w, x)) : Primitive U d m)

/-- The sigma-algebra of an explicitly specified set of world primitives. -/
@[instance_reducible] def observation (S : Set (Primitive U d m)) : MeasurableSpace (World U d m) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun ω : World U d m => ω i) inferInstance

theorem measurable_coordinate {S : Set (Primitive U d m)} {i : Primitive U d m} (hi : i ∈ S) :
    Measurable[observation S] (fun ω : World U d m => ω i) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le i hi le_rfl)

theorem indep_of_disjoint (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {S T : Set (Primitive U d m)} (hST : Disjoint S T) :
    Indep (observation S) (observation T) (law U d m F) := by
  have hi := (iIndepFun_iff_iIndep _ _ _).mp
    (iIndepFun_infinitePi (P := coordinateLaw U d m F)
      (X := fun _ x => x) (fun _ => measurable_id))
  exact indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi hST

/-- Every road consumes exactly its original input-pair law. -/
theorem measurePreserving_input {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy d m) :
    letI := U.sampleMeasurable
    MeasurePreserving (fun ω : World U d m => (environment T w ω, seeds r ω))
      (law U d m F) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  let S : Set (Primitive U d m) := Set.range (environmentCoordinate T w)
  let T' : Set (Primitive U d m) := Set.range (fun i : U.Index =>
    (Sum.inr (Sum.inl (r, i)) : Primitive U d m))
  have hd : Disjoint S T' := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨e, rfl⟩ ⟨i, h⟩
    cases h
  have he : Measurable[observation S] (environment (U := U) T w) := by
    let : MeasurableSpace (World U d m) := observation S
    exact measurable_pi_iff.mpr fun e => measurable_coordinate ⟨e, rfl⟩
  have hs : Measurable[observation T'] (seeds (U := U) r) := by
    let : MeasurableSpace (World U d m) := observation T'
    exact measurable_pi_iff.mpr fun i => measurable_coordinate ⟨i, rfl⟩
  have hi : IndepFun (environment (U := U) T w) (seeds (U := U) r) (law U d m F) :=
    indep_of_indep_of_le (indep_of_disjoint F hd) he.comap_le hs.comap_le
  refine ⟨(measurable_environment T w).prodMk (measurable_seeds r), ?_⟩
  rw [hi.map_prod_eq_prod_map_map (measurable_environment T w).aemeasurable
    (measurable_seeds r).aemeasurable, map_environment, map_seeds, ← iid_eq_product hPF]

/-- Translate both physical weights and the private spatial indices. -/
def input (T : Set Edge) (w : WorldKey) (r : RoadCopy d m) (z : ℤ × ℤ)
    (ω : World U d m) : Config × (U.Index → U.Sample) :=
  Roads.inputShift U z (environment T w ω, seeds r ω)

theorem measurePreserving_translated_input {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy d m) (z : ℤ × ℤ) :
    letI := U.sampleMeasurable
    MeasurePreserving (input (U := U) T w r z) (law U d m F)
      (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  exact (Roads.measurePreserving_inputShift hPF U z).comp
    (measurePreserving_input hPF T w r)

/-- A translated road rule on the common space, in P1's literal coding. -/
def road {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P n frame v radius U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy d m) (z : ℤ × ℤ) (ω : World U d m) : ParametrizedWalk :=
  P1.translateRoad (R.rule (input T w r z ω)) z

theorem measurable_road {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P n frame v radius U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy d m) (z : ℤ × ℤ) : Measurable (road R T w r z) := by
  let := U.sampleMeasurable
  have hr := (P1.measurable_road_rule_iff R.rule).mpr R.measurable_rule
  have hz : Measurable (Shape.shift z) := by
    rw [show Shape.shift z = (fun ω : Config => ω ∘ Bridge.edgeShift z) from
      funext (Shape.shift_apply z)]
    exact measurable_pi_iff.mpr fun e => measurable_pi_apply (Bridge.edgeShift z e)
  have hs : Measurable (fun ω : World U d m => (seeds r ω) ∘ U.shift z) :=
    measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (U.shift z i)).comp (measurable_seeds r)
  exact P1.measurable_translateRoad.comp
    ((hr.comp ((hz.comp (measurable_environment T w)).prodMk hs)).prodMk
      (measurable_const (a := z)))

/-- Closed-window records are the records of the same world road. -/
def record {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P n frame v radius U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy d m) (z : ℤ × ℤ) (a b : ℝ) (hab : a ≤ b) (ω : World U d m) : (Plane × Plane) × List P1.RoadEntry :=
  roadRecord (road R T w r z ω) a b hab

end World
end AhlbergHoffman.Strict.R415
