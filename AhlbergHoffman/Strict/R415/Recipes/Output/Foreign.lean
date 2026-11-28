/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Replacement
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.WorldKeys
import Mathlib.Tactic

/-! # Locality of the outside inputs, once (H6, and the input of H7's locality)

The globally indexed primitives are grouped into slabs indexed by `j = ⌊x/a₀⌋`, with
separate coordinates for the baselines, the primary completion, and each translated
transition type. All quantities used for slot `i` are measurable with respect to the slab
inputs with `|j − i| ≤ R_*`. The retained actual primary and spare edges are disjoint, and
their auxiliary coordinates are disjoint. Also, `V` is independent of the primary field;
`Z_i` is independent of `Z_j, U_j^±` at distance `> R`; and the construction is stationary
under translation by `A`.

Every world primitive has a spatial location (`primitiveLocation`) and a role
(`roleOf`): non-original coordinates by the kind of their world (primary and the primary
baseline completion; spare and the spare baseline completion; the two transition kinds;
access), original edges by their transverse mesh coordinate (primary side `B < 6s`, which
contains the retained primary band `|B| ≤ 3s`; spare side otherwise, which contains the spare
tube `|B − 10s| ≤ 4r`; `Gauges.retainedRegion`). The slab coordinate is the longitudinal mesh
coordinate `A` of the direction. `slotSupport o ρ rl j` is the set of primitives of role `rl`
within `ρ` of slab `j`; `transitionSupport o ρ j` contains every role but access within
`64 + ρ` of slab `j`.

`ForeignLocality` collects, in ONE structure, the locality and covariance of the outside
inputs `Z = Fields.Z`, `transition` and the spare periods that the replacement estimate and
the output's locality use: each `Z o j` reads only primary-role primitives within `ρ` of slab
`j`, each transition only non-access primitives within `64 + ρ`, each spare period only
spare-role primitives within `ρ`, and all are jointly covariant under the slot shifts
`slotShift I o k` (`Recipes/Integrator/WorldKeys.lean`). Phase locality of the gauges
is part of these statements. `ForeignEstimates` collects the spare moments.
From them, `Closure.Improvement.replacementInputs_of_foreign` derives the replacement inputs
`Integrator.ReplacementInputs`: the independences follow from disjoint supports
(`World.indep_of_disjoint`), the stationarity from the measure-preserving slot shift
(`measurePreserving_slotShift`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open Integrator

/-! ### Locations and roles of world primitives -/

/-- The spatial location of a world primitive: edge midpoints, the
seeds' own locations, phase sites. -/
def primitiveLocation {U : PrivateField} {d : Fin 2 → ℤ × ℤ} {m : ℕ+} :
    Primitive U d m → Plane
  | .inl (_, e) => edgeMidpoint e
  | .inr (.inl (_, i)) => U.location i
  | .inr (.inr (_, x)) => toPlane x

/-- The world key of a non-original primitive; `none` for an original weight. -/
def primitiveKey {U : PrivateField} {d : Fin 2 → ℤ × ℤ} {m : ℕ+} :
    Primitive U d m → Option WorldKey
  | .inl (w, _) => w
  | .inr (.inl (r, _)) => some r.1.1
  | .inr (.inr (w, _)) => some w

/-- The roles of world primitives. -/
inductive Role where
  | primary
  | spare
  | transition
  | other
  deriving DecidableEq

/-- The role of a world kind. -/
def roleOfKind (k : WorldKind) : Role :=
  if k = WorldKind.primary ∨ k = WorldKind.primaryBaseline then Role.primary
  else if k = WorldKind.spare ∨ k = WorldKind.spareBaseline then Role.spare
  else if k = WorldKind.incoming ∨ k = WorldKind.outgoing then Role.transition
  else Role.other

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The scaled `(A, B)` mesh coordinates of direction `o`, from the origin. -/
abbrev meshCoords (I : Run P p S) (o : Fin 2) (x : Plane) : ℝ × ℝ :=
  Gauges.meshPoint I (Gauges.worldKey WorldKind.primary o 0) x

/-- The role of a world primitive in direction `o`. -/
def roleOf (I : Run P p S) (o : Fin 2) (q : I.Coord) : Role :=
  match primitiveKey q with
  | some w => roleOfKind w.1
  | none => if (meshCoords I o (primitiveLocation q)).2 < 6 * (I.plan.g.s : ℝ) then Role.primary
    else Role.spare

/-- The slab coordinate of a primitive in direction `o`. -/
abbrev slab (I : Run P p S) (o : Fin 2) (q : I.Coord) : ℝ := (meshCoords I o (primitiveLocation q)).1

/-- Primitives of role `rl` within `ρ` of slab `j`. -/
def slotSupport (I : Run P p S) (o : Fin 2) (ρ : ℝ) (rl : Role) (j : ℤ) : Set I.Coord :=
  {q | roleOf I o q = rl ∧ |slab I o q - j| ≤ ρ}

/-- Non-access primitives within `64 + ρ` of slab `j`: the support of a transition at `j`. -/
def transitionSupport (I : Run P p S) (o : Fin 2) (ρ : ℝ) (j : ℤ) : Set I.Coord :=
  {q | roleOf I o q ≠ Role.other ∧ |slab I o q - j| ≤ 64 + ρ}

/-! ### Disjointness -/

theorem slotSupport_disjoint_of_far (I : Run P p S) (o : Fin 2) {ρ : ℝ} (rl rl' : Role)
    {i j : ℤ} (h : 2 * ρ < |((i - j : ℤ) : ℝ)|) :
    Disjoint (slotSupport I o ρ rl i) (slotSupport I o ρ rl' j) := by
  rw [Set.disjoint_left]
  rintro q ⟨-, hi⟩ ⟨-, hj⟩
  have h1 := abs_sub_le (i : ℝ) (slab I o q) (j : ℝ)
  have h2 : |(i : ℝ) - slab I o q| = |slab I o q - i| := abs_sub_comm _ _
  push_cast at h
  linarith

theorem slotSupport_disjoint_transition (I : Run P p S) (o : Fin 2) {ρ : ℝ} (rl : Role)
    {i j : ℤ} (h : 64 + 2 * ρ < |((i - j : ℤ) : ℝ)|) :
    Disjoint (slotSupport I o ρ rl i) (transitionSupport I o ρ j) := by
  rw [Set.disjoint_left]
  rintro q ⟨-, hi⟩ ⟨-, hj⟩
  have h1 := abs_sub_le (i : ℝ) (slab I o q) (j : ℝ)
  have h2 : |(i : ℝ) - slab I o q| = |slab I o q - i| := abs_sub_comm _ _
  push_cast at h
  linarith

theorem slotSupport_disjoint_role (I : Run P p S) (o : Fin 2) (ρ : ℝ) {rl rl' : Role}
    (h : rl ≠ rl') (i j : ℤ) : Disjoint (slotSupport I o ρ rl i) (slotSupport I o ρ rl' j) := by
  rw [Set.disjoint_left]
  rintro q ⟨hq, -⟩ ⟨hq', -⟩
  exact h (hq.symm.trans hq')

/-- Observation σ-algebras are sub-σ-algebras of the world's. -/
theorem observation_le {U : PrivateField} {d : Fin 2 → ℤ × ℤ} {m : ℕ+}
    (A : Set (Primitive U d m)) :
    World.observation A ≤ (inferInstance : MeasurableSpace (World U d m)) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-! ### The foreign inputs -/

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **The locality and covariance of the outside inputs**, in one structure. -/
structure ForeignLocality (I : Run P p S) (F : Measure ℝ≥0) (Z : Fin 2 → ℤ → I.Ω → ℝ)
    (transition : Fin 2 → Fin 2 → ℤ → I.Ω → ℝ) (spare : Fin 2 → ℤ → I.Ω → ℝ) (ρ : ℝ) :
    Prop where
  /-- `Z_j` reads only primary-role primitives within `ρ` of slab `j`. -/
  Z_local : ∀ o j, Measurable[World.observation (slotSupport I o ρ Role.primary j)] (Z o j)
  /-- A transition at `j` reads only non-access primitives within `64 + ρ` of slab `j`. -/
  transition_local : ∀ o side j,
    Measurable[World.observation (transitionSupport I o ρ j)] (transition o side j)
  /-- A spare period reads only spare-role primitives within `ρ` of its slab. -/
  spare_local : ∀ o j, Measurable[World.observation (slotSupport I o ρ Role.spare j)] (spare o j)
  /-- Joint covariance under the slot shifts. -/
  covariant : ∀ o (k : ℤ), ∀ᵐ ω ∂I.Q F, ∀ j,
    Z o (j + k) ω = Z o j (slotShift I o k ω) ∧
      transition o 0 (j + k) ω = transition o 0 j (slotShift I o k ω) ∧
      transition o 1 (j + k) ω = transition o 1 j (slotShift I o k ω) ∧
      spare o (j + k) ω = spare o j (slotShift I o k ω)

/-- The spare moments (improvement:transitions:eq4). -/
structure ForeignEstimates (I : Run P p S) (F : Measure ℝ≥0) (spare : Fin 2 → ℤ → I.Ω → ℝ) :
    Prop where
  integrable_spare : ∀ o j, Integrable (spare o j) (I.Q F)
  spare_mean : ∀ o j, ∫ ω, |spare o j ω| ∂I.Q F ≤ I.constants.CV

/-! ### The charge recipe on the foreign inputs -/

/-! ### Locality from pointwise dependence -/

/-- **A measurable function of the world that depends only on the primitives in `T` is
measurable for the observation of `T`.** A deterministic locality statement therefore suffices
for every locality clause read on world primitives. -/
theorem measurable_observation_of_agree {U : PrivateField} {d : Fin 2 → ℤ × ℤ} {m : ℕ+}
    {X : Type*} [MeasurableSpace X] (T : Set (Primitive U d m)) {f : World U d m → X}
    (hf : Measurable f)
    (hagree : ∀ ω ω' : World U d m, (∀ q ∈ T, ω q = ω' q) → f ω = f ω') :
    Measurable[World.observation T] f := by
  rcases isEmpty_or_nonempty (World U d m) with hω | ⟨⟨ω₀⟩⟩
  · intro s _
    rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]
    exact @MeasurableSet.empty _ (World.observation T)
  · let g : World U d m → World U d m := fun ω q => if q ∈ T then ω q else ω₀ q
    have hg : Measurable[World.observation T] g := by
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap g
        (⨆ q, MeasurableSpace.comap (fun ω : World U d m => ω q) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun q => ?_
      rw [MeasurableSpace.comap_comp]
      by_cases hq : q ∈ T
      · have he : ((fun ω : World U d m => ω q) ∘ g) = fun ω => ω q := by
          funext ω
          simp only [Function.comp_apply, g, hq, ↓reduceIte]
        rw [he]
        exact le_iSup₂_of_le q hq le_rfl
      · have he : ((fun ω : World U d m => ω q) ∘ g) = fun _ => ω₀ q := by
          funext ω
          simp only [Function.comp_apply, g, hq, ↓reduceIte]
        rw [he, MeasurableSpace.comap_const]
        exact bot_le
    have hfg : f ∘ g = f := funext fun ω =>
      hagree (g ω) ω fun q hq => by simp only [g, hq, ↓reduceIte]
    rw [← hfg]
    exact hf.comp hg

end AhlbergHoffman.Strict.R415.Recipes.Output
