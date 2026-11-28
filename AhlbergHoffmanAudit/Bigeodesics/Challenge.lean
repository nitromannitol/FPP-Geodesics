/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Challenge: no bigeodesics in planar first-passage percolation under A1

This module states the absence of bigeodesics (Newman's question) under assumption (A1) of
Ahlberg and Hoffman, using only Mathlib. Every notion the theorem uses is defined below.

* **Weights.** The nearest-neighbour edges of `ℤ²` carry weights: a configuration
  `ω ∈ Config = [0, ∞)^E` gives each edge `e` a weight `ω e ≥ 0`. `Config` carries the product
  σ-algebra, which is the Borel σ-algebra of the product topology because the set `E` of edges is
  countable. The passage time `T(u, v)` is the infimum, over the nearest-neighbour walks from `u`
  to `v`, of the sum of the weights of their edges, counted with multiplicity; a finite geodesic
  is a walk that attains it.
* **(A1).** Under the law `P` of the configuration the weights are independent with a common law
  `F` on `[0, ∞)`; `F` has no atoms; and `E[min(t₁, t₂, t₃, t₄)²] < ∞` for independent
  `t₁, …, t₄` with law `F`. The usual choice of `P` is the product law
  `Measure.infinitePi fun _ ↦ F`. The two `example`s after the theorem check, from Mathlib alone,
  that this product law satisfies (A1) whenever `F` has no atoms and the moment condition holds,
  so the theorem applies to it, and that (A1) can be met (by the uniform law on `[0, 1]`).
* **Bigeodesics.** A bigeodesic is a doubly infinite self-avoiding nearest-neighbour path
  `g : ℤ → ℤ²` every finite segment of which is a finite geodesic. `IsBigeodesic ω g` says that
  `g` is a nearest-neighbour path all of whose finite segments are geodesics; self-avoidance is
  the separate condition `Function.Injective g`.
* **The theorem** (`no_bigeodesic`). Under (A1), the event that a bigeodesic exists anywhere in
  `ℤ²` is measurable and has probability `0`. The event is not empty: when all weights are equal,
  every horizontal line is a bigeodesic (an elementary fact, not certified here).

The theorem is left unproved here. The solution proves the same statement from the library, and
leanprover/comparator checks that the two agree, definitions included.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffmanBigeo

/-! ## The lattice, the weights and the passage time -/

/-- The nearest-neighbour graph of `ℤ²`: `x` and `y` are adjacent when one is obtained from the
other by adding `(1, 0)` or `(0, 1)`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ y = x + (0, 1)

/-- The nearest-neighbour edges of `ℤ²`. -/
abbrev Edge : Type := grid.edgeSet

/-- Weight configurations `ω ∈ [0, ∞)^E`: a weight `ω e ≥ 0` on every edge. -/
abbrev Config : Type := Edge → ℝ≥0

/-- Under `P` the weights are independent, each with law `F`. -/
def IsIIDWeights (P : Measure Config) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge) (ω : Config) => ω e) P ∧ ∀ e : Edge, HasLaw (fun ω : Config => ω e) F P

/-- **Assumption (A1)** on the law `P` of the configuration: the weights are independent with a
common probability law `F` on `[0, ∞)`, `F` has no atoms, and the minimum of four independent
weights with law `F` has a finite second moment, `E[min(t₁, t₂, t₃, t₄)²] < ∞`. -/
def AssumptionA1 (P : Measure Config) : Prop :=
  ∃ F : Measure ℝ≥0, IsProbabilityMeasure F ∧ IsIIDWeights P F ∧ (∀ x : ℝ≥0, F {x} = 0) ∧
    ∫⁻ t, ((min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) : ℝ≥0∞) ^ 2
      ∂(Measure.pi fun _ : Fin 4 => F) < ∞

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

/-- The passage time `T(u, v)`: the infimum of the costs of the walks from `u` to `v`. -/
noncomputable def passageTime (ω : Config) (u v : ℤ × ℤ) : ℝ≥0 :=
  ⨅ p : grid.Walk u v, walkCost ω p

/-- A finite geodesic: a walk whose cost is the passage time between its endpoints. -/
def IsGeodesic (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) : Prop :=
  walkCost ω p = passageTime ω u v

/-! ## Bigeodesics -/

/-- The walk along a nearest-neighbour path `g`, from index `i`, of length `n`. -/
def raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) (i : ℕ) :
    (n : ℕ) → grid.Walk (g i) (g (i + n))
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (raySegment g hg i n).concat (hg (i + n))

/-- A one-sided geodesic path: a nearest-neighbour path `g : ℕ → ℤ²` each of whose finite
segments is a finite geodesic (self-avoidance is not required here). -/
def IsRay (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  ∃ hg : ∀ k, grid.Adj (g k) (g (k + 1)), ∀ i n, IsGeodesic ω (raySegment g hg i n)

/-- A doubly infinite nearest-neighbour path `g : ℤ → ℤ²` each of whose finite segments is a
finite geodesic: every forward tail `k ↦ g (i + k)` of it is a one-sided geodesic path. With
`Function.Injective g` (self-avoidance) this is a bigeodesic. -/
def IsBigeodesic (ω : Config) (g : ℤ → ℤ × ℤ) : Prop :=
  ∀ i : ℤ, IsRay ω (fun k : ℕ => g (i + k))

/-! ## The theorem -/

/-- **Absence of bigeodesics.** Under (A1), the event that a bigeodesic exists
anywhere in `ℤ²` is measurable and has probability `0`; so its complement is a single measurable
event of probability one on which there is no bigeodesic. -/
theorem no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 := by
  sorry

/-! ## (A1) can be met

Checked here, from Mathlib alone. First, for an atomless probability law `F` on `[0, ∞)` whose
minimum of four independent copies has a finite second moment, the product law
`Measure.infinitePi fun _ ↦ F` satisfies (A1). Second, such a law exists: the uniform law on
`[0, 1]` (the image of Lebesgue measure on `[0, 1]` in `ℝ≥0`), so some law of the configuration
satisfies (A1). -/

example (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ∀ x : ℝ≥0, F {x} = 0)
    (hmom : ∫⁻ t, ((min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) : ℝ≥0∞) ^ 2
      ∂(Measure.pi fun _ : Fin 4 => F) < ∞) :
    AssumptionA1 (Measure.infinitePi fun _ : Edge => F) :=
  ⟨F, inferInstance,
    ⟨iIndepFun_infinitePi (P := fun _ : Edge => F) (X := fun _ => id) fun _ => measurable_id,
      fun e => (measurePreserving_eval_infinitePi (fun _ : Edge => F) e).hasLaw⟩,
    hF, hmom⟩

example : ∃ P : Measure Config, IsProbabilityMeasure P ∧ AssumptionA1 P := by
  let F : Measure ℝ≥0 := (volume.restrict (Set.Icc (0 : ℝ) 1)).map Real.toNNReal
  have hm : Measurable Real.toNNReal := measurable_real_toNNReal
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure F := inferInstance
  have hle : ∀ᵐ x ∂F, x ≤ 1 := by
    rw [ae_map_iff hm.aemeasurable measurableSet_Iic]
    exact ae_restrict_of_forall_mem measurableSet_Icc fun y hy => Real.toNNReal_le_one.2 hy.2
  refine ⟨Measure.infinitePi fun _ : Edge => F, inferInstance, F, inferInstance,
    ⟨iIndepFun_infinitePi (P := fun _ : Edge => F) (X := fun _ => id) fun _ => measurable_id,
      fun e => (measurePreserving_eval_infinitePi (fun _ : Edge => F) e).hasLaw⟩, fun x => ?_, ?_⟩
  · rw [Measure.map_apply hm (measurableSet_singleton x),
      Measure.restrict_apply (hm (measurableSet_singleton x))]
    refine measure_mono_null (fun y hy => ?_) (Real.volume_singleton (a := (x : ℝ)))
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Icc] at hy ⊢
    rw [← hy.1, Real.coe_toNNReal _ hy.2.1]
  · refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp)
    filter_upwards [(Measure.tendsto_eval_ae_ae (i := (0 : Fin 4))).eventually hle] with t ht
    have h1 : (min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) ≤ 1 :=
      (min_le_left _ _).trans ((min_le_left _ _).trans ht)
    exact pow_le_one₀ zero_le (by exact_mod_cast h1)

end AhlbergHoffmanBigeo
