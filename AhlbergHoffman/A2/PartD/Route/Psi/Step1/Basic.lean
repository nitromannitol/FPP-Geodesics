/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowStabilization
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurable
public import AhlbergHoffman.A2.PartD.Route.CellBlocks
public import AhlbergHoffman.A2.PartD.Route.Psi.CellAveragesAux
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.Psi.S6S9
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability
public import AhlbergHoffman.A2.PartD.Route.Psi.LabelPortmanteau

/-!
# Step 1 of the proof of the flow-label proposition: common tools

The label space `Z = Bool × (ℤ² × ℤ²) × (ℤ² × ℤ²)`, the closed sets `F_stab`, `F_ord`, the full
measurable event of good configurations, and the pointwise flow identities at good rays.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

/-- The countable discrete label space `Z` of Step 1. -/
abbrev Step1Z : Type := Bool × ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))

instance step1InstCompletelyMetrizableFlow : TopologicalSpace.IsCompletelyMetrizableSpace FlowSpace :=
  inferInstance

instance step1InstBorelZFlow : BorelSpace (Step1Z × FlowSpace) := Prod.borelSpace

instance step1InstOpensZFlow : OpensMeasurableSpace (Step1Z × FlowSpace) := inferInstance

theorem flowValue_eq_step1FlowAt (φ : FlowSpace) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (n : ℕ) :
    (step1FlowAt φ v (g (n - 1), g n)) = step1FlowAt φ v (g (n - 1), g n) := rfl

private theorem step1_continuous_flowAt (v : ℤ × ℤ) (xy : (ℤ × ℤ) × (ℤ × ℤ)) :
    Continuous fun φ : FlowSpace => step1FlowAt φ v xy := by
  unfold step1FlowAt
  by_cases h : grid.Adj xy.1 xy.2
  · simp only [h, dite_true]
    exact continuous_subtype_val.comp
      ((continuous_apply (⟨(xy.1, xy.2), h⟩ : DirEdge)).comp (continuous_apply v))
  · simp only [h, dite_false]
    exact continuous_const

theorem step1_continuous_flowAt_label (v : ℤ × ℤ) (f : Step1Z → (ℤ × ℤ) × (ℤ × ℤ)) :
    Continuous fun q : Step1Z × FlowSpace => step1FlowAt q.2 v (f q.1) :=
  continuous_prod_of_discrete_left.2 fun z => step1_continuous_flowAt v (f z)

/-- `F_stab`. -/
def step1Fstab (v : ℤ × ℤ) : Set (Step1Z × FlowSpace) :=
  {q | q.1.1 = false ∨ step1FlowAt q.2 v q.1.2.1 = step1FlowAt q.2 v q.1.2.2}

/-- `F_ord`. -/
def step1Ford (u v : ℤ × ℤ) : Set (Step1Z × FlowSpace) :=
  {q | q.1.1 = false ∨ step1FlowAt q.2 u q.1.2.1 ≤ step1FlowAt q.2 v q.1.2.2}

private theorem step1_closed_flag : IsClosed {q : Step1Z × FlowSpace | q.1.1 = false} :=
  (isClosed_discrete ({false} : Set Bool)).preimage (continuous_fst.comp continuous_fst)

theorem isClosed_step1Fstab (v : ℤ × ℤ) : IsClosed (step1Fstab v) :=
  step1_closed_flag.union (isClosed_eq (step1_continuous_flowAt_label v fun z => z.2.1)
    (step1_continuous_flowAt_label v fun z => z.2.2))

theorem isClosed_step1Ford (u v : ℤ × ℤ) : IsClosed (step1Ford u v) :=
  step1_closed_flag.union (isClosed_le (step1_continuous_flowAt_label u fun z => z.2.1)
    (step1_continuous_flowAt_label v fun z => z.2.2))

/-- Good configurations: the almost sure properties used in Step 1. -/
def Step1Good (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (ω : Config) : Prop :=
  IsMetricConfig ω ∧ (∀ x, Gm ω x ∈ rays ω x) ∧ (∀ x y, Coalesce (Gm ω x) (Gm ω y)) ∧
    ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω)

theorem step1_exists_good (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) (hΩs : IsOmegaStar P Gm Ωs)
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgmax : ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
      Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω)) :
    ∃ G : Set Config, MeasurableSet G ∧ P Gᶜ = 0 ∧ ∀ ω ∈ G, Step1Good Gm gmax ω ∧ ω ∈ Ωs := by
  have hae : ∀ᵐ ω ∂P, Step1Good Gm gmax ω ∧ ω ∈ Ωs := by
    filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1, hGm.1.2.2.2, hgmax, hΩs.ae_mem] with ω h1 h2 h3 h4 hωs
    exact ⟨⟨h1, h2, h3, h4⟩, hωs⟩
  have h0 : P {ω | ¬ (Step1Good Gm gmax ω ∧ ω ∈ Ωs)} = 0 := ae_iff.1 hae
  refine ⟨(toMeasurable P {ω | ¬ (Step1Good Gm gmax ω ∧ ω ∈ Ωs)})ᶜ, (measurableSet_toMeasurable _ _).compl,
    ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]; exact h0
  · intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)

theorem measurable_coord_of_canonical {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable Gm) (x : ℤ × ℤ) (k : ℕ) : Measurable fun ω => Gm ω x k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hG)

/-- At a good configuration, `φ_N` along a `k`-good ray is the cell mass. -/
theorem step1_flowValue_eq_cellMass (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) {ω : Config} (hω : IsMetricConfig ω) (hωs : ω ∈ Ωs)
    {v : ℤ × ℤ} (hEc : Coalesce (Gm ω 0) (Gm ω v)) {k : ℕ} {g : ℕ → ℤ × ℤ}
    (hg : IsGoodRay (Gm ω v) ω v k g) (hk : 1 ≤ k) (N : ℕ) (U : ℤ × ℤ) {n : ℕ} (hn : k ≤ n) :
    (step1FlowAt (flowN M Gm Ωs N ω U) v (g (n - 1), g n)) = cellMass M (Gm ω 0) N ω U v g := by
  have hadj : grid.Adj (g (n - 1)) (g n) := by
    have := hg.1.2.1 (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  unfold step1FlowAt
  simp only [hadj, dite_true]
  exact flowN_eq_cellMass_of_isGoodRay_proof hω hωs M Gm hEc hg N U hn
    ⟨(g (n - 1), g n), hadj⟩ rfl

/-- The complement of a Borel event of the pair has flow-law mass at most that of the bad offsets. -/
theorem step1_flowLaw_compl_le (P : Measure Config) [IsProbabilityMeasure P]
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (N : ℕ)
    (hae : AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2))
      (P.prod (uniformBox N)))
    {S : Set (Config × FlowSpace)} (hS : MeasurableSet S) {G : Set Config} (hG : P Gᶜ = 0)
    {B : Set (ℤ × ℤ)} (hsub : ∀ ω ∈ G, ∀ U, U ∉ B → (ω, flowN M Gm Ωs N ω U) ∈ S) :
    flowLaw P M Gm Ωs N hae Sᶜ ≤ uniformBox N B := by
  unfold flowLaw
  rw [Measure.map_apply_of_aemeasurable hae hS.compl]
  have hsubset : (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) ⁻¹' Sᶜ ⊆
      Gᶜ ×ˢ univ ∪ univ ×ˢ B := by
    rintro ⟨ω, U⟩ hp
    by_contra hc
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, not_not, mem_compl_iff]
      at hc
    exact hp (hsub ω hc.1 U hc.2)
  calc (P.prod (uniformBox N)) _ ≤ (P.prod (uniformBox N)) (Gᶜ ×ˢ univ ∪ univ ×ˢ B) :=
        measure_mono hsubset
    _ ≤ (P.prod (uniformBox N)) (Gᶜ ×ˢ univ) + (P.prod (uniformBox N)) (univ ×ˢ B) :=
        measure_union_le _ _
    _ = uniformBox N B := by
        rw [Measure.prod_prod, Measure.prod_prod, hG]; simp

theorem step1_one_sub_le (μ : Measure (Config × FlowSpace)) [IsProbabilityMeasure μ]
    {S : Set (Config × FlowSpace)} (hS : MeasurableSet S) {c : ℝ≥0∞} (h : μ Sᶜ ≤ c) :
    1 - c ≤ μ S := by
  have := prob_compl_eq_one_sub (μ := μ) hS.compl
  rw [compl_compl] at this
  rw [this]
  exact tsub_le_tsub_left h 1

end AhlbergHoffman.A2.PartD
