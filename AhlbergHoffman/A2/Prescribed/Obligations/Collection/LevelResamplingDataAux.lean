/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability
public import AhlbergHoffman.A2.PartB.TransferAux.Eligibility

/-!
# Eligible edges and input cutoff events for the level resampling

Helpers for `exists_level_resampling_data` (Part III, Section 2).  Here `g` is a
measurable selection of rays from `a` and `ℓ` a measurable selection of cutoff indices (the
length of the selected witnessing path `W`).  An edge is eligible when it lies in `E(K_{2n})`,
is heavy, and is traversed by `g` at an index `≥ ℓ`.  The eligible edges outside `E(K_n)` are
counted by the heavy edges of the geodesic between the two boundary points (A2 (vii)(b)); the input
cutoff events make this count hold from a measurable cutoff on.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

open PartB.Transfer

/-- Eligible edges: in `E(K_{2n})`, heavy, and traversed by the selected ray `g` at an index at
least the cutoff `ℓ`. -/
def levelResElig (ℓ : Config → ℕ) (g : Config → ℕ → ℤ × ℤ) (t : ℝ) (n : ℕ) (e : Edge) :
    Set Config :=
  {ω | PartB.IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧
    ∃ i : ℕ, ℓ ω ≤ i ∧ s(g ω i, g ω (i + 1)) = (e : Sym2 (ℤ × ℤ))}

/-- The finite input count: at least `γ n` eligible edges outside `E(K_n)`. -/
def levelResInputCount (ℓ : Config → ℕ) (g : Config → ℕ → ℤ × ℤ) (t γ : ℝ) (n : ℕ) :
    Set Config :=
  {ω | ∃ Q : Finset Edge,
    (∀ e ∈ Q, ¬ PartB.IsBoxEdge n e ∧ ω ∈ levelResElig ℓ g t n e) ∧ γ * n ≤ Q.card}

theorem measurableSet_levelResElig {ℓ : Config → ℕ} (hℓ : Measurable ℓ)
    {g : Config → ℕ → ℤ × ℤ} (hg : Measurable g) (t : ℝ) (n : ℕ) (e : Edge) :
    MeasurableSet (levelResElig ℓ g t n e) := by
  refine (measurableSet_const_pred (PartB.IsBoxEdge (2 * n) e)).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply e).coe_nnreal_real).inter ?_)
  apply measurableSet_some
  intro i
  have hcoord (j : ℕ) : Measurable (fun ω => g ω j) := (measurable_pi_apply j).comp hg
  refine (measurableSet_le hℓ measurable_const).inter ?_
  exact measurableSet_pred ((hcoord i).prodMk (hcoord (i + 1)))
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) => s(z.1, z.2) = (e : Sym2 (ℤ × ℤ)))

theorem measurableSet_levelResInputCount {ℓ : Config → ℕ} (hℓ : Measurable ℓ)
    {g : Config → ℕ → ℤ × ℤ} (hg : Measurable g) (t γ : ℝ) (n : ℕ) :
    MeasurableSet (levelResInputCount ℓ g t γ n) := by
  apply measurableSet_some
  intro Q
  refine MeasurableSet.inter ?_ (measurableSet_const_pred (γ * n ≤ Q.card))
  apply measurableSet_all
  intro e
  apply measurableSet_imp (measurableSet_const_pred (e ∈ Q))
  exact (measurableSet_const_pred (¬ PartB.IsBoxEdge n e)).inter
    (measurableSet_levelResElig hℓ hg t n e)

/-- Along a ray `g ω` of a metric configuration, the heavy-edge event from (vii)(b) eventually
yields the finite eligible count. -/
theorem eventually_levelResInputCount {ℓ : Config → ℕ} {g : Config → ℕ → ℤ × ℤ} {ω : Config}
    (hω : IsMetricConfig ω) {a : ℤ × ℤ} (hg : g ω ∈ rays ω a) {t γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᶠ n : ℕ in atTop, ω ∈ heavyEvent t γ n → ω ∈ levelResInputCount ℓ g t γ n := by
  filter_upwards [eventually_heavy_eligible_edges hω hg (∅ : Finset (ℤ × ℤ)) (ℓ ω) hγ]
    with n hn hheavy
  obtain ⟨F, hF, hcard⟩ := hn hheavy
  refine ⟨F, fun e he => ?_, hcard⟩
  obtain ⟨hout, hin, hweight, i, hi, hedge, -⟩ := hF e he
  exact ⟨hout, hin, hweight, i, hi, hedge⟩

/-- Measurable input cutoff events of probability tending to one, on which the heavy-edge event
gives the finite eligible count at every point of the domain `D`. -/
theorem exists_levelResCutoff_events (P : Measure Config) [IsProbabilityMeasure P]
    {ℓ : Config → ℕ} (hℓ : Measurable ℓ) {g : Config → ℕ → ℤ × ℤ} (hg : Measurable g)
    {D : Set Config} (hD : MeasurableSet D) {a : ℤ × ℤ}
    (hmetric : ∀ ω ∈ D, IsMetricConfig ω) (hray : ∀ ω ∈ D, g ω ∈ rays ω a)
    {t γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ K : ℕ → Set Config, (∀ n, MeasurableSet (K n)) ∧
      Tendsto (fun n => P (K n)) atTop (𝓝 1) ∧
      ∀ n ω, ω ∈ D ∩ K n ∩ heavyEvent t γ n → ω ∈ levelResInputCount ℓ g t γ n := by
  let K : ℕ → Set Config := fun n => {ω | ∀ r ≥ n,
    ω ∈ D → ω ∈ heavyEvent t γ r → ω ∈ levelResInputCount ℓ g t γ r}
  have hK (n : ℕ) : MeasurableSet (K n) := by
    apply measurableSet_all
    intro r
    apply measurableSet_imp (measurableSet_const_pred (n ≤ r))
    exact measurableSet_imp hD (measurableSet_imp (measurableSet_heavyEvent t γ r)
      (measurableSet_levelResInputCount hℓ hg t γ r))
  have hmono : Monotone K := by
    intro n n' hnn' ω hω r hr
    exact hω r (hnn'.trans hr)
  have hcover : (⋃ n, K n) = univ := by
    apply eq_univ_of_forall
    intro ω
    by_cases hω : ω ∈ D
    · obtain ⟨N, hN⟩ := eventually_atTop.1
        (eventually_levelResInputCount (ℓ := ℓ) (g := g) (hmetric ω hω) (hray ω hω) hγ
          (t := t))
      exact mem_iUnion.2 ⟨N, fun r hr _ => hN r hr⟩
    · exact mem_iUnion.2 ⟨0, fun _ _ hDω => (hω hDω).elim⟩
  refine ⟨K, hK, ?_, ?_⟩
  · have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
    simpa only [Function.comp_def, hcover, measure_univ] using hlim
  · intro n ω hω
    exact hω.1.2 n le_rfl hω.1.1 hω.2

end AhlbergHoffman.A2.Prescribed
