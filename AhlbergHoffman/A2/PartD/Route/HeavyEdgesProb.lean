/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesRay
public import Mathlib.MeasureTheory.Integral.Indicator
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# The good events for eligible heavy edges (probabilistic part)

The three events (geodesic lengths in `K_{2n}`, heavy edges on geodesics from `∂K_n` to `∂K_{2n}`, and
the passage times from `0` to points of `K_{2n}` at most `B n`) are measurable, and their probabilities
tend to `1` under A2.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

/-- A countable family of measurable events indexed by lattice points and walks. -/
private instance heavyCountableWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

theorem heavy_tendsto_compl {P : Measure Config} [IsProbabilityMeasure P] {A : ℕ → Set Config}
    (hA : ∀ n, MeasurableSet (A n)) (hA1 : Tendsto (fun n => P (A n)) atTop (𝓝 1)) :
    Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0) := by
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) hA1 (Or.inl ENNReal.one_ne_top)
  simp only [tsub_self] at this
  refine this.congr fun n => ?_
  rw [prob_compl_eq_one_sub (hA n)]

theorem heavy_tendsto_of_compl {P : Measure Config} [IsProbabilityMeasure P] {A : ℕ → Set Config}
    (hA : ∀ n, MeasurableSet (A n)) (h : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => P (A n)) atTop (𝓝 1) := by
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) h (Or.inl ENNReal.one_ne_top)
  simp only [tsub_zero] at this
  refine this.congr fun n => ?_
  rw [prob_compl_eq_one_sub (hA n), ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

theorem heavy_tendsto_inter {P : Measure Config} [IsProbabilityMeasure P] {A B : ℕ → Set Config}
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hA1 : Tendsto (fun n => P (A n)) atTop (𝓝 1)) (hB1 : Tendsto (fun n => P (B n)) atTop (𝓝 1)) :
    Tendsto (fun n => P (A n ∩ B n)) atTop (𝓝 1) := by
  refine heavy_tendsto_of_compl (fun n => (hA n).inter (hB n)) ?_
  have hs := (heavy_tendsto_compl hA hA1).add (heavy_tendsto_compl hB hB1)
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => zero_le)
    fun n => ?_
  simp only [compl_inter]
  exact measure_union_le _ _

theorem heavy_tendsto_of_ae_eventually {P : Measure Config} [IsProbabilityMeasure P] {E : ℕ → Set Config}
    (hE : ∀ n, MeasurableSet (E n)) (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ E n) :
    Tendsto (fun n => P (E n)) atTop (𝓝 1) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
    (A := univ) MeasurableSet.univ hE (by
      filter_upwards [h] with ω hω
      filter_upwards [hω] with n hn
      simp [hn])
  simpa using this

/-- Geodesic paths between points of `K_{2n}` have length at most `L · 2n`. -/
def heavyEventLen (L : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
    ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)}

/-- Geodesic paths from `∂K_n` to `∂K_{2n}` have more than `γ` times their length edges of weight `> t`. -/
def heavyEventHeavy (t γ : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : ℤ × ℤ, max |x.1| |x.2| = n → max |y.1| |y.2| = 2 * n → ∀ p : grid.Walk x y, p.IsPath →
    IsGeodesic ω p → γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)}

/-- Passage times from `0` to points of `K_{2n}` are at most `B n`. -/
def heavyEventShape (B : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ z : ℤ × ℤ, max |z.1| |z.2| ≤ ((2 * n : ℕ) : ℤ) → (passageTime ω 0 z : ℝ) ≤ B * n}

private theorem heavy_measurableSet_geodesic {u v : ℤ × ℤ} (p : grid.Walk u v) :
    MeasurableSet {ω : Config | IsGeodesic ω p} := by
  change MeasurableSet {ω : Config | walkCost ω p = passageTime ω u v}
  exact measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime u v)

private theorem heavy_measurable_countP (t : ℝ) (l : List (grid.Dart)) :
    Measurable fun ω : Config => l.countP (fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ)) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_lt measurable_const ((measurable_pi_apply (⟨d.edge, d.edge_mem⟩ : Edge)).coe_nnreal_real)

/-- A set of the form `{ω | c → q ω}` with `c` a proposition is measurable when `q` is. -/
private theorem heavy_measurableSet_imp {c : Prop} {S : Set Config} (hS : MeasurableSet S) :
    MeasurableSet {ω : Config | c → ω ∈ S} := by
  by_cases hc : c
  · simp [hc, hS]
  · simp [hc]

private theorem heavy_measurableSet_geo_imp {u v : ℤ × ℤ} (p : grid.Walk u v) {Q : Set Config}
    (hQ : MeasurableSet Q) : MeasurableSet {ω : Config | IsGeodesic ω p → ω ∈ Q} := by
  have : {ω : Config | IsGeodesic ω p → ω ∈ Q} = {ω : Config | IsGeodesic ω p}ᶜ ∪ Q := by
    ext ω; simp [imp_iff_not_or]
  rw [this]
  exact (heavy_measurableSet_geodesic p).compl.union hQ

theorem measurableSet_heavyEventLen (L : ℝ) (n : ℕ) : MeasurableSet (heavyEventLen L n) := by
  have : heavyEventLen L n = ⋂ x : ℤ × ℤ, ⋂ y : ℤ × ℤ, ⋂ p : grid.Walk x y,
      {ω : Config | (max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) ∧ max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) ∧
        p.IsPath) → ω ∈ {ω' : Config | IsGeodesic ω' p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)}} := by
    ext ω
    simp only [heavyEventLen, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h x y p hc => h x y hc.1 hc.2.1 p hc.2.2,
      fun h x y h1 h2 p h3 => h x y p ⟨h1, h2, h3⟩⟩
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter fun p => ?_
  refine heavy_measurableSet_imp (heavy_measurableSet_geo_imp p ?_)
  exact MeasurableSet.const _

theorem measurableSet_heavyEventHeavy (t γ : ℝ) (n : ℕ) : MeasurableSet (heavyEventHeavy t γ n) := by
  have : heavyEventHeavy t γ n = ⋂ x : ℤ × ℤ, ⋂ y : ℤ × ℤ, ⋂ p : grid.Walk x y,
      {ω : Config | (max |x.1| |x.2| = n ∧ max |y.1| |y.2| = 2 * n ∧ p.IsPath) →
        ω ∈ {ω' : Config | IsGeodesic ω' p → ω' ∈ {ω'' : Config | γ * p.length <
          (p.darts.countP fun d => t < (ω'' ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)}}} := by
    ext ω
    simp only [heavyEventHeavy, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h x y p hc => h x y hc.1 hc.2.1 p hc.2.2,
      fun h x y h1 h2 p h3 => h x y p ⟨h1, h2, h3⟩⟩
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter fun p => ?_
  refine heavy_measurableSet_imp (heavy_measurableSet_geo_imp p ?_)
  exact measurableSet_lt measurable_const
    (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (heavy_measurable_countP t p.darts)))

theorem measurableSet_heavyEventShape (B : ℝ) (n : ℕ) : MeasurableSet (heavyEventShape B n) := by
  have : heavyEventShape B n = ⋂ z : ℤ × ℤ,
      {ω : Config | max |z.1| |z.2| ≤ ((2 * n : ℕ) : ℤ) → ω ∈ {ω' : Config | (passageTime ω' 0 z : ℝ) ≤ B * n}} := by
    ext ω
    simp [heavyEventShape]
  rw [this]
  refine MeasurableSet.iInter fun z => heavy_measurableSet_imp ?_
  exact measurableSet_le (Shape.measurable_passageTime 0 z).coe_nnreal_real measurable_const

private theorem heavy_toPlane_norm_le (z : ℤ × ℤ) {m : ℝ} (hm : 0 ≤ m) (h1 : |(z.1 : ℝ)| ≤ m)
    (h2 : |(z.2 : ℝ)| ≤ m) : ‖toPlane z‖ ≤ 2 * m := by
  have hsq := AhlbergHoffman.Convex.norm_sq_eq (toPlane z)
  have e0 : (toPlane z) 0 = (z.1 : ℝ) := by simp [toPlane]
  have e1 : (toPlane z) 1 = (z.2 : ℝ) := by simp [toPlane]
  rw [e0, e1] at hsq
  have a1 : (z.1 : ℝ) ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 : (z.2 : ℝ) ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [norm_nonneg (toPlane z)]

private theorem heavy_toPlane_norm_pos {z : ℤ × ℤ} (hz : z ≠ 0) : 0 < ‖toPlane z‖ := by
  rw [norm_pos_iff]
  intro h
  apply hz
  have e0 : (toPlane z) 0 = (z.1 : ℝ) := by simp [toPlane]
  have e1 : (toPlane z) 1 = (z.2 : ℝ) := by simp [toPlane]
  have h0 : (z.1 : ℝ) = 0 := by rw [← e0, h]; rfl
  have h1 : (z.2 : ℝ) = 0 := by rw [← e1, h]; rfl
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- **Shape bound on the box**: with probability `1 - o(1)`, `T(0, z) ≤ B n` for all `z ∈ K_{2n}`. -/
theorem heavy_exists_shape (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ B : ℝ, 0 ≤ B ∧ Tendsto (fun n => P (heavyEventShape B n)) atTop (𝓝 1) := by
  classical
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  refine ⟨4 * (C + 1) + 1, by positivity, heavy_tendsto_of_ae_eventually
    (measurableSet_heavyEventShape _) ?_⟩
  filter_upwards [hμ] with ω hω
  have hev := hω.eventually (eventually_lt_nhds (one_pos : (0 : ℝ) < 1))
  rw [Filter.eventually_cofinite] at hev
  set F : Finset (ℤ × ℤ) := insert 0 hev.toFinset with hF
  set R : ℝ := ∑ z ∈ F, (passageTime ω 0 z : ℝ) with hR
  refine eventually_atTop.2 ⟨⌈R⌉₊, fun n hn => ?_⟩
  have hRn : R ≤ n := (Nat.le_ceil R).trans (by exact_mod_cast hn)
  intro z hz
  have hz' : max |z.1| |z.2| ≤ 2 * (n : ℤ) := by simpa using hz
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hzF : z ∈ F
  · have : (passageTime ω 0 z : ℝ) ≤ R :=
      Finset.single_le_sum (f := fun z => (passageTime ω 0 z : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hzF
    nlinarith
  · have hz0 : z ≠ 0 := fun h => hzF (h ▸ Finset.mem_insert_self _ _)
    have hzS : z ∉ {z | ¬ |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖ < 1} := by
      intro h
      exact hzF (Finset.mem_insert_of_mem (by simpa using h))
    have hlt : |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖ < 1 := by simpa using hzS
    have hpos := heavy_toPlane_norm_pos hz0
    rw [div_lt_one hpos] at hlt
    have h1 : |(z.1 : ℝ)| ≤ 2 * n := by
      have : |z.1| ≤ 2 * (n : ℤ) := (le_max_left _ _).trans hz'
      exact_mod_cast this
    have h2 : |(z.2 : ℝ)| ≤ 2 * n := by
      have : |z.2| ≤ 2 * (n : ℤ) := (le_max_right _ _).trans hz'
      exact_mod_cast this
    have hnorm := heavy_toPlane_norm_le z (by positivity) h1 h2
    have hμz := hC (toPlane z)
    have := (abs_lt.1 hlt).2
    nlinarith

end AhlbergHoffman.A2.PartD
