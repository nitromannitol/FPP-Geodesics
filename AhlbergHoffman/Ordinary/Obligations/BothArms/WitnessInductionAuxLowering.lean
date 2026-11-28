/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WitnessInductionAuxMeasurable
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MapUpdateProdEq
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopes
public import AhlbergHoffman.Ordinary.Obligations.BothArms.GradientAlongLine
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LoweredLineIsWitness
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LoweredEdgeInWitnessSet
public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Probability.ConditionalProbability

/-!
# Helpers for the induction step of Section 12: the lowering argument

Source: Part I, Section 12.

* `ae_forall_ae_update_mem`: an almost sure property of the configuration holds, for almost every configuration and every
  edge, after replacing the weight of that edge by an independent draw of the weight law;
* `exists_ray_lowering`: on the event `A` (a witness at `m`, none at `m + 1`), once the Busemann-linearity of rays,
  the shape asymptotics at every root and the resampling property hold, the forward arm of a witness is an injective ray
  from `o` such that lowering any of its heavy edges to a value `s ≤ l` puts the lowered edge in `D n` of the output.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.WitnessInductionAux

/-- Resampling one edge keeps an almost sure property: for almost every `ω`, for every edge `e`, almost every fresh
draw `s` of the weight law gives a configuration `update ω e s` still in `G` (when `G` has full measure). -/
theorem ae_forall_ae_update_mem {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) {G : Set Config} (hG : ∀ᵐ ω ∂P, ω ∈ G) :
    ∀ᵐ ω ∂P, ∀ e : Edge, ∀ᵐ s ∂F, Function.update ω e s ∈ G := by
  rw [ae_all_iff]
  intro e
  have hmap := map_update_prod_eq P F hPF e
  have hmeas : Measurable (fun p : Config × ℝ≥0 => Function.update p.1 e p.2) :=
    measurable_update'
  have h1 : ∀ᵐ p ∂(P.prod F), Function.update p.1 e p.2 ∈ G :=
    ae_of_ae_map hmeas.aemeasurable (by rw [hmap]; exact hG)
  exact Measure.ae_ae_of_ae_prod h1

/-- A configuration is *good* when all weights are positive and any two sites are joined by exactly one geodesic walk. -/
def Good (ω : Config) : Prop :=
  (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p

/-- **The lowering argument.** Let `ω` carry a witness `q` at level `m` and no witness at level `m + 1`, and suppose the
rays of `ω` are Busemann-linear, the rooted shape asymptotics hold at every root and almost every resampling of every
edge is good. Then the forward arm of `q` is an injective ray from `o` such that lowering any of its heavy edges to a
value `s ≤ l` puts that edge in the set `D n` of the lowered configuration, for almost every fresh value. -/
theorem exists_ray_lowering (μ : PlaneNorm) (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (l h : ℝ≥0) (J : Set (Plane →L[ℝ] ℝ)) (hJ : IsClosed J)
    (hJs : ∀ f ∈ J, IsSupporting μ f ∧ ∀ u ∈ contactArc μ f, 0 < u 1)
    (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (hδ : 0 < δ) (hδh : δ ≤ (h : ℝ) - l) (m : ℕ) (ω : Config)
    (hlin : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
      ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    (hshape : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hres : ∀ e : Edge, ∀ᵐ s ∂F, Good (Function.update ω e s))
    (hA₁ : ∃ q, Witness μ J o n₀ I δ ((m : ℝ) * δ) ω q)
    (hA₂ : ¬ ∃ q, Witness μ J o n₀ I δ (((m + 1 : ℕ) : ℝ) * δ) ω q) :
    ∃ g ∈ rays ω o, Function.Injective g ∧ ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i < n →
      h < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)),
        R413.toEdge (g i) (g (i + 1)) ∈ bonds μ J o n₀ I δ (((m + 1 : ℕ) : ℝ) * δ) n
          (Function.update ω (R413.toEdge (g i) (g (i + 1))) s) := by
  obtain ⟨q, hq⟩ := hA₁
  obtain ⟨hinj, hb, h0, hg, -, -⟩ := id hq
  have hup : Bigeo.upperArm q ∈ rays ω o := by simpa [h0] using Bigeo.upperArm_mem_rays hb
  have hlo : Bigeo.lowerArm q ∈ rays ω o := by simpa [h0] using Bigeo.lowerArm_mem_rays hb
  refine ⟨Bigeo.upperArm q, hup, Bigeo.injective_upperArm hinj, 0, ?_⟩
  -- the slope `ρ` of the forward arm and `-ρ` of the backward arm
  obtain ⟨ρ, hρ, hl, hd⟩ := hlin o _ hup (Bigeo.injective_upperArm hinj)
  obtain ⟨ρ', hρ', hl', hd'⟩ := hlin o _ hlo (Bigeo.injective_lowerArm hinj)
  have hn : ρ' = -ρ := eq_neg_of_add_eq_zero_right (add_eq_zero_of_isBigeodesic ω q hb ρ ρ' hl hl')
  subst hn
  -- the gradients along the line tend to `ρ`, so `ρ` lies in the closed set `J`
  have ht : Tendsto (fun j : ℕ => fderiv ℝ (⇑μ.1) (toPlane (q j - q 0))) atTop (𝓝 ρ) := by
    rw [tendsto_def]
    intro V hV
    obtain ⟨n, hn⟩ := eventually_fderiv_mem_of_directions μ hdiff q hinj ρ hρ hd hd' V hV
    exact eventually_atTop.2 ⟨n, fun j hj => (hn j hj).1⟩
  have hρJ : ρ ∈ J :=
    hJ.mem_of_tendsto ht (eventually_atTop.2 ⟨n₀, fun j hj => by simpa only [h0] using (hg j hj).1⟩)
  have hρc : ∀ u ∈ contactArc μ ρ, 0 < u 1 := (hJs ρ hρJ).2
  have hlh : (l : ℝ) < h := by
    have : (0 : ℝ) < h - l := lt_of_lt_of_le hδ hδh
    linarith
  intro n i _ hin hi
  have hge : R413.toEdge (Bigeo.upperArm q i) (Bigeo.upperArm q (i + 1)) =
      R413.toEdge (q (i : ℤ)) (q ((i : ℤ) + 1)) := by
    simp [Bigeo.upperArm]
  rw [hge] at hi ⊢
  have h1 : ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)), s ≤ l :=
    ProbabilityTheory.ae_cond_mem measurableSet_Iic
  have h2 : ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)),
      Good (Function.update ω (R413.toEdge (q (i : ℤ)) (q ((i : ℤ) + 1))) s) :=
    ProbabilityTheory.cond_absolutelyContinuous (hres _)
  filter_upwards [h1, h2] with s hs hG
  have hsl : (s : ℝ) ≤ l := NNReal.coe_le_coe.2 hs
  have hhw : (h : ℝ) < ω (R413.toEdge (q (i : ℤ)) (q ((i : ℤ) + 1))) := NNReal.coe_lt_coe.2 hi
  have hsw : (s : ℝ) + δ < ω (R413.toEdge (q (i : ℤ)) (q ((i : ℤ) + 1))) := by linarith
  have hs' : s ≤ ω (R413.toEdge (q (i : ℤ)) (q ((i : ℤ) + 1))) :=
    NNReal.coe_le_coe.1 (by linarith)
  have hW' := isWitness_update_succ ω μ J o n₀ I δ hδ m q hq ρ hρ hρc hl hl' hshape i s hsw
  exact mem_witnessBonds_of_update ω μ J o n₀ I δ m q hq i s hs' hG.1 hG.2 hW' hA₂ n hin

end AhlbergHoffman.Ordinary.WitnessInductionAux
