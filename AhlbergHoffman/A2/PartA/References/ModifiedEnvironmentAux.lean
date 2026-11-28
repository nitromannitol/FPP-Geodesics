/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.WeakLimitAux
public import AhlbergHoffman.A2.PartA.References.ModificationAux
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.R418.Exist.Main

/-!
# Endpoint slopes, reference construction: dominated measure with finite lower ancestors

Conditional on the barrier event (the finite barrier event, taken as the hypothesis `h09`), the second marginal
of the dominated modification coupling is a nonzero measure absolutely continuous with respect to the
weak limit whose lower ancestors of a fixed vertex are confined to a finite set.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "X" => R418.Exist.Xsp
local notation "πX" => R418.Exist.envOf
local notation "τX" => R418.Exist.shiftX
local notation "bX" => R418.Exist.bX
local notation "dX" => (fun (ξ : X) (x : Z2) => R418.Exist.succX ξ x - x)

theorem measurable_arrowPath_dX (y : Z2) (k : ℕ) :
    Measurable fun ξ : X => arrowPath (dX ξ) y k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_to_countable' fun c : Z2 => ?_
    have : (fun ξ : X => arrowPath (dX ξ) y (k + 1)) ⁻¹' {c} =
        ⋃ a : Z2, {ξ | arrowPath (dX ξ) y k = a} ∩ {ξ | R418.Exist.succX ξ a = c} := by
      ext ξ
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨arrowPath (dX ξ) y k, rfl, ?_⟩
        rw [arrowPath_succ] at h
        simpa using h
      · rintro ⟨a, ha, hc⟩
        rw [arrowPath_succ, ha]
        simpa using hc
    rw [this]
    refine MeasurableSet.iUnion fun a => MeasurableSet.inter ?_ ?_
    · exact (ih (measurableSet_singleton a))
    · exact (R418.Exist.measurable_succX a) (measurableSet_singleton c)

theorem measurableSet_finite_lower_ancestors (n : Z2) (N : ℤ) (K : Finset Z2) (x : Z2) :
    MeasurableSet {ξ : X | ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath (dX ξ)) (arrowPath (dX ξ) x k),
        normalCoord n z ≤ N → z ∈ K} := by
  have : {ξ : X | ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath (dX ξ)) (arrowPath (dX ξ) x k),
        normalCoord n z ≤ N → z ∈ K} =
      ⋂ k : ℕ, ⋂ z : Z2, ({ξ : X | ∃ j : ℕ, arrowPath (dX ξ) z j = arrowPath (dX ξ) x k}ᶜ ∪
        {_ξ : X | normalCoord n z ≤ N → z ∈ K}) := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_ancestors]
    constructor
    · intro h k z
      by_cases hz : ∃ j : ℕ, arrowPath (dX ξ) z j = arrowPath (dX ξ) x k
      · exact Or.inr (h k z hz)
      · exact Or.inl hz
    · intro h k z hz
      rcases h k z with h1 | h1
      · exact absurd hz h1
      · exact h1
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun z => MeasurableSet.union ?_ ?_
  · rw [Set.ofPred_exists]
    refine (MeasurableSet.iUnion fun j : ℕ => ?_).compl
    exact measurableSet_eq_fun (measurable_arrowPath_dX z j) (measurable_arrowPath_dX x k)
  · exact MeasurableSet.const _

theorem exists_dominated_measure_with_finite_lower_ancestors_of_barrier
    (h09 : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P],
      AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ →
      ∀ {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}, R418.IsStationaryExtension P Q τ π →
      ∀ {d : Ω → Z2 → Z2}, (∀ x, Measurable fun w => d w x) →
      (∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) →
      (∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) → ∀ (r : Plane →L[ℝ] ℝ), IsSupporting μ r →
      (∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r) → ∀ (n : Z2), n ∈ eightNormals →
      (∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) →
      ¬ (∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)) →
      ∃ (N : ℤ) (K : Finset Z2) (o v x : Z2) (F : Finset Edge) (lam : ℝ) (E : Set Ω),
      MeasurableSet E ∧ 0 < Q E ∧ 0 < lam ∧
      (∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)}) ∧ normalCoord n x ≤ N ∧
      ∀ w ∈ E,
      (∀ a ∈ ({o, v, x} : Set Z2), avoidsEdges (arrowPath (d w)) F a) ∧
      ∀ (ω' : Config) (d' : Z2 → Z2), IsMetricConfig ω' →
      (∀ a, arrowPath d' a ∈ rays ω' a) →
      (∀ e, π w e ≤ ω' e) → (∀ e, e ∉ F → ω' e = π w e) →
      (∀ e ∈ F, lam ≤ (ω' e : ℝ)) →
      (∀ a ∈ ({o, v, x} : Set Z2), arrowPath d' a = arrowPath (d w) a) →
      ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath d') (arrowPath d' x k),
      normalCoord n z ≤ N → z ∈ K)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) {ν : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hν : Tendsto (fun k => R418.Exist.lawPM r P (φ k)) atTop (𝓝 ν)) (hdir : ∀ᵐ ξ ∂(ν : Measure X), ∀ x, dir (arrowPath (dX ξ) x) ⊆ contactArc μ r) (hnc : ¬ (∀ᵐ ξ ∂(ν : Measure X), ∀ x y, Coalesce (arrowPath (dX ξ) x) (arrowPath (dX ξ) y))) :
    ∃ (R : Measure X) (n : Z2) (N : ℤ) (K : Finset Z2) (x : Z2),
      R ≪ (ν : Measure X) ∧ 0 < R Set.univ ∧ n ≠ 0 ∧ normalCoord n x ≤ N ∧
      ∀ᵐ ξ ∂R, ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath (dX ξ)) (arrowPath (dX ξ) x k),
        normalCoord n z ≤ N → z ∈ K := by
  obtain ⟨hE, -, hgeo, -, -⟩ := stationary_hitting_limit_properties P hP μ hμ r hr hφ hν
  have hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x :=
    isShapeNorm_planeRot hP.symmetric.1 hμ
  obtain ⟨n, hn, hcone⟩ := exists_axialDiagonal_pos_on_contactArc μ hrot hr
  have hd : ∀ x, Measurable fun ξ : X => dX ξ x := fun x =>
    (R418.Exist.measurable_succX x).sub measurable_const
  have hcov : ∀ᵐ ξ ∂(ν : Measure X), ∀ z x, dX (τX z ξ) x = dX ξ (x + z) := by
    refine Eventually.of_forall fun ξ z x => ?_
    simp only [R418.Exist.succX_shiftX]
    abel
  obtain ⟨N, K, o, v, x, F, lam, E, hEm, hEpos, hlam, htail, hxN, hbar⟩ :=
    h09 (Ω := X) hP μ hμ hE (d := dX) hd hcov hgeo r hr hdir n hn hcone hnc
  obtain ⟨Γ, C, hfst, hsnd, hmass, hae⟩ :=
    exists_dominated_hitting_limit_modification P hP r
      (R418.Exist.ne_zero_of_isSupporting hr) hφ hν F lam hlam htail E hEm hEpos
  have hsm : Measurable (Prod.snd : X × X → X) := measurable_snd
  have hfm : Measurable (Prod.fst : X × X → X) := measurable_fst
  have hac : Γ.map Prod.snd ≪ (ν : Measure X) := Measure.absolutelyContinuous_of_le_smul hsnd
  have hRuniv : Γ.map Prod.snd Set.univ = Γ Set.univ := by
    rw [Measure.map_apply hsm MeasurableSet.univ]; rfl
  have hpos : 0 < Γ Set.univ :=
    (ENNReal.div_pos_iff.2 ⟨hEpos.ne', by simp⟩).trans hmass
  refine ⟨Γ.map Prod.snd, n, N, K, x, hac, by rw [hRuniv]; exact hpos, ?_, hxN, ?_⟩
  · rintro rfl
    simp [Prod.ext_iff] at hn
  · have hmetric : ∀ᵐ ξ ∂(ν : Measure X), IsMetricConfig (πX ξ) := hE.ae_factor (ae_isMetricConfig P hP)
    have hmetric' := ae_of_ae_map hsm.aemeasurable (hac.ae_le hmetric : ∀ᵐ ξ ∂(Γ.map Prod.snd), _)
    have hgeo' := ae_of_ae_map hsm.aemeasurable (hac.ae_le hgeo : ∀ᵐ ξ ∂(Γ.map Prod.snd), _)
    have hE1 : ∀ᵐ q ∂Γ, q.1 ∈ E := by
      have : ∀ᵐ y ∂(Γ.map Prod.fst), y ∈ E := by
        rw [ae_iff]
        have h0 := hfst (Eᶜ)
        simp only [Measure.restrict_apply hEm.compl, compl_inter_self, measure_empty,
          nonpos_iff_eq_zero] at h0
        exact h0
      exact ae_of_ae_map hfm.aemeasurable this
    rw [ae_map_iff hsm.aemeasurable (measurableSet_finite_lower_ancestors n N K x)]
    filter_upwards [hae, hE1, hmetric', hgeo'] with q hq hqE hqm hqg
    obtain ⟨h1, h2, h3, h4⟩ := hq
    obtain ⟨havoid, himp⟩ := hbar q.1 hqE
    exact himp (πX q.2) (dX q.2) hqm hqg h1 h2 h3 (fun a ha => h4 a (havoid a ha))
