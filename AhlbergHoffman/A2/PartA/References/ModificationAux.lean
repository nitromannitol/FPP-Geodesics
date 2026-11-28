/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.FiniteEnergyAux
public import AhlbergHoffman.A2.PartA.References.ModificationAuxLimits

/-!
# Endpoint slopes: a dominated modification of a hitting limit

The proof recomputes both finite-target
states at a common level, takes a dominated joint limit, and only then restricts
the first state to the requested measurable event. Finite-geodesic length tails
control possible late visits to the modified edges; no continuity of measurable
geodesic selectors is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)
local notation "X" => R418.Exist.Xsp
local notation "πX" => R418.Exist.envOf
local notation "dX" => (fun (ξ : X) (x : Z2) => R418.Exist.succX ξ x - x)

private theorem exists_probability_upward_coupling
    (P : Measure Config) [IsProbabilityMeasure P] (hP : HasUpwardFiniteEnergy P)
    (F : Finset Edge) (lam : ℝ) (hlam : 0 < lam)
    (htail : ∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)})
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (A : ProbabilityMeasure (Config × Config)) (m C : ℝ≥0), 0 < m ∧
      1 < (m : ℝ≥0∞) + ENNReal.ofReal δ ∧
      (A : Measure (Config × Config)).map Prod.fst ≤ m⁻¹ • P ∧
      (A : Measure (Config × Config)).map Prod.snd ≤ (m⁻¹ * C) • P ∧
      ∀ᵐ q ∂(A : Measure (Config × Config)), (∀ e, q.1 e ≤ q.2 e) ∧
        (∀ e, e ∉ F → q.2 e = q.1 e) ∧ ∀ e ∈ F, lam ≤ (q.2 e : ℝ) := by
  obtain ⟨Γ, C, hfst, hsnd, hmass, hΓ⟩ :=
    exists_upward_finite_edge_coupling P hP F lam hlam htail δ hδ
  have hle : Γ univ ≤ 1 := by
    calc Γ univ = (Γ.map Prod.fst) univ := by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
      _ ≤ P univ := hfst _
      _ = 1 := measure_univ
  have : IsFiniteMeasure Γ := ⟨hle.trans_lt (by simp)⟩
  have hΓne : Γ ≠ 0 := by
    intro hz
    have hδle : ENNReal.ofReal δ ≤ 1 := by
      exact_mod_cast (ENNReal.ofReal_le_ofReal hδ1.le)
    have hmass' : 1 < ENNReal.ofReal δ := by simpa [hz] using hmass
    exact not_le_of_gt hmass' hδle
  let J : FiniteMeasure (Config × Config) := ⟨Γ, inferInstance⟩
  let A := J.normalize
  let m := J.mass
  have hJne : J ≠ 0 := by
    intro hz
    exact hΓne (congrArg FiniteMeasure.toMeasure hz)
  have hm : 0 < m := pos_iff_ne_zero.2 (J.mass_nonzero_iff.2 hJne)
  have hAnorm : (A : Measure (Config × Config)) = m⁻¹ • Γ :=
    J.toMeasure_normalize_eq_of_nonzero hJne
  refine ⟨A, m, C, hm, ?_, ?_, ?_, ?_⟩
  · have hmco : (m : ℝ≥0∞) = Γ univ := FiniteMeasure.ennreal_mass (μ := J)
    rw [hmco]
    exact hmass
  · rw [hAnorm, Measure.map_smul _ measurable_fst.aemeasurable]
    exact smul_le_smul_left _ hfst
  · rw [hAnorm, Measure.map_smul _ measurable_snd.aemeasurable, mul_smul]
    exact smul_le_smul_left _ hsnd
  · rw [hAnorm]
    exact Measure.smul_absolutelyContinuous.ae_le hΓ

/-- A positive part of any finite-target hitting limit admits a dominated upward
modification, preserving all its rays which avoid the modified edges. -/
theorem exists_dominated_hitting_limit_modification
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (r : Plane →L[ℝ] ℝ) (hr : r ≠ 0)
    {ν : ProbabilityMeasure X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun k => R418.Exist.lawPM r P (φ k)) atTop (𝓝 ν))
    (F : Finset Edge) (lam : ℝ) (hlam : 0 < lam)
    (htail : ∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)})
    (E : Set X) (hE : MeasurableSet E) (hpos : 0 < (ν : Measure X) E) :
    ∃ (Γ : Measure (X × X)) (C : ℝ≥0),
      Γ.map Prod.fst ≤ (ν : Measure X).restrict E ∧
      Γ.map Prod.snd ≤ C • (ν : Measure X) ∧
      (ν : Measure X) E / 2 < Γ Set.univ ∧
      ∀ᵐ q ∂Γ, (∀ e, πX q.1 e ≤ πX q.2 e) ∧
        (∀ e, e ∉ F → πX q.2 e = πX q.1 e) ∧
        (∀ e ∈ F, lam ≤ (πX q.2 e : ℝ)) ∧
        ∀ x, avoidsEdges (arrowPath (dX q.1)) F x →
          arrowPath (dX q.2) x = arrowPath (dX q.1) x := by
  have hp0 : 0 < ((ν : Measure X) E).toReal :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hp1 : ((ν : Measure X) E).toReal ≤ 1 := by
    exact_mod_cast ENNReal.toReal_mono (by simp) (prob_le_one (μ := (ν : Measure X)))
  let δ : ℝ := ((ν : Measure X) E).toReal / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨A, m, C, hm, hmass, hAfst, hAsnd, hA⟩ :=
    exists_probability_upward_coupling P hP.upwardFiniteEnergy F lam hlam htail δ hδ hδ1
  have hb (n : ℕ) := Modification.pairLaw_marginal_bounds r
    (A : Measure (Config × Config)) P m⁻¹ (m⁻¹ * C) hAfst hAsnd (φ n)
  obtain ⟨κ, ψ, hψ, hκ⟩ := Modification.exists_joint_subseq_of_marginal_bounds
    (fun n => Modification.pairLaw r (A : Measure (Config × Config)) (φ n))
    (fun n => R418.Exist.lawPM r P (φ n))
    (Modification.isTightMeasureSet_lawPM r hr P φ) m⁻¹ (m⁻¹ * C)
    (fun n => (hb n).1) (fun n => (hb n).2)
  have hνψ := hν.comp hψ.tendsto_atTop
  have hκfst := Modification.map_le_smul_of_tendsto hκ hνψ continuous_fst m⁻¹
    (fun n => (hb (ψ n)).1)
  have hκsnd := Modification.map_le_smul_of_tendsto hκ hνψ continuous_snd (m⁻¹ * C)
    (fun n => (hb (ψ n)).2)
  let J : Measure (X × X) := m • (κ : Measure (X × X))
  have hJfst : J.map Prod.fst ≤ (ν : Measure X) := by
    change (m • (κ : Measure (X × X))).map Prod.fst ≤ (ν : Measure X)
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
    calc m • (κ : Measure (X × X)).map Prod.fst ≤ m • (m⁻¹ • (ν : Measure X)) :=
        smul_le_smul_left _ hκfst
      _ = (ν : Measure X) := by rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  have hJsnd : J.map Prod.snd ≤ C • (ν : Measure X) := by
    change (m • (κ : Measure (X × X))).map Prod.snd ≤ C • (ν : Measure X)
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    calc m • (κ : Measure (X × X)).map Prod.snd ≤ m • ((m⁻¹ * C) • (ν : Measure X)) :=
        smul_le_smul_left _ hκsnd
      _ = C • (ν : Measure X) := by
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  let Γ := J.restrict (Prod.fst ⁻¹' E)
  refine ⟨Γ, C, ?_, ?_, ?_, ?_⟩
  · change (J.restrict (Prod.fst ⁻¹' E)).map Prod.fst ≤ _
    rw [← Measure.restrict_map measurable_fst hE]
    exact Measure.restrict_mono (Subset.refl E) hJfst
  · exact (Measure.map_mono Measure.restrict_le_self measurable_snd).trans hJsnd
  · apply Modification.restrict_fst_mass_gt_half (ν : Measure X) J hJfst E hE
      (ENNReal.ofReal δ) _ _
    · apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (by finiteness)).1
      rw [ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      dsimp [δ]
      linarith
    · simpa only [J, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
        ENNReal.smul_def] using hmass
  · have hraise : ∀ᵐ q ∂(κ : Measure (X × X)), q ∈ Modification.raisedPairs F lam := by
      have h := WeakLimit.measure_eq_one_of_tendsto hκ
        (Modification.isClosed_raisedPairs F lam)
        (Eventually.of_forall fun n => Modification.pairLaw_raisedPairs r
          (A : Measure (Config × Config)) F lam hA (φ (ψ n)))
      exact (ae_iff.2 ((prob_compl_eq_zero_iff
        (Modification.isClosed_raisedPairs F lam).measurableSet).2 h))
    have hpaths := Modification.ae_stoppedPath_raise_of_joint_limit r hr P hP
      (A : Measure (Config × Config)) m⁻¹ hAfst F
      (hA.mono fun _ h => ⟨h.1, h.2.1⟩) hκ
    have hcodes : ∀ᵐ ξ ∂(ν : Measure X), ∀ x, ξ (R418.Exist.aIdx x) ≠ 4 :=
      (R418.Exist.ae_arrow_le hφ hν).mono fun ξ h x => by linarith [h x]
    have hfirst : ∀ᵐ q ∂(κ : Measure (X × X)), ∀ x, q.1 (R418.Exist.aIdx x) ≠ 4 :=
      ae_of_ae_map measurable_fst.aemeasurable
        (((Measure.absolutelyContinuous_of_le hκfst).trans
          Measure.smul_absolutelyContinuous).ae_le hcodes)
    have hsecond : ∀ᵐ q ∂(κ : Measure (X × X)), ∀ x, q.2 (R418.Exist.aIdx x) ≠ 4 :=
      ae_of_ae_map measurable_snd.aemeasurable
        (((Measure.absolutelyContinuous_of_le hκsnd).trans
          Measure.smul_absolutelyContinuous).ae_le hcodes)
    apply ae_restrict_of_ae
    apply Measure.smul_absolutelyContinuous.ae_le
    filter_upwards [hraise, hpaths, hfirst, hsecond] with q hq hp hf hs
    refine ⟨hq.1, hq.2.1, hq.2.2, ?_⟩
    have hfp : Modification.stoppedPath q.1 = arrowPath (dX q.1) :=
      funext fun x => Modification.stoppedPath_eq_arrowPath hf x
    have hsp : Modification.stoppedPath q.2 = arrowPath (dX q.2) :=
      funext fun x => Modification.stoppedPath_eq_arrowPath hs x
    simpa only [hfp, hsp] using hp

end AhlbergHoffman.A2.PartA
