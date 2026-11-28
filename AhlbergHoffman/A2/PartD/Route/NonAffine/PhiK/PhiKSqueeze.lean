/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.PhiKAux
public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture
public import AhlbergHoffman.A2.PartD.Route.NonAffine.PhiK.MixtureWrappers
public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.ShiftBound
public import AhlbergHoffman.A2.PartD.Route.GapMassEnds
public import AhlbergHoffman.A2.PartD.Infra.CommonPortmanteau
public import AhlbergHoffman.A2.PartD.Infra.Lusin
public import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The exceptional sets of the squeeze

`badK k` is a clopen condition on the `k`-prefixes of `(G_{-a}(0), G_a(0), G_b(0))` and of the arrow
path, so the common-marginal Portmanteau gives the `limsup` bound, and the pairwise distinctness of the
three rays (from the order `-a, a, b`) gives `Q (badK k) → 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

private instance phikPolishCocycle : PolishSpace CocycleSpace := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace CocycleSpace := inferInstance
  have : TopologicalSpace.SeparableSpace CocycleSpace := inferInstance
  infer_instance

private instance phikBorelRay : BorelSpace (ℕ → ℤ × ℤ) := inferInstance

private instance phikBorelTriple : BorelSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) :=
  Prod.borelSpace

theorem phik_isClopen_prefix_eq {T : Type*} [TopologicalSpace T] {u v : T → ℕ → ℤ × ℤ}
    (hu : Continuous u) (hv : Continuous v) (k : ℕ) :
    IsClopen {t | pathPrefix (u t) k = pathPrefix (v t) k} := by
  have : {t | pathPrefix (u t) k = pathPrefix (v t) k} =
      ⋂ j ∈ Finset.range k, {t | u t (j + 1) = v t (j + 1)} := by
    ext t
    simp only [phik_prefix_eq_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
  rw [this]
  refine isClopen_biInter_finset fun j _ => ?_
  have hc : Continuous fun t => (u t (j + 1), v t (j + 1)) :=
    (((continuous_apply (j + 1)).comp hu).prodMk ((continuous_apply (j + 1)).comp hv))
  have hd : IsClopen (diagonal (ℤ × ℤ)) := ⟨isClosed_diagonal, isOpen_discrete _⟩
  exact hd.preimage hc

/-- The closed (indeed clopen) subset of `Z × 𝒞` whose pullback is `badK`. -/
def phikBadSet (k : ℕ) : Set (((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) × CocycleSpace) :=
  ({t | pathPrefix t.1.1 k = pathPrefix t.1.2.1 k}ᶜ ∩
      ({t | pathPrefix t.1.2.1 k = pathPrefix t.1.2.2 k}ᶜ ∩
        {t | pathPrefix t.1.1 k = pathPrefix t.1.2.2 k}ᶜ))ᶜ ∪
    ({t | pathPrefix (arrowPath t.2.2 0) k = pathPrefix t.1.2.1 k}ᶜ ∩
      {t | pathPrefix (arrowPath t.2.2 0) k = pathPrefix t.1.2.2 k}ᶜ)

theorem phik_isClosed_badSet (k : ℕ) : IsClosed (phikBadSet k) := by
  have c1 : Continuous fun t : ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) × CocycleSpace => t.1.1 :=
    continuous_fst.fst
  have c2 : Continuous fun t : ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) × CocycleSpace => t.1.2.1 :=
    continuous_fst.snd.fst
  have c3 : Continuous fun t : ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) × CocycleSpace => t.1.2.2 :=
    continuous_fst.snd.snd
  have c4 : Continuous fun t : ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) × CocycleSpace =>
      arrowPath t.2.2 0 := by
    rw [continuous_pi_iff]
    exact fun j => (phik_continuous_arrowPath j).comp (continuous_snd.snd)
  have e12 := phik_isClopen_prefix_eq c1 c2 k
  have e23 := phik_isClopen_prefix_eq c2 c3 k
  have e13 := phik_isClopen_prefix_eq c1 c3 k
  have ea2 := phik_isClopen_prefix_eq c4 c2 k
  have ea3 := phik_isClopen_prefix_eq c4 c3 k
  exact ((e12.compl.inter (e23.compl.inter e13.compl)).compl.union (ea2.compl.inter ea3.compl)).isClosed

theorem phik_badK_eq (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (k : ℕ) :
    badK Ga Gb Gm k = {p | ((Gm p.1 0, Ga p.1 0, Gb p.1 0), p.2) ∈ phikBadSet k} := by
  ext p
  simp only [badK, phikBadSet, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]

theorem phik_measurableSet_badK {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : Measurable Ga) (hGb : Measurable Gb) (hGm : Measurable Gm) (k : ℕ) :
    MeasurableSet (badK Ga Gb Gm k) := by
  have ha : ∀ j, Measurable fun p : Config × CocycleSpace => Ga p.1 0 j := fun j =>
    (phik_measurable_coord hGa j).comp measurable_fst
  have hb : ∀ j, Measurable fun p : Config × CocycleSpace => Gb p.1 0 j := fun j =>
    (phik_measurable_coord hGb j).comp measurable_fst
  have hm : ∀ j, Measurable fun p : Config × CocycleSpace => Gm p.1 0 j := fun j =>
    (phik_measurable_coord hGm j).comp measurable_fst
  have e12 := phik_measurableSet_prefix_eq hm ha k
  have e23 := phik_measurableSet_prefix_eq ha hb k
  have e13 := phik_measurableSet_prefix_eq hm hb k
  have ea2 := phik_measurableSet_prefix_eq phik_measurable_arrowPath_coord ha k
  have ea3 := phik_measurableSet_prefix_eq phik_measurable_arrowPath_coord hb k
  have : badK Ga Gb Gm k =
      ({p : Config × CocycleSpace | pathPrefix (Gm p.1 0) k = pathPrefix (Ga p.1 0) k}ᶜ ∩
        ({p : Config × CocycleSpace | pathPrefix (Ga p.1 0) k = pathPrefix (Gb p.1 0) k}ᶜ ∩
          {p : Config × CocycleSpace | pathPrefix (Gm p.1 0) k = pathPrefix (Gb p.1 0) k}ᶜ))ᶜ ∪
      ({p : Config × CocycleSpace | pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Ga p.1 0) k}ᶜ ∩
        {p : Config × CocycleSpace | pathPrefix (arrowPath p.2.2 0) k = pathPrefix (Gb p.1 0) k}ᶜ) := by
    ext p
    simp only [badK, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
  rw [this]
  exact ((e12.compl.inter (e23.compl.inter e13.compl)).compl.union (ea2.compl.inter ea3.compl))

theorem limsup_empMixture_badK_le_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q)
    (hgraph : ∀ᵐ p ∂Q, arrowPath p.2.2 0 = Ga p.1 0 ∨ arrowPath p.2.2 0 = Gb p.1 0) :
    (∀ k, limsup (fun m => (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) (badK Ga Gb Gm k)) atTop ≤
        Q (badK Ga Gb Gm k)) ∧
      Tendsto (fun k => Q (badK Ga Gb Gm k)) atTop (𝓝 0) := by
  classical
  have hpos : ∀ m, 0 < (P.prod (uniformBox (L (φ m)))) (S (φ m)) := fun m =>
    lt_of_lt_of_le (by simpa using hqs) (hq _)
  have hprob : ∀ m, IsProbabilityMeasure (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) := fun m =>
    isProbabilityMeasure_empMixture_proof P H hHm B hBm _ (hS _) (hpos m)
  have hQ : IsProbabilityMeasure Q := by
    have h1 := hmix (BoundedContinuousFunction.const _ (1 : ℝ))
    have h2 : ∀ m, ∫ x, (BoundedContinuousFunction.const (Config × CocycleSpace) (1 : ℝ)) x
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) = 1 := by
      intro m
      have := hprob m
      simp
    have h3 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => (h2 m).symm)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h3
    refine ⟨?_⟩
    have h4 : (Q univ).toReal = 1 := by rw [← measureReal_def]; exact h3
    exact (ENNReal.toReal_eq_one_iff _).1 h4
  have hmGa : Measurable Ga := hGa.1.1
  have hmGb : Measurable Gb := hGb.1.1
  have hmGm : Measurable Gm := hGm.1.1
  constructor
  · intro k
    let νm : ℕ → ProbabilityMeasure (Config × CocycleSpace) := fun m =>
      ⟨empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))), hprob m⟩
    let ν : ProbabilityMeasure (Config × CocycleSpace) := ⟨Q, hQ⟩
    have hν : Tendsto νm atTop (𝓝 ν) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hmix
    have hmarg : ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
        (νm m : Measure (Config × CocycleSpace)) (Prod.fst ⁻¹' B')) atTop (𝓝 (P B')) := fun B' hB' =>
      (tendsto_empMixture_marginal_proof P hP H hHm B hBm L hL S hS hqs hq B' hB').comp
        hφ.tendsto_atTop
    have hξm : Measurable fun ω : Config => (Gm ω 0, Ga ω 0, Gb ω 0) :=
      (measurable_pi_iff.mpr (phik_measurable_coord hmGm)).prodMk
        ((measurable_pi_iff.mpr (phik_measurable_coord hmGa)).prodMk
          (measurable_pi_iff.mpr (phik_measurable_coord hmGb)))
    have hξ := lusin_exists_isClosed_continuousOn P hξm
    have := commonMarginal_limsup_measure_le P hν hmarg hξ (phik_isClosed_badSet k)
    rw [phik_badK_eq]
    exact this
  · have hord := ae_endsCCW_neg_gap P hP hab hGa hGb hGm
    have hae : ∀ᵐ p ∂Q, ∀ᶠ k in atTop, p ∈ badK Ga Gb Gm k ↔ p ∈ (∅ : Set (Config × CocycleSpace)) := by
      have hωae : ∀ᵐ ω ∂P, (Gm ω 0 0 = Ga ω 0 0 ∧ Ga ω 0 0 = Gb ω 0 0) ∧
          (Gm ω 0 ≠ Ga ω 0 ∧ Ga ω 0 ≠ Gb ω 0 ∧ Gm ω 0 ≠ Gb ω 0) := by
        filter_upwards [hord, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1] with ω h1 h2 h3 h4
        have := PartA.endsCCW_pairwise_ne (h1 0)
        exact ⟨⟨by rw [(h4 0).1, (h2 0).1], by rw [(h2 0).1, (h3 0).1]⟩, this⟩
      have hQm : Q.map Prod.fst = P :=
        (isStationaryLaw_of_mixtureLimit_proof P hP H hHm L hL B hBm S hS hqs hq φ hφ Q hmix).1
      have hqmp : Measure.QuasiMeasurePreserving (Prod.fst : Config × CocycleSpace → Config) Q P :=
        ⟨measurable_fst, by rw [hQm]⟩
      filter_upwards [hqmp.ae hωae, hgraph] with p hp hg
      obtain ⟨⟨h0a, h0b⟩, hma, hab', hmb⟩ := hp
      have e1 := phik_eventually_prefix_ne h0a hma
      have e2 := phik_eventually_prefix_ne h0b hab'
      have e3 := phik_eventually_prefix_ne (h0a.trans h0b) hmb
      filter_upwards [e1, e2, e3] with k k1 k2 k3
      refine ⟨fun hbad => ?_, fun h => absurd h (notMem_empty _)⟩
      simp only [badK, mem_ofPred_eq] at hbad
      rcases hbad with h | ⟨d, e⟩
      · exact absurd ⟨k1, k2, k3⟩ h
      · rcases hg with h | h
        · exact d (by rw [h])
        · exact e (by rw [h])
    have := hQ
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun k => phik_measurableSet_badK hmGa hmGb hmGm k) hae
    simpa using this

end AhlbergHoffman.A2.PartD
