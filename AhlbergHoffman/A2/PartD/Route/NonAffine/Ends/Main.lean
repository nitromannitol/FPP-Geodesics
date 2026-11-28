/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Sets
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Pathwise
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Ends.Mixture
public import AhlbergHoffman.A2.PartD.Route.CodedRays

/-!
# The order constraint of the mixture limit

Every point of the empirical mixtures has the arrow path at the origin in the closed interval
`[G_a(0), G_b(0)]`; this is a closed condition on the prefixes of the arrow path once `ω` is replaced by
the indicator of the interval sets `𝓘_k(ω)`, which is only universally measurable in `ω` but has Lusin's
property; the limit therefore keeps it, and the closed interval is closed in the ray space.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

theorem endsIccMix_coord_measurable {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (h : Measurable G)
    (x : ℤ × ℤ) (k : ℕ) : Measurable fun ω => G ω x k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply x).comp h)

/-- **The order constraint** with the `Ω`-marginal convergence as the first extra hypothesis `hmarg` (the
`_of` variant): `G_a(0; ω̃) ⪯ 𝒢̃(0) ⪯ G_b(0; ω̃)` `Q`-almost surely. -/
theorem ae_endsIcc_of_mixtureLimit_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m))
    (hmarg : ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) (Prod.fst ⁻¹' B')) atTop (𝓝 (P B')))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (arrowPath p.2.2 0) := by
  classical
  have hYsep : TopologicalSpace.SeparableSpace CocycleSpace := inferInstance
  have hYcm : TopologicalSpace.IsCompletelyMetrizableSpace CocycleSpace := inferInstance
  have hYpol : PolishSpace CocycleSpace := inferInstance
  have hY2 : SecondCountableTopology CocycleSpace := inferInstance
  have hYb : BorelSpace CocycleSpace := Prod.borelSpace
  have hq0 : ∀ m, (P.prod (uniformBox (L (φ m)))) (S (φ m)) ≠ 0 := fun m h0 => by
    have := hq (φ m)
    rw [h0] at this
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm this (zero_le))) (not_le.2 hqs)
  have hprob : ∀ m, IsProbabilityMeasure (empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) := fun m =>
    endsIccMix_isProbabilityMeasure P H hHm B hBm _ _ (hS (φ m)) (hq0 m)
  have hQ : IsProbabilityMeasure Q :=
    endsIccMix_isProbabilityMeasure_of_limit (fun m => empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m)))) Q
      (fun f => hmix f)
  let ν : ℕ → ProbabilityMeasure (Config × CocycleSpace) := fun m =>
    ⟨empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))), hprob m⟩
  let ν₀ : ProbabilityMeasure (Config × CocycleSpace) := ⟨Q, hQ⟩
  have hν : Tendsto ν atTop (𝓝 ν₀) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => hmix f
  have hmarg' : ∀ B' : Set Config, MeasurableSet B' → Tendsto (fun m =>
      (ν m : Measure (Config × CocycleSpace)) (Prod.fst ⁻¹' B')) atTop (𝓝 (P B')) :=
    fun B' hB' => (hmarg B' hB').comp hφ.tendsto_atTop
  have hfst : Q.map Prod.fst = P := endsIccMix_map_fst_eq P hν hmarg'
  have hGaM := endsIccMix_coord_measurable hGa.1.1
  have hGbM := endsIccMix_coord_measurable hGb.1.1
  have hξ : AEMeasurable (endsIccCode Ga Gb) P := aemeasurable_endsIccCode P hGaM hGbM
  have hξL := endsIccLusin_of_aemeasurable P hξ
  have hmet := ae_isMetricConfig P hP
  have hmetθ : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) := by
    simp only [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae hmet
  have hord := ae_endsCCW_neg_left_gap P hP hab hGa hGb hGm
  have hξQ : AEMeasurable (fun p : Config × CocycleSpace => endsIccCode Ga Gb p.1) Q := by
    have : AEMeasurable (endsIccCode Ga Gb) (Q.map Prod.fst) := by rw [hfst]; exact hξ
    exact this.comp_aemeasurable measurable_fst.aemeasurable
  have hAk : ∀ k : ℕ, ∀ᵐ p ∂Q, endsIccCode Ga Gb p.1 (pathPrefix (arrowPath p.2.2 0) k) = true := by
    intro k
    set A : Set (Config × CocycleSpace) :=
      {p | (endsIccCode Ga Gb p.1, p.2) ∈ {z : EndsIccCode × CocycleSpace |
        z.1 (pathPrefix (arrowPath z.2.2 0) k) = true}} with hA
    have hall : ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, empPoint H B ω u ∈ A := by
      filter_upwards [hmet, hmetθ, hH, hBH, hGa.1.2.1, hGa.1.2.2.1, hGa.1.2.2.2, hGb.1.2.1,
        hGb.1.2.2.1, hGb.1.2.2.2] with ω hm hmθ hHω hBω hRa hCa hCoa hRb hCb hCob u
      have hD := (isRecovering_of_isAllRootFamily_proof hm hHω.1 hBω).2.2.2.2.2
      exact decide_eq_true (endsIccMix_prefix_witness (hmθ u) hHω.1 hD hHω.2 (hRa u) (hRb u)
        (hCoa 0 u) (hCob 0 u) (hCa 0 u) (hCb 0 u) k)
    have hge : ∀ m, 1 ≤ (ν m : Measure (Config × CocycleSpace)) A := fun m =>
      endsIccMix_apply_ge P H hHm B hBm _ _ (hS (φ m)) (hq0 m) A hall
    have hlim := commonMarginal_limsup_measure_le P hν hmarg' hξL (isClosed_endsIccSets_graph k)
    have h1 : 1 ≤ Q A :=
      (le_limsup_of_frequently_le (Frequently.of_forall hge) (by isBoundedDefault)).trans hlim
    have hnull : NullMeasurableSet A Q :=
      (hξQ.prodMk measurable_snd.aemeasurable).nullMeasurableSet_preimage
        (isClosed_endsIccSets_graph k).measurableSet
    have h2 : Q A = 1 := le_antisymm prob_le_one h1
    exact ae_iff.2 ((prob_compl_eq_zero_iff₀ hnull).2 h2)
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ Ga ω 0 ∈ rays ω 0 ∧ Gb ω 0 ∈ rays ω 0 ∧
      Gm ω 0 ∈ rays ω 0 ∧ EndsCCW (Gm ω 0) (Ga ω 0) (Gb ω 0) := by
    filter_upwards [hmet, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1, hord] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2 0, h3 0, h4 0, h5 0⟩
  have hgoodQ : ∀ᵐ p ∂Q, IsMetricConfig p.1 ∧ Ga p.1 0 ∈ rays p.1 0 ∧ Gb p.1 0 ∈ rays p.1 0 ∧
      Gm p.1 0 ∈ rays p.1 0 ∧ EndsCCW (Gm p.1 0) (Ga p.1 0) (Gb p.1 0) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact hgood)
  filter_upwards [ae_all_iff.2 hAk, hgoodQ] with p hp hg
  obtain ⟨hm, hA, hB', hM, ho⟩ := hg
  refine (endsIccMix_of_prefixes hm hA hB' hM ho (arrowPath_zero _ _) fun k => ?_).2
  exact of_decide_eq_true (hp k)

end AhlbergHoffman.A2.PartD
