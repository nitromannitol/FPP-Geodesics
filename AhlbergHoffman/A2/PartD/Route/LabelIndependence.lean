/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.LabelIndependenceAux
public import AhlbergHoffman.A2.PartD.Route.BoxAverages
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.R418.Basic.Extension

/-!
# The zero-one collapse and independence of the label

* `exists_const_of_sublevel_classes_of` (with the order comparison of the cut order and the order of `𝒪_J` as a
  hypothesis): a covariant, tail-invariant, monotone `[0, 1]`-valued label is almost surely a deterministic
  constant on `𝒪_J`.
* `map_pair_flowLabel_eq_prod_of` (with the stationarity and marginal of the flow laws as
  hypotheses): a shift-invariant label of a weak limit of flow laws is independent of the environment.
* `indep_of_invariant_proof`: an invariant map on a stationary extension is independent of the
  environment coordinate.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

variable {Ωs : Set Config}

open AhlbergHoffman.A2

/-- **The zero–one collapse** with the order comparison of the cut order and the order of `𝒪_J` as the first extra
hypothesis. -/
theorem exists_const_of_sublevel_classes_of (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hD99 : ∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (g g' : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
      g' ∈ rays ω x' → EndsCCW (Ga ω x') g' (Gb ω x') →
        ¬ Coalesce g (Gm ω 0) ∧
          (EndsLE (Gm ω 0) g g' ↔ Coalesce g g' ∨ EndsCCW (Ga ω x) g g'))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (F : Config → (ℕ → ℤ × ℤ) → ℝ)
    (hF01 : ∀ ω h, F ω h ∈ Icc (0 : ℝ) 1)
    (hFm : Measurable (fun p : Config × (ℕ → ℤ × ℤ) => F p.1 p.2))
    (hFcov : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
      F (latticeShift z ω) h = F ω (fun k => h k + z))
    (hFtail : ∀ᵐ ω ∂P, ∀ h h' : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) → h' ∈ rays ω (h' 0) → Coalesce h h' →
      F ω h = F ω h')
    (hFmono : ∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (h h' : ℕ → ℤ × ℤ), h ∈ rays ω x → EndsCCW (Ga ω x) h (Gb ω x) →
      h' ∈ rays ω x' → EndsCCW (Ga ω x') h' (Gb ω x') → EndsLE (Gm ω 0) h h' → F ω h ≤ F ω h') :
    ∃ α : ℝ, α ∈ Icc (0 : ℝ) 1 ∧ ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays ω x →
      EndsCCW (Ga ω x) h (Gb ω x) → F ω h = α := by
  classical
  have hmono : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
      h ∈ rays ω (h 0) → EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) → EndsCCW (Ga ω x) g h →
        F ω g ≤ F ω h := by
    filter_upwards [hD99, hFmono] with ω hd hm x g h hg hgi hh hhi hgh
    exact hm x (h 0) g h hg hgi hh hhi
      (((hd x (h 0) g h hg hgi hh hhi).2).2 (Or.inr hgh))
  have hcert := fun q : ℝ => labelIndep_sublevel_certificates P hP hGa.1 hGb.1 F hFm hFcov hFtail
    hmono q
  -- dichotomy for every threshold
  have hdich : ∀ q : ℝ,
      (∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
        F ω g ≤ q) ∨
      (∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
        q < F ω g) := by
    intro q
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcert q
    by_cases hpos : 0 < P {ω | ∃ g ∈ labelIndepSublevel Ga Gb F q ω, g 0 = 0}
    · left
      have := PartB.ae_gap_convex_class P hP hab hGa hGb _ c1 c2 c3 c4 c5 hpos
      filter_upwards [this] with ω h x g hg hgi
      exact (h x g hg hgi).2
    · right
      have h0 : P {ω | ∃ g ∈ labelIndepSublevel Ga Gb F q ω, g 0 = 0} = 0 :=
        nonpos_iff_eq_zero.1 (not_lt.1 hpos)
      set E' := toMeasurable P {ω | ∃ g ∈ labelIndepSublevel Ga Gb F q ω, g 0 = 0} with hE'
      have hE'0 : P E' = 0 := by rw [hE', measure_toMeasurable]; exact h0
      have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
      have hz : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P, latticeShift z ω ∉ E' := by
        intro z
        have hmp : P (latticeShift z ⁻¹' E') = 0 := by
          have hmp' : MeasurePreserving (latticeShift z) P P := by
            rw [latticeShift_eq_shift]; exact hP.ergodic.1.measurePreserving_shift z
          rw [hmp'.measure_preimage hE'm.nullMeasurableSet]
          exact hE'0
        have := measure_eq_zero_iff_ae_notMem.1 hmp
        filter_upwards [this] with ω hω
        exact hω
      filter_upwards [ae_all_iff.2 hz, c2] with ω hω hcov x g hg hgi
      by_contra hle
      have hle' : F ω g ≤ q := not_lt.1 hle
      have hx : g 0 = x := hg.1
      have hmem : (fun k => g k - x) ∈ labelIndepSublevel Ga Gb F q (latticeShift x ω) := by
        rw [hcov x]
        have : (fun k => (fun k => g k - x) k + x) = g := by
          funext k; simp
        rw [this]
        exact ⟨⟨by rw [hx]; exact hg, by rw [hx]; exact hgi⟩, hle'⟩
      refine hω x (subset_toMeasurable P _ ?_)
      exact ⟨_, hmem, by simp [hx]⟩
  set A : Set ℚ := {q : ℚ | ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x →
    EndsCCW (Ga ω x) g (Gb ω x) → F ω g ≤ (q : ℝ)} with hA
  have hcomb : ∀ᵐ ω ∂P, ∀ q : ℚ,
      (q ∈ A → ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x →
        EndsCCW (Ga ω x) g (Gb ω x) → F ω g ≤ (q : ℝ)) ∧
      (q ∉ A → ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x →
        EndsCCW (Ga ω x) g (Gb ω x) → (q : ℝ) < F ω g) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : q ∈ A
    · filter_upwards [hq] with ω h
      exact ⟨fun _ => h, fun hn => absurd hq hn⟩
    · rcases hdich q with h | h
      · exact absurd h hq
      · filter_upwards [h] with ω h'
        exact ⟨fun hq' => absurd hq' hq, fun _ => h'⟩
  have h1A : (1 : ℚ) ∈ A := by
    show ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x →
      EndsCCW (Ga ω x) g (Gb ω x) → F ω g ≤ ((1 : ℚ) : ℝ)
    refine Filter.Eventually.of_forall fun ω x g _ _ => ?_
    simpa using (hF01 ω g).2
  have hA0 : ∀ q ∈ A, (0 : ℝ) ≤ q := by
    intro q hq
    by_contra hneg
    have hneg' : (q : ℝ) < 0 := not_le.1 hneg
    have hq' : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω x →
      EndsCCW (Ga ω x) g (Gb ω x) → F ω g ≤ (q : ℝ) := hq
    obtain ⟨ω, hω, hn⟩ := (hq'.and hne).exists
    obtain ⟨g, hg, hgi⟩ := hn 0
    have := hω 0 g hg hgi
    linarith [(hF01 ω g).1]
  set S : Set ℝ := (fun q : ℚ => (q : ℝ)) '' A with hS
  have hSne : S.Nonempty := ⟨((1 : ℚ) : ℝ), 1, h1A, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hA0 q hq⟩
  refine ⟨sInf S, ⟨le_csInf hSne (by rintro _ ⟨q, hq, rfl⟩; exact hA0 q hq), ?_⟩, ?_⟩
  · calc sInf S ≤ ((1 : ℚ) : ℝ) := csInf_le hSbdd ⟨1, h1A, rfl⟩
      _ = 1 := by simp
  · filter_upwards [hcomb] with ω hω x h hh hhi
    apply le_antisymm
    · exact le_csInf hSne (by rintro _ ⟨q, hq, rfl⟩; exact (hω q).1 hq x h hh hhi)
    · refine le_of_forall_rat_lt_imp_le fun q hq => ?_
      have hqA : q ∉ A := fun hqA => absurd (csInf_le hSbdd ⟨q, hqA, rfl⟩) (not_le.2 hq)
      exact ((hω q).2 hqA x h hh hhi).le

/-! ### Independence of a shift-invariant label -/

/-- The measure of a rectangle `{Ψ ∈ u} ∩ {ω ∈ s}` factors for a shift-invariant label `Ψ`. -/
theorem labelIndep_real_inter_eq {Y : Type*} [MeasurableSpace Y] (P : Measure Config)
    [IsProbabilityMeasure P] (hP : IsTranslationErgodic P) (ν : Measure (Config × Y))
    [IsProbabilityMeasure ν] (hνP : ν.map Prod.fst = P) (S : ℤ × ℤ → Y → Y)
    (hS : ∀ z, Measurable (S z)) (hν : ∀ z, ν.map (Prod.map (latticeShift z) (S z)) = ν)
    {Ψ : Config × Y → ℝ} (hΨm : Measurable Ψ)
    (hΨ : ∀ z, (fun p : Config × Y => Ψ (latticeShift z p.1, S z p.2)) =ᵐ[ν] Ψ)
    {u : Set ℝ} (hu : MeasurableSet u) {s : Set Config} (hs : MeasurableSet s) :
    ν.real (Ψ ⁻¹' u ∩ Prod.fst ⁻¹' s) = ν.real (Ψ ⁻¹' u) * P.real s := by
  have h := integral_mul_eq_of_shiftInvariant P hP ν hνP S hS hν hΨm hΨ
    (H := u.indicator 1) (measurable_one.indicator hu) (CH := 1)
    (fun t => by by_cases ht : t ∈ u <;> simp [ht])
    (G := s.indicator 1) (measurable_one.indicator hs) (CG := 1)
    (fun t => by by_cases ht : t ∈ s <;> simp [ht])
  have hm1 : MeasurableSet (Ψ ⁻¹' u ∩ Prod.fst ⁻¹' s) :=
    (hΨm hu).inter (measurable_fst hs)
  have e1 : (fun p : Config × Y => u.indicator (1 : ℝ → ℝ) (Ψ p) * s.indicator (1 : Config → ℝ) p.1)
      = (Ψ ⁻¹' u ∩ Prod.fst ⁻¹' s).indicator 1 := by
    funext p
    by_cases h1 : Ψ p ∈ u <;> by_cases h2 : p.1 ∈ s <;> simp [h1, h2]
  have e2 : (fun p : Config × Y => u.indicator (1 : ℝ → ℝ) (Ψ p)) = (Ψ ⁻¹' u).indicator 1 := by
    funext p
    by_cases h1 : Ψ p ∈ u <;> simp [h1]
  rw [e1, integral_indicator_one hm1] at h
  simp only [e2] at h
  rw [integral_indicator_one (hΨm hu), integral_indicator_one hs] at h
  exact h

/-- A pushforward of the members of a convergent sequence of probability measures that is constant
is the pushforward of the limit. -/
theorem labelIndep_map_eq_of_tendsto {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space (ProbabilityMeasure Y)] (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (hν : Tendsto νs atTop (𝓝 ν)) {f : X → Y} (hf : Continuous f) (μ : Measure Y)
    [IsProbabilityMeasure μ] (h : ∀ m, (νs m : Measure X).map f = μ) :
    (ν : Measure X).map f = μ := by
  have := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs ν hν hf
  have hc : (fun i => (νs i).map f) = fun _ => (⟨μ, inferInstance⟩ : ProbabilityMeasure Y) :=
    funext fun i => Subtype.ext (h i)
  rw [hc] at this
  have := tendsto_nhds_unique this tendsto_const_nhds
  exact congrArg (fun m : ProbabilityMeasure Y => (m : Measure Y)) this

/-- A pushforward that fixes the members of a convergent sequence fixes the limit. -/
theorem labelIndep_map_eq_self_of_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space (ProbabilityMeasure X)] (νs : ℕ → ProbabilityMeasure X)
    (ν : ProbabilityMeasure X) (hν : Tendsto νs atTop (𝓝 ν)) {f : X → X} (hf : Continuous f)
    (h : ∀ m, (νs m : Measure X).map f = νs m) : (ν : Measure X).map f = ν := by
  have := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous νs ν hν hf
  have hc : (fun i => (νs i).map f) = νs := funext fun i => Subtype.ext (h i)
  rw [hc] at this
  have := tendsto_nhds_unique this hν
  exact congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) this

theorem labelIndep_continuous_latticeShift (z : ℤ × ℤ) : Continuous (latticeShift z) :=
  continuous_pi fun _ => continuous_apply _

theorem labelIndep_continuous_flowShift (z : ℤ × ℤ) : Continuous (flowShift z) :=
  continuous_pi fun v => continuous_pi fun e =>
    (continuous_apply (e.shift z)).comp (continuous_apply (v + z))

theorem labelIndep_t2Space_flowProb : T2Space (ProbabilityMeasure (Config × FlowSpace)) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Config × FlowSpace) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  infer_instance

/-- **`Ψ` is independent of `ω`**, with the marginal and the stationarity of the flow laws as extra hypotheses. -/
theorem map_pair_flowLabel_eq_prod_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hflow : ∀ N, AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2))
      (P.prod (uniformBox N)))
    (hD41marg : ∀ N, (flowLaw P M Gm Ωs N (hflow N)).map Prod.fst = P)
    (hD41stat : ∀ N (z : ℤ × ℤ), (flowLaw P M Gm Ωs N (hflow N)).map
      (fun p => (latticeShift z p.1, flowShift z p.2)) = flowLaw P M Gm Ωs N (hflow N))
    (L : ℕ → ℕ) (νs : ℕ → ProbabilityMeasure (Config × FlowSpace))
    (hνs : ∀ m, ∃ h, (νs m : Measure (Config × FlowSpace)) = flowLaw P M Gm Ωs (L m) h)
    (ν : ProbabilityMeasure (Config × FlowSpace)) (hν : Tendsto νs atTop (𝓝 ν))
    (Ψ : Config × FlowSpace → ℝ) (hΨm : Measurable Ψ)
    (hΨinv : ∀ z : ℤ × ℤ, (fun p => Ψ (latticeShift z p.1, flowShift z p.2)) =ᵐ[(ν : Measure (Config × FlowSpace))] Ψ) :
    (ν : Measure (Config × FlowSpace)).map (fun p => (p.1, Ψ p)) =
      P.prod ((ν : Measure (Config × FlowSpace)).map Ψ) := by
  have := labelIndep_t2Space_flowProb
  have hνP : (ν : Measure (Config × FlowSpace)).map Prod.fst = P :=
    labelIndep_map_eq_of_tendsto νs ν hν continuous_fst P fun m => by rw [(hνs m).choose_spec]; exact hD41marg _
  have hνS : ∀ z : ℤ × ℤ, (ν : Measure (Config × FlowSpace)).map (Prod.map (latticeShift z) (flowShift z))
      = ν := fun z =>
    labelIndep_map_eq_self_of_tendsto νs ν hν
      ((labelIndep_continuous_latticeShift z).prodMap (labelIndep_continuous_flowShift z))
      fun m => by rw [(hνs m).choose_spec]; exact hD41stat _ z
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  have hS : ∀ z : ℤ × ℤ, Measurable (flowShift z) := fun z =>
    (labelIndep_continuous_flowShift z).measurable
  have hreal := labelIndep_real_inter_eq P hP.ergodic (ν : Measure (Config × FlowSpace)) hνP
    flowShift hS hνS hΨm hΨinv ht hs
  have hpre : (fun p : Config × FlowSpace => (p.1, Ψ p)) ⁻¹' (s ×ˢ t) = Ψ ⁻¹' t ∩ Prod.fst ⁻¹' s := by
    ext p; simp [and_comm]
  rw [Measure.map_apply (measurable_fst.prodMk hΨm) (hs.prod ht), hpre,
    Measure.map_apply hΨm ht]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
  rw [ENNReal.toReal_mul]
  simp only [measureReal_def] at hreal
  rw [hreal, mul_comm]

/-- **Independence of an invariant map**: an invariant Borel map `ρ` on a stationary extension is independent of
the `Config` coordinate. -/
theorem indep_of_invariant_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {ρ : Ω → ℝ × ℝ} (hρ : Measurable ρ)
    (hinv : ∀ z, ∀ᵐ w ∂Q, ρ (τ z w) = ρ w) (B' : Set Config) (T : Set (ℝ × ℝ))
    (hB' : MeasurableSet B') (hT : MeasurableSet T) :
    Q (π ⁻¹' B' ∩ ρ ⁻¹' T) = P B' * Q (ρ ⁻¹' T) := by
  classical
  have hπ : Measurable π := hE.measurable_factor
  set f : Ω → Config × Ω := fun w => (π w, w) with hf
  have hfm : Measurable f := hπ.prodMk measurable_id
  set ν : Measure (Config × Ω) := Q.map f with hνdef
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hνdef, Measure.map_apply hfm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hνP : ν.map Prod.fst = P := by
    rw [hνdef, Measure.map_map measurable_fst hfm]
    exact hE.measurePreserving_factor.map_eq
  have hshift : ∀ z, (Prod.map (latticeShift z) (τ z)) ∘ f = f ∘ τ z := by
    intro z; funext w
    have := hE.factor_act z w
    simp only [Function.comp_apply, hf, Prod.map_apply]
    rw [this, latticeShift_eq_shift]
  have hν : ∀ z, ν.map (Prod.map (latticeShift z) (τ z)) = ν := by
    intro z
    rw [hνdef, Measure.map_map ((measurable_latticeShift z).prodMap (hE.measurable_act z)) hfm,
      hshift z, ← Measure.map_map hfm (hE.measurable_act z), (hE.measurePreserving_act z).map_eq]
  set Ψ : Config × Ω → ℝ := fun p => T.indicator (fun _ => (1 : ℝ)) (ρ p.2) with hΨdef
  have hΨm : Measurable Ψ :=
    (measurable_const.indicator hT).comp (hρ.comp measurable_snd)
  have hΨ : ∀ z, (fun p : Config × Ω => Ψ (latticeShift z p.1, τ z p.2)) =ᵐ[ν] Ψ := by
    intro z
    have hmeas : MeasurableSet {p : Config × Ω | Ψ (latticeShift z p.1, τ z p.2) = Ψ p} :=
      measurableSet_eq_fun (hΨm.comp ((measurable_latticeShift z).comp measurable_fst |>.prodMk
        ((hE.measurable_act z).comp measurable_snd))) hΨm
    show ∀ᵐ p ∂ν, _
    rw [hνdef, ae_map_iff hfm.aemeasurable hmeas]
    filter_upwards [hinv z] with w hw
    simp only [hf, hΨdef, hw]
  have key := labelIndep_real_inter_eq P hP.ergodic ν hνP τ hE.measurable_act hν hΨm hΨ
    (measurableSet_singleton (1 : ℝ)) hB'
  have hset : ∀ p : Config × Ω, Ψ p ∈ ({1} : Set ℝ) ↔ ρ p.2 ∈ T := by
    intro p
    by_cases h : ρ p.2 ∈ T <;> simp [hΨdef, h]
  have hpre1 : Ψ ⁻¹' {1} ∩ Prod.fst ⁻¹' B' = {p | ρ p.2 ∈ T ∧ p.1 ∈ B'} := by
    ext p; simp only [mem_inter_iff, mem_preimage, hset]; simp
  have hpre2 : Ψ ⁻¹' {1} = {p | ρ p.2 ∈ T} := by
    ext p; simp only [mem_preimage, hset]; simp
  have hf1 : f ⁻¹' {p : Config × Ω | ρ p.2 ∈ T ∧ p.1 ∈ B'} = π ⁻¹' B' ∩ ρ ⁻¹' T := by
    ext w; simp [hf, and_comm]
  have hf2 : f ⁻¹' {p : Config × Ω | ρ p.2 ∈ T} = ρ ⁻¹' T := by
    ext w; simp [hf]
  have hm1 : MeasurableSet {p : Config × Ω | ρ p.2 ∈ T ∧ p.1 ∈ B'} :=
    ((hρ.comp measurable_snd) hT).inter (measurable_fst hB')
  have hm2 : MeasurableSet {p : Config × Ω | ρ p.2 ∈ T} := (hρ.comp measurable_snd) hT
  have hQ1 : ν.real (Ψ ⁻¹' {1} ∩ Prod.fst ⁻¹' B') = Q.real (π ⁻¹' B' ∩ ρ ⁻¹' T) := by
    rw [hpre1, measureReal_def, hνdef, Measure.map_apply hfm hm1, hf1]
    rfl
  have hQ2 : ν.real (Ψ ⁻¹' {1}) = Q.real (ρ ⁻¹' T) := by
    rw [hpre2, measureReal_def, hνdef, Measure.map_apply hfm hm2, hf2]
    rfl
  have hP1 : P.real B' = (P B').toReal := rfl
  rw [hQ1, hQ2] at key
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
  rw [ENNReal.toReal_mul]
  simp only [measureReal_def] at key
  rw [key, mul_comm]

end AhlbergHoffman.A2.PartD
