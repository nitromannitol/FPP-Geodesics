/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import Mathlib.Probability.Kernel.Condexp

/-!
# The coupling by conditional redraw of `ω_{e₀}`

Let `κ = condExpKernel P (otherEdges e₀)` be the regular conditional law of the configuration given the weights of the
edges `f ≠ e₀` (a kernel on the standard Borel space of configurations). The coupling is
`ν = (κ ×ₖ κ) ∘ₘ P`, the law of `(ω', ω)` where, given a sample `o ~ P`, the configurations `ω', ω` are independent
draws from `κ(o)`.

* both marginals are `κ ∘ₘ P = P` (`condExpKernel_comp_trim`);
* almost surely `κ(o)` is concentrated on the configurations agreeing with `o` off `e₀` (the countably many events
  `{ω' f < q}`, `f ≠ e₀`, `q ∈ ℚ`, are measurable for `otherEdges e₀`, so `κ(o)` of each of them is the indicator at `o`);
  hence `ω'_f = ω_f = o_f` for `f ≠ e₀`, `ν`-almost surely;
* `ν(A × B) = ∫ κ(o)(A) κ(o)(B) dP`, and `κ(·)(A)` is a version of `P(A | 𝓕_{≠e₀})`;
* by part (a) of the finite-energy clause of A2, `κ(o){ω_{e₀} < t₀ - δ₀} ≥ δ₀` almost surely, which gives the last inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

namespace MultiplicityAux

/-- The σ-algebra of the other edges is contained in the product σ-algebra. -/
theorem otherEdges_le_measurableSpace (e₀ : Edge) : otherEdges e₀ ≤ (inferInstance : MeasurableSpace Config) :=
  iSup_le fun f => (measurable_pi_apply f.1).comap_le

/-- The regular conditional law of the configuration given the weights of the edges `f ≠ e₀`
(`condExpKernel`), as a kernel from the product σ-algebra. -/
noncomputable def condRedrawKernel (P : Measure Config) [IsProbabilityMeasure P] (e₀ : Edge) :
    Kernel Config Config :=
  Kernel.comap (condExpKernel P (otherEdges e₀)) id (measurable_id'' (otherEdges_le_measurableSpace e₀))

instance (P : Measure Config) [IsProbabilityMeasure P] (e₀ : Edge) :
    IsMarkovKernel (condRedrawKernel P e₀) := by
  unfold condRedrawKernel
  infer_instance

theorem condRedrawKernel_apply (P : Measure Config) [IsProbabilityMeasure P] (e₀ : Edge) (ω : Config) :
    condRedrawKernel P e₀ ω = condExpKernel P (otherEdges e₀) ω := by
  simp [condRedrawKernel, Kernel.comap_apply]

theorem condRedrawKernel_comp (P : Measure Config) [IsProbabilityMeasure P] (e₀ : Edge) :
    condRedrawKernel P e₀ ∘ₘ P = P := by
  have hm := otherEdges_le_measurableSpace e₀
  conv_rhs => rw [← condExpKernel_comp_trim (μ := P) (m := otherEdges e₀) hm]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hmeas : Measurable[otherEdges e₀] fun ω => condExpKernel P (otherEdges e₀) ω s :=
    measurable_condExpKernel hs
  rw [lintegral_trim hm hmeas]
  simp_rw [condRedrawKernel_apply]

variable (P : Measure Config) [IsProbabilityMeasure P] (e₀ : Edge)

/-- The coupling of `(ω', ω)` by conditional redrawing of `ω_{e₀}`: given `ω`, the two configurations are independent
draws from the regular conditional law of the configuration given the weights of the other edges. -/
noncomputable def condRedrawCoupling : Measure (Config × Config) :=
  (condRedrawKernel P e₀ ×ₖ condRedrawKernel P e₀) ∘ₘ P

instance : IsProbabilityMeasure (condRedrawCoupling P e₀) := by
  unfold condRedrawCoupling
  infer_instance

theorem condRedrawCoupling_map_fst : (condRedrawCoupling P e₀).map Prod.fst = P := by
  unfold condRedrawCoupling
  rw [Measure.map_comp _ _ measurable_fst]
  have : (condRedrawKernel P e₀ ×ₖ condRedrawKernel P e₀).map Prod.fst = condRedrawKernel P e₀ :=
    by rw [← Kernel.fst_eq, Kernel.fst_prod]
  rw [this, condRedrawKernel_comp]

theorem condRedrawCoupling_map_snd : (condRedrawCoupling P e₀).map Prod.snd = P := by
  unfold condRedrawCoupling
  rw [Measure.map_comp _ _ measurable_snd]
  have : (condRedrawKernel P e₀ ×ₖ condRedrawKernel P e₀).map Prod.snd = condRedrawKernel P e₀ :=
    by rw [← Kernel.snd_eq, Kernel.snd_prod]
  rw [this, condRedrawKernel_comp]

theorem condRedrawCoupling_prod_apply {A B : Set Config} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    condRedrawCoupling P e₀ (A ×ˢ B) = ∫⁻ ω, condRedrawKernel P e₀ ω A * condRedrawKernel P e₀ ω B ∂P := by
  unfold condRedrawCoupling
  rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _)]
  simp_rw [Kernel.prod_apply_prod]

theorem condRedrawCoupling_formula {A B : Set Config} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (condRedrawCoupling P e₀ {p | p.1 ∈ A ∧ p.2 ∈ B}).toReal =
      ∫ ω, condExp (otherEdges e₀) P (A.indicator fun _ => (1 : ℝ)) ω *
        condExp (otherEdges e₀) P (B.indicator fun _ => (1 : ℝ)) ω ∂P := by
  have hm := otherEdges_le_measurableSpace e₀
  have h1 : {p : Config × Config | p.1 ∈ A ∧ p.2 ∈ B} = A ×ˢ B := rfl
  rw [h1, condRedrawCoupling_prod_apply P e₀ hA hB, ← integral_toReal]
  · apply integral_congr_ae
    filter_upwards [condExpKernel_ae_eq_condExp hm hA, condExpKernel_ae_eq_condExp hm hB] with ω hωA hωB
    rw [ENNReal.toReal_mul]
    simp only [condRedrawKernel_apply]
    exact congrArg₂ (· * ·) hωA hωB
  · exact ((Kernel.measurable_coe _ hA).mul (Kernel.measurable_coe _ hB)).aemeasurable
  · refine Eventually.of_forall fun ω => ?_
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)

/-- The half-space events `{ω' | ω' f < q}` for `f ≠ e₀` are measurable for the σ-algebra of the other edges. -/
theorem measurableSet_otherEdges_coord_lt (f : {f : Edge // f ≠ e₀}) (q : ℚ) :
    MeasurableSet[otherEdges e₀] {ω' : Config | (ω' f.1 : ℝ) < q} := by
  have h : Measurable[MeasurableSpace.comap (fun ω : Config => ω f.1) inferInstance]
      (fun ω : Config => (ω f.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (comap_measurable (fun ω : Config => ω f.1))
  have h2 : Measurable[otherEdges e₀] (fun ω : Config => (ω f.1 : ℝ)) :=
    h.mono (le_iSup (fun f : {f : Edge // f ≠ e₀} =>
      MeasurableSpace.comap (fun ω : Config => ω f.1) inferInstance) f) le_rfl
  exact h2 measurableSet_Iio

/-- Almost surely the redrawing kernel is concentrated on the configurations agreeing with `ω` off `e₀`. -/
theorem ae_condRedrawKernel_agree :
    ∀ᵐ ω ∂P, condRedrawKernel P e₀ ω {ω' : Config | ∀ f : Edge, f ≠ e₀ → ω' f = ω f}ᶜ = 0 := by
  have hm := otherEdges_le_measurableSpace e₀
  have hSm : ∀ (f : {f : Edge // f ≠ e₀}) (q : ℚ), MeasurableSet {ω' : Config | (ω' f.1 : ℝ) < q} :=
    fun f q => hm _ (measurableSet_otherEdges_coord_lt e₀ f q)
  have key : ∀ (f : {f : Edge // f ≠ e₀}) (q : ℚ), ∀ᵐ ω ∂P,
      (condExpKernel P (otherEdges e₀) ω).real {ω' : Config | (ω' f.1 : ℝ) < q} =
        {ω' : Config | (ω' f.1 : ℝ) < q}.indicator (fun _ => (1 : ℝ)) ω := by
    intro f q
    have hc : condExp (otherEdges e₀) P ({ω' : Config | (ω' f.1 : ℝ) < q}.indicator fun _ => (1 : ℝ)) =
        {ω' : Config | (ω' f.1 : ℝ) < q}.indicator (fun _ => (1 : ℝ)) :=
      condExp_of_stronglyMeasurable hm
        (Measurable.stronglyMeasurable
          ((@measurable_const ℝ Config _ (otherEdges e₀) 1).indicator
            (measurableSet_otherEdges_coord_lt e₀ f q)))
        ((integrable_const (1 : ℝ)).indicator (hSm f q))
    filter_upwards [condExpKernel_ae_eq_condExp hm (hSm f q)] with ω hω
    rw [hω]
    exact congrFun hc ω
  have hall : ∀ᵐ ω ∂P, ∀ (f : {f : Edge // f ≠ e₀}) (q : ℚ),
      (condExpKernel P (otherEdges e₀) ω).real {ω' : Config | (ω' f.1 : ℝ) < q} =
        {ω' : Config | (ω' f.1 : ℝ) < q}.indicator (fun _ => (1 : ℝ)) ω := by
    rw [ae_all_iff]
    intro f
    rw [ae_all_iff]
    exact key f
  filter_upwards [hall] with ω hω
  rw [condRedrawKernel_apply]
  set μω := condExpKernel P (otherEdges e₀) ω with hμω
  have hnull : ∀ (f : {f : Edge // f ≠ e₀}) (q : ℚ),
      μω ({ω' : Config | (ω f.1 : ℝ) < q ∧ ¬ (ω' f.1 : ℝ) < q} ∪
        {ω' : Config | ¬ (ω f.1 : ℝ) < q ∧ (ω' f.1 : ℝ) < q}) = 0 := by
    intro f q
    have h := hω f q
    by_cases hq : (ω f.1 : ℝ) < q
    · have h1 : μω {ω' : Config | (ω' f.1 : ℝ) < q} = 1 := by
        rw [Set.indicator_of_mem (show ω ∈ {ω' : Config | (ω' f.1 : ℝ) < q} from hq)] at h
        rw [measureReal_def] at h
        exact (ENNReal.toReal_eq_one_iff _).1 h
      have h2 : μω {ω' : Config | (ω' f.1 : ℝ) < q}ᶜ = 0 :=
        (prob_compl_eq_zero_iff (hSm f q)).2 h1
      have e1 : {ω' : Config | (ω f.1 : ℝ) < q ∧ ¬ (ω' f.1 : ℝ) < q} =
          {ω' : Config | (ω' f.1 : ℝ) < q}ᶜ := by
        ext ω'
        simp [hq]
      have e2 : {ω' : Config | ¬ (ω f.1 : ℝ) < q ∧ (ω' f.1 : ℝ) < q} = ∅ := by
        ext ω'
        simp [hq]
      rw [e1, e2, Set.union_empty, h2]
    · have h1 : μω {ω' : Config | (ω' f.1 : ℝ) < q} = 0 := by
        rw [Set.indicator_of_notMem (show ω ∉ {ω' : Config | (ω' f.1 : ℝ) < q} from hq)] at h
        rw [measureReal_def] at h
        exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (measure_ne_top _ _)
      have e1 : {ω' : Config | (ω f.1 : ℝ) < q ∧ ¬ (ω' f.1 : ℝ) < q} = ∅ := by
        ext ω'
        simp [hq]
      have e2 : {ω' : Config | ¬ (ω f.1 : ℝ) < q ∧ (ω' f.1 : ℝ) < q} =
          {ω' : Config | (ω' f.1 : ℝ) < q} := by
        ext ω'
        simp [hq]
      rw [e1, e2, Set.empty_union, h1]
  refine measure_mono_null (t := ⋃ (f : {f : Edge // f ≠ e₀}) (q : ℚ),
      ({ω' : Config | (ω f.1 : ℝ) < q ∧ ¬ (ω' f.1 : ℝ) < q} ∪
        {ω' : Config | ¬ (ω f.1 : ℝ) < q ∧ (ω' f.1 : ℝ) < q})) ?_
    (measure_iUnion_null fun f => measure_iUnion_null fun q => hnull f q)
  intro ω' hω'
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω'
  obtain ⟨f, hf, hne⟩ := hω'
  simp only [Set.mem_iUnion]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : (ω' f : ℝ) < ω f := NNReal.coe_lt_coe.2 hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
    exact ⟨⟨f, hf⟩, q, Or.inr ⟨not_lt.2 hq2.le, hq1⟩⟩
  · have hgt' : (ω f : ℝ) < ω' f := NNReal.coe_lt_coe.2 hgt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt'
    exact ⟨⟨f, hf⟩, q, Or.inl ⟨hq1, not_lt.2 hq2.le⟩⟩

theorem ae_condRedrawCoupling_agree :
    ∀ᵐ p ∂(condRedrawCoupling P e₀), ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f := by
  have hmeas : MeasurableSet {p : Config × Config | ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f} := by
    have : {p : Config × Config | ∀ f : Edge, f ≠ e₀ → p.1 f = p.2 f} =
        ⋂ f : Edge, ⋂ (_ : f ≠ e₀), {p : Config × Config | p.1 f = p.2 f} := by
      ext p
      simp
    rw [this]
    exact MeasurableSet.iInter fun f => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply f).comp measurable_fst)
        ((measurable_pi_apply f).comp measurable_snd)
  unfold condRedrawCoupling
  rw [Measure.ae_comp_iff hmeas]
  filter_upwards [ae_condRedrawKernel_agree P e₀] with ω hω
  rw [Kernel.prod_apply]
  have h1 : ∀ᵐ ω' ∂(condRedrawKernel P e₀ ω), ∀ f : Edge, f ≠ e₀ → ω' f = ω f := hω
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := condRedrawKernel P e₀ ω)
    (ν := condRedrawKernel P e₀ ω)).ae h1
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := condRedrawKernel P e₀ ω)
    (ν := condRedrawKernel P e₀ ω)).ae h1
  filter_upwards [hfst, hsnd] with p h1 h2 f hf
  rw [h1 f hf, h2 f hf]

end MultiplicityAux

open MultiplicityAux

/-- **The coupling by conditional redraw of `ω_{e₀}`.** -/
theorem Route.F331 : Stmt.F331 := by
  intro P _ hP t₀ δ₀ γ hc e₀
  have hm := otherEdges_le_measurableSpace e₀
  refine ⟨condRedrawCoupling P e₀, inferInstance, condRedrawCoupling_map_fst P e₀, condRedrawCoupling_map_snd P e₀,
    ae_condRedrawCoupling_agree P e₀, fun A B hA hB => condRedrawCoupling_formula P e₀ hA hB, ?_⟩
  intro A hA
  have hB : MeasurableSet {ω : Config | (ω e₀ : ℝ) < t₀ - δ₀} :=
    measurableSet_lt (measurable_coe_nnreal_real.comp (measurable_pi_apply e₀)) measurable_const
  have h1 : {p : Config × Config | p.1 ∈ A ∧ (p.2 e₀ : ℝ) < t₀ - δ₀} =
      A ×ˢ {ω : Config | (ω e₀ : ℝ) < t₀ - δ₀} := rfl
  rw [h1, condRedrawCoupling_prod_apply P e₀ hA hB]
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal δ₀ ≤ condRedrawKernel P e₀ ω {ω : Config | (ω e₀ : ℝ) < t₀ - δ₀} := by
    filter_upwards [hc.2.2.2.1 e₀, condExpKernel_ae_eq_condExp (μ := P) hm hB] with ω h1 h2
    rw [condRedrawKernel_apply, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    have : δ₀ < (condExpKernel P (otherEdges e₀) ω).real {ω : Config | (ω e₀ : ℝ) < t₀ - δ₀} := by
      rw [h2]
      exact h1
    exact this.le
  have hPA : P A = ∫⁻ ω, condRedrawKernel P e₀ ω A ∂P := by
    conv_lhs => rw [← condRedrawKernel_comp P e₀]
    exact Measure.bind_apply hA (Kernel.aemeasurable _)
  calc ENNReal.ofReal δ₀ * P A = ∫⁻ ω, ENNReal.ofReal δ₀ * condRedrawKernel P e₀ ω A ∂P := by
        rw [hPA, lintegral_const_mul _ (Kernel.measurable_coe _ hA)]
    _ ≤ ∫⁻ ω, condRedrawKernel P e₀ ω A * condRedrawKernel P e₀ ω {ω : Config | (ω e₀ : ℝ) < t₀ - δ₀} ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with ω h
        calc ENNReal.ofReal δ₀ * condRedrawKernel P e₀ ω A = condRedrawKernel P e₀ ω A * ENNReal.ofReal δ₀ :=
              mul_comm _ _
          _ ≤ _ := by gcongr

end AhlbergHoffman.A2.PartF
