/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Endpoint slopes: upward modification of finitely many edges

Under upward finite energy, construct a
probability kernel raising one edge by conditioning on all other coordinates. Iterating these
kernels gives an upward finite-edge coupling whose second marginal is absolutely continuous
with respect to the original law. Restricting to a sublevel set of its Radon–Nikodym derivative
then gives a finite domination constant while losing arbitrarily little mass.

The proof uses only the finite-energy definition and Mathlib measure theory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

private def otherWeights (e : Edge) (ω : Config) : {f : Edge // f ≠ e} → ℝ≥0 :=
  fun f => ω f

private theorem measurable_otherWeights (e : Edge) : Measurable (otherWeights e) :=
  measurable_pi_iff.2 fun f => measurable_pi_apply f.val

private theorem otherEdges_eq_comap (e : Edge) :
    otherEdges e = MeasurableSpace.comap (otherWeights e) inferInstance := by
  simp only [otherEdges, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

/-- Disintegrate over all coordinates except the selected edge. -/
private theorem conditional_edge_kernel
    (P : Measure Config) [IsProbabilityMeasure P] (e : Edge) :
    ∃ κ : Kernel Config Config, IsMarkovKernel κ ∧ κ ∘ₘ P = P ∧
      (∀ᵐ ω ∂P, ∀ᵐ η ∂κ ω, ∀ f, f ≠ e → η f = ω f) ∧
      ∀ (t : ℝ),
        (fun ω => (κ ω).real {η | t < (η e : ℝ)}) =ᵐ[P]
          condExp (otherEdges e) P
            ({η : Config | t < (η e : ℝ)}.indicator fun _ => (1 : ℝ)) := by
  let k := condDistrib id (otherWeights e) P
  let κ := k.comap (otherWeights e) (measurable_otherWeights e)
  have hκ : κ ∘ₘ P = P := by
    change (k.comap (otherWeights e) (measurable_otherWeights e)) ∘ₘ P = P
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, condDistrib_comp_map
        (measurable_otherWeights e).aemeasurable aemeasurable_id, Measure.map_id]
  have hs : MeasurableSet {q : ({f : Edge // f ≠ e} → ℝ≥0) × Config |
      ∀ f : {f : Edge // f ≠ e}, q.2 f = q.1 f} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun f =>
      measurableSet_eq_fun ((measurable_pi_apply f.val).comp measurable_snd)
        ((measurable_pi_apply f).comp measurable_fst)
  have hsupport : ∀ᵐ q ∂((P.map (otherWeights e)) ⊗ₘ k),
      ∀ f : {f : Edge // f ≠ e}, q.2 f = q.1 f := by
    rw [compProd_map_condDistrib (measurable_otherWeights e).aemeasurable aemeasurable_id]
    exact (ae_map_iff ((measurable_otherWeights e).prodMk measurable_id).aemeasurable hs).2
      (Eventually.of_forall fun _ _ => rfl)
  refine ⟨κ, inferInstance, hκ, ?_, ?_⟩
  · have h := Measure.ae_ae_of_ae_compProd hsupport
    have h' := ae_of_ae_map (measurable_otherWeights e).aemeasurable h
    filter_upwards [h'] with ω hω
    filter_upwards [hω] with η hη using fun f hf => hη ⟨f, hf⟩
  · intro t
    have ht : MeasurableSet {η : Config | t < (η e : ℝ)} :=
      measurableSet_lt measurable_const ((measurable_pi_apply e).coe_nnreal_real)
    simpa only [κ, Kernel.comap_apply, k, id_eq, preimage_id_eq,
      ← otherEdges_eq_comap e] using
      (condDistrib_ae_eq_condExp (measurable_otherWeights e) measurable_id ht)

/-- Keep weights above the threshold; otherwise sample from the conditional upper tail.
The output law is absolutely continuous with respect to the original environment law. -/
private theorem exists_upward_edge_kernel
    (P : Measure Config) [IsProbabilityMeasure P] (hP : HasUpwardFiniteEnergy P)
    (e : Edge) (lam : ℝ) (hlam : 0 < lam)
    (htail : 0 < P {ω | lam < (ω e : ℝ)}) :
    ∃ K : Kernel Config Config, IsMarkovKernel K ∧ K ∘ₘ P ≪ P ∧
      ∀ᵐ ω ∂P, ∀ᵐ η ∂K ω,
        (∀ f, ω f ≤ η f) ∧ (∀ f, f ≠ e → η f = ω f) ∧ lam ≤ (η e : ℝ) := by
  classical
  obtain ⟨κ, hκM, hκP, hκsupport, hκcond⟩ := conditional_edge_kernel P e
  have := hκM
  let T : Set Config := {ω | lam < (ω e : ℝ)}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_pi_apply e).coe_nnreal_real
  have hpos : ∀ᵐ ω ∂P, κ ω T ≠ 0 := by
    filter_upwards [hP e lam hlam htail, hκcond lam] with ω hω heq
    have ht : 0 < (κ ω T).toReal := by
      change 0 < (κ ω).real {η | lam < (η e : ℝ)}
      rwa [heq]
    exact (ENNReal.toReal_pos_iff.1 ht).1.ne'
  let N := (κ.restrict hT).withDensity (fun ω _ => (κ ω T)⁻¹)
  have hN (ω : Config) : N ω = (κ ω T)⁻¹ • (κ ω).restrict T := by
    rw [Kernel.withDensity_apply _ ((κ.measurable_coe hT).comp measurable_fst).inv,
      Kernel.restrict_apply, withDensity_const]
  have hNac (ω : Config) : N ω ≪ κ ω := by
    rw [hN]
    exact Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hNtail (ω : Config) : ∀ᵐ η ∂N ω, η ∈ T := by
    rw [hN]
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hT)
  let K₀ := Kernel.piecewise hT Kernel.id N
  have hKprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (K₀ ω) := by
    filter_upwards [hpos] with ω hω
    change IsProbabilityMeasure (if ω ∈ T then Kernel.id ω else N ω)
    split_ifs
    · infer_instance
    · refine ⟨?_⟩
      rw [hN, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hω (measure_ne_top _ _)]
  have hKac : K₀ ∘ₘ P ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hPs => ?_
    have hzero : ∀ᵐ ω ∂P, κ ω s = 0 := by
      apply (lintegral_eq_zero_iff (κ.measurable_coe hs)).1
      rw [← Measure.bind_apply hs κ.aemeasurable, hκP, hPs]
    rw [Measure.bind_apply hs K₀.aemeasurable]
    apply lintegral_eq_zero_iff (K₀.measurable_coe hs) |>.2
    filter_upwards [hzero, (measure_eq_zero_iff_ae_notMem.1 hPs)] with ω hω hωs
    change (if ω ∈ T then Kernel.id ω else N ω) s = 0
    split_ifs
    · simp only [Kernel.id_apply, Measure.dirac_apply' _ hs,
        indicator_of_notMem hωs]
    · exact hNac ω hω
  have hKsupport : ∀ᵐ ω ∂P, ∀ᵐ η ∂K₀ ω,
      (∀ f, ω f ≤ η f) ∧ (∀ f, f ≠ e → η f = ω f) ∧ lam ≤ (η e : ℝ) := by
    filter_upwards [hκsupport] with ω hω
    change ∀ᵐ η ∂(if ω ∈ T then Kernel.id ω else N ω), _
    by_cases ht : ω ∈ T
    · rw [ite_eq_left ht, Kernel.id_apply]
      rw [ae_dirac_eq]
      exact ⟨fun _ => le_rfl, fun _ _ => rfl, le_of_lt ht⟩
    · rw [ite_eq_right ht]
      filter_upwards [(hNac ω).ae_le hω, hNtail ω] with η hη hηT
      have hηT' : lam < (η e : ℝ) := hηT
      refine ⟨fun f => ?_, hη, hηT'.le⟩
      by_cases hf : f = e
      · subst f
        exact_mod_cast (le_of_not_gt ht).trans hηT'.le
      · rw [hη f hf]
  obtain ⟨K, hKeq, hKM⟩ := Kernel.exists_ae_eq_isMarkovKernel hKprob (by
    exact NeZero.ne P)
  refine ⟨K, hKM, ?_, ?_⟩
  · rwa [← Measure.comp_congr hKeq]
  · filter_upwards [hKeq, hKsupport] with ω heq hω
    rwa [← heq]

private theorem measurableSet_upward_edge_pairs (F : Finset Edge) (lam : ℝ) :
    MeasurableSet {q : Config × Config |
      (∀ e, q.1 e ≤ q.2 e) ∧ (∀ e, e ∉ F → q.2 e = q.1 e) ∧
        ∀ e ∈ F, lam ≤ (q.2 e : ℝ)} := by
  measurability

/-- Compose finitely many one-edge kernels, preserving absolute continuity at each step. -/
private theorem exists_upward_finite_edge_kernel
    (P : Measure Config) [IsProbabilityMeasure P] (hP : HasUpwardFiniteEnergy P)
    (F : Finset Edge) (lam : ℝ) (hlam : 0 < lam)
    (htail : ∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)}) :
    ∃ K : Kernel Config Config, IsMarkovKernel K ∧ K ∘ₘ P ≪ P ∧
      ∀ᵐ ω ∂P, ∀ᵐ η ∂K ω,
        (∀ e, ω e ≤ η e) ∧ (∀ e, e ∉ F → η e = ω e) ∧
          ∀ e ∈ F, lam ≤ (η e : ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Kernel.id, inferInstance, ?_, ?_⟩
    · rw [Measure.id_comp]
    · refine Eventually.of_forall fun ω => ?_
      rw [Kernel.id_apply, ae_dirac_eq]
      exact ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ he => False.elim (Finset.notMem_empty _ he)⟩
  | @insert e F _heF ih =>
    obtain ⟨K, hKM, hKac, hK⟩ := ih (fun f hf => htail f (Finset.mem_insert_of_mem hf))
    obtain ⟨L, hLM, hLac, hL⟩ := exists_upward_edge_kernel P hP e lam hlam
      (htail e (Finset.mem_insert_self e F))
    have := hKM
    have := hLM
    refine ⟨L ∘ₖ K, inferInstance, ?_, ?_⟩
    · rw [← Measure.comp_assoc]
      exact ((hKac.comp_right L).trans hLac)
    · have hLK : ∀ᵐ ω ∂P, ∀ᵐ η ∂K ω, ∀ᵐ ζ ∂L η,
          (∀ f, η f ≤ ζ f) ∧ (∀ f, f ≠ e → ζ f = η f) ∧ lam ≤ (ζ e : ℝ) :=
        Measure.ae_ae_of_ae_comp (hKac.ae_le hL)
      filter_upwards [hK, hLK] with ω hω hLω
      rw [Kernel.comp_apply]
      refine Measure.ae_comp_of_ae_ae
        ((measurableSet_upward_edge_pairs (insert e F) lam).preimage
          (measurable_const.prodMk measurable_id)) ?_
      filter_upwards [hω, hLω] with η hη hLη
      filter_upwards [hLη] with ζ hζ
      refine ⟨fun f => (hη.1 f).trans (hζ.1 f), ?_, ?_⟩
      · intro f hf
        have hfe : f ≠ e := fun h => hf (Finset.mem_insert.2 (Or.inl h))
        have hfF : f ∉ F := fun h => hf (Finset.mem_insert_of_mem h)
        exact (hζ.2.1 f hfe).trans (hη.2.1 f hfF)
      · intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hζ.2.2
        · exact (hη.2.2 f hf).trans (by exact_mod_cast hζ.1 f)

/-- A probability law absolutely continuous with respect to `P` has restrictions of arbitrarily
large mass whose densities with respect to `P` are bounded by a finite constant. -/
private theorem exists_restrict_le_smul
    (ν P : Measure Config) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (hAC : ν ≪ P) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (S : Set Config) (C : ℝ≥0), MeasurableSet S ∧ ν.restrict S ≤ C • P ∧
      1 < ν S + ENNReal.ofReal δ := by
  let S : ℕ → Set Config := fun n => {ω | ν.rnDeriv P ω ≤ n}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le (Measure.measurable_rnDeriv ν P) measurable_const
  have hSmono : Monotone S := by
    intro n m hnm ω hω
    exact le_trans hω (show (n : ℝ≥0∞) ≤ m by exact_mod_cast hnm)
  have hUnion : ν (⋃ n, S n) = 1 := by
    have hAE : (⋃ n, S n) =ᵐ[ν] Set.univ := by
      filter_upwards [hAC.ae_le (Measure.rnDeriv_lt_top ν P)] with ω hω
      apply propext
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (ν.rnDeriv P ω).toReal
      refine ⟨n, ?_⟩
      apply (ENNReal.toReal_le_toReal hω.ne (by simp)).1
      simpa using hn.le
    rw [measure_congr hAE, measure_univ]
  have hlim : Tendsto (fun n => ν (S n) + ENNReal.ofReal δ) atTop
      (𝓝 (1 + ENNReal.ofReal δ)) := by
    have h := (tendsto_measure_iUnion_atTop (μ := ν) hSmono).add
      (tendsto_const_nhds (x := ENNReal.ofReal δ))
    simpa only [Function.comp_apply, hUnion] using h
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt
    (ENNReal.lt_add_right (by simp) (ENNReal.ofReal_pos.2 hδ).ne')).exists
  refine ⟨S n, n, hSm n, ?_, hn⟩
  refine Measure.le_iff.2 fun t ht => ?_
  rw [Measure.restrict_apply ht, ← Measure.setLIntegral_rnDeriv' hAC (ht.inter (hSm n))]
  calc
    ∫⁻ ω in t ∩ S n, ν.rnDeriv P ω ∂P ≤ ∫⁻ _ in t ∩ S n, (n : ℝ≥0∞) ∂P :=
      lintegral_mono_ae ((ae_restrict_mem (ht.inter (hSm n))).mono fun ω hω => hω.2)
    _ = (n : ℝ≥0∞) * P (t ∩ S n) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ (n : ℝ≥0∞) * P t := mul_le_mul_right (measure_mono inter_subset_left) _
    _ = ((n : ℝ≥0) • P) t := by
      simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_natCast]

/-- A finite upward modification with arbitrarily small lost mass and a bounded output density. -/
theorem exists_upward_finite_edge_coupling
    (P : Measure Config) [IsProbabilityMeasure P] (hP : HasUpwardFiniteEnergy P)
    (F : Finset Edge) (lam : ℝ) (hlam : 0 < lam)
    (htail : ∀ e ∈ F, 0 < P {ω | lam < (ω e : ℝ)})
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Γ : Measure (Config × Config)) (C : ℝ≥0),
      Γ.map Prod.fst ≤ P ∧ Γ.map Prod.snd ≤ C • P ∧
      1 < Γ Set.univ + ENNReal.ofReal δ ∧
      ∀ᵐ q ∂Γ, (∀ e, q.1 e ≤ q.2 e) ∧
        (∀ e, e ∉ F → q.2 e = q.1 e) ∧
        ∀ e ∈ F, lam ≤ (q.2 e : ℝ) := by
  obtain ⟨K, hKM, hKac, hK⟩ := exists_upward_finite_edge_kernel P hP F lam hlam htail
  have := hKM
  let J := P ⊗ₘ K
  have hJfst : J.map Prod.fst = P := Measure.fst_compProd P K
  have hJsnd : J.map Prod.snd = K ∘ₘ P := Measure.snd_compProd P K
  obtain ⟨S, C, hS, hbound, hmass⟩ := exists_restrict_le_smul (K ∘ₘ P) P hKac δ hδ
  let Γ := J.restrict (Prod.snd ⁻¹' S)
  have hΓsnd : Γ.map Prod.snd = (K ∘ₘ P).restrict S := by
    rw [← hJsnd, Measure.restrict_map measurable_snd hS]
  refine ⟨Γ, C, ?_, hΓsnd ▸ hbound, ?_, ?_⟩
  · calc
      Γ.map Prod.fst ≤ J.map Prod.fst := Measure.map_mono Measure.restrict_le_self measurable_fst
      _ = P := hJfst
  · have hmass' : Γ Set.univ = (K ∘ₘ P) S := by
      rw [← hJsnd, Measure.map_apply measurable_snd hS]
      exact Measure.restrict_apply_univ _
    rwa [hmass']
  · exact ae_restrict_of_ae (Measure.ae_compProd_of_ae_ae
      (measurableSet_upward_edge_pairs F lam) hK)

end AhlbergHoffman.A2.PartA
