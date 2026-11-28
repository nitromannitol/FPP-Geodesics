/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.NearestParams
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovData
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovExtend
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovComb
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Closure
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.FillingBounds
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovRho
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovNodeVar
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Covariance of the selected pairs and of the parameter set `K(ω)`

This is part of the covariance clause of the parametrization lemma, from the specification `IsVarParam` as stated.

* `covK_eVariationOn_Icc_eq_nodes`: for a parameter `t`, the variation of `s ↦ b_s(e)` on `[0, t]` is its variation
  over the parameters in `[0, t]` (affine on the gaps; closure points add nothing).
* `covK_eVariationOn_eq_of_rel`: a variation over a set is invariant under a weakly monotone value-preserving
  correspondence (ties of parameters are allowed).
* `covK_param_eq_of_match`: if `σ(θ_z ω, n) + z = σ(ω, m)`, then `τ(θ_z ω, n) = r_z(τ(ω, m))` (the intrinsic formula
  `τ = ∑_e c_e Var b(e)`; the end order is transported by `endRank_lt_translate_iff`).
* `covK_ae_nodes_covariant_forall`: almost surely `r_z(K(ω)) = K(θ_z ω)` for every `z` (hypothesis `hnodes` of
  `exists_isContourEvent_route_of_cov`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-! ### Pointwise environments -/

/-- The variation path of the data at `ω`. -/
abbrev CovVarPath (Ga Gb : Config → Vertex → Ray) (D : VarData) (ω : Config) : Prop :=
  VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))

/-- The three pointwise covariance facts of `MeasurablePathFamily` at `ω` for the shift `z`. -/
def CovShiftFacts (D : VarData) (ω : Config) (z : Vertex) : Prop :=
  (∀ t ∈ Icc 0 (D.L ω), ∀ x y : Vertex,
      D.b (latticeShift z ω) (rParam D.L D.b ω z t) x y = D.b ω t (x + z) (y + z)) ∧
    rParam D.L D.b ω z (D.L ω) = D.L (latticeShift z ω) ∧
    rParam D.L D.b ω z '' Icc 0 (D.L ω) = Icc 0 (D.L (latticeShift z ω))

/-- What the `𝒟`-covariance uses at one environment. -/
structure CovPathEnv (Ga Gb : Config → Vertex → Ray) (D : VarData) (ω : Config) : Prop where
  path : CovVarPath Ga Gb D ω
  shift : ∀ z : Vertex, CovShiftFacts D ω z

/-- What the `K`- and pair covariance use at one environment. -/
structure CovEnv (Ga Gb : Config → Vertex → Ray) (D : VarData) (ω : Config) : Prop
    extends CovPathEnv Ga Gb D ω where
  metric : IsMetricConfig ω
  famA : IsFamilyAt Ga ω
  famB : IsFamilyAt Gb ω

/-! ### U1: the integral form of `r_z` (public copies of private lemmas of `NearestParams`) -/

section U1

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {Lf : Config → ℝ}
  {B : Config → ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

theorem covK_summable_integral (hV : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    Summable fun e : EdgeIndex =>
      edgeCoeff e * ∫ r in s..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero]
    exact summable_zero
  · by_contra hns
    have h := hV.variation_identity s t hs hst ht
    rw [tsum_eq_zero_of_not_summable hns] at h
    linarith

/-- `c_e ≤ 2^{‖z‖₁} c_{e-z}` (public copy of the private `nearestParams_edgeCoeff_le_shift`). -/
theorem covK_edgeCoeff_le_shift (z : Vertex) (e : EdgeIndex) :
    edgeCoeff e ≤ (2 : ℝ) ^ (|z.1| + |z.2|) * edgeCoeff (shiftEdge z e) := by
  have h := edgeCoeff_shiftEdge_le (-z) (shiftEdge z e)
  have h1 : shiftEdge (-z) (shiftEdge z e) = e := by
    simp [shiftEdge]
  simpa [h1] using h

theorem covK_rParam_eq_tsum (hV : VariationPath ω Ga Gb L (B ω) τ σ Ba Bb) (z : Vertex) {t : ℝ}
    (ht : t ∈ Icc 0 L) :
    rParam Lf B ω z t = ∑' e : EdgeIndex, edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
  unfold rParam mShift
  rw [intervalIntegral.integral_of_le ht.1]
  have hint (e : EdgeIndex) : Integrable (fun r => edgeCoeff (shiftEdge z e) *
      |deriv (fun p => edgeValue (B ω p) e) r|) (volume.restrict (Ioc 0 t)) := by
    have := (intervalIntegrable_abs_deriv_edge hV e le_rfl ht.1 ht.2).const_mul
      (edgeCoeff (shiftEdge z e))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp this
  have hnorm (e : EdgeIndex) : ∫ r, ‖edgeCoeff (shiftEdge z e) *
      |deriv (fun p => edgeValue (B ω p) e) r|‖ ∂(volume.restrict (Ioc 0 t)) =
      edgeCoeff (shiftEdge z e) * ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    congr 1
    funext r
    rw [Real.norm_of_nonneg (mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))]
  have hsm : Summable fun e : EdgeIndex => edgeCoeff (shiftEdge z e) *
      ∫ r in (0 : ℝ)..t, |deriv (fun p => edgeValue (B ω p) e) r| := by
    refine ((covK_summable_integral hV le_rfl ht.1 ht.2).mul_left
      ((2 : ℝ) ^ (|z.1| + |z.2|))).of_nonneg_of_le
      (fun e => mul_nonneg (edgeCoeff_pos _).le (integral_abs_deriv_edge_bounds hV e ht).1)
      (fun e => ?_)
    have := mul_le_mul_of_nonneg_right (edgeCoeff_shiftEdge_le z e)
      (integral_abs_deriv_edge_bounds hV e ht).1
    simpa only [mul_assoc] using this
  have h := integral_tsum_of_summable_integral_norm hint (by simpa only [hnorm] using hsm)
  rw [← h]
  apply tsum_congr
  intro e
  rw [integral_const_mul, intervalIntegral.integral_of_le ht.1]

end U1

/-! ### U2: the variation up to a node is the variation over the nodes -/

theorem covK_eVariationOn_Icc_eq_nodes {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ}
    {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (hV : VariationPath ω Ga Gb L B τ σ Ba Bb) (e : EdgeIndex) {t : ℝ}
    (ht : t ∈ insert (0 : ℝ) (range τ)) :
    eVariationOn (fun r => edgeValue (B r) e) (Icc 0 t) =
      eVariationOn (fun r => edgeValue (B r) e) (insert (0 : ℝ) (range τ) ∩ Iic t) := by
  set f : ℝ → ℝ := fun r => edgeValue (B r) e with hf
  set Q : Set ℝ := insert (0 : ℝ) (range τ) with hQ
  set K : Set ℝ := closure (range τ) ∩ Icc 0 t with hK
  have hQnn : ∀ s ∈ Q, 0 ≤ s := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact le_rfl
    · exact (hV.selected_interior n).1.1.le
  have hQK : Q ⊆ closure (range τ) := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact hV.lower_param_mem
    · exact subset_closure ⟨n, rfl⟩
  have htc : t ∈ closure (range τ) := hQK ht
  have ht0 : 0 ≤ t := hQnn t ht
  have htL : t ≤ L := (hV.params_bounded htc).2
  have hKc : IsClosed K := isClosed_closure.inter isClosed_Icc
  have h0K : (0 : ℝ) ∈ K := ⟨hV.lower_param_mem, le_rfl, ht0⟩
  have htK : t ∈ K := ⟨htc, ht0, le_rfl⟩
  have hKsub : K ⊆ Icc 0 t := inter_subset_right
  have hlip : LipschitzOnWith ⟨(edgeCoeff e)⁻¹, inv_nonneg.mpr (edgeCoeff_pos e).le⟩ f
      (Icc 0 t) := (hV.lipschitzOn_edge e).mono (Icc_subset_Icc le_rfl htL)
  have hbvI : BoundedVariationOn f (Icc 0 t) := by
    have := hlip.locallyBoundedVariationOn 0 t ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩
    simpa only [inter_self] using this
  have hbv : BoundedVariationOn f K :=
    ne_top_of_le_ne_top hbvI (eVariationOn.mono f hKsub)
  -- the affine filling of `f` across the gaps of `K` is `f` itself
  have hfill : EqOn f (fillScalar K f 0 t) (Icc 0 t) := by
    intro r hr
    by_cases hrK : r ∈ K
    · exact (fillScalar_eq_of_mem hrK hr).symm
    · obtain ⟨hlK, huK, -, hlr, hru, -⟩ := parameterGap_bracket hKc h0K htK hr
      obtain ⟨hlt, htu, hgap⟩ := parameterGap_open hKc h0K htK hr hrK
      set l := parameterGapLeft K r with hl
      set u := parameterGapRight K r with hu
      have hlu : l < u := hlt.trans htu
      have hfc := fillCocycle_affine_on_gap (F := fun q _ _ => f q) hKsub hlK huK hlu hgap
        ⟨hlr, hru⟩
      have hval : fillScalar K f 0 t r = ((u - r) / (u - l)) * f l + ((r - l) / (u - l)) * f u := by
        unfold fillScalar
        rw [hfc]
        rfl
      rw [hval]
      have hgap' : Ioo l u ∩ closure (range τ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro y ⟨hy, hyc⟩
        have hyK : y ∈ Ioo l u ∩ K :=
          ⟨hy, hyc, (hKsub hlK).1.trans hy.1.le, hy.2.le.trans (hKsub huK).2⟩
        rw [hgap] at hyK
        exact hyK
      exact hV.affine_on_parameter_gaps l u hlK.1 huK.1 hlu hgap' r ⟨hlr, hru⟩ e.1 (edgeHead e)
  have hsub : Q ∩ Iic t ⊆ Icc 0 t := fun s hs => ⟨hQnn s hs.1, hs.2⟩
  have hKcl : K ⊆ closure (Q ∩ Iic t) := by
    rintro x ⟨hxc, hx0, hxt⟩
    rcases eq_or_lt_of_le hxt with rfl | hxt'
    · exact subset_closure ⟨ht, show x ≤ x from le_rfl⟩
    · have h1 : x ∈ Iio t ∩ closure (range τ) := ⟨hxt', hxc⟩
      have h2 := isOpen_Iio.inter_closure h1
      refine closure_mono ?_ h2
      rintro y ⟨hyt, n, rfl⟩
      exact ⟨Or.inr ⟨n, rfl⟩, show τ n ≤ t from le_of_lt hyt⟩
  have hcont : ContinuousOn f (closure (Q ∩ Iic t)) :=
    hlip.continuousOn.mono (closure_minimal hsub isClosed_Icc)
  apply le_antisymm
  · calc eVariationOn f (Icc 0 t) = eVariationOn (fillScalar K f 0 t) (Icc 0 t) :=
          eVariationOn.eq_of_eqOn hfill
      _ = eVariationOn f K := eVariationOn_fillScalar_eq hKc h0K htK hKsub hbv
      _ ≤ eVariationOn f (closure (Q ∩ Iic t)) := eVariationOn.mono f hKcl
      _ ≤ eVariationOn f (Q ∩ Iic t) := eVariationOn_closure_le hcont
  · exact eVariationOn.mono f hsub

/-! ### U3: variation is invariant under a weakly monotone value-preserving correspondence -/

theorem covK_eVariationOn_le_of_rel {F F' : ℝ → ℝ} {Q Q' : Set ℝ} {R : ℝ → ℝ → Prop}
    (h2 : ∀ s' ∈ Q', ∃ s ∈ Q, R s s')
    (hlt' : ∀ s₁ s₁' s₂ s₂', R s₁ s₁' → R s₂ s₂' → s₁' < s₂' → s₁ ≤ s₂)
    (hval : ∀ s s', R s s' → F s = F' s') {t t' : ℝ} (ht : t ∈ Q) (htt : R t t') :
    eVariationOn F' (Q' ∩ Iic t') ≤ eVariationOn F (Q ∩ Iic t) := by
  classical
  let ψ : ℝ → ℝ := fun s' =>
    if h : s' ∈ Q' ∧ s' ≠ t' then Classical.choose (h2 s' h.1) else t
  have hψ : ∀ s' ∈ Q' ∩ Iic t', ψ s' ∈ Q ∧ R (ψ s') s' := by
    intro s' hs'
    by_cases h : s' ∈ Q' ∧ s' ≠ t'
    · have hc := Classical.choose_spec (h2 s' h.1)
      simp only [ψ, dite_eq_left h]
      exact hc
    · have hst : s' = t' := by
        by_contra hne
        exact h ⟨hs'.1, hne⟩
      simp only [ψ, dite_eq_right h]
      subst hst
      exact ⟨ht, htt⟩
  have hψt : ∀ s' ∈ Q' ∩ Iic t', ψ s' ≤ t := by
    intro s' hs'
    rcases eq_or_lt_of_le (show s' ≤ t' from hs'.2) with h | h
    · have hn : ¬ (s' ∈ Q' ∧ s' ≠ t') := fun hh => hh.2 h
      simp only [ψ, dite_eq_right hn, le_refl]
    · exact hlt' _ _ _ _ (hψ s' hs').2 htt h
  have hmono : MonotoneOn ψ (Q' ∩ Iic t') := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact hlt' _ _ _ _ (hψ a ha).2 (hψ b hb).2 h
  have hmaps : MapsTo ψ (Q' ∩ Iic t') (Q ∩ Iic t) := fun s' hs' => ⟨(hψ s' hs').1, hψt s' hs'⟩
  have heq : EqOn F' (F ∘ ψ) (Q' ∩ Iic t') := fun s' hs' => (hval _ _ (hψ s' hs').2).symm
  calc eVariationOn F' (Q' ∩ Iic t') = eVariationOn (F ∘ ψ) (Q' ∩ Iic t') :=
        eVariationOn.eq_of_eqOn heq
    _ ≤ eVariationOn F (Q ∩ Iic t) := eVariationOn.comp_le_of_monotoneOn F ψ hmono hmaps

theorem covK_eVariationOn_eq_of_rel {F F' : ℝ → ℝ} {Q Q' : Set ℝ} {R : ℝ → ℝ → Prop}
    (h1 : ∀ s ∈ Q, ∃ s' ∈ Q', R s s') (h2 : ∀ s' ∈ Q', ∃ s ∈ Q, R s s')
    (hlt : ∀ s₁ s₁' s₂ s₂', R s₁ s₁' → R s₂ s₂' → s₁ < s₂ → s₁' ≤ s₂')
    (hlt' : ∀ s₁ s₁' s₂ s₂', R s₁ s₁' → R s₂ s₂' → s₁' < s₂' → s₁ ≤ s₂)
    (hval : ∀ s s', R s s' → F s = F' s') {t t' : ℝ} (ht : t ∈ Q) (ht' : t' ∈ Q')
    (htt : R t t') :
    eVariationOn F (Q ∩ Iic t) = eVariationOn F' (Q' ∩ Iic t') := by
  refine le_antisymm ?_ (covK_eVariationOn_le_of_rel h2 hlt' hval ht htt)
  exact covK_eVariationOn_le_of_rel (R := fun s' s => R s s') h1
    (fun a a' b b' ha hb hab => hlt _ _ _ _ ha hb hab) (fun s' s h => (hval s s' h).symm) ht' htt

/-! ### U4: matched rays carry translated cocycles -/

theorem covK_b_eq_of_match {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hV : CovVarPath Ga Gb D ω) (hV' : CovVarPath Ga Gb D (latticeShift z ω)) {n m : ℕ}
    (hnm : (fun k => D.σ (latticeShift z ω) n k + z) = D.σ ω m) :
    D.b (latticeShift z ω) (D.τ (latticeShift z ω) n) = shiftCocycle z (D.b ω (D.τ ω m)) := by
  obtain ⟨C', hC', hbC'⟩ := hV'.selected_busemann n
  have ht := isBusemann_translate hC'
  rw [hnm] at ht
  have hu := R418.isBusemann_unique ht (hV.isBusemann_selected m)
  rw [hbC']
  funext x y
  have := congrFun (congrFun hu (x + z)) (y + z)
  simpa only [shiftCocycle, add_sub_cancel_right] using this

/-! ### U5: matched rays have weakly order-compatible parameters -/

theorem covK_param_le_of_match {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hmet : IsMetricConfig ω) (hmet' : IsMetricConfig (latticeShift z ω))
    (hfa : IsFamilyAt Ga ω) (hfa' : IsFamilyAt Ga (latticeShift z ω))
    (hfb : IsFamilyAt Gb ω) (hfb' : IsFamilyAt Gb (latticeShift z ω))
    (hV : CovVarPath Ga Gb D ω) (hV' : CovVarPath Ga Gb D (latticeShift z ω)) {n₁ m₁ n₂ m₂ : ℕ}
    (h₁ : (fun k => D.σ (latticeShift z ω) n₁ k + z) = D.σ ω m₁)
    (h₂ : (fun k => D.σ (latticeShift z ω) n₂ k + z) = D.σ ω m₂) :
    (D.τ ω m₁ < D.τ ω m₂ → D.τ (latticeShift z ω) n₁ ≤ D.τ (latticeShift z ω) n₂) ∧
      (D.τ (latticeShift z ω) n₁ < D.τ (latticeShift z ω) n₂ → D.τ ω m₁ ≤ D.τ ω m₂) := by
  have hcov : ∀ k, Ga (latticeShift z ω) 0 k + z = Ga ω z k := by
    intro k
    rw [hfa.2.2 z 0]
    simp only [zero_add, sub_add_cancel]
  have hσ : ∀ n, Interior Ga Gb ω (D.σ ω n 0) (D.σ ω n) := fun n => (hV.selected_interior n).2
  have hσ' : ∀ n, Interior Ga Gb (latticeShift z ω) (D.σ (latticeShift z ω) n 0)
      (D.σ (latticeShift z ω) n) := fun n => (hV'.selected_interior n).2
  -- rank comparisons in `ω` and in `θ_z ω` agree for matched rays
  have htr (i' i j' j : ℕ) (hi : (fun k => D.σ (latticeShift z ω) i' k + z) = D.σ ω i)
      (hj : (fun k => D.σ (latticeShift z ω) j' k + z) = D.σ ω j) :=
    endRank_lt_translate_iff hmet hmet' hfa.1 hfa.2.1 hfb.2.1 hfa'.1 hfa'.2.1 hfb'.2.1 hcov
      hσ hσ' hi hj
  have hr := endRank_lt_iff_of_interior hmet hfa.1 hfa.2.1 hfb.2.1 hσ
  have hr' := endRank_lt_iff_of_interior hmet' hfa'.1 hfa'.2.1 hfb'.2.1 hσ'
  constructor
  · intro hlt
    by_contra hcon
    have h1 := (hr m₁ m₂).mpr (hV.selected_order m₁ m₂ hlt)
    have h2 := (hr' n₂ n₁).mpr (hV'.selected_order n₂ n₁ (not_le.mp hcon))
    have h3 := (htr n₂ m₂ n₁ m₁ h₂ h₁).mp h2
    exact lt_asymm h1 h3
  · intro hlt
    by_contra hcon
    have h1 := (hr' n₁ n₂).mpr (hV'.selected_order n₁ n₂ hlt)
    have h2 := (hr m₂ m₁).mpr (hV.selected_order m₂ m₁ (not_le.mp hcon))
    have h3 := (htr n₁ m₁ n₂ m₂ h₁ h₂).mp h1
    exact lt_asymm h2 h3

/-! ### U6: the parameter of a matched ray is `r_z` of the parameter (the intrinsic `V`) -/

theorem covK_param_eq_of_match {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hE : CovEnv Ga Gb D ω) (hE' : CovEnv Ga Gb D (latticeShift z ω))
    (hrays : range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω)) {n m : ℕ}
    (hnm : (fun k => D.σ (latticeShift z ω) n k + z) = D.σ ω m) :
    D.τ (latticeShift z ω) n = rParam D.L D.b ω z (D.τ ω m) := by
  set ω' := latticeShift z ω with hω'
  have hV : CovVarPath Ga Gb D ω := hE.path
  have hV' : CovVarPath Ga Gb D ω' := hE'.path
  let Q : Set ℝ := insert 0 (range (D.τ ω))
  let Q' : Set ℝ := insert 0 (range (D.τ ω'))
  let R : ℝ → ℝ → Prop := fun s s' => (s = 0 ∧ s' = 0) ∨
    ∃ i j, D.τ ω i = s ∧ D.τ ω' j = s' ∧ (fun k => D.σ ω' j k + z) = D.σ ω i
  have hpos : ∀ i, 0 < D.τ ω i := fun i => (hV.selected_interior i).1.1
  have hpos' : ∀ j, 0 < D.τ ω' j := fun j => (hV'.selected_interior j).1.1
  have h1 : ∀ s ∈ Q, ∃ s' ∈ Q', R s s' := by
    rintro s (rfl | ⟨i, rfl⟩)
    · exact ⟨0, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hmem : D.σ ω i ∈ range (fun n k => D.σ ω' n k + z) := by
        rw [hrays]
        exact ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      exact ⟨D.τ ω' j, Or.inr ⟨j, rfl⟩, Or.inr ⟨i, j, rfl, rfl, hj⟩⟩
  have h2 : ∀ s' ∈ Q', ∃ s ∈ Q, R s s' := by
    rintro s' (rfl | ⟨j, rfl⟩)
    · exact ⟨0, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hmem : (fun k => D.σ ω' j k + z) ∈ range (D.σ ω) := by
        rw [← hrays]
        exact ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      exact ⟨D.τ ω i, Or.inr ⟨i, rfl⟩, Or.inr ⟨i, j, rfl, rfl, hi.symm⟩⟩
  have hord {n₁ m₁ n₂ m₂ : ℕ} (h₁ : (fun k => D.σ ω' n₁ k + z) = D.σ ω m₁)
      (h₂ : (fun k => D.σ ω' n₂ k + z) = D.σ ω m₂) :=
    covK_param_le_of_match hE.metric hE'.metric hE.famA hE'.famA hE.famB hE'.famB hV hV' h₁ h₂
  have hlt : ∀ s₁ s₁' s₂ s₂', R s₁ s₁' → R s₂ s₂' → s₁ < s₂ → s₁' ≤ s₂' := by
    rintro s₁ s₁' s₂ s₂' (⟨rfl, rfl⟩ | ⟨i₁, j₁, rfl, rfl, hm₁⟩)
      (⟨rfl, rfl⟩ | ⟨i₂, j₂, rfl, rfl, hm₂⟩) h
    · exact le_rfl
    · exact (hpos' j₂).le
    · exact absurd h (not_lt.mpr (hpos i₁).le)
    · exact (hord hm₁ hm₂).1 h
  have hlt' : ∀ s₁ s₁' s₂ s₂', R s₁ s₁' → R s₂ s₂' → s₁' < s₂' → s₁ ≤ s₂ := by
    rintro s₁ s₁' s₂ s₂' (⟨rfl, rfl⟩ | ⟨i₁, j₁, rfl, rfl, hm₁⟩)
      (⟨rfl, rfl⟩ | ⟨i₂, j₂, rfl, rfl, hm₂⟩) h
    · exact le_rfl
    · exact (hpos i₂).le
    · exact absurd h (not_lt.mpr (hpos' j₁).le)
    · exact (hord hm₁ hm₂).2 h
  have hval0 : D.b ω' 0 = shiftCocycle z (D.b ω 0) := by
    funext x y
    have := (hE.shift z).1 0 ⟨le_rfl, hV.length_pos.le⟩ x y
    rwa [rParam_zero] at this
  have hvar (e : EdgeIndex) :
      eVariationOn (fun r => edgeValue (D.b ω r) (edgeAdd z e)) (Icc 0 (D.τ ω m)) =
        eVariationOn (fun r => edgeValue (D.b ω' r) e) (Icc 0 (D.τ ω' n)) := by
    rw [covK_eVariationOn_Icc_eq_nodes hV _ (Or.inr ⟨m, rfl⟩),
      covK_eVariationOn_Icc_eq_nodes hV' _ (Or.inr ⟨n, rfl⟩)]
    refine covK_eVariationOn_eq_of_rel h1 h2 hlt hlt' ?_ (Or.inr ⟨m, rfl⟩) (Or.inr ⟨n, rfl⟩)
      (Or.inr ⟨m, n, rfl, rfl, hnm⟩)
    rintro s s' (⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
    · simp only [hval0, edgeValue_shiftCocycle]
    · rw [covK_b_eq_of_match hV hV' hij, edgeValue_shiftCocycle]
  have hτm : D.τ ω m ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self (hV.selected_interior m).1
  have hτn : D.τ ω' n ∈ Icc 0 (D.L ω') := Ioo_subset_Icc_self (hV'.selected_interior n).1
  have hint (e : EdgeIndex) :
      ∫ r in (0 : ℝ)..D.τ ω' n, |deriv (fun p => edgeValue (D.b ω' p) e) r| =
        ∫ r in (0 : ℝ)..D.τ ω m, |deriv (fun p => edgeValue (D.b ω p) (edgeAdd z e)) r| := by
    have e1 := eVariationOn_eq_integral_abs_deriv hτn.1
      ((hV'.lipschitzOn_edge e).mono (Icc_subset_Icc le_rfl hτn.2))
    have e2 := eVariationOn_eq_integral_abs_deriv hτm.1
      ((hV.lipschitzOn_edge (edgeAdd z e)).mono (Icc_subset_Icc le_rfl hτm.2))
    have hv := hvar e
    rw [e1, e2] at hv
    have n1 : 0 ≤ ∫ r in (0 : ℝ)..D.τ ω' n, |deriv (fun p => edgeValue (D.b ω' p) e) r| :=
      intervalIntegral.integral_nonneg hτn.1 (fun r _ => abs_nonneg _)
    have n2 : 0 ≤ ∫ r in (0 : ℝ)..D.τ ω m,
        |deriv (fun p => edgeValue (D.b ω p) (edgeAdd z e)) r| :=
      intervalIntegral.integral_nonneg hτm.1 (fun r _ => abs_nonneg _)
    exact ((ENNReal.ofReal_eq_ofReal_iff n2 n1).mp hv).symm
  have hid := hV'.variation_identity 0 (D.τ ω' n) le_rfl hτn.1 hτn.2
  rw [sub_zero] at hid
  rw [hid, covK_rParam_eq_tsum hV z hτm]
  simp_rw [hint]
  rw [← tsum_edgeAdd z (fun e => edgeCoeff (shiftEdge z e) *
    ∫ r in (0 : ℝ)..D.τ ω m, |deriv (fun p => edgeValue (D.b ω p) e) r|)]
  simp only [shiftEdge_edgeAdd]

/-! ### U7: pairs and parameters at one environment -/

theorem covK_pairs_eq {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hE : CovEnv Ga Gb D ω) (hE' : CovEnv Ga Gb D (latticeShift z ω))
    (hrays : range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω)) :
    range (fun n => (D.τ (latticeShift z ω) n, D.σ (latticeShift z ω) n)) =
      range (fun n => (rParam D.L D.b ω z (D.τ ω n), fun k => D.σ ω n k - z)) := by
  ext p
  constructor
  · rintro ⟨n, rfl⟩
    have hmem : (fun k => D.σ (latticeShift z ω) n k + z) ∈ range (D.σ ω) := by
      rw [← hrays]
      exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    refine ⟨m, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨(covK_param_eq_of_match hE hE' hrays hm.symm).symm, ?_⟩
    rw [hm]
    funext k
    simp only [add_sub_cancel_right]
  · rintro ⟨m, rfl⟩
    have hmem : D.σ ω m ∈ range (fun n k => D.σ (latticeShift z ω) n k + z) := by
      rw [hrays]
      exact ⟨m, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    have hn' : (fun k => D.σ (latticeShift z ω) n k + z) = D.σ ω m := hn
    refine ⟨n, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨covK_param_eq_of_match hE hE' hrays hn', ?_⟩
    rw [← hn']
    funext k
    simp only [add_sub_cancel_right]

theorem covK_image_range_eq {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hE : CovEnv Ga Gb D ω) (hE' : CovEnv Ga Gb D (latticeShift z ω))
    (hrays : range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω)) :
    rParam D.L D.b ω z '' range (D.τ ω) = range (D.τ (latticeShift z ω)) := by
  have h := congrArg (fun S => Prod.fst '' S) (covK_pairs_eq hE hE' hrays)
  simp only [← range_comp] at h
  rw [← range_comp]
  exact h.symm

/-! ### U7 (nodes): the image of `K` from the image of the parameters -/

theorem covK_image_nodes_eq_of_range {ω : Config} {z : Vertex} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hV : CovVarPath Ga Gb D ω)
    (hlen : rParam D.L D.b ω z (D.L ω) = D.L (latticeShift z ω))
    (hrange : rParam D.L D.b ω z '' range (D.τ ω) = range (D.τ (latticeShift z ω))) :
    rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω) := by
  have hcont : ContinuousOn (rParam D.L D.b ω z) (Icc 0 (D.L ω)) :=
    nearestParams_continuousOn_rParam (Lf := D.L) (B := D.b) hV z
  have hSsub : insert (0 : ℝ) (insert (D.L ω) (range (D.τ ω))) ⊆ Icc 0 (D.L ω) := by
    rintro y (rfl | rfl | ⟨n, rfl⟩)
    · exact ⟨le_rfl, hV.length_pos.le⟩
    · exact ⟨hV.length_pos.le, le_rfl⟩
    · exact hV.params_bounded (subset_closure ⟨n, rfl⟩)
  have hclsub : closure (insert (0 : ℝ) (insert (D.L ω) (range (D.τ ω)))) ⊆ Icc 0 (D.L ω) :=
    closure_minimal hSsub isClosed_Icc
  have himgS : rParam D.L D.b ω z '' insert (0 : ℝ) (insert (D.L ω) (range (D.τ ω))) =
      insert 0 (insert (D.L (latticeShift z ω)) (range (D.τ (latticeShift z ω)))) := by
    rw [image_insert_eq, image_insert_eq, hrange, rParam_zero, hlen]
  unfold VarData.nodes
  rw [← himgS]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ((hcont x (hclsub hx)).mono hSsub).mem_closure_image hx
  · have hcpt : IsCompact (rParam D.L D.b ω z '' closure (insert (0 : ℝ)
        (insert (D.L ω) (range (D.τ ω))))) :=
      (isCompact_Icc.of_isClosed_subset isClosed_closure hclsub).image_of_continuousOn
        (hcont.mono hclsub)
    exact closure_minimal (image_mono subset_closure) hcpt.isClosed

/-! ### The almost sure environments -/

/-- An almost sure property holds almost surely at all lattice translates. -/
theorem covK_ae_all_shifts {P : Measure Config} (hP : IsTranslationInvariant P) {p : Config → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂P, ∀ v : Vertex, p (latticeShift v ω) := by
  rw [ae_all_iff]
  intro v
  exact (hP v).quasiMeasurePreserving.ae h

theorem covK_ae_pathEnv {P : Measure Config} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) : ∀ᵐ ω ∂P, CovPathEnv Ga Gb D ω := by
  have hc : ∀ᵐ ω ∂P, ∀ z : Vertex, CovShiftFacts D ω z := by
    rw [ae_all_iff]
    intro z
    filter_upwards [hD.family.coordinate_covariant z, hD.family.param_length z,
      hD.family.param_image z] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hD.path, hc] with ω h1 h2
  exact ⟨h1, h2⟩

theorem covK_ae_pathEnv_shifts {P : Measure Config} (hP : IsTranslationInvariant P)
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ v : Vertex, CovPathEnv Ga Gb D (latticeShift v ω) :=
  covK_ae_all_shifts hP (covK_ae_pathEnv hD)

theorem covK_ae_covEnv_shifts (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCoalescingFamily P Ga) (hGb : IsCoalescingFamily P Gb)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ v : Vertex, CovEnv Ga Gb D (latticeShift v ω) := by
  refine covK_ae_all_shifts hP.ergodic.1 ?_
  obtain ⟨-, hra, hcova, hcoa⟩ := hGa
  obtain ⟨-, hrb, hcovb, hcob⟩ := hGb
  filter_upwards [covK_ae_pathEnv hD, ae_isMetricConfig P hP, hra, hcova, hcoa, hrb, hcovb, hcob]
    with ω h1 h2 ha1 ha2 ha3 hb1 hb2 hb3
  exact ⟨h1, h2, ⟨ha1, ha3, fun z x => ha2 x z⟩, ⟨hb1, hb3, fun z x => hb2 x z⟩⟩

/-! ### Pair covariance and `K`-covariance -/

/-- `K`-covariance (`hnodes` of `exists_isContourEvent_route_of_cov`). -/
theorem covK_ae_nodes_covariant_forall (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCoalescingFamily P Ga) (hGb : IsCoalescingFamily P Gb)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ z : Vertex, rParam D.L D.b ω z '' D.nodes ω = D.nodes (latticeShift z ω) := by
  filter_upwards [covK_ae_covEnv_shifts P hP hGa hGb hD] with ω h z
  have hE : CovEnv Ga Gb D ω := by
    have h0 := h 0
    rw [latticeShift_zero] at h0
    exact h0
  exact covK_image_nodes_eq_of_range hE.path (hE.shift z).2.1
    (covK_image_range_eq hE (h z) (hD.covariant_rays z ω))

end AhlbergHoffman.A2.PartE
