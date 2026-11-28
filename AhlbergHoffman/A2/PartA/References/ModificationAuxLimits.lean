/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.ModificationAuxLaw

/-! # Preservation of avoiding paths in a joint weak limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA.Modification

open R418.Exist

local notation "X" => Xsp
local notation "Z2" => (ℤ × ℤ)

/-- An upward change supported on `F`. -/
def raisedPairs (F : Finset Edge) (lam : ℝ) : Set (X × X) :=
  {q | (∀ e, envOf q.1 e ≤ envOf q.2 e) ∧
    (∀ e, e ∉ F → envOf q.2 e = envOf q.1 e) ∧
    ∀ e ∈ F, lam ≤ (envOf q.2 e : ℝ)}

theorem isClosed_raisedPairs (F : Finset Edge) (lam : ℝ) : IsClosed (raisedPairs F lam) := by
  have hf (e : Edge) : Continuous fun q : X × X => envOf q.1 e :=
    (continuous_apply e).comp (continuous_envOf.comp continuous_fst)
  have hs (e : Edge) : Continuous fun q : X × X => envOf q.2 e :=
    (continuous_apply e).comp (continuous_envOf.comp continuous_snd)
  simp only [raisedPairs, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun e => isClosed_le (hf e) (hs e)).inter
    ((isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_eq (hs e) (hf e)).inter
      (isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_subtype_val.comp (hs e))))

/-- A finite prefix already visits an edge in `F`, or the two paths agree at `k`.
Valid codes are included so that this is a closed set in the original real product. -/
def prefixComparison (F : Finset Edge) (x : Z2) (N k : ℕ) : Set (X × X) :=
  {q | validCodes q.1 ∧ validCodes q.2 ∧
    ((∃ j < N, ∃ e ∈ F,
      s(stoppedPath q.1 x j, stoppedPath q.1 x (j + 1)) = e.val) ∨
      stoppedPath q.2 x k = stoppedPath q.1 x k)}

theorem isClosed_prefixComparison (F : Finset Edge) (x : Z2) (N k : ℕ) :
    IsClosed (prefixComparison F x N k) := by
  apply IsSeqClosed.isClosed
  intro u q hu hlim
  have hf : Tendsto (fun n => (u n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have hs : Tendsto (fun n => (u n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  refine ⟨isClosed_validCodes.mem_of_tendsto hf (Eventually.of_forall fun n => (hu n).1),
    isClosed_validCodes.mem_of_tendsto hs (Eventually.of_forall fun n => (hu n).2.1), ?_⟩
  have hp := (Filter.eventually_all_finset (Finset.range (N + 1))).2
    (fun j _ => stoppedPath_eventually_eq (fun n => (hu n).1) hf x j)
  obtain ⟨n, ⟨⟨hn, hnk₁⟩, hnk₂⟩⟩ :=
    ((hp.and (stoppedPath_eventually_eq (fun n => (hu n).1) hf x k)).and
      (stoppedPath_eventually_eq (fun n => (hu n).2.1) hs x k)).exists
  rcases (hu n).2.2 with ⟨j, hj, e, he, hje⟩ | heq
  · left
    refine ⟨j, hj, e, he, ?_⟩
    rwa [hn j (Finset.mem_range.2 (by omega)),
      hn (j + 1) (Finset.mem_range.2 (by omega))] at hje
  · right
    rwa [hnk₁, hnk₂] at heq

theorem pairLaw_raisedPairs (r : Plane →L[ℝ] ℝ)
    (A : Measure (Config × Config)) [IsProbabilityMeasure A] (F : Finset Edge) (lam : ℝ)
    (hA : ∀ᵐ q ∂A, (∀ e, q.1 e ≤ q.2 e) ∧
      (∀ e, e ∉ F → q.2 e = q.1 e) ∧ ∀ e ∈ F, lam ≤ (q.2 e : ℝ)) (n : ℕ) :
    (pairLaw r A n : Measure (X × X)) (raisedPairs F lam) = 1 := by
  apply (prob_compl_eq_zero_iff (isClosed_raisedPairs F lam).measurableSet).1
  apply ae_iff.1
  apply (ae_map_iff (measurable_pairState r).aemeasurable
    (isClosed_raisedPairs F lam).measurableSet).2
  filter_upwards [(measurePreserving_snd (μ := unif (n + 1)) (ν := A)).quasiMeasurePreserving.ae hA] with q hq
  simpa only [raisedPairs, pairState, envOf_Ξ, mem_ofPred_eq] using hq

/-- The failure of a finite prefix comparison is bounded uniformly in the target
level by the tail of finite-geodesic lengths in the input environment. -/
theorem pairLaw_prefixComparison_compl_le (r : Plane →L[ℝ] ℝ) (hr : r ≠ 0)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (A : Measure (Config × Config)) [IsProbabilityMeasure A] (a : ℝ≥0)
    (hfst : A.map Prod.fst ≤ a • P) (F : Finset Edge)
    (hA : ∀ᵐ q ∂A, (∀ e, q.1 e ≤ q.2 e) ∧ (∀ e, e ∉ F → q.2 e = q.1 e))
    (x : Z2) (N k n : ℕ) :
    (pairLaw r A n : Measure (X × X)) (prefixComparison F x N k)ᶜ ≤
      (a : ℝ≥0∞) * P (shortGeodesics F x N)ᶜ := by
  have hAC : A.map Prod.fst ≪ P :=
    (Measure.absolutelyContinuous_of_le hfst).trans Measure.smul_absolutelyContinuous
  have hmetric : ∀ᵐ q ∂A, IsMetricConfig q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hAC.ae_le (ae_isMetricConfig P hP))
  have hpoint : ∀ᵐ q ∂(unif (n + 1)).prod A,
      pairState r q ∈ (prefixComparison F x N k)ᶜ → q.2.1 ∈ (shortGeodesics F x N)ᶜ := by
    filter_upwards [(measurePreserving_snd (μ := unif (n + 1)) (ν := A)).quasiMeasurePreserving.ae hA,
      (measurePreserving_snd (μ := unif (n + 1)) (ν := A)).quasiMeasurePreserving.ae hmetric] with q hq hqmetric
    intro hbad hshort
    apply hbad
    refine ⟨validCodes_Ξ r q.1 q.2.1, validCodes_Ξ r q.1 q.2.2, ?_⟩
    by_cases hhit : ∃ j < N, ∃ e ∈ F,
        s(stoppedPath (Ξ r q.1 q.2.1) x j,
          stoppedPath (Ξ r q.1 q.2.1) x (j + 1)) = e.val
    · exact Or.inl hhit
    · right
      have havoid : avoidsEdges (stoppedPath (Ξ r q.1 q.2.1)) F x :=
        avoidsEdges_of_prefix hr q.1 hqmetric F x N hshort
          (fun j hj e he hje => hhit ⟨j, hj, e, he, hje⟩)
      exact congrFun (stoppedPath_raise hr q.1 hqmetric F hq.1 hq.2 x havoid) k
  calc
    (pairLaw r A n : Measure (X × X)) (prefixComparison F x N k)ᶜ =
        ((unif (n + 1)).prod A) ((pairState r) ⁻¹' (prefixComparison F x N k)ᶜ) :=
      Measure.map_apply (measurable_pairState r) (isClosed_prefixComparison F x N k).measurableSet.compl
    _ ≤ ((unif (n + 1)).prod A) ((fun q : ℝ × (Config × Config) => q.2.1) ⁻¹'
        (shortGeodesics F x N)ᶜ) := measure_mono_ae hpoint
    _ = (A.map Prod.fst) (shortGeodesics F x N)ᶜ := by
      have hset : (fun q : ℝ × (Config × Config) => q.2.1) ⁻¹' (shortGeodesics F x N)ᶜ =
          Set.univ ×ˢ (Prod.fst ⁻¹' (shortGeodesics F x N)ᶜ) := by ext q; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul,
        Measure.map_apply measurable_fst (measurableSet_shortGeodesics F x N).compl]
    _ ≤ (a • P) (shortGeodesics F x N)ᶜ := hfst _
    _ = (a : ℝ≥0∞) * P (shortGeodesics F x N)ᶜ := by
      simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- Every input path avoiding `F` is preserved in any indicated joint limit.
The full input environment marginal, rather than continuity of geodesic selection,
controls possible late visits to `F`. -/
theorem ae_stoppedPath_raise_of_joint_limit (r : Plane →L[ℝ] ℝ) (hr : r ≠ 0)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (A : Measure (Config × Config)) [IsProbabilityMeasure A] (a : ℝ≥0)
    (hfst : A.map Prod.fst ≤ a • P) (F : Finset Edge)
    (hA : ∀ᵐ q ∂A, (∀ e, q.1 e ≤ q.2 e) ∧ (∀ e, e ∉ F → q.2 e = q.1 e))
    {ψ : ℕ → ℕ} {κ : ProbabilityMeasure (X × X)}
    (hκ : Tendsto (fun n => pairLaw r A (ψ n)) atTop (𝓝 κ)) :
    ∀ᵐ q ∂(κ : Measure (X × X)), ∀ x,
      avoidsEdges (stoppedPath q.1) F x → stoppedPath q.2 x = stoppedPath q.1 x := by
  apply ae_all_iff.2
  intro x
  have hall : ∀ᵐ q ∂(κ : Measure (X × X)), ∀ k,
      avoidsEdges (stoppedPath q.1) F x → stoppedPath q.2 x k = stoppedPath q.1 x k := by
    apply ae_all_iff.2
    intro k
    let B : Set (X × X) := {q | avoidsEdges (stoppedPath q.1) F x ∧
      stoppedPath q.2 x k ≠ stoppedPath q.1 x k}
    have hbound (N : ℕ) : (κ : Measure (X × X)) B ≤
        (a : ℝ≥0∞) * P (shortGeodesics F x N)ᶜ := by
      have hsub : B ⊆ (prefixComparison F x N k)ᶜ := by
        rintro q ⟨ha, he⟩ ⟨_, _, hh | hh⟩
        · obtain ⟨j, _, e, he, hje⟩ := hh
          exact ha j e he hje
        · exact he hh
      refine (measure_mono hsub).trans
        ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hκ
          (isClosed_prefixComparison F x N k).isOpen_compl).trans ?_)
      have hb := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n =>
        pairLaw_prefixComparison_compl_le r hr P hP A a hfst F hA x N k (ψ n))
      simpa using hb
    have hzero : (κ : Measure (X × X)) B = 0 := by
      apply le_antisymm _ bot_le
      have hlim := ENNReal.Tendsto.const_mul (a := (a : ℝ≥0∞))
        (tendsto_measure_not_shortGeodesics P hP F x) (Or.inr ENNReal.coe_ne_top)
      simpa using ge_of_tendsto hlim (Eventually.of_forall hbound)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with q hq ha
    by_contra he
    exact hq ⟨ha, he⟩
  filter_upwards [hall] with q hq ha
  exact funext fun k => hq k ha

end AhlbergHoffman.A2.PartA.Modification
