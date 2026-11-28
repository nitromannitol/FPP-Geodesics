/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartE.Route.ClassBoundsGeneric
public import AhlbergHoffman.A2.PartE.Infra.Coalescence

/-!
# Mass transport for the classes of `∼_σ`

The relation `m ∼_σ n` (coalescence of `g_m^σ` and `g_n^σ`) is
almost surely an equivalence relation on `ℤ` (the domains of `t^±` hold on `Σ_var`),
null-measurable and covariant under the iterates `S^z` of the curve-following map, which preserve
`P_+` but are only almost everywhere measurable. A measurable, everywhere-equivalence modification of the
relation and measure-preserving modifications of the iterates reduce the bounds to the generic mass-transport
bounds of `PartE` (`PartE.classBounds_lintegral_card_least_le`, `classBounds_ae_finite_of_bddBelow/Above`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

section Generic

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem exists_measurable_equivalence (r : X → ℤ → ℤ → Prop) (hr : ∀ᵐ ξ ∂ν, Equivalence (r ξ))
    (hmeas : ∀ m n, NullMeasurableSet {ξ | r ξ m n} ν) :
    ∃ r' : X → ℤ → ℤ → Prop, (∀ ξ, Equivalence (r' ξ)) ∧ (∀ m n, MeasurableSet {ξ | r' ξ m n}) ∧
      ∀ᵐ ξ ∂ν, r' ξ = r ξ := by
  classical
  choose B hBsub hBmeas hBae using fun m n => (hmeas m n).exists_measurable_superset_ae_eq
  let Bad : Set X := {ξ | ¬ Equivalence (r ξ)} ∪ ⋃ m : ℤ, ⋃ n : ℤ, (B m n \ {ξ | r ξ m n})
  have hBad : ν Bad = 0 := by
    refine measure_union_null (ae_iff.1 hr) (measure_iUnion_null fun m => measure_iUnion_null fun n => ?_)
    exact (ae_eq_set.1 (hBae m n)).1
  let N : Set X := toMeasurable ν Bad
  have hNm : MeasurableSet N := measurableSet_toMeasurable ν Bad
  have hN0 : ν N = 0 := by rw [measure_toMeasurable]; exact hBad
  have hNsub : Bad ⊆ N := subset_toMeasurable ν Bad
  let r' : X → ℤ → ℤ → Prop := fun ξ m n => (ξ ∉ N ∧ ξ ∈ B m n) ∨ (ξ ∈ N ∧ m = n)
  have hoff : ∀ ξ, ξ ∉ N → ∀ m n, r' ξ m n ↔ r ξ m n := by
    intro ξ hξ m n
    have h1 : ξ ∉ B m n \ {ξ | r ξ m n} := fun h => hξ (hNsub (Or.inr (by
      simp only [mem_iUnion]; exact ⟨m, n, h⟩)))
    refine ⟨?_, fun h => Or.inl ⟨hξ, hBsub m n h⟩⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · by_contra hc
      exact h1 ⟨h, hc⟩
    · exact absurd h hξ
  refine ⟨r', fun ξ => ?_, fun m n => ?_, ?_⟩
  · by_cases hξ : ξ ∈ N
    · have : r' ξ = fun m n => m = n := by
        funext m n
        exact propext ⟨fun h => h.elim (fun h => absurd hξ h.1) fun h => h.2, fun h => Or.inr ⟨hξ, h⟩⟩
      rw [this]
      exact ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    · have : r' ξ = r ξ := funext fun m => funext fun n => propext (hoff ξ hξ m n)
      rw [this]
      by_contra hne
      exact hξ (hNsub (Or.inl hne))
  · have : {ξ | r' ξ m n} = (B m n \ N) ∪ (N ∩ {_ξ | m = n}) := by
      ext ξ
      simp [r', and_comm]
    rw [this]
    exact ((hBmeas m n).diff hNm).union (hNm.inter (MeasurableSet.const _))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ξ hξ
    exact funext fun m => funext fun n => propext (hoff ξ hξ m n)

theorem exists_measurePreserving_modification (T : ℤ → X → X) (hT : ∀ z, AEMeasurable (T z) ν)
    (hmap : ∀ z, Measure.map (T z) ν = ν) :
    ∃ τ : ℤ → X → X, (∀ z, MeasurePreserving (τ z) ν ν) ∧ ∀ z, ∀ᵐ ξ ∂ν, τ z ξ = T z ξ :=
  ⟨fun z => (hT z).mk (T z), fun z => ⟨(hT z).measurable_mk,
    (Measure.map_congr (hT z).ae_eq_mk).symm.trans (hmap z)⟩, fun z => (hT z).ae_eq_mk.symm⟩

/-- Measurable, everywhere-equivalence modifications of an almost surely covariant, null-measurable family of
equivalence relations and of the almost everywhere measurable measure-preserving maps along which it is
covariant. -/
theorem exists_measurable_modification (T : ℤ → X → X) (hT : ∀ z, AEMeasurable (T z) ν)
    (hmap : ∀ z, Measure.map (T z) ν = ν) (r : X → ℤ → ℤ → Prop)
    (hr : ∀ᵐ ξ ∂ν, Equivalence (r ξ))
    (hcov : ∀ z x y, ∀ᵐ ξ ∂ν, r (T z ξ) x y ↔ r ξ (x + z) (y + z))
    (hmeas : ∀ m n, NullMeasurableSet {ξ | r ξ m n} ν) :
    ∃ (r' : X → ℤ → ℤ → Prop) (τ : ℤ → X → X), (∀ ξ, Equivalence (r' ξ)) ∧
      (∀ m n, MeasurableSet {ξ | r' ξ m n}) ∧ (∀ᵐ ξ ∂ν, r' ξ = r ξ) ∧
      (∀ z, MeasurePreserving (τ z) ν ν) ∧
      ∀ z x y, ∀ᵐ ξ ∂ν, r' (τ z ξ) x y ↔ r' ξ (x + z) (y + z) := by
  obtain ⟨r', hr', hmeas', hae⟩ := exists_measurable_equivalence r hr hmeas
  obtain ⟨τ, hτ, hτT⟩ := exists_measurePreserving_modification T hT hmap
  refine ⟨r', τ, hr', hmeas', hae, hτ, fun z x y => ?_⟩
  filter_upwards [(hτ z).quasiMeasurePreserving.ae hae, hae, hτT z, hcov z x y] with ξ h1 h2 h3 h4
  rw [congrFun (congrFun h1 x) y, congrFun (congrFun h2 (x + z)) (y + z), h3]
  exact h4

/-- The class bounds for an almost surely covariant, null-measurable family of equivalence relations
along maps that are only almost everywhere measurable. -/
theorem class_bounds_of_ae [IsFiniteMeasure ν] (T : ℤ → X → X) (hT : ∀ z, AEMeasurable (T z) ν)
    (hmap : ∀ z, Measure.map (T z) ν = ν) (r : X → ℤ → ℤ → Prop)
    (hr : ∀ᵐ ξ ∂ν, Equivalence (r ξ))
    (hcov : ∀ z x y, ∀ᵐ ξ ∂ν, r (T z ξ) x y ↔ r ξ (x + z) (y + z))
    (hmeas : ∀ m n, NullMeasurableSet {ξ | r ξ m n} ν) :
    ∫⁻ ξ in {ξ | IsLeast {n : ℤ | r ξ 0 n} 0}, ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞) ∂ν ≤ ν univ ∧
      ∀ᵐ ξ ∂ν, ∀ m : ℤ, {n : ℤ | r ξ m n}.Infinite →
        ¬ BddBelow {n : ℤ | r ξ m n} ∧ ¬ BddAbove {n : ℤ | r ξ m n} := by
  obtain ⟨r', τ, hr', hmeas', hae, hτ, hcov'⟩ := exists_measurable_modification T hT hmap r hr hcov hmeas
  refine ⟨?_, ?_⟩
  · have h := PartE.classBounds_lintegral_card_least_le τ hτ r' hr' hcov' hmeas'
    have hS : {ξ | IsLeast {n : ℤ | r' ξ 0 n} 0} =ᵐ[ν] {ξ | IsLeast {n : ℤ | r ξ 0 n} 0} := by
      filter_upwards [hae] with ξ hξ
      have : {n : ℤ | r' ξ 0 n} = {n : ℤ | r ξ 0 n} := by rw [hξ]
      exact propext (by simp only [this])
    have hf : ∀ᵐ ξ ∂ν, ({n : ℤ | r' ξ 0 n}.encard : ℝ≥0∞) = ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞) := by
      filter_upwards [hae] with ξ hξ
      rw [hξ]
    calc ∫⁻ ξ in {ξ | IsLeast {n : ℤ | r ξ 0 n} 0}, ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞) ∂ν
        = ∫⁻ ξ in {ξ | IsLeast {n : ℤ | r' ξ 0 n} 0}, ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞) ∂ν :=
          (setLIntegral_congr hS).symm
      _ = ∫⁻ ξ in {ξ | IsLeast {n : ℤ | r' ξ 0 n} 0}, ({n : ℤ | r' ξ 0 n}.encard : ℝ≥0∞) ∂ν :=
          lintegral_congr_ae (ae_restrict_of_ae (hf.mono fun ξ h => h.symm))
      _ ≤ ν univ := h
  · have h1 := PartE.classBounds_ae_finite_of_bddBelow τ hτ r' hr' hcov' hmeas'
    have h2 := PartE.classBounds_ae_finite_of_bddAbove τ hτ r' hr' hcov' hmeas'
    filter_upwards [h1, h2, hae] with ξ hb ha hrr m hinf
    rw [← hrr] at hinf ⊢
    exact ⟨fun h => hinf (hb m h), fun h => hinf (ha m h)⟩

theorem aemeasurable_iterate {S : X → X} (hS : AEMeasurable S ν) (hmap : Measure.map S ν = ν) (n : ℕ) :
    AEMeasurable (S^[n]) ν ∧ Measure.map (S^[n]) ν = ν := by
  induction n with
  | zero => exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  | succ n ih =>
    have h1 : AEMeasurable (S^[n]) (Measure.map S ν) := by rw [hmap]; exact ih.1
    rw [Function.iterate_succ]
    refine ⟨h1.comp_aemeasurable hS, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable h1 hS, hmap]
    exact ih.2

theorem aemeasurable_zpowIter {S R : X → X} (hS : AEMeasurable S ν) (hSm : Measure.map S ν = ν)
    (hR : AEMeasurable R ν) (hRm : Measure.map R ν = ν) (z : ℤ) :
    AEMeasurable (fun ξ => if 0 ≤ z then S^[z.toNat] ξ else R^[(-z).toNat] ξ) ν ∧
      Measure.map (fun ξ => if 0 ≤ z then S^[z.toNat] ξ else R^[(-z).toNat] ξ) ν = ν := by
  by_cases hz : 0 ≤ z
  · simpa only [hz, ite_true] using aemeasurable_iterate hS hSm z.toNat
  · simpa only [hz, ite_false] using aemeasurable_iterate hR hRm (-z).toNat

/-- A measurable null set outside which an almost sure property holds. -/
theorem exists_measurable_null_of_ae {p : X → Prop} (h : ∀ᵐ ξ ∂ν, p ξ) :
    ∃ N : Set X, MeasurableSet N ∧ ν N = 0 ∧ ∀ ξ, ξ ∉ N → p ξ := by
  refine ⟨toMeasurable ν {ξ | ¬ p ξ}, measurableSet_toMeasurable _ _, ?_, fun ξ hξ => ?_⟩
  · rw [measure_toMeasurable]
    exact ae_iff.1 h
  · by_contra hp
    exact hξ (subset_toMeasurable ν _ hp)

/-- Covariance under the iterates of one step, from covariance under the step. -/
theorem ae_cov_iterate {S : X → X} (hS : MeasurePreserving S ν ν) {r : X → ℤ → ℤ → Prop}
    (h : ∀ x y : ℤ, ∀ᵐ ξ ∂ν, r (S ξ) x y ↔ r ξ (x + 1) (y + 1)) (j : ℕ) :
    ∀ᵐ ξ ∂ν, ∀ m n : ℤ, r (S^[j] ξ) m n ↔ r ξ (m + j) (n + j) := by
  induction j with
  | zero => exact Filter.Eventually.of_forall fun ξ m n => by simp
  | succ j ih =>
    have h2 : ∀ᵐ ξ ∂ν, ∀ m n : ℤ, r (S ξ) (m + j) (n + j) ↔ r ξ (m + j + 1) (n + j + 1) :=
      ae_all_iff.2 fun m => ae_all_iff.2 fun n => h (m + j) (n + j)
    filter_upwards [hS.quasiMeasurePreserving.ae ih, h2] with ξ h1 h3 m n
    rw [Function.iterate_succ_apply, h1, h3]
    push_cast
    rw [add_assoc m (j : ℤ) 1, add_assoc n (j : ℤ) 1]

end Generic

/-- The relation `m ∼_σ n` of the side rays at a state, in the existential form for the domain. -/
def markedClassRel (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) (m n : ℤ) : Prop :=
  ∃ h : markedSideDomain C J O D σ ξ,
    Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)

/-- Coalescence is unchanged by translating both paths. -/
theorem coalesce_sub_translate {g h : Ray} (c : Vertex) :
    Coalesce (fun j => g j - c) (fun j => h j - c) ↔ Coalesce g h := by
  unfold Coalesce
  simp only [sub_left_inj]

theorem markedPlus_isZeroOrProbability (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xb : Set (Config × Slope)) (D : MarkedVarData) (M : Measure (MarkedState D)) :
    IsZeroOrProbabilityMeasure (markedPlusMeasure P μ J O Ms Xb D M) := by
  unfold markedPlusMeasure
  infer_instance

theorem measurable_markedState_env (D : MarkedVarData) : Measurable (fun ξ : MarkedState D => ξ.ω) :=
  measurable_fst.comp (comap_measurable MarkedState.coord)

/-- The domains of `t^±` hold `P_+`-almost surely. -/
theorem ae_markedPlus_domain
    (hF801 : Stmt.F801) (hF802 : Stmt.F802) (hF806 : Stmt.F806)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (hXb : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M) :
    ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ σ : Bool, markedSideDomain C J O D σ ξ := by
  have h801 := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have h802 := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have h806 := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
    (Measure.absolutelyContinuous_of_le h802).trans (withDensity_absolutelyContinuous _ _)
  have h1 : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSigma P μ J O Ms Xb D :=
    ae_restrict_mem₀ h801
  have h2 : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M),
      ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω →
        markedSideDomain C J O D true ξ ∧ markedSideDomain C J O D false ξ := by
    have h2' : ∀ᵐ ω ∂(Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M)),
        ∀ ξ : MarkedState D, ξ.ω = ω → ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω →
          markedSideDomain C J O D true ξ ∧ markedSideDomain C J O D false ξ := hac.ae_le h806
    filter_upwards [ae_of_ae_map (measurable_markedState_env D).aemeasurable h2'] with ξ hξ hρ
    exact hξ ξ rfl hρ
  have h3 : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M),
      ∀ σ : Bool, markedSideDomain C J O D σ ξ := by
    filter_upwards [h1, h2] with ξ hξ hd σ
    cases σ
    · exact (hd hξ.2.1).2
    · exact (hd hξ.2.1).1
  exact cond_absolutelyContinuous.ae_le h3

/-- The inputs of the generic class bounds for `∼_σ` and `P_+`. -/
theorem markedClass_inputs
    (hF815 : Stmt.F815) (hF809 : Stmt.F809) (hF814 : Stmt.F814) (hF801 : Stmt.F801)
    (hF802 : Stmt.F802) (hF806 : Stmt.F806)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xb : Set (Config × Slope))
    (hXb : MeasurableSet Xb ∧ Xb ⊆ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R ∧
      Q₀ (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R \ Xb) = 0 ∧
      (∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω =
        jumpSetIntPlus P μ J O Ms (palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R) ω) ∧
      ∃ Ω' : Set Config, MeasurableSet Ω' ∧ P Ω' = 1 ∧
        (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
        IsJumpSubfamily P μ J O (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}))
    {D : MarkedVarData} (hD : IsMarkedVarParam P μ C J O Ms Xb D)
    {G : MarkedArrows} (hG : IsMarkedGraph P μ C J O Ms Xb D G)
    {M : Measure (MarkedState D)} (hM : IsMarkedCurrent P μ J O Ms Xb D M) :
    (∀ z : ℤ, AEMeasurable (markedIter D z) (markedPlusMeasure P μ J O Ms Xb D M)) ∧
      (∀ z : ℤ, Measure.map (markedIter D z) (markedPlusMeasure P μ J O Ms Xb D M) =
        markedPlusMeasure P μ J O Ms Xb D M) ∧
      (∀ σ : Bool, ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M),
        Equivalence (markedClassRel C J O D G σ ξ)) ∧
      (∀ σ : Bool, ∀ z x y : ℤ, ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M),
        markedClassRel C J O D G σ (markedIter D z ξ) x y ↔ markedClassRel C J O D G σ ξ (x + z) (y + z)) ∧
      (∀ σ : Bool, ∀ m n : ℤ,
        NullMeasurableSet {ξ | markedClassRel C J O D G σ ξ m n} (markedPlusMeasure P μ J O Ms Xb D M)) := by
  have h814 := hF814 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  obtain ⟨hSae, hBae, hSmap, hBmap⟩ := h814
  have hiter : ∀ z : ℤ, AEMeasurable (markedIter D z) (markedPlusMeasure P μ J O Ms Xb D M) ∧
      Measure.map (markedIter D z) (markedPlusMeasure P μ J O Ms Xb D M) =
        markedPlusMeasure P μ J O Ms Xb D M := fun z =>
    aemeasurable_zpowIter hSae hSmap hBae hBmap z
  have hdom := ae_markedPlus_domain hF801 hF802 hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR
    hQ₀ Xb hXb hD hM
  have h809 := hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h815 := (hF815 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).2
  refine ⟨fun z => (hiter z).1, fun z => (hiter z).2, fun σ => ?_, fun σ z x y => ?_, fun σ m n => ?_⟩
  · filter_upwards [hdom] with ξ hξ
    have hrel : markedClassRel C J O D G σ ξ = fun m n : ℤ =>
        Coalesce (markedSideRay C J O D G σ ξ m (hξ σ)) (markedSideRay C J O D G σ ξ n (hξ σ)) :=
      funext fun m => funext fun n => propext ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨hξ σ, hc⟩⟩
    rw [hrel]
    exact PartE.coalesce_equivalence.comap (fun m : ℤ => markedSideRay C J O D G σ ξ m (hξ σ))
  · have hz : ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ σ : Bool,
        markedSideDomain C J O D σ (markedIter D z ξ) :=
      ae_of_ae_map (hiter z).1 (by rw [(hiter z).2]; exact hdom)
    filter_upwards [cond_absolutelyContinuous.ae_le h809, hdom, hz] with ξ h1 h2 h3
    have h4 := ((h1 z).2.2.2 x).2.2.2 σ (h2 σ) (h3 σ)
    have h5 := ((h1 z).2.2.2 y).2.2.2 σ (h2 σ) (h3 σ)
    have e1 : markedSideRay C J O D G σ (markedIter D z ξ) x (h3 σ) =
        fun k => markedSideRay C J O D G σ ξ (x + z) (h2 σ) k - markedZ D ξ z := funext h4
    have e2 : markedSideRay C J O D G σ (markedIter D z ξ) y (h3 σ) =
        fun k => markedSideRay C J O D G σ ξ (y + z) (h2 σ) k - markedZ D ξ z := funext h5
    refine ⟨fun ⟨_, hc⟩ => ⟨h2 σ, ?_⟩, fun ⟨_, hc⟩ => ⟨h3 σ, ?_⟩⟩
    · rw [e1, e2] at hc
      exact (coalesce_sub_translate _).1 hc
    · rw [e1, e2]
      exact (coalesce_sub_translate _).2 hc
  · exact ((h815 σ m n).mono_ac cond_absolutelyContinuous)

end MarkedCoalescenceAux

theorem Route.F816 (hF815 : Stmt.F815) (hF809 : Stmt.F809) (hF814 : Stmt.F814) (hF801 : Stmt.F801)
    (hF802 : Stmt.F802) (hF806 : Stmt.F806) : Stmt.F816 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD
    G hG M hM σ
  obtain ⟨hae, hmap, hr, hcov, hmeas⟩ := MarkedCoalescenceAux.markedClass_inputs hF815 hF809 hF814 hF801
    hF802 hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have := MarkedCoalescenceAux.markedPlus_isZeroOrProbability P μ J O Ms Xb D M
  have h := (MarkedCoalescenceAux.class_bounds_of_ae (markedIter D) hae hmap
    (MarkedCoalescenceAux.markedClassRel C J O D G σ) (hr σ) (hcov σ) (hmeas σ)).1
  exact h.trans prob_le_one

theorem Route.F817 (hF815 : Stmt.F815) (hF809 : Stmt.F809) (hF814 : Stmt.F814) (hF801 : Stmt.F801)
    (hF802 : Stmt.F802) (hF806 : Stmt.F806) : Stmt.F817 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD
    G hG M hM
  obtain ⟨hae, hmap, hr, hcov, hmeas⟩ := MarkedCoalescenceAux.markedClass_inputs hF815 hF809 hF814 hF801
    hF802 hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have := MarkedCoalescenceAux.markedPlus_isZeroOrProbability P μ J O Ms Xb D M
  have h := fun σ : Bool => (MarkedCoalescenceAux.class_bounds_of_ae (markedIter D) hae hmap
    (MarkedCoalescenceAux.markedClassRel C J O D G σ) (hr σ) (hcov σ) (hmeas σ)).2
  filter_upwards [ae_all_iff.2 h] with ξ hξ σ m
  exact hξ σ m

end AhlbergHoffman.A2.PartF
