/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Return
public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Measure
public import AhlbergHoffman.A2.PartE.Route.Bridge

/-!
# First returns of two measure preserving maps that invert each other only almost surely

Generic layer for the last step of the proof that the corner end intervals are empty. `T` and `R` are
measure preserving maps of a finite measure space with `R (T x) = x` and `T (R x) = x` for `μ`-almost
every `x`; neither the diagonal of the space nor the set where the two identities hold need be measurable.
The first-return theory of `Infra/FirstReturn` is for a measurable equivalence; this file reduces to it.

* `aeInvSet μ T R`: the set of points all of whose forward `T`-iterates and `R`-iterates lie in a fixed
  measurable subset `Y ⊆ {R ∘ T = id = T ∘ R}` of full measure. It is measurable, of full measure (the iterates
  preserve `μ`), mapped into itself by `T` and by `R`, and `T`, `R` invert each other on it.
* `aeInvEquiv`: the measurable equivalence that is `T` on `aeInvSet` (with inverse `R`) and the identity off it;
  it preserves `μ` since it agrees with `T` almost everywhere.
* Transfer at points of `aeInvSet`: the iterates, return times, induced maps, two-sided return indices and
  recurrent parts of `(T, R)` are those of `(e, e.symm)`, `e = aeInvEquiv`.
* `recurrentPart_spec_of_aeInv`, `ae_mem_biRecurrentSet_aeInvEquiv`, `inducedMap_spec_of_aeInv`: the facts
  used by the induced Atkinson recurrence and by that step (recurrent part of full measure in a measurable set
  and visited infinitely often in both directions, induced maps measurable and measure preserving for `μ[|U]`,
  inverse to each other almost surely, Kac's bound and integrability of the return time).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace AhlbergHoffman.A2.PartE

variable {X : Type*} [MeasurableSpace X]

/-! ### The invariant set -/

/-- A measurable subset of `{x | R (T x) = x ∧ T (R x) = x}` of full measure (when that set has full measure):
the complement of a measurable hull of the complement. -/
noncomputable def aeInvCore (μ : Measure X) (T R : X → X) : Set X :=
  (toMeasurable μ {x | R (T x) = x ∧ T (R x) = x}ᶜ)ᶜ

/-- The points all of whose forward `T`-iterates and `R`-iterates lie in `aeInvCore μ T R`. -/
def aeInvSet (μ : Measure X) (T R : X → X) : Set X :=
  {x | ∀ n : ℕ, T^[n] x ∈ aeInvCore μ T R ∧ R^[n] x ∈ aeInvCore μ T R}

theorem measurableSet_aeInvCore (μ : Measure X) (T R : X → X) :
    MeasurableSet (aeInvCore μ T R) :=
  (measurableSet_toMeasurable _ _).compl

theorem aeInvCore_subset (μ : Measure X) (T R : X → X) :
    aeInvCore μ T R ⊆ {x | R (T x) = x ∧ T (R x) = x} := by
  intro x hx
  by_contra h
  exact hx (subset_toMeasurable μ _ h)

theorem ae_mem_aeInvCore {μ : Measure X} {T R : X → X}
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) : ∀ᵐ x ∂μ, x ∈ aeInvCore μ T R := by
  rw [ae_iff]
  have h0 : μ {x | R (T x) = x ∧ T (R x) = x}ᶜ = 0 := ae_iff.1 hinv
  have h1 : {x | ¬ x ∈ aeInvCore μ T R} = toMeasurable μ {x | R (T x) = x ∧ T (R x) = x}ᶜ := by
    ext x
    simp [aeInvCore]
  rw [h1, measure_toMeasurable]
  exact h0

theorem measurableSet_aeInvSet {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) : MeasurableSet (aeInvSet μ T R) := by
  have h : aeInvSet μ T R =
      ⋂ n : ℕ, (T^[n] ⁻¹' aeInvCore μ T R ∩ R^[n] ⁻¹' aeInvCore μ T R) := by
    ext x
    simp only [aeInvSet, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
  rw [h]
  exact MeasurableSet.iInter fun n =>
    ((hT.measurable.iterate n) (measurableSet_aeInvCore μ T R)).inter
      ((hR.measurable.iterate n) (measurableSet_aeInvCore μ T R))

theorem ae_mem_aeInvSet {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) :
    ∀ᵐ x ∂μ, x ∈ aeInvSet μ T R := by
  have hc := ae_mem_aeInvCore hinv
  have h : ∀ n : ℕ, ∀ᵐ x ∂μ, T^[n] x ∈ aeInvCore μ T R ∧ R^[n] x ∈ aeInvCore μ T R :=
    fun n => ((hT.iterate n).quasiMeasurePreserving.ae hc).and
      ((hR.iterate n).quasiMeasurePreserving.ae hc)
  exact ae_all_iff.2 h

theorem inv_of_mem_aeInvSet {μ : Measure X} {T R : X → X} {x : X} (hx : x ∈ aeInvSet μ T R) :
    R (T x) = x ∧ T (R x) = x :=
  aeInvCore_subset μ T R (hx 0).1

theorem mapsTo_aeInvSet_left {μ : Measure X} {T R : X → X} :
    MapsTo T (aeInvSet μ T R) (aeInvSet μ T R) := by
  intro x hx n
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_succ_apply]
    exact (hx (n + 1)).1
  · cases n with
    | zero => exact (hx 1).1
    | succ n =>
      rw [Function.iterate_succ_apply, (inv_of_mem_aeInvSet hx).1]
      exact (hx n).2

theorem mapsTo_aeInvSet_right {μ : Measure X} {T R : X → X} :
    MapsTo R (aeInvSet μ T R) (aeInvSet μ T R) := by
  intro x hx n
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => exact (hx 1).2
    | succ n =>
      rw [Function.iterate_succ_apply, (inv_of_mem_aeInvSet hx).2]
      exact (hx n).1
  · rw [← Function.iterate_succ_apply]
    exact (hx (n + 1)).2

theorem iterate_mem_aeInvSet_left {μ : Measure X} {T R : X → X} {x : X} (hx : x ∈ aeInvSet μ T R)
    (n : ℕ) : T^[n] x ∈ aeInvSet μ T R :=
  (mapsTo_aeInvSet_left.iterate n) hx

theorem iterate_mem_aeInvSet_right {μ : Measure X} {T R : X → X} {x : X} (hx : x ∈ aeInvSet μ T R)
    (n : ℕ) : R^[n] x ∈ aeInvSet μ T R :=
  (mapsTo_aeInvSet_right.iterate n) hx

/-! ### The measurable equivalence -/

open Classical in
/-- The measurable equivalence `T` on `aeInvSet μ T R` (inverse `R`) and the identity off it. -/
noncomputable def aeInvEquiv {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) : X ≃ᵐ X where
  toFun := (aeInvSet μ T R).piecewise T id
  invFun := (aeInvSet μ T R).piecewise R id
  left_inv x := by
    by_cases hx : x ∈ aeInvSet μ T R
    · rw [Set.piecewise_eq_of_mem _ _ _ hx,
        Set.piecewise_eq_of_mem _ _ _ (mapsTo_aeInvSet_left hx)]
      exact (inv_of_mem_aeInvSet hx).1
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, id, Set.piecewise_eq_of_notMem _ _ _ hx, id]
  right_inv x := by
    by_cases hx : x ∈ aeInvSet μ T R
    · rw [Set.piecewise_eq_of_mem _ _ _ hx,
        Set.piecewise_eq_of_mem _ _ _ (mapsTo_aeInvSet_right hx)]
      exact (inv_of_mem_aeInvSet hx).2
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, id, Set.piecewise_eq_of_notMem _ _ _ hx, id]
  measurable_toFun :=
    Measurable.piecewise (measurableSet_aeInvSet hT hR) hT.measurable measurable_id
  measurable_invFun :=
    Measurable.piecewise (measurableSet_aeInvSet hT hR) hR.measurable measurable_id

theorem aeInvEquiv_apply_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) :
    aeInvEquiv hT hR x = T x := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem aeInvEquiv_symm_apply_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) :
    (aeInvEquiv hT hR).symm x = R x := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem measurePreserving_aeInvEquiv {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) :
    MeasurePreserving (aeInvEquiv hT hR) μ μ := by
  refine hT.congr (aeInvEquiv hT hR).measurable ?_
  filter_upwards [ae_mem_aeInvSet hT hR hinv] with x hx
  exact (aeInvEquiv_apply_of_mem hT hR hx).symm

/-! ### Transfer to the equivalence -/

theorem iterate_aeInvEquiv_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (n : ℕ) :
    (aeInvEquiv hT hR)^[n] x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      aeInvEquiv_apply_of_mem hT hR (iterate_mem_aeInvSet_left hx n)]

theorem iterate_aeInvEquiv_symm_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (n : ℕ) :
    (aeInvEquiv hT hR).symm^[n] x = R^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      aeInvEquiv_symm_apply_of_mem hT hR (iterate_mem_aeInvSet_right hx n)]

omit [MeasurableSpace X] in
private theorem aeInv_firstReturnTime_le {T T' : X → X} {U : Set X} {x : X}
    (h : ∀ n, T^[n] x = T'^[n] x) : firstReturnTime T' U x ≤ firstReturnTime T U x := by
  rcases Nat.eq_zero_or_pos (firstReturnTime T U x) with h0 | hpos
  · rw [h0]
    by_contra hlt
    have hp : 0 < firstReturnTime T' U x := Nat.pos_of_ne_zero fun h' => hlt (by omega)
    obtain ⟨n, hn, hnU⟩ := firstReturnTime_pos_iff.1 hp
    have h2 : 0 < firstReturnTime T U x := firstReturnTime_pos_iff.2 ⟨n, hn, by rwa [h]⟩
    omega
  · have hex : ∃ n, 0 < n ∧ T^[n] x ∈ U := firstReturnTime_pos_iff.1 hpos
    have hm : T^[firstReturnTime T U x] x ∈ U := firstReturnMap_mem hex
    exact firstReturnTime_le hpos (by rwa [← h])

omit [MeasurableSpace X] in
private theorem aeInv_firstReturnTime_congr {T T' : X → X} {U : Set X} {x : X}
    (h : ∀ n, T^[n] x = T'^[n] x) : firstReturnTime T U x = firstReturnTime T' U x :=
  le_antisymm (aeInv_firstReturnTime_le fun n => (h n).symm) (aeInv_firstReturnTime_le h)

omit [MeasurableSpace X] in
private theorem aeInv_firstReturnMap_congr {T T' : X → X} {U : Set X} {x : X}
    (h : ∀ n, T^[n] x = T'^[n] x) : firstReturnMap T U x = firstReturnMap T' U x := by
  unfold firstReturnMap
  rw [aeInv_firstReturnTime_congr h]
  exact h _

theorem returnTime_aeInvEquiv_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (U : Set X) :
    returnTime T U x = firstReturnTime (aeInvEquiv hT hR) U x := by
  rw [returnTime_eq_firstReturnTime]
  exact aeInv_firstReturnTime_congr fun n => (iterate_aeInvEquiv_of_mem hT hR hx n).symm

theorem inducedMap_aeInvEquiv_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (U : Set X) :
    inducedMap T U x = firstReturnMap (aeInvEquiv hT hR) U x := by
  rw [inducedMap_eq_firstReturnMap]
  exact aeInv_firstReturnMap_congr fun n => (iterate_aeInvEquiv_of_mem hT hR hx n).symm

theorem inducedBack_aeInvEquiv_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (U : Set X) :
    inducedBack R U x = firstReturnMap (aeInvEquiv hT hR).symm U x := by
  rw [inducedBack_eq_firstReturnMap]
  exact aeInv_firstReturnMap_congr fun n => (iterate_aeInvEquiv_symm_of_mem hT hR hx n).symm

omit [MeasurableSpace X] in
/-- Iterates of two maps that agree on an invariant set agree on it, and stay in it. -/
private theorem aeInv_iterate_eq_of_mapsTo {f g : X → X} {A : Set X} (hf : MapsTo f A A)
    (h : ∀ y ∈ A, f y = g y) {x : X} (hx : x ∈ A) (n : ℕ) : f^[n] x = g^[n] x ∧ f^[n] x ∈ A := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
    exact ⟨h _ ih.2, hf ih.2⟩

private theorem aeInv_mapsTo_inducedMap {μ : Measure X} {T R : X → X} (U : Set X) :
    MapsTo (inducedMap T U) (aeInvSet μ T R) (aeInvSet μ T R) := fun _ hy =>
  iterate_mem_aeInvSet_left hy _

private theorem aeInv_mapsTo_inducedBack {μ : Measure X} {T R : X → X} (U : Set X) :
    MapsTo (inducedBack R U) (aeInvSet μ T R) (aeInvSet μ T R) := fun _ hy =>
  iterate_mem_aeInvSet_right hy _

theorem returnIndex_aeInvEquiv_of_mem {μ : Measure X} {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) {x : X} (hx : x ∈ aeInvSet μ T R) (U : Set X) :
    returnIndex T R U x =
      returnIndex (aeInvEquiv hT hR) (aeInvEquiv hT hR).symm U x := by
  have hF : ∀ y ∈ aeInvSet μ T R, inducedMap T U y = inducedMap (aeInvEquiv hT hR) U y := by
    intro y hy
    rw [inducedMap_eq_firstReturnMap (aeInvEquiv hT hR) U]
    exact inducedMap_aeInvEquiv_of_mem hT hR hy U
  have hB : ∀ y ∈ aeInvSet μ T R,
      inducedBack R U y = inducedBack (aeInvEquiv hT hR).symm U y := by
    intro y hy
    rw [inducedBack_eq_firstReturnMap (aeInvEquiv hT hR).symm U]
    exact inducedBack_aeInvEquiv_of_mem hT hR hy U
  have hrt : ∀ y ∈ aeInvSet μ T R, returnTime T U y = returnTime (aeInvEquiv hT hR) U y := by
    intro y hy
    rw [returnTime_eq_firstReturnTime (aeInvEquiv hT hR) U]
    exact returnTime_aeInvEquiv_of_mem hT hR hy U
  funext m
  cases m with
  | ofNat m =>
    simp only [returnIndex]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := aeInv_iterate_eq_of_mapsTo (aeInv_mapsTo_inducedMap U) hF hx i
    rw [this.1, hrt _ (by rw [← this.1]; exact this.2)]
  | negSucc m =>
    simp only [returnIndex]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := aeInv_iterate_eq_of_mapsTo (aeInv_mapsTo_inducedBack U) hB hx (i + 1)
    rw [this.1, hrt _ (by rw [← this.1]; exact this.2)]

theorem mem_recurrentPart_iff_aeInvEquiv {μ : Measure X} {T R : X → X}
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ) {x : X}
    (hx : x ∈ aeInvSet μ T R) (A : Set X) :
    x ∈ recurrentPart T R A ↔ x ∈ biRecurrentSet (aeInvEquiv hT hR) A := by
  simp only [recurrentPart, biRecurrentSet, mem_ofPred_eq, iterate_aeInvEquiv_of_mem hT hR hx,
    iterate_aeInvEquiv_symm_of_mem hT hR hx]

/-! ### The recurrent part -/

private theorem aeInv_measurableSet_setOf_frequently {S : ℕ → Set X}
    (hS : ∀ n, MeasurableSet (S n)) : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ S n} := by
  have : {x | ∃ᶠ n in atTop, x ∈ S n} = ⋂ N, ⋃ n, ⋃ (_ : N ≤ n), S n := by
    ext x
    simp [Filter.frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hS n

private theorem aeInv_measurableSet_recurrentPart {T R : X → X} (hT : Measurable T)
    (hR : Measurable R) {A : Set X} (hA : MeasurableSet A) : MeasurableSet (recurrentPart T R A) := by
  have h1 : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ T^[n] ⁻¹' A} :=
    aeInv_measurableSet_setOf_frequently fun n => (hT.iterate n) hA
  have h2 : MeasurableSet {x | ∃ᶠ n in atTop, x ∈ R^[n] ⁻¹' A} :=
    aeInv_measurableSet_setOf_frequently fun n => (hR.iterate n) hA
  exact hA.inter (h1.inter h2)

/-- A point of the recurrent part of `A` of a measurable equivalence visits it along `T` at an infinite set
of times that are themselves visits to the recurrent part: the returns `T^[n_k] x` lie in it. -/
private theorem aeInv_frequently_iterate_mem_biRecurrentSet (e : X ≃ᵐ X) {A : Set X}
    (hA : MeasurableSet A) {x : X} (hx : x ∈ biRecurrentSet e A) :
    ∃ᶠ n in atTop, e^[n] x ∈ biRecurrentSet e A := by
  have hmono := strictMono_returnTimeSum hx
  refine Filter.Tendsto.frequently (f := fun k => returnTimeSum e A k x)
    hmono.tendsto_atTop (Filter.Eventually.frequently (Filter.Eventually.of_forall fun k => ?_))
  rw [← iterate_inducedEquiv e hA hx k]
  exact (MapsTo.iterate (mapsTo_inducedEquiv e hA) k) hx

theorem recurrentPart_spec_of_aeInv {μ : Measure X} [IsFiniteMeasure μ] {T R : X → X}
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (recurrentPart T R A) ∧ recurrentPart T R A ⊆ A ∧
      μ (A \ recurrentPart T R A) = 0 ∧
      ∀ᵐ x ∂μ, x ∈ recurrentPart T R A →
        (∃ᶠ n in atTop, T^[n] x ∈ recurrentPart T R A) ∧
          ∃ᶠ n in atTop, R^[n] x ∈ recurrentPart T R A := by
  have hae := ae_mem_aeInvSet hT hR hinv
  have hnull := measure_diff_biRecurrentSet (measurePreserving_aeInvEquiv hT hR hinv) hA
  refine ⟨aeInv_measurableSet_recurrentPart hT.measurable hR.measurable hA,
    recurrentPart_subset A, ?_, ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx2 hx3
    exact hx2 ⟨hx3.1, fun h => hx3.2 ((mem_recurrentPart_iff_aeInvEquiv hT hR hx A).2 h)⟩
  · filter_upwards [hae] with x hx hxr
    have hxb : x ∈ biRecurrentSet (aeInvEquiv hT hR) A :=
      (mem_recurrentPart_iff_aeInvEquiv hT hR hx A).1 hxr
    have hxb' : x ∈ biRecurrentSet (aeInvEquiv hT hR).symm A := by
      rw [biRecurrentSet_symm]; exact hxb
    refine ⟨(aeInv_frequently_iterate_mem_biRecurrentSet _ hA hxb).mono fun n hn => ?_,
      (aeInv_frequently_iterate_mem_biRecurrentSet _ hA hxb').mono fun n hn => ?_⟩
    · rw [iterate_aeInvEquiv_of_mem hT hR hx n] at hn
      exact (mem_recurrentPart_iff_aeInvEquiv hT hR (iterate_mem_aeInvSet_left hx n) A).2 hn
    · rw [iterate_aeInvEquiv_symm_of_mem hT hR hx n, biRecurrentSet_symm] at hn
      exact (mem_recurrentPart_iff_aeInvEquiv hT hR (iterate_mem_aeInvSet_right hx n) A).2 hn

theorem ae_mem_biRecurrentSet_aeInvEquiv {μ : Measure X} [IsFiniteMeasure μ] {T R : X → X}
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) {U : Set X} (hU : MeasurableSet U) :
    ∀ᵐ x ∂μ, x ∈ U → x ∈ biRecurrentSet (aeInvEquiv hT hR) U := by
  have hnull := measure_diff_biRecurrentSet (measurePreserving_aeInvEquiv hT hR hinv) hU
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxU
  by_contra h
  exact hx ⟨hxU, h⟩

/-! ### The induced maps -/

private theorem aeInv_measurePreserving_cond {μ : Measure X} {U : Set X} {f g : X → X}
    (hg : MeasurePreserving g (μ.restrict U) (μ.restrict U)) (hf : Measurable f)
    (h : f =ᵐ[μ.restrict U] g) : MeasurePreserving f (μ[|U]) (μ[|U]) :=
  (hg.congr hf h.symm).smul_measure (μ U)⁻¹

private theorem aeInv_integrable_cond {μ : Measure X} {U : Set X} {f : X → ℝ}
    (hf : Integrable f (μ.restrict U)) : Integrable f (μ[|U]) := by
  by_cases h0 : μ U = 0
  · have : μ[|U] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 h0, smul_zero]
    rw [this]
    exact integrable_zero_measure
  · exact hf.smul_measure (by simpa using h0)

theorem inducedMap_spec_of_aeInv {μ : Measure X} [IsFiniteMeasure μ] {T R : X → X}
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x) {U : Set X} (hU : MeasurableSet U) :
    Measurable (returnTime T U) ∧ Measurable (inducedMap T U) ∧ Measurable (inducedBack R U) ∧
      MeasurePreserving (inducedMap T U) (μ[|U]) (μ[|U]) ∧
      MeasurePreserving (inducedBack R U) (μ[|U]) (μ[|U]) ∧
      (∀ᵐ x ∂μ, x ∈ U →
        (1 ≤ returnTime T U x ∧ inducedMap T U x ∈ U ∧
          ∀ j : ℕ, 1 ≤ j → j < returnTime T U x → T^[j] x ∉ U) ∧
        inducedBack R U (inducedMap T U x) = x ∧ inducedMap T U (inducedBack R U x) = x) ∧
      ∫⁻ x in U, (returnTime T U x : ℝ≥0∞) ∂μ ≤ μ univ ∧
      Integrable (fun x => (returnTime T U x : ℝ)) (μ[|U]) := by
  have hTe := measurePreserving_aeInvEquiv hT hR hinv
  have hae := ae_mem_aeInvSet hT hR hinv
  have hUb := ae_mem_biRecurrentSet_aeInvEquiv hT hR hinv hU
  have hrt : returnTime T U = firstReturnTime T U := funext (returnTime_eq_firstReturnTime T U)
  have hind : inducedMap T U = firstReturnMap T U := funext (inducedMap_eq_firstReturnMap T U)
  have hbk : inducedBack R U = firstReturnMap R U := funext (inducedBack_eq_firstReturnMap R U)
  have hrtU : ∀ᵐ x ∂(μ.restrict U), returnTime T U x = firstReturnTime (aeInvEquiv hT hR) U x := by
    filter_upwards [ae_restrict_of_ae hae] with x hx
    exact returnTime_aeInvEquiv_of_mem hT hR hx U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrt]
    exact measurable_firstReturnTime hT.measurable hU
  · rw [hind]
    exact measurable_firstReturnMap hT.measurable hU
  · rw [hbk]
    exact measurable_firstReturnMap hR.measurable hU
  · refine aeInv_measurePreserving_cond (measurePreserving_inducedEquiv hTe hU)
      (by rw [hind]; exact measurable_firstReturnMap hT.measurable hU) ?_
    refine (ae_restrict_iff' hU).2 ?_
    filter_upwards [hae, hUb] with x hx hxb hxU
    rw [inducedMap_aeInvEquiv_of_mem hT hR hx U,
      inducedEquiv_apply_of_mem (aeInvEquiv hT hR) hU (hxb hxU)]
  · refine aeInv_measurePreserving_cond
      (measurePreserving_inducedEquiv (MeasurePreserving.symm _ hTe) hU)
      (by rw [hbk]; exact measurable_firstReturnMap hR.measurable hU) ?_
    refine (ae_restrict_iff' hU).2 ?_
    filter_upwards [hae, hUb] with x hx hxb hxU
    have hxb' : x ∈ biRecurrentSet (aeInvEquiv hT hR).symm U := by
      rw [biRecurrentSet_symm]; exact hxb hxU
    rw [inducedBack_aeInvEquiv_of_mem hT hR hx U,
      inducedEquiv_apply_of_mem (aeInvEquiv hT hR).symm hU hxb']
  · filter_upwards [hae, hUb] with x hx hxb hxU
    have hxb1 := hxb hxU
    have hpos : 0 < firstReturnTime (aeInvEquiv hT hR) U x :=
      firstReturnTime_pos_of_mem_biRecurrentSet hxb1
    have hex : ∃ n, 0 < n ∧ (aeInvEquiv hT hR)^[n] x ∈ U := firstReturnTime_pos_iff.1 hpos
    have hxb' : x ∈ biRecurrentSet (aeInvEquiv hT hR).symm U := by
      rw [biRecurrentSet_symm]; exact hxb1
    have hmap : inducedMap T U x = firstReturnMap (aeInvEquiv hT hR) U x :=
      inducedMap_aeInvEquiv_of_mem hT hR hx U
    have hrx : returnTime T U x = firstReturnTime (aeInvEquiv hT hR) U x :=
      returnTime_aeInvEquiv_of_mem hT hR hx U
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hrx]; exact hpos
    · rw [hmap]; exact firstReturnMap_mem hex
    · intro j hj hjr
      rw [hrx] at hjr
      have := iterate_notMem_of_lt_firstReturnTime (T := aeInvEquiv hT hR) (U := U) hj hjr
      rwa [iterate_aeInvEquiv_of_mem hT hR hx j] at this
    · have hy : inducedMap T U x ∈ aeInvSet μ T R := aeInv_mapsTo_inducedMap U hx
      rw [inducedBack_aeInvEquiv_of_mem hT hR hy U, hmap]
      exact firstReturnMap_symm_firstReturnMap hxb1
    · have hy : inducedBack R U x ∈ aeInvSet μ T R := aeInv_mapsTo_inducedBack U hx
      rw [inducedMap_aeInvEquiv_of_mem hT hR hy U,
        inducedBack_aeInvEquiv_of_mem hT hR hx U]
      exact firstReturnMap_symm_firstReturnMap (T := (aeInvEquiv hT hR).symm) hxb'
  · calc ∫⁻ x in U, (returnTime T U x : ℝ≥0∞) ∂μ
        = ∫⁻ x in U, (firstReturnTime (aeInvEquiv hT hR) U x : ℝ≥0∞) ∂μ :=
          lintegral_congr_ae (hrtU.mono fun x hx => congrArg (fun n : ℕ => (n : ℝ≥0∞)) hx)
      _ ≤ μ univ := lintegral_firstReturnTime_le hTe hU
  · refine aeInv_integrable_cond ?_
    refine (integrable_firstReturnTime hTe hU).congr ?_
    filter_upwards [hrtU] with x hx
    exact congrArg (fun n : ℕ => (n : ℝ)) hx.symm

end AhlbergHoffman.A2.PartE
