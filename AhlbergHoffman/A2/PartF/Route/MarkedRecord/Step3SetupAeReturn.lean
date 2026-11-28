/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.AeInverse
public import AhlbergHoffman.A2.PartE.Route.ReturnIndexAe
public import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable

/-!
# First returns of maps that are only almost everywhere measurable (generic layer)

`PartE.Route.AeInverse` and `PartE.Route.ReturnIndexAe` treat measure preserving maps `T`, `R` of a finite measure
space that invert each other almost surely, for a measurable set `U`. In `PartF` the maps `S`, `S⁻¹` are only
`P_σ`-a.e. measurable and the cross-section `U` is only null-measurable. This file transfers the
first-return theory to that setting through Borel versions `T' = T` a.e., `R' = R` a.e. and a Borel `V = U` a.e.:
at every point of `orbitGood` (a set of full measure, mapped into itself by `T'` and `R'`) the iterates, return
times, first-return maps and two-sided return times of `(T, R, U)` and of `(T', R', V)` coincide.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory

namespace AhlbergHoffman.A2.PartF

namespace MarkedRecordAux

section AeReturn

variable {X : Type*} [MeasurableSpace X]

/-- The points whose `T'`- and `R'`-orbits lie in the almost sure inverse set and in `Z`. -/
def orbitGood (μ : Measure X) (T' R' : X → X) (Z : Set X) : Set X :=
  PartE.aeInvSet μ T' R' ∩ {x | ∀ n : ℕ, T'^[n] x ∈ Z ∧ R'^[n] x ∈ Z}

section Closure

variable {μ : Measure X} {T' R' : X → X} {Z : Set X}

theorem mapsTo_orbitGood_left : MapsTo T' (orbitGood μ T' R' Z) (orbitGood μ T' R' Z) := by
  intro x hx
  obtain ⟨hx, hz⟩ := hx
  refine ⟨PartE.mapsTo_aeInvSet_left hx, fun n => ⟨?_, ?_⟩⟩
  · rw [← Function.iterate_succ_apply]
    exact (hz (n + 1)).1
  · cases n with
    | zero => exact (hz 1).1
    | succ n =>
      rw [Function.iterate_succ_apply, (PartE.inv_of_mem_aeInvSet hx).1]
      exact (hz n).2

theorem mapsTo_orbitGood_right : MapsTo R' (orbitGood μ T' R' Z) (orbitGood μ T' R' Z) := by
  intro x hx
  obtain ⟨hx, hz⟩ := hx
  refine ⟨PartE.mapsTo_aeInvSet_right hx, fun n => ⟨?_, ?_⟩⟩
  · cases n with
    | zero => exact (hz 1).2
    | succ n =>
      rw [Function.iterate_succ_apply, (PartE.inv_of_mem_aeInvSet hx).2]
      exact (hz n).1
  · rw [← Function.iterate_succ_apply]
    exact (hz (n + 1)).2

theorem iterate_mem_orbitGood_left {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℕ) :
    T'^[n] x ∈ orbitGood μ T' R' Z :=
  (mapsTo_orbitGood_left.iterate n) hx

theorem iterate_mem_orbitGood_right {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℕ) :
    R'^[n] x ∈ orbitGood μ T' R' Z :=
  (mapsTo_orbitGood_right.iterate n) hx

theorem mem_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) : x ∈ Z :=
  (hx.2 0).1

theorem pairIter_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℤ) :
    PartE.pairIter T' R' n x ∈ orbitGood μ T' R' Z := by
  unfold PartE.pairIter
  split_ifs
  · exact iterate_mem_orbitGood_left hx _
  · exact iterate_mem_orbitGood_right hx _

theorem inducedMap_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (V : Set X) :
    PartE.inducedMap T' V x ∈ orbitGood μ T' R' Z :=
  iterate_mem_orbitGood_left hx _

theorem inducedBack_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (V : Set X) :
    PartE.inducedBack R' V x ∈ orbitGood μ T' R' Z :=
  iterate_mem_orbitGood_right hx _

end Closure

section Transfer

variable {μ : Measure X} {T R T' R' : X → X} {U V Z : Set X}
  (hZ : ∀ y ∈ Z, T y = T' y ∧ R y = R' y ∧ (y ∈ U ↔ y ∈ V))

include hZ

theorem iterate_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℕ) :
    T^[n] x = T'^[n] x ∧ R^[n] x = R'^[n] x := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih.1, ih.2, (hZ _ (hx.2 n).1).1, (hZ _ (hx.2 n).2).2.1]
    exact ⟨rfl, rfl⟩

theorem iterate_mem_iff_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℕ) :
    (T^[n] x ∈ U ↔ T'^[n] x ∈ V) ∧ (R^[n] x ∈ U ↔ R'^[n] x ∈ V) := by
  rw [(iterate_eq_of_mem_orbitGood hZ hx n).1, (iterate_eq_of_mem_orbitGood hZ hx n).2]
  exact ⟨(hZ _ (hx.2 n).1).2.2, (hZ _ (hx.2 n).2).2.2⟩

theorem pairIter_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℤ) :
    PartE.pairIter T R n x = PartE.pairIter T' R' n x := by
  unfold PartE.pairIter
  split_ifs
  · exact (iterate_eq_of_mem_orbitGood hZ hx _).1
  · exact (iterate_eq_of_mem_orbitGood hZ hx _).2

theorem returnTime_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) :
    PartE.returnTime T U x = PartE.returnTime T' V x := by
  unfold PartE.returnTime
  congr 1
  ext k
  simp only [mem_ofPred_eq]
  rw [(iterate_mem_iff_of_mem_orbitGood hZ hx k).1]

theorem backReturnTime_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) :
    PartE.backReturnTime R U x = PartE.backReturnTime R' V x := by
  unfold PartE.backReturnTime
  congr 1
  ext k
  simp only [mem_ofPred_eq]
  rw [(iterate_mem_iff_of_mem_orbitGood hZ hx k).2]

theorem inducedMap_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) :
    PartE.inducedMap T U x = PartE.inducedMap T' V x := by
  unfold PartE.inducedMap
  rw [returnTime_eq_of_mem_orbitGood hZ hx]
  exact (iterate_eq_of_mem_orbitGood hZ hx _).1

theorem inducedBack_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) :
    PartE.inducedBack R U x = PartE.inducedBack R' V x := by
  unfold PartE.inducedBack
  rw [backReturnTime_eq_of_mem_orbitGood hZ hx]
  exact (iterate_eq_of_mem_orbitGood hZ hx _).2

theorem iterate_inducedMap_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℕ) :
    (PartE.inducedMap T U)^[n] x = (PartE.inducedMap T' V)^[n] x ∧
      (PartE.inducedMap T' V)^[n] x ∈ orbitGood μ T' R' Z := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
      inducedMap_eq_of_mem_orbitGood hZ ih.2]
    exact ⟨rfl, inducedMap_mem_orbitGood ih.2 V⟩

theorem iterate_inducedBack_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) (n : ℕ) :
    (PartE.inducedBack R U)^[n] x = (PartE.inducedBack R' V)^[n] x ∧
      (PartE.inducedBack R' V)^[n] x ∈ orbitGood μ T' R' Z := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
      inducedBack_eq_of_mem_orbitGood hZ ih.2]
    exact ⟨rfl, inducedBack_mem_orbitGood ih.2 V⟩

theorem returnIndex_eq_of_mem_orbitGood {x : X} (hx : x ∈ orbitGood μ T' R' Z) :
    PartE.returnIndex T R U x = PartE.returnIndex T' R' V x := by
  funext m
  cases m with
  | ofNat m =>
    simp only [PartE.returnIndex]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := iterate_inducedMap_eq_of_mem_orbitGood hZ hx i
    rw [h.1, returnTime_eq_of_mem_orbitGood hZ h.2]
  | negSucc m =>
    simp only [PartE.returnIndex]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := iterate_inducedBack_eq_of_mem_orbitGood hZ hx (i + 1)
    rw [h.1, returnTime_eq_of_mem_orbitGood hZ h.2]

end Transfer

section Main

variable {μ : Measure X} {T R : X → X}

/-- Borel versions of almost everywhere measurable maps preserving the measure preserve it. -/
theorem measurePreserving_mk (hT : AEMeasurable T μ) (h : Measure.map T μ = μ) :
    MeasurePreserving (hT.mk T) μ μ :=
  ⟨hT.measurable_mk, (Measure.map_congr hT.ae_eq_mk).symm.trans h⟩

/-- Borel versions `T'`, `R'`, `V` of `T`, `R`, `U` (`T'` and `R'` measure preserving, almost surely inverse, `V`
measurable and almost surely equal to `U`) and a set `Z` on which they agree such that almost every point has its
whole orbit in `Z`. -/
theorem exists_borel_versions [IsFiniteMeasure μ] (hTm : AEMeasurable T μ) (hRm : AEMeasurable R μ)
    (hT : Measure.map T μ = μ) (hR : Measure.map R μ = μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x)
    {U : Set X} (hU : NullMeasurableSet U μ) :
    ∃ (T' R' : X → X) (V Z : Set X), MeasurePreserving T' μ μ ∧ MeasurePreserving R' μ μ ∧
      (∀ᵐ x ∂μ, R' (T' x) = x ∧ T' (R' x) = x) ∧ MeasurableSet V ∧ V =ᵐ[μ] U ∧
      (∀ y ∈ Z, T y = T' y ∧ R y = R' y ∧ (y ∈ U ↔ y ∈ V)) ∧
      (∀ᵐ x ∂μ, x ∈ orbitGood μ T' R' Z) := by
  classical
  have hT'mp : MeasurePreserving (hTm.mk T) μ μ := measurePreserving_mk hTm hT
  have hR'mp : MeasurePreserving (hRm.mk R) μ μ := measurePreserving_mk hRm hR
  obtain ⟨V, -, hVm, hVae⟩ := hU.exists_measurable_subset_ae_eq
  have hinv' : ∀ᵐ x ∂μ, hRm.mk R (hTm.mk T x) = x ∧ hTm.mk T (hRm.mk R x) = x := by
    have h1 : ∀ᵐ x ∂μ, hTm.mk T x = T x := hTm.ae_eq_mk.mono fun x h => h.symm
    have h2 : ∀ᵐ x ∂μ, hRm.mk R x = R x := hRm.ae_eq_mk.mono fun x h => h.symm
    have h3 : ∀ᵐ x ∂μ, hRm.mk R (T x) = R (T x) := ae_of_ae_map hTm (by rw [hT]; exact h2)
    have h4 : ∀ᵐ x ∂μ, hTm.mk T (R x) = T (R x) := ae_of_ae_map hRm (by rw [hR]; exact h1)
    filter_upwards [hinv, h1, h2, h3, h4] with x hx h1x h2x h3x h4x
    rw [h1x, h3x, h2x, h4x]
    exact hx
  set B₀ : Set X := {y | T y = hTm.mk T y ∧ R y = hRm.mk R y ∧ (y ∈ U ↔ y ∈ V)} with hB₀def
  have hB₀ : ∀ᵐ y ∂μ, y ∈ B₀ := by
    filter_upwards [hTm.ae_eq_mk, hRm.ae_eq_mk, hVae.mem_iff] with y h1 h2 h3
    exact ⟨h1, h2, h3.symm⟩
  have hGood : ∀ᵐ x ∂μ, x ∈ orbitGood μ (hTm.mk T) (hRm.mk R) B₀ := by
    have h1 : ∀ n : ℕ, ∀ᵐ x ∂μ, (hTm.mk T)^[n] x ∈ B₀ ∧ (hRm.mk R)^[n] x ∈ B₀ := fun n =>
      ((hT'mp.iterate n).quasiMeasurePreserving.ae hB₀).and
        ((hR'mp.iterate n).quasiMeasurePreserving.ae hB₀)
    filter_upwards [PartE.ae_mem_aeInvSet hT'mp hR'mp hinv', ae_all_iff.2 h1] with x hx hx1
    exact ⟨hx, hx1⟩
  exact ⟨hTm.mk T, hRm.mk R, V, B₀, hT'mp, hR'mp, hinv', hVm, hVae, fun y hy => hy, hGood⟩

/-- The first-return theory for maps that are only a.e. measurable and a null-measurable set: the first-return maps
are a.e. measurable for `μ(· | U)` and preserve it, and almost every point of `U` has the properties of `r_U`,
`S_U` and of the two-sided return times `n_m` (the textbook ones, with `pairIter` the `ℤ`-orbit). -/
theorem ae_firstReturn_spec [IsFiniteMeasure μ] (hTm : AEMeasurable T μ) (hRm : AEMeasurable R μ)
    (hT : Measure.map T μ = μ) (hR : Measure.map R μ = μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x)
    {U : Set X} (hU : NullMeasurableSet U μ) :
    (AEMeasurable (PartE.inducedMap T U) (μ[|U]) ∧ AEMeasurable (PartE.inducedBack R U) (μ[|U]) ∧
      Measure.map (PartE.inducedMap T U) (μ[|U]) = μ[|U] ∧
      Measure.map (PartE.inducedBack R U) (μ[|U]) = μ[|U]) ∧
    (∀ᵐ x ∂μ, x ∈ U →
      (1 ≤ PartE.returnTime T U x ∧ PartE.inducedMap T U x ∈ U ∧
        ∀ j : ℕ, 1 ≤ j → j < PartE.returnTime T U x → T^[j] x ∉ U) ∧
      PartE.inducedBack R U (PartE.inducedMap T U x) = x ∧
        PartE.inducedMap T U (PartE.inducedBack R U x) = x) ∧
    (∀ᵐ x ∂μ, x ∈ U →
      (∀ m : ℤ, PartE.pairIter T R (PartE.returnIndex T R U x m) x ∈ U) ∧
      StrictMono (PartE.returnIndex T R U x) ∧
      (∀ m : ℕ, (m : ℤ) ≤ PartE.returnIndex T R U x m ∧
        PartE.returnIndex T R U x (-(m : ℤ)) ≤ -(m : ℤ)) ∧
      (∀ n : ℤ, PartE.pairIter T R n x ∈ U ↔ ∃ m : ℤ, PartE.returnIndex T R U x m = n) ∧
      (∀ m : ℕ, (PartE.inducedMap T U)^[m] x = PartE.pairIter T R (PartE.returnIndex T R U x m) x) ∧
      (∀ m : ℕ, (PartE.inducedBack R U)^[m] x =
        PartE.pairIter T R (PartE.returnIndex T R U x (-(m : ℤ))) x) ∧
      ∀ i j : ℤ, PartE.returnIndex T R U x (i + j) =
        PartE.returnIndex T R U x i +
          PartE.returnIndex T R U (PartE.pairIter T R (PartE.returnIndex T R U x i) x) j) := by
  classical
  obtain ⟨T', R', V, B₀, hT'mp, hR'mp, hinv', hVm, hVae, hZ, hGood⟩ :=
    exists_borel_versions hTm hRm hT hR hinv hU
  have hcond : μ[|V] = μ[|U] := by
    simp only [ProbabilityTheory.cond, measure_congr hVae, Measure.restrict_congr_set hVae]
  have hac : μ[|U] ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
  obtain ⟨-, h2, h3, h4, h5, h6, -, -⟩ := PartE.inducedMap_spec_of_aeInv hT'mp hR'mp hinv' hVm
  have h7 := PartE.returnIndex_spec_of_aeInv hT'mp hR'mp hinv' hVm
  have hmapeq : PartE.inducedMap T U =ᵐ[μ] PartE.inducedMap T' V := by
    filter_upwards [hGood] with x hx
    exact inducedMap_eq_of_mem_orbitGood hZ hx
  have hbackeq : PartE.inducedBack R U =ᵐ[μ] PartE.inducedBack R' V := by
    filter_upwards [hGood] with x hx
    exact inducedBack_eq_of_mem_orbitGood hZ hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (h2.aemeasurable.congr (hac.ae_eq hmapeq).symm)
  · exact (h3.aemeasurable.congr (hac.ae_eq hbackeq).symm)
  · rw [Measure.map_congr (hac.ae_eq hmapeq), ← hcond]
    exact h4.map_eq
  · rw [Measure.map_congr (hac.ae_eq hbackeq), ← hcond]
    exact h5.map_eq
  · filter_upwards [hGood, h6] with x hx hxspec hxU
    have hxV : x ∈ V := (hZ x (mem_of_mem_orbitGood hx)).2.2.1 hxU
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hxspec hxV
    have e1 := returnTime_eq_of_mem_orbitGood hZ hx (U := U) (V := V)
    have e2 := inducedMap_eq_of_mem_orbitGood hZ hx (U := U) (V := V)
    have hy := inducedMap_mem_orbitGood hx V
    have e3 := inducedBack_eq_of_mem_orbitGood hZ hy (U := U) (V := V)
    have hz := inducedBack_mem_orbitGood hx V
    have e4 := inducedMap_eq_of_mem_orbitGood hZ hz (U := U) (V := V)
    have e5 := inducedBack_eq_of_mem_orbitGood hZ hx (U := U) (V := V)
    have hmemU : ∀ y ∈ orbitGood μ T' R' B₀, y ∈ V → y ∈ U := fun y hy hyV =>
      (hZ y (mem_of_mem_orbitGood hy)).2.2.2 hyV
    refine ⟨⟨?_, ?_, fun j hj1 hjlt hjU => ?_⟩, ?_, ?_⟩
    · rw [e1]; exact a1
    · rw [e2]; exact hmemU _ hy a2
    · have hj := (iterate_mem_iff_of_mem_orbitGood hZ hx j).1.1 hjU
      rw [e1] at hjlt
      exact a3 j hj1 hjlt hj
    · rw [e2, e3]; exact a4
    · rw [e5, e4]; exact a5
  · filter_upwards [hGood, h7] with x hx hxspec hxU
    have hxV : x ∈ V := (hZ x (mem_of_mem_orbitGood hx)).2.2.1 hxU
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hxspec hxV
    have hri := returnIndex_eq_of_mem_orbitGood hZ hx (U := U) (V := V)
    have hpi : ∀ n : ℤ, PartE.pairIter T R n x = PartE.pairIter T' R' n x :=
      pairIter_eq_of_mem_orbitGood hZ hx
    have hmem : ∀ n : ℤ, (PartE.pairIter T' R' n x ∈ U ↔ PartE.pairIter T' R' n x ∈ V) := fun n =>
      (hZ _ (mem_of_mem_orbitGood (pairIter_mem_orbitGood hx n))).2.2
    refine ⟨fun m => ?_, ?_, fun m => ?_, fun n => ?_, fun m => ?_, fun m => ?_, fun i j => ?_⟩
    · rw [hri, hpi, hmem]; exact b1 m
    · rw [hri]; exact b2
    · rw [hri]; exact b3 m
    · rw [hpi, hmem, hri]; exact b4 n
    · rw [(iterate_inducedMap_eq_of_mem_orbitGood hZ hx m).1, hri, hpi]; exact b5 m
    · rw [(iterate_inducedBack_eq_of_mem_orbitGood hZ hx m).1, hri, hpi]; exact b6 m
    · have hy := pairIter_mem_orbitGood hx (PartE.returnIndex T' R' V x i)
      have e1 : PartE.returnIndex T R U (PartE.pairIter T R (PartE.returnIndex T' R' V x i) x) j =
          PartE.returnIndex T' R' V (PartE.pairIter T' R' (PartE.returnIndex T' R' V x i) x) j := by
        rw [hpi]
        exact congrFun (returnIndex_eq_of_mem_orbitGood hZ hy) j
      rw [hri, e1]
      exact b7 i j

/-- For fixed `m`, `x ↦ n_m(x)` is a.e. measurable. -/
theorem aemeasurable_returnIndex [IsFiniteMeasure μ] (hTm : AEMeasurable T μ) (hRm : AEMeasurable R μ)
    (hT : Measure.map T μ = μ) (hR : Measure.map R μ = μ) (hinv : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x)
    {U : Set X} (hU : NullMeasurableSet U μ) (m : ℤ) :
    AEMeasurable (fun x => PartE.returnIndex T R U x m) μ := by
  obtain ⟨T', R', V, B₀, hT'mp, hR'mp, hinv', hVm, hVae, hZ, hGood⟩ :=
    exists_borel_versions hTm hRm hT hR hinv hU
  refine (PartE.stepCocMeas_measurable_returnIndex hT'mp.measurable hR'mp.measurable hVm m).aemeasurable.congr ?_
  filter_upwards [hGood] with x hx
  exact (congrFun (returnIndex_eq_of_mem_orbitGood hZ hx (U := U) (V := V)) m).symm

end Main

end AeReturn

end MarkedRecordAux

end AhlbergHoffman.A2.PartF
