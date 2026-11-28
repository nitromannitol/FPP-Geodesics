/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Inverse
public import AhlbergHoffman.Infra.Ergodic.Birkhoff
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/-!
# Induced Atkinson recurrence for a map inverted only almost everywhere

`ae_induced_atkinson_of_ae_inverse_route`: induced Atkinson recurrence for measure-preserving
maps `T`, `R` with `R ∘ T = id` and `T ∘ R = id` only `μ`-almost everywhere.

Proof. Let `N` be a measurable null set off which `R (T x) = x` and `T (R x) = x`, and let `G` be the set of points
whose forward `T`- and `R`-orbits avoid `N`. Then `G` is measurable, of full measure, mapped to itself by `T` and
`R`, and `T`, `R` are mutually inverse on `G`. The maps `T'`, `R'` equal to `T`, `R` on `G` and to the identity off
`G` are almost everywhere equal to `T`, `R`, hence measure preserving, and are mutually inverse everywhere. The
hypothesis `E[f | 𝓘_T] = 0` is transported to `T'` through Birkhoff's theorem (both Birkhoff averages are equal on
`G` and converge to the two conditional expectations), so that `induced_atkinson_of_inverse` applies to `T'`, `R'`,
and its conclusion holds for `T` on `G`.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

section AtkinsonAe

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T R : X → X}

/-- A measurable null set off which `T` and `R` are mutually inverse. -/
private theorem atkinsonAe_exists_nullSet (hRT : ∀ᵐ x ∂μ, R (T x) = x) (hTR : ∀ᵐ x ∂μ, T (R x) = x) :
    ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ ∀ x, x ∉ N → R (T x) = x ∧ T (R x) = x := by
  have h : ∀ᵐ x ∂μ, R (T x) = x ∧ T (R x) = x := hRT.and hTR
  refine ⟨toMeasurable μ {x | ¬ (R (T x) = x ∧ T (R x) = x)}, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]
    exact h
  · intro x hx
    by_contra hcon
    exact hx (subset_toMeasurable _ _ hcon)

/-- The points whose forward `T`- and `R`-orbits avoid `N`. -/
private def atkinsonAeGood (T R : X → X) (N : Set X) : Set X :=
  {x | ∀ n : ℕ, T^[n] x ∉ N ∧ R^[n] x ∉ N}

omit [MeasurableSpace X] in
private theorem atkinsonAeGood_swap (T R : X → X) (N : Set X) :
    atkinsonAeGood T R N = atkinsonAeGood R T N := by
  ext x
  simp only [atkinsonAeGood, mem_ofPred_eq]
  exact forall_congr' fun n => and_comm

private theorem atkinsonAeGood_measurableSet (hT : Measurable T) (hR : Measurable R) {N : Set X}
    (hN : MeasurableSet N) : MeasurableSet (atkinsonAeGood T R N) := by
  have : atkinsonAeGood T R N = ⋂ n : ℕ, (T^[n] ⁻¹' Nᶜ ∩ R^[n] ⁻¹' Nᶜ) := by
    ext x
    simp [atkinsonAeGood, forall_and]
  rw [this]
  exact MeasurableSet.iInter fun n =>
    ((hT.iterate n) hN.compl).inter ((hR.iterate n) hN.compl)

private theorem atkinsonAeGood_ae (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    {N : Set X} (hN : μ N = 0) : ∀ᵐ x ∂μ, x ∈ atkinsonAeGood T R N := by
  rw [ae_iff]
  have hsub : {x | ¬ x ∈ atkinsonAeGood T R N} ⊆
      ⋃ n : ℕ, (T^[n] ⁻¹' N ∪ R^[n] ⁻¹' N) := by
    intro x hx
    simp only [atkinsonAeGood, mem_ofPred_eq, not_forall, not_and_or, not_not] at hx
    obtain ⟨n, hn | hn⟩ := hx
    · exact mem_iUnion.2 ⟨n, Or.inl hn⟩
    · exact mem_iUnion.2 ⟨n, Or.inr hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  exact measure_union_null ((hT.iterate n).quasiMeasurePreserving.preimage_null hN)
    ((hR.iterate n).quasiMeasurePreserving.preimage_null hN)

omit [MeasurableSpace X] in
/-- `T` maps the good set into itself when `R` inverts it off `N`. -/
private theorem atkinsonAeGood_mapsTo {N : Set X} (hinv : ∀ x, x ∉ N → R (T x) = x) :
    MapsTo T (atkinsonAeGood T R N) (atkinsonAeGood T R N) := by
  intro x hx n
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_succ_apply]
    exact (hx (n + 1)).1
  · cases n with
    | zero => simpa using (hx 1).1
    | succ k =>
      rw [Function.iterate_succ_apply, hinv x (hx 0).1]
      exact (hx k).2

omit [MeasurableSpace X] in
/-- On the good set `R` inverts `T`. -/
private theorem atkinsonAeGood_leftInverse {N : Set X} (hinv : ∀ x, x ∉ N → R (T x) = x ∧ T (R x) = x)
    {x : X} (hx : x ∈ atkinsonAeGood T R N) : R (T x) = x ∧ T (R x) = x :=
  hinv x (hx 0).1

omit [MeasurableSpace X] in
private theorem atkinsonAeGood_mapsTo_symm {N : Set X}
    (hinv : ∀ x, x ∉ N → R (T x) = x ∧ T (R x) = x) :
    MapsTo R (atkinsonAeGood T R N) (atkinsonAeGood T R N) := by
  rw [atkinsonAeGood_swap T R N]
  exact atkinsonAeGood_mapsTo (fun x hx => (hinv x hx).2)

end AtkinsonAe

/-- Induced Atkinson recurrence for a measure-preserving map `T` that is inverted by a second
measure-preserving map `R` only almost everywhere. -/
theorem ae_induced_atkinson_of_ae_inverse_route {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) (hRT : ∀ᵐ x ∂μ, R (T x) = x) (hTR : ∀ᵐ x ∂μ, T (R x) = x)
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0)
    {U : Set X} (hU : MeasurableSet U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U ∧ |∑ j ∈ Finset.range n, f (T^[j] x)| < ε := by
  classical
  obtain ⟨N, hNm, hN0, hNinv⟩ := atkinsonAe_exists_nullSet hRT hTR
  set G : Set X := atkinsonAeGood T R N with hGdef
  have hGm : MeasurableSet G := atkinsonAeGood_measurableSet hT.measurable hR.measurable hNm
  have hGae : ∀ᵐ x ∂μ, x ∈ G := atkinsonAeGood_ae hT hR hN0
  have hGT : MapsTo T G G := atkinsonAeGood_mapsTo (fun x hx => (hNinv x hx).1)
  have hGR : MapsTo R G G := atkinsonAeGood_mapsTo_symm hNinv
  have hinvG : ∀ x ∈ G, R (T x) = x ∧ T (R x) = x := fun x hx => atkinsonAeGood_leftInverse hNinv hx
  -- the modified maps
  set T' : X → X := G.piecewise T id with hT'def
  set R' : X → X := G.piecewise R id with hR'def
  have hT'm : Measurable T' := Measurable.piecewise hGm hT.measurable measurable_id
  have hR'm : Measurable R' := Measurable.piecewise hGm hR.measurable measurable_id
  have hT'eq : T =ᵐ[μ] T' := by
    filter_upwards [hGae] with x hx
    exact (Set.piecewise_eq_of_mem G T id hx).symm
  have hR'eq : R =ᵐ[μ] R' := by
    filter_upwards [hGae] with x hx
    exact (Set.piecewise_eq_of_mem G R id hx).symm
  have hT' : MeasurePreserving T' μ μ := hT.congr hT'm hT'eq
  have hR' : MeasurePreserving R' μ μ := hR.congr hR'm hR'eq
  have hT'G : ∀ x ∈ G, T' x = T x := fun x hx => Set.piecewise_eq_of_mem G T id hx
  have hR'G : ∀ x ∈ G, R' x = R x := fun x hx => Set.piecewise_eq_of_mem G R id hx
  have hT'out : ∀ x, x ∉ G → T' x = x := fun x hx => Set.piecewise_eq_of_notMem G T id hx
  have hR'out : ∀ x, x ∉ G → R' x = x := fun x hx => Set.piecewise_eq_of_notMem G R id hx
  have hRT' : LeftInverse R' T' := by
    intro x
    by_cases hx : x ∈ G
    · rw [hT'G x hx, hR'G _ (hGT hx)]
      exact (hinvG x hx).1
    · rw [hT'out x hx, hR'out x hx]
  have hTR' : RightInverse R' T' := by
    intro x
    by_cases hx : x ∈ G
    · rw [hR'G x hx, hT'G _ (hGR hx)]
      exact (hinvG x hx).2
    · rw [hR'out x hx, hT'out x hx]
  -- the orbits agree on `G`
  have hiter : ∀ x ∈ G, ∀ n : ℕ, T'^[n] x = T^[n] x := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hT'G _ ((hGT.iterate n) hx)]
  have hsum : ∀ x ∈ G, ∀ n : ℕ,
      ∑ j ∈ Finset.range n, f (T'^[j] x) = ∑ j ∈ Finset.range n, f (T^[j] x) := fun x hx n =>
    Finset.sum_congr rfl fun j _ => by rw [hiter x hx j]
  -- transport of the zero conditional drift
  have hf0' : μ[f | MeasurableSpace.invariants T'] =ᵐ[μ] 0 := by
    filter_upwards [AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT hf,
      AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT' hf, hf0, hGae] with x h1 h2 h3 hxG
    have h1' : Tendsto (fun n : ℕ => birkhoffAverage ℝ T' f n x) atTop (𝓝 0) := by
      rw [h3] at h1
      refine h1.congr fun n => ?_
      simp only [birkhoffAverage, birkhoffSum]
      rw [hsum x hxG n]
    exact tendsto_nhds_unique h2 h1'
  filter_upwards [induced_atkinson_of_inverse hT' hR' hRT' hTR' hf hf0' hU hε, hGae] with x hx hxG hxU
  refine (hx hxU).mono fun n hn => ?_
  rw [hiter x hxG n, hsum x hxG n] at hn
  exact hn

end AhlbergHoffman.A2.PartE
