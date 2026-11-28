/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3.Transfer
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction2
public import AhlbergHoffman.A2.PartB.CornerFlux.Current

/-!
# The translated current forces a singleton direction set

`current_forces_singleton_translated` has as its current premise the conclusion of
`exists_finite_invariantCurrent` (the translated successor and predecessor, bijective on an
invariant full-measure set).  Birkhoff's theorem is applied to the
translated maps (made global by the identity off an orbit-good set), and the velocity is
transferred to the orbits of the crossing maps, whose displacement sequences are the same.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

open AhlbergHoffman.A2.PartB CrossingState Cur

open Classical in
theorem current_forces_singleton_translated
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → Vertex → Ray} {K : Set Plane}
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τ : Config → ℕ → ℝ}
    {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}
    (hSep : OrbitSeparation L B) (hab : b ≠ a)
    (hKconnected : IsConnected K)
    (hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω)
    (hcommon : ∀ᵐ ω ∂P, ∀ x g, Interior Ga Gb ω x g → dir g = K)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hcurrent : ∃ (M : Measure (CrossingState L B)) (X : Set (CrossingState L B)),
      IsFiniteMeasure M ∧ MeasurableSet X ∧ M Xᶜ = 0 ∧ (∀ ξ ∈ X, ξ.q = 0) ∧
      BijOn (translatedSuccessor L B) X X ∧ BijOn (translatedPredecessor L B) X X ∧
      (∀ ξ ∈ X, translatedPredecessor L B (translatedSuccessor L B ξ) = ξ ∧
        translatedSuccessor L B (translatedPredecessor L B ξ) = ξ) ∧
      MeasurePreserving (translatedSuccessor L B) M M ∧
      MeasurePreserving (translatedPredecessor L B) M M ∧
      Measure.map (fun ξ : CrossingState L B => (ξ.ω, (ξ.t, ξ.s))) M ≪ levelMeasure P L ∧
      Measure.map (crossingEnvironment L B) M ≪ P ∧
      ∫ ξ, crossingDisplacement L B ξ ∂M = !₂[-(b - a) !₂[0, 1], (b - a) !₂[1, 0]])
    (hphase : ∀ᵐ p ∂levelMeasure P L, p ∈ levelWindow L → PhaseAt B τ Ga Gb p.1 p.2.1 p.2.2) :
    ∃ u : Plane, ‖u‖ = 1 ∧ K = {u} ∧ (b - a) u = 0 := by
  obtain ⟨M, X, hMfin, hXm, hX0, hXq, hbS, hbR, hinv, hS, hR, hmarg, -, hint⟩ := hcurrent
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hproj : Measurable (fun ξ : CrossingState L B => (ξ.ω, ξ.t, ξ.s)) :=
    (CrossingState.coord_measurable (L := L) (B := B)).fst.prodMk
      ((CrossingState.coord_measurable (L := L) (B := B)).snd.fst.prodMk
        (CrossingState.coord_measurable (L := L) (B := B)).snd.snd.fst)
  -- the orbit-good set
  have hGae : ∀ᵐ ξ ∂M, GoodAt ξ := by
    have h1 : ∀ᵐ p ∂levelMeasure P L, ∀ z : Vertex, TransAt L B z p.1 p.2.1 :=
      ae_all_iff.2 fun z => ae_levelMeasure_transAt P hP hfam hpath z
    filter_upwards [ae_of_ae_map hproj.aemeasurable (hmarg.ae_le h1)] with ξ h z _ using h z
  have hGm := measurableSet_goodAt hd hL (L := L) (B := B)
  have hG0 : M {ζ : CrossingState L B | GoodAt ζ}ᶜ = 0 := ae_iff.1 hGae
  have hSm := measurable_translatedSuccessor hd hL
  have hRm := measurable_translatedPredecessor hd hL
  have hY0 := iterGood_compl_null hS hR hGm hG0
  have hYm := measurableSet_iterGood hSm hRm hGm
  set X' := X ∩ IterGood (translatedSuccessor L B) (translatedPredecessor L B)
    {ζ : CrossingState L B | GoodAt ζ} with hX'
  have hX'm : MeasurableSet X' := hXm.inter hYm
  have hX'0 : M X'ᶜ = 0 := by
    rw [hX', compl_inter]
    exact measure_union_null hX0 hY0
  have hSX' : MapsTo (translatedSuccessor L B) X' X' := fun ξ hξ =>
    ⟨hbS.mapsTo hξ.1, iterGood_succ (fun ξ hξ => (hinv ξ hξ).1) hξ.1 hξ.2⟩
  have hRX' : MapsTo (translatedPredecessor L B) X' X' := fun ξ hξ =>
    ⟨hbR.mapsTo hξ.1, by
      rw [← iterGood_swap]
      exact iterGood_succ (fun ξ hξ => (hinv ξ hξ).2) hξ.1 (by rw [iterGood_swap]; exact hξ.2)⟩
  -- the global maps
  have hSl : Function.LeftInverse (X'.piecewise (translatedPredecessor L B) id)
      (X'.piecewise (translatedSuccessor L B) id) := by
    intro ξ
    by_cases h : ξ ∈ X'
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ (hSX' h)]
      exact (hinv ξ h.1).1
    · have e : X'.piecewise (translatedSuccessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      have e' : X'.piecewise (translatedPredecessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      show X'.piecewise (translatedPredecessor L B) id (X'.piecewise (translatedSuccessor L B) id ξ) = ξ
      rw [e, e']
  have hSr : Function.RightInverse (X'.piecewise (translatedPredecessor L B) id)
      (X'.piecewise (translatedSuccessor L B) id) := by
    intro ξ
    by_cases h : ξ ∈ X'
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ (hRX' h)]
      exact (hinv ξ h.1).2
    · have e : X'.piecewise (translatedSuccessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      have e' : X'.piecewise (translatedPredecessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      show X'.piecewise (translatedSuccessor L B) id (X'.piecewise (translatedPredecessor L B) id ξ) = ξ
      rw [e', e]
  have hae : ∀ᵐ ξ ∂M, ξ ∈ X' := by rw [ae_iff]; exact hX'0
  have hS' : MeasurePreserving (X'.piecewise (translatedSuccessor L B) id) M M := by
    have hm : Measurable (X'.piecewise (translatedSuccessor L B) id) :=
      Measurable.piecewise hX'm hSm measurable_id
    refine ⟨hm, ?_⟩
    have : X'.piecewise (translatedSuccessor L B) id =ᵐ[M] translatedSuccessor L B := by
      filter_upwards [hae] with ξ h using piecewise_eq_of_mem _ _ _ h
    rw [Measure.map_congr this]; exact hS.map_eq
  have hR' : MeasurePreserving (X'.piecewise (translatedPredecessor L B) id) M M := by
    have hm : Measurable (X'.piecewise (translatedPredecessor L B) id) :=
      Measurable.piecewise hX'm hRm measurable_id
    refine ⟨hm, ?_⟩
    have : X'.piecewise (translatedPredecessor L B) id =ᵐ[M] translatedPredecessor L B := by
      filter_upwards [hae] with ξ h using piecewise_eq_of_mem _ _ _ h
    rw [Measure.map_congr this]; exact hR.map_eq
  -- the Birkhoff velocity
  have hbound : ∃ C, ∀ ξ : CrossingState L B, ‖crossingDisplacement L B ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (({toPlane (0, -1), toPlane (1, 0), toPlane (0, 1), toPlane (-1, 0)} :
      Set Plane).toFinite.image norm).bddAbove
    exact ⟨C, fun ξ => hC ⟨_, crossingDisplacement_mem ξ, rfl⟩⟩
  obtain ⟨V, hVm, hVi, hVae, hVint⟩ := exists_orbitVelocity M _ _ ⟨hSl, hSr⟩ hS' hR'
    (crossingDisplacement L B) measurable_crossingDisplacement hbound
  have hint' : ∫ ξ, crossingDisplacement L B ξ ∂M = rotSlope (b - a) := hint
  -- the good crossing states
  have hωae : ∀ᵐ p ∂levelMeasure P L,
      (∀ e : Edge, 0 < p.1 e) ∧ ∀ x g, Interior Ga Gb p.1 x g → dir g = K := by
    have h : ∀ᵐ ω ∂P, (∀ e : Edge, 0 < ω e) ∧ ∀ x g, Interior Ga Gb ω x g → dir g = K := by
      filter_upwards [hmetric, hcommon] with ω h1 h2 using ⟨h1.1, h2⟩
    exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hgood : ∀ᵐ ξ ∂M, (∀ e : Edge, 0 < ξ.ω e) ∧
      (∀ x g, Interior Ga Gb ξ.ω x g → dir g = K) ∧ PhaseAt B τ Ga Gb ξ.ω ξ.t ξ.s ∧
      OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B) (crossingDisplacement L B)
        V ξ := by
    have h1 := ae_of_ae_map hproj.aemeasurable (hmarg.ae_le (hωae.and hphase))
    filter_upwards [h1, hVae, hae] with ξ h h2 h3
    exact ⟨h.1.1, h.1.2, h.2 ξ.time_window,
      orbitVelocity_transfer inter_subset_left hXq hbS.mapsTo hbR.mapsTo hSX' hRX'
        (fun ζ hζ => hζ.2 0 |>.1) V h3 h2⟩
  -- a good state with nonzero velocity
  have hex : ∃ ξ : CrossingState L B, ((∀ e : Edge, 0 < ξ.ω e) ∧
      (∀ x g, Interior Ga Gb ξ.ω x g → dir g = K) ∧ PhaseAt B τ Ga Gb ξ.ω ξ.t ξ.s ∧
      OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B)
        (crossingDisplacement L B) V ξ) ∧ V ξ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hV0 : ∀ᵐ ξ ∂M, V ξ = 0 := by
      filter_upwards [hgood] with ξ hξ using hno ξ hξ
    have : ∫ ξ, V ξ ∂M = 0 := by
      rw [integral_congr_ae hV0]; simp
    rw [hVint, hint'] at this
    exact hab (sub_eq_zero.1 (rotSlope_eq_zero this))
  obtain ⟨ξ₀, ⟨hpos₀, hcom₀, hph₀, hV₀⟩, hne₀⟩ := hex
  have hK₀ := subset_pm_of_lattice hSep ξ₀ V hV₀ hne₀ hpos₀ hcom₀ hph₀
  have hθ₀ := norm_unit_smul hne₀
  have hsub := subsingleton_of_subset_pair hθ₀ hKconnected.isPreconnected hK₀
  obtain ⟨u₀, hu₀⟩ := hKconnected.nonempty
  have hKu : K = {u₀} := (hsub.eq_singleton_of_mem hu₀)
  have hunit : ‖u₀‖ = 1 := by
    rcases hK₀ hu₀ with h | h
    · rw [h]; exact hθ₀
    · rw [h, norm_neg]; exact hθ₀
  refine ⟨u₀, hunit, hKu, ?_⟩
  have hperp : ∀ᵐ ξ ∂M, inner ℝ (planeRot u₀) (V ξ) = 0 := by
    filter_upwards [hgood] with ξ ⟨hpos, hcom, hph, hV⟩
    by_cases hv : V ξ = 0
    · simp [hv]
    · have := subset_pm_of_lattice hSep ξ V hV hv hpos hcom hph
      rw [hKu] at this
      exact inner_planeRot_eq_zero hv (by simpa using this (mem_singleton u₀))
  have hI : ∫ ξ, inner ℝ (planeRot u₀) (V ξ) ∂M = 0 := by
    rw [integral_congr_ae hperp]; simp
  rw [integral_inner hVi, hVint, hint', inner_planeRot_rotSlope] at hI
  exact hI

end AhlbergHoffman.A2.PartB.CornerFlux
