/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux

/-!
# Helpers for the expected edge–label multiplicity: null-measurability of the bin event

The bin event is the intersection of a Borel event with the projection of a Borel set of
`Config × paths` (the bigeodesics through `e` with label in the bin).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- Bigeodesics through `e` with label in the bin. -/
def binPathSet (J : Chart μ D₀) (e : Edge) (α β : Plane →L[ℝ] ℝ) : Set (Config × (ℤ → ℤ × ℤ)) :=
  edgePathSet J e ∩ {x | J.r α < J.r (labelOf x.1 (upperArm x.2)) ∧
    J.r (labelOf x.1 (upperArm x.2)) < J.r β}

theorem measurableSet_binPathSet (J : Chart μ D₀) (e : Edge) (α β : Plane →L[ℝ] ℝ) :
    MeasurableSet (binPathSet J e α β) := by
  have ap : Measurable fun x : Config × (ℤ → ℤ × ℤ) => (x.1, upperArm x.2) :=
    measurable_fst.prodMk (measurable_upperArm.comp measurable_snd)
  have lp : Measurable fun x : Config × (ℤ → ℤ × ℤ) => labelOf x.1 (upperArm x.2) :=
    Measurable.comp (g := fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2)
      (f := fun x : Config × (ℤ → ℤ × ℤ) => (x.1, upperArm x.2)) measurable_labelOf ap
  have hr : Measurable fun ρ : Plane →L[ℝ] ℝ => J.r ρ :=
    (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous.measurable
  have h1 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | J.r α < J.r (labelOf x.1 (upperArm x.2))} :=
    measurableSet_lt measurable_const (hr.comp lp)
  have h2 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | J.r (labelOf x.1 (upperArm x.2)) < J.r β} :=
    measurableSet_lt (hr.comp lp) measurable_const
  unfold binPathSet
  simp only [ofPred_and]
  exact (measurableSet_edgePathSet J e).inter (h1.inter h2)

theorem exists_bin_iff (J : Chart μ D₀) (e : Edge) (α β : Plane →L[ℝ] ℝ) (ω : Config) :
    (∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧ Traverses g e ∧
      ∃ ρ ∈ J.openBin α β, BusemannLinearTo ω (upperArm g) ρ) ↔
    ω ∈ Prod.fst '' binPathSet J e α β := by
  constructor
  · rintro ⟨g, h1, h2, h3, ρ, ⟨hρ, hl, hr⟩, h4⟩
    have hray := isRay_upperArm h2
    obtain ⟨he, hb⟩ := (busemannLinearTo_iff_labelOf hray).1 h4
    subst he
    exact ⟨(ω, g), ⟨⟨h1, h2, h3, hρ, hray, hb⟩, hl, hr⟩, rfl⟩
  · rintro ⟨⟨ω', g⟩, ⟨⟨h1, h2, h3, h4, hr, hb⟩, hl, hu⟩, hω⟩
    change ω' = ω at hω
    subst hω
    exact ⟨g, h1, h2, h3, labelOf ω' (upperArm g), ⟨h4, hl, hu⟩, hb⟩

theorem nullMeasurableSet_binEvent {P : Measure Config} [SFinite P] {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (b₀ : ℝ≥0) (H : ℝ) (e : Edge)
    (α β : Plane →L[ℝ] ℝ) : NullMeasurableSet (binEvent S J b₀ H e α β) P := by
  have hC : MeasurableSet {ω | ω ∈ S.Ω₀ ∧ (∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ∧ b₀ ≤ ω e} := by
    have h2 : MeasurableSet {ω : Config | ∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H} := by
      have : {ω : Config | ∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H} =
          ⋂ w ∈ {w | w ∈ (e : Sym2 (ℤ × ℤ))}, S.tildeR J w H := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.biInter (Set.to_countable _) fun w _ => hS.measurableSet_tildeR J w H
    have h3 : MeasurableSet {ω : Config | b₀ ≤ ω e} :=
      measurableSet_le measurable_const (measurable_pi_apply e)
    simp only [ofPred_and]
    exact hS.measurableSet_Ω₀.inter (h2.inter h3)
  have hP := nullMeasurableSet_image_fst (measurableSet_binPathSet J e α β) P
  have : binEvent S J b₀ H e α β = {ω | ω ∈ S.Ω₀ ∧ (∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ∧
      b₀ ≤ ω e} ∩ Prod.fst '' binPathSet J e α β := by
    ext ω
    simp only [binEvent, mem_ofPred_eq, mem_inter_iff, exists_bin_iff]
  rw [this]
  exact hC.nullMeasurableSet.inter hP

end AhlbergHoffman.Bigeo.Part2
