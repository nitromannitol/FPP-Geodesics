/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.LabelMeasAux2
public import AhlbergHoffman.Bigeo.Part2.LabelMeasAux3
public import AhlbergHoffman.Bigeo.Part2.ForkMeasAux
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Helpers for P2-03: measurability of the edge–label multiplicity

`{n ≤ #edgeLabels}` is the projection of a Borel set of `n`-tuples of bigeodesics through `e` with pairwise
distinct labels in the arc; projections of Borel sets are null-measurable.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

local instance instPolishPathTuple (n : ℕ) : PolishSpace (Fin n → ℤ → ℤ × ℤ) :=
  { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }

local instance instBorelPathTuple (n : ℕ) : BorelSpace (Fin n → ℤ → ℤ × ℤ) := Pi.borelSpace

theorem le_encard_iff_fin {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∈ s := by
  constructor
  · intro h
    obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h
    have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : hfin.toFinset.card = n := by
      have := hfin.encard_eq_coe_toFinset_card
      rw [htc] at this
      exact_mod_cast this.symm
    let e := hfin.toFinset.equivFinOfCardEq hcard
    refine ⟨fun i => (e.symm i : α), ?_, fun i => hts ((Set.Finite.mem_toFinset hfin).1 (e.symm i).2)⟩
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · rintro ⟨f, hf, hs⟩
    have h1 : (Set.range f).encard = n := by
      rw [← Set.image_univ, hf.encard_image, Set.encard_univ]
      simp
    rw [← h1]
    exact Set.encard_le_encard (by rintro _ ⟨i, rfl⟩; exact hs i)

/-- The Borel set of bigeodesics through `e` with label in the arc. -/
def edgePathSet (J : Chart μ D₀) (e : Edge) : Set (Config × (ℤ → ℤ × ℤ)) :=
  {x | Function.Injective x.2 ∧ IsBigeodesic x.1 x.2 ∧ Traverses x.2 e ∧
    labelOf x.1 (upperArm x.2) ∈ J.arc ∧
    (IsRay x.1 (upperArm x.2) ∧ BusemannLinearTo x.1 (upperArm x.2) (labelOf x.1 (upperArm x.2)))}

theorem measurableSet_traverses (e : Edge) : MeasurableSet {g : ℤ → ℤ × ℤ | Traverses g e} := by
  have : {g : ℤ → ℤ × ℤ | Traverses g e} =
      ⋃ n : ℤ, {g | (g n, g (n + 1)) ∈ {q : (ℤ × ℤ) × (ℤ × ℤ) | (e : Sym2 (ℤ × ℤ)) = s(q.1, q.2)}} := by
    ext g; simp [Traverses]
  rw [this]
  refine MeasurableSet.iUnion fun n => ?_
  have hm : Measurable fun g : ℤ → ℤ × ℤ => (g n, g (n + 1)) :=
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
  exact hm (Set.to_countable _).measurableSet

theorem measurableSet_edgePathSet (J : Chart μ D₀) (e : Edge) : MeasurableSet (edgePathSet J e) := by
  have ap : Measurable fun x : Config × (ℤ → ℤ × ℤ) => (x.1, upperArm x.2) :=
    measurable_fst.prodMk (measurable_upperArm.comp measurable_snd)
  have lp : Measurable fun x : Config × (ℤ → ℤ × ℤ) => labelOf x.1 (upperArm x.2) :=
    Measurable.comp (g := fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2)
      (f := fun x : Config × (ℤ → ℤ × ℤ) => (x.1, upperArm x.2)) measurable_labelOf ap
  have s1 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | Function.Injective x.2} :=
    measurableSet_injective.preimage measurable_snd
  have s2 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | IsBigeodesic x.1 x.2} := measurableSet_isBigeodesic
  have s3 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | Traverses x.2 e} :=
    (measurableSet_traverses e).preimage measurable_snd
  have s4 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | labelOf x.1 (upperArm x.2) ∈ J.arc} :=
    (measurableSet_arc J).preimage lp
  have s5 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) |
      IsRay x.1 (upperArm x.2) ∧ BusemannLinearTo x.1 (upperArm x.2) (labelOf x.1 (upperArm x.2))} :=
    measurableSet_rayLinear.preimage ap
  unfold edgePathSet
  simp only [ofPred_and]
  exact s1.inter (s2.inter (s3.inter (s4.inter s5)))

/-- `n`-tuples of bigeodesics through `e` with pairwise distinct labels in the arc. -/
def edgeTupleSet (J : Chart μ D₀) (e : Edge) (n : ℕ) : Set (Config × (Fin n → ℤ → ℤ × ℤ)) :=
  {x | (∀ i, (x.1, x.2 i) ∈ edgePathSet J e) ∧
    ∀ i j, i ≠ j → labelOf x.1 (upperArm (x.2 i)) ≠ labelOf x.1 (upperArm (x.2 j))}

theorem measurableSet_edgeTupleSet (J : Chart μ D₀) (e : Edge) (n : ℕ) :
    MeasurableSet (edgeTupleSet J e n) := by
  have hev : ∀ i : Fin n, Measurable fun x : Config × (Fin n → ℤ → ℤ × ℤ) => (x.1, x.2 i) :=
    fun i => measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hlab : ∀ i : Fin n, Measurable fun x : Config × (Fin n → ℤ → ℤ × ℤ) =>
      labelOf x.1 (upperArm (x.2 i)) := fun i =>
    Measurable.comp (g := fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2)
      (f := fun x : Config × (Fin n → ℤ → ℤ × ℤ) => (x.1, upperArm (x.2 i))) measurable_labelOf
      (measurable_fst.prodMk (measurable_upperArm.comp ((measurable_pi_apply i).comp measurable_snd)))
  have h1 : MeasurableSet {x : Config × (Fin n → ℤ → ℤ × ℤ) | ∀ i, (x.1, x.2 i) ∈ edgePathSet J e} := by
    have : {x : Config × (Fin n → ℤ → ℤ × ℤ) | ∀ i, (x.1, x.2 i) ∈ edgePathSet J e} =
        ⋂ i : Fin n, (fun x : Config × (Fin n → ℤ → ℤ × ℤ) => (x.1, x.2 i)) ⁻¹' edgePathSet J e := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i => (measurableSet_edgePathSet J e).preimage (hev i)
  have h2 : MeasurableSet {x : Config × (Fin n → ℤ → ℤ × ℤ) | ∀ i j, i ≠ j →
      labelOf x.1 (upperArm (x.2 i)) ≠ labelOf x.1 (upperArm (x.2 j))} := by
    have : {x : Config × (Fin n → ℤ → ℤ × ℤ) | ∀ i j, i ≠ j →
        labelOf x.1 (upperArm (x.2 i)) ≠ labelOf x.1 (upperArm (x.2 j))} =
        ⋂ i : Fin n, ⋂ j : Fin n, {x | i ≠ j → labelOf x.1 (upperArm (x.2 i)) ≠
          labelOf x.1 (upperArm (x.2 j))} := by
      ext x; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, true_implies]
      exact (measurableSet_eq_fun (hlab i) (hlab j)).compl
  unfold edgeTupleSet
  simp only [ofPred_and]
  exact h1.inter h2

theorem le_encard_edgeLabels_iff (J : Chart μ D₀) (e : Edge) (n : ℕ) (ω : Config) :
    (n : ℕ∞) ≤ (edgeLabels J ω e).encard ↔ ω ∈ Prod.fst '' edgeTupleSet J e n := by
  rw [le_encard_iff_fin]
  constructor
  · rintro ⟨f, hf, hmem⟩
    choose hρ g hg using hmem
    have key : ∀ i, (ω, g i) ∈ edgePathSet J e ∧ labelOf ω (upperArm (g i)) = f i := by
      intro i
      obtain ⟨h1, h2, h3, h4⟩ := hg i
      have hr := isRay_upperArm h2
      obtain ⟨he, hb⟩ := (busemannLinearTo_iff_labelOf hr).1 h4
      refine ⟨⟨h1, h2, h3, ?_, hr, hb⟩, he.symm⟩
      rw [← he]; exact hρ i
    refine ⟨(ω, g), ⟨fun i => (key i).1, fun i j hij h => hij (hf ?_)⟩, rfl⟩
    rw [← (key i).2, ← (key j).2]; exact h
  · rintro ⟨⟨ω', g⟩, ⟨hg, hd⟩, hω⟩
    change ω' = ω at hω
    subst hω
    refine ⟨fun i => labelOf ω' (upperArm (g i)), fun i j h => ?_, fun i => ?_⟩
    · have h' : labelOf ω' (upperArm (g i)) = labelOf ω' (upperArm (g j)) := h
      by_contra hij
      exact hd i j hij h'
    · obtain ⟨h1, h2, h3, h4, hr, hb⟩ := hg i
      exact ⟨h4, g i, h1, h2, h3, hb⟩

theorem nullMeasurableSet_le_encard (J : Chart μ D₀) (e : Edge) (n : ℕ) (P : Measure Config)
    [SFinite P] : NullMeasurableSet {ω | (n : ℕ∞) ≤ (edgeLabels J ω e).encard} P := by
  have := nullMeasurableSet_image_fst (measurableSet_edgeTupleSet J e n) P
  convert this using 1
  ext ω
  exact le_encard_edgeLabels_iff J e n ω

theorem aemeasurable_enat {f : Config → ℕ∞} (P : Measure Config)
    (h : ∀ n : ℕ, NullMeasurableSet {ω | (n : ℕ∞) ≤ f ω} P) : AEMeasurable f P := by
  have hs : ∀ k : ℕ∞, NullMeasurableSet (f ⁻¹' {k}) P := by
    intro k
    induction k using ENat.recTopCoe with
    | top =>
      have : f ⁻¹' {⊤} = ⋂ n : ℕ, {ω | (n : ℕ∞) ≤ f ω} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
        constructor
        · intro hω n; rw [hω]; exact le_top
        · intro hω; exact ENat.eq_top_iff_forall_ge.2 hω
      rw [this]
      exact NullMeasurableSet.iInter h
    | coe m =>
      have : f ⁻¹' {(m : ℕ∞)} = {ω | (m : ℕ∞) ≤ f ω} \ {ω | ((m + 1 : ℕ) : ℕ∞) ≤ f ω} := by
        ext ω
        show f ω = m ↔ ((m : ℕ∞) ≤ f ω ∧ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ f ω)
        generalize f ω = x
        induction x using ENat.recTopCoe with
        | top => simp
        | coe k =>
          have e1 : ((k : ℕ) : ℕ∞) = m ↔ k = m := by exact_mod_cast Iff.rfl
          have e2 : (m : ℕ∞) ≤ k ↔ m ≤ k := by exact_mod_cast Iff.rfl
          have e3 : ((m + 1 : ℕ) : ℕ∞) ≤ k ↔ m + 1 ≤ k := by exact_mod_cast Iff.rfl
          rw [e1, e2, e3]
          omega
      rw [this]
      exact (h m).diff (h (m + 1))
  have hn : NullMeasurable f P := fun t _ => by
    have : f ⁻¹' t = ⋃ k : ℕ∞, ⋃ _ : k ∈ t, f ⁻¹' {k} := by
      ext ω; simp
    rw [this]
    exact NullMeasurableSet.iUnion fun k => NullMeasurableSet.iUnion fun _ => hs k
  exact hn.aemeasurable

theorem aemeasurable_edgeMult_of (J : Chart μ D₀) (e : Edge) (P : Measure Config) [SFinite P]
    (C : Set Config) (hC : MeasurableSet C) (G : Config → ℕ∞)
    (hG1 : ∀ ω, ω ∈ C → G ω = (edgeLabels J ω e).encard) (hG0 : ∀ ω, ω ∉ C → G ω = 0) :
    AEMeasurable G P := by
  refine aemeasurable_enat P fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_le, ofPred_true]
    exact MeasurableSet.univ.nullMeasurableSet
  · have : {ω | (n : ℕ∞) ≤ G ω} = C ∩ {ω | (n : ℕ∞) ≤ (edgeLabels J ω e).encard} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff]
      by_cases hω : ω ∈ C
      · simp [hω, hG1 ω hω]
      · simp only [hG0 ω hω, hω, false_and, iff_false, not_le]
        exact_mod_cast Nat.pos_of_ne_zero hn
    rw [this]
    exact hC.nullMeasurableSet.inter (nullMeasurableSet_le_encard J e n P)

end AhlbergHoffman.Bigeo.Part2
