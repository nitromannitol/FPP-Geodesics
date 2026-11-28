/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.EdgeMultMeasAux

/-!
# Helpers for P2-17: measurability of `B(z)` and `U_n(z)`

`U_n(z)` is Borel; `B(z)` is the intersection of `Ω₀` with a projection of a Borel set, hence
null-measurable for every s-finite measure. A null-measurable set contains a Borel set of full measure.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

instance countableWalks (x : ℤ × ℤ) : Countable (Σ y : ℤ × ℤ, grid.Walk x y) := by
  refine Function.Injective.countable (f := fun p : (Σ y : ℤ × ℤ, grid.Walk x y) => p.2.support) ?_
  rintro ⟨y, p⟩ ⟨y', p'⟩ h
  have hy : y = y' := by
    rw [← p.getLast_support, ← p'.getLast_support]
    exact List.getLast_congr _ _ h
  subst hy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact SimpleGraph.Walk.ext_support h

theorem measurable_countP_edges (b₀ : ℝ≥0) (l : List Edge) :
    Measurable fun ω : Config => l.countP fun e => decide (b₀ ≤ ω e) := by
  induction l with
  | nil => simp only [List.countP_nil]; exact measurable_const
  | cons a l ih =>
    simp only [List.countP_cons]
    refine ih.add ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    simp only [decide_eq_true_eq]
    exact measurableSet_le measurable_const (measurable_pi_apply a : Measurable fun ω : Config => ω a)

theorem measurable_usableCount (b₀ : ℝ≥0) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    Measurable fun ω : Config => usableCount ω b₀ p := by
  classical
  have := measurable_countP_edges b₀ (p.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge))
  unfold usableCount
  simpa [List.countP_map, Function.comp_def] using this

theorem measurableSet_usableFrom (b₀ : ℝ≥0) (n₀ : ℕ) (x : ℤ × ℤ) :
    MeasurableSet (usableFrom b₀ n₀ x) := by
  have : usableFrom b₀ n₀ x = ⋂ q : (Σ y : ℤ × ℤ, grid.Walk x y),
      {ω | q.2.IsPath → n₀ ≤ q.2.length → q.2.length ≤ 2 * usableCount ω b₀ q.2} := by
    ext ω; simp only [usableFrom, Set.mem_ofPred_eq, Set.mem_iInter, Sigma.forall]
  rw [this]
  refine MeasurableSet.iInter fun q => ?_
  by_cases h1 : q.2.IsPath
  · by_cases h2 : n₀ ≤ q.2.length
    · simp only [h1, h2, true_implies]
      exact measurableSet_le measurable_const (measurable_const.mul (measurable_usableCount b₀ q.2))
    · simp [h2]
  · simp [h1]

/-- The Borel set of confined bigeodesics through `z` with their label. -/
def confinedSet (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) :
    Set (Config × (ℤ → ℤ × ℤ)) :=
  {x | Function.Injective x.2 ∧ IsBigeodesic x.1 x.2 ∧ x.2 0 = z ∧
    (∀ n : ℕ, toPlane (upperArm x.2 n) ∈ upperCone J z H₀) ∧
    (∀ n : ℕ, toPlane (lowerArm x.2 n) ∈ lowerCone J z H₀) ∧
    (IsRay x.1 (upperArm x.2) ∧ BusemannLinearTo x.1 (upperArm x.2) (labelOf x.1 (upperArm x.2))) ∧
    labelOf x.1 (upperArm x.2) ∈ J.arc \ DJ.all}

theorem measurableSet_confinedSet (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) :
    MeasurableSet (confinedSet J DJ H₀ z) := by
  have ap : Measurable fun x : Config × (ℤ → ℤ × ℤ) => (x.1, upperArm x.2) :=
    measurable_fst.prodMk (measurable_upperArm.comp measurable_snd)
  have lp : Measurable fun x : Config × (ℤ → ℤ × ℤ) => labelOf x.1 (upperArm x.2) :=
    Measurable.comp (g := fun p : Config × (ℕ → ℤ × ℤ) => labelOf p.1 p.2)
      (f := fun x : Config × (ℤ → ℤ × ℤ) => (x.1, upperArm x.2)) measurable_labelOf ap
  have s1 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | Function.Injective x.2} :=
    measurableSet_injective.preimage measurable_snd
  have s2 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | IsBigeodesic x.1 x.2} := measurableSet_isBigeodesic
  have s3 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | x.2 0 = z} :=
    (measurableSet_singleton z).preimage ((measurable_pi_apply 0).comp measurable_snd)
  have s4 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | ∀ n : ℕ, toPlane (upperArm x.2 n) ∈ upperCone J z H₀} := by
    have : {x : Config × (ℤ → ℤ × ℤ) | ∀ n : ℕ, toPlane (upperArm x.2 n) ∈ upperCone J z H₀} =
        ⋂ n : ℕ, (fun x : Config × (ℤ → ℤ × ℤ) => x.2 n) ⁻¹' {w : ℤ × ℤ | toPlane w ∈ upperCone J z H₀} := by
      ext x; simp [upperArm]
    rw [this]
    exact MeasurableSet.iInter fun n =>
      ((measurable_pi_apply (n : ℤ)).comp measurable_snd) (Set.to_countable _).measurableSet
  have s5 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | ∀ n : ℕ, toPlane (lowerArm x.2 n) ∈ lowerCone J z H₀} := by
    have : {x : Config × (ℤ → ℤ × ℤ) | ∀ n : ℕ, toPlane (lowerArm x.2 n) ∈ lowerCone J z H₀} =
        ⋂ n : ℕ, (fun x : Config × (ℤ → ℤ × ℤ) => x.2 (-(n : ℤ))) ⁻¹'
          {w : ℤ × ℤ | toPlane w ∈ lowerCone J z H₀} := by
      ext x; simp [lowerArm]
    rw [this]
    exact MeasurableSet.iInter fun n =>
      ((measurable_pi_apply (-(n : ℤ))).comp measurable_snd) (Set.to_countable _).measurableSet
  have s6 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) |
      IsRay x.1 (upperArm x.2) ∧ BusemannLinearTo x.1 (upperArm x.2) (labelOf x.1 (upperArm x.2))} :=
    measurableSet_rayLinear.preimage ap
  have hDJ : (DJ.all).Countable := Set.countable_iUnion fun j => (DJ.D j).countable_toSet
  have s7 : MeasurableSet {x : Config × (ℤ → ℤ × ℤ) | labelOf x.1 (upperArm x.2) ∈ J.arc \ DJ.all} :=
    ((measurableSet_arc J).diff hDJ.measurableSet).preimage lp
  unfold confinedSet
  simp only [ofPred_and]
  exact s1.inter (s2.inter (s3.inter (s4.inter (s5.inter (s6.inter s7)))))

theorem nullMeasurableSet_bigeoEvent {Ω₀ : Set Config} (hΩ : MeasurableSet Ω₀) (J : Chart μ D₀)
    (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) (ν : Measure Config) [SFinite ν] :
    NullMeasurableSet (bigeoEvent Ω₀ J DJ H₀ z) ν := by
  have h := nullMeasurableSet_image_fst (measurableSet_confinedSet J DJ H₀ z) ν
  have e : bigeoEvent Ω₀ J DJ H₀ z = Ω₀ ∩ Prod.fst '' confinedSet J DJ H₀ z := by
    ext ω
    simp only [mem_bigeoEvent, mem_inter_iff, mem_image, confinedBigeodesics, Set.mem_ofPred_eq,
      Prod.exists, exists_and_right, exists_eq_right, confinedSet]
    refine and_congr_right fun _ => exists_congr fun g => ?_
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, ρ, hρ, hB⟩
      have hr := isRay_upperArm h2
      obtain ⟨e1, hb⟩ := (busemannLinearTo_iff_labelOf hr).1 hB
      refine ⟨h1, h2, h3, h4, h5, ⟨hr, hb⟩, ?_⟩
      rw [← e1]; exact hρ
    · rintro ⟨h1, h2, h3, h4, h5, ⟨hr, hb⟩, hl⟩
      exact ⟨h1, h2, h3, h4, h5, _, hl, hb⟩
  rw [e]
  exact hΩ.nullMeasurableSet.inter h

/-- A null-measurable set contains a Borel set of full measure whose complement in the set is null. -/
theorem exists_borel_subset_ae {s : Set Config} {ν : Measure Config} (h : NullMeasurableSet s ν) :
    ∃ t ⊆ s, MeasurableSet t ∧ ν (s \ t) = 0 := by
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  refine ⟨t, hts, ht, ?_⟩
  exact (ae_eq_set.1 hae).2

end AhlbergHoffman.Bigeo.Part2
