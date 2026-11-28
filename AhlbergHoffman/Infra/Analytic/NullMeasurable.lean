/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Analytic sets are universally measurable

Let `α` be a Hausdorff, first-countable space with a σ-algebra containing the open sets (for
instance a Polish space with its Borel σ-algebra). We prove that every analytic set
`s ⊆ α` is inner regular by compact sets for every finite measure, and deduce that it is
null-measurable for every s-finite measure (Lusin's theorem). Consequently, the image of a
measurable set under a measurable map from a standard Borel space to a Polish space, and in
particular the projection of a Borel subset of a product of Polish spaces, is universally
measurable.

## Proof

Write `s = f (ℕ → ℕ)` with `f` continuous and let `c < μ s`. The boxes
`B k m = {x | ∀ i < k, x i ≤ m i}` satisfy `B k m = ⋃ j, B (k+1) (m with m k := j)`, an increasing
union, so by continuity from below of the outer measure we may choose `m 0, m 1, …` recursively
with `c < μ (f '' B k m)` for every `k`. The set `K = {x | ∀ i, x i ≤ m i}` is compact, and a
diagonal argument shows `⋂ k, closure (f '' B k m) ⊆ f '' K`. Hence
`c ≤ ⨅ k, μ (closure (f '' B k m)) = μ (⋂ k, closure (f '' B k m)) ≤ μ (f '' K)`.

## Main statements

* `AhlbergHoffman.AnalyticSet.exists_isCompact_subset_le_add`: inner regularity.
* `AhlbergHoffman.AnalyticSet.nullMeasurableSet`: Lusin's theorem.
* `AhlbergHoffman.nullMeasurableSet_image_of_measurable`, `AhlbergHoffman.nullMeasurableSet_image_fst`.
-/

public section

open MeasureTheory Set Filter Topology Function

namespace AhlbergHoffman

/-- The box `{x | ∀ i < k, x i ≤ m i}` of the Baire space `ℕ → ℕ`. -/
private def baireBox (k : ℕ) (m : ℕ → ℕ) : Set (ℕ → ℕ) := {x | ∀ i < k, x i ≤ m i}

private theorem baireBox_zero (m : ℕ → ℕ) : baireBox 0 m = univ := by
  ext x
  simp [baireBox]

private theorem baireBox_succ_subset (k : ℕ) (m : ℕ → ℕ) : baireBox (k + 1) m ⊆ baireBox k m :=
  fun _ hx i hi ↦ hx i (Nat.lt_succ_of_lt hi)

private theorem baireBox_congr {k : ℕ} {m m' : ℕ → ℕ} (h : ∀ i < k, m i = m' i) :
    baireBox k m = baireBox k m' := by
  ext x
  simp only [baireBox, mem_ofPred_eq]
  exact forall₂_congr fun i hi ↦ by rw [h i hi]

private theorem iUnion_baireBox_update (k : ℕ) (m : ℕ → ℕ) :
    ⋃ j, baireBox (k + 1) (update m k j) = baireBox k m := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩ i hi
    have := hj i (Nat.lt_succ_of_lt hi)
    rwa [update_of_ne hi.ne] at this
  · intro hx
    refine ⟨x k, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
    · rw [update_of_ne hik.ne]
      exact hx i hik
    · rw [update_self]

private theorem monotone_baireBox_update (k : ℕ) (m : ℕ → ℕ) :
    Monotone fun j ↦ baireBox (k + 1) (update m k j) := by
  intro j j' hjj' x hx i hi
  refine (hx i hi).trans ?_
  rcases eq_or_ne i k with rfl | hik
  · rw [update_self, update_self]
    exact hjj'
  · rw [update_of_ne hik, update_of_ne hik]

/-- The diagonal argument: the decreasing closed sets `closure (f '' B k m)` meet in a subset of
the compact image `f '' K`. -/
private theorem iInter_closure_image_baireBox_subset {α : Type*} [TopologicalSpace α]
    [T2Space α] [FirstCountableTopology α] {f : (ℕ → ℕ) → α} (hf : Continuous f)
    (m : ℕ → ℕ) :
    ⋂ k, closure (f '' baireBox k m) ⊆ f '' Set.pi univ fun i ↦ Iic (m i) := by
  intro y hy
  rw [mem_iInter] at hy
  obtain ⟨u, hu⟩ := (𝓝 y).exists_antitone_basis
  have hpick : ∀ k, ∃ x ∈ baireBox k m, f x ∈ u k := fun k ↦ by
    obtain ⟨_, hwu, x, hx, rfl⟩ := mem_closure_iff_nhds.1 (hy k) (u k) (hu.mem k)
    exact ⟨x, hx, hwu⟩
  choose x hxbox hxu using hpick
  have hfx : Tendsto (fun k ↦ f (x k)) atTop (𝓝 y) := hu.tendsto hxu
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ i, b i = max (m i) ((Finset.range (i + 1)).sup fun k ↦ x k i) :=
    ⟨_, fun _ ↦ rfl⟩
  have hL : IsCompact (Set.pi univ fun i ↦ Iic (b i)) :=
    isCompact_univ_pi fun i ↦ (finite_Iic (b i)).isCompact
  have hxL : ∀ k, x k ∈ Set.pi univ fun i ↦ Iic (b i) := by
    intro k i _
    rw [mem_Iic, hb]
    rcases lt_or_ge i k with hik | hki
    · exact (hxbox k i hik).trans (le_max_left _ _)
    · exact (Finset.le_sup (f := fun k ↦ x k i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hki))).trans (le_max_right _ _)
  obtain ⟨z, -, φ, hφ, hz⟩ := hL.tendsto_subseq hxL
  refine ⟨z, fun i _ ↦ ?_, ?_⟩
  · have hclosed : IsClosed {w : ℕ → ℕ | w i ≤ m i} :=
      isClosed_le (continuous_apply i) continuous_const
    exact hclosed.mem_of_tendsto hz (eventually_atTop.2 ⟨i + 1, fun j hj ↦
      hxbox (φ j) i (lt_of_lt_of_le (Nat.lt_succ_self i) (hj.trans (hφ.id_le j)))⟩)
  · exact tendsto_nhds_unique ((hf.tendsto z).comp hz) (hfx.comp hφ.tendsto_atTop)

/-- **Inner regularity of analytic sets.** An analytic set in a Hausdorff first-countable space
contains, for every finite measure and every `ε > 0`, a compact set of measure at least
`μ s - ε`. -/
theorem AnalyticSet.exists_isCompact_subset_le_add {α : Type*} [TopologicalSpace α] [T2Space α]
    [FirstCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α}
    (hs : AnalyticSet s) (μ : Measure α) [IsFiniteMeasure μ] {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ μ s ≤ μ K + ε := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, subset_refl _, isCompact_empty, by simp⟩
  by_cases hsmall : μ (range f) ≤ ε
  · exact ⟨∅, empty_subset _, isCompact_empty, by simpa using hsmall⟩
  push Not at hsmall
  obtain ⟨c, hcdef⟩ : ∃ c, c = μ (range f) - ε := ⟨_, rfl⟩
  have hc : c < μ (range f) := by
    rw [hcdef]
    exact ENNReal.sub_lt_self (measure_ne_top μ _) (ne_of_gt (lt_of_le_of_lt zero_le hsmall))
      hε
  /- Choosing the box bounds one coordinate at a time. -/
  have hstep : ∀ (k : ℕ) (g : ℕ → ℕ), c < μ (f '' baireBox k g) →
      ∃ j, c < μ (f '' baireBox (k + 1) (update g k j)) := by
    intro k g hg
    have hmono : Monotone fun j ↦ f '' baireBox (k + 1) (update g k j) :=
      fun j j' hjj' ↦ image_mono (monotone_baireBox_update k g hjj')
    rw [← iUnion_baireBox_update k g, image_iUnion, hmono.measure_iUnion] at hg
    exact lt_iSup_iff.1 hg
  choose J hJ using hstep
  let seq : (k : ℕ) → {g : ℕ → ℕ // c < μ (f '' baireBox k g)} := fun k ↦
    Nat.rec ⟨fun _ ↦ 0, by rwa [baireBox_zero, image_univ]⟩
      (fun k g ↦ ⟨update g.1 k (J k g.1 g.2), hJ k g.1 g.2⟩) k
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ i, m i = (seq (i + 1)).1 i := ⟨_, fun _ ↦ rfl⟩
  have hagree : ∀ k, ∀ i < k, (seq k).1 i = m i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
      · show update (seq k).1 k (J k (seq k).1 (seq k).2) i = m i
        rw [update_of_ne hik.ne]
        exact ih i hik
      · rw [hm]
  have hP : ∀ k, c < μ (f '' baireBox k m) := fun k ↦ by
    rw [← baireBox_congr (hagree k)]
    exact (seq k).2
  /- The compact set and the estimate. -/
  have hK : IsCompact (Set.pi univ fun i ↦ Iic (m i)) :=
    isCompact_univ_pi fun i ↦ (finite_Iic (m i)).isCompact
  refine ⟨f '' Set.pi univ fun i ↦ Iic (m i), image_subset_range _ _, hK.image hf, ?_⟩
  have hanti : Antitone fun k ↦ closure (f '' baireBox k m) := by
    refine antitone_nat_of_succ_le fun k ↦ closure_mono (image_mono (baireBox_succ_subset k m))
  have hinter := hanti.measure_iInter (μ := μ)
    (fun k ↦ isClosed_closure.measurableSet.nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
  have hcle : c ≤ μ (f '' Set.pi univ fun i ↦ Iic (m i)) := by
    calc c ≤ ⨅ k, μ (closure (f '' baireBox k m)) :=
          le_iInf fun k ↦ (hP k).le.trans (measure_mono subset_closure)
      _ = μ (⋂ k, closure (f '' baireBox k m)) := hinter.symm
      _ ≤ _ := measure_mono (iInter_closure_image_baireBox_subset hf m)
  rw [hcdef] at hcle
  exact tsub_le_iff_right.1 hcle

private theorem AnalyticSet.nullMeasurableSet_of_isFiniteMeasure {α : Type*}
    [TopologicalSpace α] [T2Space α] [FirstCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {s : Set α} (hs : AnalyticSet s) (μ : Measure α)
    [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  have hK : ∀ n : ℕ, ∃ K ⊆ s, IsCompact K ∧ μ s ≤ μ K + (n : ENNReal)⁻¹ := fun n ↦
    AnalyticSet.exists_isCompact_subset_le_add hs μ
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose K hKs hKc hKμ using hK
  have hBm : MeasurableSet (⋃ n, K n) :=
    MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
  have hle : μ s ≤ μ (⋃ n, K n) := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (δ : ENNReal)) (by simpa using hδ.ne')
    calc μ s ≤ μ (K n) + (n : ENNReal)⁻¹ := hKμ n
      _ ≤ μ (⋃ n, K n) + δ := add_le_add (measure_mono (subset_iUnion K n)) hn.le
  exact hBm.nullMeasurableSet.congr (ae_eq_of_subset_of_measure_ge (iUnion_subset hKs) hle
    hBm.nullMeasurableSet (measure_ne_top μ s))

/-- **Lusin's theorem.** Analytic sets in a Hausdorff first-countable space (for instance a Polish
space) with a σ-algebra containing the open sets are null-measurable for every s-finite measure,
in particular for every finite or σ-finite measure. -/
theorem AnalyticSet.nullMeasurableSet {α : Type*} [TopologicalSpace α] [T2Space α]
    [FirstCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α}
    (hs : AnalyticSet s) (μ : Measure α) [SFinite μ] : NullMeasurableSet s μ :=
  (AnalyticSet.nullMeasurableSet_of_isFiniteMeasure hs μ.toFinite).mono_ac
    (absolutelyContinuous_toFinite μ)

/-- The image of a measurable set under a measurable map from a standard Borel space to a Polish
space is universally measurable. -/
theorem nullMeasurableSet_image_of_measurable {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} (hf : Measurable f) {s : Set X} (hs : MeasurableSet s)
    (μ : Measure Y) [SFinite μ] : NullMeasurableSet (f '' s) μ :=
  AnalyticSet.nullMeasurableSet (hs.analyticSet_image hf) μ

/-- The projection of a Borel subset of a product of Polish spaces is universally measurable. -/
theorem nullMeasurableSet_image_fst {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β]
    [BorelSpace β] {E : Set (α × β)} (hE : MeasurableSet E) (μ : Measure α) [SFinite μ] :
    NullMeasurableSet (Prod.fst '' E) μ :=
  nullMeasurableSet_image_of_measurable measurable_fst hE μ

end AhlbergHoffman
