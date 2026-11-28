/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Metric
public import AhlbergHoffman.Strict.R415.P7.Probability.UniformRows
public import AhlbergHoffman.Strict.R415.P7.Links.MatchedCounts

/-! # The good event of the extraction on the common world

The extraction event is `Ω_{n,𝔯} = 𝖬_n ∩ {max a_n E_z ≤ λn}`, where `𝖬_n` is the metric
event, together with the simultaneous row-concentration event for every menu level and
template.

`goodSet` intersects three parts:

* the metric event pulled back by the original weights; it is replaced by a
  measurable subset of the same probability (`toMeasurable` of its complement),
  so no measurability of the all-pairs event is needed;
* the cut-gauge event `cut` of the selected-cut lemma, an
  input owned by the access construction;
* the complement of the finite union `rowBadSet` of row-deviation events for the
  clipped link values and the negative-link indicators at every menu level.

The probability bound `half_le_measure_goodSet` uses only that the weights have
law `P` under `Q`; for `I.Ω` this is `map_weights_eq`. Everything lives on one
space with one law, in the application `I.Q F` on `I.Ω`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

universe u

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extraction event: measurable metric part, cut-gauge event, row events. -/
def goodSet (w : Ω → Config) (P : Measure Config) (metric : Set Config)
    (cut rowBad : Set Ω) : Set Ω :=
  (w ⁻¹' (toMeasurable P metricᶜ)ᶜ ∩ cut) ∩ rowBadᶜ

variable {w : Ω → Config} {P : Measure Config} {metric : Set Config} {cut rowBad : Set Ω}

theorem measurableSet_goodSet (hw : Measurable w) (hcut : MeasurableSet cut)
    (hrow : MeasurableSet rowBad) : MeasurableSet (goodSet w P metric cut rowBad) :=
  ((hw (measurableSet_toMeasurable P metricᶜ).compl).inter hcut).inter hrow.compl

omit [MeasurableSpace Ω] in
theorem mem_metric_of_mem_goodSet {ω : Ω} (h : ω ∈ goodSet w P metric cut rowBad) :
    w ω ∈ metric := by
  by_contra hm
  exact h.1.1 (subset_toMeasurable P metricᶜ hm)

omit [MeasurableSpace Ω] in
theorem mem_cut_of_mem_goodSet {ω : Ω} (h : ω ∈ goodSet w P metric cut rowBad) : ω ∈ cut :=
  h.1.2

omit [MeasurableSpace Ω] in
theorem not_mem_rowBad_of_mem_goodSet {ω : Ω} (h : ω ∈ goodSet w P metric cut rowBad) :
    ω ∉ rowBad :=
  h.2

/-- The good event has probability at least one half once each part fails with
small probability; the metric part is computed under `P` via the weights. -/
theorem half_le_measure_goodSet (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hw : Measurable w) (hQP : Q.map w = P) (hcut : MeasurableSet cut)
    (hrow : MeasurableSet rowBad)
    (hm : P metricᶜ ≤ ENNReal.ofReal (1 / 8)) (hc : Q cutᶜ ≤ ENNReal.ofReal (1 / 8))
    (hr : Q rowBad ≤ ENNReal.ofReal (1 / 4)) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ Q (goodSet w P metric cut rowBad) := by
  have hA : MeasurableSet (toMeasurable P metricᶜ) := measurableSet_toMeasurable P metricᶜ
  have hG : MeasurableSet (w ⁻¹' (toMeasurable P metricᶜ)ᶜ ∩ cut) :=
    (hw hA.compl).inter hcut
  apply P7.measure_inter_compl_ge_half Q _ rowBad hG hrow _ hr
  have hpre : Q (w ⁻¹' toMeasurable P metricᶜ) = P metricᶜ := by
    rw [← Measure.map_apply hw hA, hQP, measure_toMeasurable]
  have hsub : (w ⁻¹' (toMeasurable P metricᶜ)ᶜ ∩ cut)ᶜ ⊆
      w ⁻¹' toMeasurable P metricᶜ ∪ cutᶜ := by
    intro ω hω
    simp only [mem_compl_iff, mem_inter_iff, mem_preimage, not_and_or, not_not] at hω
    simp only [mem_union, mem_preimage, mem_compl_iff]
    exact hω
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hpre]
  refine (add_le_add hm hc).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Generic

section Rows

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two row tests at menu level `2^j M₀` for template `a`: the clipped link
value (`true`) and the negative-link indicator (`false`). -/
def rowTest (M₀ : ℝ) (J : ℕ+) {r : ℕ} (W : Fin r → ℕ → ℤ → Ω → ℝ)
    (t : Fin (J : ℕ) × Fin r × Bool) : ℕ → ℕ → ℤ → Ω → ℝ :=
  fun _ i k ω => bif t.2.2 then P7.clip (2 ^ t.1.val * M₀) (2 ^ t.1.val * M₀) (W t.2.1 i k ω)
    else P7.negativeIndicator (2 ^ t.1.val * M₀) (W t.2.1 i k ω)

/-- One simultaneous row event for every menu level, template and test. -/
def rowBadSet (Q : Measure Ω) (M₀ : ℝ) (J : ℕ+) {r : ℕ} (W : Fin r → ℕ → ℤ → Ω → ℝ)
    (N : ℕ) (δ η ε d : ℝ) : Set Ω :=
  ⋃ t, P4.RowBad Q (rowTest M₀ J W t) N 0 δ η ε d

theorem measurable_rowTest {M₀ : ℝ} {J : ℕ+} {r : ℕ} {W : Fin r → ℕ → ℤ → Ω → ℝ}
    (hW : ∀ a i k, Measurable (W a i k)) (t : Fin (J : ℕ) × Fin r × Bool) (n i : ℕ) (k : ℤ) :
    Measurable (rowTest M₀ J W t n i k) := by
  obtain ⟨j, a, b⟩ := t
  cases b
  · exact (P7.measurable_negativeIndicator _).comp (hW a i k)
  · exact (P7.measurable_clip _ _).comp (hW a i k)

/-- Each template uses its own endpoint and column count.
The event is still one finite simultaneous union. -/
def rowBadSetAt (Q : Measure Ω) (M₀ : ℝ) (J : ℕ+) {r : ℕ}
    (W : Fin r → ℕ → ℤ → Ω → ℝ) (N : Fin r → ℕ) (δ η ε d : ℝ) : Set Ω :=
  ⋃ t : Fin (J : ℕ) × Fin r × Bool,
    P4.RowBad Q (rowTest M₀ J W t) (N t.2.1) 0 δ η ε d

theorem measurableSet_rowBadSetAt (Q : Measure Ω) {M₀ : ℝ} {J : ℕ+} {r : ℕ}
    {W : Fin r → ℕ → ℤ → Ω → ℝ} (hW : ∀ a i k, Measurable (W a i k))
    (N : Fin r → ℕ) (δ η ε d : ℝ) : MeasurableSet (rowBadSetAt Q M₀ J W N δ η ε d) :=
  MeasurableSet.iUnion fun t => P4.measurableSet_rowBad Q _ (measurable_rowTest hW t)
    (N t.2.1) 0 δ η ε d

theorem not_rowBad_clip_of_not_memAt {Q : Measure Ω} {M₀ : ℝ} {J : ℕ+} {r : ℕ}
    {W : Fin r → ℕ → ℤ → Ω → ℝ} {N : Fin r → ℕ} {δ η ε d : ℝ} {ω : Ω}
    (hω : ω ∉ rowBadSetAt Q M₀ J W N δ η ε d) {M : ℝ}
    (hM : M ∈ P7.dyadicMenu M₀ J) (a : Fin r) :
    ω ∉ P4.RowBad Q (fun _ i k ω => P7.clip M M (W a i k ω)) (N a) 0 δ η ε d := by
  obtain ⟨j, rfl⟩ := P7.mem_dyadicMenu.mp hM
  exact fun h => hω (mem_iUnion.2 ⟨(j, a, true), h⟩)

theorem not_rowBad_negative_of_not_memAt {Q : Measure Ω} {M₀ : ℝ} {J : ℕ+} {r : ℕ}
    {W : Fin r → ℕ → ℤ → Ω → ℝ} {N : Fin r → ℕ} {δ η ε d : ℝ} {ω : Ω}
    (hω : ω ∉ rowBadSetAt Q M₀ J W N δ η ε d) {M : ℝ}
    (hM : M ∈ P7.dyadicMenu M₀ J) (a : Fin r) :
    ω ∉ P4.RowBad Q (fun _ i k ω => P7.negativeIndicator M (W a i k ω)) (N a) 0 δ η ε d := by
  obtain ⟨j, rfl⟩ := P7.mem_dyadicMenu.mp hM
  exact fun h => hω (mem_iUnion.2 ⟨(j, a, false), h⟩)

/-- **Row tolerances before the law.** For the
fixed menu, template count, column residue period `q`, row error `ε` and failure
level `p`, there are row/omission tolerances `δ, η` and a column threshold `N₀`
such that the whole simultaneous row event fails with probability at most `p`,
for every probability space, law and measurable column-independent link array. -/
theorem exists_rowBadSet_tolerances {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (J : ℕ+) (r : ℕ) (q : ℕ+)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (d : ℝ) :
    ∃ δ η : ℝ, ∃ N₀ : ℕ, 0 < δ ∧ 0 < η ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (W : Fin r → ℕ → ℤ → Ω → ℝ),
      (∀ a i k, Measurable (W a i k)) →
      (∀ a (j : ℕ → ℤ) (s : Fin (q : ℕ)),
        iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (s : ℕ)} => W a i (j i)) Q) →
      ∀ N : ℕ, N₀ ≤ N → Q (rowBadSet Q M₀ J W N δ η ε d) ≤ ENNReal.ofReal p := by
  let B : ℝ≥0 := ⟨max (P7.dyadicMenuMax M₀ J) 1, le_max_of_le_right zero_le_one⟩
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ, η, N₀, hδ, hη, hrows⟩ :=
    P7.law_uniform_row_family (τ := Fin (J : ℕ) × Fin r × Bool) B hB0 q hε hp d
  refine ⟨δ, η, N₀, hδ, hη, ?_⟩
  intro Ω _ Q _ W hW hind N hN
  apply hrows Q (rowTest M₀ J W) (measurable_rowTest hW) _ _ N hN 0
  · intro t n i k ω
    obtain ⟨j, a, b⟩ := t
    have hMj : 0 ≤ 2 ^ j.val * M₀ := mul_nonneg (pow_nonneg (by norm_num) _) hM₀
    have hmax : 2 ^ j.val * M₀ ≤ P7.dyadicMenuMax M₀ J :=
      P7.upper_bound_dyadicMenu hM₀ (P7.mem_dyadicMenu.mpr ⟨j, rfl⟩)
    cases b
    · exact (P7.abs_negativeIndicator_le_one _ _).trans (le_max_right _ _)
    · have h := P7.abs_clip_le hMj hMj (W a i k ω)
      rw [max_self] at h
      exact h.trans (hmax.trans (le_max_left _ _))
  · intro t n j s
    obtain ⟨jj, a, b⟩ := t
    cases b
    · exact (hind a j s).comp (fun _ => P7.negativeIndicator (2 ^ jj.val * M₀))
        (fun _ => P7.measurable_negativeIndicator _)
    · exact (hind a j s).comp (fun _ => P7.clip (2 ^ jj.val * M₀) (2 ^ jj.val * M₀))
        (fun _ => P7.measurable_clip _ _)

/-- The same choice order permits separate template lengths. The one threshold
is imposed on every length; no row tolerance is chosen after a road or n. -/
theorem exists_rowBadSetAt_tolerances {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (J : ℕ+) (r : ℕ)
    (hr : 0 < r) (q : ℕ+) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (d : ℝ) :
    ∃ δ η : ℝ, ∃ N₀ : ℕ, 0 < δ ∧ 0 < η ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (W : Fin r → ℕ → ℤ → Ω → ℝ),
      (∀ a i k, Measurable (W a i k)) →
      (∀ a (j : ℕ → ℤ) (s : Fin (q : ℕ)),
        iIndepFun (fun i : {i : ℕ // i % (q : ℕ) = (s : ℕ)} => W a i (j i)) Q) →
      ∀ N : Fin r → ℕ, (∀ a, N₀ ≤ N a) →
        Q (rowBadSetAt Q M₀ J W N δ η ε d) ≤ ENNReal.ofReal p := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨δ, η, N₀, hδ, hη, h⟩ := exists_rowBadSet_tolerances hM₀ J r q hε
    (div_pos hp hrR) d
  refine ⟨δ, η, N₀, hδ, hη, ?_⟩
  intro Ω _ Q _ W hW hi N hN
  have hsub : rowBadSetAt Q M₀ J W N δ η ε d ⊆
      ⋃ a : Fin r, rowBadSet Q M₀ J W (N a) δ η ε d := by
    intro ω hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
    exact Set.mem_iUnion.mpr ⟨t.2.1, Set.mem_iUnion.mpr ⟨t, ht⟩⟩
  calc
    _ ≤ ∑' a : Fin r, Q (rowBadSet Q M₀ J W (N a) δ η ε d) :=
      (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' _a : Fin r, ENNReal.ofReal (p / r) :=
      ENNReal.tsum_le_tsum (fun a => h Q W hW hi (N a) (hN a))
    _ = ENNReal.ofReal p := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
      congr 1
      field_simp

end Rows

section World

open Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- Under `I.Q F` the original weights have law `P`. -/
theorem map_weights_eq (hPF : IsIIDWeights P F) (I : Run P p S) :
    (I.Q F).map World.weights = P := by
  have h := World.map_weights (U := I.U) (d := I.periods) (m := I.plan.phaseSize) F
  rw [← World.iid_eq_product hPF] at h
  exact h

end World

end AhlbergHoffman.Strict.R415.Recipes.Extraction
