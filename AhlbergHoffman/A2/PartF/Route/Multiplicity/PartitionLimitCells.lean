/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Multiplicity.PartitionLimit
public import AhlbergHoffman.A2.PartF.Stmt.Qbi

/-!
# The occupied cells of the exhaustion partitions: counting, monotonicity and length bound

Pathwise and counting facts used to integrate the cell counts:

* `cellPairs qs j` — the cells of `Π_j`, a finite set of rational bins; the occupied cells are the cells with a
  bigeodesic through `e₀`, so the cell count is a finite sum of indicators of the events `A^{(a,b)}_{e₀}(H₀)`;
* the cell count is nondecreasing in `j` once no slope of a bigeodesic lies in `Q`;
* the `r`-lengths of the cells of `Π_j` sum to at most `r(ρ_r) - r(ρ_ℓ)` (their open intervals are disjoint
  subintervals of `(r ρ_ℓ, r ρ_r)`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-! ### Enumeration of `Q ∩ J` -/

/-- An enumeration of `Q ∩ J` starting with the two endpoints of the chart. -/
theorem exists_enumeration {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (hQc : Q.Countable)
    (h1 : J.ρl ∈ Q ∩ J.arc μ) (h2 : J.ρr ∈ Q ∩ J.arc μ) :
    ∃ qs : ℕ → Slope, range qs = Q ∩ J.arc μ ∧ qs 0 = J.ρl ∧ qs 1 = J.ρr := by
  obtain ⟨e, he⟩ := (hQc.mono (inter_subset_left : Q ∩ J.arc μ ⊆ Q)).exists_eq_range ⟨J.ρl, h1⟩
  refine ⟨fun n => match n with | 0 => J.ρl | 1 => J.ρr | n + 2 => e n, ?_, rfl, rfl⟩
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    match n with
    | 0 => exact h1
    | 1 => exact h2
    | n + 2 =>
      have : e n ∈ Q ∩ J.arc μ := by
        rw [he]
        exact mem_range_self n
      exact this
  · intro hx
    rw [he] at hx
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n + 2, rfl⟩

/-! ### The cells of `Π_j` -/

/-- The cells `(a, b)` of `Π_j`: consecutive cut points among `qs 0, …, qs (j - 1)` in `r`-order. -/
def cellPairs (qs : ℕ → Slope) (j : ℕ) : Set (Slope × Slope) :=
  {ab : Slope × Slope | ab.1 ∈ qs '' Iio j ∧ ab.2 ∈ qs '' Iio j ∧ Chart.r ab.1 < Chart.r ab.2 ∧
    ∀ c ∈ qs '' Iio j, ¬ (Chart.r ab.1 < Chart.r c ∧ Chart.r c < Chart.r ab.2)}

theorem cellPairs_finite (qs : ℕ → Slope) (j : ℕ) : (cellPairs qs j).Finite :=
  (((Set.finite_Iio j).image qs).prod ((Set.finite_Iio j).image qs)).subset fun _ h => ⟨h.1, h.2.1⟩

theorem occupiedCells_eq (μ : PlaneNorm) (J : Chart) (qs : ℕ → Slope) (e₀ : Edge) (j : ℕ) (ω : Config) :
    occupiedCells μ J qs e₀ j ω =
      cellPairs qs j ∩ {ab | ∃ q ∈ Qbi₀ ω 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀} := by
  ext ab
  simp only [occupiedCells, cellPairs, mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- The cell count on the heavy event is a finite sum of indicators of the events `A^{(a,b)}_{e₀}(H₀)`. -/
theorem indicator_encard_occupiedCells (μ : PlaneNorm) (C : Canon) (J : Chart) (qs : ℕ → Slope)
    (t₀ H₀ : ℝ) (e₀ : Edge) (j : ℕ) (ω : Config) :
    (heavyConeEvent C J t₀ H₀ e₀).indicator
        (fun ω' : Config => (((occupiedCells μ J qs e₀ j ω').encard : ℕ∞) : ℝ≥0∞)) ω =
      ∑ ab ∈ (cellPairs_finite qs j).toFinset,
        (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2)).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases hH : ω ∈ heavyConeEvent C J t₀ H₀ e₀
  · rw [Set.indicator_of_mem hH]
    have hset : occupiedCells μ J qs e₀ j ω = ↑((cellPairs_finite qs j).toFinset.filter fun ab =>
        ∃ q ∈ Qbi₀ ω 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀) := by
      ext ab
      simp only [occupiedCells_eq, mem_inter_iff, mem_ofPred_eq, Finset.coe_filter,
        Set.Finite.mem_toFinset]
    have hterm : ∀ ab ∈ (cellPairs_finite qs j).toFinset,
        (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2)).indicator (fun _ => (1 : ℝ≥0∞)) ω =
          if (∃ q ∈ Qbi₀ ω 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀) then 1 else 0 := by
      intro ab _
      by_cases hW : ∃ q ∈ Qbi₀ ω 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀
      · simp only [hW, ↓reduceIte]
        exact Set.indicator_of_mem
          (show ω ∈ edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2) from ⟨hH, hW⟩) _
      · simp only [hW, ↓reduceIte]
        exact Set.indicator_of_notMem (fun h => hW h.2) _
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.sum_congr rfl hterm, Finset.sum_boole]
    simp
  · rw [Set.indicator_of_notMem hH]
    exact (Finset.sum_eq_zero fun ab _ => Set.indicator_of_notMem (fun h => hH h.1) _).symm

/-- The `r`-lengths of the cells sum to at most `r(ρ_r) - r(ρ_ℓ)`: the open intervals of the cells are
pairwise disjoint subintervals of `(r ρ_ℓ, r ρ_r)`. -/
theorem sum_ofReal_cellPairs_le {μ : PlaneNorm} {J : Chart} {Q : Set Slope} {qs : ℕ → Slope}
    (hinj : ∀ ρ ∈ J.arc μ, ∀ σ ∈ J.arc μ, Chart.r ρ = Chart.r σ → ρ = σ)
    (hbd : ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr)
    (hqs : range qs = Q ∩ J.arc μ) (j : ℕ) :
    ∑ ab ∈ (cellPairs_finite qs j).toFinset, ENNReal.ofReal (Chart.r ab.2 - Chart.r ab.1) ≤
      ENNReal.ofReal (Chart.r J.ρr - Chart.r J.ρl) := by
  have hsub : ∀ c ∈ qs '' Iio j, c ∈ J.arc μ := fun c hc => by
    obtain ⟨k, -, rfl⟩ := hc
    have : qs k ∈ range qs := mem_range_self k
    rw [hqs] at this
    exact this.2
  have hdisj : (↑(cellPairs_finite qs j).toFinset : Set (Slope × Slope)).PairwiseDisjoint
      fun ab => Ioo (Chart.r ab.1) (Chart.r ab.2) := by
    intro ab hab ab' hab' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    have hab1 := (cellPairs_finite qs j).mem_toFinset.1 hab
    have hab2 := (cellPairs_finite qs j).mem_toFinset.1 hab'
    obtain ⟨e1, e2⟩ := cell_unique (S := qs '' Iio j)
      (fun a ha a' ha' h => hinj a (hsub a ha) a' (hsub a' ha') h) hab1.1 hab1.2.1 hab2.1 hab2.2.1
      hab1.2.2.2 hab2.2.2.2 hx.1 hx.2 hx'.1 hx'.2
    exact Prod.ext e1 e2
  have hvol : ∑ ab ∈ (cellPairs_finite qs j).toFinset, MeasureTheory.volume (Ioo (Chart.r ab.1) (Chart.r ab.2)) =
      MeasureTheory.volume (⋃ ab ∈ (cellPairs_finite qs j).toFinset, Ioo (Chart.r ab.1) (Chart.r ab.2)) :=
    (measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo).symm
  calc ∑ ab ∈ (cellPairs_finite qs j).toFinset, ENNReal.ofReal (Chart.r ab.2 - Chart.r ab.1)
      = ∑ ab ∈ (cellPairs_finite qs j).toFinset,
          MeasureTheory.volume (Ioo (Chart.r ab.1) (Chart.r ab.2)) :=
        Finset.sum_congr rfl fun ab _ => (Real.volume_Ioo).symm
    _ = _ := hvol
    _ ≤ MeasureTheory.volume (Ioo (Chart.r J.ρl) (Chart.r J.ρr)) := by
        refine measure_mono ?_
        intro x hx
        simp only [mem_iUnion] at hx
        obtain ⟨ab, hab, hx⟩ := hx
        have hab1 := (cellPairs_finite qs j).mem_toFinset.1 hab
        exact ⟨lt_of_le_of_lt (hbd _ (hsub _ hab1.1)).1 hx.1,
          lt_of_lt_of_le hx.2 (hbd _ (hsub _ hab1.2.1)).2⟩
    _ = ENNReal.ofReal (Chart.r J.ρr - Chart.r J.ρl) := Real.volume_Ioo

/-- A slope of the arc outside `Q` lies strictly between the endpoints of the chart in the order coordinate. -/
theorem r_lt_of_arc_not_mem {μ : PlaneNorm} {J : Chart} {Q : Set Slope}
    (hinj : ∀ ρ ∈ J.arc μ, ∀ σ ∈ J.arc μ, Chart.r ρ = Chart.r σ → ρ = σ)
    (hbd : ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr)
    (hρl : J.ρl ∈ Q ∩ J.arc μ) (hρr : J.ρr ∈ Q ∩ J.arc μ) {ρ : Slope} (hρ : ρ ∈ J.arc μ) (hQρ : ρ ∉ Q) :
    Chart.r J.ρl < Chart.r ρ ∧ Chart.r ρ < Chart.r J.ρr := by
  have hb := hbd ρ hρ
  refine ⟨lt_of_le_of_ne hb.1 fun h => hQρ ?_, lt_of_le_of_ne hb.2 fun h => hQρ ?_⟩
  · have := hinj _ hρl.2 _ hρ h
    rw [← this]
    exact hρl.1
  · have := hinj _ hρ _ hρr.2 h
    rw [this]
    exact hρr.1

/-- The cell count is nondecreasing in `j` as soon as no slope of a bigeodesic lies in `Q`: a bigeodesic through
`e₀` occupying a cell of `Π_i` occupies the cell of `Π_j` containing its slope, which lies inside the old cell. -/
theorem encard_occupiedCells_mono {μ : PlaneNorm} {J : Chart} {qs : ℕ → Slope} {e₀ : Edge}
    (hinj : ∀ ρ ∈ J.arc μ, ∀ σ ∈ J.arc μ, Chart.r ρ = Chart.r σ → ρ = σ)
    (hbd : ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr)
    {Q : Set Slope} (hqs : range qs = Q ∩ J.arc μ) (hq0 : qs 0 = J.ρl) (hq1 : qs 1 = J.ρr) {ω : Config}
    (hnQ : ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q → ∀ ρ : Slope,
      BusemannLinearTo ω (fun n : ℕ => q n) ρ → ρ ∉ Q) {i j : ℕ} (hij : i ≤ j) :
    (occupiedCells μ J qs e₀ i ω).encard ≤ (occupiedCells μ J qs e₀ j ω).encard := by
  have hρl : J.ρl ∈ Q ∩ J.arc μ := by
    have := mem_range_self (f := qs) 0
    rwa [hqs, hq0] at this
  have hρr : J.ρr ∈ Q ∩ J.arc μ := by
    have := mem_range_self (f := qs) 1
    rwa [hqs, hq1] at this
  have hsubi : qs '' Iio i ⊆ qs '' Iio j := image_mono (Iio_subset_Iio hij)
  have hmemS : ∀ c ∈ qs '' Iio j, c ∈ Q ∩ J.arc μ := fun c hc => by
    obtain ⟨k, -, rfl⟩ := hc
    have : qs k ∈ range qs := mem_range_self k
    rwa [hqs] at this
  have hSfin : (qs '' Iio j).Finite := (Set.finite_Iio j).image qs
  have key : ∀ ab ∈ occupiedCells μ J qs e₀ i ω, ∃ cd, cd ∈ occupiedCells μ J qs e₀ j ω ∧
      Chart.r ab.1 ≤ Chart.r cd.1 ∧ Chart.r cd.2 ≤ Chart.r ab.2 := by
    rintro ab ⟨ha, hb, hlt, -, q, hq, hu⟩
    obtain ⟨hq0', hqi, hqb, ρ, hρI, hρ⟩ := mem_Qbi₀.1 hq
    have hi2 : 2 ≤ i := by
      by_contra hlt2
      push Not at hlt2
      obtain ⟨k₁, hk₁, h₁⟩ := ha
      obtain ⟨k₂, hk₂, h₂⟩ := hb
      have hk : k₁ = k₂ := by
        simp only [mem_Iio] at hk₁ hk₂
        omega
      subst hk
      rw [h₁] at h₂
      rw [h₂] at hlt
      exact lt_irrefl _ hlt
    have hl_mem : J.ρl ∈ qs '' Iio j := ⟨0, by simp only [mem_Iio]; omega, hq0⟩
    have hr_mem : J.ρr ∈ qs '' Iio j := ⟨1, by simp only [mem_Iio]; omega, hq1⟩
    have hρQ : ρ ∉ Q := hnQ q hqi hqb ρ hρ
    have hrl := r_lt_of_arc_not_mem hinj hbd hρl hρr hρI.1 hρQ
    obtain ⟨c, hc, d, hd, h1, h2, h3⟩ := exists_cell hSfin hl_mem hr_mem hrl.1 hrl.2
      (fun c hc hcr => hρQ (by
        have := hinj c (hmemS c hc).2 ρ hρI.1 hcr
        rw [← this]
        exact (hmemS c hc).1))
    refine ⟨(c, d), ⟨hc, hd, by linarith, h3, q, ?_, hu⟩, ?_, ?_⟩
    · exact mem_Qbi₀.2 ⟨hq0', hqi, hqb, ρ, ⟨hρI.1, h1, h2⟩, hρ⟩
    · by_contra hlt'
      push Not at hlt'
      exact h3 _ (hsubi ha) ⟨hlt', by linarith [hρI.2.1]⟩
    · by_contra hlt'
      push Not at hlt'
      exact h3 _ (hsubi hb) ⟨by linarith [hρI.2.2], hlt'⟩
  choose! f hf using key
  refine Set.encard_le_encard_of_injOn (f := f) (fun ab hab => (hf ab hab).1) ?_
  intro ab hab ab' hab' hff
  have h1 := hf ab hab
  have h2 := hf ab' hab'
  rw [hff] at h1
  obtain ⟨ha, hb, -, hnc, -⟩ := hab
  obtain ⟨ha', hb', -, hnc', -⟩ := hab'
  have hcd := h2.1.2.2.1
  set x : ℝ := (Chart.r (f ab').1 + Chart.r (f ab').2) / 2 with hx
  obtain ⟨e1, e2⟩ := cell_unique (S := qs '' Iio i)
    (fun a ha a' ha' h => hinj a (hmemS a (hsubi ha)).2 a' (hmemS a' (hsubi ha')).2 h) ha hb ha' hb' hnc hnc'
    (x := x) (by linarith [h1.2.1]) (by linarith [h1.2.2]) (by linarith [h2.2.1]) (by linarith [h2.2.2])
  exact Prod.ext e1 e2

/-- The events `A^{(a,b)}_{e₀}(H₀)` of the cells of `Π_j` are null measurable (they are Borel on a full event). -/
theorem nullMeasurableSet_edgeBinEvent_cells (hF330 : Stmt.F330) {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) {qs : ℕ → Slope} (hqs : range qs = Q ∩ J.arc μ) (j : ℕ) :
    ∀ ab ∈ (cellPairs_finite qs j).toFinset,
      NullMeasurableSet (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2)) P := by
  obtain ⟨Ω₁, hΩ₁m, hΩ₁, hbin⟩ := hF330 P hP hμ hQ hC hJ hc
  have hmemQ : ∀ c ∈ qs '' Iio j, c ∈ Q ∩ J.arc μ := fun c hc => by
    obtain ⟨k, -, rfl⟩ := hc
    have : qs k ∈ range qs := mem_range_self k
    rwa [hqs] at this
  intro ab hab
  have hab' := (cellPairs_finite qs j).mem_toFinset.1 hab
  have hrat : IsRationalBin μ Q J ab.1 ab.2 :=
    ⟨(hmemQ _ hab'.1).1, (hmemQ _ hab'.1).2, (hmemQ _ hab'.2.1).1, (hmemQ _ hab'.2.1).2, hab'.2.2.1⟩
  have hm := (hbin H₀ hH₀ e₀ h0 ab.1 ab.2 hrat).nullMeasurableSet (μ := P)
  refine hm.congr ?_
  filter_upwards [hΩ₁] with ω hω
  exact propext ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩

/-- The heavy-edge count is a.e. measurable once it is a.e. the supremum of the cell counts. -/
theorem aemeasurable_heavyEdgeCount (hF330 : Stmt.F330) (hF338 : Stmt.F338) {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex)) :
    AEMeasurable (heavyEdgeCount μ C J t₀ H₀ e₀) P := by
  have hρl : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hρr : J.ρr ∈ Q ∩ J.arc μ := ⟨hJ.2.1, hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  obtain ⟨qs, hqs, hq0, hq1⟩ := exists_enumeration hQ.2.1 hρl hρr
  have h338 := hF338 P hP hμ hQ hC hJ hc hH₀ h0 hqs hq0 hq1
  have hmeas : ∀ j : ℕ, AEMeasurable (fun ω => (heavyConeEvent C J t₀ H₀ e₀).indicator
      (fun ω' : Config => (((occupiedCells μ J qs e₀ j ω').encard : ℕ∞) : ℝ≥0∞)) ω) P := by
    intro j
    simp only [indicator_encard_occupiedCells]
    exact Finset.aemeasurable_fun_sum _ fun ab hab => aemeasurable_const.indicator₀
      (nullMeasurableSet_edgeBinEvent_cells hF330 hP hμ hQ hC hJ hc hH₀ h0 hqs j ab hab)
  exact (AEMeasurable.iSup hmeas).congr (h338.mono fun ω h => h.symm)

end MultiplicityAux

open MultiplicityAux

/-- **The expected heavy-edge count**: `E[N_{e₀}(H₀)] ≤ ℓ(H₀ + 2)(r ρ_r - r ρ_ℓ)/δ₀²`.
Extra input: almost surely no bigeodesic slope lies in `Q`, which makes the cell counts monotone. -/
theorem Route.F339 (hF330 : Stmt.F330) (hF337 : Stmt.F337) (hF338 : Stmt.F338) (hF231 : Stmt.F231)
    (hF138 : Stmt.F138) : Stmt.F339 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ e₀ h0
  obtain ⟨hinj, hbd⟩ := chartR_injOn_and_bounds hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hρl : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hρr : J.ρr ∈ Q ∩ J.arc μ := ⟨hJ.2.1, hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  obtain ⟨qs, hqs, hq0, hq1⟩ := exists_enumeration hQ.2.1 hρl hρr
  have h338 := hF338 P hP hμ hQ hC hJ hc hH₀ h0 hqs hq0 hq1
  have h138 := hF138 P hP hμ hQ
  have hmemQ : ∀ j, ∀ c ∈ qs '' Iio j, c ∈ Q ∩ J.arc μ := fun j c hc => by
    obtain ⟨k, -, rfl⟩ := hc
    have : qs k ∈ range qs := mem_range_self k
    rwa [hqs] at this
  have hnull := nullMeasurableSet_edgeBinEvent_cells hF330 hP hμ hQ hC hJ hc hH₀ h0 hqs
  set f : ℕ → Config → ℝ≥0∞ := fun j ω => (heavyConeEvent C J t₀ H₀ e₀).indicator
    (fun ω' : Config => (((occupiedCells μ J qs e₀ j ω').encard : ℕ∞) : ℝ≥0∞)) ω with hf
  have hfsum : ∀ j, f j = fun ω => ∑ ab ∈ (cellPairs_finite qs j).toFinset,
      (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2)).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    fun j => funext fun ω => indicator_encard_occupiedCells μ C J qs t₀ H₀ e₀ j ω
  have hmeas : ∀ j, AEMeasurable (f j) P := by
    intro j
    rw [hfsum j]
    exact Finset.aemeasurable_fun_sum _ fun ab hab => aemeasurable_const.indicator₀ (hnull j ab hab)
  have hmono : ∀ᵐ ω ∂P, Monotone fun j => f j ω := by
    filter_upwards [h138] with ω hω
    intro i j hij
    by_cases hH : ω ∈ heavyConeEvent C J t₀ H₀ e₀
    · simp only [hf, Set.indicator_of_mem hH]
      exact ENat.toENNReal_le.2 (encard_occupiedCells_mono hinj hbd hqs hq0 hq1
        (fun q hqi hqb ρ hlin hQρ => (hω q hqi hqb ρ hlin).1.2 (Or.inr hQρ)) hij)
    · simp only [hf, Set.indicator_of_notMem hH]
      exact le_rfl
  have h338' : ∀ᵐ ω ∂P, heavyEdgeCount μ C J t₀ H₀ e₀ ω = ⨆ j, f j ω := h338
  have hK : (0 : ℝ) ≤ (ell (H₀ + 2) : ℝ) / δ₀ ^ 2 := by positivity
  have hbound : ∀ j, ∫⁻ ω, f j ω ∂P ≤
      ENNReal.ofReal ((ell (H₀ + 2) : ℝ) * (Chart.r J.ρr - Chart.r J.ρl) / δ₀ ^ 2) := by
    intro j
    rw [hfsum j, lintegral_finsetSum' _ fun ab hab => aemeasurable_const.indicator₀ (hnull j ab hab)]
    calc ∑ ab ∈ (cellPairs_finite qs j).toFinset,
          ∫⁻ ω, (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2)).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
        = ∑ ab ∈ (cellPairs_finite qs j).toFinset,
            P (edgeBinEvent C J t₀ H₀ e₀ (J.openBin μ ab.1 ab.2)) :=
          Finset.sum_congr rfl fun ab hab => by
            rw [lintegral_indicator_const₀ (hnull j ab hab), one_mul]
      _ ≤ ∑ ab ∈ (cellPairs_finite qs j).toFinset,
            ENNReal.ofReal ((ell (H₀ + 2) : ℝ) / δ₀ ^ 2) * ENNReal.ofReal (Chart.r ab.2 - Chart.r ab.1) := by
          refine Finset.sum_le_sum fun ab hab => ?_
          have hab' := (cellPairs_finite qs j).mem_toFinset.1 hab
          have hrat : IsRationalBin μ Q J ab.1 ab.2 :=
            ⟨(hmemQ j _ hab'.1).1, (hmemQ j _ hab'.1).2, (hmemQ j _ hab'.2.1).1, (hmemQ j _ hab'.2.1).2,
              hab'.2.2.1⟩
          refine (hF337 P hP hμ hQ hC hJ hc hrat hH₀ h0).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul hK]
          congr 1
          ring
      _ = ENNReal.ofReal ((ell (H₀ + 2) : ℝ) / δ₀ ^ 2) *
            ∑ ab ∈ (cellPairs_finite qs j).toFinset, ENNReal.ofReal (Chart.r ab.2 - Chart.r ab.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ((ell (H₀ + 2) : ℝ) / δ₀ ^ 2) * ENNReal.ofReal (Chart.r J.ρr - Chart.r J.ρl) :=
          mul_le_mul_right (sum_ofReal_cellPairs_le hinj hbd hqs j) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul hK]
          congr 1
          ring
  calc ∫⁻ ω, heavyEdgeCount μ C J t₀ H₀ e₀ ω ∂P = ∫⁻ ω, ⨆ j, f j ω ∂P := lintegral_congr_ae h338'
    _ = ⨆ j, ∫⁻ ω, f j ω ∂P := lintegral_iSup' hmeas hmono
    _ ≤ _ := iSup_le hbound

end AhlbergHoffman.A2.PartF
