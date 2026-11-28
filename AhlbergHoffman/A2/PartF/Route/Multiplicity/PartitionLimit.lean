/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux3

/-!
# The heavy-edge count is the limit of the occupied-cell counts

For the `Q`-exhaustion partitions `Π_j` of `J` (cut points `qs 0, …, qs (j - 1)`), let `N_j(ω)` be the number of cells
`(a, b)` of `Π_j` carrying a bigeodesic `q ∈ Qbi_{0,(a,b)_J}(ω)` through `e₀`.

* `N_j ≤ N`: distinct cells have disjoint open bins, so choosing a slope in each occupied bin gives an injection of
  the occupied cells into `slopesThroughEdge` (the slope of a bigeodesic through `e₀`, re-indexed to pass through `0`,
  lies in `int(J)` since `r` is injective on the arc with range `[r ρ_ℓ, r ρ_r]`).
* `N ≤ sup_j N_j`: almost surely every slope of `slopesThroughEdge` is smooth, so it is not in `Q` and is
  accumulated from both sides in `Q ∩ J`; for a finite set of such slopes some `j` separates them by cut
  points, and each slope lies in the cell containing it, which is occupied by its own bigeodesic.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-! ### The order coordinate on the arc -/

/-- From the homeomorphism of the horizontal coordinate: `r` is injective on the arc and the arc maps into `[r ρ_ℓ, r ρ_r]`. -/
theorem chartR_injOn_and_bounds (hF231 : Stmt.F231) {μ : PlaneNorm} {J : Chart} (h1 : IsSupporting μ J.ρl)
    (h2 : IsSupporting μ J.ρr) (hC1 : J.C1 μ) :
    (∀ ρ ∈ J.arc μ, ∀ σ ∈ J.arc μ, Chart.r ρ = Chart.r σ → ρ = σ) ∧
      ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr := by
  obtain ⟨h, hh⟩ := hF231 h1 h2 hC1
  refine ⟨fun ρ hρ σ hσ hr => ?_, fun ρ hρ => ?_⟩
  · have hsub : (⟨ρ, hρ⟩ : J.arc μ) = ⟨σ, hσ⟩ :=
      h.injective (Subtype.ext (by rw [hh ⟨ρ, hρ⟩, hh ⟨σ, hσ⟩]; exact hr))
    exact congrArg Subtype.val hsub
  · have hmem := (h ⟨ρ, hρ⟩).2
    rw [hh ⟨ρ, hρ⟩] at hmem
    exact hmem

/-- A slope of the arc strictly between two slopes of the arc in the order coordinate is in `int(J)`. -/
theorem mem_int_of_between {μ : PlaneNorm} {J : Chart}
    (hbd : ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr) {a b ρ : Slope}
    (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ) (hρ : ρ ∈ J.arc μ) (har : Chart.r a < Chart.r ρ)
    (hrb : Chart.r ρ < Chart.r b) : ρ ∈ J.int μ := by
  obtain ⟨hs, hcases⟩ := hρ
  rcases hcases with h | h | h
  · rw [h] at har
    linarith [(hbd a ha).1]
  · rw [h] at hrb
    linarith [(hbd b hb).2]
  · exact ⟨hs, h⟩

/-! ### Cells of a finite cut set -/

/-- Two cells of a finite cut set `S` (consecutive cut points) whose open `r`-intervals both contain `x` coincide. -/
theorem cell_unique {S : Set Slope} (hinj : ∀ a ∈ S, ∀ a' ∈ S, Chart.r a = Chart.r a' → a = a')
    {a b a' b' : Slope} {x : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ha' : a' ∈ S) (hb' : b' ∈ S)
    (hnc : ∀ c ∈ S, ¬ (Chart.r a < Chart.r c ∧ Chart.r c < Chart.r b))
    (hnc' : ∀ c ∈ S, ¬ (Chart.r a' < Chart.r c ∧ Chart.r c < Chart.r b'))
    (h1 : Chart.r a < x) (h2 : x < Chart.r b) (h1' : Chart.r a' < x) (h2' : x < Chart.r b') :
    a = a' ∧ b = b' := by
  refine ⟨hinj a ha a' ha' ?_, hinj b hb b' hb' ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hnc a' ha' ⟨h, by linarith⟩
    · exact hnc' a ha ⟨h, by linarith⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hnc' b hb ⟨by linarith, h⟩
    · exact hnc b' hb' ⟨by linarith, h⟩

/-- A point `x` of the order coordinate, strictly between two cut points and not a cut point, lies in the open
interval of a cell of the finite cut set. -/
theorem exists_cell {S : Set Slope} (hS : S.Finite) {x : ℝ} {a₀ b₀ : Slope} (ha₀ : a₀ ∈ S) (hb₀ : b₀ ∈ S)
    (h1 : Chart.r a₀ < x) (h2 : x < Chart.r b₀) (hx : ∀ c ∈ S, Chart.r c ≠ x) :
    ∃ a ∈ S, ∃ b ∈ S, Chart.r a < x ∧ x < Chart.r b ∧
      ∀ c ∈ S, ¬ (Chart.r a < Chart.r c ∧ Chart.r c < Chart.r b) := by
  obtain ⟨a, ⟨haS, hax⟩, hamax⟩ := Set.exists_max_image {c | c ∈ S ∧ Chart.r c < x} Chart.r
    (hS.subset fun c hc => hc.1) ⟨a₀, ha₀, h1⟩
  obtain ⟨b, ⟨hbS, hbx⟩, hbmin⟩ := Set.exists_min_image {c | c ∈ S ∧ x < Chart.r c} Chart.r
    (hS.subset fun c hc => hc.1) ⟨b₀, hb₀, h2⟩
  refine ⟨a, haS, b, hbS, hax, hbx, fun c hc ⟨hc1, hc2⟩ => ?_⟩
  rcases lt_or_gt_of_ne (hx c hc) with h | h
  · exact absurd (hamax c ⟨hc, h⟩) (not_le.2 hc1)
  · exact absurd (hbmin c ⟨hc, h⟩) (not_le.2 hc2)

/-! ### Re-indexing a bigeodesic through an edge at `0` -/

/-- A bigeodesic through an edge `e₀ ∋ 0` can be re-indexed to pass through `0` at time `0`; its forward ray is
a re-indexing of a tail or an extension of the original, hence Busemann-linear to the same slope. -/
theorem exists_reindex_zero {ω : Config} {e₀ : Edge} (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    {q : ℤ → Vertex} (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (hu : UsesEdge q e₀)
    {ρ : Slope} (hlin : BusemannLinearTo ω (fun n : ℕ => q n) ρ) :
    ∃ q' : ℤ → Vertex, q' 0 = 0 ∧ Function.Injective q' ∧ IsBigeodesic ω q' ∧ UsesEdge q' e₀ ∧
      BusemannLinearTo ω (fun n : ℕ => q' n) ρ := by
  obtain ⟨n, hn⟩ := hu
  have hmem : (0 : Vertex) ∈ s(q n, q (n + 1)) := by rw [hn]; exact h0
  rw [Sym2.mem_iff] at hmem
  rcases hmem with h | h
  · refine ⟨fun k => q (k + n), by simpa using h.symm, Bigeo.Part2.injective_shift hinj n,
      Bigeo.Part2.isBigeodesic_shift hbi n, ⟨0, ?_⟩, ?_⟩
    · simpa [add_comm] using hn
    · exact (Bigeo.Part2.blt_upperArm_shift_iff (g := q) (c := n)).2 hlin
  · refine ⟨fun k => q (k + (n + 1)), by simpa using h.symm, Bigeo.Part2.injective_shift hinj (n + 1),
      Bigeo.Part2.isBigeodesic_shift hbi (n + 1), ⟨-1, ?_⟩, ?_⟩
    · have e1 : (-1 : ℤ) + (n + 1) = n := by ring
      have e2 : (-1 + 1 : ℤ) + (n + 1) = n + 1 := by ring
      simp only [e1, e2]
      exact hn
    · exact (Bigeo.Part2.blt_upperArm_shift_iff (g := q) (c := n + 1)).2 hlin

/-! ### The occupied cells of the partition `Π_j` -/

/-- The occupied cells of `Π_j` (the set whose cardinality is `N_j(ω)` on the heavy event of the statement). -/
def occupiedCells (μ : PlaneNorm) (J : Chart) (qs : ℕ → Slope) (e₀ : Edge) (j : ℕ) (ω : Config) :
    Set (Slope × Slope) :=
  {ab : Slope × Slope | ab.1 ∈ qs '' Iio j ∧ ab.2 ∈ qs '' Iio j ∧ Chart.r ab.1 < Chart.r ab.2 ∧
    (∀ c ∈ qs '' Iio j, ¬ (Chart.r ab.1 < Chart.r c ∧ Chart.r c < Chart.r ab.2)) ∧
    ∃ q ∈ Qbi₀ ω 0 (J.openBin μ ab.1 ab.2), UsesEdge q e₀}

/-- `N_j ≤ N`: the occupied cells inject into the slopes through `e₀`. -/
theorem encard_occupiedCells_le {μ : PlaneNorm} {J : Chart} {qs : ℕ → Slope} {e₀ : Edge}
    (hinj : ∀ ρ ∈ J.arc μ, ∀ σ ∈ J.arc μ, Chart.r ρ = Chart.r σ → ρ = σ)
    (hbd : ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr)
    {Q : Set Slope} (hqs : range qs = Q ∩ J.arc μ) (j : ℕ) (ω : Config) :
    (occupiedCells μ J qs e₀ j ω).encard ≤ (slopesThroughEdge μ J ω e₀).encard := by
  have hsub : ∀ c ∈ qs '' Iio j, c ∈ J.arc μ := fun c hc => by
    obtain ⟨k, -, rfl⟩ := hc
    have : qs k ∈ range qs := mem_range_self k
    rw [hqs] at this
    exact this.2
  have key : ∀ ab ∈ occupiedCells μ J qs e₀ j ω, ∃ ρ, ρ ∈ J.openBin μ ab.1 ab.2 ∧
      ρ ∈ slopesThroughEdge μ J ω e₀ := by
    rintro ab ⟨ha, hb, -, -, q, hq, hu⟩
    obtain ⟨hq0, hqi, hqb, ⟨ρ, hρI, hρ⟩⟩ := mem_Qbi₀.1 hq
    exact ⟨ρ, hρI, mem_int_of_between hbd (hsub _ ha) (hsub _ hb) hρI.1 hρI.2.1 hρI.2.2, q, hqi, hqb, hu, hρ⟩
  choose! f hf using key
  refine Set.encard_le_encard_of_injOn (f := f) (fun ab hab => (hf ab hab).2) ?_
  intro ab hab ab' hab' hff
  have h1 := (hf ab hab).1
  have h2 := (hf ab' hab').1
  rw [hff] at h1
  obtain ⟨ha, hb, -, hnc, -⟩ := hab
  obtain ⟨ha', hb', -, hnc', -⟩ := hab'
  obtain ⟨e1, e2⟩ := cell_unique (S := qs '' Iio j)
    (fun a ha a' ha' h => hinj a (hsub a ha) a' (hsub a' ha') h) ha hb ha' hb' hnc hnc'
    h1.2.1 h1.2.2 h2.2.1 h2.2.2
  exact Prod.ext e1 e2

/-- `N ≤ sup_j N_j` for a finite set of smooth slopes through `e₀` accumulated from the right in `Q ∩ J`: a large
`j` separates them by cut points, and each lies in its own occupied cell. -/
theorem exists_encard_le_occupiedCells {μ : PlaneNorm} {J : Chart} {qs : ℕ → Slope} {e₀ : Edge}
    (h0 : (0 : Vertex) ∈ (e₀ : Sym2 Vertex))
    (hinj : ∀ ρ ∈ J.arc μ, ∀ σ ∈ J.arc μ, Chart.r ρ = Chart.r σ → ρ = σ)
    (hbd : ∀ ρ ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r ρ ∧ Chart.r ρ ≤ Chart.r J.ρr)
    {Q : Set Slope} (hqs : range qs = Q ∩ J.arc μ) (hq0 : qs 0 = J.ρl) (hq1 : qs 1 = J.ρr)
    {ω : Config} {F : Set Slope} (hF : F.Finite)
    (hFS : ∀ ρ ∈ F, ρ ∈ slopesThroughEdge μ J ω e₀ ∧ ρ ∉ Q ∧
      ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε) :
    ∃ j, F.encard ≤ (occupiedCells μ J qs e₀ j ω).encard := by
  have hρl : J.ρl ∈ Q ∩ J.arc μ := by
    have := mem_range_self (f := qs) 0
    rwa [hqs, hq0] at this
  have hρr : J.ρr ∈ Q ∩ J.arc μ := by
    have := mem_range_self (f := qs) 1
    rwa [hqs, hq1] at this
  have hFarc : ∀ ρ ∈ F, ρ ∈ J.arc μ := fun ρ hρ => Chart.int_subset_arc μ J (hFS ρ hρ).1.1
  have hFlt : ∀ ρ ∈ F, Chart.r J.ρl < Chart.r ρ ∧ Chart.r ρ < Chart.r J.ρr := by
    intro ρ hρ
    have hb := hbd ρ (hFarc ρ hρ)
    refine ⟨lt_of_le_of_ne hb.1 fun h => (hFS ρ hρ).2.1 ?_, lt_of_le_of_ne hb.2 fun h => (hFS ρ hρ).2.1 ?_⟩
    · have := hinj _ hρl.2 _ (hFarc ρ hρ) h
      rw [← this]
      exact hρl.1
    · have := hinj _ (hFarc ρ hρ) _ hρr.2 h
      rw [this]
      exact hρr.1
  have hsep : ∀ᶠ j in atTop, ∀ p ∈ F ×ˢ F, Chart.r p.1 < Chart.r p.2 →
      ∃ c ∈ qs '' Iio j, Chart.r p.1 < Chart.r c ∧ Chart.r c < Chart.r p.2 := by
    rw [eventually_all_finite (hF.prod hF)]
    rintro ⟨ρ, σ⟩ ⟨hρ, hσ⟩
    by_cases hlt : Chart.r ρ < Chart.r σ
    · obtain ⟨c, hcQ, hc1, hc2⟩ := (hFS ρ hρ).2.2 (Chart.r σ - Chart.r ρ) (by linarith)
      have hcr : c ∈ range qs := by
        rw [hqs]
        exact hcQ
      obtain ⟨k, rfl⟩ := hcr
      filter_upwards [eventually_gt_atTop k] with j hj _
      exact ⟨qs k, ⟨k, hj, rfl⟩, hc1, by linarith⟩
    · exact Eventually.of_forall fun _ h => absurd h hlt
  obtain ⟨j, hsepj, hj2⟩ := (hsep.and (eventually_ge_atTop 2)).exists
  refine ⟨j, ?_⟩
  have hSfin : (qs '' Iio j).Finite := (Set.finite_Iio j).image qs
  have hmemS : ∀ c ∈ qs '' Iio j, c ∈ Q ∩ J.arc μ := fun c hc => by
    obtain ⟨k, -, rfl⟩ := hc
    have : qs k ∈ range qs := mem_range_self k
    rwa [hqs] at this
  have hl_mem : J.ρl ∈ qs '' Iio j := ⟨0, by simp only [mem_Iio]; omega, hq0⟩
  have hr_mem : J.ρr ∈ qs '' Iio j := ⟨1, by simp only [mem_Iio]; omega, hq1⟩
  have hcell : ∀ ρ ∈ F, ∃ ab : Slope × Slope, ab.1 ∈ qs '' Iio j ∧ ab.2 ∈ qs '' Iio j ∧
      Chart.r ab.1 < Chart.r ρ ∧ Chart.r ρ < Chart.r ab.2 ∧
      ∀ c ∈ qs '' Iio j, ¬ (Chart.r ab.1 < Chart.r c ∧ Chart.r c < Chart.r ab.2) := by
    intro ρ hρ
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := exists_cell hSfin hl_mem hr_mem (hFlt ρ hρ).1 (hFlt ρ hρ).2
      (fun c hc hcr => (hFS ρ hρ).2.1 (by
        have := hinj c (hmemS c hc).2 ρ (hFarc ρ hρ) hcr
        rw [← this]
        exact (hmemS c hc).1))
    exact ⟨(a, b), ha, hb, h1, h2, h3⟩
  choose! g hg1 hg2 hg3 hg4 hg5 using hcell
  have hocc : ∀ ρ ∈ F, g ρ ∈ occupiedCells μ J qs e₀ j ω := by
    intro ρ hρ
    refine ⟨hg1 ρ hρ, hg2 ρ hρ, by linarith [hg3 ρ hρ, hg4 ρ hρ], hg5 ρ hρ, ?_⟩
    obtain ⟨-, q, hqi, hqb, hu, hlin⟩ := (hFS ρ hρ).1
    obtain ⟨q', hq'0, hq'i, hq'b, hq'u, hq'lin⟩ := exists_reindex_zero h0 hqi hqb hu hlin
    exact ⟨q', mem_Qbi₀.2 ⟨hq'0, hq'i, hq'b, ρ, ⟨hFarc ρ hρ, hg3 ρ hρ, hg4 ρ hρ⟩, hq'lin⟩, hq'u⟩
  have hinjOn : Set.InjOn g F := by
    intro ρ hρ σ hσ hgg
    by_contra hne
    have hrne : Chart.r ρ ≠ Chart.r σ := fun h => hne (hinj ρ (hFarc ρ hρ) σ (hFarc σ hσ) h)
    rcases lt_or_gt_of_ne hrne with hlt | hlt
    · obtain ⟨c, hc, hc1, hc2⟩ := hsepj (ρ, σ) ⟨hρ, hσ⟩ hlt
      refine hg5 ρ hρ c hc ⟨by linarith [hg3 ρ hρ], ?_⟩
      have := hg4 σ hσ
      rw [← hgg] at this
      linarith
    · obtain ⟨c, hc, hc1, hc2⟩ := hsepj (σ, ρ) ⟨hσ, hρ⟩ hlt
      refine hg5 σ hσ c hc ⟨by linarith [hg3 σ hσ], ?_⟩
      have := hg4 ρ hρ
      rw [hgg] at this
      linarith
  calc F.encard = (g '' F).encard := hinjOn.encard_image.symm
    _ ≤ _ := Set.encard_le_encard (by
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hocc ρ hρ)

end MultiplicityAux

open MultiplicityAux

/-- **The heavy-edge count is the limit of the cell counts**: `N_{e₀}(H₀; ω)` is the supremum of the
occupied-cell counts of the `Q`-exhaustion partitions, almost surely. -/
theorem Route.F338 (hF138 : Stmt.F138) (hF213 : Stmt.F213) (hF231 : Stmt.F231) : Stmt.F338 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ e₀ h0 qs hqs hq0 hq1
  obtain ⟨hinj, hbd⟩ := chartR_injOn_and_bounds hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1
  filter_upwards [hF138 P hP hμ hQ] with ω hω
  change heavyEdgeCount μ C J t₀ H₀ e₀ ω = ⨆ j : ℕ, (heavyConeEvent C J t₀ H₀ e₀).indicator
    (fun ω' : Config => (((occupiedCells μ J qs e₀ j ω').encard : ℕ∞) : ℝ≥0∞)) ω
  by_cases hωH : ω ∈ heavyConeEvent C J t₀ H₀ e₀
  · simp only [heavyEdgeCount, Set.indicator_of_mem hωH]
    have hFS : ∀ ρ ∈ slopesThroughEdge μ J ω e₀, ρ ∈ slopesThroughEdge μ J ω e₀ ∧ ρ ∉ Q ∧
        ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε := by
      intro ρ hρ
      obtain ⟨hρint, q, hqi, hqb, hu, hlin⟩ := hρ
      have hsm := (hω q hqi hqb ρ hlin).1
      exact ⟨⟨hρint, q, hqi, hqb, hu, hlin⟩, fun hQρ => hsm.2 (Or.inr hQρ),
        (hacc ⟨hsm, hρint⟩).2.2.2⟩
    refine le_antisymm ?_ (iSup_le fun j => ENat.toENNReal_le.2 (encard_occupiedCells_le hinj hbd hqs j ω))
    have hbound : ∀ F : Set Slope, F ⊆ slopesThroughEdge μ J ω e₀ → F.Finite →
        (((F.encard : ℕ∞)) : ℝ≥0∞) ≤ ⨆ j : ℕ, (((occupiedCells μ J qs e₀ j ω).encard : ℕ∞) : ℝ≥0∞) := by
      intro F hFsub hFfin
      obtain ⟨j, hj⟩ := exists_encard_le_occupiedCells h0 hinj hbd hqs hq0 hq1 hFfin
        (fun ρ hρ => hFS ρ (hFsub hρ))
      exact (ENat.toENNReal_le.2 hj).trans
        (le_iSup (fun j : ℕ => (((occupiedCells μ J qs e₀ j ω).encard : ℕ∞) : ℝ≥0∞)) j)
    by_cases hfin : (slopesThroughEdge μ J ω e₀).Finite
    · exact hbound _ subset_rfl hfin
    · have hinf : (slopesThroughEdge μ J ω e₀).Infinite := hfin
      rw [hinf.encard_eq, ENat.toENNReal_top]
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      obtain ⟨t, hts, htc⟩ := hinf.exists_subset_card_eq n
      have := hbound (t : Set Slope) hts t.finite_toSet
      rw [Set.encard_coe_eq_coe_finsetCard, htc] at this
      exact absurd (by simpa using this) (not_le.2 hn)
  · simp [heavyEdgeCount, Set.indicator_of_notMem hωH]

end AhlbergHoffman.A2.PartF
