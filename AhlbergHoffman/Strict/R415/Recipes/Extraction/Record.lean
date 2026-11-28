/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P7.Links.MatchedCounts

/-! # The extraction record and its retained piece data

A `Record` lists the RETAINED pieces of one extraction in chronological
order (the removed halo set `R` is already discarded), their normalized
costs `c_i^cost`, the selected link positions `(column, row)` of the regular
pieces, the charged tunnel saving `Y_{z_i,t_i}` and the local cut error
`E_{z_i}`, and the column interval `𝒥_n = range columns` with its omitted
columns and the held selected rows.

`Record.Spec` is the measure-free list of clauses read by the capped estimates. Its
consumer `Record.pieceData_clauses` turns a record into the `P7.PieceData` of H4 and
proves every numerical H4 clause except the tail domination, given that the
realization lies outside the two row-deviation events.
No probability space occurs in `Spec`; the row events are evaluated on any
measure, in the application `I.Q F` on `I.Ω`.
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The retained output of one extraction. -/
structure Record where
  /-- Number of retained pieces, `m_N - |R|`. -/
  k : ℕ
  /-- The regular retained pieces `𝒢`; the others form `ℐ`. -/
  regular : Finset (Fin k)
  /-- Normalized piece costs `c_i^cost`. -/
  cost : Fin k → ℝ
  /-- Selected link positions `(column, row)` of each piece, chronologically. -/
  links : Fin k → List (ℕ × ℤ)
  /-- Charged tunnel saving `Y_{z_i,t_i}`. -/
  tunnel : Fin k → ℝ
  /-- Local cut-error sum `E_{z_i}` at the piece center. -/
  cutError : Fin k → ℝ
  /-- `j_n`, so that `𝒥_n = range columns`. -/
  columns : ℕ
  /-- Columns of `𝒥_n` carrying no selected link. -/
  omitted : Finset ℕ
  /-- Selected rows, held across omitted columns. -/
  row : ℕ → ℤ

namespace Record

variable (E : Record)

/-- The chronological link list `ℒ`. -/
def allLinks : List (ℕ × ℤ) := (List.finRange E.k).flatMap E.links

/-- The measure-free clauses of the extraction used by the capped
estimates: at most `q` links per piece, the unclipped
comparison `c_i^cost ≥ ∑ X/β` on regular pieces for the link values `x`, the
charged-tunnel bound, the retained cost and irregular counts, and the column
and row bounds. The row tolerances `δ, η` and the
first-row exponent `d` are those of `P4.RowBad`. -/
structure Spec (x : ℕ → ℤ → ℝ) (q : ℕ) (costBound irregularBound δ η d : ℝ) : Prop where
  links_length : ∀ i, (E.links i).length ≤ q
  unclipped : ∀ i ∈ E.regular, ((E.links i).map fun l => x l.1 l.2).sum ≤ E.cost i
  tunnel : ∀ i, -(E.tunnel i + E.cutError i) ≤ E.cost i
  tunnel_nonneg : ∀ i, 0 ≤ E.tunnel i
  cutError_nonneg : ∀ i, 0 ≤ E.cutError i
  cost_sum : ∑ i, E.cost i ≤ costBound
  irregular_card : ((univ \ E.regular).card : ℝ) ≤ irregularBound
  columns_increasing : (E.allLinks.map Prod.fst).Pairwise (· < ·)
  columns_eq : (E.allLinks.map Prod.fst).toFinset = range E.columns \ E.omitted
  rows_eq : ∀ l ∈ E.allLinks, l.2 = E.row l.1
  omitted_subset : E.omitted ⊆ range E.columns
  omitted_card : (E.omitted.card : ℝ) ≤ η * E.columns
  variation : (P4.rowVariation E.columns E.row : ℝ) ≤ δ * E.columns
  first_row : ((E.row 0).natAbs : ℝ) ≤ (E.columns : ℝ) ^ d

/-- The retained piece data with link values `x` at the selected positions. -/
def toPieceData (x : ℕ → ℤ → ℝ) : P7.PieceData E.k where
  regular := (E.regular : Set (Fin E.k))
  links i := (E.links i).map fun l => x l.1 l.2
  cost := E.cost
  tunnel := E.tunnel
  cutError := E.cutError

theorem sum_flatMap_map {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

/-- Sums over the pieces are sums over the chronological list `ℒ`. -/
theorem sum_links_eq (f : ℕ × ℤ → ℝ) :
    (∑ i, ((E.links i).map f).sum) = (E.allLinks.map f).sum := by
  rw [allLinks, sum_flatMap_map, Fin.sum_univ_def]

theorem columns_nodup {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) : (E.allLinks.map Prod.fst).Nodup :=
  h.columns_increasing.imp (fun hab => ne_of_lt hab)

/-- On the selected positions, a function of the link is a function of its column. -/
theorem sum_allLinks_eq {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) (F : ℕ → ℤ → ℝ) :
    (E.allLinks.map fun l => F l.1 l.2) =
      (E.allLinks.map Prod.fst).map fun c => F c (E.row c) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp_apply, h.rows_eq l hl]

theorem sum_links_eq_columns {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) (F : ℕ → ℤ → ℝ) :
    (∑ i, ((E.links i).map fun l => F l.1 l.2).sum) =
      ∑ c ∈ range E.columns \ E.omitted, F c (E.row c) := by
  rw [E.sum_links_eq, E.sum_allLinks_eq h, ← h.columns_eq,
    List.sum_toFinset _ (E.columns_nodup h)]

theorem linkCount_toPieceData {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) :
    (E.toPieceData x).linkCount = (range E.columns \ E.omitted).card := by
  have hc := E.sum_links_eq_columns h (fun _ _ => 1)
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, sum_const] at hc
  change ∑ i, ((E.links i).map fun l => x l.1 l.2).length = _
  simp only [List.length_map]
  exact_mod_cast hc

theorem card_columns_sub_omitted (hO : E.omitted ⊆ range E.columns) :
    ((range E.columns \ E.omitted).card : ℝ) = E.columns - E.omitted.card := by
  rw [card_sdiff_of_subset hO, card_range, Nat.cast_sub]
  · exact (card_le_card hO).trans (card_range _).le

theorem valid_toPieceData {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) : (E.toPieceData x).Valid q := by
  refine ⟨fun i => ?_, fun i hi => h.unclipped i (by exact_mod_cast hi), h.tunnel,
    h.tunnel_nonneg, h.cutError_nonneg⟩
  change ((E.links i).map fun l => x l.1 l.2).length ≤ q
  rw [List.length_map]
  exact h.links_length i

theorem totalCost_toPieceData {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) : (E.toPieceData x).totalCost ≤ cb :=
  h.cost_sum

theorem irregularCount_toPieceData {x : ℕ → ℤ → ℝ} {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec x q cb ib δ η d) : ((E.toPieceData x).irregularCount : ℝ) ≤ ib := by
  unfold P7.PieceData.irregularCount
  convert h.irregular_card using 3
  ext i
  simp only [toPieceData, mem_filter, mem_univ, true_and, mem_sdiff, Finset.mem_coe]

/-- The selected list represents a row inventory in the sense of P7, for the
row field `W` at the realization `ω` whose values are the link values `x`. -/
theorem representsRow {Ω : Type*} (W : ℕ → ℕ → ℤ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {q : ℕ} {cb ib δ η d : ℝ}
    (h : E.Spec (fun c r => W n c r ω) q cb ib δ η d) :
    P7.RepresentsRow (E.toPieceData fun c r => W n c r ω) W E.columns n E.row E.omitted ω := by
  refine ⟨E.linkCount_toPieceData h, fun f => ?_⟩
  change (∑ i, (((E.links i).map fun l => W n l.1 l.2 ω).map f).sum) = _
  simp only [List.map_map]
  exact E.sum_links_eq_columns h (fun c r => f (W n c r ω))

/-- **The H4 clauses from one record.**
Outside the two row-deviation events for the clipped values and for the
negative indicators at level `M`, with stationary means `m` and `p`, the
retained piece data satisfy the capped-sum lower bound and the exceptional
count used by `P7.matched_cap_of_row_extractions`. -/
theorem pieceData_clauses {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (W : ℕ → ℕ → ℤ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {q : ℕ} {cb ib δ η ε d M m p P a₀N CN ν rowErr : ℝ}
    (h : E.Spec (fun c r => W n c r ω) q cb ib δ η d)
    (hclip : ω ∉ P4.RowBad Q (fun n i j ω => P7.clip M M (W n i j ω)) E.columns n δ η ε d)
    (hneg : ω ∉ P4.RowBad Q (fun n i j ω => P7.negativeIndicator M (W n i j ω))
      E.columns n δ η ε d)
    (hm : ∀ i r, (∫ ω, P7.clip M M (W n i r ω) ∂Q) = m)
    (hp : ∀ i r, (∫ ω, P7.negativeIndicator M (W n i r ω) ∂Q) = p)
    (hp0 : 0 ≤ p) (hpP : p ≤ P) (hCN : 0 ≤ CN)
    (hrowErr : ε * E.columns ≤ rowErr)
    (hirr : ib ≤ a₀N) (hcols : (E.columns : ℝ) ≤ CN) (hν : ε * E.columns ≤ CN * ν) :
    (E.toPieceData fun c r => W n c r ω).Valid q ∧
      (E.toPieceData fun c r => W n c r ω).totalCost ≤ cb ∧
      ((E.toPieceData fun c r => W n c r ω).linkCount : ℝ) =
        E.columns - E.omitted.card ∧
      ((E.toPieceData fun c r => W n c r ω).linkCount : ℝ) * m - rowErr ≤
        (E.toPieceData fun c r => W n c r ω).cappedSum M M ∧
      ((P7.exceptionalPieces (E.toPieceData fun c r => W n c r ω).regular
          (E.toPieceData fun c r => W n c r ω).links M).card : ℝ) ≤ a₀N + CN * (P + ν) := by
  have hR := E.representsRow W n ω h
  have hfirst := h.first_row
  have hvar := h.variation
  have hom := h.omitted_card
  have hcount := E.linkCount_toPieceData h
  refine ⟨E.valid_toPieceData h, E.totalCost_toPieceData h, ?_, ?_, ?_⟩
  · rw [hcount]
    exact E.card_columns_sub_omitted h.omitted_subset
  · have hc := hR.cappedSum_ge_mean Q δ η ε d m M M hclip h.omitted_subset hfirst hvar hom
      (fun i _ => hm i (E.row i))
    linarith only [hc, hrowErr]
  · have hneg' := hR.negativeCount_le Q δ η ε d p M hneg h.omitted_subset hfirst hvar hom
      (fun i _ => hp i (E.row i))
    have hlen : ((range E.columns \ E.omitted).card : ℝ) ≤ CN := by
      have hs : ((range E.columns \ E.omitted).card : ℝ) ≤ E.columns := by
        rw [E.card_columns_sub_omitted h.omitted_subset]
        linarith only [show (0 : ℝ) ≤ E.omitted.card from Nat.cast_nonneg _]
      exact hs.trans hcols
    have hb := P7.exceptional_card_le_of_row_bound (E.toPieceData fun c r => W n c r ω) M
      (a := a₀N) (C := CN) (N := 1) (ν := ν) (P := P) (p := p) (by rw [mul_one]; exact hCN) hp0 hpP
      (by rw [mul_one]; exact (E.irregularCount_toPieceData h).trans hirr)
      hneg' (by rw [mul_one]; exact hlen) (by rw [mul_one]; exact hν)
    simpa only [mul_one] using hb

end Record

end AhlbergHoffman.Strict.R415.Recipes.Extraction
