/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Record
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Pieces
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Scan
public import AhlbergHoffman.Strict.R415.Geometry.Shared

/-! # From the piece skeleton of a geodesic to the extraction record

A `PieceSkeleton` is the piece-level output of the geometric part
of the extraction for the original pieces `0, …, m-1` between the cuts
`0, …, m`: raw costs `Q_i`, the bad set `B₀`, the marked set
`𝓘₀` (row changes, bad fine intervals, failed terminal tests),
the cut columns `v_h` and the hysteresis rows `k_i`.
`PieceSkeleton.Bounds` lists its clauses.

The rest of the construction is
the halo `R` of `B₀`, the unit pieces `𝓤 = range m \ (𝓘₀ ∪ R)`,
the record scan (`Scan`), the clean pieces `𝒢`, the shared datum at every cut
(`Geometry.sharedDatum`), the link lists and the held rows (`PieceSkeleton.toRecord`). Its
inputs from other parts are explicit and per piece:

* from the integrator: on a geometrically regular piece whose two
  endpoint data are the row centers of its row, the link minima along its wall
  crossings sum below its normalized cost;
* from access: on a piece without a unit backward excursion,
  the charged tunnel bound for every allowed pair of endpoint data;
* the gauge bound `|g̃ - g_ref| ≤ λn` for every allowed datum (the cut event).

Removed pieces stay in the record as irregular pieces of cost, tunnel and cut error
zero; this is `∑_{i∉R} c_i ≤ ∑_i c_i` written on the
original index set, and it adds `|R|` to the irregular count.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The piece-level output of the geometric part of `links:extraction`. -/
structure PieceSkeleton where
  /-- Number of original pieces `m_N`. -/
  m : ℕ
  /-- Raw costs `Q_i` in lattice units. -/
  raw : ℕ → ℝ
  /-- Bad pieces `B₀`: off-cone displacement or a unit backward excursion. -/
  bad : Finset ℕ
  /-- Marked pieces `𝓘₀`. -/
  marked : Finset ℕ
  /-- Cut columns `v_h = ⌊ξ₁(x_h) + 1/2⌋`. -/
  col : ℕ → ℤ
  /-- Hysteresis row of each piece. -/
  row : ℕ → ℤ

theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem abs_sub_le_sum_Ico (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    |f b - f a| ≤ ∑ i ∈ Ico a b, |f (i + 1) - f i| := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    calc |f (b + 1) - f a| = |(f b - f a) + (f (b + 1) - f b)| := by ring_nf
      _ ≤ |f b - f a| + |f (b + 1) - f b| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- The variation of `f` along a monotone reindexing is at most its variation. -/
theorem variation_comp_mono_le (f : ℕ → ℤ) {s : ℕ → ℕ} (hs : Monotone s) (N : ℕ) :
    (∑ c ∈ range N, |f (s (c + 1)) - f (s c)|) ≤ ∑ i ∈ Ico (s 0) (s N), |f (i + 1) - f i| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← sum_Ico_consecutive _ (hs (Nat.zero_le N)) (hs (Nat.le_succ N))]
    exact add_le_add ih (abs_sub_le_sum_Ico f (hs (Nat.le_succ N)))

namespace PieceSkeleton

variable (K : PieceSkeleton)

/-- The clauses of the geometric extraction at the piece level:
raw-cost bounds, the bad and marked sets, regular pieces crossing between
`1` and `q` walls, bounded jumps, constant rows across unmarked neighbours, and the
row variation and size. -/
structure Bounds (J q Cj : ℕ) (n ε c total A V Rmax : ℝ) : Prop where
  bad_subset : K.bad ⊆ range K.m
  marked_subset : K.marked ⊆ range K.m
  raw_lower : ∀ i ∈ range K.m, -ε * n ≤ K.raw i
  raw_bad : ∀ i ∈ K.bad, c * n ≤ K.raw i
  raw_total : (∑ i ∈ range K.m, K.raw i) ≤ total
  unit_step : ∀ i ∈ range K.m, i ∉ K.marked → K.col i < K.col (i + 1)
  unit_length : ∀ i ∈ range K.m, i ∉ K.marked → K.col (i + 1) - K.col i ≤ q
  jump : ∀ i ∈ range K.m, |K.col (i + 1) - K.col i| ≤ Cj
  first_jump : |K.col 0| ≤ Cj
  last_jump : |(J : ℤ) - K.col K.m| ≤ Cj
  adjacent_rows : ∀ i, i + 1 < K.m → i ∉ K.marked → i + 1 ∉ K.marked → K.row i = K.row (i + 1)
  marked_card : (K.marked.card : ℝ) ≤ A
  row_variation : ((∑ i ∈ range (K.m - 1), |K.row (i + 1) - K.row i| : ℤ) : ℝ) ≤ V
  row_bound : ∀ i, ((K.row i).natAbs : ℝ) ≤ Rmax

/-- Unit pieces after the halo `R`. -/
def unitSet (R : Finset ℕ) : Finset ℕ := (range K.m \ K.marked) \ R

/-- Clean unit pieces `𝒢`. -/
def cleanSet (J : ℕ) (R : Finset ℕ) : Finset ℕ := (K.unitSet R).filter (Clean K.col J)

/-- The shared datum's effective gauge at every original cut. -/
def gaugeAt (G : Finset ℕ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ) : ℕ → ℝ :=
  Geometry.sharedDatum G (fun i h => ghat h (K.row i)) gref

/-- The links of piece `i`: one per crossed wall, at its row. -/
def linkList (G : Finset ℕ) (i : ℕ) : List (ℕ × ℤ) :=
  if i ∈ G then (List.range (K.col (i + 1) - K.col i).toNat).map
    fun ν : ℕ => ((K.col i + (ν : ℤ)).toNat, K.row i) else []

/-- The chronological link list of all pieces. -/
def allLinks (G : Finset ℕ) : List (ℕ × ℤ) :=
  (List.finRange K.m).flatMap fun i : Fin K.m => K.linkList G i.val

/-- The last clean piece starting at or before column `c` (or `0`). -/
def lastClean (G : Finset ℕ) (c : ℕ) : ℕ :=
  ((range K.m).filter fun i => i ∈ G ∧ K.col i ≤ c).sup id

/-- The extraction record on the original index set. -/
def toRecord (J : ℕ) (R G : Finset ℕ) (β : ℝ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ)
    (Y E : ℕ → ℝ) : Record where
  k := K.m
  regular := univ.filter fun i : Fin K.m => i.val ∈ G
  cost i := if i.val ∈ R then 0 else
    (K.raw i - K.gaugeAt G ghat gref (i + 1) + K.gaugeAt G ghat gref i) / β
  links i := K.linkList G i
  tunnel i := if i.val ∈ R then 0 else Y i
  cutError i := if i.val ∈ R then 0 else E i
  columns := J
  omitted := range J \ ((K.allLinks G).map Prod.fst).toFinset
  row c := K.row (K.lastClean G c)

theorem lastClean_mono (G : Finset ℕ) : Monotone (K.lastClean G) := by
  intro c c' hcc'
  apply sup_mono
  intro i hi
  simp only [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1, hi.2.2.trans (by exact_mod_cast hcc')⟩

theorem lastClean_le (G : Finset ℕ) (c : ℕ) : K.lastClean G c ≤ K.m - 1 := by
  apply Finset.sup_le
  intro i hi
  have := mem_range.1 (mem_filter.1 hi).1
  simp only [id]; omega

theorem lastClean_of_mem {J : ℕ} {R : Finset ℕ} {i c : ℕ} (hi : i ∈ K.cleanSet J R)
    (hc : K.col i ≤ c) (hc' : (c : ℤ) < K.col (i + 1)) :
    K.lastClean (K.cleanSet J R) c = i := by
  have hiG := hi
  simp only [cleanSet, unitSet, mem_filter, mem_sdiff] at hi
  apply le_antisymm
  · apply Finset.sup_le
    intro i' hi'
    simp only [mem_filter] at hi'
    by_contra hlt
    push Not at hlt
    have hclean : Clean K.col J i' := (mem_filter.1 hi'.2.1).2
    have := clean_columns_lt hclean hlt
    omega
  · exact le_sup (f := id) (mem_filter.2 ⟨hi.1.1.1, hiG, hc⟩)

section Spec

variable {K} {J q Cj : ℕ} {n ε c total A V Rmax : ℝ}

theorem cleanSet_subset_unitSet (J : ℕ) (R : Finset ℕ) : K.cleanSet J R ⊆ K.unitSet R :=
  filter_subset _ _

theorem unitSet_subset (R : Finset ℕ) : K.unitSet R ⊆ range K.m := fun _ hi =>
  (mem_sdiff.1 (mem_sdiff.1 hi).1).1

theorem mem_unitSet {R : Finset ℕ} {i : ℕ} (hi : i ∈ K.unitSet R) :
    i ∈ range K.m ∧ i ∉ K.marked ∧ i ∉ R := by
  simp only [unitSet, mem_sdiff] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

theorem mem_cleanSet {R : Finset ℕ} {i : ℕ} (hi : i ∈ K.cleanSet J R) :
    (i ∈ range K.m ∧ i ∉ K.marked ∧ i ∉ R) ∧ Clean K.col J i := by
  simp only [cleanSet, mem_filter] at hi
  exact ⟨K.mem_unitSet hi.1, hi.2⟩

theorem mem_linkList {G : Finset ℕ} {i : ℕ} {l : ℕ × ℤ} (hl : l ∈ K.linkList G i) :
    i ∈ G ∧ ∃ ν : ℕ, (ν : ℤ) < K.col (i + 1) - K.col i ∧
      l = ((K.col i + (ν : ℤ)).toNat, K.row i) := by
  unfold linkList at hl
  split_ifs at hl with hi
  · obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hl
    refine ⟨hi, ν, ?_, rfl⟩
    have := List.mem_range.1 hν
    omega
  · simp at hl

theorem linkList_length {G : Finset ℕ} (i : ℕ) :
    (K.linkList G i).length = if i ∈ G then (K.col (i + 1) - K.col i).toNat else 0 := by
  unfold linkList
  split_ifs <;> simp

/-- Columns of the chronological link list are strictly increasing. -/
theorem columns_pairwise {R : Finset ℕ} :
    ((K.allLinks (K.cleanSet J R)).map Prod.fst).Pairwise
      (· < ·) := by
  rw [allLinks, List.map_flatMap, List.pairwise_flatMap]
  constructor
  · intro a _
    unfold linkList
    split_ifs with ha
    · have h0 := (K.mem_cleanSet ha).2.nonneg
      rw [List.map_map, List.pairwise_map]
      refine List.pairwise_lt_range.imp ?_
      intro ν ν' hνν'
      simp only [Function.comp_apply]
      omega
    · simp
  · refine (List.pairwise_lt_finRange K.m).imp ?_
    intro a b hab x hx y hy
    obtain ⟨la, hla, rfl⟩ := List.mem_map.1 hx
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨ha, ν, hν, rfl⟩ := K.mem_linkList hla
    obtain ⟨hb, ν', hν', rfl⟩ := K.mem_linkList hlb
    have h0a := (K.mem_cleanSet ha).2.nonneg
    have h0b := (K.mem_cleanSet hb).2.nonneg
    have hab' : (a : ℕ) < b := hab
    have hcol := clean_columns_lt (K.mem_cleanSet hb).2 hab'
    simp only
    omega

theorem columns_lt_J {R : Finset ℕ} {x : ℕ}
    (hx : x ∈ (K.allLinks (K.cleanSet J R)).map Prod.fst) :
    x < J := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  obtain ⟨a, _, hla⟩ := List.mem_flatMap.1 hl
  obtain ⟨ha, ν, hν, rfl⟩ := K.mem_linkList hla
  have h0 := (K.mem_cleanSet ha).2.nonneg
  have hJ := (K.mem_cleanSet ha).2.2
  simp only
  omega

theorem rows_of_mem {R : Finset ℕ} {l : ℕ × ℤ}
    (hl : l ∈ K.allLinks (K.cleanSet J R)) :
    l.2 = K.row (K.lastClean (K.cleanSet J R) l.1) := by
  obtain ⟨a, _, hla⟩ := List.mem_flatMap.1 hl
  obtain ⟨ha, ν, hν, rfl⟩ := K.mem_linkList hla
  have h0 := (K.mem_cleanSet ha).2.nonneg
  simp only
  rw [K.lastClean_of_mem ha (by omega) (by omega)]

theorem length_allLinks {R : Finset ℕ} :
    ((K.allLinks (K.cleanSet J R)).map Prod.fst).length =
      ∑ i ∈ K.cleanSet J R, (K.col (i + 1) - K.col i).toNat := by
  rw [List.length_map, allLinks, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [linkList_length]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ K.cleanSet J R then
    (K.col (i + 1) - K.col i).toNat else 0), sum_ite_mem, inter_eq_right.2 (fun i hi =>
      (K.unitSet_subset R) (K.cleanSet_subset_unitSet J R hi))]

/-- The non-unit pieces are the marked and the removed ones. -/
theorem card_range_sdiff_unitSet (R : Finset ℕ) :
    (range K.m \ K.unitSet R).card ≤ K.marked.card + R.card := by
  have hsub : range K.m \ K.unitSet R ⊆ K.marked ∪ R := by
    intro i hi
    simp only [unitSet, mem_sdiff, not_and, not_not] at hi
    by_cases hm : i ∈ K.marked
    · exact mem_union_left _ hm
    · exact mem_union_right _ (hi.2 ⟨hi.1, hm⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem sum_max_le_card {s : Finset ℕ} {f : ℕ → ℤ} {C : ℤ} (hf : ∀ i ∈ s, f i ≤ C) :
    (∑ i ∈ s, f i) ≤ s.card * C := by
  have := sum_le_sum hf
  simpa [sum_const, nsmul_eq_mul] using this

/-- **The rejected unit pieces.** -/
theorem card_unit_sdiff_clean (hK : K.Bounds J q Cj n ε c total A V Rmax) (R : Finset ℕ) :
    ((K.unitSet R \ K.cleanSet J R).card : ℤ) ≤
      Cj * (2 + (range K.m \ K.unitSet R).card) := by
  have hunit : ∀ i ∈ K.unitSet R, K.col i < K.col (i + 1) := fun i hi =>
    hK.unit_step i (K.mem_unitSet hi).1 (K.mem_unitSet hi).2.1
  have h := scan_rejected_bound K.col J K.m (K.unitSet R) (K.unitSet_subset R) hunit
  have heq : K.unitSet R \ K.cleanSet J R = (K.unitSet R).filter fun i => ¬ Clean K.col J i := by
    ext i; simp only [cleanSet, mem_sdiff, mem_filter]; tauto
  rw [heq]
  have h1 : max (-K.col 0) 0 ≤ Cj := max_le (by have := hK.first_jump; rw [abs_le] at this; omega)
    (by positivity)
  have h2 : max (K.col K.m - J) 0 ≤ Cj := max_le
    (by have := hK.last_jump; rw [abs_le] at this; omega) (by positivity)
  have h3 : (∑ i ∈ range K.m \ K.unitSet R, max (K.col i - K.col (i + 1)) 0) ≤
      (range K.m \ K.unitSet R).card * (Cj : ℤ) :=
    sum_max_le_card fun i hi => max_le (by
      have := hK.jump i (mem_sdiff.1 hi).1; rw [abs_le] at this; omega) (by positivity)
  nlinarith

/-- **The omitted columns.** -/
theorem omitted_bound (hK : K.Bounds J q Cj n ε c total A V Rmax) (R : Finset ℕ) :
    (J : ℤ) - ∑ i ∈ K.cleanSet J R, (K.col (i + 1) - K.col i) ≤
      (1 + q) * Cj * (2 + (range K.m \ K.unitSet R).card) := by
  set G := K.cleanSet J R
  set U := K.unitSet R
  have hGU := K.cleanSet_subset_unitSet J R
  have hU := K.unitSet_subset R
  have hunitG : ∀ i ∈ G, K.col i < K.col (i + 1) := fun i hi =>
    hK.unit_step i (K.mem_cleanSet hi).1.1 (K.mem_cleanSet hi).1.2.1
  have h := scan_omission_bound K.col J K.m G (hGU.trans hU)
    (fun i hi => (K.mem_cleanSet hi).2) hunitG
  have hsplit : (∑ i ∈ range K.m \ G, max (K.col (i + 1) - K.col i) 0) =
      (∑ i ∈ range K.m \ U, max (K.col (i + 1) - K.col i) 0) +
        ∑ i ∈ U \ G, max (K.col (i + 1) - K.col i) 0 := by
    rw [← sum_union]
    · congr 1
      ext i
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hi, hiG⟩
        by_cases hiU : i ∈ U
        · exact Or.inr ⟨hiU, hiG⟩
        · exact Or.inl ⟨hi, hiU⟩
      · rintro (⟨hi, hiU⟩ | ⟨hiU, hiG⟩)
        · exact ⟨hi, fun hG => hiU (hGU hG)⟩
        · exact ⟨hU hiU, hiG⟩
    · exact disjoint_left.2 fun i hi hi' => (mem_sdiff.1 hi).2 (mem_sdiff.1 hi').1
  have h1 : max (K.col 0) 0 ≤ Cj := max_le (by have := hK.first_jump; rw [abs_le] at this; omega)
    (by positivity)
  have h2 : max ((J : ℤ) - K.col K.m) 0 ≤ Cj := max_le
    (by have := hK.last_jump; rw [abs_le] at this; omega) (by positivity)
  have h3 : (∑ i ∈ range K.m \ U, max (K.col (i + 1) - K.col i) 0) ≤
      (range K.m \ U).card * (Cj : ℤ) :=
    sum_max_le_card fun i hi => max_le (by
      have := hK.jump i (mem_sdiff.1 hi).1; rw [abs_le] at this; omega) (by positivity)
  have h4 : (∑ i ∈ U \ G, max (K.col (i + 1) - K.col i) 0) ≤ (U \ G).card * (q : ℤ) :=
    sum_max_le_card fun i hi => max_le (by
      have hiU := (mem_sdiff.1 hi).1
      exact hK.unit_length i (K.mem_unitSet hiU).1 (K.mem_unitSet hiU).2.1) (by positivity)
  have h5 := K.card_unit_sdiff_clean hK R
  have hq : (0 : ℤ) ≤ q := by positivity
  nlinarith

theorem rowVariation_le (G : Finset ℕ) (J : ℕ) :
    ((P4.rowVariation J fun c => K.row (K.lastClean G c) : ℕ) : ℤ) ≤
      ∑ i ∈ range (K.m - 1), |K.row (i + 1) - K.row i| := by
  unfold P4.rowVariation
  push_cast
  refine (variation_comp_mono_le K.row (K.lastClean_mono G) (J - 1)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have h1 := (mem_Ico.1 hi).2
    have h2 := K.lastClean_le G (J - 1)
    exact mem_range.2 (by omega)
  · intro i _ _; exact abs_nonneg _

theorem gaugeAt_clean_end {R : Finset ℕ} (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ) {i : ℕ}
    (hi : i ∈ K.cleanSet J R) :
    K.gaugeAt (K.cleanSet J R) ghat gref (i + 1) = ghat (i + 1) (K.row i) :=
  Geometry.sharedDatum_end _ _ _ hi

theorem gaugeAt_mem (G : Finset ℕ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ) (allowed : ℕ → Set ℝ)
    (hghat : ∀ h r, ghat h r ∈ allowed h) (hgref : ∀ h, gref h ∈ allowed h) (h : ℕ) :
    K.gaugeAt G ghat gref h ∈ allowed h :=
  Geometry.sharedDatum_mem G _ gref allowed (fun _ _ _ => hghat _ _) (fun _ _ => hghat _ _)
    hgref h

theorem sum_fin_ite (m : ℕ) (R : Finset ℕ) (F : ℕ → ℝ) :
    (∑ i : Fin m, (if i.val ∈ R then 0 else F i)) = ∑ i ∈ range m \ R, F i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ R then 0 else F i), sum_ite, sum_const_zero,
    zero_add]
  congr 1
  ext i
  simp only [mem_filter, mem_sdiff]

end Spec

end PieceSkeleton

end AhlbergHoffman.Strict.R415.Recipes.Extraction
