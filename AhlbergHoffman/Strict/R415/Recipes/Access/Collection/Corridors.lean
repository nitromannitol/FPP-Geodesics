/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Staircase
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Ports
import Mathlib.Tactic

/-! # The corridor routes of a square

Corridors avoid every observed halo; a chain is chosen and its route realized through
the portals.

* `CorridorGrid`: the `A`-corridors (rows) and `B`-corridors (columns) with their gauges and
  canonical meeting occurrences; `Valid` (meeting and forward order) is required almost surely;
* the portals of the cells and of the square, and the corridor terms of the connector between
  two ports (`connTerms`).
The connector between two consecutive ports is exit route, staircase, entry route. Directed chains
(gap `≥ 1`) give monotone staircases (`chainPairs_monotone`), and a chain in a square of
half-width `L` uses at most `corridorCount L x ≤ 10L + 20` corridor terms (`corridorCount_le`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-! ### The corridor grid -/

/-- The corridor grid: `A`-corridors (rows) and `B`-corridors (columns), their gauges as functions
of the occurrence, and the meeting occurrences, as functions of the sample. -/
structure CorridorGrid (I : Run P p S) where
  A : ℤ → I.Ω → ParametrizedWalk
  B : ℤ → I.Ω → ParametrizedWalk
  gA : ℤ → I.Ω → ℝ → ℝ
  gB : ℤ → I.Ω → ℝ → ℝ
  mA : ℤ → ℤ → I.Ω → ℤ
  mB : ℤ → ℤ → I.Ω → ℤ

namespace CorridorGrid

variable {I : Run P p S} (C : CorridorGrid I)

/-- The meetings are common vertices, in the forward order along every corridor. -/
def Valid (ω : I.Ω) : Prop :=
  (∀ k l, (C.A k ω).1.1 (C.mA k l ω) = (C.B l ω).1.1 (C.mB k l ω)) ∧
    (∀ k l, C.mA k l ω < C.mA k (l + 1) ω) ∧ (∀ k l, C.mB k l ω < C.mB (k + 1) l ω)

/-- The grid at a sample where it is valid. -/
def toMeetGrid (ω : I.Ω) (h : C.Valid ω) : MeetGrid :=
  ⟨fun k => C.A k ω, fun l => C.B l ω, fun k l => C.mA k l ω, fun k l => C.mB k l ω,
    h.1, h.2.1, h.2.2⟩

/-- The grid point `(k, l)`. -/
def pt (ω : I.Ω) (o : ℤ × ℤ) : MetricGraphPoint := Roads.walkPointGraph (C.A o.1 ω) (C.mA o.1 o.2 ω)

/-- The staircase from the grid point `o` to the grid point `i`. -/
def stair (ω : I.Ω) (o i : ℤ × ℤ) : List RoutePiece :=
  [.road (C.A o.1 ω) (C.mA o.1 o.2 ω) (C.mA o.1 i.2 ω),
    .road (C.B i.2 ω) (C.mB o.1 i.2 ω) (C.mB i.1 i.2 ω)]

/-- The gauge at the start of a staircase (on its `A`-corridor). -/
def startGauge (ω : I.Ω) (o : ℤ × ℤ) : ℝ := C.gA o.1 ω (C.mA o.1 o.2 ω)

/-- The gauge at the end of a staircase (on its `B`-corridor). -/
def endGauge (ω : I.Ω) (i : ℤ × ℤ) : ℝ := C.gB i.2 ω (C.mB i.1 i.2 ω)

end CorridorGrid

/-- The south-west portal of the cell of the sparse index `w` (row index, column index). -/
def portalSW (w : Site) : ℤ × ℤ := (siteCoord w 1, siteCoord w 0)

/-- The north-east portal of the cell of the sparse index `w`. -/
def portalNE (w : Site) : ℤ × ℤ := portalSW w + (1, 1)

/-- The exterior start portal of the square of half-width `L` around `x`. -/
def squareLow (L : ℝ) (x : P4.Plane) : ℤ × ℤ := (⌊x 1 - L⌋ - 1, ⌊x 0 - L⌋ - 1)

/-- The exterior end portal of the square. -/
def squareHigh (L : ℝ) (x : P4.Plane) : ℤ × ℤ := (⌈x 1 + L⌉ + 1, ⌈x 0 + L⌉ + 1)

/-- The exit-side grid index of a port. -/
def outIdx (L : ℝ) (x : P4.Plane) : Option Site → ℤ × ℤ
  | none => squareLow L x
  | some w => portalNE w

/-- The entry-side grid index of a port. -/
def inIdx (L : ℝ) (x : P4.Plane) : Option Site → ℤ × ℤ
  | none => squareHigh L x
  | some w => portalSW w

/-! ### Corridor terms -/

/-- The labels of the corridor terms. -/
inductive CorridorTerm where
  | segA (k m : ℤ)
  | segB (l m : ℤ)
  | turn (k l : ℤ)
  | entry (w : Site)
  | exit (w : Site)

/-- The unit `A`-segments of a staircase. -/
def segAEmb (k l : ℤ) : ℕ ↪ CorridorTerm :=
  ⟨fun j => .segA k (l + j), fun j j' h => by
    simp only [CorridorTerm.segA.injEq, true_and, add_right_inj, Nat.cast_inj] at h
    exact h⟩

/-- The unit `B`-segments of a staircase. -/
def segBEmb (l k : ℤ) : ℕ ↪ CorridorTerm :=
  ⟨fun j => .segB l (k + j), fun j j' h => by
    simp only [CorridorTerm.segB.injEq, true_and, add_right_inj, Nat.cast_inj] at h
    exact h⟩

theorem segAEmb_apply (k l : ℤ) (j : ℕ) : segAEmb k l j = .segA k (l + j) := rfl

theorem segBEmb_apply (l k : ℤ) (j : ℕ) : segBEmb l k j = .segB l (k + j) := rfl

/-- The corridor terms of the staircase from `o` to `i`. -/
def stairTerms (o i : ℤ × ℤ) : Finset CorridorTerm :=
  ((Finset.range (i.2 - o.2).toNat).map (segAEmb o.1 o.2)).disjUnion
    (((Finset.range (i.1 - o.1).toNat).map (segBEmb i.2 o.1)).disjUnion {.turn o.1 i.2} (by
      simp only [Finset.disjoint_singleton_right, Finset.mem_map, Finset.mem_range, segBEmb,
        reduceCtorEq, and_false, exists_false, not_false_eq_true]))
    (by
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [Finset.mem_map, Finset.mem_range, segAEmb] at he
      obtain ⟨j, -, rfl⟩ := he
      simp only [Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_map, Finset.mem_range,
        segBEmb, reduceCtorEq, and_false, exists_false, Finset.mem_singleton, or_self] at he')

/-- The exit term of the port `a`. -/
def preTerms : Option Site → Finset CorridorTerm
  | none => ∅
  | some w => {.exit w}

/-- The entry term of the port `b`. -/
def postTerms : Option Site → Finset CorridorTerm
  | none => ∅
  | some w => {.entry w}

theorem disjoint_pre_stair (a : Option Site) (o i : ℤ × ℤ) :
    Disjoint (preTerms a) (stairTerms o i) := by
  cases a with
  | none => exact Finset.disjoint_empty_left _
  | some w =>
    simp only [preTerms, Finset.disjoint_singleton_left, stairTerms, Finset.disjUnion_eq_union,
      Finset.mem_union, Finset.mem_map, Finset.mem_range, segAEmb, segBEmb,
      reduceCtorEq, and_false, exists_false, Finset.mem_singleton, or_self, not_false_eq_true]

theorem disjoint_stair_post (b : Option Site) (o i : ℤ × ℤ) :
    Disjoint (stairTerms o i) (postTerms b) := by
  cases b with
  | none => exact Finset.disjoint_empty_right _
  | some w =>
    simp only [postTerms, Finset.disjoint_singleton_right, stairTerms, Finset.disjUnion_eq_union,
      Finset.mem_union, Finset.mem_map, Finset.mem_range, segAEmb, segBEmb,
      reduceCtorEq, and_false, exists_false, Finset.mem_singleton, or_self, not_false_eq_true]

theorem disjoint_pre_post (a b : Option Site) : Disjoint (preTerms a) (postTerms b) := by
  cases a with
  | none => exact Finset.disjoint_empty_left _
  | some w =>
    cases b with
    | none => exact Finset.disjoint_empty_right _
    | some w' =>
      simp only [preTerms, postTerms, Finset.disjoint_singleton, ne_eq, reduceCtorEq,
        not_false_eq_true]

/-- The corridor terms of the connector from the port `a` to the port `b` of the square. -/
def connTerms (L : ℝ) (x : P4.Plane) (a b : Option Site) : Finset CorridorTerm :=
  (preTerms a).disjUnion ((stairTerms (outIdx L x a) (inIdx L x b)).disjUnion (postTerms b)
    (disjoint_stair_post b _ _)) (by
      rw [Finset.disjUnion_eq_union, Finset.disjoint_union_right]
      exact ⟨disjoint_pre_stair a _ _, disjoint_pre_post a b⟩)

theorem card_stairTerms_le (o i : ℤ × ℤ) :
    (stairTerms o i).card ≤ (i.2 - o.2).toNat + (i.1 - o.1).toNat + 1 := by
  simp only [stairTerms, Finset.card_disjUnion, Finset.card_map, Finset.card_range,
    Finset.card_singleton, le_refl, add_assoc]

theorem card_connTerms_le (L : ℝ) (x : P4.Plane) (a b : Option Site) :
    (connTerms L x a b).card ≤
      3 + ((inIdx L x b).2 - (outIdx L x a).2).toNat + ((inIdx L x b).1 - (outIdx L x a).1).toNat := by
  have hpre : (preTerms a).card ≤ 1 := by cases a <;> simp [preTerms]
  have hpost : (postTerms b).card ≤ 1 := by cases b <;> simp [postTerms]
  have hs := card_stairTerms_le (outIdx L x a) (inIdx L x b)
  simp only [connTerms, Finset.card_disjUnion]
  omega

/-! ### The test attachments (Lemma access:physical) -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  (D : AccessDesign) (I : Run P p S) {ι : Type} (key : Site → ι → WorldKey × (ℤ × ℤ))
  (a : ι → Fin (I.plan.phaseSize : ℕ)) (t : Fin D.τ) (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ))

variable {C : CorridorGrid I}

/-! ### The construction -/

omit [IsProbabilityMeasure P] in
theorem portalSW_mem_bounds {L : ℝ} {x : P4.Plane} {w : Site}
    (hw : w ∈ P4.squareVertices siteLattice L x) :
    squareLow L x ≤ portalSW w ∧ portalNE w ≤ squareHigh L x := by
  have h0 := ((P4.mem_squareVertices_iff siteLattice L x w).1 hw) 0
  have h1 := ((P4.mem_squareVertices_iff siteLattice L x w).1 hw) 1
  rw [← siteCoord_cast] at h0 h1
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 h1
  have f0 : ⌊x 0 - L⌋ ≤ siteCoord w 0 := Int.floor_le_iff.2 (by linarith)
  have f1 : ⌊x 1 - L⌋ ≤ siteCoord w 1 := Int.floor_le_iff.2 (by linarith)
  have c0 : siteCoord w 0 ≤ ⌈x 0 + L⌉ := Int.le_ceil_iff.2 (by linarith)
  have c1 : siteCoord w 1 ≤ ⌈x 1 + L⌉ := Int.le_ceil_iff.2 (by linarith)
  refine ⟨Prod.mk_le_mk.2 ⟨?_, ?_⟩, Prod.mk_le_mk.2 ⟨?_, ?_⟩⟩ <;>
    (try simp only [portalSW]) <;> omega

omit [IsProbabilityMeasure P] in
theorem squareLow_le_squareHigh {L : ℝ} (hL : 0 ≤ L) (x : P4.Plane) :
    squareLow L x ≤ squareHigh L x := by
  have h0 : ⌊x 0 - L⌋ ≤ ⌈x 0 + L⌉ := by
    have a := Int.floor_le (x 0 - L)
    have b := Int.le_ceil (x 0 + L)
    exact_mod_cast (show ((⌊x 0 - L⌋ : ℤ) : ℝ) ≤ ⌈x 0 + L⌉ by linarith)
  have h1 : ⌊x 1 - L⌋ ≤ ⌈x 1 + L⌉ := by
    have a := Int.floor_le (x 1 - L)
    have b := Int.le_ceil (x 1 + L)
    exact_mod_cast (show ((⌊x 1 - L⌋ : ℤ) : ℝ) ≤ ⌈x 1 + L⌉ by linarith)
  refine Prod.mk_le_mk.2 ⟨?_, ?_⟩ <;> omega

omit [IsProbabilityMeasure P] in
/-- Along a directed chain with gap at least one, every connector goes up the grid. -/
theorem chainPairs_monotone {r₀ L : ℝ} (hr₀ : 1 ≤ r₀) (hL : 0 ≤ L) {x : P4.Plane}
    {Γ : Finset Site} (hΓ : Γ ∈ P4.collectionFamily siteLattice quadrant r₀ L x) :
    ∀ pr ∈ chainPairs none (chainOrder r₀ Γ), outIdx L x pr.1 ≤ inIdx L x pr.2 := by
  have hΓ' := (P4.mem_collectionFamily _ _ _ _ _ _).1 hΓ
  have hmem : ∀ w ∈ chainOrder r₀ Γ, w ∈ P4.squareVertices siteLattice L x :=
    fun w hw => hΓ'.1 (mem_chainOrder.1 hw)
  refine chainPairs_le (outIdx L x) (inIdx L x) none (chainOrder r₀ Γ)
    (fun w hw => (portalSW_mem_bounds (hmem w hw)).1) (squareLow_le_squareHigh hL x)
    (fun w hw => (portalSW_mem_bounds (hmem w hw)).2) ?_
  refine (pairwise_chainOrder (zero_le_one.trans hr₀) hΓ'.2).imp fun {z w} h => ?_
  have h0 := siteCoord_succ_le_of_step hr₀ h 0
  have h1 := siteCoord_succ_le_of_step hr₀ h 1
  refine Prod.mk_le_mk.2 ⟨?_, ?_⟩ <;>
    (try simp only [portalSW]) <;> omega

/-- The number of corridor terms used by a chain of the square. -/
def corridorCount (L : ℝ) (x : P4.Plane) : ℕ :=
  3 * (chainBound L x + 1) + ((squareHigh L x).1 - (squareLow L x).1).toNat +
    ((squareHigh L x).2 - (squareLow L x).2).toNat

theorem corridorCount_le {L : ℝ} (hL : 0 ≤ L) (x : P4.Plane) :
    (corridorCount L x : ℝ) ≤ 10 * L + 20 := by
  have hb := chainBound_le L x hL
  have e1 : (((squareHigh L x).1 - (squareLow L x).1).toNat : ℝ) ≤ 2 * L + 5 := by
    have hnn : 0 ≤ (squareHigh L x).1 - (squareLow L x).1 := by
      have := (squareLow_le_squareHigh hL x).1; omega
    have hc := congrArg (fun q : ℤ => (q : ℝ)) (Int.toNat_of_nonneg hnn)
    simp only [Int.cast_natCast] at hc
    rw [hc]
    simp only [squareHigh, squareLow]
    push_cast
    linarith [Int.ceil_lt_add_one (x 1 + L), Int.lt_floor_add_one (x 1 - L)]
  have e2 : (((squareHigh L x).2 - (squareLow L x).2).toNat : ℝ) ≤ 2 * L + 5 := by
    have hnn : 0 ≤ (squareHigh L x).2 - (squareLow L x).2 := by
      have := (squareLow_le_squareHigh hL x).2; omega
    have hc := congrArg (fun q : ℤ => (q : ℝ)) (Int.toNat_of_nonneg hnn)
    simp only [Int.cast_natCast] at hc
    rw [hc]
    simp only [squareHigh, squareLow]
    push_cast
    linarith [Int.ceil_lt_add_one (x 0 + L), Int.lt_floor_add_one (x 0 - L)]
  unfold corridorCount
  push_cast
  linarith

variable {C : CorridorGrid I}

end Gauged

end AhlbergHoffman.Strict.R415.Recipes.Access
