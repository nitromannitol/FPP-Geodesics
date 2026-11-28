/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Helpers: the feasibility events of `lem:oneblock` are Borel

Part IV, Section 2.1. Lines through a fixed root `o` are coded by sequences over
`Fin 4 × Fin 4` (`Bigeo.Part2.decode`). For a finite list of block tests the family
`ω ↦ {codes of injective bigeodesics through `o` with the prescribed vertices passing every test}` is
`𝓕`-closed (`Bigeo.IsFClosed`): each block test is a countable intersection, over a finite window of the
line and a fixed grid walk, of conditions depending on finitely many letters and Borel in `ω`. The
feasibility event is then Borel by the König projection `Bigeo.Part1.measurableSet_nonempty_of_isFClosed`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-! ### Closure properties of `𝓕`-closed families -/

theorem oneblockMeas_isFClosed_inter {X A : Type*} [MeasurableSpace X] {F G : X → Set (ℕ → A)}
    (hF : AhlbergHoffman.Bigeo.IsFClosed F) (hG : AhlbergHoffman.Bigeo.IsFClosed G) :
    AhlbergHoffman.Bigeo.IsFClosed (fun x => F x ∩ G x) := by
  obtain ⟨E, hE, hFE⟩ := hF
  obtain ⟨E', hE', hGE⟩ := hG
  refine ⟨fun k u => E k u ∩ E' k u, fun k u => (hE k u).inter (hE' k u), fun x => ?_⟩
  ext ξ
  simp only [hFE, hGE, Set.mem_inter_iff, Set.mem_ofPred_eq, forall_and]

theorem oneblockMeas_isFClosed_univ {X A : Type*} [MeasurableSpace X] :
    AhlbergHoffman.Bigeo.IsFClosed (fun _ : X => (Set.univ : Set (ℕ → A))) :=
  ⟨fun _ _ => Set.univ, fun _ _ => MeasurableSet.univ, fun _ => by ext ξ; simp⟩

theorem oneblockMeas_isFClosed_forall {X A ι : Type*} [MeasurableSpace X] [Countable ι]
    {G : ι → X → Set (ℕ → A)} (hG : ∀ i, AhlbergHoffman.Bigeo.IsFClosed (G i)) :
    AhlbergHoffman.Bigeo.IsFClosed (fun x => {ξ | ∀ i, ξ ∈ G i x}) := by
  choose E hE hGE using hG
  refine ⟨fun k u => ⋂ i, E i k u, fun k u => MeasurableSet.iInter fun i => hE i k u, fun x => ?_⟩
  ext ξ
  simp only [Set.mem_ofPred_eq, hGE, Set.mem_iInter]
  exact forall_comm

/-- A family `{ξ | C ξ x}` whose condition depends on only the first `N` letters of `ξ`, and is
measurable in `x` for each `ξ`, is `𝓕`-closed. -/
theorem oneblockMeas_isFClosed_of_finiteDep {X : Type*} [MeasurableSpace X]
    (C : (ℕ → Fin 4 × Fin 4) → X → Prop) (N : ℕ)
    (hdep : ∀ ξ η : ℕ → Fin 4 × Fin 4, (∀ n < N, ξ n = η n) → ∀ x, C ξ x ↔ C η x)
    (hmeas : ∀ ξ, MeasurableSet {x | C ξ x}) :
    AhlbergHoffman.Bigeo.IsFClosed (fun x => {ξ | C ξ x}) := by
  classical
  refine ⟨fun k u => if N ≤ k + 1 then {x | C (AhlbergHoffman.Bigeo.Part2.extWord k u) x}
    else Set.univ, fun k u => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs
    · exact hmeas _
    · exact MeasurableSet.univ
  · ext ξ
    have hag : ∀ k : ℕ, ∀ n < k + 1,
        ξ n = AhlbergHoffman.Bigeo.Part2.extWord k (fun i => ξ i) n := fun k n hn => by
      simp [AhlbergHoffman.Bigeo.Part2.extWord, hn]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h k
      split_ifs with hk
      · exact (hdep ξ _ (fun n hn => hag k n (by omega)) x).1 h
      · exact Set.mem_univ _
    · intro h
      have := h N
      have hN : N ≤ N + 1 := by omega
      simp only [hN, ↓reduceIte, Set.mem_ofPred_eq] at this
      exact (hdep ξ _ (fun n hn => hag N n (by omega)) x).2 this

/-! ### Dependence of a decoded line on finitely many letters -/

theorem oneblockMeas_decode_congr (z : ℤ × ℤ) {ξ η : ℕ → Fin 4 × Fin 4} {K : ℕ}
    (h : ∀ n < K + 1, ξ n = η n) {i : ℤ} (h1 : i.natAbs ≤ K) :
    AhlbergHoffman.Bigeo.Part2.decode z ξ i = AhlbergHoffman.Bigeo.Part2.decode z η i :=
  AhlbergHoffman.Bigeo.Part2.decode_congr z h (by omega) (by omega)

/-! ### The prescribed vertices -/

theorem oneblockMeas_isFClosed_prescribed (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ))) :
    AhlbergHoffman.Bigeo.IsFClosed (fun _ : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ c ∈ S, AhlbergHoffman.Bigeo.Part2.decode o ξ c.1 = c.2}) := by
  refine oneblockMeas_isFClosed_of_finiteDep
    (fun ξ _ => ∀ c ∈ S, AhlbergHoffman.Bigeo.Part2.decode o ξ c.1 = c.2)
    ((∑ c ∈ S, c.1.natAbs) + 1) (fun ξ η h _ => ?_) (fun ξ => MeasurableSet.const _)
  have hK : ∀ c ∈ S, c.1.natAbs ≤ ∑ c ∈ S, c.1.natAbs := fun c hc =>
    Finset.single_le_sum (f := fun c : ℤ × (ℤ × ℤ) => c.1.natAbs) (fun _ _ => Nat.zero_le _) hc
  constructor
  · intro H c hc
    rw [← oneblockMeas_decode_congr o (K := ∑ c ∈ S, c.1.natAbs) h (hK c hc)]
    exact H c hc
  · intro H c hc
    rw [oneblockMeas_decode_congr o (K := ∑ c ∈ S, c.1.natAbs) h (hK c hc)]
    exact H c hc

/-! ### The block test -/

/-- The sum of the weights of the edges `p k p (k + 1)`, `i ≤ k < j`, with the weight of a non-edge
read as `0` (this avoids the adjacency proofs of `lineSegmentCost`). -/
noncomputable def oneblockSegSum (ω : Config) (p : ℤ → ℤ × ℤ) (i j : ℤ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, ((AhlbergHoffman.Bigeo.Part2.edgeW ω (p k) (p (k + 1)) : ℝ≥0) : ℝ)

theorem oneblockMeas_lineSegmentCost (ω : Config) (q : ℤ → ℤ × ℤ)
    (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (i j : ℤ) :
    lineSegmentCost ω q hq i j = oneblockSegSum ω q i j := by
  unfold lineSegmentCost oneblockSegSum
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [AhlbergHoffman.Bigeo.Part2.edgeW, hq k]

theorem oneblockMeas_measurable_segSum (p : ℤ → ℤ × ℤ) (i j : ℤ) :
    Measurable fun ω : Config => oneblockSegSum ω p i j :=
  Finset.measurable_sum _ fun _ _ =>
    (AhlbergHoffman.Bigeo.Part2.measurable_edgeW _ _).coe_nnreal_real

/-- The block-test condition for one window `i, j` and one fixed walk `P`, for the line coded by `ξ`. -/
def OneblockCond (o : ℤ × ℤ) (a b : ℤ) (M : ℝ) (i j : ℤ) {x y : ℤ × ℤ} (P : grid.Walk x y)
    (ξ : ℕ → Fin 4 × Fin 4) (ω : Config) : Prop :=
  (i < a ∧ b < j ∧ AhlbergHoffman.Bigeo.Part2.decode o ξ i = x ∧
      AhlbergHoffman.Bigeo.Part2.decode o ξ j = y ∧
      ∀ v ∈ P.support, v ∉ AhlbergHoffman.Bigeo.Part2.decode o ξ '' Set.Icc a b) →
    oneblockSegSum ω (AhlbergHoffman.Bigeo.Part2.decode o ξ) i j + M ≤ (walkCost ω P : ℝ)

theorem oneblockMeas_measurableSet_cond (o : ℤ × ℤ) (a b : ℤ) (M : ℝ) (i j : ℤ) {x y : ℤ × ℤ}
    (P : grid.Walk x y) (ξ : ℕ → Fin 4 × Fin 4) :
    MeasurableSet {ω : Config | OneblockCond o a b M i j P ξ ω} := by
  by_cases hyp : i < a ∧ b < j ∧ AhlbergHoffman.Bigeo.Part2.decode o ξ i = x ∧
      AhlbergHoffman.Bigeo.Part2.decode o ξ j = y ∧
      ∀ v ∈ P.support, v ∉ AhlbergHoffman.Bigeo.Part2.decode o ξ '' Set.Icc a b
  · have : {ω : Config | OneblockCond o a b M i j P ξ ω} = {ω : Config |
        oneblockSegSum ω (AhlbergHoffman.Bigeo.Part2.decode o ξ) i j + M ≤ (walkCost ω P : ℝ)} := by
      ext ω
      exact ⟨fun h => h hyp, fun h _ => h⟩
    rw [this]
    exact measurableSet_le ((oneblockMeas_measurable_segSum _ _ _).add_const M)
      (Shape.measurable_walkCost P).coe_nnreal_real
  · have : {ω : Config | OneblockCond o a b M i j P ξ ω} = Set.univ := by
      ext ω
      simp only [OneblockCond, hyp, false_implies, Set.mem_ofPred_eq, Set.mem_univ]
    rw [this]
    exact MeasurableSet.univ

theorem oneblockMeas_cond_congr (o : ℤ × ℤ) (a b : ℤ) (M : ℝ) (i j : ℤ) {x y : ℤ × ℤ}
    (P : grid.Walk x y) {ξ η : ℕ → Fin 4 × Fin 4}
    (h : ∀ n < (i.natAbs + j.natAbs + a.natAbs + b.natAbs) + 1, ξ n = η n) (ω : Config) :
    OneblockCond o a b M i j P ξ ω ↔ OneblockCond o a b M i j P η ω := by
  have hdec : ∀ t : ℤ, t.natAbs ≤ i.natAbs + j.natAbs + a.natAbs + b.natAbs →
      AhlbergHoffman.Bigeo.Part2.decode o ξ t = AhlbergHoffman.Bigeo.Part2.decode o η t :=
    fun t ht => oneblockMeas_decode_congr o h ht
  have e1 : AhlbergHoffman.Bigeo.Part2.decode o ξ i = AhlbergHoffman.Bigeo.Part2.decode o η i :=
    hdec i (by omega)
  have e2 : AhlbergHoffman.Bigeo.Part2.decode o ξ j = AhlbergHoffman.Bigeo.Part2.decode o η j :=
    hdec j (by omega)
  have himg : AhlbergHoffman.Bigeo.Part2.decode o ξ '' Set.Icc a b =
      AhlbergHoffman.Bigeo.Part2.decode o η '' Set.Icc a b :=
    Set.image_congr fun t ht => hdec t (by rw [Set.mem_Icc] at ht; omega)
  have hseg : oneblockSegSum ω (AhlbergHoffman.Bigeo.Part2.decode o ξ) i j =
      oneblockSegSum ω (AhlbergHoffman.Bigeo.Part2.decode o η) i j := by
    unfold oneblockSegSum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [hdec k (by omega), hdec (k + 1) (by omega)]
  simp only [OneblockCond, e1, e2, himg, hseg]

theorem oneblockMeas_isFClosed_cond (o : ℤ × ℤ) (a b : ℤ) (M : ℝ) (i j : ℤ) {x y : ℤ × ℤ}
    (P : grid.Walk x y) :
    AhlbergHoffman.Bigeo.IsFClosed (fun ω : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | OneblockCond o a b M i j P ξ ω}) :=
  oneblockMeas_isFClosed_of_finiteDep (fun ξ ω => OneblockCond o a b M i j P ξ ω)
    (i.natAbs + j.natAbs + a.natAbs + b.natAbs + 1)
    (fun _ _ h ω => oneblockMeas_cond_congr o a b M i j P h ω)
    (fun ξ => oneblockMeas_measurableSet_cond o a b M i j P ξ)

theorem oneblockMeas_blockTest_iff (o : ℤ × ℤ) (a b : ℤ) (M : ℝ) (ω : Config)
    (ξ : ℕ → Fin 4 × Fin 4) :
    BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
        (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) a b M ↔
      ∀ (i j : ℤ) (x y : ℤ × ℤ) (P : grid.Walk x y), OneblockCond o a b M i j P ξ ω := by
  constructor
  · intro H i j x y P
    unfold OneblockCond
    rintro ⟨hi, hj, hx, hy, hP⟩
    subst hx hy
    rw [← oneblockMeas_lineSegmentCost ω _ (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ)]
    exact H i j hi hj P hP
  · intro H i j hi hj P hP
    have := H i j _ _ P ⟨hi, hj, rfl, rfl, hP⟩
    rwa [← oneblockMeas_lineSegmentCost ω _ (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ)] at this

theorem oneblockMeas_isFClosed_blockTest (o : ℤ × ℤ) (a b : ℤ) (M : ℝ) :
    AhlbergHoffman.Bigeo.IsFClosed (fun ω : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
        (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) a b M}) := by
  have hc : ∀ x y : ℤ × ℤ, Countable (grid.Walk x y) := fun x y =>
    SimpleGraph.Walk.support_injective.countable
  have key : AhlbergHoffman.Bigeo.IsFClosed (fun ω : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ (i j : ℤ) (x y : ℤ × ℤ) (P : grid.Walk x y),
        OneblockCond o a b M i j P ξ ω}) := by
    refine oneblockMeas_isFClosed_forall (G := fun (i : ℤ) (ω : Config) =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ (j : ℤ) (x y : ℤ × ℤ) (P : grid.Walk x y),
        OneblockCond o a b M i j P ξ ω}) fun i => ?_
    refine oneblockMeas_isFClosed_forall (G := fun (j : ℤ) (ω : Config) =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ (x y : ℤ × ℤ) (P : grid.Walk x y),
        OneblockCond o a b M i j P ξ ω}) fun j => ?_
    refine oneblockMeas_isFClosed_forall (G := fun (x : ℤ × ℤ) (ω : Config) =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ (y : ℤ × ℤ) (P : grid.Walk x y),
        OneblockCond o a b M i j P ξ ω}) fun x => ?_
    refine oneblockMeas_isFClosed_forall (G := fun (y : ℤ × ℤ) (ω : Config) =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ (P : grid.Walk x y), OneblockCond o a b M i j P ξ ω}) fun y => ?_
    have := hc x y
    exact oneblockMeas_isFClosed_forall (G := fun (P : grid.Walk x y) (ω : Config) =>
      {ξ : ℕ → Fin 4 × Fin 4 | OneblockCond o a b M i j P ξ ω})
      fun P => oneblockMeas_isFClosed_cond o a b M i j P
  have e : (fun ω : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
        (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) a b M}) = fun ω : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ (i j : ℤ) (x y : ℤ × ℤ) (P : grid.Walk x y),
        OneblockCond o a b M i j P ξ ω} := by
    funext ω
    ext ξ
    exact oneblockMeas_blockTest_iff o a b M ω ξ
  rw [e]
  exact key

theorem oneblockMeas_isFClosed_blockTests (o : ℤ × ℤ) (Ts : List (ℤ × ℤ × ℝ)) :
    AhlbergHoffman.Bigeo.IsFClosed (fun ω : Config =>
      {ξ : ℕ → Fin 4 × Fin 4 | ∀ t ∈ Ts, BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
        (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t.1 t.2.1 t.2.2}) := by
  induction Ts with
  | nil =>
    have e : (fun ω : Config =>
        {ξ : ℕ → Fin 4 × Fin 4 | ∀ t ∈ ([] : List (ℤ × ℤ × ℝ)),
          BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
            (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t.1 t.2.1 t.2.2}) =
        fun _ : Config => (Set.univ : Set (ℕ → Fin 4 × Fin 4)) := by
      funext ω
      ext ξ
      simp
    rw [e]
    exact oneblockMeas_isFClosed_univ
  | cons t Ts ih =>
    have h := oneblockMeas_isFClosed_inter
      (oneblockMeas_isFClosed_blockTest o t.1 t.2.1 t.2.2) ih
    have e : (fun ω : Config =>
        {ξ : ℕ → Fin 4 × Fin 4 | ∀ t' ∈ t :: Ts,
          BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
            (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t'.1 t'.2.1 t'.2.2}) =
        fun ω : Config =>
          {ξ : ℕ → Fin 4 × Fin 4 | BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
            (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t.1 t.2.1 t.2.2} ∩
          {ξ : ℕ → Fin 4 × Fin 4 | ∀ t' ∈ Ts,
            BlockTest ω (AhlbergHoffman.Bigeo.Part2.decode o ξ)
              (AhlbergHoffman.Bigeo.Part2.adj_decode o ξ) t'.1 t'.2.1 t'.2.2} := by
      funext ω
      ext ξ
      simp only [List.forall_mem_cons, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [e]
    exact h

/-! ### The feasibility family -/

/-- **Feasibility with finitely many block tests is Borel**: some injective bigeodesic through `o`
passes through the prescribed vertices `S` and satisfies the block tests `Ts`. -/
theorem oneblockMeas_measurableSet_feasible (o : ℤ × ℤ) (S : Finset (ℤ × (ℤ × ℤ)))
    (Ts : List (ℤ × ℤ × ℝ)) :
    MeasurableSet {ω : Config | ∃ q : ℤ → ℤ × ℤ, ∃ hq : (∀ j : ℤ, grid.Adj (q j) (q (j + 1))),
      q 0 = o ∧ Function.Injective q ∧ IsBigeodesic ω q ∧ (∀ c ∈ S, q c.1 = c.2) ∧
        ∀ t ∈ Ts, BlockTest ω q hq t.1 t.2.1 t.2.2} := by
  have hF := oneblockMeas_isFClosed_inter
    (oneblockMeas_isFClosed_inter (AhlbergHoffman.Bigeo.Part2.isFClosed_codeSet o)
      (oneblockMeas_isFClosed_prescribed o S)) (oneblockMeas_isFClosed_blockTests o Ts)
  have hm := AhlbergHoffman.Bigeo.Part1.measurableSet_nonempty_of_isFClosed hF
  convert hm using 1
  ext ω
  constructor
  · rintro ⟨q, hq, h0, hinj, hg, hS, hT⟩
    obtain ⟨ξ, hξ⟩ := AhlbergHoffman.Bigeo.Part2.exists_code hq
    rw [h0] at hξ
    subst hξ
    exact ⟨ξ, ⟨⟨hinj, hg⟩, hS⟩, hT⟩
  · rintro ⟨ξ, ⟨⟨hinj, hg⟩, hS⟩, hT⟩
    exact ⟨AhlbergHoffman.Bigeo.Part2.decode o ξ, AhlbergHoffman.Bigeo.Part2.adj_decode o ξ,
      AhlbergHoffman.Bigeo.Part2.decode_zero o ξ, hinj, hg, hS, hT⟩

end AhlbergHoffman.A2.EndBoundary
