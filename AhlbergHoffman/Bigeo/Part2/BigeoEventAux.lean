/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Helpers: the event that a bigeodesic exists is Borel

Bi-infinite nearest-neighbour paths are coded by sequences over the alphabet `Fin 4 × Fin 4` (`decode`); a
path is a bigeodesic iff every symmetric segment is a geodesic, a condition on finite words, which gives an
`𝓕`-closed family.
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part2

/-! ### Segment costs -/

open scoped Classical in
/-- The weight of the step `x → y` (zero if `x, y` are not adjacent). -/
noncomputable def edgeW (ω : Config) (x y : ℤ × ℤ) : ℝ≥0 :=
  if h : grid.Adj x y then ω ⟨s(x, y), h⟩ else 0

theorem measurable_edgeW (x y : ℤ × ℤ) : Measurable fun ω : Config => edgeW ω x y := by
  unfold edgeW
  by_cases h : grid.Adj x y
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

/-- The cost of the segment of `p` from index `a` of length `n`. -/
noncomputable def segCost (ω : Config) (p : ℤ → ℤ × ℤ) (a : ℤ) (n : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range n, edgeW ω (p (a + k)) (p (a + k + 1))

theorem measurable_segCost (p : ℤ → ℤ × ℤ) (a : ℤ) (n : ℕ) :
    Measurable fun ω : Config => segCost ω p a n :=
  Finset.measurable_sum _ fun _ _ => measurable_edgeW _ _

theorem segCost_add (ω : Config) (p : ℤ → ℤ × ℤ) (a : ℤ) (m n : ℕ) :
    segCost ω p a (m + n) = segCost ω p a m + segCost ω p (a + m) n := by
  unfold segCost
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring_nf

theorem walkCost_raySegment (ω : Config) (q : ℕ → ℤ × ℤ) (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (i n : ℕ) :
    walkCost ω (raySegment q hq i n) = ∑ k ∈ Finset.range n, edgeW ω (q (i + k)) (q (i + k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show walkCost ω ((raySegment q hq i n).concat (hq (i + n))) = _
    unfold walkCost
    rw [SimpleGraph.Walk.darts_concat]
    simp only [List.map_concat, List.sum_concat]
    unfold edgeW
    rw [dite_eq_left (hq (i + n))]
    rfl

theorem passageTime_le_segCost (ω : Config) {p : ℤ → ℤ × ℤ} (hadj : ∀ i, grid.Adj (p i) (p (i + 1)))
    (a : ℤ) (n : ℕ) : passageTime ω (p a) (p (a + n)) ≤ segCost ω p a n := by
  have hq : ∀ k : ℕ, grid.Adj (p (a + k)) (p (a + ((k + 1 : ℕ) : ℤ))) := fun k => by
    have := hadj (a + k)
    push_cast
    rwa [← add_assoc]
  have h := Shape.passageTime_le_walkCost ω (raySegment (fun k : ℕ => p (a + k)) hq 0 n)
  rw [walkCost_raySegment] at h
  simpa [segCost, add_assoc] using h

theorem isBigeodesic_iff (ω : Config) (p : ℤ → ℤ × ℤ) :
    IsBigeodesic ω p ↔ (∀ i, grid.Adj (p i) (p (i + 1))) ∧
      ∀ (a : ℤ) (n : ℕ), segCost ω p a n = passageTime ω (p a) (p (a + n)) := by
  constructor
  · intro h
    have hadj : ∀ i, grid.Adj (p i) (p (i + 1)) := fun i => by
      obtain ⟨hq, _⟩ := h i
      simpa using hq 0
    refine ⟨hadj, fun a n => ?_⟩
    obtain ⟨hq, hg⟩ := h a
    have := hg 0 n
    unfold IsGeodesic at this
    rw [walkCost_raySegment] at this
    simpa [segCost, add_assoc] using this
  · rintro ⟨hadj, hg⟩ i
    have hq : ∀ k : ℕ, grid.Adj (p (i + k)) (p (i + ((k + 1 : ℕ) : ℤ))) := fun k => by
      have := hadj (i + k)
      push_cast
      rwa [← add_assoc]
    refine ⟨hq, fun j n => ?_⟩
    unfold IsGeodesic
    rw [walkCost_raySegment]
    have := hg (i + j) n
    simp only [segCost] at this
    simp only [Nat.cast_add, Nat.cast_one, add_assoc] at this ⊢
    exact this

theorem split_aux {T S1 S2 S3 T1 T2 T3 : ℝ} (hT : S1 + S2 + S3 = T) (tri : T ≤ T1 + T2 + T3)
    (h1 : T1 ≤ S1) (h2 : T2 ≤ S2) (h3 : T3 ≤ S3) : S2 = T2 :=
  le_antisymm (by linarith) h2

theorem segCost_middle (ω : Config) {p : ℤ → ℤ × ℤ} (hadj : ∀ i, grid.Adj (p i) (p (i + 1)))
    (x : ℤ) (m n l : ℕ)
    (h : segCost ω p x (m + n + l) = passageTime ω (p x) (p (x + ((m + n + l : ℕ) : ℤ)))) :
    segCost ω p (x + m) n = passageTime ω (p (x + m)) (p (x + m + n)) := by
  have e : x + ((m + n : ℕ) : ℤ) = x + m + n := by push_cast; ring
  rw [segCost_add, segCost_add, e] at h
  have t1 := passageTime_le_segCost ω hadj x m
  have t2 := passageTime_le_segCost ω hadj (x + m) n
  have t3 := passageTime_le_segCost ω hadj (x + m + n) l
  have e2 : x + m + n + (l : ℤ) = x + ((m + n + l : ℕ) : ℤ) := by push_cast; ring
  rw [e2] at t3
  have tri1 := Shape.passageTime_triangle ω (p (x + m)) (p (x + m + n))
    (p (x + ((m + n + l : ℕ) : ℤ)))
  have tri2 := Shape.passageTime_triangle ω (p x) (p (x + m))
    (p (x + ((m + n + l : ℕ) : ℤ)))
  have : (segCost ω p x m : ℝ) + segCost ω p (x + m) n + segCost ω p (x + m + n) l =
      passageTime ω (p x) (p (x + ((m + n + l : ℕ) : ℤ))) := by exact_mod_cast h
  have := split_aux (T := passageTime ω (p x) (p (x + ((m + n + l : ℕ) : ℤ))))
    (T1 := passageTime ω (p x) (p (x + m))) (T2 := passageTime ω (p (x + m)) (p (x + m + n)))
    (T3 := passageTime ω (p (x + m + n)) (p (x + ((m + n + l : ℕ) : ℤ)))) this
    (by
      have a1 : (passageTime ω (p x) (p (x + ((m + n + l : ℕ) : ℤ))) : ℝ) ≤
          passageTime ω (p x) (p (x + m)) +
            passageTime ω (p (x + m)) (p (x + ((m + n + l : ℕ) : ℤ))) := by exact_mod_cast tri2
      have a2 : (passageTime ω (p (x + m)) (p (x + ((m + n + l : ℕ) : ℤ))) : ℝ) ≤
          passageTime ω (p (x + m)) (p (x + m + n)) +
            passageTime ω (p (x + m + n)) (p (x + ((m + n + l : ℕ) : ℤ))) := by exact_mod_cast tri1
      linarith)
    (by exact_mod_cast t1) (by exact_mod_cast t2) (by exact_mod_cast t3)
  exact_mod_cast this

/-- A path all of whose symmetric segments `[-(k+1), k+1]` are geodesic has all segments geodesic. -/
theorem segCost_eq_of_symmetric (ω : Config) {p : ℤ → ℤ × ℤ} (hadj : ∀ i, grid.Adj (p i) (p (i + 1)))
    (h : ∀ k : ℕ, segCost ω p (-((k : ℤ) + 1)) (2 * k + 2) =
      passageTime ω (p (-((k : ℤ) + 1))) (p ((k : ℤ) + 1)))
    (a : ℤ) (n : ℕ) : segCost ω p a n = passageTime ω (p a) (p (a + n)) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, -((k : ℤ) + 1) ≤ a ∧ a + n ≤ (k : ℤ) + 1 :=
    ⟨a.natAbs + n, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = a + (k + 1) := ⟨(a + (k + 1)).toNat, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = (k + 1) - (a + n) := ⟨((k + 1) - (a + n)).toNat, by omega⟩
  have htot : 2 * k + 2 = m + n + l := by omega
  have h3 : -((k : ℤ) + 1) + ((m + n + l : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; omega
  have hT : segCost ω p (-((k : ℤ) + 1)) (m + n + l) = passageTime ω (p (-((k : ℤ) + 1)))
      (p (-((k : ℤ) + 1) + ((m + n + l : ℕ) : ℤ))) := by
    rw [h3, ← htot]; exact h k
  have := segCost_middle ω hadj _ m n l hT
  have h1 : -((k : ℤ) + 1) + m = a := by omega
  rwa [h1] at this

/-! ### Coding bi-infinite paths by sequences over `Fin 4 × Fin 4` -/

/-- The four unit vectors of `ℤ²`. -/
def stepVec : Fin 4 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The bi-infinite path from `z` coded by `ξ`: index `n → n + 1` moves by `stepVec (ξ n).1`, and
index `-n → -(n + 1)` moves by `stepVec (ξ n).2`. -/
def decode (z : ℤ × ℤ) (ξ : ℕ → Fin 4 × Fin 4) (i : ℤ) : ℤ × ℤ :=
  z + ∑ n ∈ Finset.range i.toNat, stepVec (ξ n).1 + ∑ n ∈ Finset.range (-i).toNat, stepVec (ξ n).2

theorem adj_add_stepVec (x : ℤ × ℤ) (j : Fin 4) :
    grid.Adj x (x + stepVec j) ∧ grid.Adj (x + stepVec j) x := by
  have : grid.Adj x (x + stepVec j) := by
    fin_cases j <;> simp [grid, stepVec, SimpleGraph.fromRel_adj, Prod.ext_iff]
  exact ⟨this, this.symm⟩

theorem exists_stepVec_of_adj {x y : ℤ × ℤ} (h : grid.Adj x y) : ∃ j, stepVec j = y - x := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨_, (h | h) | (h | h)⟩ := h
  · exact ⟨0, by simp [stepVec, h]⟩
  · exact ⟨1, by simp [stepVec, h]⟩
  · exact ⟨2, by subst h; simp [stepVec]⟩
  · exact ⟨3, by subst h; simp [stepVec]⟩

theorem decode_nat_succ (z : ℤ × ℤ) (ξ : ℕ → Fin 4 × Fin 4) (n : ℕ) :
    decode z ξ ((n : ℤ) + 1) = decode z ξ n + stepVec (ξ n).1 := by
  unfold decode
  have h1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
  have h2 : (-((n : ℤ) + 1)).toNat = 0 := by omega
  have h3 : (n : ℤ).toNat = n := by omega
  have h4 : (-(n : ℤ)).toNat = 0 := by omega
  rw [h1, h2, h3, h4, Finset.sum_range_succ]
  abel

theorem decode_neg_succ (z : ℤ × ℤ) (ξ : ℕ → Fin 4 × Fin 4) (n : ℕ) :
    decode z ξ (-((n : ℤ) + 1)) = decode z ξ (-(n : ℤ)) + stepVec (ξ n).2 := by
  unfold decode
  have h1 : (-((n : ℤ) + 1)).toNat = 0 := by omega
  have h2 : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
  have h3 : (-(n : ℤ)).toNat = 0 := by omega
  have h4 : (-(-(n : ℤ))).toNat = n := by omega
  rw [h1, h2, h3, h4, Finset.sum_range_succ]
  abel

theorem int_cases (i : ℤ) : ∃ n : ℕ, i = n ∨ i = -((n : ℤ) + 1) := by
  rcases i with n | n
  · exact ⟨n, Or.inl rfl⟩
  · exact ⟨n, Or.inr rfl⟩

theorem adj_decode (z : ℤ × ℤ) (ξ : ℕ → Fin 4 × Fin 4) (i : ℤ) :
    grid.Adj (decode z ξ i) (decode z ξ (i + 1)) := by
  obtain ⟨n, rfl | rfl⟩ := int_cases i
  · rw [decode_nat_succ]
    exact (adj_add_stepVec _ _).1
  · have e : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
    rw [e, decode_neg_succ]
    exact (adj_add_stepVec _ _).2

theorem decode_zero (z : ℤ × ℤ) (ξ : ℕ → Fin 4 × Fin 4) : decode z ξ 0 = z := by
  simp [decode]

theorem decode_congr (z : ℤ × ℤ) {ξ η : ℕ → Fin 4 × Fin 4} {k : ℕ}
    (h : ∀ n < k + 1, ξ n = η n) {i : ℤ} (h1 : -((k : ℤ) + 1) ≤ i) (h2 : i ≤ (k : ℤ) + 1) :
    decode z ξ i = decode z η i := by
  unfold decode
  have e1 : ∑ n ∈ Finset.range i.toNat, stepVec (ξ n).1 =
      ∑ n ∈ Finset.range i.toNat, stepVec (η n).1 :=
    Finset.sum_congr rfl fun n hn => by rw [h n (by simp at hn; omega)]
  have e2 : ∑ n ∈ Finset.range (-i).toNat, stepVec (ξ n).2 =
      ∑ n ∈ Finset.range (-i).toNat, stepVec (η n).2 :=
    Finset.sum_congr rfl fun n hn => by rw [h n (by simp at hn; omega)]
  rw [e1, e2]

theorem exists_code {g : ℤ → ℤ × ℤ} (hg : ∀ i, grid.Adj (g i) (g (i + 1))) :
    ∃ ξ : ℕ → Fin 4 × Fin 4, g = decode (g 0) ξ := by
  classical
  let d : ℤ × ℤ → Fin 4 := fun v => if h : ∃ j, stepVec j = v then h.choose else 0
  have hd : ∀ i : ℤ, stepVec (d (g (i + 1) - g i)) = g (i + 1) - g i := fun i => by
    have h := exists_stepVec_of_adj (hg i)
    simp only [d, dite_eq_left h]
    exact h.choose_spec
  have hd' : ∀ i : ℤ, stepVec (d (g i - g (i + 1))) = g i - g (i + 1) := fun i => by
    have h := exists_stepVec_of_adj (hg i).symm
    simp only [d, dite_eq_left h]
    exact h.choose_spec
  let ξ : ℕ → Fin 4 × Fin 4 := fun n =>
    (d (g ((n : ℤ) + 1) - g n), d (g (-((n : ℤ) + 1)) - g (-(n : ℤ))))
  refine ⟨ξ, ?_⟩
  have kpos : ∀ n : ℕ, g (n : ℤ) = decode (g 0) ξ (n : ℤ) := by
    intro n
    induction n with
    | zero => simp [decode_zero]
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [e, decode_nat_succ, ← ih]
      rw [hd n]
      abel
  have kneg : ∀ n : ℕ, g (-(n : ℤ)) = decode (g 0) ξ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp [decode_zero]
    | succ n ih =>
      have e : -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) := by push_cast; ring
      have e2 : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
      rw [e, decode_neg_succ, ← ih]
      have := hd' (-((n : ℤ) + 1))
      rw [e2] at this
      rw [this]
      abel
  funext i
  obtain ⟨n, rfl | rfl⟩ := int_cases i
  · exact kpos n
  · have e : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    exact kneg (n + 1)

/-! ### The `𝓕`-closed family of codes of bigeodesics through a vertex -/

/-- The symmetric segment `[-(k+1), k+1]` of `p` is self-avoiding. -/
def InjSeg (p : ℤ → ℤ × ℤ) (k : ℕ) : Prop :=
  ∀ i j : ℤ, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 → -((k : ℤ) + 1) ≤ j → j ≤ (k : ℤ) + 1 →
    p i = p j → i = j

theorem injective_iff_injSeg (p : ℤ → ℤ × ℤ) : Function.Injective p ↔ ∀ k, InjSeg p k :=
  ⟨fun h _ _ _ _ _ _ _ e => h e, fun h i j e =>
    h (i.natAbs + j.natAbs) i j (by omega) (by omega) (by omega) (by omega) e⟩

theorem injSeg_congr {p q : ℤ → ℤ × ℤ} {k : ℕ}
    (h : ∀ i, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 → p i = q i) : InjSeg p k ↔ InjSeg q k := by
  constructor <;> intro H i j h1 h2 h3 h4 e
  · exact H i j h1 h2 h3 h4 (by rw [h i h1 h2, h j h3 h4]; exact e)
  · exact H i j h1 h2 h3 h4 (by rw [← h i h1 h2, ← h j h3 h4]; exact e)

theorem segCost_congr (ω : Config) {p q : ℤ → ℤ × ℤ} {a : ℤ} {n : ℕ}
    (h : ∀ i, a ≤ i → i ≤ a + n → p i = q i) : segCost ω p a n = segCost ω q a n := by
  unfold segCost
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n := Finset.mem_range.1 hk
  rw [h (a + k) (by omega) (by omega), h (a + k + 1) (by omega) (by omega)]

/-- The word `u` of length `k + 1` extended by a default letter. -/
def extWord (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4) : ℕ → Fin 4 × Fin 4 :=
  fun n => if h : n < k + 1 then u ⟨n, h⟩ else (0, 0)

/-- The set of codes of self-avoiding bigeodesics of `ω` through `z`. -/
def codeSet (z : ℤ × ℤ) (ω : Config) : Set (ℕ → Fin 4 × Fin 4) :=
  {ξ | Function.Injective (decode z ξ) ∧ IsBigeodesic ω (decode z ξ)}

/-- The finite condition of the word `u`: the symmetric segment of its path is self-avoiding and a
geodesic. -/
def codeE (z : ℤ × ℤ) (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4) : Set Config :=
  {ω | InjSeg (decode z (extWord k u)) k ∧
    segCost ω (decode z (extWord k u)) (-((k : ℤ) + 1)) (2 * k + 2) =
      passageTime ω (decode z (extWord k u) (-((k : ℤ) + 1))) (decode z (extWord k u) ((k : ℤ) + 1))}

theorem measurableSet_codeE (z : ℤ × ℤ) (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4) :
    MeasurableSet (codeE z k u) := by
  by_cases hP : InjSeg (decode z (extWord k u)) k
  · have : codeE z k u = {ω | segCost ω (decode z (extWord k u)) (-((k : ℤ) + 1)) (2 * k + 2) =
        passageTime ω (decode z (extWord k u) (-((k : ℤ) + 1)))
          (decode z (extWord k u) ((k : ℤ) + 1))} := by
      ext ω; simp [codeE, hP]
    rw [this]
    exact measurableSet_eq_fun (measurable_segCost _ _ _) (Shape.measurable_passageTime _ _)
  · have : codeE z k u = ∅ := by ext ω; simp [codeE, hP]
    rw [this]
    exact MeasurableSet.empty

theorem mem_codeE_iff (z : ℤ × ℤ) (k : ℕ) (ξ : ℕ → Fin 4 × Fin 4) (ω : Config) :
    ω ∈ codeE z k (fun i => ξ i) ↔ InjSeg (decode z ξ) k ∧
      segCost ω (decode z ξ) (-((k : ℤ) + 1)) (2 * k + 2) =
        passageTime ω (decode z ξ (-((k : ℤ) + 1))) (decode z ξ ((k : ℤ) + 1)) := by
  have hag : ∀ n < k + 1, ξ n = extWord k (fun i => ξ i) n := fun n hn => by simp [extWord, hn]
  have hp : ∀ i, -((k : ℤ) + 1) ≤ i → i ≤ (k : ℤ) + 1 →
      decode z (extWord k fun i => ξ i) i = decode z ξ i := fun i h1 h2 =>
    (decode_congr z hag h1 h2).symm
  unfold codeE
  simp only [Set.mem_ofPred_eq]
  rw [injSeg_congr hp, segCost_congr ω (a := -((k : ℤ) + 1)) (n := 2 * k + 2)
    (q := decode z ξ) (fun i h1 h2 => hp i h1 (by push_cast at h2; omega)),
    hp _ (by omega) (by omega), hp _ (by omega) (by omega)]

theorem codeSet_eq (z : ℤ × ℤ) (ω : Config) :
    codeSet z ω = {ξ | ∀ k : ℕ, ω ∈ codeE z k (fun i => ξ i)} := by
  ext ξ
  simp only [codeSet, Set.mem_ofPred_eq, mem_codeE_iff]
  rw [injective_iff_injSeg, isBigeodesic_iff]
  have hend : ∀ k : ℕ, (-((k : ℤ) + 1)) + ((2 * k + 2 : ℕ) : ℤ) = (k : ℤ) + 1 := fun k => by
    push_cast; ring
  constructor
  · rintro ⟨hinj, -, hg⟩ k
    refine ⟨hinj k, ?_⟩
    have := hg (-((k : ℤ) + 1)) (2 * k + 2)
    rwa [hend k] at this
  · intro h
    refine ⟨fun k => (h k).1, adj_decode z ξ, ?_⟩
    exact segCost_eq_of_symmetric ω (adj_decode z ξ) fun k => (h k).2

theorem isFClosed_codeSet (z : ℤ × ℤ) : IsFClosed (fun ω : Config => codeSet z ω) :=
  ⟨codeE z, measurableSet_codeE z, fun ω => codeSet_eq z ω⟩

theorem bigeodesicEvent_eq_iUnion :
    bigeodesicEvent = ⋃ z : ℤ × ℤ, {ω | (codeSet z ω).Nonempty} := by
  ext ω
  simp only [mem_bigeodesicEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hinj, hg⟩
    obtain ⟨ξ, hξ⟩ := exists_code ((isBigeodesic_iff ω g).1 hg).1
    refine ⟨g 0, ξ, ?_⟩
    exact ⟨hξ ▸ hinj, hξ ▸ hg⟩
  · rintro ⟨z, ξ, hξ⟩
    exact ⟨decode z ξ, hξ.1, hξ.2⟩

end AhlbergHoffman.Bigeo.Part2
