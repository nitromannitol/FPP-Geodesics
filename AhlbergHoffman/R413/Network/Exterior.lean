/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Boundary

/-!
# A single boundary orbit, and exterior walks

Let `B` be finite and star-connected. The boundary pairs of `fill B` form a single orbit of
`bsucc` (`exists_iterate_eq`), by the winding-number argument described in
`Network/Boundary`. Consequently (`exists_exterior_walk`) any two vertices outside `fill B` that
are adjacent to `fill B` are joined by a walk of length at most `8 |B|`, all of whose vertices lie
outside `fill B` and within sup distance one of `B`.
-/

@[expose] public section

open SimpleGraph Set

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar

variable {B : Set (ℤ × ℤ)}

theorem IsBPair.fst_mem {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair (fill B) x) : x.1 ∈ B :=
  mem_of_mem_fill_of_notMem_fill hx.1 hx.2.1 hx.2.2

/-! ### The finite set of boundary pairs -/

/-- Pairs of a vertex of `B` and one of its four neighbours. -/
noncomputable def pairSet (hB : B.Finite) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  hB.toFinset.biUnion fun b => {(b, b + (1, 0)), (b, b + (0, 1)), (b, b - (1, 0)), (b, b - (0, 1))}

theorem mem_pairSet (hB : B.Finite) {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair (fill B) x) :
    x ∈ pairSet hB := by
  rw [pairSet, Finset.mem_biUnion]
  refine ⟨x.1, hB.mem_toFinset.2 hx.fst_mem, ?_⟩
  have h := adj_iff_coord.1 hx.2.2
  obtain ⟨⟨b1, b2⟩, ⟨z1, z2⟩⟩ := x
  simp only at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst z1 z2 <;> simp

theorem card_pairSet_le (hB : B.Finite) : (pairSet hB).card ≤ 4 * hB.toFinset.card := by
  rw [pairSet]
  refine Finset.card_biUnion_le.trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

/-! ### The orbit of a boundary pair -/

section Orbit

variable (S : Set (ℤ × ℤ))

/-- The iterates of `bsucc`. -/
noncomputable def bseq (x₀ : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := (bsucc S)^[k] x₀

variable {S}

@[simp] theorem bseq_zero (x₀ : (ℤ × ℤ) × (ℤ × ℤ)) : bseq S x₀ 0 = x₀ := rfl

theorem bseq_succ (x₀ : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) :
    bseq S x₀ (k + 1) = bsucc S (bseq S x₀ k) :=
  Function.iterate_succ_apply' _ _ _

theorem isBPair_bseq {x₀ : (ℤ × ℤ) × (ℤ × ℤ)} (hx₀ : IsBPair S x₀) (k : ℕ) :
    IsBPair S (bseq S x₀ k) := by
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [bseq_succ]; exact bsucc_isBPair ih

theorem bsucc_injOn {y y' : (ℤ × ℤ) × (ℤ × ℤ)} (hy : IsBPair S y) (hy' : IsBPair S y')
    (h : bsucc S y = bsucc S y') : y = y' := by
  rw [← bpred_bsucc hy, ← bpred_bsucc hy', h]

theorem bseq_cancel {x₀ : (ℤ × ℤ) × (ℤ × ℤ)} (hx₀ : IsBPair S x₀) (i a b : ℕ)
    (h : bseq S x₀ (i + a) = bseq S x₀ (i + b)) : bseq S x₀ a = bseq S x₀ b := by
  induction i generalizing a b with
  | zero => simpa using h
  | succ i ih =>
    refine ih a b ?_
    have e1 : i + 1 + a = i + a + 1 := by ring
    have e2 : i + 1 + b = i + b + 1 := by ring
    rw [e1, e2, bseq_succ, bseq_succ] at h
    exact bsucc_injOn (isBPair_bseq hx₀ _) (isBPair_bseq hx₀ _) h

theorem bseq_add (x₀ : (ℤ × ℤ) × (ℤ × ℤ)) (a b : ℕ) :
    bseq S x₀ (a + b) = bseq S (bseq S x₀ b) a := by
  simp only [bseq, Function.iterate_add_apply]

end Orbit

/-- The orbit of a boundary pair is periodic, with period at most the number of pairs. -/
theorem exists_period (hB : B.Finite) {x₀ : (ℤ × ℤ) × (ℤ × ℤ)} (hx₀ : IsBPair (fill B) x₀) :
    ∃ n, 0 < n ∧ n ≤ (pairSet hB).card ∧ bseq (fill B) x₀ n = x₀ ∧
      ∀ i < n, ∀ j < n, bseq (fill B) x₀ i = bseq (fill B) x₀ j → i = j := by
  classical
  set N := (pairSet hB).card
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := pairSet hB) (f := bseq (fill B) x₀)
    (by rw [Finset.card_range]; omega) (fun k _ => mem_pairSet hB (isBPair_bseq hx₀ k))
  rw [Finset.mem_range] at hi hj
  have hex : ∃ n, 0 < n ∧ n ≤ N ∧ bseq (fill B) x₀ n = x₀ := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, by omega, ?_⟩
      have := bseq_cancel hx₀ i (j - i) 0 (by rw [Nat.add_sub_cancel' h.le]; simpa using heq.symm)
      simpa using this
    · refine ⟨i - j, by omega, by omega, ?_⟩
      have := bseq_cancel hx₀ j (i - j) 0 (by rw [Nat.add_sub_cancel' h.le]; simpa using heq)
      simpa using this
  have hex' : ∃ n, 0 < n ∧ bseq (fill B) x₀ n = x₀ := by
    obtain ⟨n, h1, -, h3⟩ := hex
    exact ⟨n, h1, h3⟩
  refine ⟨Nat.find hex', (Nat.find_spec hex').1, ?_, (Nat.find_spec hex').2, ?_⟩
  · obtain ⟨n, h1, h2, h3⟩ := hex
    exact (Nat.find_min' hex' ⟨h1, h3⟩).trans h2
  · intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := bseq_cancel hx₀ a (b - a) 0 (by rw [Nat.add_sub_cancel' h.le]; simpa using hab.symm)
      exact Nat.find_min hex' (show b - a < Nat.find hex' by omega) ⟨by omega, by simpa using this⟩
    · have := bseq_cancel hx₀ b (a - b) 0 (by rw [Nat.add_sub_cancel' h.le]; simpa using hab)
      exact Nat.find_min hex' (show a - b < Nat.find hex' by omega) ⟨by omega, by simpa using this⟩

theorem list_sum_range_eq (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-! ### The winding argument -/

/-- **A single orbit.** For finite star-connected `B`, every boundary pair of `fill B` is an
iterate of any given one under `bsucc`, with fewer iterations than there are pairs. -/
theorem exists_iterate_eq (hB : B.Finite) {b₀ : ℤ × ℤ}
    (hconn : ∀ b ∈ B, ∃ w : starGraph.Walk b₀ b, ∀ u ∈ w.support, u ∈ B)
    {x₀ y : (ℤ × ℤ) × (ℤ × ℤ)} (hx₀ : IsBPair (fill B) x₀) (hy : IsBPair (fill B) y) :
    ∃ m < (pairSet hB).card, bseq (fill B) x₀ m = y := by
  classical
  set S := fill B with hS
  obtain ⟨n, hn0, hnN, hper, hinj⟩ := exists_period hB hx₀
  -- the orbit
  set Orb : (ℤ × ℤ) × (ℤ × ℤ) → Prop := fun y => ∃ j < n, bseq S x₀ j = y with hOrb
  have hbseq_mem : ∀ k, Orb (bseq S x₀ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k n with h | h
      · exact ⟨k, h, rfl⟩
      · have := ih (k - n) (by omega)
        have e : bseq S x₀ k = bseq S x₀ (k - n) := by
          rw [show k = (k - n) + n by omega, bseq_add, hper]
          simp
        rw [e]; exact this
  have hOrb_pair : ∀ y, Orb y → IsBPair S y := by
    rintro _ ⟨j, -, rfl⟩; exact isBPair_bseq hx₀ j
  have hclos : ∀ y, IsBPair S y → (Orb (bsucc S y) ↔ Orb y) := by
    intro y hy
    constructor
    · rintro ⟨j, hj, hjy⟩
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have e : bsucc S (bseq S x₀ (n - 1)) = bsucc S y := by
          rw [← bseq_succ, show n - 1 + 1 = n by omega, hper, ← hjy, bseq_zero]
        exact ⟨n - 1, by omega, bsucc_injOn (isBPair_bseq hx₀ _) hy e⟩
      · have e : bsucc S (bseq S x₀ (j - 1)) = bsucc S y := by
          rw [← bseq_succ, show j - 1 + 1 = j by omega, hjy]
        exact ⟨j - 1, by omega, bsucc_injOn (isBPair_bseq hx₀ _) hy e⟩
    · rintro ⟨j, -, rfl⟩
      rw [← bseq_succ]; exact hbseq_mem _
  -- the closed walk of tails
  set c : ℕ → ℤ × ℤ := fun k => btail (bseq S x₀ k) with hc
  have hcadj : ∀ k, squareLattice.Adj (c k) (c (k + 1)) := by
    intro k
    simp only [hc, bseq_succ]
    rw [← bhead_eq_btail_bsucc (isBPair_bseq hx₀ k)]
    exact adj_btail_bhead (isBPair_bseq hx₀ k).2.2
  have hcn : c (0 + n) = c 0 := by simp only [hc, zero_add]; rw [hper, bseq_zero]
  set wc : squareLattice.Walk (c 0) (c 0) := (seqWalk c hcadj 0 n).copy rfl hcn with hwc
  set W := winding wc with hW
  -- the jump relation
  have hnet : ∀ p q, walkNet wc p q = ∑ j ∈ Finset.range n, stepNet p q (c j) (c (j + 1)) := by
    intro p q
    rw [walkNet, hwc, Walk.darts_copy, ← list_sum_range_eq]
    have h := darts_seqWalk c hcadj 0 n
    have : (seqWalk c hcadj 0 n).darts.map (fun d => stepNet p q d.fst d.snd) =
        ((seqWalk c hcadj 0 n).darts.map (·.toProd)).map (fun e => stepNet p q e.1 e.2) := by
      rw [List.map_map]; rfl
    rw [this, h, List.map_map]
    simp [Function.comp_def]
  have hcount : ∀ y, ∑ j ∈ Finset.range n, (if bseq S x₀ j = y then (1 : ℤ) else 0) =
      if Orb y then 1 else 0 := by
    intro y
    by_cases hy : Orb y
    · obtain ⟨j₀, hj₀, rfl⟩ := hy
      rw [ite_eq_left ⟨j₀, hj₀, rfl⟩]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j hj hne
        rw [ite_eq_right]
        intro h
        exact hne (hinj j (Finset.mem_range.1 hj) j₀ hj₀ h)
      · intro h; exact absurd (Finset.mem_range.2 hj₀) h
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right]
      intro h
      exact hy ⟨j, Finset.mem_range.1 hj, h⟩
  have hjump : ∀ u v, squareLattice.Adj u v →
      W u - W v = (if Orb (u, v) then 1 else 0) - (if Orb (v, u) then 1 else 0) := by
    intro u v huv
    rw [hW, windingPair_jump (isWindingPair_winding wc) huv, hnet, ← hcount, ← hcount,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (isBPair_bseq hx₀ j).2.2
    rw [hc]
    simp only
    rw [show btail (bseq S x₀ (j + 1)) = bhead (bseq S x₀ j) by
      rw [bseq_succ, ← bhead_eq_btail_bsucc (isBPair_bseq hx₀ j)]]
    unfold stepNet
    congr 1
    · by_cases h : bseq S x₀ j = (u, v)
      · rw [h]; simp
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨h1, h2⟩
        exact h (eq_of_btail_bhead hj huv h1 h2)
    · by_cases h : bseq S x₀ j = (v, u)
      · rw [h]; simp [btail_swap huv]
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨h1, h2⟩
        exact h (eq_swap_of_btail_bhead huv hj h2.symm h1.symm)
  -- outside `S` the winding number vanishes
  obtain ⟨a, d, had⟩ := exists_box_of_finite hB
  have hsupp : ∀ v ∈ wc.support, v ∈ Icc (a - (1, 1)) (d + (1, 1)) := by
    intro v hv
    rw [hwc, Walk.support_copy, mem_support_seqWalk_iff] at hv
    obtain ⟨j, -, rfl⟩ := hv
    have hb := had _ (isBPair_bseq hx₀ j).fst_mem
    have hadj := adj_iff_coord.1 (isBPair_bseq hx₀ j).2.2
    simp only [hc, zero_add, btail, mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    omega
  -- `W` is constant along walks outside `S`
  have key : ∀ (x z : ℤ × ℤ) (p : squareLattice.Walk x z), (∀ v ∈ p.support, v ∉ S) →
      W x = W z := by
    intro x z p hp
    induction p with
    | nil => rfl
    | @cons x' y'' z' h p ih =>
      have h1 := hjump x' y'' h
      have h2 : ¬ Orb (x', y'') := fun ho => hp x' (by simp) (hOrb_pair _ ho).1
      have h3 : ¬ Orb (y'', x') := fun ho => hp y'' (by simp) (hOrb_pair _ ho).1
      rw [ite_eq_right h2, ite_eq_right h3] at h1
      rw [← ih fun v hv => hp v (by simp [hv])]
      linarith
  have hzero : ∀ u, u ∉ S → W u = 0 := by
    intro u hu
    obtain ⟨y', w, hfar, hwB⟩ := escapes_of_notMem_fill hu (|a.1| + |a.2| + |d.1| + |d.2| + 2)
    have hesc := Escapes.of_walk w.reverse (escapes_of_notMem_fill hu)
      (fun v hv => hwB v (by simpa using hv))
    have hfar' : y' ∉ Icc (a - (1, 1)) (d + (1, 1)) := by
      intro hm
      simp only [mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add] at hm
      rcases le_total |y'.1| |y'.2| with h | h
      · rw [max_eq_right h] at hfar
        cases abs_cases y'.2 <;> cases abs_cases a.1 <;> cases abs_cases a.2 <;>
          cases abs_cases d.1 <;> cases abs_cases d.2 <;> omega
      · rw [max_eq_left h] at hfar
        cases abs_cases y'.1 <;> cases abs_cases a.1 <;> cases abs_cases a.2 <;>
          cases abs_cases d.1 <;> cases abs_cases d.2 <;> omega
    rw [key u y' w (fun v hv hvS => hvS (hesc v (by simpa using hv)))]
    exact winding_eq_zero_of_notMem_Icc wc hsupp hfar'
  -- on `B` the winding number is one
  have hW1 : W x₀.1 = 1 := by
    have h := hjump x₀.1 x₀.2 hx₀.2.2
    have ho : Orb (x₀.1, x₀.2) := ⟨0, hn0, rfl⟩
    have ho' : ¬ Orb (x₀.2, x₀.1) := fun h => hx₀.2.1 (hOrb_pair _ h).1
    rw [ite_eq_left ho, ite_eq_right ho', hzero x₀.2 hx₀.2.1] at h
    linarith
  have nn : ∀ p q, p ∈ S → q ∈ S → squareLattice.Adj p q → W p = W q := by
    intro p q hp hq hpq
    have h := hjump p q hpq
    rw [ite_eq_right (fun h => (hOrb_pair _ h).2.1 hq),
      ite_eq_right (fun h => (hOrb_pair _ h).2.1 hp)] at h
    linarith
  have hstar : ∀ u v, u ∈ B → v ∈ B → starGraph.Adj u v → W u = W v := by
    intro u v hu hv huv
    obtain ⟨hne, h1, h2⟩ := huv
    rw [abs_le] at h1 h2
    have huS := subset_fill B hu
    have hvS := subset_fill B hv
    by_cases hd : u.1 = v.1 ∨ u.2 = v.2
    · refine nn u v huS hvS ?_
      rw [adj_iff_coord]
      have : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
        by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
      omega
    · push Not at hd
      have hu1 : squareLattice.Adj u (u.1, v.2) := by rw [adj_iff_coord]; dsimp only; omega
      have hv1 : squareLattice.Adj v (u.1, v.2) := by rw [adj_iff_coord]; dsimp only; omega
      generalize hc₁ : ((u.1, v.2) : ℤ × ℤ) = c₁ at hu1 hv1
      by_cases hc1 : c₁ ∈ S
      · exact (nn u c₁ huS hc1 hu1).trans (nn v c₁ hvS hc1 hv1).symm
      · have hpu : IsBPair S (u, c₁) := ⟨huS, hc1, hu1⟩
        have hpv : IsBPair S (v, c₁) := ⟨hvS, hc1, hv1⟩
        have hdiag : |u.1 - v.1| = 1 ∧ |u.2 - v.2| = 1 := by
          constructor <;> rw [abs_eq (by norm_num)] <;> omega
        have hiff : Orb (u, c₁) ↔ Orb (v, c₁) := by
          rcases bsucc_pinch huS hvS hu1 hv1 hdiag with h | h
          · rw [← hclos _ hpu, h]
          · rw [← hclos _ hpv, h]
        have ju := hjump u c₁ hu1
        have jv := hjump v c₁ hv1
        have nu : ¬ Orb (c₁, u) := fun h => hc1 (hOrb_pair _ h).1
        have nv : ¬ Orb (c₁, v) := fun h => hc1 (hOrb_pair _ h).1
        rw [ite_eq_right nu] at ju
        rw [ite_eq_right nv] at jv
        by_cases ho : Orb (u, c₁)
        · rw [ite_eq_left ho] at ju
          rw [ite_eq_left (hiff.1 ho)] at jv
          linarith
        · rw [ite_eq_right ho] at ju
          rw [ite_eq_right (fun h => ho (hiff.2 h))] at jv
          linarith
  have hwalk : ∀ (x z : ℤ × ℤ) (p : starGraph.Walk x z), (∀ u ∈ p.support, u ∈ B) →
      W x = W z := by
    intro x z p hp
    induction p with
    | nil => rfl
    | @cons x' y'' z' h p ih =>
      rw [hstar x' y'' (hp x' (by simp)) (hp y'' (by simp)) h]
      exact ih fun u hu => hp u (by simp [hu])
  have hWB : ∀ b ∈ B, W b = 1 := by
    intro b hb
    obtain ⟨p, hp⟩ := hconn b hb
    obtain ⟨p₀, hp₀⟩ := hconn x₀.1 hx₀.fst_mem
    rw [← hwalk _ _ p hp, hwalk _ _ p₀ hp₀, hW1]
  -- every boundary pair is on the orbit
  have h := hjump y.1 y.2 hy.2.2
  have ho' : ¬ Orb (y.2, y.1) := fun h => hy.2.1 (hOrb_pair _ h).1
  rw [ite_eq_right ho', hWB y.1 hy.fst_mem, hzero y.2 hy.2.1] at h
  by_cases ho : Orb (y.1, y.2)
  · obtain ⟨j, hj, hjy⟩ := ho
    exact ⟨j, by omega, hjy⟩
  · rw [ite_eq_right ho] at h
    norm_num at h

/-! ### Exterior walks -/

/-- One step along the orbit, outside `S` and within sup distance one of the inner vertex. -/
theorem exists_step_walk {S : Set (ℤ × ℤ)} {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair S x) :
    ∃ w : squareLattice.Walk x.2 (bsucc S x).2, w.length ≤ 2 ∧
      ∀ u ∈ w.support, u ∉ S ∧ |u.1 - x.1.1| ≤ 1 ∧ |u.2 - x.1.2| ≤ 1 := by
  obtain ⟨hb, hz, hadj⟩ := hx
  have hc := adj_iff_coord.1 hadj
  by_cases h1 : x.2 + rot (x.2 - x.1) ∈ S
  · have e : (bsucc S x).2 = x.2 := by unfold bsucc; simp [h1]
    rw [e]
    refine ⟨Walk.nil, by simp, fun u hu => ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hu
    subst hu
    refine ⟨hz, ?_, ?_⟩ <;> rw [abs_le] <;> omega
  by_cases h2 : x.1 + rot (x.2 - x.1) ∈ S
  · have e : (bsucc S x).2 = x.2 + rot (x.2 - x.1) := by unfold bsucc; simp [h1, h2]
    rw [e]
    refine ⟨Walk.cons (adj_add_rot hadj x.2) Walk.nil, by simp, fun u hu => ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · refine ⟨hz, ?_, ?_⟩ <;> rw [abs_le] <;> omega
    · refine ⟨h1, ?_, ?_⟩ <;> rw [abs_le] <;> simp only [rot, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;> omega
  · have e : (bsucc S x).2 = x.1 + rot (x.2 - x.1) := by unfold bsucc; simp [h1, h2]
    rw [e]
    have hadj2 : squareLattice.Adj (x.2 + rot (x.2 - x.1)) (x.1 + rot (x.2 - x.1)) := by
      rw [adj_iff_coord]
      simp only [rot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      omega
    refine ⟨Walk.cons (adj_add_rot hadj x.2) (Walk.cons hadj2 Walk.nil), by simp,
      fun u hu => ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · refine ⟨hz, ?_, ?_⟩ <;> rw [abs_le] <;> omega
    · refine ⟨h1, ?_, ?_⟩ <;> rw [abs_le] <;> simp only [rot, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;> omega
    · refine ⟨h2, ?_, ?_⟩ <;> rw [abs_le] <;> simp only [rot, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] <;> omega

/-- **Exterior walks around a filled set.** For a finite star-connected `B`, two vertices outside
`fill B` adjacent to `fill B` (the exterior ends `x.2`, `y.2` of boundary pairs) are joined by a
walk of length at most `8 |B|` outside `fill B` and within sup distance one of `B`. -/
theorem exists_exterior_walk (hB : B.Finite) {b₀ : ℤ × ℤ}
    (hconn : ∀ b ∈ B, ∃ w : starGraph.Walk b₀ b, ∀ u ∈ w.support, u ∈ B)
    {x y : (ℤ × ℤ) × (ℤ × ℤ)} (hx : IsBPair (fill B) x) (hy : IsBPair (fill B) y) :
    ∃ w : squareLattice.Walk x.2 y.2, w.length ≤ 8 * hB.toFinset.card ∧
      ∀ u ∈ w.support, u ∉ fill B ∧ ∃ c ∈ B, |u.1 - c.1| ≤ 1 ∧ |u.2 - c.2| ≤ 1 := by
  obtain ⟨m, hm, hmy⟩ := exists_iterate_eq hB hconn hx hy
  have key : ∀ k, ∃ w : squareLattice.Walk x.2 (bseq (fill B) x k).2, w.length ≤ 2 * k ∧
      ∀ u ∈ w.support, u ∉ fill B ∧ ∃ c ∈ B, |u.1 - c.1| ≤ 1 ∧ |u.2 - c.2| ≤ 1 := by
    intro k
    induction k with
    | zero =>
      rw [bseq_zero]
      refine ⟨Walk.nil, by simp, fun u hu => ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hu
      subst hu
      have := adj_iff_coord.1 hx.2.2
      refine ⟨hx.2.1, x.1, hx.fst_mem, ?_, ?_⟩ <;> rw [abs_le] <;> omega
    | succ k ih =>
      obtain ⟨w, hwl, hws⟩ := ih
      have hp := isBPair_bseq hx k
      obtain ⟨w', hw'l, hw's⟩ := exists_step_walk hp
      refine ⟨(w.append w').copy rfl (by rw [bseq_succ]), ?_, fun u hu => ?_⟩
      · rw [Walk.length_copy, Walk.length_append]; omega
      · rw [Walk.support_copy] at hu
        rcases (Walk.mem_support_append_iff w w').1 hu with h | h
        · exact hws u h
        · obtain ⟨h1, h2, h3⟩ := hw's u h
          exact ⟨h1, _, hp.fst_mem, h2, h3⟩
  obtain ⟨w, hwl, hws⟩ := key m
  refine ⟨w.copy rfl (by rw [hmy]), ?_, fun u hu => ?_⟩
  · rw [Walk.length_copy]
    have := card_pairSet_le hB
    omega
  · rw [Walk.support_copy] at hu
    exact hws u hu

end AhlbergHoffman.R413
