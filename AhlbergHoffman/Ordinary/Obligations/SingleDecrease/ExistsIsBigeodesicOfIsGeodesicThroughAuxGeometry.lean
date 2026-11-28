/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Helpers: centred words of walks through a fixed site

For a walk `p` through a site `w`, the centred word `word p w hw : ℤ → ℤ × ℤ` reads the part of `p` after its
first visit to `w` at the non-negative indices, and the part before that visit, backwards, at the non-positive
ones. It agrees with `i ↦ p.getVert ((length of the part before w) + i)`, lies in the compact box
`box w` of words with `‖word i - w‖_∞ ≤ |i|`, and its window around `0` is a subwalk of `p` as soon as both
parts are long. Both parts are long for the walks of a sequence whose endpoints tend to infinity.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Ordinary.ExistsIsBigeodesicOfIsGeodesicThroughAux

open SimpleGraph AhlbergHoffman.R418.Trap

/-- The step word of a walk centred at a visited vertex `w`: the part after the first visit at the
non-negative indices, the part before it, read backwards, at the negative ones. -/
def word {x z : ℤ × ℤ} (p : grid.Walk x z) (w : ℤ × ℤ) (hw : w ∈ p.support) : ℤ → ℤ × ℤ :=
  fun i => if 0 ≤ i then (p.dropUntil w hw).getVert i.toNat
    else (p.takeUntil w hw).reverse.getVert (-i).toNat

section Word

variable {x z : ℤ × ℤ} (p : grid.Walk x z) (w : ℤ × ℤ) (hw : w ∈ p.support)

theorem word_natCast (n : ℕ) : word p w hw (n : ℤ) = (p.dropUntil w hw).getVert n := by
  simp [word]

theorem word_neg_natCast (n : ℕ) :
    word p w hw (-(n : ℤ)) = (p.takeUntil w hw).reverse.getVert n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [word]
  · have h : ¬ (0 ≤ -(n : ℤ)) := by omega
    simp only [word, h, ↓reduceIte, neg_neg, Int.toNat_natCast]

theorem length_takeUntil_add_length_dropUntil :
    (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
  rw [← Walk.length_append, p.take_spec hw]

/-- The centred word is the walk read from the first visit to `w`, shifted by the length of the part
before it. -/
theorem word_eq_getVert (i : ℤ) :
    word p w hw i = p.getVert ((((p.takeUntil w hw).length : ℕ) : ℤ) + i).toNat := by
  have hsp := p.take_spec hw
  have key : ∀ n : ℕ, p.getVert n = ((p.takeUntil w hw).append (p.dropUntil w hw)).getVert n :=
    fun n => (congrArg (fun r : grid.Walk x z => r.getVert n) hsp).symm
  by_cases hi : 0 ≤ i
  · have hlt : ¬ ((((p.takeUntil w hw).length : ℕ) : ℤ) + i).toNat < (p.takeUntil w hw).length := by
      omega
    simp only [word, hi, ↓reduceIte]
    rw [key, Walk.getVert_append]
    simp only [hlt, ↓reduceIte]
    congr 1
    omega
  · have hle : ((((p.takeUntil w hw).length : ℕ) : ℤ) + i).toNat ≤ (p.takeUntil w hw).length := by
      omega
    simp only [word, hi, ↓reduceIte]
    rw [key, Walk.getVert_append']
    simp only [hle, ↓reduceIte, Walk.getVert_reverse]
    congr 1
    omega

end Word

/-! ### The compact box of centred words -/

/-- Centred words whose value at `i` is within sup distance `|i|` of `w`. -/
def box (w : ℤ × ℤ) : Set (ℤ → ℤ × ℤ) :=
  Set.pi univ fun i : ℤ => {y : ℤ × ℤ | |y.1 - w.1| ≤ |i| ∧ |y.2 - w.2| ≤ |i|}

theorem isCompact_box (w : ℤ × ℤ) : IsCompact (box w) := by
  refine isCompact_univ_pi fun i => ?_
  have : {y : ℤ × ℤ | |y.1 - w.1| ≤ |i| ∧ |y.2 - w.2| ≤ |i|} =
      Icc (w.1 - |i|) (w.1 + |i|) ×ˢ Icc (w.2 - |i|) (w.2 + |i|) := by
    ext y
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    omega
  rw [this]
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).isCompact

theorem word_mem_box {x z : ℤ × ℤ} (p : grid.Walk x z) (w : ℤ × ℤ) (hw : w ∈ p.support) :
    word p w hw ∈ box w := by
  intro i _
  show |(word p w hw i).1 - w.1| ≤ |i| ∧ |(word p w hw i).2 - w.2| ≤ |i|
  by_cases hi : 0 ≤ i
  · obtain ⟨h1, h2⟩ := mem_univ_pi.1 (getVert_mem_pathBox (p.dropUntil w hw)) i.toNat
    have habs : |i| = ((i.toNat : ℕ) : ℤ) := by rw [abs_of_nonneg hi, Int.toNat_of_nonneg hi]
    have e : word p w hw i = (p.dropUntil w hw).getVert i.toNat := by
      rw [← word_natCast p w hw, Int.toNat_of_nonneg hi]
    rw [habs, e]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_univ_pi.1 (getVert_mem_pathBox (p.takeUntil w hw).reverse) (-i).toNat
    have habs : |i| = (((-i).toNat : ℕ) : ℤ) := by
      rw [abs_of_neg (not_le.1 hi), Int.toNat_of_nonneg (by omega)]
    have e : word p w hw i = (p.takeUntil w hw).reverse.getVert (-i).toNat := by
      rw [← word_neg_natCast p w hw, Int.toNat_of_nonneg (by omega), neg_neg]
    rw [habs, e]
    exact ⟨h1, h2⟩

/-! ### Long walks -/

theorem le_length_of_walk {w v : ℤ × ℤ} (r : grid.Walk w v) :
    |v.1 - w.1| ≤ r.length ∧ |v.2 - w.2| ≤ r.length := by
  have h := mem_univ_pi.1 (getVert_mem_pathBox r) r.length
  simpa [Walk.getVert_length] using h

/-- Walks from a fixed vertex to endpoints tending to infinity are eventually long. -/
theorem eventually_le_length {v : ℕ → ℤ × ℤ} (hv : Tendsto v atTop cofinite) (w : ℤ × ℤ)
    (r : ∀ j, grid.Walk w (v j)) (M : ℕ) : ∀ᶠ j in atTop, M ≤ (r j).length := by
  have hfin : {y : ℤ × ℤ | |y.1 - w.1| ≤ M ∧ |y.2 - w.2| ≤ M}.Finite := by
    refine ((Set.finite_Icc (w.1 - M) (w.1 + M)).prod (Set.finite_Icc (w.2 - M) (w.2 + M))).subset ?_
    intro y hy
    simp only [mem_ofPred_eq, abs_le] at hy
    simp only [mem_prod, mem_Icc]
    omega
  filter_upwards [hv.eventually hfin.compl_mem_cofinite] with j hj
  by_contra h
  have h := not_le.1 h
  apply hj
  obtain ⟨h1, h2⟩ := le_length_of_walk (r j)
  have h' : ((r j).length : ℤ) ≤ M := by exact_mod_cast h.le
  exact ⟨h1.trans h', h2.trans h'⟩

/-! ### Windows of a centred word are subwalks of geodesics -/

section Window

variable {ω : Config} {x z : ℤ × ℤ} {p : grid.Walk x z} {w : ℤ × ℤ} {hw : w ∈ p.support}

theorem word_succ_adj (a : ℤ) (ha : 0 ≤ (((p.takeUntil w hw).length : ℕ) : ℤ) + a)
    (hn : ((((p.takeUntil w hw).length : ℕ) : ℤ) + a).toNat < p.length) :
    grid.Adj (word p w hw a) (word p w hw (a + 1)) := by
  rw [word_eq_getVert, word_eq_getVert]
  have : ((((p.takeUntil w hw).length : ℕ) : ℤ) + (a + 1)).toNat =
      ((((p.takeUntil w hw).length : ℕ) : ℤ) + a).toNat + 1 := by omega
  rw [this]
  exact p.adj_getVert_succ hn

theorem passageTime_word (hp : IsGeodesic ω p) (a : ℤ)
    (ha : 0 ≤ (((p.takeUntil w hw).length : ℕ) : ℤ) + a) (n : ℕ)
    (hn : ((((p.takeUntil w hw).length : ℕ) : ℤ) + a).toNat + n ≤ p.length) :
    (passageTime ω (word p w hw a) (word p w hw (a + n)) : ℝ) =
      ∑ i ∈ Finset.range n, R418.Exist.wt ω (word p w hw (a + i)) (word p w hw (a + i + 1)) := by
  set t := ((((p.takeUntil w hw).length : ℕ) : ℤ) + a).toNat with ht
  have hword : ∀ j : ℕ, word p w hw (a + j) = p.getVert (t + j) := fun j => by
    rw [word_eq_getVert]
    congr 1
    omega
  have hword1 : ∀ j : ℕ, word p w hw (a + j + 1) = p.getVert (t + (j + 1)) := fun j => by
    rw [word_eq_getVert]
    congr 1
    omega
  have h0 : word p w hw a = p.getVert t := by
    have := hword 0
    simpa using this
  have hdrop := isGeodesic_drop hp t
  have hlen : n ≤ (p.drop t).length := by
    rw [Walk.drop_length]
    omega
  have := passageTime_getVert hdrop hlen
  simp only [Walk.drop_getVert] at this
  rw [h0, hword n, this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hword k, hword1 k]

end Window

/-! ### The limit word and its geodesic windows -/

section Limit

variable {b z : ℕ → ℤ × ℤ}

/-- A cluster point of the centred words of a sequence of walks through `w` agrees with the words on
every window `[-M, M]` for infinitely many walks. -/
theorem exists_limit_word (w : ℤ × ℤ) (p : ∀ j, grid.Walk (b j) (z j))
    (hw : ∀ j, w ∈ (p j).support) :
    ∃ q : ℤ → ℤ × ℤ, ∀ M : ℕ, ∃ᶠ j in atTop, ∀ i : ℤ, |i| ≤ M → word (p j) w (hw j) i = q i := by
  obtain ⟨q, -, hq⟩ := (isCompact_box w).exists_mapClusterPt_of_frequently (l := atTop)
    (f := fun j => word (p j) w (hw j))
    (Eventually.of_forall fun j => word_mem_box (p j) w (hw j)).frequently
  refine ⟨q, fun M => ?_⟩
  have hnhds : {f : ℤ → ℤ × ℤ | ∀ i ∈ Finset.Icc (-(M : ℤ)) M, f i = q i} ∈ 𝓝 q := by
    have : {f : ℤ → ℤ × ℤ | ∀ i ∈ Finset.Icc (-(M : ℤ)) M, f i = q i} =
        ⋂ i ∈ Finset.Icc (-(M : ℤ)) M, {f | f i = q i} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
    rw [this, Filter.biInter_finset_mem]
    intro i _
    exact (continuous_apply i).continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({q i} : Set (ℤ × ℤ))).mem_nhds rfl)
  refine (mapClusterPt_iff_frequently.1 hq _ hnhds).mono fun j hj i hi => ?_
  exact hj i (Finset.mem_Icc.2 (abs_le.1 hi))

variable {ω : Config} (p : ∀ j, grid.Walk (b j) (z j)) (w : ℤ × ℤ) (hw : ∀ j, w ∈ (p j).support)
  (q : ℤ → ℤ × ℤ)

include hw in
/-- If the words agree with `q` on windows for infinitely many `j`, and the walks go to infinity at both
ends, then every window of `q` is the window of the word of some walk, with room on both sides. -/
theorem exists_window (hb : Tendsto b atTop cofinite) (hz : Tendsto z atTop cofinite)
    (hq : ∀ M : ℕ, ∃ᶠ j in atTop,
      ∀ i : ℤ, |i| ≤ M → word (p j) w (hw j) i = q i) (a : ℤ) (n : ℕ) :
    ∃ j, (∀ i : ℕ, i ≤ n → q (a + i) = word (p j) w (hw j) (a + i)) ∧
      0 ≤ (((((p j).takeUntil w (hw j)).length : ℕ) : ℤ) + a) ∧
      (((((p j).takeUntil w (hw j)).length : ℕ) : ℤ) + a).toNat + n ≤ (p j).length := by
  have h1 := eventually_le_length hb w (fun j => ((p j).takeUntil w (hw j)).reverse) (a.natAbs + n)
  have h2 := eventually_le_length hz w (fun j => (p j).dropUntil w (hw j)) (a.natAbs + n)
  obtain ⟨j, hj, hj1, hj2⟩ := ((hq (a.natAbs + n)).and_eventually (h1.and h2)).exists
  simp only [Walk.length_reverse] at hj1
  have hlen := length_takeUntil_add_length_dropUntil (p j) w (hw j)
  refine ⟨j, fun i hi => ?_, by omega, by omega⟩
  rw [← hj (a + i) (by rw [abs_le]; omega)]

include hw in
/-- A limit of centred words of geodesics through `w`, with both parts diverging, is a bigeodesic. -/
theorem isBigeodesic_of_windows (hp : ∀ j, IsGeodesic ω (p j)) (hb : Tendsto b atTop cofinite)
    (hz : Tendsto z atTop cofinite)
    (hq : ∀ M : ℕ, ∃ᶠ j in atTop, ∀ i : ℤ, |i| ≤ M → word (p j) w (hw j) i = q i) :
    IsBigeodesic ω q := by
  intro a
  refine isRay_of_sums (h := fun k : ℕ => q (a + k)) (fun k => ?_) (fun m => ?_)
  · obtain ⟨j, hag, ha, hlen⟩ := exists_window p w hw q hb hz hq a (k + 1)
    have e0 := hag k (by omega)
    have e1 : q (a + ((k + 1 : ℕ) : ℤ)) = word (p j) w (hw j) (a + k + 1) := by
      rw [hag (k + 1) le_rfl]
      congr 1
      push_cast
      ring
    show grid.Adj (q (a + k)) (q (a + ((k + 1 : ℕ) : ℤ)))
    rw [e0, e1]
    exact word_succ_adj (p := p j) (w := w) (hw := hw j) (a + k) (by omega) (by omega)
  · obtain ⟨j, hag, ha, hlen⟩ := exists_window p w hw q hb hz hq a m
    have h0 : q (a + ((0 : ℕ) : ℤ)) = word (p j) w (hw j) a := by
      simpa using hag 0 (Nat.zero_le _)
    have hm : q (a + (m : ℤ)) = word (p j) w (hw j) (a + m) := hag m le_rfl
    show (passageTime ω (q (a + ((0 : ℕ) : ℤ))) (q (a + (m : ℤ))) : ℝ) =
      ∑ k ∈ Finset.range m, R418.Exist.wt ω (q (a + (k : ℤ))) (q (a + ((k + 1 : ℕ) : ℤ)))
    rw [h0, hm, passageTime_word (hp j) a ha m hlen]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have e : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
    rw [hag k hk.le, hag (k + 1) hk, e]

end Limit

end AhlbergHoffman.Ordinary.ExistsIsBigeodesicOfIsGeodesicThroughAux
