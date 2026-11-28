/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.PrimaryShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.Reindex
public import AhlbergHoffman.Strict.R415.Recipes.Output.ChainCovariance
public import AhlbergHoffman.Strict.Roads.OccurrenceCost
public import AhlbergHoffman.Infra.Shape.Cylinder
import Mathlib.Tactic

/-! # The total primary pieces under a reindexing translation

Let the baseline `R` be the reindexed translate of `R'` (`R(u + m) = R'(u) + z`, clock raised by
`c`), let every wall `W (i + c)` be the translate of `W' i` by `z` with the same clock, and let the
offsets satisfy `o (i + c) = o' i + c s`. Then, on every input:
* the windows of slot `i + c` for `(R, W)` are the windows of slot `i` for `(R', W')` with the
  baseline occurrences moved by `m`, so the canonical pairs move by `(m, 0)`
  (`canonicalWindowPair_of_iff`) and the fallback `⌈cutParameter⌉` moves by `m` too: the total
  cuts move by `m` (`primaryCutOccurrence_reindex`);
* the total baseline pieces, and the total crossings of two routes with the same wall occurrences
  and translated walks, are translated by `z` (`walkShift_totalPrimaryBaseline`,
  `walkShift_totalPrimaryCrossing`): each attachment test holds on one side exactly when it holds
  on the other.
Translated walks have the same cost in the translated environment (`walkCost_of_walkShift`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

open AhlbergHoffman.Strict.R415.Deterministic.Slots AhlbergHoffman.Strict.R415.Recipes.Output

/-! ### Translated walks -/

/-- Walks whose supports are translates are translates. -/
theorem walkShift_of_support {x y x' y' : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'}
    {z : ℤ × ℤ} (h : p.support = q.support.map (· + z)) : WalkShift p q z := by
  have hlen : p.length = q.length := by
    have := congrArg List.length h
    simp only [List.length_map, SimpleGraph.Walk.length_support] at this
    omega
  have key : ∀ n, n ≤ p.length → p.getVert n = q.getVert n + z := by
    intro n hn
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hn,
      SimpleGraph.Walk.getVert_eq_support_getElem q (hlen ▸ hn), List.getElem_of_eq h,
      List.getElem_map]
  refine ⟨hlen, fun n => ?_⟩
  by_cases hn : n ≤ p.length
  · exact key n hn
  · have h1 := key p.length le_rfl
    rw [SimpleGraph.Walk.getVert_length, hlen, SimpleGraph.Walk.getVert_length] at h1
    rw [SimpleGraph.Walk.getVert_of_length_le p (by omega),
      SimpleGraph.Walk.getVert_of_length_le q (by omega), h1]

/-- Equal path records give translates by `0`. -/
theorem walkShift_of_eq {x y x' y' : ℤ × ℤ} {p : grid.Walk x y} {q : grid.Walk x' y'}
    (h : (⟨x, y, p⟩ : SIPath) = ⟨x', y', q⟩) : WalkShift p q 0 := by
  cases h
  exact WalkShift.refl _

/-- Translated walks have the same cost in the translated environment. -/
theorem walkCost_of_walkShift (c : Config) {x y x' y' : ℤ × ℤ} {p : grid.Walk x y}
    {q : grid.Walk x' y'} {z : ℤ × ℤ} (h : WalkShift p q z) :
    walkCost c p = walkCost (Shape.shift z c) q := by
  apply NNReal.coe_injective
  rw [Roads.walkCost_eq_sum_getVert, Roads.walkCost_eq_sum_getVert]
  refine Fintype.sum_equiv (finCongr h.1) _ _ fun j => ?_
  rw [Shape.shift_apply_apply]
  congr 2
  apply Subtype.ext
  rw [Bridge.coe_edgeShift]
  simp only [finCongr_apply, Fin.val_cast, Sym2.map_mk, h.2]

/-- det8's forward portions are the replacement layer's. -/
theorem slots_forwardPortion_eq (R : ParametrizedWalk) (i j : ℤ) (h : i ≤ j) :
    Deterministic.Slots.forwardPortion R i j h = Deterministic.Replacement.forwardPortion R i j h :=
  rfl

/-- Forward portions of det8 of a road and of its reindexed translate are translated. -/
theorem walkShift_slotsForwardPortion (R R' : ParametrizedWalk) (m : ℤ) (z : ℤ × ℤ)
    (hv : ∀ q, R.1.1 (q + m) = R'.1.1 q + z) {a b a₁ b₁ : ℤ} (ha : a₁ = a + m)
    (hb : b₁ = b + m) (hab₁ : a₁ ≤ b₁) (hab : a ≤ b) :
    WalkShift (Deterministic.Slots.forwardPortion R a₁ b₁ hab₁)
      (Deterministic.Slots.forwardPortion R' a b hab) z := by
  rw [slots_forwardPortion_eq, slots_forwardPortion_eq]
  exact walkShift_forwardPortion R R' m z hv ha hb hab₁ hab

/-! ### Windows, canonical pairs and total cuts -/

/-- Canonical pairs of two window families related by a reindexing of the baseline. -/
theorem canonicalWindowPair_of_iff {X X' : ParametrizedWalk × ParametrizedWalk}
    {a b e f a' b' e' f' : ℝ} (m : ℤ)
    (hiff : ∀ i j, P1.windowMeeting a b e f X (i + m) j ↔ P1.windowMeeting a' b' e' f' X' i j)
    (hex : ∃ i j, P1.windowMeeting a b e f X i j)
    (hex' : ∃ i j, P1.windowMeeting a' b' e' f' X' i j) :
    P1.canonicalWindowPair a b e f ⟨X, hex⟩ =
      P1.canonicalWindowPair a' b' e' f' ⟨X', hex'⟩ + (m, 0) := by
  set q := P1.canonicalWindowPair a' b' e' f' ⟨X', hex'⟩ with hq
  obtain ⟨hE, hfst, hsnd⟩ := P1.canonicalWindowPair_spec a' b' e' f' ⟨X', hex'⟩
  rw [P1.canonicalWindowPair_eq_iff]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  refine ⟨(hiff _ _).mpr hE, ?_, ?_⟩
  · intro k l hkl
    have := hfst (k - m) l ((hiff (k - m) l).mp (by rwa [sub_add_cancel]))
    change q.1 + m ≤ k
    linarith
  · intro l hl
    exact hsnd l ((hiff q.1 l).mp hl)

section Reindex

variable {R R' W W' : ParametrizedWalk} (m : ℤ) (z : ℤ × ℤ) (c : ℤ)
  (hv : ∀ i, R.1.1 (i + m) = R'.1.1 i + z) (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c)
  (hw : ∀ i, W.1.1 i = W'.1.1 i + z) (hwc : W.1.2 = W'.1.2)
include hv hc hw hwc

/-- The windows of slot `i₁ = i + c` for `(R, W)` are those of slot `i` for `(R', W')`. -/
theorem window_iff_reindex (s ε δ off off' : ℝ) (i₁ i : ℤ) (hi : i₁ = i + c)
    (hoff : off = off' + c * s) (l r : ℤ) :
    P1.windowMeeting ((i₁ : ℝ) - ε) (i₁ + ε) (i₁ * s - off - δ) (i₁ * s - off + δ) (R, W)
        (l + m) r ↔
      P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - off' - δ) (i * s - off' + δ) (R', W') l r := by
  subst hi hoff
  have h := PilotReplacement.windowMeeting_reindex m z c hv hc hw hwc ((i : ℝ) - ε) (i + ε)
    (i * s - off' - δ) (i * s - off' + δ) l r
  have e1 : ((i + c : ℤ) : ℝ) - ε = ((i : ℝ) - ε) + c := by push_cast; ring
  have e2 : ((i + c : ℤ) : ℝ) + ε = ((i : ℝ) + ε) + c := by push_cast; ring
  have e3 : ((i + c : ℤ) : ℝ) * s - (off' + c * s) - δ = (i : ℝ) * s - off' - δ := by
    push_cast; ring
  have e4 : ((i + c : ℤ) : ℝ) * s - (off' + c * s) + δ = (i : ℝ) * s - off' + δ := by
    push_cast; ring
  rw [e1, e2, e3, e4]
  exact h

/-- **The total cut moves by the baseline's index shift**, in both branches. -/
theorem primaryCutOccurrence_reindex (s off off' ε δ : ℝ) (i₁ i : ℤ) (hi : i₁ = i + c)
    (hoff : off = off' + c * s) :
    primaryCutOccurrence R W (i₁ : ℝ) s off ε δ = primaryCutOccurrence R' W' (i : ℝ) s off' ε δ + m := by
  have hiff := window_iff_reindex m z c hv hc hw hwc s ε δ off off' i₁ i hi hoff
  unfold primaryCutOccurrence
  by_cases hn' : ∃ a b, P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - off' - δ)
      (i * s - off' + δ) (R', W') a b
  · have hn : ∃ a b, P1.windowMeeting ((i₁ : ℝ) - ε) (i₁ + ε) (i₁ * s - off - δ)
        (i₁ * s - off + δ) (R, W) a b := by
      obtain ⟨a, b, h⟩ := hn'
      exact ⟨a + m, b, (hiff a b).mpr h⟩
    rw [dite_eq_left hn, dite_eq_left hn', canonicalWindowPair_of_iff m hiff hn hn']
    rfl
  · have hn : ¬∃ a b, P1.windowMeeting ((i₁ : ℝ) - ε) (i₁ + ε) (i₁ * s - off - δ)
        (i₁ * s - off + δ) (R, W) a b := by
      rintro ⟨a, b, h⟩
      exact hn' ⟨a - m, b, (hiff (a - m) b).mp (by rwa [sub_add_cancel])⟩
    rw [dite_eq_right hn, dite_eq_right hn', show (i₁ : ℝ) = (i : ℝ) + c by rw [hi]; push_cast; ring,
      PilotReplacement.cutParameter_reindex m c hc (i : ℝ)]
    exact Int.ceil_add_intCast _ _

end Reindex

/-! ### Total pieces -/

section Pieces

variable {R R' : ParametrizedWalk} {W W' : ℤ → ParametrizedWalk} (m c : ℤ) (z : ℤ × ℤ)
  (s ε δ : ℝ) {o o' : ℤ → ℝ} (hε : 2 * ε < 1)
  (hv : ∀ u, R.1.1 (u + m) = R'.1.1 u + z) (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c)
  (hW : ∀ i₁ i, i₁ = i + c → ∀ u, (W i₁).1.1 u = (W' i).1.1 u + z)
  (hWc : ∀ i₁ i, i₁ = i + c → (W i₁).1.2 = (W' i).1.2)
  (ho : ∀ i₁ i, i₁ = i + c → o i₁ = o' i + c * s)
include hv hc hW hWc ho

theorem cut_reindex (i₁ i : ℤ) (hi : i₁ = i + c) :
    primaryCutOccurrence R (W i₁) (i₁ : ℝ) s (o i₁) ε δ =
      primaryCutOccurrence R' (W' i) (i : ℝ) s (o' i) ε δ + m :=
  primaryCutOccurrence_reindex m z c hv hc (hW i₁ i hi) (hWc i₁ i hi) s (o i₁) (o' i) ε δ i₁ i hi
    (ho i₁ i hi)

/-- The total cut vertices are translated. -/
theorem totalPrimaryVertex_reindex (i₁ i : ℤ) (hi : i₁ = i + c) :
    totalPrimaryVertex R W s ε δ o i₁ = totalPrimaryVertex R' W' s ε δ o' i + z := by
  unfold totalPrimaryVertex
  rw [cut_reindex m c z s ε δ hv hc hW hWc ho i₁ i hi, hv]

/-- The total baseline pieces are translated. -/
theorem walkShift_totalPrimaryBaseline (i₁ i : ℤ) (hi : i₁ = i + c) :
    WalkShift (totalPrimaryBaseline R W s ε δ o hε i₁) (totalPrimaryBaseline R' W' s ε δ o' hε i) z := by
  unfold totalPrimaryBaseline
  exact walkShift_slotsForwardPortion R R' m z hv (cut_reindex m c z s ε δ hv hc hW hWc ho i₁ i hi)
    (cut_reindex m c z s ε δ hv hc hW hWc ho (i₁ + 1) (i + 1) (by rw [hi]; ring)) _ _

end Pieces

/-! ### Branches of the total crossing -/

section Branches

variable (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk) (s ε δ : ℝ) (o : ℤ → ℝ)
  (hε : 2 * ε < 1) (i a b : ℤ) (p : SIPath)

theorem crossing_eq_of_not₀
    (h₀ : ¬∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r) :
    totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)) =
      totalPrimaryBaseline R W s ε δ o hε i := by
  unfold totalPrimaryCrossing
  exact dite_eq_right h₀

theorem crossing_eq_of_not₁
    (h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r)
    (h₁ : ¬∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
      (R, W (i + 1)) l r) :
    totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)) =
      totalPrimaryBaseline R W s ε δ o hε i := by
  unfold totalPrimaryCrossing
  exact (dite_eq_left h₀).trans (dite_eq_right h₁)

theorem crossing_eq_of_not_t
    (h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r)
    (h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
      (R, W (i + 1)) l r)
    (ht : ¬(p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 ≤ a ∧
      b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2)) :
    totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)) =
      totalPrimaryBaseline R W s ε δ o hε i := by
  unfold totalPrimaryCrossing
  exact (dite_eq_left h₀).trans ((dite_eq_left h₁).trans (dite_eq_right ht))

theorem crossing_eq_of_pass
    (h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r)
    (h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
      (R, W (i + 1)) l r)
    (ht : p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 ≤ a ∧
      b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2) :
    totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)) =
      (((Deterministic.Slots.forwardPortion (W i)
          (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 a ht.2.2.1).append
        (p.walk.copy ht.1 ht.2.1)).append
        (Deterministic.Slots.forwardPortion (W (i + 1)) b
          (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2 ht.2.2.2)).copy
        (primaryCut_vertex_eq_wall R (W i) i s (o i) ε δ h₀).symm
        (primaryCut_vertex_eq_wall R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ h₁).symm := by
  unfold totalPrimaryCrossing
  exact (dite_eq_left h₀).trans ((dite_eq_left h₁).trans (dite_eq_left ht))

end Branches

section Crossing

variable {R R' : ParametrizedWalk} {W W' : ℤ → ParametrizedWalk} (m c : ℤ) (z : ℤ × ℤ)
  (s ε δ : ℝ) {o o' : ℤ → ℝ} (hε : 2 * ε < 1)
  (hv : ∀ u, R.1.1 (u + m) = R'.1.1 u + z) (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c)
  (hW : ∀ i₁ i, i₁ = i + c → ∀ u, (W i₁).1.1 u = (W' i).1.1 u + z)
  (hWc : ∀ i₁ i, i₁ = i + c → (W i₁).1.2 = (W' i).1.2)
  (ho : ∀ i₁ i, i₁ = i + c → o i₁ = o' i + c * s)
include hv hc hW hWc ho

/-- **The total crossings of two routes with the same wall occurrences and translated walks are
translated.** -/
theorem walkShift_totalPrimaryCrossing (i₁ i : ℤ) (hi : i₁ = i + c)
    (q q' : Option ((ℤ × ℤ) × SIPath))
    (hq : (q = none ∧ q' = none) ∨ ∃ a b P P', q = some ((a, b), P) ∧ q' = some ((a, b), P') ∧
      WalkShift P.walk P'.walk z) :
    WalkShift (totalPrimaryCrossing R W s ε δ o hε i₁ q)
      (totalPrimaryCrossing R' W' s ε δ o' hε i q') z := by
  have hbase := walkShift_totalPrimaryBaseline m c z s ε δ hε hv hc hW hWc ho i₁ i hi
  have hi1 : i₁ + 1 = (i + 1) + c := by rw [hi]; ring
  rcases hq with ⟨rfl, rfl⟩ | ⟨a, b, P, P', rfl, rfl, hP⟩
  · exact hbase
  have hiff₀ := window_iff_reindex m z c hv hc (hW i₁ i hi) (hWc i₁ i hi) s ε δ (o i₁) (o' i)
    i₁ i hi (ho i₁ i hi)
  have hiff₁ := window_iff_reindex m z c hv hc (hW _ _ hi1) (hWc _ _ hi1) s ε δ (o (i₁ + 1))
    (o' (i + 1)) (i₁ + 1) (i + 1) hi1 (ho _ _ hi1)
  by_cases h₀' : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o' i - δ) (i * s - o' i + δ) (R', W' i) l r
  swap
  · have h₀ : ¬∃ l r, P1.windowMeeting ((i₁ : ℝ) - ε) (i₁ + ε)
        (i₁ * s - o i₁ - δ) (i₁ * s - o i₁ + δ) (R, W i₁) l r := by
      rintro ⟨l, r, h⟩
      exact h₀' ⟨l - m, r, (hiff₀ (l - m) r).mp (by rwa [sub_add_cancel])⟩
    rw [crossing_eq_of_not₀ R W s ε δ o hε i₁ a b P h₀,
      crossing_eq_of_not₀ R' W' s ε δ o' hε i a b P' h₀']
    exact hbase
  have h₀ : ∃ l r, P1.windowMeeting ((i₁ : ℝ) - ε) (i₁ + ε)
      (i₁ * s - o i₁ - δ) (i₁ * s - o i₁ + δ) (R, W i₁) l r := by
    obtain ⟨l, r, h⟩ := h₀'
    exact ⟨l + m, r, (hiff₀ l r).mpr h⟩
  by_cases h₁' : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o' (i + 1) - δ) ((i + 1 : ℤ) * s - o' (i + 1) + δ)
      (R', W' (i + 1)) l r
  swap
  · have h₁ : ¬∃ l r, P1.windowMeeting ((i₁ + 1 : ℤ) - ε) ((i₁ + 1 : ℤ) + ε)
        ((i₁ + 1 : ℤ) * s - o (i₁ + 1) - δ) ((i₁ + 1 : ℤ) * s - o (i₁ + 1) + δ)
        (R, W (i₁ + 1)) l r := by
      rintro ⟨l, r, h⟩
      exact h₁' ⟨l - m, r, (hiff₁ (l - m) r).mp (by rwa [sub_add_cancel])⟩
    rw [crossing_eq_of_not₁ R W s ε δ o hε i₁ a b P h₀ h₁,
      crossing_eq_of_not₁ R' W' s ε δ o' hε i a b P' h₀' h₁']
    exact hbase
  have h₁ : ∃ l r, P1.windowMeeting ((i₁ + 1 : ℤ) - ε) ((i₁ + 1 : ℤ) + ε)
      ((i₁ + 1 : ℤ) * s - o (i₁ + 1) - δ) ((i₁ + 1 : ℤ) * s - o (i₁ + 1) + δ)
      (R, W (i₁ + 1)) l r := by
    obtain ⟨l, r, h⟩ := h₁'
    exact ⟨l + m, r, (hiff₁ l r).mpr h⟩
  have hl : (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i₁), h₀⟩).2 =
      (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' i), h₀'⟩).2 := by
    rw [canonicalWindowPair_of_iff m hiff₀ h₀ h₀', Prod.snd_add, add_zero]
  have hr : (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i₁ + 1)), h₁⟩).2 =
      (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' (i + 1)), h₁'⟩).2 := by
    rw [canonicalWindowPair_of_iff m hiff₁ h₁ h₁', Prod.snd_add, add_zero]
  have hstart : P.start = P'.start + z := by
    have h0 := hP.2 0
    simpa only [SimpleGraph.Walk.getVert_zero] using h0
  have hfinish : P.finish = P'.finish + z := by
    have h1 := hP.2 P.walk.length
    rw [SimpleGraph.Walk.getVert_length, hP.1, SimpleGraph.Walk.getVert_length] at h1
    exact h1
  have hwa := hW i₁ i hi a
  have hwb := hW _ _ hi1 b
  by_cases ht' : P'.start = (W' i).1.1 a ∧ P'.finish = (W' (i + 1)).1.1 b ∧
      (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' i), h₀'⟩).2 ≤ a ∧
      b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' (i + 1)), h₁'⟩).2
  · have ht : P.start = (W i₁).1.1 a ∧ P.finish = (W (i₁ + 1)).1.1 b ∧
        (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i₁), h₀⟩).2 ≤ a ∧
        b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i₁ + 1)), h₁⟩).2 := by
      rw [hstart, hfinish, hwa, hwb, hl, hr, ht'.1, ht'.2.1]
      exact ⟨rfl, rfl, ht'.2.2.1, ht'.2.2.2⟩
    rw [crossing_eq_of_pass R W s ε δ o hε i₁ a b P h₀ h₁ ht,
      crossing_eq_of_pass R' W' s ε δ o' hε i a b P' h₀' h₁' ht']
    refine (WalkShift.copy_left _ _).mpr ((WalkShift.copy_right _ _).mpr
      (WalkShift.append (WalkShift.append ?_ ((WalkShift.copy_left _ _).mpr
        ((WalkShift.copy_right _ _).mpr hP))) ?_))
    · exact walkShift_slotsForwardPortion (W i₁) (W' i) 0 z
        (fun u => by rw [add_zero]; exact hW i₁ i hi u)
        (by rw [hl, add_zero]) (by rw [add_zero]) _ _
    · exact walkShift_slotsForwardPortion (W (i₁ + 1)) (W' (i + 1)) 0 z
        (fun u => by rw [add_zero]; exact hW _ _ hi1 u) (by rw [add_zero]) (by rw [hr, add_zero]) _ _
  · have ht : ¬(P.start = (W i₁).1.1 a ∧ P.finish = (W (i₁ + 1)).1.1 b ∧
        (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i₁), h₀⟩).2 ≤ a ∧
        b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i₁ + 1)), h₁⟩).2) := by
      rw [hstart, hfinish, hwa, hwb, hl, hr]
      exact fun h => ht' ⟨add_right_cancel h.1, add_right_cancel h.2.1, h.2.2.1, h.2.2.2⟩
    rw [crossing_eq_of_not_t R W s ε δ o hε i₁ a b P h₀ h₁ ht,
      crossing_eq_of_not_t R' W' s ε δ o' hε i a b P' h₀' h₁' ht']
    exact hbase

end Crossing

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
