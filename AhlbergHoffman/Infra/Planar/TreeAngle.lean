/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Square
public import AhlbergHoffman.Infra.Planar.TreeSides

/-!
# The circular order of rays and their angles

`treeSBtw_of_eventually_mem`: if three pairwise tree-like rays from a common root eventually have
their angles in sets `A₁, A₂, A₃` such that every choice of angles is in counterclockwise order,
then the rays are in this circular order.

The proof is the box argument. Take a square `[-r, r]²` so large that the rays have parted and
have their final angles before they first reach its boundary. The outer rays `g₁` and `g₃`, closed
by the clockwise arc of the boundary from the exit of `g₃` to the exit of `g₁`, form a lattice
polygon (`polyFn`). The angles force the exit of `g₂` into the interior of that arc, so the vertex
of `g₂` just before its exit lies to the right of the polygon. The right side of the polygon
follows the turns of the line in along `g₁` and out along `g₃`, so the general criterion
`treeSBtw_iff_of_turns` gives the circular order.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

/-! ### Cycles from sequences -/

theorem isCycle_seqWalk {f : ℕ → ℤ × ℤ} (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) {L : ℕ}
    (hL : 3 ≤ L) (h0 : f (0 + L) = f 0)
    (hinj : ∀ i j, 1 ≤ i → i ≤ L → 1 ≤ j → j ≤ L → f i = f j → i = j) :
    ((seqWalk f hf 0 L).copy rfl h0).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.length_copy, length_seqWalk]
  refine ⟨?_, hL⟩
  have hnn : ¬ ((seqWalk f hf 0 L).copy rfl h0).Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_copy, length_seqWalk]; omega
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnn, Walk.support_copy, support_seqWalk,
    List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  simp only [Function.comp_apply, zero_add] at h
  have := hinj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) h
  omega

/-- On a simple cycle with orientation `k`, a neighbour `y` off the cycle of a vertex `b`, entered
from `a` and left towards `c`, has winding number different from `k` exactly when it lies
strictly counterclockwise from `a - b` to `c - b` (to the right of the cycle). -/
theorem winding_ne_iff_of_isCycle {u : ℤ × ℤ} {w : squareLattice.Walk u u} (hw : w.IsCycle)
    {k : ℤ}
    (hk : ∀ a b c y : ℤ × ℤ, (a, b) ∈ w.darts.map (·.toProd) → (b, c) ∈ w.darts.map (·.toProd) →
        squareLattice.Adj b y → y ∉ w.support →
          winding w y = if CcwSBtw (c - b) (y - b) (a - b) then k else k - 1)
    {a b c y : ℤ × ℤ} (h : (a, b) ∈ w.darts.map (·.toProd))
    (h' : (b, c) ∈ w.darts.map (·.toProd)) (hy : squareLattice.Adj b y) (hy' : y ∉ w.support) :
    winding w y ≠ k ↔ CcwSBtw (a - b) (y - b) (c - b) := by
  obtain ⟨da, hda, hdae⟩ := List.mem_map.1 h
  obtain ⟨dc, hdc, hdce⟩ := List.mem_map.1 h'
  have hamem : a ∈ w.support := by
    rw [show a = da.fst from (congrArg Prod.fst hdae).symm]
    exact Walk.dart_fst_mem_support_of_mem_darts _ hda
  have hcmem : c ∈ w.support := by
    rw [show c = dc.snd from (congrArg Prod.snd hdce).symm]
    exact Walk.dart_snd_mem_support_of_mem_darts _ hdc
  have hba : squareLattice.Adj b a := by
    have := da.adj
    rw [show da.fst = a from congrArg Prod.fst hdae,
      show da.snd = b from congrArg Prod.snd hdae] at this
    exact this.symm
  have hbc : squareLattice.Adj b c := by
    have := dc.adj
    rwa [show dc.fst = b from congrArg Prod.fst hdce,
      show dc.snd = c from congrArg Prod.snd hdce] at this
  have n1 : dirIndex (a - b) ≠ dirIndex (y - b) := fun e =>
    hy' (by rw [← eq_of_dirIndex_sub_eq hba hy e]; exact hamem)
  have n2 : dirIndex (y - b) ≠ dirIndex (c - b) := fun e =>
    hy' (by rw [eq_of_dirIndex_sub_eq hy hbc e]; exact hcmem)
  have n3 : dirIndex (a - b) ≠ dirIndex (c - b) := fun e =>
    IsCycle.ne_of_mem hw h h' (eq_of_dirIndex_sub_eq hba hbc e)
  rw [hk a b c y h h' hy hy']
  split_ifs with hs
  · exact ⟨fun h => absurd rfl h, fun h2 => absurd ⟨h2, hs⟩ (not_sbtw_and_sbtw_fin4 _ _ _)⟩
  · exact ⟨fun _ => (sbtw_or_sbtw_fin4 n1 n2 n3).resolve_right hs, fun _ => by omega⟩

/-! ### The polygon of the box argument -/

/-- The polygon of the box argument: out along `b` from `b d` to `b (d + L₁)`, clockwise along the
boundary of the square `[-r, r]²` from position `s` to position `s + L₂`, and back along `a` from
`a (d + L₃)` to `a d`. After its end it continues eastward, so that all its steps are adjacent.
The theorems assume `b (d + L₁) = sqPt r s`, `a (d + L₃) = sqPt r (s + L₂)`, `b d = a d`,
`0 < L₂` and `0 < L₃`. -/
def polyFn (a b : ℕ → ℤ × ℤ) (r s : ℤ) (d L₁ L₂ L₃ : ℕ) (i : ℕ) : ℤ × ℤ :=
  if i ≤ L₁ then b (d + i)
  else if i ≤ L₁ + L₂ then sqPt r (s + ((i - L₁ : ℕ) : ℤ))
  else if i ≤ L₁ + L₂ + L₃ then a (d + (L₁ + L₂ + L₃ - i))
  else ((a d).1 + ((i - (L₁ + L₂ + L₃) : ℕ) : ℤ), (a d).2)

section Polygon

variable {a b : ℕ → ℤ × ℤ} {r s : ℤ} {d L₁ L₂ L₃ : ℕ}

theorem polyFn_b {i : ℕ} (h : i ≤ L₁) : polyFn a b r s d L₁ L₂ L₃ i = b (d + i) := by
  rw [polyFn, ite_eq_left h]

theorem polyFn_arc (hb : b (d + L₁) = sqPt r s) {j : ℕ} (hj : j ≤ L₂) :
    polyFn a b r s d L₁ L₂ L₃ (L₁ + j) = sqPt r (s + j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [add_zero, polyFn_b le_rfl, hb, Nat.cast_zero, add_zero]
  · rw [polyFn, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem polyFn_a (h₂ : 0 < L₂) (ha : a (d + L₃) = sqPt r (s + L₂)) {j : ℕ} (hj : j ≤ L₃) :
    polyFn a b r s d L₁ L₂ L₃ (L₁ + L₂ + j) = a (d + (L₃ - j)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [add_zero, polyFn, ite_eq_right (by omega), ite_eq_left le_rfl, Nat.sub_zero,
      Nat.add_sub_cancel_left, ha]
  · rw [polyFn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2
    omega

theorem polyFn_far (h₂ : 0 < L₂) (h₃ : 0 < L₃) {i : ℕ} (hi : L₁ + L₂ + L₃ ≤ i) :
    polyFn a b r s d L₁ L₂ L₃ i = ((a d).1 + ((i - (L₁ + L₂ + L₃) : ℕ) : ℤ), (a d).2) := by
  rcases hi.lt_or_eq with hi | rfl
  · rw [polyFn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [polyFn, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl]
    simp only [Nat.sub_self, add_zero, Nat.cast_zero]

theorem polyFn_adj (ha : ∀ n, squareLattice.Adj (a n) (a (n + 1)))
    (hb : ∀ n, squareLattice.Adj (b n) (b (n + 1))) (hr : 0 < r)
    (hbL : b (d + L₁) = sqPt r s) (haL : a (d + L₃) = sqPt r (s + L₂)) (h₂ : 0 < L₂)
    (h₃ : 0 < L₃) (n : ℕ) :
    squareLattice.Adj (polyFn a b r s d L₁ L₂ L₃ n) (polyFn a b r s d L₁ L₂ L₃ (n + 1)) := by
  rcases (by omega : n < L₁ ∨ (L₁ ≤ n ∧ n < L₁ + L₂) ∨ (L₁ + L₂ ≤ n ∧ n < L₁ + L₂ + L₃) ∨
      L₁ + L₂ + L₃ ≤ n) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · rw [polyFn_b h.le, polyFn_b (i := n + 1) h, ← add_assoc]
    exact hb _
  · obtain ⟨j, rfl⟩ : ∃ j, n = L₁ + j := ⟨n - L₁, by omega⟩
    rw [polyFn_arc hbL (by omega), show L₁ + j + 1 = L₁ + (j + 1) by ring,
      polyFn_arc hbL (by omega), Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact sqPt_adj hr _
  · obtain ⟨j, rfl⟩ : ∃ j, n = L₁ + L₂ + j := ⟨n - (L₁ + L₂), by omega⟩
    rw [polyFn_a h₂ haL (by omega), show L₁ + L₂ + j + 1 = L₁ + L₂ + (j + 1) by ring,
      polyFn_a h₂ haL (by omega), show d + (L₃ - j) = d + (L₃ - (j + 1)) + 1 by omega]
    exact (ha _).symm
  · rw [polyFn_far h₂ h₃ h, polyFn_far h₂ h₃ (by omega), squareLattice_adj_iff]
    exact Or.inl ⟨by dsimp only; omega, rfl⟩

theorem polyFn_cases (haL : a (d + L₃) = sqPt r (s + L₂))
    (h₂ : 0 < L₂) {i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L₁ + L₂ + L₃) :
    (i ≤ L₁ ∧ polyFn a b r s d L₁ L₂ L₃ i = b (d + i)) ∨
      (L₁ < i ∧ i < L₁ + L₂ ∧ polyFn a b r s d L₁ L₂ L₃ i = sqPt r (s + ((i - L₁ : ℕ) : ℤ))) ∨
      (L₁ + L₂ ≤ i ∧ polyFn a b r s d L₁ L₂ L₃ i = a (d + (L₁ + L₂ + L₃ - i))) := by
  by_cases h₁ : i ≤ L₁
  · exact Or.inl ⟨h₁, polyFn_b h₁⟩
  by_cases h₂' : i < L₁ + L₂
  · refine Or.inr (Or.inl ⟨by omega, h₂', ?_⟩)
    rw [polyFn, ite_eq_right h₁, ite_eq_left h₂'.le]
  · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    obtain ⟨j, rfl⟩ : ∃ j, i = L₁ + L₂ + j := ⟨i - (L₁ + L₂), by omega⟩
    rw [polyFn_a h₂ haL (by omega)]
    congr 2
    omega

theorem polyFn_injOn (hr : 0 < r) (hbL : b (d + L₁) = sqPt r s)
    (haL : a (d + L₃) = sqPt r (s + L₂)) (h₂ : 0 < L₂) (h₂' : (L₂ : ℤ) < 8 * r)
    (hbin : ∀ k < d + L₁, InBox r (b k)) (hain : ∀ k < d + L₃, InBox r (a k))
    (hbinj : Function.Injective b) (hainj : Function.Injective a)
    (hab : ∀ i j, a i = b j → j ≤ d) :
    ∀ i j, 1 ≤ i → i ≤ L₁ + L₂ + L₃ → 1 ≤ j → j ≤ L₁ + L₂ + L₃ →
      polyFn a b r s d L₁ L₂ L₃ i = polyFn a b r s d L₁ L₂ L₃ j → i = j := by
  have key : ∀ i j, 1 ≤ i → i ≤ L₁ + L₂ + L₃ → 1 ≤ j → j ≤ L₁ + L₂ + L₃ → i ≤ j →
      polyFn a b r s d L₁ L₂ L₃ i = polyFn a b r s d L₁ L₂ L₃ j → i = j := by
    intro i j hi hiL hj hjL hij e
    rcases polyFn_cases haL h₂ hi hiL with ⟨hi1, ei⟩ | ⟨hi1, hi2, ei⟩ | ⟨hi1, ei⟩ <;>
    rcases polyFn_cases haL h₂ hj hjL with ⟨hj1, ej⟩ | ⟨hj1, hj2, ej⟩ | ⟨hj1, ej⟩ <;>
    rw [ei, ej] at e
    · have := hbinj e; omega
    · rcases hi1.lt_or_eq with hlt | rfl
      · exact absurd (e ▸ hbin _ (by omega)) (sqPt_mem hr _).2
      · rw [hbL] at e
        have := sqPt_inj hr (by omega) (by omega) e
        omega
    · have := hab _ _ e.symm; omega
    · omega
    · have := sqPt_inj hr (by omega) (by omega) e
      omega
    · rcases (by omega : j = L₁ + L₂ ∨ L₁ + L₂ < j) with rfl | hlt
      · rw [show d + (L₁ + L₂ + L₃ - (L₁ + L₂)) = d + L₃ by omega, haL] at e
        have := sqPt_inj hr (by omega) (by omega) e
        omega
      · exact absurd (e ▸ hain _ (by omega)) (sqPt_mem hr _).2
    · omega
    · omega
    · have := hainj e; omega
  intro i j hi hiL hj hjL e
  rcases le_total i j with h | h
  · exact key i j hi hiL hj hjL h e
  · exact (key j i hj hjL hi hiL h e.symm).symm

end Polygon

/-! ### The box argument -/

/-- First exit of a ray from the open square `(-r, r)²`. -/
theorem exists_exit {f : ℕ → ℤ × ℤ} (hf : IsRay squareLattice f) (r : ℤ) (h0 : InBox r (f 0)) :
    ∃ t, (∀ k < t, InBox r (f k)) ∧ InClosedBox r (f t) ∧ ¬ InBox r (f t) := by
  classical
  have hex : ∃ n, ¬ InBox r (f n) := by
    have hfin : {z : ℤ × ℤ | InBox r z}.Finite :=
      ((Set.finite_Icc (-r) r).prod (Set.finite_Icc (-r) r)).subset fun z hz => by
        have hz' : InBox r z := hz
        unfold InBox at hz'
        simp only [Set.mem_prod, Set.mem_Icc]
        omega
    obtain ⟨n, hn⟩ := Filter.Eventually.exists (f := atTop)
      (hf.tendsto_cofinite hfin.compl_mem_cofinite)
    exact ⟨n, hn⟩
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t := ⟨_, rfl⟩
  have hspec : ¬ InBox r (f t) := by rw [← ht]; exact Nat.find_spec hex
  have hmin : ∀ k < t, InBox r (f k) := fun k hk =>
    not_not.1 (Nat.find_min hex (by rw [ht]; exact hk))
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 :=
    ⟨t - 1, by have : t ≠ 0 := fun h => hspec (h ▸ h0); omega⟩
  refine ⟨t' + 1, hmin, ?_, hspec⟩
  have hprev := hmin t' (by omega)
  have hadj := hf.adj t'
  rw [squareLattice_adj_iff] at hadj
  unfold InBox at hprev
  unfold InClosedBox
  omega

/-- The box argument. Let `a`, `g`, `b` be pairwise tree-like rays from a common root which part
before time `M` and stay in the open square `(-r, r)²` until they first reach its boundary, after
time `M`: `b` at position `s`, `g` at position `s + Lg` and `a` at position `s + La` of the
clockwise boundary, with `0 < Lg < La < 8 r`. Then `g` is between `a` and `b`. -/
theorem treeSBtw_of_exit {a g b : ℕ → ℤ × ℤ} (ha : IsRay squareLattice a)
    (hg : IsRay squareLattice g) (hb : IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b) (hne : a ≠ b) (hag' : a ≠ g)
    (hgb' : g ≠ b) {r s : ℤ} (hr : 0 < r) {M ta tb tg : ℕ}
    (hM : splitIndex a b < M ∧ splitIndex a g < M ∧ splitIndex g b < M) (hta : M < ta)
    (htb : M < tb) (htg : M < tg) (hain : ∀ k < ta, InBox r (a k))
    (hbin : ∀ k < tb, InBox r (b k)) (hgin : ∀ k < tg, InBox r (g k)) {La Lg : ℕ}
    (hLg : 0 < Lg) (hLgLa : Lg < La) (hLa : (La : ℤ) < 8 * r) (hbs : b tb = sqPt r s)
    (has : a ta = sqPt r (s + La)) (hgs : g tg = sqPt r (s + Lg)) : TreeSBtw a g b := by
  have sab := splitIndex_spec hba.symm hne
  obtain ⟨d, hd⟩ : ∃ d, splitIndex a b = d := ⟨_, rfl⟩
  rw [hd] at sab
  obtain ⟨L₁, rfl⟩ : ∃ L₁, tb = d + L₁ := ⟨tb - d, by omega⟩
  obtain ⟨L₃, rfl⟩ : ∃ L₃, ta = d + L₃ := ⟨ta - d, by omega⟩
  have hbd : b d = a d := (sab.1 d le_rfl).symm
  have hab' : ∀ i j, a i = b j → j ≤ d := fun i j e => by
    obtain ⟨rfl, hk⟩ := hab i j e
    by_contra h
    exact sab.2 (hk (d + 1) (by omega))
  -- the polygon
  have hL₂ : 0 < La := by omega
  have hL₃ : 0 < L₃ := by omega
  have hFb : ∀ m, d ≤ m → m ≤ d + L₁ → polyFn a b r s d L₁ La L₃ (m - d) = b m := fun m h1 h2 => by
    rw [polyFn_b (by omega), Nat.add_sub_cancel' h1]
  have hFarc : ∀ j ≤ La, polyFn a b r s d L₁ La L₃ (L₁ + j) = sqPt r (s + j) :=
    fun j hj => polyFn_arc hbs hj
  have hFa : ∀ m, d ≤ m → m ≤ d + L₃ →
      polyFn a b r s d L₁ La L₃ (L₁ + La + (d + L₃ - m)) = a m := fun m h1 h2 => by
    rw [polyFn_a hL₂ has (by omega)]
    congr 1
    omega
  have hFadj := polyFn_adj ha.adj hb.adj hr hbs has hL₂ hL₃
  have hFinj := polyFn_injOn hr hbs has hL₂ hLa (fun k hk => hbin k hk) (fun k hk => hain k hk)
    hb.injective ha.injective hab'
  have hFcases := fun i (hi : 1 ≤ i) (hiL : i ≤ L₁ + La + L₃) =>
    polyFn_cases (a := a) (b := b) (r := r) (s := s) (d := d) (L₁ := L₁) (L₂ := La) (L₃ := L₃)
      has hL₂ hi hiL
  have hF0 : polyFn a b r s d L₁ La L₃ 0 = a d := by rw [polyFn_b (Nat.zero_le _), add_zero, hbd]
  have hFL : polyFn a b r s d L₁ La L₃ (L₁ + La + L₃) = a d := by
    have := hFa d le_rfl (by omega)
    rwa [show d + L₃ - d = L₃ by omega] at this
  generalize polyFn a b r s d L₁ La L₃ = F at hFb hFarc hFa hFadj hFinj hFcases hF0 hFL
  have hF0L : F (0 + (L₁ + La + L₃)) = F 0 := by rw [zero_add, hFL, hF0]
  obtain ⟨P, hP, hdart, hsupp⟩ : ∃ P : squareLattice.Walk (a d) (a d), P.IsCycle ∧
      (∀ j < L₁ + La + L₃, (F j, F (j + 1)) ∈ P.darts.map (·.toProd)) ∧
      (∀ x ∈ P.support, ∃ i ≤ L₁ + La + L₃, F i = x) := by
    refine ⟨((seqWalk F hFadj 0 _).copy rfl hF0L).copy hF0 hF0,
      (Walk.isCycle_copy _ hF0).2 (isCycle_seqWalk hFadj (by omega) hF0L hFinj),
      fun j hj => ?_, fun x hx => ?_⟩
    · rw [Walk.darts_copy, Walk.darts_copy, darts_seqWalk]
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, by simp⟩
    · rw [Walk.support_copy, Walk.support_copy, mem_support_seqWalk_iff] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨i, hi, by rw [zero_add]⟩
  obtain ⟨k₀, -, -, hk₀⟩ := exists_winding_of_isCycle hP
  -- vertices in the open square off the arms are off the polygon
  have hoff : ∀ x, InBox r x → (∀ i, 1 ≤ i → i ≤ L₁ → b (d + i) ≠ x) →
      (∀ m ≤ L₃, a (d + m) ≠ x) → x ∉ P.support := by
    intro x hx hbx hax hmem
    obtain ⟨i, hi, rfl⟩ := hsupp x hmem
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hax 0 (Nat.zero_le _) (by rw [hF0, add_zero])
    rcases hFcases i hi0 hi with ⟨hi1, ei⟩ | ⟨-, -, ei⟩ | ⟨hi1, ei⟩
    · exact hbx i hi0 hi1 ei.symm
    · exact (sqPt_mem hr _).2 (ei ▸ hx)
    · exact hax _ (by omega) ei.symm
  -- the side predicate: winding number different from the orientation
  have key := treeSBtw_iff_of_turns ha hg hb hga hba hne hag' hgb' (fun y => winding P y ≠ k₀)
    {x | x ∈ P.support} (fun u v p hp => by rw [winding_eq_of_walk P p hp]) (K := M)
    (fun k hk hkM y hy hyO => by
      rw [hd] at hk
      have d1 := hdart (L₁ + La + (d + L₃ - (k + 1))) (by omega)
      have d2 := hdart (L₁ + La + (d + L₃ - k)) (by omega)
      rw [hFa (k + 1) (by omega) (by omega),
        show L₁ + La + (d + L₃ - (k + 1)) + 1 = L₁ + La + (d + L₃ - k) by omega,
        hFa k (by omega) (by omega)] at d1
      rw [hFa k (by omega) (by omega),
        show L₁ + La + (d + L₃ - k) + 1 = L₁ + La + (d + L₃ - (k - 1)) by omega,
        hFa (k - 1) (by omega) (by omega)] at d2
      exact winding_ne_iff_of_isCycle hP hk₀ d1 d2 hy hyO)
    (fun k hk hkM y hy hyO => by
      rw [hd] at hk
      have d1 := hdart (k - 1 - d) (by omega)
      have d2 := hdart (k - d) (by omega)
      rw [show k - 1 - d = k - 1 - d by rfl, hFb (k - 1) (by omega) (by omega),
        show k - 1 - d + 1 = k - d by omega, hFb k (by omega) (by omega)] at d1
      rw [hFb k (by omega) (by omega), show k - d + 1 = k + 1 - d by omega,
        hFb (k + 1) (by omega) (by omega)] at d2
      exact winding_ne_iff_of_isCycle hP hk₀ d1 d2 hy hyO)
    (by
      rw [hd]
      intro y hy hyO
      have d1 := hdart (L₁ + La + L₃ - 1) (by omega)
      have d2 := hdart 0 (by omega)
      rw [show L₁ + La + L₃ - 1 = L₁ + La + (d + L₃ - (d + 1)) by omega,
        hFa (d + 1) (by omega) (by omega),
        show L₁ + La + (d + L₃ - (d + 1)) + 1 = L₁ + La + L₃ by omega, hFL] at d1
      rw [hF0, show 0 + 1 = (d + 1) - d by omega, hFb (d + 1) (by omega) (by omega)] at d2
      exact winding_ne_iff_of_isCycle hP hk₀ d1 d2 hy hyO)
    (fun k hk => by
      rw [hd] at hk
      exact hoff _ (hain k (by omega))
        (fun i hi1 _ e => by have := hab' _ _ e.symm; omega)
        (fun m _ e => by have := ha.injective e; omega))
    hM.2.1.le hM.2.2.le (n := tg - 1) (by omega) (by omega)
    (fun k hk1 hk2 hk3 => hoff _ (hgin k (by omega))
      (fun i _ _ e => hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (i := k) (j := d + i) hk2 e.symm)
      (fun m _ e => hag.ne_of_lt_right hga.symm hag' (i := d + m) (j := k) hk1 e))
  refine key.2 ?_
  -- the vertex of `g` before its exit lies to the right of the polygon
  have hy : squareLattice.Adj (sqPt r (s + Lg)) (g (tg - 1)) := by
    rw [← hgs]
    have := hg.adj (tg - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  have hyO : g (tg - 1) ∉ P.support :=
    hoff _ (hgin _ (by omega))
      (fun i _ _ e => hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (i := tg - 1) (j := d + i)
        (by omega) e.symm)
      (fun m _ e => hag.ne_of_lt_right hga.symm hag' (i := d + m) (j := tg - 1) (by omega) e)
  have d1 := hdart (L₁ + (Lg - 1)) (by omega)
  have d2 := hdart (L₁ + Lg) (by omega)
  rw [hFarc (Lg - 1) (by omega), show L₁ + (Lg - 1) + 1 = L₁ + Lg by omega,
    hFarc Lg (by omega)] at d1
  rw [hFarc Lg (by omega), show L₁ + Lg + 1 = L₁ + (Lg + 1) by omega,
    hFarc (Lg + 1) (by omega)] at d2
  refine (winding_ne_iff_of_isCycle hP hk₀ d1 d2 hy hyO).2 ?_
  have h := ccwSBtw_sqPt_inward hr (s + Lg) hy (hgin _ (by omega))
  rwa [show s + ((Lg - 1 : ℕ) : ℤ) = s + Lg - 1 by omega,
    show s + ((Lg + 1 : ℕ) : ℤ) = s + Lg + 1 by omega]

/-- Circular order from angles: if three pairwise tree-like rays from a common root eventually
have angles in sets `A₁, A₂, A₃` all of whose choices are in counterclockwise order, the rays are
in this circular order. -/
theorem treeSBtw_of_eventually_mem {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₁ : IsRay squareLattice g₁)
    (h₂ : IsRay squareLattice g₂) (h₃ : IsRay squareLattice g₃) (h₂₀ : g₂ 0 = g₁ 0)
    (h₃₀ : g₃ 0 = g₁ 0) (h₁₂ : TreeLike g₁ g₂) (h₂₃ : TreeLike g₂ g₃) (h₁₃ : TreeLike g₁ g₃)
    {A₁ A₂ A₃ : Set Real.Angle} (hA : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ∀ a₃ ∈ A₃, sbtw a₁ a₂ a₃)
    (hg₁ : ∀ᶠ n in atTop, latticeAngle (g₁ n) ∈ A₁)
    (hg₂ : ∀ᶠ n in atTop, latticeAngle (g₂ n) ∈ A₂)
    (hg₃ : ∀ᶠ n in atTop, latticeAngle (g₃ n) ∈ A₃) : TreeSBtw g₁ g₂ g₃ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg₁.and (hg₂.and hg₃))
  have hne₁₂ : g₁ ≠ g₂ := fun e => by
    obtain ⟨x1, x2, x3⟩ := hN N le_rfl
    rw [e] at x1
    exact sbtw_irrefl_left (hA _ x1 _ x2 _ x3)
  have hne₂₃ : g₂ ≠ g₃ := fun e => by
    obtain ⟨x1, x2, x3⟩ := hN N le_rfl
    rw [e] at x2
    exact sbtw_irrefl_right (hA _ x1 _ x2 _ x3)
  have hne₁₃ : g₁ ≠ g₃ := fun e => by
    obtain ⟨x1, x2, x3⟩ := hN N le_rfl
    rw [e] at x1
    exact sbtw_irrefl_left_right (hA _ x1 _ x2 _ x3)
  -- a square containing the rays until they have parted and have their final angles
  obtain ⟨M, hM⟩ : ∃ M, N < M ∧ splitIndex g₁ g₃ < M ∧ splitIndex g₁ g₂ < M ∧
      splitIndex g₂ g₃ < M :=
    ⟨N + splitIndex g₁ g₃ + splitIndex g₁ g₂ + splitIndex g₂ g₃ + 1, by omega, by omega, by omega,
      by omega⟩
  obtain ⟨B₁, hB₁⟩ := exists_bound_range (fun k => |(g₁ k).1| + |(g₁ k).2|) M
  obtain ⟨B₂, hB₂⟩ := exists_bound_range (fun k => |(g₂ k).1| + |(g₂ k).2|) M
  obtain ⟨B₃, hB₃⟩ := exists_bound_range (fun k => |(g₃ k).1| + |(g₃ k).2|) M
  obtain ⟨r, hr, hr₁, hr₂, hr₃⟩ : ∃ r : ℤ, 0 < r ∧ B₁ ≤ r ∧ B₂ ≤ r ∧ B₃ ≤ r :=
    ⟨max (max B₁ B₂) (max B₃ 1), by omega, by omega, by omega, by omega⟩
  have inbox : ∀ (f : ℕ → ℤ × ℤ) (B : ℤ), (∀ k ≤ M, |(f k).1| + |(f k).2| < B) → B ≤ r →
      ∀ k ≤ M, InBox r (f k) := by
    intro f B hB hBr k hk
    have h := hB k hk
    have := abs_nonneg (f k).1
    have := abs_nonneg (f k).2
    have := le_abs_self (f k).1
    have := neg_abs_le (f k).1
    have := le_abs_self (f k).2
    have := neg_abs_le (f k).2
    unfold InBox
    omega
  obtain ⟨ta, hain, hacl, hanot⟩ := exists_exit h₁ r (inbox g₁ B₁ hB₁ hr₁ 0 (Nat.zero_le _))
  obtain ⟨tg, hgin, hgcl, hgnot⟩ := exists_exit h₂ r (inbox g₂ B₂ hB₂ hr₂ 0 (Nat.zero_le _))
  obtain ⟨tb, hbin, hbcl, hbnot⟩ := exists_exit h₃ r (inbox g₃ B₃ hB₃ hr₃ 0 (Nat.zero_le _))
  have hta : M < ta := by
    by_contra h; exact hanot (inbox g₁ B₁ hB₁ hr₁ ta (by omega))
  have htg : M < tg := by
    by_contra h; exact hgnot (inbox g₂ B₂ hB₂ hr₂ tg (by omega))
  have htb : M < tb := by
    by_contra h; exact hbnot (inbox g₃ B₃ hB₃ hr₃ tb (by omega))
  -- the exit positions on the clockwise boundary
  obtain ⟨s, -, -, hbs⟩ := exists_sqPt_eq hr 0 hbcl hbnot
  rw [zero_add] at hbs
  obtain ⟨La, hLa0, hLa8, has⟩ := exists_sqPt_eq hr s hacl hanot
  obtain ⟨Lg, hLg0, hLg8, hgs⟩ := exists_sqPt_eq hr s hgcl hgnot
  obtain ⟨La, rfl⟩ := Int.eq_ofNat_of_zero_le hLa0
  obtain ⟨Lg, rfl⟩ := Int.eq_ofNat_of_zero_le hLg0
  have θ := hA _ (hN ta (by omega)).1 _ (hN tg (by omega)).2.1 _ (hN tb (by omega)).2.2
  rw [← has, ← hgs, ← hbs] at θ
  have hLa : 0 < La := by
    rcases Nat.eq_zero_or_pos La with h | h
    · subst h
      simp only [Nat.cast_zero, add_zero] at θ
      exact absurd θ sbtw_irrefl_left_right
    · exact h
  have hLg : 0 < Lg := by
    rcases Nat.eq_zero_or_pos Lg with h | h
    · subst h
      simp only [Nat.cast_zero, add_zero] at θ
      exact absurd θ sbtw_irrefl_right
    · exact h
  have hLgLa : Lg < La := by
    rcases lt_trichotomy Lg La with h | rfl | h
    · exact h
    · exact absurd θ sbtw_irrefl_left
    · have h' := sbtw_latticeAngle_sqPt hr (s := s) (s₁ := s + La) (s₂ := s + Lg) (by omega)
        (by omega) (by omega)
      exact absurd h'.cyclic_right (sbtw_asymm θ)
  exact treeSBtw_of_exit h₁ h₂ h₃ h₂₀ h₃₀ h₁₂ h₂₃ h₁₃ hne₁₃ hne₁₂ hne₂₃ hr
    ⟨hM.2.1, hM.2.2.1, hM.2.2.2⟩ hta htb htg hain hbin hgin hLg hLgLa hLa8 hbs.symm has.symm
    hgs.symm

end AhlbergHoffman.Planar
