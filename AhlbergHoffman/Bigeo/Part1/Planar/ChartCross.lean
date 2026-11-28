/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart
public import AhlbergHoffman.Infra.Planar.Strip

/-!
# Planar crossings in chart coordinates

Deterministic crossing statements, transported through lattice symmetries.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open SimpleGraph
open Planar

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Exchange the two chart coordinates. -/
def chartSwap : grid →g squareLattice where
  toFun v := (J.x2 v, J.x1 v)
  map_rel' h := by
    have h' := J.F.adj_grid h
    rw [squareLattice_adj_iff] at h' ⊢
    dsimp [Chart.x1, Chart.x2]
    omega

/-- Rotate the chart coordinates by a quarter turn. -/
def chartTurn : grid →g squareLattice where
  toFun v := (-J.x2 v, J.x1 v)
  map_rel' h := by
    have h' := J.F.adj_grid h
    rw [squareLattice_adj_iff] at h' ⊢
    dsimp [Chart.x1, Chart.x2]
    omega

theorem chartSwap_injective : Function.Injective (chartSwap J) := by
  intro x y h
  apply J.F.R.injective
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem chartTurn_injective : Function.Injective (chartTurn J) := by
  intro x y h
  apply J.F.R.injective
  refine Prod.ext (congrArg Prod.snd h) ?_
  have := congrArg Prod.fst h
  change -J.x2 x = -J.x2 y at this
  exact neg_injective this

/-- Pull a common vertex back through an injective graph homomorphism. -/
theorem common_support_of_map {G H : SimpleGraph (ℤ × ℤ)} (φ : G →g H)
    (hi : Function.Injective φ) {p p' q q' : ℤ × ℤ} (P : G.Walk p p') (Q : G.Walk q q')
    (h : ∃ v, v ∈ (P.map φ).support ∧ v ∈ (Q.map φ).support) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  obtain ⟨v, hvP, hvQ⟩ := h
  rw [Walk.support_map, List.mem_map] at hvP hvQ
  obtain ⟨x, hx, hxy⟩ := hvP
  obtain ⟨y, hy, hyv⟩ := hvQ
  have : x = y := hi (hxy.trans hyv.symm)
  exact ⟨x, hx, this ▸ hy⟩

/-- Strip crossing in chart coordinates. -/
theorem exists_mem_support_of_chartStrip {p p' q q' : ℤ × ℤ} (P : grid.Walk p p') (Q : grid.Walk q q')
    {a b : ℤ} (hP : ∀ v ∈ P.support, a ≤ J.x2 v ∧ J.x2 v ≤ b)
    (hQ : ∀ v ∈ Q.support, a ≤ J.x2 v ∧ J.x2 v ≤ b)
    (hp : J.x2 p = a) (hq : J.x2 q = a) (hp' : J.x2 p' = b) (hq' : J.x2 q' = b)
    (hpq : J.x1 p < J.x1 q) (hqp' : J.x1 q' < J.x1 p') :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  apply common_support_of_map (chartSwap J) (chartSwap_injective J) P Q
  apply exists_mem_support_of_strip (P.map (chartSwap J)) (Q.map (chartSwap J))
    (N := a) (M := b) _ _ hp hq hp' hq' hpq hqp'
  all_goals
    intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
  · exact hP x hx
  · exact hQ x hx

/-- The last visit of a column before a fixed endpoint leaves a segment in the strip. -/
theorem last_visit_segment {f : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    {a b : ℤ} {s t : ℕ} (hst : s ≤ t) (ha : (f s).1 = a) (hb : (f t).1 = b)
    (hab : a < b) (hlt : ∀ n, s ≤ n → n < t → (f n).1 < b) :
    ∃ l, s ≤ l ∧ l ≤ t ∧ (f l).1 = a ∧
      ∀ n, l ≤ n → n ≤ t → a ≤ (f n).1 ∧ (f n).1 ≤ b := by
  classical
  let l := Nat.findGreatest (fun n => s ≤ n ∧ (f n).1 = a) t
  have hl : s ≤ l ∧ (f l).1 = a := Nat.findGreatest_spec (P := fun n => s ≤ n ∧ (f n).1 = a) hst ⟨le_rfl, ha⟩
  have hlt' : l ≤ t := Nat.findGreatest_le _
  refine ⟨l, hl.1, hlt', hl.2, fun n hln hnt => ⟨?_, ?_⟩⟩
  · by_contra h
    have hn : l < n := by
      by_contra h'
      have : n = l := by omega
      subst n
      omega
    obtain ⟨k, hnk, hkt, hka⟩ := seq_ivt_up hf (show (f n).1 ≤ a by omega) t hnt (by omega)
    exact Nat.findGreatest_is_greatest (P := fun n => s ≤ n ∧ (f n).1 = a)
      (show l < k by omega) hkt ⟨by omega, hka⟩
  · by_cases h : n < t
    · exact (hlt n (by omega) h).le
    · have : n = t := by omega
      simp [this, hb]

/-- Strip crossing for sequences in standard coordinates, with first terminal-column visits. -/
theorem exists_eq_of_strip_up {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    {a b : ℤ} {sf tf sg tg : ℕ} (hsf : sf ≤ tf) (hsg : sg ≤ tg)
    (hfa : (f sf).1 = a) (hfb : (f tf).1 = b) (hga : (g sg).1 = a) (hgb : (g tg).1 = b)
    (hf_lt : ∀ n, sf ≤ n → n < tf → (f n).1 < b)
    (hg_lt : ∀ n, sg ≤ n → n < tg → (g n).1 < b)
    (hbot : ∀ m n, sf ≤ m → m ≤ tf → sg ≤ n → n ≤ tg → (f m).1 = a → (g n).1 = a →
      (f m).2 < (g n).2)
    (htop : (g tg).2 < (f tf).2) :
    ∃ m n, sf ≤ m ∧ m ≤ tf ∧ sg ≤ n ∧ n ≤ tg ∧ f m = g n := by
  by_cases hab : a < b
  · obtain ⟨lf, hslf, hlft, hlfa, hlf⟩ := last_visit_segment hf hsf hfa hfb hab hf_lt
    obtain ⟨lg, hslg, hlgt, hlga, hlg⟩ := last_visit_segment hg hsg hga hgb hab hg_lt
    let P := seqWalk f hf lf (tf - lf)
    let Q := seqWalk g hg lg (tg - lg)
    have hP : ∀ v ∈ P.support, a ≤ v.1 ∧ v.1 ≤ b := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (mem_support_seqWalk_iff _ _ _ _).1 hv
      exact hlf _ (by omega) (by omega)
    have hQ : ∀ v ∈ Q.support, a ≤ v.1 ∧ v.1 ≤ b := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (mem_support_seqWalk_iff _ _ _ _).1 hv
      exact hlg _ (by omega) (by omega)
    have ef : lf + (tf - lf) = tf := by omega
    have eg : lg + (tg - lg) = tg := by omega
    obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_strip P Q hP hQ hlfa hlga
      (by rw [ef]; exact hfb) (by rw [eg]; exact hgb)
      (hbot _ _ hslf hlft hslg hlgt hlfa hlga) (by rw [ef, eg]; exact htop)
    obtain ⟨j, hj, hjv⟩ := (mem_support_seqWalk_iff _ _ _ _).1 hvP
    obtain ⟨k, hk, hkv⟩ := (mem_support_seqWalk_iff _ _ _ _).1 hvQ
    exact ⟨lf + j, lg + k, by omega, by omega, by omega, by omega, hjv.trans hkv.symm⟩
  · have ef : sf = tf := by
      by_contra h
      have := hf_lt sf le_rfl (by omega)
      omega
    have eg : sg = tg := by
      by_contra h
      have := hg_lt sg le_rfl (by omega)
      omega
    have := hbot sf sg le_rfl hsf le_rfl hsg hfa hga
    subst tf
    subst tg
    omega

/-- Strip crossing for nearest-neighbour sequences, upward. -/
theorem exists_eq_of_chartStrip_up {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    {a b : ℤ} {sf tf sg tg : ℕ} (hsf : sf ≤ tf) (hsg : sg ≤ tg)
    (hfa : J.x2 (f sf) = a) (hfb : J.x2 (f tf) = b) (hga : J.x2 (g sg) = a) (hgb : J.x2 (g tg) = b)
    (hf_lt : ∀ n, sf ≤ n → n < tf → J.x2 (f n) < b) (hg_lt : ∀ n, sg ≤ n → n < tg → J.x2 (g n) < b)
    (hbot : ∀ m n, sf ≤ m → m ≤ tf → sg ≤ n → n ≤ tg → J.x2 (f m) = a → J.x2 (g n) = a →
      J.x1 (f m) < J.x1 (g n))
    (htop : J.x1 (g tg) < J.x1 (f tf)) :
    ∃ m n, sf ≤ m ∧ m ≤ tf ∧ sg ≤ n ∧ n ≤ tg ∧ f m = g n := by
  obtain ⟨m, n, hm, hmt, hn, hnt, he⟩ := exists_eq_of_strip_up
    (f := fun n => chartSwap J (f n)) (g := fun n => chartSwap J (g n))
    (fun n => (chartSwap J).map_rel (hf n)) (fun n => (chartSwap J).map_rel (hg n))
    hsf hsg hfa hfb hga hgb hf_lt hg_lt hbot htop
  exact ⟨m, n, hm, hmt, hn, hnt, chartSwap_injective J he⟩

/-- Strip crossing for nearest-neighbour sequences, downward. -/
theorem exists_eq_of_chartStrip_down {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    {a b : ℤ} {sf tf sg tg : ℕ} (hsf : sf ≤ tf) (hsg : sg ≤ tg)
    (hfa : J.x2 (f sf) = a) (hfb : J.x2 (f tf) = b) (hga : J.x2 (g sg) = a) (hgb : J.x2 (g tg) = b)
    (hf_gt : ∀ n, sf ≤ n → n < tf → b < J.x2 (f n)) (hg_gt : ∀ n, sg ≤ n → n < tg → b < J.x2 (g n))
    (hbot : ∀ m n, sf ≤ m → m ≤ tf → sg ≤ n → n ≤ tg → J.x2 (f m) = a → J.x2 (g n) = a →
      J.x1 (f m) < J.x1 (g n))
    (htop : J.x1 (g tg) < J.x1 (f tf)) :
    ∃ m n, sf ≤ m ∧ m ≤ tf ∧ sg ≤ n ∧ n ≤ tg ∧ f m = g n := by
  obtain ⟨m, n, hm, hmt, hn, hnt, he⟩ := exists_eq_of_strip_up
    (f := fun n => chartTurn J (f n)) (g := fun n => chartTurn J (g n))
    (a := -a) (b := -b)
    (fun n => (chartTurn J).map_rel (hf n)) (fun n => (chartTurn J).map_rel (hg n))
    hsf hsg (congrArg Neg.neg hfa) (congrArg Neg.neg hfb)
    (congrArg Neg.neg hga) (congrArg Neg.neg hgb)
    (fun n hs ht => neg_lt_neg (hf_gt n hs ht))
    (fun n hs ht => neg_lt_neg (hg_gt n hs ht))
    (fun m n hm hmt hn hnt hma hna => hbot m n hm hmt hn hnt
      (neg_injective hma) (neg_injective hna)) htop
  exact ⟨m, n, hm, hmt, hn, hnt, chartTurn_injective J he⟩

/-- Half-plane crossing when the terminal horizontal ray avoids the first walk. -/
theorem exists_mem_support_of_halfPlane_ray {p r q w : ℤ × ℤ}
    (P : squareLattice.Walk p r) (Q : squareLattice.Walk q w)
    {N : ℤ} (hP : ∀ v ∈ P.support, N ≤ v.1) (hQ : ∀ v ∈ Q.support, N ≤ v.1)
    (hp : p.1 = N) (hr : r.1 = N) (hq : q.1 = N)
    (hpq : p.2 < q.2) (hqr : q.2 < r.2)
    (hw : ∀ k : ℕ, (w.1 + k, w.2) ∉ P.support) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  obtain ⟨T, hT⟩ := exists_bound_list P.support Prod.fst
  let L := max T w.1
  let E : squareLattice.Walk w (L, w.2) :=
    (hWalk w.2 w.1 L).copy (by cases w; rfl) rfl
  have hE : ∀ v ∈ E.support, v.2 = w.2 ∧ w.1 ≤ v.1 := by
    intro v hv
    rw [Walk.support_copy] at hv
    have hv' := mem_support_hWalk hv
    have : w.1 ≤ L := le_max_right _ _
    exact ⟨hv'.1, by rcases hv'.2 with h | h <;> omega⟩
  have hEavoid : ∀ v ∈ E.support, v ∉ P.support := by
    intro v hv
    obtain ⟨hy, hx⟩ := hE v hv
    have he : (w.1 + ((v.1 - w.1).toNat : ℤ), w.2) = v := by
      rw [Int.toNat_of_nonneg (by omega)]
      ext <;> dsimp <;> omega
    simpa only [he] using hw (v.1 - w.1).toNat
  obtain ⟨v, hvP, hvQE⟩ := exists_mem_support_of_halfPlane P (Q.append E) hP
    (forall_support_append Q E hQ (fun v hv => by
      have := hE v hv
      have := hQ w (Walk.end_mem_support Q)
      omega)) hp hr hq hpq hqr
    (fun v hv => lt_of_lt_of_le (hT v hv) (le_max_left _ _))
  rcases (Walk.mem_support_append_iff Q E).1 hvQE with h | h
  · exact ⟨v, hvP, h⟩
  · exact False.elim (hEavoid v h hvP)

/-- Half-plane trapping in chart coordinates, with a disjoint downward terminal ray. -/
theorem exists_mem_support_of_chartHalfPlane {p r q w : ℤ × ℤ} (P : grid.Walk p r) (Q : grid.Walk q w)
    {N : ℤ} (hP : ∀ v ∈ P.support, J.x2 v ≤ N) (hQ : ∀ v ∈ Q.support, J.x2 v ≤ N)
    (hp : J.x2 p = N) (hr : J.x2 r = N) (hq : J.x2 q = N)
    (hpq : J.x1 p < J.x1 q) (hqr : J.x1 q < J.x1 r)
    (hw : ∀ k : ℕ, J.F.R.symm (J.x1 w, J.x2 w - k) ∉ P.support) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  apply common_support_of_map (chartTurn J) (chartTurn_injective J) P Q
  refine exists_mem_support_of_halfPlane_ray (P.map (chartTurn J)) (Q.map (chartTurn J))
    (N := -N) ?_ ?_ (congrArg Neg.neg hp) (congrArg Neg.neg hr)
    (congrArg Neg.neg hq) hpq hqr ?_
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    change -N ≤ -J.x2 x
    exact neg_le_neg (hP x hx)
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    change -N ≤ -J.x2 x
    exact neg_le_neg (hQ x hx)
  · intro k hk
    rw [Walk.support_map, List.mem_map] at hk
    obtain ⟨v, hv, he⟩ := hk
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change -J.x2 v = -J.x2 w + k at he1
    change J.x1 v = J.x1 w at he2
    apply hw k
    have hvw : v = J.F.R.symm (J.x1 w, J.x2 w - k) := by
      apply J.F.R.injective
      rw [J.F.R.apply_symm_apply]
      exact Prod.ext he2 (by change J.x2 v = J.x2 w - k; omega)
    exact hvw ▸ hv

/-- Alternating chords in a standard coordinate half-plane meet. -/
theorem exists_mem_support_of_halfPlane_chords {p r q q' : ℤ × ℤ} (P : squareLattice.Walk p r)
    (Q : squareLattice.Walk q q') {N : ℤ} (hP : ∀ v ∈ P.support, N ≤ v.1)
    (hQ : ∀ v ∈ Q.support, N ≤ v.1) (hp : p.1 = N) (hr : r.1 = N) (hq : q.1 = N)
    (hpq : p.2 < q.2) (hqr : q.2 < r.2) (hq' : q'.1 = N) (hrq' : r.2 < q'.2) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have a1 : squareLattice.Adj r (r.1 - 1, r.2) := by rw [squareLattice_adj_iff]; omega
  have a2 : squareLattice.Adj (r.1 - 1, p.2) p := by rw [squareLattice_adj_iff]; omega
  let D : squareLattice.Walk r p :=
    Walk.cons a1 ((vWalk (r.1 - 1) r.2 p.2).append (Walk.cons a2 Walk.nil))
  have hD : ∀ v ∈ D.support, v = r ∨ v = p ∨ v.1 = N - 1 := by
    refine forall_support_cons _ _ (Or.inl rfl) (forall_support_append _ _ ?_
      (forall_support_cons _ _ ?_ (forall_support_nil (Or.inr (Or.inl rfl)))))
    · intro v hv; exact Or.inr (Or.inr (by rw [(mem_support_vWalk hv).1]; omega))
    · exact Or.inr (Or.inr (by simp only; omega))
  let C : squareLattice.Walk p p := P.append D
  have hCD : ∀ v, v ∈ C.support ↔ v ∈ P.support ∨ v ∈ D.support := fun v =>
    Walk.mem_support_append_iff P D
  have hnotC : ∀ v ∈ Q.support, v ∉ C.support := by
    intro v hv hvC
    rcases (hCD v).1 hvC with h | h
    · exact hcon v h hv
    · rcases hD v h with rfl | rfl | h
      · exact hcon _ (Walk.end_mem_support P) hv
      · exact hcon _ (Walk.start_mem_support P) hv
      · have := hQ v hv; omega
  have hqC := hnotC q (Walk.start_mem_support Q)
  have hwq : winding C q = 1 := by
    have hR := (isWindingPair_winding C).right (q.1 - 1, q.2)
    have e1 : (q.1 - 1, q.2) + (1, 0) = q := by ext <;> simp
    rw [e1, walkNet_eq_zero_of_notMem hqC] at hR
    have h0 : winding C (q.1 - 1, q.2) = 1 := by
      rw [winding_eq_crossSum, crossSum_append]
      have hP0 : crossSum P (q.1 - 1, q.2) = 0 :=
        crossSum_eq_zero_of_support P (Or.inl fun x hx => by have := hP x hx; omega)
      have c1 : crossing r (r.1 - 1, r.2) (q.1 - 1, q.2) = 1 :=
        crossing_eq_one_of (by simp only; omega) (by simp only; omega) rfl (by simp only; omega)
      have c2 : crossing (r.1 - 1, p.2) p (q.1 - 1, q.2) = 0 :=
        crossing_eq_zero_of_not (Or.inr (by simp only; omega))
      simp only [D, crossSum_cons, crossSum_append, crossSum_vWalk, crossSum_nil, c1, c2, hP0]
      ring
    omega
  have hDheight : ∀ v ∈ D.support, v.2 ≤ r.2 := by
    refine forall_support_cons _ _ le_rfl (forall_support_append _ _ ?_
      (forall_support_cons _ _ (by dsimp; omega) (forall_support_nil (by omega))))
    intro v hv
    have := mem_support_vWalk hv
    rcases this.2 with h | h <;> omega
  have hleft : (q'.1 - 1, q'.2) ∉ C.support := by
    intro hv
    rcases (hCD _).1 hv with h | h
    · have := hP _ h
      dsimp at this
      omega
    · have := hDheight _ h
      dsimp at this
      omega
  have hwq' : winding C q' = 0 := by
    have hadj : squareLattice.Adj q' (q'.1 - 1, q'.2) := by
      rw [squareLattice_adj_iff]; omega
    rw [winding_eq_of_adj C (hnotC q' (Walk.end_mem_support Q)) hleft hadj,
      winding_eq_crossSum, crossSum_append]
    have hP0 : crossSum P (q'.1 - 1, q'.2) = 0 :=
      crossSum_eq_zero_of_support P (Or.inl fun x hx => by have := hP x hx; omega)
    have c1 : crossing r (r.1 - 1, r.2) (q'.1 - 1, q'.2) = 0 :=
      crossing_eq_zero_of_not (Or.inr (by dsimp; omega))
    have c2 : crossing (r.1 - 1, p.2) p (q'.1 - 1, q'.2) = 0 :=
      crossing_eq_zero_of_not (Or.inr (by dsimp; omega))
    simp only [D, crossSum_cons, crossSum_append, crossSum_vWalk, crossSum_nil, c1, c2, hP0]
    ring
  have := winding_eq_of_walk C Q hnotC
  omega

/-- Crossing chords in chart coordinates. -/
theorem exists_mem_support_of_chartChords {a₁ a₂ b₁ b₂ : ℤ × ℤ} (P : grid.Walk a₁ a₂)
    (Q : grid.Walk b₁ b₂) {N : ℤ} (hP : ∀ v ∈ P.support, J.x2 v ≤ N)
    (hQ : ∀ v ∈ Q.support, J.x2 v ≤ N)
    (ha₁ : J.x2 a₁ = N) (ha₂ : J.x2 a₂ = N) (hb₁ : J.x2 b₁ = N) (hb₂ : J.x2 b₂ = N)
    (h1 : J.x1 a₁ < J.x1 b₁) (h2 : J.x1 b₁ < J.x1 a₂) (h3 : J.x1 a₂ < J.x1 b₂) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  apply common_support_of_map (chartTurn J) (chartTurn_injective J) P Q
  apply exists_mem_support_of_halfPlane_chords (P.map (chartTurn J)) (Q.map (chartTurn J))
    (N := -N) _ _ (congrArg Neg.neg ha₁) (congrArg Neg.neg ha₂)
    (congrArg Neg.neg hb₁) h1 h2 (congrArg Neg.neg hb₂) h3
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact neg_le_neg (hP x hx)
  · intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact neg_le_neg (hQ x hx)

end AhlbergHoffman.Bigeo.Part1
