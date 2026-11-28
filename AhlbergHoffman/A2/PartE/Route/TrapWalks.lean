/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.SidePhase
public import AhlbergHoffman.A2.PartE.Route.OrbitLine
public import AhlbergHoffman.Infra.Planar.Winding
public import AhlbergHoffman.Infra.RayGlue

/-!
# The walks of the trap curve and the transversal winding lemma

Cell form of the crossing-system proposition. The Jordan curve `α` is replaced by a closed walk in the lattice refined by edge midpoints and cell centres
(`2 x` for a primal vertex `x`, `x + y` for the midpoint of an edge `{x, y}`, `2 q + (1, 1)` for the centre of the
cell with lower-left corner `q`).

* `exists_orbitWalk_route` and `exists_orbitWalk_route_of_injective`: the orbit part `p_{m₁}, c_{m₁}, p_{m₁+1}, …, p_{m₂}` is a trail whose
  darts at each `p_k` are the entering dart from `c_{k-1}` and the leaving dart to `c_k`. The injectivity of the
  crossing sequence (`injective_crossAt_route`) is an explicit hypothesis: it makes the
  midpoints `p_k` pairwise distinct. The orbit walk is built by induction along `m₂ - m₁`; consecutive centres are
  distinct (`c_{k+1} = c_k + 2 · step j`), a midpoint is never a centre (parity), and the two darts of a saddle
  cell at its centre are distinct because their midpoints are.
* `exists_closingWalk_route` and `exists_closingWalk_route_of_injective`: the closing walk from `p_{m₂}` along the doubled segment
  `g_{m₂}^σ[0, j]` to `2 w`, back along `g_{m₁}^σ[0, i]` to `p_{m₁}`; the two doubled segments share no edge since
  `g_{m₁}^σ(l)`, `l < i`, is not on `g_{m₂}^σ` (`hfirst`), and no midpoint `p_k` is the midpoint of a ray edge since
  the ends of a crossed edge have different phases (`sideRay_phase_route`). The same hypothesis makes
  `p_{m₁} ≠ p_{m₂}`.
* `winding_ne_of_transversal_route`: a pure lattice fact. Moving from the squares at `2 y` to those at
  `2 y'` through the midpoint `y + y'` crosses only the two refined edges at the midpoint, traversed once in
  opposite directions, so the winding number changes by `±1` (`Planar.isWindingPair_winding`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

section Lattice

open SimpleGraph AhlbergHoffman.Planar

private theorem trapWalks_mem_edges_iff {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (a b : ℤ × ℤ) :
    s(a, b) ∈ w.edges ↔
      (a, b) ∈ w.darts.map (·.toProd) ∨ (b, a) ∈ w.darts.map (·.toProd) := by
  simp only [Walk.edges, List.mem_map, Dart.edge, Sym2.eq_iff]
  constructor
  · rintro ⟨d, hd, h | h⟩
    · exact Or.inl ⟨d, hd, Prod.ext h.1 h.2⟩
    · exact Or.inr ⟨d, hd, Prod.ext h.1 h.2⟩
  · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
    · exact ⟨d, hd, Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    · exact ⟨d, hd, Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Two adjacent pairs with the same sum are the same unordered pair. -/
private theorem trapWalks_pair_eq {u v u' v' : ℤ × ℤ} (h : squareLattice.Adj u v)
    (h' : squareLattice.Adj u' v') (hs : u + v = u' + v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rw [squareLattice_adj_iff] at h h'
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  obtain ⟨a', b'⟩ := u'
  obtain ⟨c', d'⟩ := v'
  simp only [Prod.mk.injEq] at *
  omega

/-- The midpoint of an edge of the lattice is not a doubled vertex. -/
private theorem trapWalks_mid_ne_two {u v : ℤ × ℤ} (h : squareLattice.Adj u v) (y : ℤ × ℤ) :
    u + v ≠ (2 : ℤ) • y := by
  rw [squareLattice_adj_iff] at h
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  omega

private theorem trapWalks_adj_two_mid {u v : ℤ × ℤ} (h : squareLattice.Adj u v) :
    squareLattice.Adj ((2 : ℤ) • u) (u + v) ∧ squareLattice.Adj (u + v) ((2 : ℤ) • v) := by
  rw [squareLattice_adj_iff] at h ⊢
  rw [squareLattice_adj_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  omega

private theorem trapWalks_two_smul_inj {x y : ℤ × ℤ} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  ext <;> omega

/-- The walk along a doubled ray, through the midpoints of its edges. -/
private theorem trapWalks_double_exists (g : ℕ → ℤ × ℤ)
    (hadj : ∀ l, squareLattice.Adj (g l) (g (l + 1))) (hinj : Function.Injective g) :
    ∀ (n : ℕ) (k k' : ℕ), k' = k + n →
      ∃ B : squareLattice.Walk ((2 : ℤ) • g k) ((2 : ℤ) • g k'), B.IsTrail ∧
        (∀ z ∈ B.support, (∃ l, k ≤ l ∧ l ≤ k' ∧ z = (2 : ℤ) • g l) ∨
          ∃ l, k ≤ l ∧ l < k' ∧ z = g l + g (l + 1)) ∧
        ∀ e ∈ B.edges, ∃ l, k ≤ l ∧ l < k' ∧
          (e = s(g l + g (l + 1), (2 : ℤ) • g l) ∨ e = s(g l + g (l + 1), (2 : ℤ) • g (l + 1))) := by
  intro n
  induction n with
  | zero =>
    intro k k' hk
    have hk' : k' = k := by simpa using hk
    subst hk'
    refine ⟨Walk.nil, by simp, ?_, ?_⟩
    · intro z hz
      left
      exact ⟨k', le_rfl, le_rfl, by simpa using hz⟩
    · intro e he
      simp at he
  | succ n ih =>
    intro k k' hk
    obtain ⟨B, hB, hBs, hBe⟩ := ih (k + 1) k' (by omega)
    obtain ⟨ha1, ha2⟩ := trapWalks_adj_two_mid (hadj k)
    have hmid_inj : ∀ l, g l + g (l + 1) = g k + g (k + 1) → l = k := by
      intro l hl
      rcases trapWalks_pair_eq (hadj l) (hadj k) hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinj h1
      · have a1 := hinj h1
        have a2 := hinj h2
        omega
    have hnot1 : s(g k + g (k + 1), (2 : ℤ) • g (k + 1)) ∉ B.edges := by
      intro h
      have hz := Walk.fst_mem_support_of_mem_edges _ h
      rcases hBs _ hz with ⟨l, -, -, hl⟩ | ⟨l, hl1, hl2, hl⟩
      · exact trapWalks_mid_ne_two (hadj k) _ hl
      · have := hmid_inj l hl.symm
        omega
    have hnot2 : s((2 : ℤ) • g k, g k + g (k + 1)) ∉
        (Walk.cons ha2 B).edges := by
      rw [Walk.edges_cons, List.mem_cons]
      rintro (h | h)
      · rcases Sym2.eq_iff.1 h with ⟨ha, -⟩ | ⟨ha, -⟩
        · exact (trapWalks_mid_ne_two (hadj k) _ ha.symm)
        · have := hinj (trapWalks_two_smul_inj ha)
          omega
      · have hz := Walk.fst_mem_support_of_mem_edges _ h
        rcases hBs _ hz with ⟨l, hl1, hl2, hl⟩ | ⟨l, hl1, hl2, hl⟩
        · have := hinj (trapWalks_two_smul_inj hl)
          omega
        · exact trapWalks_mid_ne_two (hadj l) _ hl.symm
    refine ⟨Walk.cons ha1 (Walk.cons ha2 B), ?_, ?_, ?_⟩
    · rw [Walk.isTrail_cons, Walk.isTrail_cons]
      exact ⟨⟨hB, hnot1⟩, hnot2⟩
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl ⟨k, le_rfl, by omega, rfl⟩
      · exact Or.inr ⟨k, le_rfl, by omega, rfl⟩
      · rcases hBs z hz with ⟨l, hl1, hl2, hl⟩ | ⟨l, hl1, hl2, hl⟩
        · exact Or.inl ⟨l, by omega, hl2, hl⟩
        · exact Or.inr ⟨l, by omega, hl2, hl⟩
    · intro e he
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨k, le_rfl, by omega, Or.inl (Sym2.eq_swap)⟩
      · exact ⟨k, le_rfl, by omega, Or.inr rfl⟩
      · obtain ⟨l, hl1, hl2, hl⟩ := hBe e he
        exact ⟨l, by omega, hl2, hl⟩

private theorem trapWalks_ray_exists (g : ℕ → ℤ × ℤ)
    (hadj : ∀ l, squareLattice.Adj (g l) (g (l + 1))) (hinj : Function.Injective g) (P : ℤ × ℤ)
    (hP0 : squareLattice.Adj P ((2 : ℤ) • g 0)) (hPe : ∀ y, P ≠ (2 : ℤ) • y)
    (hPm : ∀ l, P ≠ g l + g (l + 1)) (n : ℕ) :
    ∃ A : squareLattice.Walk P ((2 : ℤ) • g n), A.IsTrail ∧
      (∀ z ∈ A.support, z = P ∨ (∃ l, l ≤ n ∧ z = (2 : ℤ) • g l) ∨
        ∃ l, l < n ∧ z = g l + g (l + 1)) ∧
      (∀ e ∈ A.edges, e = s(P, (2 : ℤ) • g 0) ∨ ∃ l, l < n ∧
        (e = s(g l + g (l + 1), (2 : ℤ) • g l) ∨ e = s(g l + g (l + 1), (2 : ℤ) • g (l + 1)))) ∧
      (A.darts.map (·.toProd)).filter (fun e => e.1 = P ∨ e.2 = P) = [(P, (2 : ℤ) • g 0)] := by
  obtain ⟨B, hB, hBs, hBe⟩ := trapWalks_double_exists g hadj hinj n 0 n (by simp)
  have hPB : P ∉ B.support := by
    intro hz
    rcases hBs _ hz with ⟨l, -, -, hl⟩ | ⟨l, -, -, hl⟩
    · exact hPe _ hl
    · exact hPm _ hl
  refine ⟨Walk.cons hP0 B, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isTrail_cons]
    exact ⟨hB, fun h => hPB (Walk.fst_mem_support_of_mem_edges _ h)⟩
  · intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl rfl
    · rcases hBs z hz with ⟨l, -, h2, h3⟩ | ⟨l, -, h2, h3⟩
      · exact Or.inr (Or.inl ⟨l, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨l, h2, h3⟩)
  · intro e he
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨l, -, h2, h3⟩ := hBe e he
      exact Or.inr ⟨l, h2, h3⟩
  · have hL : ((Walk.cons hP0 B).darts.map (·.toProd)) =
        (P, (2 : ℤ) • g 0) :: B.darts.map (·.toProd) := rfl
    rw [hL, List.filter_cons_of_pos (by simp)]
    have : (B.darts.map (·.toProd)).filter (fun e => e.1 = P ∨ e.2 = P) = [] := by
      apply List.filter_eq_nil_iff.2
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      have h1 := Walk.dart_fst_mem_support_of_mem_darts _ hd
      have h2 := Walk.dart_snd_mem_support_of_mem_darts _ hd
      simp only [decide_eq_true_eq, not_or]
      exact ⟨fun h => hPB (h ▸ h1), fun h => hPB (h ▸ h2)⟩
    rw [this]

private theorem trapWalks_filter_reverse {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (x : ℤ × ℤ) :
    ((w.reverse.darts.map (·.toProd)).filter fun e => e.1 = x ∨ e.2 = x) =
      (((w.darts.map (·.toProd)).filter fun e => e.1 = x ∨ e.2 = x).map Prod.swap).reverse := by
  have h1 : w.reverse.darts.map (·.toProd) =
      ((w.darts.map (·.toProd)).map Prod.swap).reverse := by
    rw [Walk.darts_reverse, List.map_reverse, List.map_map, List.map_map]
    rfl
  rw [h1, List.filter_reverse, List.filter_map]
  congr 2
  apply List.filter_congr
  intro e _
  simp [Bool.or_comm]

private theorem trapWalks_closing_exists (g₁ g₂ : ℕ → ℤ × ℤ)
    (hadj₁ : ∀ l, squareLattice.Adj (g₁ l) (g₁ (l + 1)))
    (hadj₂ : ∀ l, squareLattice.Adj (g₂ l) (g₂ (l + 1)))
    (hinj₁ : Function.Injective g₁) (hinj₂ : Function.Injective g₂) (i j : ℕ) (hij : g₁ i = g₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, g₁ i' ≠ g₂ j') (P₁ P₂ : ℤ × ℤ)
    (h0₁ : squareLattice.Adj P₁ ((2 : ℤ) • g₁ 0)) (h0₂ : squareLattice.Adj P₂ ((2 : ℤ) • g₂ 0))
    (hP12 : P₂ ≠ P₁) (hPe₁ : ∀ y, P₁ ≠ (2 : ℤ) • y) (hPe₂ : ∀ y, P₂ ≠ (2 : ℤ) • y)
    (hPm₁₁ : ∀ l, P₁ ≠ g₁ l + g₁ (l + 1)) (hPm₁₂ : ∀ l, P₁ ≠ g₂ l + g₂ (l + 1))
    (hPm₂₁ : ∀ l, P₂ ≠ g₁ l + g₁ (l + 1)) (hPm₂₂ : ∀ l, P₂ ≠ g₂ l + g₂ (l + 1)) :
    ∃ β : squareLattice.Walk P₂ P₁, β.IsTrail ∧
      (∀ z ∈ β.support, z = P₁ ∨ z = P₂ ∨ (∃ l ≤ i, z = (2 : ℤ) • g₁ l) ∨
        (∃ l ≤ j, z = (2 : ℤ) • g₂ l) ∨ (∃ l < i, z = g₁ l + g₁ (l + 1)) ∨
        ∃ l < j, z = g₂ l + g₂ (l + 1)) ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = P₂ ∨ e.2 = P₂) =
        [(P₂, (2 : ℤ) • g₂ 0)] ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = P₁ ∨ e.2 = P₁) =
        [((2 : ℤ) • g₁ 0, P₁)] := by
  obtain ⟨A, hA, hAs, hAe, hAd⟩ := trapWalks_ray_exists g₂ hadj₂ hinj₂ P₂ h0₂ hPe₂ hPm₂₂ j
  obtain ⟨C, hC, hCs, hCe, hCd⟩ := trapWalks_ray_exists g₁ hadj₁ hinj₁ P₁ h0₁ hPe₁ hPm₁₁ i
  have h2 : (2 : ℤ) • g₁ i = (2 : ℤ) • g₂ j := by rw [hij]
  -- the edges of `A` and of `C` have a midpoint end
  have hAe' : ∀ e ∈ A.edges, ∃ μ y, (μ = P₂ ∨ ∃ l, l < j ∧ μ = g₂ l + g₂ (l + 1)) ∧
      e = s(μ, (2 : ℤ) • y) := by
    intro e he
    rcases hAe e he with rfl | ⟨l, hl, rfl | rfl⟩
    · exact ⟨P₂, g₂ 0, Or.inl rfl, rfl⟩
    · exact ⟨_, g₂ l, Or.inr ⟨l, hl, rfl⟩, rfl⟩
    · exact ⟨_, g₂ (l + 1), Or.inr ⟨l, hl, rfl⟩, rfl⟩
  have hCe' : ∀ e ∈ C.edges, ∃ μ y, (μ = P₁ ∨ ∃ l, l < i ∧ μ = g₁ l + g₁ (l + 1)) ∧
      e = s(μ, (2 : ℤ) • y) := by
    intro e he
    rcases hCe e he with rfl | ⟨l, hl, rfl | rfl⟩
    · exact ⟨P₁, g₁ 0, Or.inl rfl, rfl⟩
    · exact ⟨_, g₁ l, Or.inr ⟨l, hl, rfl⟩, rfl⟩
    · exact ⟨_, g₁ (l + 1), Or.inr ⟨l, hl, rfl⟩, rfl⟩
  have hdisj : ∀ e, e ∈ A.edges → e ∈ C.edges → False := by
    intro e heA heC
    obtain ⟨μ, y, hμ, rfl⟩ := hAe' e heA
    obtain ⟨μ', y', hμ', hee⟩ := hCe' _ heC
    rcases Sym2.eq_iff.1 hee with ⟨h1, -⟩ | ⟨h1, -⟩
    · -- μ' = μ
      rcases hμ with h | ⟨l, hl, h⟩ <;> rcases hμ' with h' | ⟨l', hl', h'⟩
      · exact hP12 (h.symm.trans (h1.trans h'))
      · exact hPm₂₁ l' (h.symm.trans (h1.trans h'))
      · exact hPm₁₂ l (h'.symm.trans (h1.symm.trans h))
      · rcases trapWalks_pair_eq (hadj₂ l) (hadj₁ l') (h.symm.trans (h1.trans h')) with
          ⟨h3, -⟩ | ⟨-, h3⟩
        · exact hfirst l' hl' l h3.symm
        · exact hfirst l' hl' (l + 1) h3.symm
    · -- μ' = 2 • y'
      rcases hμ with h | ⟨l, hl, h⟩
      · exact hPe₂ _ (h.symm.trans h1)
      · exact trapWalks_mid_ne_two (hadj₂ l) _ (h.symm.trans h1)
  set C' : squareLattice.Walk ((2 : ℤ) • g₂ j) P₁ := C.reverse.copy h2 rfl with hC'
  have hC'e : C'.edges = C.edges.reverse := by
    rw [hC', Walk.edges_copy, Walk.edges_reverse]
  have hC'tr : C'.IsTrail := by
    rw [Walk.isTrail_def, hC'e, List.nodup_reverse]
    exact hC.edges_nodup
  have hC'sup : ∀ z, z ∈ C'.support ↔ z ∈ C.support := by
    intro z
    rw [hC', Walk.support_copy, Walk.support_reverse, List.mem_reverse]
  refine ⟨A.append C', ?_, ?_, ?_, ?_⟩
  · rw [Walk.isTrail_append]
    refine ⟨hA, hC'tr, ?_⟩
    rw [hC'e]
    intro e he he'
    exact hdisj e he (List.mem_reverse.1 he')
  · intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · rcases hAs z hz with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, rfl⟩))))
    · rcases hCs z ((hC'sup z).1 hz) with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))))
  · have hP2C : P₂ ∉ C.support := by
      intro hz
      rcases hCs _ hz with h | ⟨l, -, h⟩ | ⟨l, -, h⟩
      · exact hP12 h
      · exact hPe₂ _ h
      · exact hPm₂₁ l h
    rw [Walk.darts_append, List.map_append, List.filter_append, hAd]
    have : (C'.darts.map (·.toProd)).filter (fun e => e.1 = P₂ ∨ e.2 = P₂) = [] := by
      apply List.filter_eq_nil_iff.2
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      have h1 := (hC'sup _).1 (Walk.dart_fst_mem_support_of_mem_darts _ hd)
      have h2 := (hC'sup _).1 (Walk.dart_snd_mem_support_of_mem_darts _ hd)
      simp only [decide_eq_true_eq, not_or]
      exact ⟨fun h => hP2C (h ▸ h1), fun h => hP2C (h ▸ h2)⟩
    rw [this, List.append_nil]
  · have hP1A : P₁ ∉ A.support := by
      intro hz
      rcases hAs _ hz with h | ⟨l, -, h⟩ | ⟨l, -, h⟩
      · exact hP12 h.symm
      · exact hPe₁ _ h
      · exact hPm₁₂ l h
    rw [Walk.darts_append, List.map_append, List.filter_append]
    have hA1 : (A.darts.map (·.toProd)).filter (fun e => e.1 = P₁ ∨ e.2 = P₁) = [] := by
      apply List.filter_eq_nil_iff.2
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      have h1 := Walk.dart_fst_mem_support_of_mem_darts _ hd
      have h2 := Walk.dart_snd_mem_support_of_mem_darts _ hd
      simp only [decide_eq_true_eq, not_or]
      exact ⟨fun h => hP1A (h ▸ h1), fun h => hP1A (h ▸ h2)⟩
    have hCr : (C'.darts.map (·.toProd)).filter (fun e => e.1 = P₁ ∨ e.2 = P₁) =
        [((2 : ℤ) • g₁ 0, P₁)] := by
      rw [hC', Walk.darts_copy, trapWalks_filter_reverse, hCd]
      simp
    rw [hA1, hCr, List.nil_append]

private theorem trapWalks_orbit_exists (f g : ℤ → ℤ × ℤ)
    (h1 : ∀ k, squareLattice.Adj (f k) (g k)) (h2 : ∀ k, squareLattice.Adj (g k) (f (k + 1)))
    (hfg : ∀ k l, f k ≠ g l) (hf : Function.Injective f) (hg : ∀ k, g (k + 1) ≠ g k) :
    ∀ (n : ℕ) (m m' : ℤ), m' = m + n → ∃ γ : squareLattice.Walk (f m) (f m'), γ.IsTrail ∧
      (∀ z ∈ γ.support, (∃ k, m ≤ k ∧ k ≤ m' ∧ z = f k) ∨ ∃ k, m ≤ k ∧ k < m' ∧ z = g k) ∧
      ∀ k, m ≤ k → k ≤ m' →
        (γ.darts.map (·.toProd)).filter (fun e => e.1 = f k ∨ e.2 = f k) =
          (if k = m then [] else [(g (k - 1), f k)]) ++ (if k = m' then [] else [(f k, g k)]) := by
  intro n
  induction n with
  | zero =>
    intro m m' hm
    have hm' : m' = m := by simpa using hm
    subst hm'
    refine ⟨Walk.nil, by simp, ?_, ?_⟩
    · intro z hz
      left
      exact ⟨m', le_rfl, le_rfl, by simpa using hz⟩
    · intro k hk1 hk2
      obtain rfl : k = m' := le_antisymm hk2 hk1
      simp
  | succ n ih =>
    intro m m' hm
    obtain ⟨γ₀, ht₀, hs₀, hd₀⟩ := ih (m + 1) m' (by push_cast at hm ⊢; omega)
    have hmm' : m + 1 ≤ m' := by push_cast at hm; omega
    -- the darts of `γ₀` have their endpoints in its support
    have hends : ∀ e ∈ γ₀.darts.map (·.toProd), e.1 ∈ γ₀.support ∧ e.2 ∈ γ₀.support := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact ⟨Walk.dart_fst_mem_support_of_mem_darts _ hd,
        Walk.dart_snd_mem_support_of_mem_darts _ hd⟩
    have hfm : f m ∉ γ₀.support := by
      intro hz
      rcases hs₀ _ hz with ⟨k, hk1, hk2, hk⟩ | ⟨k, hk1, hk2, hk⟩
      · have := hf hk; omega
      · exact hfg _ _ hk
    -- the only dart of `γ₀` at `f (m+1)`
    have hat : ∀ e ∈ γ₀.darts.map (·.toProd), (e.1 = f (m + 1) ∨ e.2 = f (m + 1)) →
        e = (f (m + 1), g (m + 1)) := by
      intro e he hP
      have hmem : e ∈ (γ₀.darts.map (·.toProd)).filter
          (fun e => e.1 = f (m + 1) ∨ e.2 = f (m + 1)) :=
        List.mem_filter.2 ⟨he, by simpa using hP⟩
      rw [hd₀ (m + 1) le_rfl hmm'] at hmem
      simp at hmem
      exact hmem.2
    have hnot1 : s(g m, f (m + 1)) ∉ γ₀.edges := by
      rw [trapWalks_mem_edges_iff]
      rintro (h | h)
      · have := hat _ h (Or.inr rfl)
        exact hfg _ _ (congrArg Prod.fst this).symm
      · have := hat _ h (Or.inl rfl)
        exact hg m (congrArg Prod.snd this).symm
    have hnot2 : s(f m, g m) ∉ (Walk.cons (h2 m) γ₀).edges := by
      rw [Walk.edges_cons, List.mem_cons]
      rintro (h | h)
      · rcases Sym2.eq_iff.1 h with ⟨ha, -⟩ | ⟨ha, -⟩
        · exact hfg _ _ ha
        · have := hf ha; omega
      · exact hfm (Walk.fst_mem_support_of_mem_edges _ h)
    refine ⟨Walk.cons (h1 m) (Walk.cons (h2 m) γ₀), ?_, ?_, ?_⟩
    · rw [Walk.isTrail_cons, Walk.isTrail_cons]
      exact ⟨⟨ht₀, hnot1⟩, hnot2⟩
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl ⟨m, le_rfl, by omega, rfl⟩
      · exact Or.inr ⟨m, le_rfl, by omega, rfl⟩
      · rcases hs₀ z hz with ⟨k, hk1, hk2, hk⟩ | ⟨k, hk1, hk2, hk⟩
        · exact Or.inl ⟨k, by omega, hk2, hk⟩
        · exact Or.inr ⟨k, by omega, hk2, hk⟩
    · intro k hk1 hk2
      have hrest : ∀ e ∈ γ₀.darts.map (·.toProd), ¬ (e.1 = f m ∨ e.2 = f m) := by
        intro e he hP
        rcases hP with h | h
        · exact hfm (h ▸ (hends e he).1)
        · exact hfm (h ▸ (hends e he).2)
      have hL : (Walk.cons (h1 m) (Walk.cons (h2 m) γ₀)).darts.map (·.toProd) =
          (f m, g m) :: (g m, f (m + 1)) :: γ₀.darts.map (·.toProd) := rfl
      rw [hL]
      have hkm' : k = m' → k ≠ m := by intro h; omega
      by_cases hkm : k = m
      · subst hkm
        have hne : f (k + 1) ≠ f k := fun h => by have := hf h; omega
        have hfilt : (γ₀.darts.map (·.toProd)).filter
            (fun e => e.1 = f k ∨ e.2 = f k) = [] := by
          apply List.filter_eq_nil_iff.2
          intro e he
          simpa using hrest e he
        rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp [hne, (hfg _ _).symm]),
          hfilt]
        have : k ≠ m' := by omega
        simp [this]
      · have hn1 : ¬ (f m = f k ∨ g m = f k) := by
          rintro (h | h)
          · exact hkm (hf h).symm
          · exact hfg _ _ h.symm
        rw [List.filter_cons_of_neg (by simpa using hn1)]
        by_cases hk1' : k = m + 1
        · subst hk1'
          rw [List.filter_cons_of_pos (by simp), hd₀ _ le_rfl hmm']
          simp
        · have hn2 : ¬ (g m = f k ∨ f (m + 1) = f k) := by
            rintro (h | h)
            · exact hfg _ _ h.symm
            · exact hk1' (hf h).symm
          rw [List.filter_cons_of_neg (by simpa using hn2), hd₀ k (by omega) hk2]
          simp [hkm, hk1']

private theorem trapWalks_sum_map_filter {α : Type*} (L : List (α × α)) (F : α × α → ℤ)
    (P : α × α → Prop) [DecidablePred P] (h : ∀ e, ¬ P e → F e = 0) :
    (L.map F).sum = ((L.filter fun e => decide (P e)).map F).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases he : P e
    · simp [he, ih]
    · simp [he, ih, h e he]

/-- The net traversal count of an edge at a vertex is the sum over the darts at that vertex. -/
private theorem trapWalks_walkNet_eq {u : ℤ × ℤ} (c : squareLattice.Walk u u) (m z : ℤ × ℤ) :
    walkNet c m z = (((c.darts.map (·.toProd)).filter fun e => e.1 = m ∨ e.2 = m).map
      fun e => stepNet m z e.1 e.2).sum := by
  have h := trapWalks_sum_map_filter (c.darts.map (·.toProd)) (fun e => stepNet m z e.1 e.2)
    (fun e => e.1 = m ∨ e.2 = m) (by
      intro e he
      push Not at he
      exact stepNet_eq_zero_of_ne _ _ _ _ he.1 he.2)
  rw [List.map_map] at h
  exact h

/-- A closed walk passing once through `m`, from `m + d` to `m - d`, nets `-1` towards `m + d`
and `+1` towards `m - d`. -/
private theorem trapWalks_walkNet_transversal {u : ℤ × ℤ} (c : squareLattice.Walk u u)
    {m d : ℤ × ℤ} (hd0 : d ≠ 0)
    (hM : (c.darts.map (·.toProd)).filter (fun e => e.1 = m ∨ e.2 = m) =
        [(m + d, m), (m, m - d)] ∨
      (c.darts.map (·.toProd)).filter (fun e => e.1 = m ∨ e.2 = m) =
        [(m, m - d), (m + d, m)]) :
    walkNet c m (m + d) = -1 ∧ walkNet c m (m - d) = 1 := by
  have h1 : m + d ≠ m := fun h => hd0 (by simpa using h)
  have h2 : m - d ≠ m := fun h => hd0 (by simpa using h)
  have h3 : m + d ≠ m - d := fun h => by
    apply hd0
    have : d + d = 0 := by
      have := congrArg (fun x => x - m + d) h
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    ext <;> simp [Prod.ext_iff] at this ⊢ <;> omega
  rw [trapWalks_walkNet_eq, trapWalks_walkNet_eq]
  rcases hM with h | h <;> rw [h] <;> simp [stepNet, h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem winding_ne_of_transversal_route {p : ℤ × ℤ} (c : squareLattice.Walk p p) {y y' d : ℤ × ℤ}
    (hyy' : Planar.squareLattice.Adj y y') (hd : Planar.squareLattice.Adj 0 d)
    (hperp : (y'.1 - y.1) * d.1 + (y'.2 - y.2) * d.2 = 0)
    (hy : (2 : ℤ) • y ∉ c.support) (hy' : (2 : ℤ) • y' ∉ c.support)
    (hM : (c.darts.map (·.toProd)).filter (fun e => e.1 = y + y' ∨ e.2 = y + y') =
        [(y + y' + d, y + y'), (y + y', y + y' - d)] ∨
      (c.darts.map (·.toProd)).filter (fun e => e.1 = y + y' ∨ e.2 = y + y') =
        [(y + y', y + y' - d), (y + y' + d, y + y')]) :
    Planar.winding c ((2 : ℤ) • y) ≠ Planar.winding c ((2 : ℤ) • y') := by
  have hP := isWindingPair_winding c
  obtain ⟨δ, hδ⟩ := adj_iff_exists_unitVec.1 hyy'
  obtain ⟨j, hj⟩ := adj_iff_exists_unitVec.1 hd
  have hd0 : d ≠ 0 := hd.ne.symm
  have hm : y + y' = (2 : ℤ) • y + unitVec δ := by
    rw [hδ]; ext <;> simp <;> omega
  have hb : (2 : ℤ) • y' = (y + y') + unitVec δ := by
    rw [hδ]; ext <;> simp <;> omega
  have hNa : ∀ i, walkNet c ((2 : ℤ) • y) ((2 : ℤ) • y + unitVec i) = 0 :=
    fun i => walkNet_eq_zero_of_notMem hy _
  have hNb : ∀ i, walkNet c ((2 : ℤ) • y') ((2 : ℤ) • y' + unitVec i) = 0 :=
    fun i => walkNet_eq_zero_of_notMem hy' _
  have key : winding c ((2 : ℤ) • y) =
      winding c ((2 : ℤ) • y') + walkNet c (y + y') (y + y' + unitVec (δ + 1)) := by
    have e1 : winding c (face ((2 : ℤ) • y) δ) = winding c ((2 : ℤ) • y) :=
      hP.face_eq_of_untouched hNa δ
    have e2 : face ((2 : ℤ) • y) δ = face (y + y') (δ + 1) := by
      rw [face_eq_face_add_unitVec, ← hm]
    have e3 := hP.face_step (y + y') (δ + 1)
    rw [add_sub_cancel_right] at e3
    have e4 : face (y + y') δ = face ((2 : ℤ) • y') (δ + 1) := by
      rw [face_eq_face_add_unitVec, ← hb]
    have e5 : winding c (face ((2 : ℤ) • y') (δ + 1)) = winding c ((2 : ℤ) • y') :=
      hP.face_eq_of_untouched hNb _
    rw [← e1, e2, e3, e4, e5]
  have hperp' : (unitVec δ).1 * d.1 + (unitVec δ).2 * d.2 = 0 := by
    have h1 : y'.1 - y.1 = (unitVec δ).1 := by
      have := congrArg Prod.fst hδ; simp at this; omega
    have h2 : y'.2 - y.2 = (unitVec δ).2 := by
      have := congrArg Prod.snd hδ; simp at this; omega
    rw [h1, h2] at hperp; exact hperp
  have hcase : unitVec (δ + 1) = d ∨ unitVec (δ + 1) = -d := by
    rw [hj] at hperp' ⊢
    fin_cases δ <;> fin_cases j <;> simp [unitVec] at hperp' ⊢
  obtain ⟨hN1, hN2⟩ := trapWalks_walkNet_transversal c hd0 hM
  intro heq
  rcases hcase with h | h
  · rw [h] at key; omega
  · rw [h, ← sub_eq_add_neg] at key; omega

end Lattice

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Model

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

private theorem trapWalks_corner_add (q : Vertex) (i : Fin 4) :
    corner q i + corner q (i + 1) = (2 : ℤ) • q + (1, 1) + step i := by
  obtain ⟨a, b⟩ := q
  fin_cases i <;> ext <;> simp [corner, step] <;> omega

private theorem trapWalks_adj_add_step (x : Vertex) (i : Fin 4) :
    Planar.squareLattice.Adj x (x + step i) := by
  rw [Planar.squareLattice_adj_iff]
  fin_cases i <;> simp [step] <;> omega

private theorem trapWalks_adj_corner (q : Vertex) (i : Fin 4) :
    Planar.squareLattice.Adj (corner q i) (corner q (i + 1)) := by
  rw [Planar.squareLattice_adj_iff]
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [corner]

/-- The midpoint of an edge of the lattice is not the centre of a cell. -/
private theorem trapWalks_mid_ne_cen {u v : ℤ × ℤ} (h : Planar.squareLattice.Adj u v) (q : ℤ × ℤ) :
    u + v ≠ (2 : ℤ) • q + (1, 1) := by
  rw [Planar.squareLattice_adj_iff] at h
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  omega

/-- The next crossing is in the neighbouring cell `q + step j`, entered through the edge `j + 2`. -/
private theorem trapWalks_crossAt_succ (ξ : CrossState D) (k : ℤ) :
    ∃ j : Fin 4, (crossAt D ξ (k + 1)).q = (crossAt D ξ k).q + step j ∧
      (crossAt D ξ (k + 1)).i = j + 2 := by
  have h : crossAt D ξ (k + 1) = crossingPredecessor D.L D.b (crossAt D ξ k) := by
    rw [add_comm, crossAt_add, crossAt_one]
  rw [h]
  exact ⟨_, rfl, rfl⟩

/-- Distinct crossed edges have distinct midpoints. -/
private theorem trapWalks_pt_injective {ξ : CrossState D}
    (hinj : ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n)
    {pt : ℤ → ℤ × ℤ} (hpt : ∀ k, pt k = xMinus D ξ k + xPlus D ξ k) : Function.Injective pt := by
  intro a b hab
  rw [hpt, hpt] at hab
  have hadj : ∀ n, Planar.squareLattice.Adj (xMinus D ξ n) (xPlus D ξ n) :=
    fun n => trapWalks_adj_corner _ _
  rcases trapWalks_pair_eq (hadj a) (hadj b) hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hinj a b (by rw [h1, h2])
  · exfalso
    have p1 := (profile_xPlus_lt_lt_xMinus ξ a).2
    have p2 := (profile_xPlus_lt_lt_xMinus ξ b).1
    rw [h1] at p1
    linarith

/-- The walk along the orbit part of the Jordan curve `α`, with the injectivity of the crossing
sequence as an explicit hypothesis. -/
theorem exists_orbitWalk_route_of_injective {D : VarData} {ξ : CrossState D}
    (hinj : Function.Injective (crossAt D ξ) ∧
      ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n)
    {m₁ m₂ : ℤ} (hm : m₁ < m₂) (pt cen : ℤ → ℤ × ℤ) (hpt : ∀ k, pt k = xMinus D ξ k + xPlus D ξ k)
    (hcen : ∀ k, cen k = (2 : ℤ) • (crossAt D ξ k).q + (1, 1)) :
    ∃ γ : Planar.squareLattice.Walk (pt m₁) (pt m₂), γ.IsTrail ∧
      (∀ z ∈ γ.support,
        (∃ k, m₁ ≤ k ∧ k ≤ m₂ ∧ z = pt k) ∨ ∃ k, m₁ ≤ k ∧ k < m₂ ∧ z = cen k) ∧
      ∀ k, m₁ ≤ k → k ≤ m₂ →
        (γ.darts.map (·.toProd)).filter (fun e => e.1 = pt k ∨ e.2 = pt k) =
          (if k = m₁ then [] else [(cen (k - 1), pt k)]) ++
            (if k = m₂ then [] else [(pt k, cen k)]) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m₂ = m₁ + n := ⟨(m₂ - m₁).toNat, by omega⟩
  have hpt' : ∀ k, pt k = cen k + step (crossAt D ξ k).i := by
    intro k
    rw [hpt, hcen]
    exact trapWalks_corner_add _ _
  have hnext : ∀ k, ∃ j : Fin 4, pt (k + 1) = cen k + step j := by
    intro k
    obtain ⟨j, hq, hi⟩ := trapWalks_crossAt_succ ξ k
    refine ⟨j, ?_⟩
    rw [hpt', hcen, hcen, hq, hi]
    obtain ⟨a, b⟩ := (crossAt D ξ k).q
    fin_cases j <;> ext <;> simp [step] <;> omega
  refine trapWalks_orbit_exists pt cen ?_ ?_ ?_ (trapWalks_pt_injective hinj.2 hpt) ?_ n m₁
    (m₁ + n) rfl
  · intro k
    rw [hpt' k]
    exact (trapWalks_adj_add_step _ _).symm
  · intro k
    obtain ⟨j, hj⟩ := hnext k
    rw [hj]
    exact trapWalks_adj_add_step _ _
  · intro k l hkl
    rw [hpt k, hcen l] at hkl
    exact trapWalks_mid_ne_cen (trapWalks_adj_corner (crossAt D ξ k).q (crossAt D ξ k).i) _ hkl
  · intro k
    obtain ⟨j, hq, -⟩ := trapWalks_crossAt_succ ξ k
    rw [hcen, hcen, hq]
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases j <;> simp [step] at h1 h2

/-- The side rays are simple lattice paths. -/
private theorem trapWalks_sideRay_isRay (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) (m : ℤ) :
    Planar.IsRay Planar.squareLattice (sideRay D G ξ σ m) := by
  have hnodes := tLower_tUpper_mem_nodes_route hΩ hξ.2.1 hξ.2.2
  have hmet := (hΩ.metric ξ.ω hξ.2.1).1
  cases σ
  · exact Glue.isRay_planar hmet
      (hΩ.graph_tight ξ.ω hξ.2.1 _ hnodes.2.1 (xMinus D ξ m)).1.1.2
  · exact Glue.isRay_planar hmet
      (hΩ.graph_tight ξ.ω hξ.2.1 _ hnodes.1.1 (xPlus D ξ m)).1.1.2

/-- The left rays stay in `{a_t > s}`. -/
private theorem trapWalks_leftRay_phase (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) (l : ℕ) :
    ξ.s < Profile D.b ξ.ω ξ.t (sideRay D G ξ false m l) :=
  (sideRay_phase_route hΩ hξ.2.1 hξ.2.2 ξ.s (xMinus D ξ m)).1
    (profile_xPlus_lt_lt_xMinus ξ m).2 l

/-- The right rays stay in `{a_t < s}`. -/
private theorem trapWalks_rightRay_phase (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (m : ℤ) (l : ℕ) :
    Profile D.b ξ.ω ξ.t (sideRay D G ξ true m l) < ξ.s :=
  (sideRay_phase_route hΩ hξ.2.1 hξ.2.2 ξ.s (xPlus D ξ m)).2
    (profile_xPlus_lt_lt_xMinus ξ m).1 l

/-- The midpoint of a crossed edge is not the midpoint of an edge of a side ray: the ends of the crossed edge
have different phases, the ends of a ray edge have the same phase. -/
private theorem trapWalks_pt_ne_mid (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ : CrossState D}
    (hξ : ξ ∈ crossSet D Ω) (σ : Bool) (m m' : ℤ) (l : ℕ) :
    xMinus D ξ m + xPlus D ξ m ≠ sideRay D G ξ σ m' l + sideRay D G ξ σ m' (l + 1) := by
  intro h
  have hadj : Planar.squareLattice.Adj (xMinus D ξ m) (xPlus D ξ m) := trapWalks_adj_corner _ _
  have hadj' := (trapWalks_sideRay_isRay hΩ hξ σ m').adj l
  have p := profile_xPlus_lt_lt_xMinus ξ m
  rcases trapWalks_pair_eq hadj hadj' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases σ
    · have := trapWalks_leftRay_phase hΩ hξ m' (l + 1)
      rw [← h2] at this
      linarith [p.1]
    · have := trapWalks_rightRay_phase hΩ hξ m' l
      rw [← h1] at this
      linarith [p.2]
  · cases σ
    · have := trapWalks_leftRay_phase hΩ hξ m' l
      rw [← h2] at this
      linarith [p.1]
    · have := trapWalks_rightRay_phase hΩ hξ m' (l + 1)
      rw [← h1] at this
      linarith [p.2]

/-- The closing walk along the side rays, with the injectivity of the crossing sequence as an explicit hypothesis. -/
theorem exists_closingWalk_route_of_injective {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} {P : Measure Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω)
    (hinj : Function.Injective (crossAt D ξ) ∧
      ∀ m n : ℤ, (xMinus D ξ m, xPlus D ξ m) = (xMinus D ξ n, xPlus D ξ n) → m = n)
    (σ : Bool) {m₁ m₂ : ℤ} (hm : m₁ < m₂) {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j')
    (pt : ℤ → ℤ × ℤ) (hpt : ∀ k, pt k = xMinus D ξ k + xPlus D ξ k) :
    ∃ β : Planar.squareLattice.Walk (pt m₂) (pt m₁), β.IsTrail ∧
      (∀ z ∈ β.support, z = pt m₁ ∨ z = pt m₂ ∨
        (∃ l ≤ i, z = (2 : ℤ) • sideRay D G ξ σ m₁ l) ∨
        (∃ l ≤ j, z = (2 : ℤ) • sideRay D G ξ σ m₂ l) ∨
        (∃ l < i, z = sideRay D G ξ σ m₁ l + sideRay D G ξ σ m₁ (l + 1)) ∨
        ∃ l < j, z = sideRay D G ξ σ m₂ l + sideRay D G ξ σ m₂ (l + 1)) ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₂ ∨ e.2 = pt m₂) =
        [(pt m₂, (2 : ℤ) • sideRay D G ξ σ m₂ 0)] ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₁ ∨ e.2 = pt m₁) =
        [((2 : ℤ) • sideRay D G ξ σ m₁ 0, pt m₁)] := by
  have hray := trapWalks_sideRay_isRay hΩ hξ σ
  have hadj : ∀ n, Planar.squareLattice.Adj (xMinus D ξ n) (xPlus D ξ n) :=
    fun n => trapWalks_adj_corner _ _
  have h0 : ∀ n, Planar.squareLattice.Adj (pt n) ((2 : ℤ) • sideRay D G ξ σ n 0) := by
    intro n
    rw [hpt]
    cases σ
    · exact (trapWalks_adj_two_mid (hadj n)).1.symm
    · exact (trapWalks_adj_two_mid (hadj n)).2
  have hPe : ∀ n y, pt n ≠ (2 : ℤ) • y := by
    intro n y
    rw [hpt]
    exact trapWalks_mid_ne_two (hadj n) y
  have hPm : ∀ n n' l, pt n ≠ sideRay D G ξ σ n' l + sideRay D G ξ σ n' (l + 1) := by
    intro n n' l
    rw [hpt]
    exact trapWalks_pt_ne_mid hΩ hξ σ n n' l
  exact trapWalks_closing_exists (sideRay D G ξ σ m₁) (sideRay D G ξ σ m₂) (hray m₁).adj
    (hray m₂).adj (hray m₁).injective (hray m₂).injective i j hij hfirst (pt m₁) (pt m₂)
    (h0 m₁) (h0 m₂)
    (fun h => by have := trapWalks_pt_injective hinj.2 hpt h; omega)
    (hPe m₁) (hPe m₂) (hPm m₁ m₁) (hPm m₁ m₂) (hPm m₂ m₁) (hPm m₂ m₂)

end Model

/-- The walk along the orbit part of the Jordan curve `α`. The injectivity of the
crossing sequence is `injective_crossAt_route`. -/
theorem exists_orbitWalk_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) {m₁ m₂ : ℤ} (hm : m₁ < m₂)
    (pt cen : ℤ → ℤ × ℤ) (hpt : ∀ k, pt k = xMinus D ξ k + xPlus D ξ k)
    (hcen : ∀ k, cen k = (2 : ℤ) • (crossAt D ξ k).q + (1, 1)) :
    ∃ γ : Planar.squareLattice.Walk (pt m₁) (pt m₂), γ.IsTrail ∧
      (∀ z ∈ γ.support,
        (∃ k, m₁ ≤ k ∧ k ≤ m₂ ∧ z = pt k) ∨ ∃ k, m₁ ≤ k ∧ k < m₂ ∧ z = cen k) ∧
      ∀ k, m₁ ≤ k → k ≤ m₂ →
        (γ.darts.map (·.toProd)).filter (fun e => e.1 = pt k ∨ e.2 = pt k) =
          (if k = m₁ then [] else [(cen (k - 1), pt k)]) ++
            (if k = m₂ then [] else [(pt k, cen k)]) :=
  exists_orbitWalk_route_of_injective (injective_crossAt_route hΩ hξ.2.1 hξ.2.2) hm pt cen hpt hcen

/-- The closing walk along the side rays. The injectivity of the crossing
sequence is `injective_crossAt_route`. -/
theorem exists_closingWalk_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) {m₁ m₂ : ℤ} (hm : m₁ < m₂) {i j : ℕ}
    (hij : sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j)
    (hfirst : ∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j')
    (pt : ℤ → ℤ × ℤ) (hpt : ∀ k, pt k = xMinus D ξ k + xPlus D ξ k) :
    ∃ β : Planar.squareLattice.Walk (pt m₂) (pt m₁), β.IsTrail ∧
      (∀ z ∈ β.support, z = pt m₁ ∨ z = pt m₂ ∨
        (∃ l ≤ i, z = (2 : ℤ) • sideRay D G ξ σ m₁ l) ∨
        (∃ l ≤ j, z = (2 : ℤ) • sideRay D G ξ σ m₂ l) ∨
        (∃ l < i, z = sideRay D G ξ σ m₁ l + sideRay D G ξ σ m₁ (l + 1)) ∨
        ∃ l < j, z = sideRay D G ξ σ m₂ l + sideRay D G ξ σ m₂ (l + 1)) ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₂ ∨ e.2 = pt m₂) =
        [(pt m₂, (2 : ℤ) • sideRay D G ξ σ m₂ 0)] ∧
      (β.darts.map (·.toProd)).filter (fun e => e.1 = pt m₁ ∨ e.2 = pt m₁) =
        [((2 : ℤ) • sideRay D G ξ σ m₁ 0, pt m₁)] :=
  exists_closingWalk_route_of_injective hΩ hξ (injective_crossAt_route hΩ hξ.2.1 hξ.2.2) σ hm hij hfirst
    pt hpt

end AhlbergHoffman.A2.PartE
