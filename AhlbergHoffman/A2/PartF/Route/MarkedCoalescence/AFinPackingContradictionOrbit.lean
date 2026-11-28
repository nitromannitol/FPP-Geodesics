/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.Infra.Planar.Winding

/-!
# Refined lattice orbit trails

The midpoints of the distinct crossed edges alternate
with cell centres. The induction for trails is the lattice construction of
`PartE`, specialized to the marked crossing sequence.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner SimpleGraph Planar

namespace MarkedCoalescenceAux

theorem refined_mem_edges_iff {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (a b : ℤ × ℤ) :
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

theorem refined_pair_eq {u v u' v' : ℤ × ℤ} (h : squareLattice.Adj u v)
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

theorem refined_orbit_exists (f g : ℤ → ℤ × ℤ)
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
      rw [refined_mem_edges_iff]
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

theorem refined_corner_add (q : Vertex) (i : Fin 4) :
    corner q i + corner q (i + 1) = (2 : ℤ) • q + (1, 1) + step i := by
  obtain ⟨a, b⟩ := q
  fin_cases i <;> ext <;> simp [corner, step] <;> omega

theorem refined_adj_add_step (x : Vertex) (i : Fin 4) :
    Planar.squareLattice.Adj x (x + step i) := by
  rw [Planar.squareLattice_adj_iff]
  fin_cases i <;> simp [step] <;> omega

theorem refined_adj_corner (q : Vertex) (i : Fin 4) :
    Planar.squareLattice.Adj (corner q i) (corner q (i + 1)) := by
  rw [Planar.squareLattice_adj_iff]
  obtain ⟨a, b⟩ := q
  fin_cases i <;> simp [corner]

/-- The midpoint of an edge of the lattice is not the centre of a cell. -/
theorem refined_mid_ne_cen {u v : ℤ × ℤ} (h : Planar.squareLattice.Adj u v) (q : ℤ × ℤ) :
    u + v ≠ (2 : ℤ) • q + (1, 1) := by
  rw [Planar.squareLattice_adj_iff] at h
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  omega

variable {D : MarkedVarData}

theorem refined_crossAt_succ (ξ : MarkedState D) (k : ℤ) :
    ∃ j : Fin 4, (markedAt D ξ (k + 1)).q = (markedAt D ξ k).q + step j ∧
      (markedAt D ξ (k + 1)).i = j + 2 := by
  have h : markedAt D ξ (k + 1) = (markedPerm D) (markedAt D ξ k) := by
    rw [add_comm, markedAt_add, markedAt_one]
  rw [h]
  exact ⟨_, rfl, rfl⟩

/-- Distinct crossed edges have distinct midpoints. -/
theorem refined_pt_injective {ξ : MarkedState D}
    (hinj : ∀ m n : ℤ, (markedXMinus D ξ m, markedXPlus D ξ m) = (markedXMinus D ξ n, markedXPlus D ξ n) → m = n)
    {pt : ℤ → ℤ × ℤ} (hpt : ∀ k, pt k = markedXMinus D ξ k + markedXPlus D ξ k) : Function.Injective pt := by
  intro a b hab
  rw [hpt, hpt] at hab
  have hadj : ∀ n, Planar.squareLattice.Adj (markedXMinus D ξ n) (markedXPlus D ξ n) :=
    fun n => refined_adj_corner _ _
  rcases refined_pair_eq (hadj a) (hadj b) hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hinj a b (by rw [h1, h2])
  · exfalso
    have p1 := (profile_markedXPlus_lt_lt_markedXMinus ξ a).2
    have p2 := (profile_markedXPlus_lt_lt_markedXMinus ξ b).1
    rw [h1] at p1
    linarith

end MarkedCoalescenceAux

open MarkedCoalescenceAux

theorem Route.F822 (hF808 : Stmt.F808) : Stmt.F822 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  filter_upwards [hF808 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG]
      with ω hinjective
  intro ξ hξ hsigma m₁ m₂ hm pt cen hpt hcen
  have hinj := hinjective ξ hξ hsigma
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m₂ = m₁ + n := ⟨(m₂ - m₁).toNat, by omega⟩
  have hpt' : ∀ k, pt k = cen k + step (markedAt D ξ k).i := by
    intro k
    rw [hpt, hcen]
    exact refined_corner_add _ _
  have hnext : ∀ k, ∃ j : Fin 4, pt (k + 1) = cen k + step j := by
    intro k
    obtain ⟨j, hq, hi⟩ := refined_crossAt_succ ξ k
    refine ⟨j, ?_⟩
    rw [hpt', hcen, hcen, hq, hi]
    obtain ⟨a, b⟩ := (markedAt D ξ k).q
    fin_cases j <;> ext <;> simp [step] <;> omega
  refine refined_orbit_exists pt cen ?_ ?_ ?_ (refined_pt_injective hinj.2 hpt) ?_ n m₁
    (m₁ + n) rfl
  · intro k
    rw [hpt' k]
    exact (refined_adj_add_step _ _).symm
  · intro k
    obtain ⟨j, hj⟩ := hnext k
    rw [hj]
    exact refined_adj_add_step _ _
  · intro k l hkl
    rw [hpt k, hcen l] at hkl
    exact refined_mid_ne_cen (refined_adj_corner (markedAt D ξ k).q (markedAt D ξ k).i) _ hkl
  · intro k
    obtain ⟨j, hq, -⟩ := refined_crossAt_succ ξ k
    rw [hcen, hcen, hq]
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases j <;> simp [step] at h1 h2

end AhlbergHoffman.A2.PartF
