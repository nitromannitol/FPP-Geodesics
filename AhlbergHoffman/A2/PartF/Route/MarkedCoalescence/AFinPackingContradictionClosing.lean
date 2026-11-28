/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradictionOrbit

/-!
# Closing trails along marked rays

Double the two simple ray segments up to their first
meeting, then join the two crossing midpoints. Parity and phase confinement
exclude shared refined edges. The lattice constructions follow `PartE`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner SimpleGraph Planar

namespace MarkedCoalescenceAux

theorem refined_mid_ne_two {u v : ℤ × ℤ} (h : squareLattice.Adj u v) (y : ℤ × ℤ) :
    u + v ≠ (2 : ℤ) • y := by
  rw [squareLattice_adj_iff] at h
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  omega

theorem refined_adj_two_mid {u v : ℤ × ℤ} (h : squareLattice.Adj u v) :
    squareLattice.Adj ((2 : ℤ) • u) (u + v) ∧ squareLattice.Adj (u + v) ((2 : ℤ) • v) := by
  rw [squareLattice_adj_iff] at h ⊢
  rw [squareLattice_adj_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  omega

theorem refined_two_smul_inj {x y : ℤ × ℤ} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  ext <;> omega

/-- The walk along a doubled ray, through the midpoints of its edges. -/
theorem refined_double_exists (g : ℕ → ℤ × ℤ)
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
    obtain ⟨ha1, ha2⟩ := refined_adj_two_mid (hadj k)
    have hmid_inj : ∀ l, g l + g (l + 1) = g k + g (k + 1) → l = k := by
      intro l hl
      rcases refined_pair_eq (hadj l) (hadj k) hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinj h1
      · have a1 := hinj h1
        have a2 := hinj h2
        omega
    have hnot1 : s(g k + g (k + 1), (2 : ℤ) • g (k + 1)) ∉ B.edges := by
      intro h
      have hz := Walk.fst_mem_support_of_mem_edges _ h
      rcases hBs _ hz with ⟨l, -, -, hl⟩ | ⟨l, hl1, hl2, hl⟩
      · exact refined_mid_ne_two (hadj k) _ hl
      · have := hmid_inj l hl.symm
        omega
    have hnot2 : s((2 : ℤ) • g k, g k + g (k + 1)) ∉
        (Walk.cons ha2 B).edges := by
      rw [Walk.edges_cons, List.mem_cons]
      rintro (h | h)
      · rcases Sym2.eq_iff.1 h with ⟨ha, -⟩ | ⟨ha, -⟩
        · exact (refined_mid_ne_two (hadj k) _ ha.symm)
        · have := hinj (refined_two_smul_inj ha)
          omega
      · have hz := Walk.fst_mem_support_of_mem_edges _ h
        rcases hBs _ hz with ⟨l, hl1, hl2, hl⟩ | ⟨l, hl1, hl2, hl⟩
        · have := hinj (refined_two_smul_inj hl)
          omega
        · exact refined_mid_ne_two (hadj l) _ hl.symm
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

theorem refined_ray_exists (g : ℕ → ℤ × ℤ)
    (hadj : ∀ l, squareLattice.Adj (g l) (g (l + 1))) (hinj : Function.Injective g) (P : ℤ × ℤ)
    (hP0 : squareLattice.Adj P ((2 : ℤ) • g 0)) (hPe : ∀ y, P ≠ (2 : ℤ) • y)
    (hPm : ∀ l, P ≠ g l + g (l + 1)) (n : ℕ) :
    ∃ A : squareLattice.Walk P ((2 : ℤ) • g n), A.IsTrail ∧
      (∀ z ∈ A.support, z = P ∨ (∃ l, l ≤ n ∧ z = (2 : ℤ) • g l) ∨
        ∃ l, l < n ∧ z = g l + g (l + 1)) ∧
      (∀ e ∈ A.edges, e = s(P, (2 : ℤ) • g 0) ∨ ∃ l, l < n ∧
        (e = s(g l + g (l + 1), (2 : ℤ) • g l) ∨ e = s(g l + g (l + 1), (2 : ℤ) • g (l + 1)))) ∧
      (A.darts.map (·.toProd)).filter (fun e => e.1 = P ∨ e.2 = P) = [(P, (2 : ℤ) • g 0)] := by
  obtain ⟨B, hB, hBs, hBe⟩ := refined_double_exists g hadj hinj n 0 n (by simp)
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

theorem refined_filter_reverse {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (x : ℤ × ℤ) :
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

theorem refined_closing_exists (g₁ g₂ : ℕ → ℤ × ℤ)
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
  obtain ⟨A, hA, hAs, hAe, hAd⟩ := refined_ray_exists g₂ hadj₂ hinj₂ P₂ h0₂ hPe₂ hPm₂₂ j
  obtain ⟨C, hC, hCs, hCe, hCd⟩ := refined_ray_exists g₁ hadj₁ hinj₁ P₁ h0₁ hPe₁ hPm₁₁ i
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
      · rcases refined_pair_eq (hadj₂ l) (hadj₁ l') (h.symm.trans (h1.trans h')) with
          ⟨h3, -⟩ | ⟨-, h3⟩
        · exact hfirst l' hl' l h3.symm
        · exact hfirst l' hl' (l + 1) h3.symm
    · -- μ' = 2 • y'
      rcases hμ with h | ⟨l, hl, h⟩
      · exact hPe₂ _ (h.symm.trans h1)
      · exact refined_mid_ne_two (hadj₂ l) _ (h.symm.trans h1)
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
      rw [hC', Walk.darts_copy, refined_filter_reverse, hCd]
      simp
    rw [hA1, hCr, List.nil_append]

variable {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided} {G : MarkedArrows}

/-- A crossing midpoint is not the midpoint of a phase-confined ray edge. -/
theorem marked_pt_ne_ray_mid {ξ : MarkedState D} {σ : Bool}
    {h : markedSideDomain C J O D σ ξ}
    (hphase : ∀ m k, if σ then
      Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G σ ξ m h k) < ξ.s else
      ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G σ ξ m h k))
    (m m' : ℤ) (l : ℕ) :
    markedXMinus D ξ m + markedXPlus D ξ m ≠
      markedSideRay C J O D G σ ξ m' h l + markedSideRay C J O D G σ ξ m' h (l + 1) := by
  intro he
  have hadj : squareLattice.Adj (markedXMinus D ξ m) (markedXPlus D ξ m) := refined_adj_corner _ _
  have hadj' : squareLattice.Adj (markedSideRay C J O D G σ ξ m' h l)
      (markedSideRay C J O D G σ ξ m' h (l + 1)) := by
    rw [← Glue.grid_eq_squareLattice]
    cases σ <;> exact markedRay_adj G ξ.ω ξ.ρ _ _ l
  have p := profile_markedXPlus_lt_lt_markedXMinus ξ m
  rcases refined_pair_eq hadj hadj' he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · cases σ
    · have hp := hphase m' (l + 1)
      change ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G false ξ m' h (l + 1)) at hp
      rw [← h2] at hp
      exact hp.not_gt p.1
    · have hp := hphase m' l
      change Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G true ξ m' h l) < ξ.s at hp
      rw [← h1] at hp
      exact hp.not_gt p.2
  · cases σ
    · have hp := hphase m' l
      change ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G false ξ m' h l) at hp
      rw [← h2] at hp
      exact hp.not_gt p.1
    · have hp := hphase m' (l + 1)
      change Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G true ξ m' h (l + 1)) < ξ.s at hp
      rw [← h1] at hp
      exact hp.not_gt p.2

end MarkedCoalescenceAux

open MarkedCoalescenceAux

theorem Route.F823 (hF807 : Stmt.F807) (hF747 : Stmt.F747)
    (hF806 : Stmt.F806) (hF808 : Stmt.F808) : Stmt.F823 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG
  filter_upwards [hF807 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG,
    hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0,
    hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD,
    hF808 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG,
    ae_isMetricConfig P hP] with ω hphase htight hdomain hinjective hmetric
  intro ξ hξ hsigma σ h m₁ m₂ hm i j hij hfirst pt hpt
  subst ω
  obtain ⟨hl, hu⟩ := hdomain ξ rfl hsigma.2.1
  have hconf : ∀ m k, if σ then
      Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G σ ξ m h k) < ξ.s else
      ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedSideRay C J O D G σ ξ m h k) := by
    cases σ
    · exact fun m k => (hphase ξ rfl hsigma hl hu _).1
        (profile_markedXPlus_lt_lt_markedXMinus ξ m).2 k
    · exact fun m k => (hphase ξ rfl hsigma hl hu _).2
        (profile_markedXPlus_lt_lt_markedXMinus ξ m).1 k
  have hray : ∀ m, Planar.IsRay squareLattice (markedSideRay C J O D G σ ξ m h) := by
    intro m
    cases σ
    · exact Glue.isRay_planar hmetric.1
        (htight ξ.ρ hsigma.2.1 _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t h).1 (markedXMinus D ξ m)).2.1.2.1.2
    · exact Glue.isRay_planar hmetric.1
        (htight ξ.ρ hsigma.2.1 _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t h).1 (markedXPlus D ξ m)).2.1.2.1.2
  have hinj := hinjective ξ rfl hsigma
  have hadj : ∀ n, Planar.squareLattice.Adj (markedXMinus D ξ n) (markedXPlus D ξ n) :=
    fun n => refined_adj_corner _ _
  have h0 : ∀ n, Planar.squareLattice.Adj (pt n) ((2 : ℤ) • markedSideRay C J O D G σ ξ n h 0) := by
    intro n
    rw [hpt]
    cases σ
    · exact (refined_adj_two_mid (hadj n)).1.symm
    · exact (refined_adj_two_mid (hadj n)).2
  have hPe : ∀ n y, pt n ≠ (2 : ℤ) • y := by
    intro n y
    rw [hpt]
    exact refined_mid_ne_two (hadj n) y
  have hPm : ∀ n n' l, pt n ≠ markedSideRay C J O D G σ ξ n' h l + markedSideRay C J O D G σ ξ n' h (l + 1) := by
    intro n n' l
    rw [hpt]
    exact marked_pt_ne_ray_mid hconf n n' l
  exact refined_closing_exists (markedSideRay C J O D G σ ξ m₁ h) (markedSideRay C J O D G σ ξ m₂ h) (hray m₁).adj
    (hray m₂).adj (hray m₁).injective (hray m₂).injective i j hij hfirst (pt m₁) (pt m₂)
    (h0 m₁) (h0 m₂)
    (fun h => by have := refined_pt_injective hinj.2 hpt h; omega)
    (hPe m₁) (hPe m₂) (hPm m₁ m₁) (hPm m₁ m₂) (hPm m₂ m₁) (hPm m₂ m₂)

end AhlbergHoffman.A2.PartF
