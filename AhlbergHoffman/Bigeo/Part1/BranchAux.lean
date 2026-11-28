/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part1.TrapAux
public import AhlbergHoffman.Bigeo.Part1.TildeRAux
public import AhlbergHoffman.Bigeo.Part1.RayConeAux

/-!
# Branching bound

A step of the proof of `exceptional_countable_cover` (the branching step): almost surely at most two
labels of a chart are realized both through a neighbour `a₁` and through another neighbour `a₂` of a vertex.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1
open SimpleGraph AhlbergHoffman MeasureTheory Filter

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Three blocks of two colours, blocks ordered, colours distinct inside blocks: an alternating pattern. -/
theorem branch_comb (X : Fin 3 → Fin 2 → ℤ) (hlt : ∀ i j c c', i < j → X i c < X j c')
    (hne : ∀ i, X i 0 ≠ X i 1) :
    ∃ c c' : Fin 2, c ≠ c' ∧ ∃ i₁ i₂ i₃ i₄ : Fin 3,
      X i₁ c < X i₂ c' ∧ X i₂ c' < X i₃ c ∧ X i₃ c < X i₄ c' := by
  have hne' : ∀ i (c c' : Fin 2), c ≠ c' → X i c ≠ X i c' := by
    intro i c c' h
    fin_cases c <;> fin_cases c' <;>
      first | exact absurd rfl h | exact hne i | exact (hne i).symm
  have key : ∀ c c' : Fin 2, c ≠ c' → X 0 c < X 0 c' → ∃ c c' : Fin 2, c ≠ c' ∧ ∃ i₁ i₂ i₃ i₄ : Fin 3,
      X i₁ c < X i₂ c' ∧ X i₂ c' < X i₃ c ∧ X i₃ c < X i₄ c' := by
    intro c c' hcc h0
    rcases lt_or_gt_of_ne (hne' 1 c c' hcc) with h1 | h1
    · exact ⟨c, c', hcc, 0, 0, 1, 1, h0, hlt 0 1 c' c (by decide), h1⟩
    · exact ⟨c, c', hcc, 0, 0, 1, 2, h0, hlt 0 1 c' c (by decide), hlt 1 2 c c' (by decide)⟩
  rcases lt_or_gt_of_ne (hne 0) with h | h
  · exact key 0 1 (by decide) h
  · exact key 1 0 (by decide) h

theorem ray_adj {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    ∀ n, grid.Adj (g n) (g (n + 1)) := ((R418.Exist.isRay_iff ω _).1 hg.2).1

/-- Two rays of different second vertices meet only at the root. -/
theorem no_meet {ω : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) {x : ℤ × ℤ}
    {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (hh : h ∈ rays ω x) (hne : g 1 ≠ h 1) {k l : ℕ}
    (hk : 1 ≤ k) (e : g k = h l) : False := by
  obtain ⟨hkl, hall⟩ := Glue.treeLike_of_mem_rays hu hg hh k l e
  exact hne (hall 1 hk)

/-- The arc `g[1..i]⁻¹ ++ h[1..j]` through the common second vertex. -/
theorem exists_arc {ω : Config} {x : ℤ × ℤ} {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (hh : h ∈ rays ω x)
    (h1 : g 1 = h 1) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∃ P : grid.Walk (g i) (h j), ∀ v ∈ P.support,
      ∃ k, 1 ≤ k ∧ ((k ≤ i ∧ g k = v) ∨ (k ≤ j ∧ h k = v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨P, hP⟩ := exists_walk_two (a := fun k => g (k + 1)) (b := fun k => h (k + 1))
    (fun k => ray_adj hg (k + 1)) (fun k => ray_adj hh (k + 1)) h1 m n
  refine ⟨P, fun v hv => ?_⟩
  rcases (hP v).1 hv with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
  · exact ⟨k + 1, by omega, Or.inl ⟨by omega, e⟩⟩
  · exact ⟨k + 1, by omega, Or.inr ⟨by omega, e⟩⟩

theorem branch_core {ω : Config} (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x : ℤ × ℤ} {a : Fin 2 → ℤ × ℤ} (ha : a 0 ≠ a 1) (G : Fin 3 → Fin 2 → ℕ → ℤ × ℤ)
    (hG : ∀ i c, G i c ∈ rays ω x) (h1 : ∀ i c, G i c 1 = a c) {N : ℤ} (hN : J.x2 x < N)
    (ι : Fin 3 → Fin 2 → ℕ) (hι : ∀ i c, IsFirstArrival (G i c) (J.row N) (ι i c))
    (hlt : ∀ i j c c', i < j → J.x1 (G i c (ι i c)) < J.x1 (G j c' (ι j c')))
    (hne : ∀ i, J.x1 (G i 0 (ι i 0)) ≠ J.x1 (G i 1 (ι i 1))) : False := by
  obtain ⟨c, c', hcc, i₁, i₂, i₃, i₄, e1, e2, e3⟩ :=
    branch_comb (fun i c => J.x1 (G i c (ι i c))) hlt hne
  have hac : a c ≠ a c' := by
    fin_cases c <;> fin_cases c' <;>
      first | exact absurd rfl hcc | exact ha | exact ha.symm
  have hga : ∀ i c, 1 ≤ ι i c := by
    intro i c
    by_contra h
    have h0 : ι i c = 0 := by omega
    have := (hι i c).1
    rw [h0, (hG i c).1] at this
    have h2 : J.x2 x = N := this
    omega
  have hh : ∀ u v, grid.Adj u v → J.x2 v ≤ J.x2 u + 1 := fun u v h => (x2_adj J h).1
  have bound : ∀ i c k, k ≤ ι i c → J.x2 (G i c k) ≤ N := fun i c k hk =>
    le_of_isFirstArrival (ray_adj (hG i c)) J.x2 hh (hι i c)
      (by rw [(hG i c).1]; exact hN.le) k hk
  have hcol : ∀ i i' c, ∃ P : grid.Walk (G i c (ι i c)) (G i' c (ι i' c)),
      ∀ v ∈ P.support, J.x2 v ≤ N ∧ ∃ k, 1 ≤ k ∧
        ((k ≤ ι i c ∧ G i c k = v) ∨ (k ≤ ι i' c ∧ G i' c k = v)) := by
    intro i i' c
    obtain ⟨P, hP⟩ := exists_arc (hG i c) (hG i' c) (by rw [h1, h1]) (hga i c) (hga i' c)
    refine ⟨P, fun v hv => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hP v hv
    refine ⟨?_, k, hk, hk'⟩
    rcases hk' with ⟨hk', rfl⟩ | ⟨hk', rfl⟩
    · exact bound _ _ _ hk'
    · exact bound _ _ _ hk'
  obtain ⟨P, hP⟩ := hcol i₁ i₃ c
  obtain ⟨Q, hQ⟩ := hcol i₂ i₄ c'
  obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_chartChords J P Q (N := N)
    (fun v hv => (hP v hv).1) (fun v hv => (hQ v hv).1)
    (hι i₁ c).1 (hι i₃ c).1 (hι i₂ c').1 (hι i₄ c').1 e1 e2 e3
  obtain ⟨-, k, hk, hP'⟩ := hP v hvP
  obtain ⟨-, l, hl, hQ'⟩ := hQ v hvQ
  obtain ⟨i, hi⟩ : ∃ i, G i c k = v := by
    rcases hP' with ⟨_, e⟩ | ⟨_, e⟩
    exacts [⟨_, e⟩, ⟨_, e⟩]
  obtain ⟨i', hi'⟩ : ∃ i', G i' c' l = v := by
    rcases hQ' with ⟨_, e⟩ | ⟨_, e⟩
    exacts [⟨_, e⟩, ⟨_, e⟩]
  exact no_meet hu (hG i c) (hG i' c') (by rw [h1, h1]; exact hac) hk (hi.trans hi'.symm)

theorem ae_branching_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (x a₁ a₂ : ℤ × ℤ), a₁ ≠ a₂ → ∀ ρ₁ ρ₂ ρ₃ : Plane →L[ℝ] ℝ,
      (∀ ρ ∈ ({ρ₁, ρ₂, ρ₃} : Set (Plane →L[ℝ] ℝ)), ρ ∈ J.arc ∧
        (∃ g ∈ rays ω x, g 1 = a₁ ∧ BusemannLinearTo ω g ρ) ∧
        (∃ g ∈ rays ω x, g 1 = a₂ ∧ BusemannLinearTo ω g ρ)) →
      J.r ρ₁ < J.r ρ₂ → J.r ρ₂ < J.r ρ₃ → False := by
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP, disjointTails_of_r_lt P hP μ hμ D₀ J,
    stable_row_order P hP μ hμ D₀ J, ae_upperRay_cone P hP μ hμ J] with ω hpu h29 h27 hcone
  obtain ⟨hpos, hu⟩ := hpu
  intro x a₁ a₂ hne ρ₁ ρ₂ ρ₃ hall hr12 hr23
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ : ∃ ρ : Fin 3 → Plane →L[ℝ] ℝ, ρ 0 = ρ₁ ∧ ρ 1 = ρ₂ ∧ ρ 2 = ρ₃ :=
    ⟨![ρ₁, ρ₂, ρ₃], rfl, rfl, rfl⟩
  obtain ⟨a, ha0, ha1⟩ : ∃ a : Fin 2 → ℤ × ℤ, a 0 = a₁ ∧ a 1 = a₂ := ⟨![a₁, a₂], rfl, rfl⟩
  have hmem : ∀ i, ρ i ∈ ({ρ₁, ρ₂, ρ₃} : Set (Plane →L[ℝ] ℝ)) := by
    intro i
    fin_cases i
    exacts [Or.inl hρ1, Or.inr (Or.inl hρ2), Or.inr (Or.inr hρ3)]
  have hρ := fun i => hall (ρ i) (hmem i)
  have hrlt : ∀ i j : Fin 3, i < j → J.r (ρ i) < J.r (ρ j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hij; decide)
      | (show J.r (ρ 0) < J.r (ρ 1); rw [hρ1, hρ2]; exact hr12)
      | (show J.r (ρ 1) < J.r (ρ 2); rw [hρ2, hρ3]; exact hr23)
      | (show J.r (ρ 0) < J.r (ρ 2); rw [hρ1, hρ3]; exact hr12.trans hr23)
  have hex : ∀ i c, ∃ g ∈ rays ω x, g 1 = a c ∧ BusemannLinearTo ω g (ρ i) := by
    intro i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [ha0]; exact (hρ i).2.1
    · rw [ha1]; exact (hρ i).2.2
  choose G hGr hG1 hGB using hex
  have ha : a 0 ≠ a 1 := by rw [ha0, ha1]; exact hne
  have hup : ∀ i c, Filter.Tendsto (fun n => J.x2 (G i c n)) atTop atTop := fun i c =>
    (hcone x (G i c) (hGr i c) (ρ i) (hρ i).1 (hGB i c)).2
  have hupper : ∀ i c, IsUpperRay J ω (G i c) := fun i c =>
    ⟨injective_of_isRay_of_pos hpos (hGr i c).2, (hGr i c).2, ρ i, (hρ i).1, hGB i c⟩
  have ev1 : ∀ i j c c', i < j → ∀ᶠ N in atTop, J.ArrivesLeft (G i c) (G j c') N := fun i j c c' hij =>
    (h29.1 x x (G i c) (hGr i c) (G j c') (hGr j c') (ρ i) (hρ i).1 (ρ j) (hρ j).1
      (hGB i c) (hGB j c') (hrlt i j hij)).2
  have ev2 : ∀ i, ∀ᶠ N in atTop,
      J.ArrivesLeft (G i 0) (G i 1) N ∨ J.ArrivesLeft (G i 1) (G i 0) N := by
    intro i
    have hd : DisjointTails (G i 0) (G i 1) := ⟨1, 1, fun k l e =>
      no_meet hu (hGr i 0) (hGr i 1) (by rw [hG1, hG1]; exact ha) (by omega) e⟩
    rcases h27.1 x x (G i 0) (hGr i 0) (G i 1) (hGr i 1) (hupper i 0) (hupper i 1) hd with h | h
    · exact h.mono fun N h => Or.inl h
    · exact h.mono fun N h => Or.inr h
  have ev3 : ∀ i c, ∀ᶠ N in atTop, ∃ n, IsFirstArrival (G i c) (J.row N) n := fun i c =>
    (eventually_ge_atTop (J.x2 x)).mono fun N hN =>
      exists_isFirstArrival_row_atTop J (ray_adj (hGr i c)) (hup i c)
        (by rw [(hGr i c).1]; exact hN)
  have E1 : ∀ᶠ N in atTop, ∀ i j c c', i < j → J.ArrivesLeft (G i c) (G j c') N := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    rw [Filter.eventually_all]; intro c
    rw [Filter.eventually_all]; intro c'
    by_cases hij : i < j
    · exact (ev1 i j c c' hij).mono fun N h _ => h
    · exact Eventually.of_forall fun N h => absurd h hij
  have E2 := Filter.eventually_all.2 ev2
  have E3 : ∀ᶠ N in atTop, ∀ i c, ∃ n, IsFirstArrival (G i c) (J.row N) n := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro c
    exact ev3 i c
  obtain ⟨N, h1, h2, h3, h4⟩ := (E1.and (E2.and (E3.and (eventually_gt_atTop (J.x2 x))))).exists
  choose ι hι using h3
  refine branch_core J hu ha G hGr hG1 h4 ι hι ?_ ?_
  · intro i j c c' hij
    obtain ⟨p, q, hp, hq, hl⟩ := h1 i j c c' hij
    rwa [isFirstArrival_unique hp (hι i c), isFirstArrival_unique hq (hι j c')] at hl
  · intro i
    rcases h2 i with ⟨p, q, hp, hq, hl⟩ | ⟨p, q, hp, hq, hl⟩
    · rw [isFirstArrival_unique hp (hι i 0), isFirstArrival_unique hq (hι i 1)] at hl
      exact hl.ne
    · rw [isFirstArrival_unique hp (hι i 1), isFirstArrival_unique hq (hι i 0)] at hl
      exact hl.ne'

end AhlbergHoffman.Bigeo.Part1
