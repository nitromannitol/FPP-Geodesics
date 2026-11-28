/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart
public import AhlbergHoffman.Infra.Planar.Strip
public import AhlbergHoffman.Infra.RayGlue

/-!
# Row order of first arrivals in chart coordinates

Transport of the end order of the planar strip library (`Infra/Planar/Strip.lean`) through the coordinate
maps `φ w = (x₂ w, x₁ w)` (upward paths) and `ψ w = (-x₂ w, x₁ w)` (downward paths) of a chart `J`: the
order of first arrivals `J.ArrivesLeft` of two nearest-neighbour paths with disjoint tails is stable on high
(resp. low) rows, and agrees with the order of last visits of a common row.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman.Planar

/-- First arrivals on the rows `(φ w).1 = N`, ordered by `(φ w).2` (generic form of `Chart.ArrivesLeft`). -/
def ArrLeftGen (φ : ℤ × ℤ → ℤ × ℤ) (f g : ℕ → ℤ × ℤ) (N : ℤ) : Prop :=
  ∃ i j : ℕ, IsFirstArrival f {w | (φ w).1 = N} i ∧ IsFirstArrival g {w | (φ w).1 = N} j ∧
    (φ (f i)).2 < (φ (g j)).2

theorem isFirstArrival_unique {π : ℕ → ℤ × ℤ} {S : Set (ℤ × ℤ)} {i j : ℕ}
    (hi : IsFirstArrival π S i) (hj : IsFirstArrival π S j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (hj.2 i h)
  · exact h
  · exact absurd hj.1 (hi.2 j h)

theorem firstHit_eq_of_isFirstArrival {φ : ℤ × ℤ → ℤ × ℤ} {f : ℕ → ℤ × ℤ} {N : ℤ} {i : ℕ}
    (hi : IsFirstArrival f {w | (φ w).1 = N} i) : firstHit (φ ∘ f) N = φ (f i) := by
  have : sInf {n | ((φ ∘ f) n).1 = N} = i := by
    apply le_antisymm
    · exact Nat.sInf_le hi.1
    · apply le_csInf ⟨i, hi.1⟩
      intro m hm
      by_contra h
      exact hi.2 m (not_le.1 h) hm
  simp only [firstHit, this]
  rfl

theorem exists_isFirstArrival_gen {φ : ℤ × ℤ → ℤ × ℤ} {f : ℕ → ℤ × ℤ}
    (hφ : ∀ u v, grid.Adj u v → squareLattice.Adj (φ u) (φ v))
    (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hfu : Tendsto (fun n => (φ (f n)).1) atTop atTop) {N : ℤ} (hN : (φ (f 0)).1 ≤ N) :
    ∃ i, IsFirstArrival f {w | (φ w).1 = N} i := by
  obtain ⟨μ, -, h1, h2⟩ := firstHit_spec (f := φ ∘ f) (fun n => hφ _ _ (hf n)) hfu hN
  refine ⟨μ, h1, fun m hm hmem => ?_⟩
  have h3 : (φ (f m)).1 = N := hmem
  have h4 : (φ (f m)).1 < N := h2 m hm
  omega

theorem arrLeftGen_iff {φ : ℤ × ℤ → ℤ × ℤ} {f g : ℕ → ℤ × ℤ} {N : ℤ}
    (hf : ∃ i, IsFirstArrival f {w | (φ w).1 = N} i) (hg : ∃ i, IsFirstArrival g {w | (φ w).1 = N} i) :
    ArrLeftGen φ f g N ↔ (firstHit (φ ∘ f) N).2 < (firstHit (φ ∘ g) N).2 := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  rw [firstHit_eq_of_isFirstArrival hi, firstHit_eq_of_isFirstArrival hj]
  constructor
  · rintro ⟨i', j', hi', hj', h⟩
    rwa [isFirstArrival_unique hi hi', isFirstArrival_unique hj hj']
  · intro h; exact ⟨i, j, hi, hj, h⟩

theorem not_arrLeftGen_and {φ : ℤ × ℤ → ℤ × ℤ} {f g : ℕ → ℤ × ℤ} {N : ℤ} :
    ¬ (ArrLeftGen φ f g N ∧ ArrLeftGen φ g f N) := by
  rintro ⟨⟨i, j, hi, hj, h⟩, ⟨j', i', hj', hi', h'⟩⟩
  rw [isFirstArrival_unique hi hi', isFirstArrival_unique hj hj'] at h
  exact lt_asymm h h'

theorem eventually_arrLeftGen_of_eventuallyBelow {φ : ℤ × ℤ → ℤ × ℤ} {f g : ℕ → ℤ × ℤ}
    (hφ : ∀ u v, grid.Adj u v → squareLattice.Adj (φ u) (φ v))
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => (φ (f n)).1) atTop atTop)
    (hgu : Tendsto (fun n => (φ (g n)).1) atTop atTop)
    (h : EventuallyBelow (φ ∘ f) (φ ∘ g)) : ∀ᶠ N in atTop, ArrLeftGen φ f g N := by
  filter_upwards [h, eventually_ge_atTop (max (φ (f 0)).1 (φ (g 0)).1)] with N hN hN0
  exact (arrLeftGen_iff (exists_isFirstArrival_gen hφ hf hfu (le_trans (le_max_left _ _) hN0))
    (exists_isFirstArrival_gen hφ hg hgu (le_trans (le_max_right _ _) hN0))).2 hN

theorem arrLeftGen_or_atTop {φ : ℤ × ℤ → ℤ × ℤ} {f g : ℕ → ℤ × ℤ}
    (hφ : ∀ u v, grid.Adj u v → squareLattice.Adj (φ u) (φ v)) (hinj : Function.Injective φ)
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => (φ (f n)).1) atTop atTop)
    (hgu : Tendsto (fun n => (φ (g n)).1) atTop atTop) (hfg : DisjointTails f g) :
    (∀ᶠ N in atTop, ArrLeftGen φ f g N) ∨ ∀ᶠ N in atTop, ArrLeftGen φ g f N := by
  obtain ⟨a, b, hab⟩ := hfg
  have hd : ∃ n₀, ∀ i j, n₀ ≤ i → n₀ ≤ j → (φ ∘ f) i ≠ (φ ∘ g) j := by
    refine ⟨max a b, fun i j hi hj => ?_⟩
    intro h
    have h := hinj h
    have := hab (i - a) (j - b)
    rw [show a + (i - a) = i by omega, show b + (j - b) = j by omega] at this
    exact this h
  rcases eventuallyBelow_or_eventuallyBelow (fun n => hφ _ _ (hf n)) (fun n => hφ _ _ (hg n))
    hfu hgu hd with h | h
  · exact Or.inl (eventually_arrLeftGen_of_eventuallyBelow hφ hf hg hfu hgu h)
  · exact Or.inr (eventually_arrLeftGen_of_eventuallyBelow hφ hg hf hgu hfu h)

theorem eventually_arrLeftGen_of_lastVisit {φ : ℤ × ℤ → ℤ × ℤ} {f g : ℕ → ℤ × ℤ}
    (hφ : ∀ u v, grid.Adj u v → squareLattice.Adj (φ u) (φ v)) (hinj : Function.Injective φ)
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => (φ (f n)).1) atTop atTop)
    (hgu : Tendsto (fun n => (φ (g n)).1) atTop atTop)
    {h : ℤ} {lf lg : ℕ} (hlf : (φ (f lf)).1 = h) (hlg : (φ (g lg)).1 = h)
    (hf' : ∀ n, lf < n → h < (φ (f n)).1) (hg' : ∀ n, lg < n → h < (φ (g n)).1)
    (hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j) (hlt : (φ (f lf)).2 < (φ (g lg)).2) :
    ∀ᶠ N in atTop, ArrLeftGen φ f g N :=
  eventually_arrLeftGen_of_eventuallyBelow hφ hf hg hfu hgu
    (eventuallyBelow_of_lastVisit (fun n => hφ _ _ (hf n)) (fun n => hφ _ _ (hg n)) hfu hgu
      hlf hlg hf' hg' (fun i j hi hj h => hdisj i j hi hj (hinj h)) hlt)

/-! ### The two coordinate maps of a chart -/

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- The upward coordinate map `w ↦ (x₂ w, x₁ w)`. -/
def _root_.AhlbergHoffman.Bigeo.Chart.up (w : ℤ × ℤ) : ℤ × ℤ := (J.x2 w, J.x1 w)

/-- The downward coordinate map `w ↦ (-x₂ w, x₁ w)`. -/
def _root_.AhlbergHoffman.Bigeo.Chart.down (w : ℤ × ℤ) : ℤ × ℤ := (-J.x2 w, J.x1 w)

theorem _root_.AhlbergHoffman.Bigeo.Chart.adj_up {u v : ℤ × ℤ} (h : grid.Adj u v) : squareLattice.Adj (J.up u) (J.up v) := by
  have := J.F.adj_grid h
  rw [squareLattice_adj_iff] at this ⊢
  simp only [Chart.up, Chart.x1, Chart.x2]
  omega

theorem _root_.AhlbergHoffman.Bigeo.Chart.adj_down {u v : ℤ × ℤ} (h : grid.Adj u v) : squareLattice.Adj (J.down u) (J.down v) := by
  have := J.F.adj_grid h
  rw [squareLattice_adj_iff] at this ⊢
  simp only [Chart.down, Chart.x1, Chart.x2]
  omega

theorem _root_.AhlbergHoffman.Bigeo.Chart.up_injective : Function.Injective J.up := by
  intro u v h
  apply J.F.R.injective
  simp only [Chart.up, Chart.x1, Chart.x2, Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

theorem _root_.AhlbergHoffman.Bigeo.Chart.down_injective : Function.Injective J.down := by
  intro u v h
  apply J.F.R.injective
  simp only [Chart.down, Chart.x1, Chart.x2, Prod.mk.injEq] at h
  exact Prod.ext h.2 (by omega)

theorem _root_.AhlbergHoffman.Bigeo.Chart.arrivesLeft_iff_up (f g : ℕ → ℤ × ℤ) (N : ℤ) :
    J.ArrivesLeft f g N ↔ ArrLeftGen J.up f g N := Iff.rfl

theorem _root_.AhlbergHoffman.Bigeo.Chart.arrivesLeft_iff_down (f g : ℕ → ℤ × ℤ) (N : ℤ) :
    J.ArrivesLeft f g N ↔ ArrLeftGen J.down f g (-N) := by
  have : {w | (J.down w).1 = -N} = J.row N := by
    ext w; simp only [Chart.down, Chart.row, Set.mem_ofPred_eq]; omega
  simp only [ArrLeftGen, this, Chart.ArrivesLeft]
  rfl

theorem not_arrivesLeft_and {f g : ℕ → ℤ × ℤ} {N : ℤ} :
    ¬ (J.ArrivesLeft f g N ∧ J.ArrivesLeft g f N) := by
  rw [J.arrivesLeft_iff_up, J.arrivesLeft_iff_up]
  exact not_arrLeftGen_and

theorem exists_isFirstArrival_row_atTop {f : ℕ → ℤ × ℤ} (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hfu : Tendsto (fun n => J.x2 (f n)) atTop atTop) {N : ℤ} (hN : J.x2 (f 0) ≤ N) :
    ∃ i, IsFirstArrival f (J.row N) i :=
  exists_isFirstArrival_gen (φ := J.up) (fun _ _ h => J.adj_up h) hf hfu hN

theorem tendsto_down {f : ℕ → ℤ × ℤ} (hfu : Tendsto (fun n => J.x2 (f n)) atTop atBot) :
    Tendsto (fun n => (J.down (f n)).1) atTop atTop := by
  exact tendsto_neg_atBot_atTop.comp hfu

theorem exists_isFirstArrival_row_atBot {f : ℕ → ℤ × ℤ} (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hfu : Tendsto (fun n => J.x2 (f n)) atTop atBot) {N : ℤ} (hN : N ≤ J.x2 (f 0)) :
    ∃ i, IsFirstArrival f (J.row N) i := by
  have : {w | (J.down w).1 = -N} = J.row N := by
    ext w; simp only [Chart.down, Chart.row, Set.mem_ofPred_eq]; omega
  have h := exists_isFirstArrival_gen (φ := J.down) (fun _ _ h => J.adj_down h) hf
    (tendsto_down J hfu) (N := -N)
    (by simp only [Chart.down]; omega)
  rwa [this] at h

theorem arrivesLeft_or_arrivesLeft_atTop {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => J.x2 (f n)) atTop atTop) (hgu : Tendsto (fun n => J.x2 (g n)) atTop atTop)
    (hfg : DisjointTails f g) :
    (∀ᶠ N in atTop, J.ArrivesLeft f g N) ∨ ∀ᶠ N in atTop, J.ArrivesLeft g f N :=
  arrLeftGen_or_atTop (φ := J.up) (fun _ _ h => J.adj_up h) J.up_injective hf hg hfu hgu hfg

theorem arrivesLeft_or_arrivesLeft_atBot {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => J.x2 (f n)) atTop atBot) (hgu : Tendsto (fun n => J.x2 (g n)) atTop atBot)
    (hfg : DisjointTails f g) :
    (∀ᶠ N in atBot, J.ArrivesLeft f g N) ∨ ∀ᶠ N in atBot, J.ArrivesLeft g f N := by
  rcases arrLeftGen_or_atTop (φ := J.down) (fun _ _ h => J.adj_down h) J.down_injective hf hg
    (tendsto_down J hfu) (tendsto_down J hgu) hfg with h | h
  · refine Or.inl ?_
    have := tendsto_neg_atBot_atTop.eventually h
    filter_upwards [this] with N hN
    rw [J.arrivesLeft_iff_down]; exact hN
  · refine Or.inr ?_
    have := tendsto_neg_atBot_atTop.eventually h
    filter_upwards [this] with N hN
    rw [J.arrivesLeft_iff_down]; exact hN

theorem eventually_arrivesLeft_of_lastVisit_atTop {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => J.x2 (f n)) atTop atTop) (hgu : Tendsto (fun n => J.x2 (g n)) atTop atTop)
    {h : ℤ} {lf lg : ℕ} (hlf : J.x2 (f lf) = h) (hlg : J.x2 (g lg) = h)
    (hf' : ∀ n, lf < n → h < J.x2 (f n)) (hg' : ∀ n, lg < n → h < J.x2 (g n))
    (hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j) (hlt : J.x1 (f lf) < J.x1 (g lg)) :
    ∀ᶠ N in atTop, J.ArrivesLeft f g N :=
  eventually_arrLeftGen_of_lastVisit (φ := J.up) (fun _ _ h => J.adj_up h) J.up_injective hf hg hfu hgu
    hlf hlg hf' hg' hdisj hlt

theorem eventually_arrivesLeft_of_lastVisit_atBot {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfu : Tendsto (fun n => J.x2 (f n)) atTop atBot) (hgu : Tendsto (fun n => J.x2 (g n)) atTop atBot)
    {h : ℤ} {lf lg : ℕ} (hlf : J.x2 (f lf) = h) (hlg : J.x2 (g lg) = h)
    (hf' : ∀ n, lf < n → J.x2 (f n) < h) (hg' : ∀ n, lg < n → J.x2 (g n) < h)
    (hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j) (hlt : J.x1 (f lf) < J.x1 (g lg)) :
    ∀ᶠ N in atBot, J.ArrivesLeft f g N := by
  have := eventually_arrLeftGen_of_lastVisit (φ := J.down) (fun _ _ h => J.adj_down h)
    J.down_injective hf hg (tendsto_down J hfu) (tendsto_down J hgu) (h := -h) (lf := lf) (lg := lg)
    (by simp only [Chart.down]; omega) (by simp only [Chart.down]; omega)
    (fun n hn => by have := hf' n hn; simp only [Chart.down]; omega)
    (fun n hn => by have := hg' n hn; simp only [Chart.down]; omega) hdisj hlt
  filter_upwards [tendsto_neg_atBot_atTop.eventually this] with N hN
  rw [J.arrivesLeft_iff_down]; exact hN

end AhlbergHoffman.Bigeo.Part1
