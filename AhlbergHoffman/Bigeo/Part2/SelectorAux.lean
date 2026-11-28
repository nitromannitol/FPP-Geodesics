/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Planar.TreeSides

/-!
# Selector helpers 1: chart betweenness of rays (topic `Selector`, P2-13)

`ChartBtw J a g b`: the circular order `TreeSBtw` of the rays in the coordinates `(w₂, w₁)` of the chart
(height first), so that `TreeSBtw` is read through `Planar.EventuallyBelow` on the vertical lines `w₂ = N`.
(C1) arrival order on the rows gives betweenness; (C2) the cyclic exclusions.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The chart coordinates with the height first: `z ↦ (w₂, w₁)`. -/
def chartT (J : Chart μ D₀) (z : ℤ × ℤ) : ℤ × ℤ := (J.x2 z, J.x1 z)

theorem chartT_injective (J : Chart μ D₀) : Function.Injective (chartT J) := by
  intro a b h
  simp only [chartT, Prod.mk.injEq] at h
  apply J.F.R.injective
  exact Prod.ext h.2 h.1

theorem chartT_adj (J : Chart μ D₀) {x y : ℤ × ℤ} (h : Planar.squareLattice.Adj x y) :
    Planar.squareLattice.Adj (chartT J x) (chartT J y) := by
  have := (J.F.adj_iff x y).2 h
  rw [Planar.squareLattice_adj] at this ⊢
  simp only [chartT, Chart.x1, Chart.x2]
  rw [add_comm]; exact this

theorem chartT_isRay (J : Chart μ D₀) {g : ℕ → ℤ × ℤ} (hg : Planar.IsRay Planar.squareLattice g) :
    Planar.IsRay Planar.squareLattice (chartT J ∘ g) :=
  ⟨fun n => chartT_adj J (hg.adj n), (chartT_injective J).comp hg.injective⟩

theorem chartT_treeLike (J : Chart μ D₀) {g h : ℕ → ℤ × ℤ} (t : Planar.TreeLike g h) :
    Planar.TreeLike (chartT J ∘ g) (chartT J ∘ h) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := t i j ((chartT_injective J) hij)
  exact ⟨h1, fun k hk => by simp [h2 k hk]⟩

/-- **Chart betweenness**: `g` is strictly between `a` and `b` in the circular order of the rays seen in the
coordinates `(w₂, w₁)`. -/
def ChartBtw (J : Chart μ D₀) (a g b : ℕ → ℤ × ℤ) : Prop :=
  Planar.TreeSBtw (chartT J ∘ a) (chartT J ∘ g) (chartT J ∘ b)

theorem sInf_eq_of_isFirstArrival (J : Chart μ D₀) {p : ℕ → ℤ × ℤ} {N : ℤ} {i : ℕ}
    (h : IsFirstArrival p (J.row N) i) : sInf {n | J.x2 (p n) = N} = i := by
  apply le_antisymm
  · exact Nat.sInf_le h.1
  · apply le_csInf ⟨i, h.1⟩
    intro n hn
    by_contra hlt
    exact h.2 n (not_le.1 hlt) hn

theorem eventuallyBelow_of_arrivesLeft (J : Chart μ D₀) {p q : ℕ → ℤ × ℤ}
    (h : ∀ᶠ N in atTop, J.ArrivesLeft p q N) :
    Planar.EventuallyBelow (chartT J ∘ p) (chartT J ∘ q) := by
  filter_upwards [h] with N hN
  obtain ⟨i, j, hi, hj, hlt⟩ := hN
  simp only [Planar.firstHit, Function.comp_apply, chartT]
  have e1 : sInf {n | (J.x2 (p n), J.x1 (p n)).1 = N} = i := sInf_eq_of_isFirstArrival J hi
  have e2 : sInf {n | (J.x2 (q n), J.x1 (q n)).1 = N} = j := sInf_eq_of_isFirstArrival J hj
  rw [e1, e2]
  exact hlt

/-- **(C1)** Arrival order on the rows gives chart betweenness. -/
theorem chartBtw_of_arrivesLeft (J : Chart μ D₀) {a g b : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hg : Planar.IsRay Planar.squareLattice g)
    (hb : Planar.IsRay Planar.squareLattice b) (hg0 : g 0 = a 0) (hb0 : b 0 = a 0)
    (tag : Planar.TreeLike a g) (tgb : Planar.TreeLike g b) (tab : Planar.TreeLike a b)
    (nag : a ≠ g) (ngb : g ≠ b) (nab : a ≠ b)
    (sa : Tendsto (fun n => J.x2 (a n)) atTop atTop) (sg : Tendsto (fun n => J.x2 (g n)) atTop atTop)
    (sb : Tendsto (fun n => J.x2 (b n)) atTop atTop)
    (hag : ∀ᶠ N in atTop, J.ArrivesLeft a g N) (hgb : ∀ᶠ N in atTop, J.ArrivesLeft g b N) :
    ChartBtw J a g b := by
  have inj := chartT_injective J
  have hne : ∀ {x y : ℕ → ℤ × ℤ}, x ≠ y → chartT J ∘ x ≠ chartT J ∘ y := by
    intro x y hxy h
    apply hxy
    funext n
    exact inj (congrFun h n)
  have := (Planar.treeSBtw_iff_eventuallyBelow (chartT_isRay J ha) (chartT_isRay J hg)
    (chartT_isRay J hb) (by simp [hg0]) (by simp [hb0]) (chartT_treeLike J tag)
    (chartT_treeLike J tgb) (chartT_treeLike J tab) (hne nag) (hne ngb) (hne nab) sa sg sb).2
    (Or.inl ⟨eventuallyBelow_of_arrivesLeft J hag, eventuallyBelow_of_arrivesLeft J hgb⟩)
  exact this

/-- **(C2)** Cyclic exclusions. -/
theorem ChartBtw.not_swap {J : Chart μ D₀} {a g b : ℕ → ℤ × ℤ} (h : ChartBtw J a g b) :
    ¬ ChartBtw J a b g := by
  unfold ChartBtw at *
  rw [Planar.treeSBtw_iff_cyc] at h ⊢
  unfold Planar.Cyc at h ⊢
  rintro hh
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hh with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> order

theorem ChartBtw.not_rotate {J : Chart μ D₀} {a g b : ℕ → ℤ × ℤ} (h : ChartBtw J a g b) :
    ¬ ChartBtw J g a b := by
  unfold ChartBtw at *
  rw [Planar.treeSBtw_iff_cyc] at h ⊢
  unfold Planar.Cyc at h ⊢
  rintro hh
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hh with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> order

end AhlbergHoffman.Bigeo.Part2
