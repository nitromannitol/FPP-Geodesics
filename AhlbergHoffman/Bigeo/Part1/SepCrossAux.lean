/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.Planar.ChartOrder

/-!
# Helpers for the separated ray crossing (`separated_crossing`)

Cone membership in chart coordinates, the separation arithmetic, and the last-visit orders of two paths
in the upper (resp. lower) case: if the two paths never meet, the separation condition forces the order of
their first arrivals on high (resp. low) rows.
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

theorem cone_coord_aux (z w : ℤ × ℤ) :
    ((J.x1 w - J.x1 z : ℤ) : ℝ) = ⟪J.F.e₁, toPlane w - toPlane z⟫ ∧
      ((J.x2 w - J.x2 z : ℤ) : ℝ) = ⟪J.F.e₂, toPlane w - toPlane z⟫ := by
  constructor
  · rw [inner_sub_right, ← J.F.fst_eq, ← J.F.fst_eq]; simp [Chart.x1]
  · rw [inner_sub_right, ← J.F.snd_eq, ← J.F.snd_eq]; simp [Chart.x2]

theorem cone_upper_coord {z w : ℤ × ℤ} {H : ℝ} (hw : toPlane w ∈ upperCone J z H) :
    J.s * |((J.x1 w - J.x1 z : ℤ) : ℝ)| - H ≤ ((J.x2 w - J.x2 z : ℤ) : ℝ) := by
  obtain ⟨h1, h2⟩ := cone_coord_aux J z w
  rw [h1, h2]; exact hw

theorem cone_lower_coord {z w : ℤ × ℤ} {H : ℝ} (hw : toPlane w ∈ lowerCone J z H) :
    J.s * |((J.x1 w - J.x1 z : ℤ) : ℝ)| - H ≤ ((J.x2 z - J.x2 w : ℤ) : ℝ) := by
  obtain ⟨h1, h2⟩ := cone_coord_aux J z w
  have : ((J.x2 z - J.x2 w : ℤ) : ℝ) = -((J.x2 w - J.x2 z : ℤ) : ℝ) := by push_cast; ring
  rw [this, h1, h2]; exact hw

theorem sep_arith {s X1 Y1 X1' Y1' Hx Hy dx dy A : ℝ} (hs : 0 < s)
    (cx : s * |X1' - X1| ≤ dx + Hx) (cy : s * |Y1' - Y1| ≤ dy + Hy) (hd : dx + dy = A)
    (sep : Hx + Hy + A < s * (Y1 - X1)) : X1' < Y1' := by
  by_contra hcon
  rw [not_lt] at hcon
  have b1 : X1' - X1 ≤ |X1' - X1| := le_abs_self _
  have b2 : -(Y1' - Y1) ≤ |Y1' - Y1| := neg_le_abs _
  have c1 : s * (X1' - X1) ≤ s * |X1' - X1| := mul_le_mul_of_nonneg_left b1 hs.le
  have c2 : s * (-(Y1' - Y1)) ≤ s * |Y1' - Y1| := mul_le_mul_of_nonneg_left b2 hs.le
  have c3 : s * (Y1' - X1') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)
  nlinarith

theorem lastVisit_up {p : ℕ → ℤ × ℤ} (hp : ∀ n, grid.Adj (p n) (p (n + 1)))
    (hpu : Tendsto (fun n => J.x2 (p n)) atTop atTop) {N : ℤ} (hN : J.x2 (p 0) ≤ N) :
    ∃ lv, J.x2 (p lv) = N ∧ ∀ n, lv < n → N < J.x2 (p n) := by
  obtain ⟨lv, -, h1, h2⟩ := AhlbergHoffman.Planar.exists_lastVisit
    (f := fun n => J.up (p n)) (fun n => J.adj_up (hp n)) hpu (N := N) (i := 0) hN
  exact ⟨lv, h1, h2⟩

theorem lastVisit_down {p : ℕ → ℤ × ℤ} (hp : ∀ n, grid.Adj (p n) (p (n + 1)))
    (hpu : Tendsto (fun n => J.x2 (p n)) atTop atBot) {N : ℤ} (hN : N ≤ J.x2 (p 0)) :
    ∃ lv, J.x2 (p lv) = N ∧ ∀ n, lv < n → J.x2 (p n) < N := by
  obtain ⟨lv, -, h1, h2⟩ := AhlbergHoffman.Planar.exists_lastVisit
    (f := fun n => J.down (p n)) (fun n => J.adj_down (hp n)) (tendsto_down J hpu) (N := -N) (i := 0)
    (by simp only [Chart.down]; omega)
  refine ⟨lv, by simp only [Chart.down] at h1; omega, fun n hn => ?_⟩
  have := h2 n hn
  simp only [Chart.down] at this; omega

theorem arrivesLeft_of_sep_upper {x y : ℤ × ℤ} {Hx Hy : ℝ}
    {p q : ℕ → ℤ × ℤ} (hp : ∀ n, grid.Adj (p n) (p (n + 1))) (hq : ∀ n, grid.Adj (q n) (q (n + 1)))
    (hpu : Tendsto (fun n => J.x2 (p n)) atTop atTop) (hqu : Tendsto (fun n => J.x2 (q n)) atTop atTop)
    (p0 : p 0 = x) (q0 : q 0 = y)
    (hpc : ∀ n, toPlane (p n) ∈ upperCone J x Hx) (hqc : ∀ n, toPlane (q n) ∈ upperCone J y Hy)
    (sep : Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x))
    (hne : ∀ i j, p i ≠ q j) : ∀ᶠ N in atTop, J.ArrivesLeft p q N := by
  set h : ℤ := max (J.x2 x) (J.x2 y) with hh
  obtain ⟨lp, hlp, hlp'⟩ := lastVisit_up J hp hpu (N := h) (by rw [p0]; exact le_max_left _ _)
  obtain ⟨lq, hlq, hlq'⟩ := lastVisit_up J hq hqu (N := h) (by rw [q0]; exact le_max_right _ _)
  have cx := cone_upper_coord J (hpc lp)
  have cy := cone_upper_coord J (hqc lq)
  rw [hlp] at cx; rw [hlq] at cy
  have hA : ((h - J.x2 x : ℤ) : ℝ) + ((h - J.x2 y : ℤ) : ℝ) = |((J.x2 x : ℤ) : ℝ) - J.x2 y| := by
    rw [hh]; rcases le_total (J.x2 x) (J.x2 y) with c | c
    · rw [max_eq_right c, abs_sub_comm, abs_of_nonneg (by exact_mod_cast sub_nonneg.2 c)]; push_cast; ring
    · rw [max_eq_left c, abs_of_nonneg (by exact_mod_cast sub_nonneg.2 c)]; push_cast; ring
  push_cast at cx cy hA
  have hlt := sep_arith J.s_pos (dx := ((h : ℤ) : ℝ) - J.x2 x) (dy := ((h : ℤ) : ℝ) - J.x2 y)
    (by linarith [cx]) (by linarith [cy]) hA sep
  have hlt' : J.x1 (p lp) < J.x1 (q lq) := by
    have : ((J.x1 (p lp) : ℤ) : ℝ) < ((J.x1 (q lq) : ℤ) : ℝ) := by
      linarith
    exact_mod_cast this
  exact eventually_arrivesLeft_of_lastVisit_atTop J hp hq hpu hqu hlp hlq hlp' hlq'
    (fun i j _ _ => hne i j) hlt'

theorem arrivesLeft_of_sep_lower {x y : ℤ × ℤ} {Hx Hy : ℝ}
    {p q : ℕ → ℤ × ℤ} (hp : ∀ n, grid.Adj (p n) (p (n + 1))) (hq : ∀ n, grid.Adj (q n) (q (n + 1)))
    (hpu : Tendsto (fun n => J.x2 (p n)) atTop atBot) (hqu : Tendsto (fun n => J.x2 (q n)) atTop atBot)
    (p0 : p 0 = x) (q0 : q 0 = y)
    (hpc : ∀ n, toPlane (p n) ∈ lowerCone J x Hx) (hqc : ∀ n, toPlane (q n) ∈ lowerCone J y Hy)
    (sep : Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x))
    (hne : ∀ i j, p i ≠ q j) : ∀ᶠ N in atBot, J.ArrivesLeft p q N := by
  set h : ℤ := min (J.x2 x) (J.x2 y) with hh
  obtain ⟨lp, hlp, hlp'⟩ := lastVisit_down J hp hpu (N := h) (by rw [p0]; exact min_le_left _ _)
  obtain ⟨lq, hlq, hlq'⟩ := lastVisit_down J hq hqu (N := h) (by rw [q0]; exact min_le_right _ _)
  have cx := cone_lower_coord J (hpc lp)
  have cy := cone_lower_coord J (hqc lq)
  rw [hlp] at cx; rw [hlq] at cy
  have hA : ((J.x2 x - h : ℤ) : ℝ) + ((J.x2 y - h : ℤ) : ℝ) = |((J.x2 x : ℤ) : ℝ) - J.x2 y| := by
    rw [hh]; rcases le_total (J.x2 x) (J.x2 y) with c | c
    · rw [min_eq_left c, abs_sub_comm, abs_of_nonneg (by exact_mod_cast sub_nonneg.2 c)]; push_cast; ring
    · rw [min_eq_right c, abs_of_nonneg (by exact_mod_cast sub_nonneg.2 c)]; push_cast; ring
  push_cast at cx cy hA
  have hlt := sep_arith J.s_pos (dx := ((J.x2 x : ℤ) : ℝ) - h) (dy := ((J.x2 y : ℤ) : ℝ) - h)
    (by linarith [cx]) (by linarith [cy]) hA sep
  have hlt' : J.x1 (p lp) < J.x1 (q lq) := by
    have : ((J.x1 (p lp) : ℤ) : ℝ) < ((J.x1 (q lq) : ℤ) : ℝ) := by
      linarith
    exact_mod_cast this
  exact eventually_arrivesLeft_of_lastVisit_atBot J hp hq hpu hqu hlp hlq hlp' hlq'
    (fun i j _ _ => hne i j) hlt'

end AhlbergHoffman.Bigeo.Part1
