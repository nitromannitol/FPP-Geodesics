/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The complement of a translated cone is connected: lattice helpers

Connection of two sites by a nearest-neighbour walk inside a set (`coneComplConn_Conn`), with
reflexivity, symmetry, transitivity and monotonicity. Every open lattice half-plane
`{w | a * w.1 + b * w.2 < c}` is connected in this sense (`coneComplConn_halfplane`), and the
complement of a set with at most one site is connected (`coneComplConn_subsingleton`).
-/

public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.Planar

/-- Two sites are joined by a nearest-neighbour walk all of whose vertices lie in `T`. -/
@[expose] def coneComplConn_Conn (T : Set (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop :=
  ∃ w : squareLattice.Walk u v, ∀ x ∈ w.support, x ∈ T

theorem coneComplConn_refl {T : Set (ℤ × ℤ)} {u : ℤ × ℤ} (hu : u ∈ T) :
    coneComplConn_Conn T u u :=
  ⟨SimpleGraph.Walk.nil, fun x hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact hu⟩

theorem coneComplConn_symm {T : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : coneComplConn_Conn T u v) :
    coneComplConn_Conn T v u := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.reverse, fun x hx => hw x ?_⟩
  simpa [SimpleGraph.Walk.support_reverse] using hx

theorem coneComplConn_trans {T : Set (ℤ × ℤ)} {u v w : ℤ × ℤ} (h1 : coneComplConn_Conn T u v)
    (h2 : coneComplConn_Conn T v w) : coneComplConn_Conn T u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, fun x hx =>
    ((SimpleGraph.Walk.mem_support_append_iff p q).1 hx).elim (hp x) (hq x)⟩

theorem coneComplConn_mono {T T' : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (h : coneComplConn_Conn T u v)
    (hT : T ⊆ T') : coneComplConn_Conn T' u v := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, fun x hx => hT (hw x hx)⟩

/-- A horizontal segment whose sites between the endpoints lie in `T`. -/
theorem coneComplConn_hseg {T : Set (ℤ × ℤ)} (y x₁ x₂ : ℤ)
    (h : ∀ x : ℤ, (x₁ ≤ x ∧ x ≤ x₂ ∨ x₂ ≤ x ∧ x ≤ x₁) → (x, y) ∈ T) :
    coneComplConn_Conn T (x₁, y) (x₂, y) :=
  ⟨hWalk y x₁ x₂, fun v hv => by
    obtain ⟨h1, h2⟩ := mem_support_hWalk hv
    have : v = (v.1, y) := Prod.ext rfl h1
    rw [this]
    exact h _ h2⟩

/-- A vertical segment whose sites between the endpoints lie in `T`. -/
theorem coneComplConn_vseg {T : Set (ℤ × ℤ)} (x y₁ y₂ : ℤ)
    (h : ∀ y : ℤ, (y₁ ≤ y ∧ y ≤ y₂ ∨ y₂ ≤ y ∧ y ≤ y₁) → (x, y) ∈ T) :
    coneComplConn_Conn T (x, y₁) (x, y₂) :=
  ⟨vWalk x y₁ y₂, fun v hv => by
    obtain ⟨h1, h2⟩ := mem_support_vWalk hv
    have : v = (x, v.2) := Prod.ext h1 rfl
    rw [this]
    exact h _ h2⟩

/-- A strict affine inequality persists on the points between two points where it holds. -/
theorem coneComplConn_convex (a k c : ℝ) {x₁ x x₂ : ℝ}
    (h : x₁ ≤ x ∧ x ≤ x₂ ∨ x₂ ≤ x ∧ x ≤ x₁) (h1 : a * x₁ + k < c) (h2 : a * x₂ + k < c) :
    a * x + k < c := by
  rcases le_total 0 a with ha | ha <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.2 h4)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 h4)]
  · nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 h3)]
  · nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 h3)]

theorem coneComplConn_hseg_hp (a b c : ℝ) (y x₁ x₂ : ℤ) (h1 : a * x₁ + b * y < c)
    (h2 : a * x₂ + b * y < c) :
    coneComplConn_Conn {w : ℤ × ℤ | a * w.1 + b * w.2 < c} (x₁, y) (x₂, y) := by
  refine coneComplConn_hseg y x₁ x₂ fun x hx => ?_
  have hx' : ((x₁ : ℝ) ≤ x ∧ (x : ℝ) ≤ x₂) ∨ ((x₂ : ℝ) ≤ x ∧ (x : ℝ) ≤ x₁) := by
    rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    · exact Or.inr ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  exact coneComplConn_convex a (b * y) c hx' h1 h2

theorem coneComplConn_vseg_hp (a b c : ℝ) (x y₁ y₂ : ℤ) (h1 : a * x + b * y₁ < c)
    (h2 : a * x + b * y₂ < c) :
    coneComplConn_Conn {w : ℤ × ℤ | a * w.1 + b * w.2 < c} (x, y₁) (x, y₂) := by
  refine coneComplConn_vseg x y₁ y₂ fun y hy => ?_
  have hy' : ((y₁ : ℝ) ≤ y ∧ (y : ℝ) ≤ y₂) ∨ ((y₂ : ℝ) ≤ y ∧ (y : ℝ) ≤ y₁) := by
    rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    · exact Or.inr ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  have := coneComplConn_convex b (a * x) c hy' (by linarith) (by linarith)
  show a * (x : ℝ) + b * (y : ℝ) < c
  linarith

/-- **Lattice half-planes are connected.** Two sites of an open half-plane
`{a * w.1 + b * w.2 < c}` are joined by a nearest-neighbour walk inside it. -/
theorem coneComplConn_halfplane (a b c : ℝ) {u u' : ℤ × ℤ} (hu : a * u.1 + b * u.2 < c)
    (hu' : a * u'.1 + b * u'.2 < c) :
    coneComplConn_Conn {w : ℤ × ℤ | a * w.1 + b * w.2 < c} u u' := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := u'
  simp only at hu hu'
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℤ, a * s1 = -|a| := by
    rcases le_total 0 a with h | h
    · exact ⟨-1, by simp [abs_of_nonneg h]⟩
    · exact ⟨1, by simp [abs_of_nonpos h]⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℤ, b * s2 = -|b| := by
    rcases le_total 0 b with h | h
    · exact ⟨-1, by simp [abs_of_nonneg h]⟩
    · exact ⟨1, by simp [abs_of_nonpos h]⟩
  set N : ℤ := |x - x'| + |y - y'| with hN
  have hN0 : (0 : ℝ) ≤ N := by
    have : (0 : ℤ) ≤ N := by positivity
    exact_mod_cast this
  have hxN : |((x' : ℝ)) - x| ≤ N := by
    have h1 : |x' - x| ≤ N := by
      rw [abs_sub_comm]
      exact le_add_of_nonneg_right (abs_nonneg _)
    have h2 : ((|x' - x| : ℤ) : ℝ) ≤ N := by exact_mod_cast h1
    simpa using h2
  have hax : a * ((x' : ℝ) - x) ≤ |a| * N :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hxN (abs_nonneg a))
  have hA : a * ((N : ℝ) * s1) = -(N * |a|) := by
    rw [show a * ((N : ℝ) * s1) = N * (a * s1) by ring, hs1]; ring
  have hB : b * ((N : ℝ) * s2) = -(N * |b|) := by
    rw [show b * ((N : ℝ) * s2) = N * (b * s2) by ring, hs2]; ring
  have hNa : 0 ≤ (N : ℝ) * |a| := mul_nonneg hN0 (abs_nonneg a)
  have hNb : 0 ≤ (N : ℝ) * |b| := mul_nonneg hN0 (abs_nonneg b)
  have c1 : a * ((x + N * s1 : ℤ) : ℝ) + b * (y : ℝ) < c := by push_cast; linarith
  have c2 : a * ((x + N * s1 : ℤ) : ℝ) + b * ((y + N * s2 : ℤ) : ℝ) < c := by
    push_cast; linarith
  have c3 : a * ((x' + N * s1 : ℤ) : ℝ) + b * ((y + N * s2 : ℤ) : ℝ) < c := by
    push_cast; linarith
  have c4 : a * ((x' + N * s1 : ℤ) : ℝ) + b * ((y' + N * s2 : ℤ) : ℝ) < c := by
    push_cast; linarith
  have c5 : a * ((x' + N * s1 : ℤ) : ℝ) + b * (y' : ℝ) < c := by push_cast; linarith
  exact coneComplConn_trans (coneComplConn_hseg_hp a b c y x (x + N * s1) hu c1)
    (coneComplConn_trans (coneComplConn_vseg_hp a b c (x + N * s1) y (y + N * s2) c1 c2)
      (coneComplConn_trans
        (coneComplConn_hseg_hp a b c (y + N * s2) (x + N * s1) (x' + N * s1) c2 c3)
        (coneComplConn_trans
          (coneComplConn_vseg_hp a b c (x' + N * s1) (y + N * s2) (y' + N * s2) c3 c4)
          (coneComplConn_trans
            (coneComplConn_vseg_hp a b c (x' + N * s1) (y' + N * s2) y' c4 c5)
            (coneComplConn_hseg_hp a b c y' (x' + N * s1) x' c5 hu')))))

/-- A vertical segment in a column different from that of `m` avoids `m`. -/
theorem coneComplConn_vseg_ne (m : ℤ × ℤ) (x y₁ y₂ : ℤ) (h : x ≠ m.1) :
    coneComplConn_Conn {w : ℤ × ℤ | w ≠ m} (x, y₁) (x, y₂) :=
  coneComplConn_vseg x y₁ y₂ fun _ _ hxy => h (congrArg Prod.fst hxy)

/-- Every site other than `m` is joined to `m + (1, 1)` avoiding `m`. -/
theorem coneComplConn_point (m : ℤ × ℤ) {u : ℤ × ℤ} (hu : u ≠ m) :
    coneComplConn_Conn {w : ℤ × ℤ | w ≠ m} u (m.1 + 1, m.2 + 1) := by
  obtain ⟨m1, m2⟩ := m
  obtain ⟨x, y⟩ := u
  set T : Set (ℤ × ℤ) := {w | w ≠ (m1, m2)} with hT
  set Hup : Set (ℤ × ℤ) := {w | (0 : ℝ) * w.1 + (-1) * w.2 < -(m2 : ℝ)} with hHup
  set Hdown : Set (ℤ × ℤ) := {w | (0 : ℝ) * w.1 + 1 * w.2 < (m2 : ℝ)} with hHdown
  have hupT : Hup ⊆ T := by
    intro w hw hwm
    have : (0 : ℝ) * (m1 : ℝ) + (-1) * (m2 : ℝ) < -(m2 : ℝ) := by
      rw [hwm] at hw; exact hw
    linarith
  have hdownT : Hdown ⊆ T := by
    intro w hw hwm
    have : (0 : ℝ) * (m1 : ℝ) + 1 * (m2 : ℝ) < (m2 : ℝ) := by
      rw [hwm] at hw; exact hw
    linarith
  have hb : ((m1 + 1, m2 + 1) : ℤ × ℤ) ∈ Hup := by
    show (0 : ℝ) * ((m1 + 1 : ℤ) : ℝ) + (-1) * ((m2 + 1 : ℤ) : ℝ) < -(m2 : ℝ)
    push_cast; linarith
  by_cases hx : x = m1
  · have hy : y ≠ m2 := fun h => hu (by rw [hx, h])
    rcases lt_or_gt_of_ne hy with hy | hy
    · have huD : ((x, y) : ℤ × ℤ) ∈ Hdown := by
        show (0 : ℝ) * (x : ℝ) + 1 * (y : ℝ) < (m2 : ℝ)
        have : (y : ℝ) < m2 := by exact_mod_cast hy
        linarith
      have hqD : ((m1 + 1, m2 - 1) : ℤ × ℤ) ∈ Hdown := by
        show (0 : ℝ) * ((m1 + 1 : ℤ) : ℝ) + 1 * ((m2 - 1 : ℤ) : ℝ) < (m2 : ℝ)
        push_cast; linarith
      have h1 := coneComplConn_halfplane (0 : ℝ) 1 (m2 : ℝ) (u := (x, y))
        (u' := (m1 + 1, m2 - 1)) huD hqD
      have h2 := coneComplConn_vseg_ne (m1, m2) (m1 + 1) (m2 - 1) (m2 + 1) (by simp)
      exact coneComplConn_trans (coneComplConn_mono h1 hdownT) h2
    · have huU : ((x, y) : ℤ × ℤ) ∈ Hup := by
        show (0 : ℝ) * (x : ℝ) + (-1) * (y : ℝ) < -(m2 : ℝ)
        have : (m2 : ℝ) < y := by exact_mod_cast hy
        linarith
      exact coneComplConn_mono (coneComplConn_halfplane (0 : ℝ) (-1) (-(m2 : ℝ))
        (u := (x, y)) (u' := (m1 + 1, m2 + 1)) huU hb) hupT
  · have h1 := coneComplConn_vseg_ne (m1, m2) x y (m2 + 1) hx
    have hcU : ((x, m2 + 1) : ℤ × ℤ) ∈ Hup := by
      show (0 : ℝ) * (x : ℝ) + (-1) * ((m2 + 1 : ℤ) : ℝ) < -(m2 : ℝ)
      push_cast; linarith
    have h2 := coneComplConn_mono (coneComplConn_halfplane (0 : ℝ) (-1) (-(m2 : ℝ))
      (u := (x, m2 + 1)) (u' := (m1 + 1, m2 + 1)) hcU hb) hupT
    exact coneComplConn_trans h1 h2

/-- **The complement of a set with at most one site is connected.** -/
theorem coneComplConn_subsingleton {B : Set (ℤ × ℤ)} (hB : B.Subsingleton) {u u' : ℤ × ℤ}
    (hu : u ∉ B) (hu' : u' ∉ B) : coneComplConn_Conn Bᶜ u u' := by
  by_cases hne : B.Nonempty
  · obtain ⟨m, hm⟩ := hne
    have hsub : {w : ℤ × ℤ | w ≠ m} ⊆ Bᶜ := fun w hw hwB => hw (hB hwB hm)
    have hu1 : u ≠ m := fun h => hu (h ▸ hm)
    have hu1' : u' ≠ m := fun h => hu' (h ▸ hm)
    exact coneComplConn_mono (coneComplConn_trans (coneComplConn_point m hu1)
      (coneComplConn_symm (coneComplConn_point m hu1'))) hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨w⟩ := squareLattice_connected.preconnected u u'
    exact ⟨w, fun x _ => by simp⟩

end AhlbergHoffman.A2.Faces
