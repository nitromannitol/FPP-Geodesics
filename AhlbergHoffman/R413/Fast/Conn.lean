/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Trial

/-!
# Connector tests

* `coord_of_infDist_le`: a lattice point within distance `ρ` of a segment has coordinates within
  `ρ + 1` (and transverse coordinate within `2(ρ + 1)`) of the segment's range;
* `OK.tube_mem_reg`: the tubes of the connector lemma between the end window of `v` and the start
  window of a forward neighbour stay in the site region of `v`;
* `OK.diam_win`: the two windows have diameter `O(d + S + s)`;
* `OK.slope_win`: by the one-sided expansion, `μ(q - p) ≤ f(q) - f(p) + 3 ε'' S` for such pairs;
* `OK.conn_of_lemma4`: small holes, the connector lemma and the expansion give the connector test.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar AhlbergHoffman.Convex

theorem toPlane_apply_zero (p : ℤ × ℤ) : toPlane p 0 = p.1 := by simp [toPlane]

theorem toPlane_apply_one (p : ℤ × ℤ) : toPlane p 1 = p.2 := by simp [toPlane]

/-- A lattice point near a segment has coordinates near the segment's range. -/
theorem coord_of_infDist_le {b : ℝ} (hb : |b| ≤ 1) {x p q : ℤ × ℤ} {ρ : ℝ}
    (h : Metric.infDist (toPlane x) (segment ℝ (toPlane p) (toPlane q)) ≤ ρ) :
    min (p.1 : ℝ) q.1 - (ρ + 1) ≤ x.1 ∧ (x.1 : ℝ) ≤ max (p.1 : ℝ) q.1 + (ρ + 1) ∧
      min (rc b p) (rc b q) - 2 * (ρ + 1) ≤ rc b x ∧
        rc b x ≤ max (rc b p) (rc b q) + 2 * (ρ + 1) := by
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff
    ⟨_, left_mem_segment ℝ (toPlane p) (toPlane q)⟩).1 (show _ < ρ + 1 by linarith)
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hy
  rw [dist_eq_norm] at hdist
  have h0 := abs_apply_le_norm (toPlane x - (c • toPlane p + d • toPlane q)) 0
  have h1 := abs_apply_le_norm (toPlane x - (c • toPlane p + d • toPlane q)) 1
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toPlane_apply_zero,
    toPlane_apply_one] at h0 h1
  have hd' : d = 1 - c := by linarith
  subst hd'
  have m1 : min (p.1 : ℝ) q.1 ≤ c * p.1 + (1 - c) * q.1 := by
    rcases le_total (p.1 : ℝ) q.1 with hpq | hpq
    · rw [min_eq_left hpq]; nlinarith
    · rw [min_eq_right hpq]; nlinarith
  have m2 : c * p.1 + (1 - c) * q.1 ≤ max (p.1 : ℝ) q.1 := by
    rcases le_total (p.1 : ℝ) q.1 with hpq | hpq
    · rw [max_eq_right hpq]; nlinarith
    · rw [max_eq_left hpq]; nlinarith
  have er : c * p.2 + (1 - c) * q.2 - b * (c * p.1 + (1 - c) * q.1) =
      c * rc b p + (1 - c) * rc b q := by simp only [rc]; ring
  have m3 : min (rc b p) (rc b q) ≤ c * rc b p + (1 - c) * rc b q := by
    rcases le_total (rc b p) (rc b q) with hpq | hpq
    · rw [min_eq_left hpq]; nlinarith
    · rw [min_eq_right hpq]; nlinarith
  have m4 : c * rc b p + (1 - c) * rc b q ≤ max (rc b p) (rc b q) := by
    rcases le_total (rc b p) (rc b q) with hpq | hpq
    · rw [max_eq_right hpq]; nlinarith
    · rw [max_eq_left hpq]; nlinarith
  have hx1 : |(x.1 : ℝ) - (c * p.1 + (1 - c) * q.1)| < ρ + 1 := lt_of_le_of_lt h0 hdist
  have hx2 : |(x.2 : ℝ) - (c * p.2 + (1 - c) * q.2)| < ρ + 1 := lt_of_le_of_lt h1 hdist
  have hr : |rc b x - (c * rc b p + (1 - c) * rc b q)| ≤ 2 * (ρ + 1) := by
    rw [← er]
    have e : rc b x - (c * p.2 + (1 - c) * q.2 - b * (c * p.1 + (1 - c) * q.1)) =
        ((x.2 : ℝ) - (c * p.2 + (1 - c) * q.2)) - b * ((x.1 : ℝ) - (c * p.1 + (1 - c) * q.1)) := by
      simp only [rc]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |b| * |(x.1 : ℝ) - (c * p.1 + (1 - c) * q.1)| ≤ ρ + 1 := by
      calc |b| * |(x.1 : ℝ) - (c * p.1 + (1 - c) * q.1)| ≤ 1 * (ρ + 1) := by
            gcongr
        _ = ρ + 1 := one_mul _
    linarith
  rw [abs_lt] at hx1
  rw [abs_le] at hr
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

namespace FP

variable {Θ : FP} {m₀ a ε : ℝ} {M : ℝ≥0} {RU : ℕ}

theorem cen_next {v v' : ℤ × ℤ} (hv' : v' = v + (1, 0) ∨ v' = v + (0, 1)) :
    Θ.X v' = Θ.X v + (Θ.n + Θ.d) ∧ ∃ k : ℝ, (k = 1 ∨ k = 2) ∧ Θ.cen v' = Θ.cen v + k * Θ.σ * Θ.S := by
  rcases hv' with rfl | rfl
  · exact ⟨(X_add v).1, 1, Or.inl rfl, by rw [(cen_add (Θ := Θ) v).1]; ring⟩
  · exact ⟨(X_add v).2, 2, Or.inr rfl, (cen_add (Θ := Θ) v).2⟩

/-- Lemma 4's tubes between consecutive windows stay in the site region. -/
theorem OK.tube_mem_reg (h : Θ.OK) {v v' p q x : ℤ × ℤ}
    (hv' : v' = v + (1, 0) ∨ v' = v + (0, 1)) (hp : p ∈ Θ.winE v) (hq : q ∈ Θ.winS v')
    (hx : Metric.infDist (toPlane x) (segment ℝ (toPlane p) (toPlane q)) ≤ Θ.s) :
    x ∈ Θ.reg v := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  obtain ⟨hX, k, hk, hc⟩ := cen_next (Θ := Θ) hv'
  obtain ⟨c1, c2, c3, c4⟩ := coord_of_infDist_le hb hx
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [hX] at hq1
  have a1 := abs_cast_le_of_abs_le hp1
  have a2 := abs_cast_le_of_abs_le hq1
  push_cast at a1 a2
  rw [abs_le] at a1 a2 hp2 hq2
  have hn0 : (0 : ℝ) ≤ Θ.n := by positivity
  have hd0 : (0 : ℝ) ≤ Θ.d := by positivity
  have hkS : |k * Θ.σ * Θ.S| ≤ 2 * Θ.S := by
    rw [abs_mul, abs_mul, h.abs_σ, abs_of_pos h.S_pos]
    rcases hk with rfl | rfl <;> norm_num
    linarith [h.S_pos]
  rw [abs_le] at hkS
  rw [hc] at hq2
  have hmin1 : min (p.1 : ℝ) q.1 ≥ Θ.X v + Θ.n - Θ.hw := le_min (by linarith) (by linarith)
  have hmax1 : max (p.1 : ℝ) q.1 ≤ Θ.X v + Θ.n + Θ.d + Θ.hw := max_le (by linarith) (by linarith)
  have hmin2 : min (rc Θ.b p) (rc Θ.b q) ≥ Θ.cen v - (2 * Θ.S + Θ.S / 4 + 2 * Θ.hw) :=
    le_min (by linarith) (by linarith)
  have hmax2 : max (rc Θ.b p) (rc Θ.b q) ≤ Θ.cen v + (2 * Θ.S + Θ.S / 4 + 2 * Θ.hw) :=
    max_le (by linarith) (by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-- The two windows of a connector have diameter at most `2d + 5S + 8s`. -/
theorem OK.diam_win (h : Θ.OK) {v v' p q : ℤ × ℤ} (hv' : v' = v + (1, 0) ∨ v' = v + (0, 1))
    (hp : p ∈ Θ.winE v ∪ Θ.winS v') (hq : q ∈ Θ.winE v ∪ Θ.winS v') :
    ‖toPlane q - toPlane p‖ ≤ 2 * Θ.d + 5 * Θ.S + 8 * Θ.s := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  obtain ⟨hX, k, hk, hc⟩ := cen_next (Θ := Θ) hv'
  have hkS : |k * Θ.σ * Θ.S| ≤ 2 * Θ.S := by
    rw [abs_mul, abs_mul, h.abs_σ, abs_of_pos h.S_pos]
    rcases hk with rfl | rfl <;> norm_num
    linarith [h.S_pos]
  rw [abs_le] at hkS
  -- both points lie in a box about the end window of `v`
  have box : ∀ y ∈ Θ.winE v ∪ Θ.winS v', Θ.X v + Θ.n - Θ.hw ≤ (y.1 : ℝ) ∧
      (y.1 : ℝ) ≤ Θ.X v + Θ.n + Θ.d + Θ.hw ∧ Θ.cen v - (2 * Θ.S + Θ.S / 4 + 2 * Θ.hw) ≤ rc Θ.b y ∧
        rc Θ.b y ≤ Θ.cen v + (2 * Θ.S + Θ.S / 4 + 2 * Θ.hw) := by
    rintro y (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
    · have a1 := abs_cast_le_of_abs_le hy1
      push_cast at a1
      rw [abs_le] at a1 hy2
      have hd0 : (0 : ℝ) ≤ Θ.d := by positivity
      refine ⟨by linarith, by linarith, by linarith [h.S_pos], by linarith [h.S_pos]⟩
    · rw [hX] at hy1
      rw [hc] at hy2
      have a1 := abs_cast_le_of_abs_le hy1
      push_cast at a1
      rw [abs_le] at a1 hy2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨p1, p2, p3, p4⟩ := box p hp
  obtain ⟨q1, q2, q3, q4⟩ := box q hq
  refine (norm_le_abs_add_abs _).trans ?_
  simp only [PiLp.sub_apply, toPlane_apply_zero, toPlane_apply_one]
  have e : (q.2 : ℝ) - p.2 = (rc Θ.b q - rc Θ.b p) + Θ.b * ((q.1 : ℝ) - p.1) := by
    simp only [rc]; ring
  rw [e]
  have t1 : |(q.1 : ℝ) - p.1| ≤ Θ.d + 2 * Θ.hw := by rw [abs_le]; constructor <;> linarith
  have t2 : |rc Θ.b q - rc Θ.b p| ≤ 2 * (2 * Θ.S + Θ.S / 4 + 2 * Θ.hw) := by
    rw [abs_le]; constructor <;> linarith
  have t3 : |Θ.b * ((q.1 : ℝ) - p.1)| ≤ Θ.d + 2 * Θ.hw := by
    rw [abs_mul]
    calc |Θ.b| * |(q.1 : ℝ) - p.1| ≤ 1 * (Θ.d + 2 * Θ.hw) := by gcongr
      _ = _ := one_mul _
  have t4 := abs_add_le (rc Θ.b q - rc Θ.b p) (Θ.b * ((q.1 : ℝ) - p.1))
  linarith

/-- **The expansion (4.2) on the connector windows.** -/
theorem OK.slope_win (h : Θ.OK) {μ : PlaneNorm} {t₀ ε'' : ℝ} (hε'' : 0 ≤ ε'')
    (hsl : ∀ Q : Plane, 0 < Q 0 → 0 < Θ.σ * (Q 1 - Θ.b * Q 0) →
      Θ.σ * (Q 1 - Θ.b * Q 0) ≤ t₀ * Q 0 →
        μ.1 Q - suppFun μ.1 Θ.b a Q ≤ ε'' * (Θ.σ * (Q 1 - Θ.b * Q 0)))
    (hd4 : 4 * (Θ.s : ℝ) ≤ Θ.d) (ht₀ : 6 * Θ.S ≤ t₀ * Θ.d)
    {v v' p q : ℤ × ℤ} (hv' : v' = v + (1, 0) ∨ v' = v + (0, 1)) (hp : p ∈ Θ.winE v)
    (hq : q ∈ Θ.winS v') :
    μ.1 (toPlane q - toPlane p) ≤
      linZ (μ.1 (dirVec Θ.b)) a Θ.b q - linZ (μ.1 (dirVec Θ.b)) a Θ.b p + ε'' * (3 * Θ.S) := by
  obtain ⟨hs, hhw, hd, hS, hA, hb⟩ := h.facts
  obtain ⟨hX, k, hk, hc⟩ := cen_next (Θ := Θ) hv'
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rw [hX] at hq1
  rw [hc] at hq2
  have a1 := abs_cast_le_of_abs_le hp1
  have a2 := abs_cast_le_of_abs_le hq1
  push_cast at a1 a2
  rw [abs_le] at a1 a2
  set Q := toPlane q - toPlane p with hQ
  have hQ0 : Q 0 = q.1 - p.1 := by simp [hQ, toPlane_apply_zero]
  have hQr : Q 1 - Θ.b * Q 0 = rc Θ.b q - rc Θ.b p := by
    simp only [hQ, PiLp.sub_apply, toPlane_apply_zero, toPlane_apply_one, rc]; ring
  have hσ2 : Θ.σ * Θ.σ = 1 := by rcases h.hσ with h' | h' <;> rw [h'] <;> norm_num
  have hσr : Θ.σ * (rc Θ.b q - rc Θ.b p) =
      Θ.σ * (rc Θ.b q - (Θ.cen v + k * Θ.σ * Θ.S)) + k * Θ.S - Θ.σ * (rc Θ.b p - Θ.cen v) := by
    have : Θ.σ * (k * Θ.σ * Θ.S) = k * Θ.S := by
      calc Θ.σ * (k * Θ.σ * Θ.S) = k * (Θ.σ * Θ.σ) * Θ.S := by ring
        _ = k * Θ.S := by rw [hσ2, mul_one]
    linear_combination this
  have b1 : |Θ.σ * (rc Θ.b q - (Θ.cen v + k * Θ.σ * Θ.S))| ≤ Θ.S / 4 + 2 * Θ.hw := by
    rw [abs_mul, h.abs_σ, one_mul]; exact hq2
  have b2 : |Θ.σ * (rc Θ.b p - Θ.cen v)| ≤ Θ.S / 4 + 2 * Θ.hw := by
    rw [abs_mul, h.abs_σ, one_mul]; exact hp2
  rw [abs_le] at b1 b2
  have hk12 : 1 ≤ k ∧ k ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hSp := h.S_pos
  have hkS1 : Θ.S ≤ k * Θ.S := by nlinarith
  have hkS2 : k * Θ.S ≤ 2 * Θ.S := by nlinarith
  have hpos : 0 < Θ.σ * (Q 1 - Θ.b * Q 0) := by rw [hQr, hσr]; linarith
  have hle3 : Θ.σ * (Q 1 - Θ.b * Q 0) ≤ 3 * Θ.S := by rw [hQr, hσr]; linarith
  have hQ0pos : (Θ.d : ℝ) / 2 ≤ Q 0 := by rw [hQ0]; linarith
  have ht₀pos : 0 < t₀ := by
    by_contra hneg; push Not at hneg
    have : t₀ * Θ.d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  have hslope : Θ.σ * (Q 1 - Θ.b * Q 0) ≤ t₀ * Q 0 := by
    have : t₀ * (Θ.d / 2) ≤ t₀ * Q 0 := mul_le_mul_of_nonneg_left hQ0pos ht₀pos.le
    linarith
  have hmain := hsl Q (by linarith) hpos hslope
  have hsupp : suppFun μ.1 Θ.b a Q =
      linZ (μ.1 (dirVec Θ.b)) a Θ.b q - linZ (μ.1 (dirVec Θ.b)) a Θ.b p := by
    rw [suppFun_apply, linZ_sub, hQr, hQ0]; push_cast; ring
  have : ε'' * (Θ.σ * (Q 1 - Θ.b * Q 0)) ≤ ε'' * (3 * Θ.S) :=
    mul_le_mul_of_nonneg_left hle3 hε''
  linarith

/-- **The connector test**: on small holes and the event of the connector lemma for the two windows, with the
one-sided expansion, the connector test holds. -/
theorem OK.conn_of_lemma4 (h : Θ.OK) {h₀ : ℕ} (hRU : 2 * h₀ < RU) {v v' : ℤ × ℤ}
    (hv' : v' = v + (1, 0) ∨ v' = v + (0, 1)) {ω : Config} {μ : PlaneNorm}
    (hsm : ∀ y ∈ Θ.reg v, SmallAt (badSet M ω) h₀ y)
    (hL4 : ∀ p ∈ Θ.winE v ∪ Θ.winS v', ∀ q ∈ Θ.winE v ∪ Θ.winS v',
      p ∈ usableSet (badSet M ω) → q ∈ usableSet (badSet M ω) →
        ω ∈ tubeEvent μ (ε / 8 * Θ.s) (1 * Θ.s) p q)
    (hslope : ∀ p ∈ Θ.winE v, ∀ q ∈ Θ.winS v',
      μ.1 (toPlane q - toPlane p) ≤ linZ m₀ a Θ.b q - linZ m₀ a Θ.b p + ε * Θ.s / 8) :
    ω ∈ Θ.conn m₀ a ε M RU v v' := by
  intro p q hp hq hUp hUq
  have hRU' : RU ≤ Θ.hw ∨ True := Or.inr trivial
  have hpreg : p ∈ Θ.reg v := by
    have := mem_supBall.2 (show |p.1 - p.1| ≤ (0 : ℕ) ∧ |p.2 - p.2| ≤ (0 : ℕ) by simp)
    exact h.supBall_winE (RU := 0) (Nat.zero_le _) hp this
  have hqreg : q ∈ Θ.reg v := by
    have := mem_supBall.2 (show |q.1 - q.1| ≤ (0 : ℕ) ∧ |q.2 - q.2| ≤ (0 : ℕ) by simp)
    exact h.supBall_winS_next (RU := 0) (Nat.zero_le _) hv' hq this
  have hpC := mem_usableSet_of_uTest (hsm p hpreg) hRU hUp
  have hqC := mem_usableSet_of_uTest (hsm q hqreg) hRU hUq
  obtain ⟨w, hw1, hw2⟩ := hL4 p (Or.inl hp) q (Or.inr hq) hpC hqC
  refine ⟨w, fun x hx => h.tube_mem_reg hv' hp hq (by simpa using hw2 x hx), ?_⟩
  have := hslope p hp q hq
  linarith

end FP

end AhlbergHoffman.R413
