/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Separation.Cone
public import AhlbergHoffman.A2.PartB.Planar.LineOpposite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Far-field winding numbers of a line with opposite ends

For a line with velocity `(a, b)`, `a ≠ 0`, the winding number takes one value `wL` at the
squares far on the left of the velocity (`psi` large) and another value `wR ≠ wL` at the squares
far on its right.
-/

@[expose] public section

open Filter AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.CornerFlux.Separation

open AhlbergHoffman.A2.PartB.CornerFlux

variable {ℓ : ℤ → Vertex} {a b : ℝ}

theorem psi_neg (z : Vertex) : psi (-a) (-b) z = - psi a b z := by unfold psi; ring

/-- Far on the left, every visit of the column of `z` lies strictly on the lower side of `z`
with respect to the sign of `a`. -/
theorem Asym.visit_left (hcone : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℤ,
      |psi a b (ℓ n)| ≤ δ * nrm (ℓ n) + C) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : Vertex, ε * nrm z + R ≤ psi a b z →
      ∀ n, (ℓ n).1 = z.1 → a * ((ℓ n).2 : ℝ) < a * z.2 := by
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨C, hC⟩ := hcone (min ε (|a| / 2)) (lt_min hε (by positivity))
  refine ⟨C + 1, fun z hz n hn => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  set δ := min ε (|a| / 2) with hδ
  have hδε : δ ≤ ε := min_le_left _ _
  have hδa : δ ≤ |a| / 2 := min_le_right _ _
  have hδ0 : 0 < δ := lt_min hε (by positivity)
  have h1 := (abs_le.1 (hC n)).2
  set t : ℝ := ((ℓ n).2 : ℝ) with ht
  have hfst : (((ℓ n).1 : ℤ) : ℝ) = (z.1 : ℝ) := by rw [hn]
  have hn1 : nrm (ℓ n) = |(z.1 : ℝ)| + |t| := by unfold nrm; rw [hfst]
  have hpsin : psi a b (ℓ n) = a * t - b * z.1 := by unfold psi; rw [hfst]
  rw [hn1, hpsin] at h1
  unfold nrm psi at hz
  set D : ℝ := a * (t - ((z.2 : ℤ) : ℝ)) with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hDabs : |a| * |t - ((z.2 : ℤ) : ℝ)| = D := by
    rw [← abs_mul, abs_of_nonneg hD0]
  have h3 : |t| - |((z.2 : ℤ) : ℝ)| ≤ |t - ((z.2 : ℤ) : ℝ)| := abs_sub_abs_le_abs_sub _ _
  have h4 : δ * |t - ((z.2 : ℤ) : ℝ)| ≤ D / 2 := by
    calc δ * |t - ((z.2 : ℤ) : ℝ)| ≤ |a| / 2 * |t - ((z.2 : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_right hδa (abs_nonneg _)
      _ = D / 2 := by rw [← hDabs]; ring
  have h5 : δ * |(z.1 : ℝ)| ≤ ε * |(z.1 : ℝ)| := mul_le_mul_of_nonneg_right hδε (abs_nonneg _)
  have h6 : δ * |((z.2 : ℤ) : ℝ)| ≤ ε * |((z.2 : ℤ) : ℝ)| :=
    mul_le_mul_of_nonneg_right hδε (abs_nonneg _)
  have h7 : δ * (|t| - |((z.2 : ℤ) : ℝ)|) ≤ δ * |t - ((z.2 : ℤ) : ℝ)| :=
    mul_le_mul_of_nonneg_left h3 hδ0.le
  nlinarith

theorem psi_cone_neg (hcone : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℤ,
      |psi a b (ℓ n)| ≤ δ * nrm (ℓ n) + C) : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℤ,
      |psi (-a) (-b) (ℓ n)| ≤ δ * nrm (ℓ n) + C := by
  intro δ hδ
  obtain ⟨C, hC⟩ := hcone δ hδ
  exact ⟨C, fun n => by rw [psi_neg, abs_neg]; exact hC n⟩

/-- Far on the right, every visit of the column of `z` lies strictly on the upper side of `z`
with respect to the sign of `a`. -/
theorem Asym.visit_right (hcone : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℤ,
      |psi a b (ℓ n)| ≤ δ * nrm (ℓ n) + C) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : Vertex, psi a b z ≤ -(ε * nrm z) - R →
      ∀ n, (ℓ n).1 = z.1 → a * z.2 < a * ((ℓ n).2 : ℝ) := by
  obtain ⟨R, hR⟩ := Asym.visit_left (psi_cone_neg hcone) (neg_ne_zero.2 ha) hε
  refine ⟨R, fun z hz n hn => ?_⟩
  have := hR z (by rw [psi_neg]; linarith) n hn
  linarith

theorem Asym.columnFinite (hA : Asym ℓ a b) (ha : a ≠ 0) : ColumnFinite ℓ := by
  intro M
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨N, hN⟩ := hA.abs_fst_ge ha
  set B : ℕ := N + ⌈2 * |(M : ℝ)| / |a|⌉₊
  refine (Set.finite_Icc (-(B : ℤ)) B).subset fun n hn => ?_
  rw [Set.mem_ofPred_eq] at hn
  rw [Set.mem_Icc]
  have hB : |(n : ℝ)| ≤ B := by
    by_cases h : (N : ℝ) ≤ |(n : ℝ)|
    · have h1 := hN n h
      rw [hn] at h1
      have h2 : |(n : ℝ)| ≤ 2 * |(M : ℝ)| / |a| := by
        rw [le_div_iff₀ ha']; nlinarith
      have h3 := Nat.le_ceil (2 * |(M : ℝ)| / |a|)
      have : (B : ℝ) = N + ⌈2 * |(M : ℝ)| / |a|⌉₊ := by simp [B]
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [not_le] at h
      have : (N : ℝ) ≤ B := by simp [B]
      linarith
  have : |n| ≤ (B : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using hB : ((|n| : ℤ) : ℝ) ≤ B)
  constructor <;> linarith [abs_le.1 this]

/-- Both ends of a line of positive horizontal velocity leave every column. -/
theorem Asym.ends_pos (hA : Asym ℓ a b) (ha : 0 < a) (M : ℤ) :
    (∀ᶠ n : ℕ in atTop, M < (ℓ n).1) ∧ (∀ᶠ n : ℕ in atTop, (ℓ (-(n : ℤ))).1 < M) := by
  obtain ⟨N, hN⟩ := hA (a / 2) (by positivity)
  have key : ∀ n : ℕ, (N : ℝ) ≤ n → (|(M : ℝ)| + 1) * 2 / a ≤ n →
      M < (ℓ n).1 ∧ (ℓ (-(n : ℤ))).1 < M := by
    intro n h1 h2
    have e1 := (hN n (by simpa using h1)).1
    have e2 := (hN (-(n : ℤ)) (by simpa using h1)).1
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] at e1 e2
    rw [div_le_iff₀ ha] at h2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have a1 := (abs_le.1 e1).1
    have a2 := (abs_le.1 e2).2
    have := le_abs_self (M : ℝ)
    have := neg_abs_le (M : ℝ)
    constructor
    · have : (M : ℝ) < ((ℓ n).1 : ℝ) := by nlinarith
      exact_mod_cast this
    · have : (((ℓ (-(n : ℤ))).1 : ℤ) : ℝ) < M := by nlinarith
      exact_mod_cast this
  have hev : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ n ∧ (|(M : ℝ)| + 1) * 2 / a ≤ n :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (N : ℝ))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))
  exact ⟨hev.mono fun n h => (key n h.1 h.2).1, hev.mono fun n h => (key n h.1 h.2).2⟩

theorem Asym.reverse (hA : Asym ℓ a b) : Asym (fun n => ℓ (-n)) (-a) (-b) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hA ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN (-n) (by simpa using hn)
  simp only [Int.cast_neg, abs_neg] at this
  have e1 : ((ℓ (-n)).1 : ℝ) - n * -a = ((ℓ (-n)).1 : ℝ) - (-(n : ℝ)) * a := by ring
  have e2 : ((ℓ (-n)).2 : ℝ) - n * -b = ((ℓ (-n)).2 : ℝ) - (-(n : ℝ)) * b := by ring
  rw [e1, e2]
  exact this

theorem colRight_eq_one {z x : Vertex} (h : z.1 < x.1) : colRight z x = 1 := by
  unfold colRight; exact ite_eq_left (by omega)

theorem colRight_eq_zero {z x : Vertex} (h : x.1 < z.1 + 1) : colRight z x = 0 := by
  unfold colRight; exact ite_eq_right (by omega)

/-- Far-field winding numbers of a line with velocity `(a, b)`, `a ≠ 0`: one value far on the
left and a different one far on the right. -/
theorem farField (hA : Asym ℓ a b) (ha : a ≠ 0)
    (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) :
    ∃ wL wR : ℤ, wL ≠ wR ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Vertex,
      (ε * nrm z + R ≤ psi a b z → lineWinding ℓ z = wL) ∧
      (psi a b z ≤ -(ε * nrm z) - R → lineWinding ℓ z = wR) := by
  have hc := hA.columnFinite ha
  have hcone := hA.cone ha
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · refine ⟨1, 0, one_ne_zero, fun ε hε => ?_⟩
    obtain ⟨RL, hRL⟩ := Asym.visit_left hcone ha hε
    obtain ⟨RR, hRR⟩ := Asym.visit_right hcone ha hε
    have hr := hA.reverse
    refine ⟨max RL RR, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · have hv := hRL z (by linarith [le_max_left RL RR])
      have h1 : ∀ n, (ℓ n).1 = z.1 → z.2 < (ℓ n).2 := fun n hn => by
        have := hv n hn
        have h2 : (z.2 : ℝ) < ((ℓ n).2 : ℝ) := by nlinarith
        exact_mod_cast h2
      have e := lineWinding_eq_of_col_below hadj hc (a := 1) (b := 0)
        (((hr.ends_pos (by linarith) z.1).1).mono fun n hn => colRight_eq_one hn)
        (((hr.ends_pos (by linarith) (z.1 + 1)).2).mono fun n hn =>
          colRight_eq_zero (by simpa using hn)) h1
      simpa using e
    · have hv := hRR z (by linarith [le_max_right RL RR])
      have h1 : ∀ n, (ℓ n).1 = z.1 → (ℓ n).2 ≤ z.2 := fun n hn => by
        have := hv n hn
        have h2 : ((ℓ n).2 : ℝ) < (z.2 : ℝ) := by nlinarith
        exact_mod_cast h2.le
      exact lineWinding_eq_zero_of_col h1
  · refine ⟨0, -1, by norm_num, fun ε hε => ?_⟩
    obtain ⟨RL, hRL⟩ := Asym.visit_left hcone ha hε
    obtain ⟨RR, hRR⟩ := Asym.visit_right hcone ha hε
    refine ⟨max RL RR, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · have hv := hRL z (by linarith [le_max_left RL RR])
      have h1 : ∀ n, (ℓ n).1 = z.1 → (ℓ n).2 ≤ z.2 := fun n hn => by
        have := hv n hn
        have h2 : ((ℓ n).2 : ℝ) < (z.2 : ℝ) := by nlinarith
        exact_mod_cast h2.le
      exact lineWinding_eq_zero_of_col h1
    · have hv := hRR z (by linarith [le_max_right RL RR])
      have h1 : ∀ n, (ℓ n).1 = z.1 → z.2 < (ℓ n).2 := fun n hn => by
        have := hv n hn
        have h2 : (z.2 : ℝ) < ((ℓ n).2 : ℝ) := by nlinarith
        exact_mod_cast h2
      have e := lineWinding_eq_of_col_below hadj hc (a := 0) (b := 1)
        (((hA.ends_pos hpos z.1).2).mono fun n hn => colRight_eq_zero (by omega))
        (((hA.ends_pos hpos z.1).1).mono fun n hn => colRight_eq_one hn) h1
      simpa using e

end AhlbergHoffman.A2.PartB.CornerFlux.Separation
