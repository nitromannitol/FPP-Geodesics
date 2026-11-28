/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalBudgetAux
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux
public import AhlbergHoffman.Bigeo.Part2.UnionAux
public import AhlbergHoffman.Bigeo.Part2.SelectedAux

/-!
# Section 16: the box of the individual environments

Chart coordinates bound the sup-norm, and the region `A_k(R)` lies in the box of radius
`⌈R + 1 + (R + H₀)/s⌉`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem natAbs_le_frame (F : R418.Frame) (z : ℤ × ℤ) :
    z.1.natAbs ≤ max (F.R z).1.natAbs (F.R z).2.natAbs ∧
      z.2.natAbs ≤ max (F.R z).1.natAbs (F.R z).2.natAbs := by
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  have hu := (F.adj_iff 0 ((1 : ℤ), (0 : ℤ))).2 (by rw [Planar.squareLattice_adj_iff]; simp)
  have hv := (F.adj_iff 0 ((0 : ℤ), (1 : ℤ))).2 (by rw [Planar.squareLattice_adj_iff]; simp)
  have hne : F.R ((1 : ℤ), (0 : ℤ)) + F.R ((0 : ℤ), (1 : ℤ)) ≠ 0 := by
    intro h
    rw [← map_add] at h
    have := F.R.injective (h.trans (map_zero F.R).symm)
    simp at this
  have hne2 : F.R ((1 : ℤ), (0 : ℤ)) - F.R ((0 : ℤ), (1 : ℤ)) ≠ 0 := by
    intro h
    rw [← map_sub] at h
    have := F.R.injective (h.trans (map_zero F.R).symm)
    simp at this
  rw [map_zero, Planar.squareLattice_adj_iff] at hu hv
  have hR : F.R z = z.1 • F.R (1,0) + z.2 • F.R (0,1) := by
    rw [← map_zsmul, ← map_zsmul, ← map_add, ← hz]
  have e1 : (F.R z).1 = z.1 * (F.R (1,0)).1 + z.2 * (F.R (0,1)).1 := by
    rw [hR]; simp
  have e2 : (F.R z).2 = z.1 * (F.R (1,0)).2 + z.2 * (F.R (0,1)).2 := by
    rw [hR]; simp
  rw [e1, e2]
  generalize F.R (1,0) = u at *
  generalize F.R (0,1) = v at *
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [ne_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero] at *
  rcases z with ⟨a, b⟩
  simp only at *
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hv with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    subst h1 h2 h3 h4 <;> omega

theorem norm_le_of_chart (J : Chart μ D₀) {w k : ℤ × ℤ} {D : ℕ}
    (h1 : |((J.x1 w : ℤ) : ℝ) - J.x1 k| ≤ D) (h2 : |((J.x2 w : ℤ) : ℝ) - J.x2 k| ≤ D) :
    ‖w - k‖ ≤ (D : ℝ) := by
  have e1 : J.x1 w - J.x1 k = (J.F.R (w - k)).1 := by simp [Chart.x1, map_sub]
  have e2 : J.x2 w - J.x2 k = (J.F.R (w - k)).2 := by simp [Chart.x2, map_sub]
  have c1 : (J.F.R (w - k)).1.natAbs ≤ D := by
    have : |((J.x1 w - J.x1 k : ℤ) : ℝ)| ≤ D := by push_cast; exact h1
    rw [e1] at this
    have h' : |(J.F.R (w - k)).1| ≤ (D : ℤ) := by exact_mod_cast this
    rw [Int.abs_eq_natAbs] at h'; omega
  have c2 : (J.F.R (w - k)).2.natAbs ≤ D := by
    have : |((J.x2 w - J.x2 k : ℤ) : ℝ)| ≤ D := by push_cast; exact h2
    rw [e2] at this
    have h' : |(J.F.R (w - k)).2| ≤ (D : ℤ) := by exact_mod_cast this
    rw [Int.abs_eq_natAbs] at h'; omega
  obtain ⟨d1, d2⟩ := natAbs_le_frame J.F (w - k)
  rw [Prod.norm_def, max_le_iff]
  have f1 := d1.trans (max_le c1 c2)
  have f2 := d2.trans (max_le c1 c2)
  constructor
  · simp only [Int.norm_eq_abs]
    rw [← Int.cast_abs]
    have : |(w - k).1| ≤ (D : ℤ) := by rw [Int.abs_eq_natAbs]; omega
    exact_mod_cast this
  · simp only [Int.norm_eq_abs]
    rw [← Int.cast_abs]
    have : |(w - k).2| ≤ (D : ℤ) := by rw [Int.abs_eq_natAbs]; omega
    exact_mod_cast this

/-- The box radius `D = ⌈R + 1 + (R + H₀)/s⌉` of the individual environments. -/
noncomputable def boxRadius (S : PertSetup μ D₀) (R : ℕ) : ℕ :=
  ⌈(R : ℝ) + 1 + (R + S.H₀) / S.J.s⌉₊

theorem region_norm_le (S : PertSetup μ D₀) {k : ℤ} {R : ℕ} {e : Edge} (he : e ∈ S.region k R)
    {w : ℤ × ℤ} (hw : w ∈ (e : Sym2 (ℤ × ℤ))) : ‖w - S.J.site k‖ ≤ (boxRadius S R : ℝ) := by
  obtain ⟨hh, hx⟩ := he
  have hs := S.J.s_pos
  have h1 := hx w hw
  have h2 := abs_x2_le_height S e hw
  have hhR : (S.height e : ℝ) ≤ R := by exact_mod_cast hh
  have hceil : (R : ℝ) + 1 + (R + S.H₀) / S.J.s ≤ (boxRadius S R : ℝ) := Nat.le_ceil _
  have hdiv : ((S.height e : ℝ) + S.H₀) / S.J.s ≤ (R + S.H₀) / S.J.s :=
    div_le_div_of_nonneg_right (by linarith) hs.le
  apply norm_le_of_chart S.J
  · rw [Chart.x1_site]; linarith
  · rw [Chart.x2_site]
    have : |((S.J.x2 w : ℤ) : ℝ)| ≤ R := by
      have : |((S.J.x2 w : ℤ) : ℝ)| ≤ (S.height e : ℝ) := by exact_mod_cast h2
      linarith
    have hnn : (0 : ℝ) ≤ (S.H₀ : ℝ) / S.J.s := by positivity
    simp only [Int.cast_zero, sub_zero]
    have : (R : ℝ) + (R + S.H₀) / S.J.s ≥ R := by
      have : (0 : ℝ) ≤ (R + S.H₀) / S.J.s := by positivity
      linarith
    linarith

theorem arm_norm_le (S : PertSetup μ D₀) {k : ℤ} {R : ℕ} {y : Config} {p : ℤ → ℤ × ℤ}
    (hb : IsBigeodesic y p) (h0 : p 0 = S.J.site k)
    (hreg : ∀ n : ℕ, n < R → ∀ e : Edge, (e : Sym2 (ℤ × ℤ)) = s(upperArm p n, upperArm p (n + 1)) →
      S.height e ≤ n + 1 ∧ e ∈ S.region k R) :
    ∀ n ≤ R, ‖upperArm p n - S.J.site k‖ ≤ (boxRadius S R : ℝ) := by
  intro n hn
  cases n with
  | zero => simp [upperArm, h0]
  | succ n =>
    have hadj := adj_upperArm hb n
    let e : Edge := ⟨s(upperArm p n, upperArm p (n + 1)), by simpa using hadj⟩
    have := (hreg n (by omega) e rfl).2
    exact region_norm_le S this (w := upperArm p (n + 1)) (by simp [e])

end AhlbergHoffman.Bigeo.Part2
