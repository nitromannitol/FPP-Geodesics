/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Helpers for the strip condition from uniform linearity

Part II, Section 5.2 and (5.5); Part III, Section 4.2. Geometry of the perimeter of `Q_N` in the axes
`a, Rot a` (every vertex is `s a + t Rot a` with `0 ≤ s, t ≤ N`, and `π x = (t - ⌊β s⌋) Rot a`), and the
subsequence argument: a bad sequence of perimeter vertices forces, through the uniform linearity
hypothesis, all members to the same limit.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman AhlbergHoffman.A2

/-- `toPlane` is additive. -/
theorem strip_toPlane_add (z w : ℤ × ℤ) : toPlane (z + w) = toPlane z + toPlane w := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- `toPlane` commutes with integer multiples. -/
theorem strip_toPlane_smul (m : ℤ) (z : ℤ × ℤ) : toPlane (m • z) = (m : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A signed coordinate unit vector has `a₁² + a₂² = 1`. -/
theorem strip_unit {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) : a.1 * a.1 + a.2 * a.2 = 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp

/-- The quarter turn of a signed coordinate unit vector is a plane vector of norm one. -/
theorem strip_norm_rot {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) : ‖toPlane (rotZ a)‖ = 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp [rotZ, toPlane, EuclideanSpace.norm_eq]

/-- The coordinate `a · (s a + t Rot a) = s`. -/
theorem strip_dot_a {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (s t : ℤ) :
    dotZ a (s • a + t • rotZ a) = s := by
  have h := strip_unit ha
  simp only [dotZ, rotZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination s * h

/-- The coordinate `Rot a · (s a + t Rot a) = t`. -/
theorem strip_dot_b {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (s t : ℤ) :
    dotZ (rotZ a) (s • a + t • rotZ a) = t := by
  have h := strip_unit ha
  simp only [dotZ, rotZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination t * h

/-- The column projection of `s a + t Rot a` is `(t - ⌊β s⌋) Rot a`. -/
theorem strip_columnProj {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (s t : ℤ) :
    columnProj a β (s • a + t • rotZ a) = (t - ⌊β * (s : ℝ)⌋) • rotZ a := by
  rw [columnProj, strip_dot_a ha, strip_dot_b ha]

/-- Every vertex of the perimeter of `Q_N` is `s a + t Rot a` with `0 ≤ s, t ≤ N`. -/
theorem strip_perimeter_coords {a : ℤ × ℤ} {N : ℕ} {x : ℤ × ℤ} (hx : x ∈ squarePerimeter a N) :
    ∃ s t : ℕ, s ≤ N ∧ t ≤ N ∧ x = (s : ℤ) • a + (t : ℤ) • rotZ a := by
  simp only [squarePerimeter, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with ((⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩
  · exact ⟨j, 0, hj.le, Nat.zero_le _, by simp⟩
  · exact ⟨N, k, le_rfl, hk.le, rfl⟩
  · refine ⟨N - j, N, Nat.sub_le _ _, le_rfl, ?_⟩
    rw [Nat.cast_sub hj.le]
  · refine ⟨0, N - k, Nat.zero_le _, Nat.sub_le _ _, ?_⟩
    simp [Nat.cast_sub hk.le]

/-- The perimeter of the empty square has no vertices, so a vertex forces `1 ≤ N`. -/
theorem strip_perimeter_pos {a : ℤ × ℤ} {N : ℕ} {x : ℤ × ℤ} (hx : x ∈ squarePerimeter a N) :
    1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp at hx
  · exact h

/-- The norm of the projection of a perimeter vertex is at most `3 N`. -/
theorem strip_norm_proj_le {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ} (hβ : |β| ≤ 1)
    {N s t : ℕ} (hN : 1 ≤ N) (hs : s ≤ N) (ht : t ≤ N) :
    ‖toPlane (columnProj a β ((s : ℤ) • a + (t : ℤ) • rotZ a))‖ ≤ 3 * (N : ℝ) := by
  rw [strip_columnProj ha, strip_toPlane_smul, norm_smul, strip_norm_rot ha, mul_one,
    Real.norm_eq_abs, Int.cast_sub]
  simp only [Int.cast_natCast]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN : (s : ℝ) ≤ N := by exact_mod_cast hs
  have htN : (t : ℝ) ≤ N := by exact_mod_cast ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hbs : |β * (s : ℝ)| ≤ s := by
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left hs0 hβ
  have hbs' := abs_le.1 hbs
  have hf1 := Int.floor_le (β * (s : ℝ))
  have hf2 := Int.lt_floor_add_one (β * (s : ℝ))
  rw [abs_le]
  constructor <;> nlinarith [hbs'.1, hbs'.2]

/-- The displacement from the projection of a perimeter vertex to the vertex itself. -/
theorem strip_disp {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (s t : ℕ) :
    toPlane ((s : ℤ) • a + (t : ℤ) • rotZ a) -
        toPlane (columnProj a β ((s : ℤ) • a + (t : ℤ) • rotZ a)) =
      (s : ℝ) • toPlane a + (⌊β * (s : ℝ)⌋ : ℝ) • toPlane (rotZ a) := by
  rw [strip_columnProj ha, strip_toPlane_add, strip_toPlane_smul, strip_toPlane_smul,
    strip_toPlane_smul]
  push_cast
  module

/-- The normalized displacement of a perimeter vertex from its projection tends to `l (a + β Rot a)`
when `s / N → l`. -/
theorem strip_tendsto_disp {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) {l : ℝ}
    (R : ℕ → ℝ) (s t : ℕ → ℕ) (hR0 : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop)
    (hlim : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 l)) :
    Tendsto (fun n => (R n)⁻¹ •
        (toPlane ((s n : ℤ) • a + (t n : ℤ) • rotZ a) -
          toPlane (columnProj a β ((s n : ℤ) • a + (t n : ℤ) • rotZ a)))) atTop
      (𝓝 (l • (toPlane a + β • toPlane (rotZ a)))) := by
  have h1 : Tendsto (fun n => (⌊β * (s n : ℝ)⌋ : ℝ) / R n) atTop (𝓝 (β * l)) := by
    have hlo : Tendsto (fun n => β * ((s n : ℝ) / R n) - 1 / R n) atTop (𝓝 (β * l - 0)) :=
      (hlim.const_mul β).sub (tendsto_const_nhds.div_atTop hRtop)
    have hhi : Tendsto (fun n => β * ((s n : ℝ) / R n)) atTop (𝓝 (β * l)) := hlim.const_mul β
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · have hf := Int.lt_floor_add_one (β * (s n : ℝ))
      have e : β * ((s n : ℝ) / R n) - 1 / R n = (β * (s n : ℝ) - 1) / R n := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (hR0 n).le
    · have hf := Int.floor_le (β * (s n : ℝ))
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hf (hR0 n).le
  have h2 := (hlim.smul_const (toPlane a)).add (h1.smul_const (toPlane (rotZ a)))
  have h3 : l • (toPlane a + β • toPlane (rotZ a)) = l • toPlane a + (β * l) • toPlane (rotZ a) := by
    module
  rw [h3]
  refine h2.congr (fun n => ?_)
  rw [strip_disp ha]
  module

/-- **Eventual strip bound for one sample point.** If the uniform linearity hypothesis holds for the
family `Bω`, then for each `e > 0` and all large `N` every pair of members has
`Bω i (π x) x - Bω j (π x) x ≤ e N` at every vertex `x` of the perimeter of `Q_N`. -/
theorem strip_eventually_le {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ} (hβ : |β| ≤ 1) (κ : ℝ)
    (Bω : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hlin : ∀ (R : ℕ → ℝ) (x y : ℕ → ℤ × ℤ) (i : ℕ → ℕ) (l : ℝ), l ∈ Icc (0 : ℝ) 1 →
      Tendsto R atTop atTop → (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
      Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop
        (𝓝 (l • (toPlane a + β • toPlane (rotZ a)))) →
      Tendsto (fun n => Bω (i n) (x n) (y n) / R n) atTop (𝓝 (l * κ)))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ squarePerimeter a N, ∀ i j : ℕ,
      Bω i (columnProj a β x) x - Bω j (columnProj a β x) x ≤ e * N := by
  by_contra hcon
  have hfreq : ∃ᶠ N : ℕ in atTop, ∃ x ∈ squarePerimeter a N, ∃ i j : ℕ,
      e * N < Bω i (columnProj a β x) x - Bω j (columnProj a β x) x :=
    (Filter.not_eventually.1 hcon).mono fun N hN => by
      push Not at hN
      exact hN
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose x hx i j hij using hP
  choose s t hs ht hxst using fun k => strip_perimeter_coords (hx k)
  have hN1 : ∀ k, 1 ≤ φ k := fun k => strip_perimeter_pos (hx k)
  have hNpos : ∀ k, (0 : ℝ) < φ k := fun k => by exact_mod_cast hN1 k
  have hmem : ∀ k, (s k : ℝ) / (φ k : ℝ) ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (hNpos k)).2 (by exact_mod_cast hs k)⟩
  obtain ⟨l, hl, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hR : Tendsto (fun n => ((φ (ψ n) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφψ.tendsto_atTop
  have hX : ∀ n, columnProj a β (x (ψ n)) =
      columnProj a β ((s (ψ n) : ℤ) • a + (t (ψ n) : ℤ) • rotZ a) := fun n => by
    rw [hxst (ψ n)]
  have hY : ∀ n, x (ψ n) = (s (ψ n) : ℤ) • a + (t (ψ n) : ℤ) • rotZ a := fun n => hxst (ψ n)
  have hnorm : ∃ C : ℝ, ∀ n, ‖toPlane (columnProj a β (x (ψ n)))‖ ≤ C * ((φ (ψ n) : ℕ) : ℝ) :=
    ⟨3, fun n => by
      rw [hX n]
      exact strip_norm_proj_le ha hβ (hN1 _) (hs _) (ht _)⟩
  have hdisp : Tendsto (fun n => (((φ (ψ n) : ℕ) : ℝ))⁻¹ •
      (toPlane (x (ψ n)) - toPlane (columnProj a β (x (ψ n))))) atTop
        (𝓝 (l • (toPlane a + β • toPlane (rotZ a)))) := by
    have h := strip_tendsto_disp ha β (l := l) (fun n => ((φ (ψ n) : ℕ) : ℝ))
      (fun n => s (ψ n)) (fun n => t (ψ n)) (fun n => hNpos _) hR hlim
    refine h.congr (fun n => ?_)
    rw [← hX n, ← hY n]
  have hBi := hlin (fun n => ((φ (ψ n) : ℕ) : ℝ)) (fun n => columnProj a β (x (ψ n)))
    (fun n => x (ψ n)) (fun n => i (ψ n)) l hl hR hnorm hdisp
  have hBj := hlin (fun n => ((φ (ψ n) : ℕ) : ℝ)) (fun n => columnProj a β (x (ψ n)))
    (fun n => x (ψ n)) (fun n => j (ψ n)) l hl hR hnorm hdisp
  have hdiff := hBi.sub hBj
  have hge : ∀ᶠ n in atTop, e ≤ Bω (i (ψ n)) (columnProj a β (x (ψ n))) (x (ψ n)) /
        ((φ (ψ n) : ℕ) : ℝ) - Bω (j (ψ n)) (columnProj a β (x (ψ n))) (x (ψ n)) /
        ((φ (ψ n) : ℕ) : ℝ) :=
    Filter.Eventually.of_forall fun n => by
      rw [← sub_div, le_div_iff₀ (hNpos _)]
      exact (hij (ψ n)).le
  have := ge_of_tendsto hdiff hge
  rw [sub_self] at this
  exact absurd he (not_lt.2 this)

end AhlbergHoffman.A2.Faces
