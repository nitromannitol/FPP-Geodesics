/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays

/-!
# Calibrated paths and ends represented at every vertex

* `Calibrates ω b g`: the field `b` calibrates the path `g`: `b(g_i, g_k) = T(g_i, g_k)` for `i ≤ k`
  (Part II, Section 2).
* `IsRepresentedEnd ω H`: an end with a representative `H x` from every vertex `x`: each `H x` is a
  geodesic ray from `x` and all of them coalesce (Part II, Lemma 2.3 and Section 5.1;
  Part IV, Section 2.1).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The field `b` *calibrates* the path `g` (Part II, Section 2):
`b(g_i, g_k) = T(g_i, g_k)` for all `i ≤ k`. -/
def Calibrates (ω : Config) (b : ℤ × ℤ → ℤ × ℤ → ℝ) (g : ℕ → ℤ × ℤ) : Prop :=
  ∀ i k : ℕ, i ≤ k → b (g i) (g k) = (passageTime ω (g i) (g k) : ℝ)

/-- `H` is an end with a representative from every vertex (Part II, Lemma 2.3):
`H x` is a geodesic ray from `x` for every `x`, and the rays `H x`, `H y` coalesce for all `x, y`. -/
def IsRepresentedEnd (ω : Config) (H : ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  (∀ x : ℤ × ℤ, H x ∈ rays ω x) ∧ ∀ x y : ℤ × ℤ, Coalesce (H x) (H y)

/-- Unfolding of `Calibrates` at a pair of indices `i ≤ k`. -/
theorem Calibrates.apply {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (h : Calibrates ω b g) {i k : ℕ} (hik : i ≤ k) :
    b (g i) (g k) = (passageTime ω (g i) (g k) : ℝ) :=
  h i k hik

/-- Calibration restricts to every tail `k ↦ g (n + k)` of the path. -/
theorem Calibrates.tail {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (h : Calibrates ω b g) (n : ℕ) : Calibrates ω b (fun k => g (n + k)) :=
  fun i k hik => h (n + i) (n + k) (Nat.add_le_add_left hik n)

/-- Calibration passes to every monotone reparametrization of the path (in particular to every
subsequence). -/
theorem Calibrates.comp_monotone {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (h : Calibrates ω b g) {φ : ℕ → ℕ} (hφ : Monotone φ) : Calibrates ω b (g ∘ φ) :=
  fun i k hik => h (φ i) (φ k) (hφ hik)

/-- A field agreeing with a calibrating field along the path calibrates the path as well. -/
theorem Calibrates.congr_field {ω : Config} {b b' : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (h : Calibrates ω b g) (hb : ∀ i k : ℕ, i ≤ k → b' (g i) (g k) = b (g i) (g k)) :
    Calibrates ω b' g :=
  fun i k hik => (hb i k hik).trans (h i k hik)

/-- A calibrating field vanishes on the diagonal of the path. -/
theorem Calibrates.apply_self {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} {g : ℕ → ℤ × ℤ}
    (h : Calibrates ω b g) (i : ℕ) : b (g i) (g i) = 0 := by
  rw [h i i le_rfl]
  have h0 : passageTime ω (g i) (g i) = 0 := by
    refine le_antisymm ?_ (zero_le)
    calc passageTime ω (g i) (g i)
        ≤ walkCost ω (SimpleGraph.Walk.nil : grid.Walk (g i) (g i)) :=
          ciInf_le (OrderBot.bddBelow _) _
      _ = 0 := by simp [walkCost]
  simp [h0]

/-- Each representative of an end is a geodesic ray from its base vertex. -/
theorem IsRepresentedEnd.mem_rays {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (h : IsRepresentedEnd ω H) (x : ℤ × ℤ) : H x ∈ rays ω x :=
  h.1 x

/-- Any two representatives of an end coalesce. -/
theorem IsRepresentedEnd.coalesce {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (h : IsRepresentedEnd ω H) (x y : ℤ × ℤ) : Coalesce (H x) (H y) :=
  h.2 x y

/-- The representative from `x` starts at `x`. -/
theorem IsRepresentedEnd.apply_zero {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (h : IsRepresentedEnd ω H) (x : ℤ × ℤ) : H x 0 = x :=
  (h.mem_rays x).1

/-- Each representative of an end is a geodesic ray. -/
theorem IsRepresentedEnd.isRay {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (h : IsRepresentedEnd ω H) (x : ℤ × ℤ) : IsRay ω (H x) :=
  (h.mem_rays x).2

/-- Unfolding of `IsRepresentedEnd`. -/
theorem isRepresentedEnd_iff {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ} :
    IsRepresentedEnd ω H ↔
      (∀ x : ℤ × ℤ, H x ∈ rays ω x) ∧ ∀ x y : ℤ × ℤ, Coalesce (H x) (H y) :=
  Iff.rfl

end AhlbergHoffman.A2
