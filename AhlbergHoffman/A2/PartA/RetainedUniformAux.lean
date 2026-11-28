/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.RetainedUniformAuxOrder
public import AhlbergHoffman.A2.PartA.RetainedUniformAuxAsymptote

/-!
# The numerical estimate for the finite Busemann envelope

With net accuracy `δ` and individual shape and canonical errors at most `δ |z|`,
both envelope correction terms are at most `3 δ |z|`. Each bracket value is
within `2 δ |z|` of the label, giving the uniform bound `5 δ |z|`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

/-- The scalar consequence of the two finite-envelope inequalities. No order,
probability or ray selection enters this numerical estimate. -/
theorem finite_envelope_error_le (μ : PlaneNorm)
    (S : Finset (Plane →L[ℝ] ℝ)) (hne : S.Nonempty)
    (B : (Plane →L[ℝ] ℝ) → ℝ) (z : Plane) (T V : ℝ)
    {r a b : Plane →L[ℝ] ℝ} (ha : a ∈ S) (hb : b ∈ S) {δ : ℝ}
    (hnet : ∀ w : Plane, ∃ s ∈ S, μ.1 w - δ * ‖w‖ ≤ s w)
    (hshape : |T - μ.1 z| ≤ δ * ‖z‖)
    (hB : ∀ s ∈ S, |B s - s z| ≤ δ * ‖z‖)
    (hra : ‖r - a‖ ≤ δ) (hrb : ‖r - b‖ ≤ δ)
    (hlower : min (B a) (B b) - (T + S.inf' hne B) ≤ V)
    (hupper : V ≤ max (B a) (B b) + (T - S.sup' hne B)) :
    |V - r z| ≤ 5 * δ * ‖z‖ := by
  obtain ⟨s, hs, hsz⟩ := hnet z
  have hU : μ.1 z - 2 * δ * ‖z‖ ≤ S.sup' hne B := by
    have herr := (abs_le.mp (hB s hs)).1
    have hsup := Finset.le_sup' B hs
    linarith only [hsz, herr, hsup]
  obtain ⟨t, ht, htz⟩ := hnet (-z)
  simp only [map_neg_eq_map, norm_neg, map_neg] at htz
  have hL : S.inf' hne B ≤ -μ.1 z + 2 * δ * ‖z‖ := by
    have herr := (abs_le.mp (hB t ht)).2
    have hinf := Finset.inf'_le B ht
    linarith only [htz, herr, hinf]
  have hT := (abs_le.mp hshape).2
  have hTU : T - S.sup' hne B ≤ 3 * δ * ‖z‖ := by
    linarith only [hT, hU]
  have hTL : T + S.inf' hne B ≤ 3 * δ * ‖z‖ := by
    linarith only [hT, hL]
  have hclose : ∀ s ∈ S, ‖r - s‖ ≤ δ → |B s - r z| ≤ 2 * δ * ‖z‖ := by
    intro s hs hsr
    have hop : |r z - s z| ≤ δ * ‖z‖ := by
      calc
        |r z - s z| = ‖(r - s) z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖r - s‖ * ‖z‖ := (r - s).le_opNorm z
        _ ≤ δ * ‖z‖ := mul_le_mul_of_nonneg_right hsr (norm_nonneg z)
    have herr := abs_le.mp (hB s hs)
    have hop' := abs_le.mp hop
    rw [abs_le]
    constructor <;> linarith only [herr.1, herr.2, hop'.1, hop'.2]
  have hA := abs_le.mp (hclose a ha hra)
  have hB' := abs_le.mp (hclose b hb hrb)
  have hmin : r z - 2 * δ * ‖z‖ ≤ min (B a) (B b) := by
    exact le_min (by linarith only [hA.1]) (by linarith only [hB'.1])
  have hmax : max (B a) (B b) ≤ r z + 2 * δ * ‖z‖ := by
    exact max_le (by linarith only [hA.2]) (by linarith only [hB'.2])
  rw [abs_le]
  constructor
  · linarith only [hlower, hmin, hTL]
  · linarith only [hupper, hmax, hTU]

end AhlbergHoffman.A2.PartA
