/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Frame
/-!
# The mirror image of the frame statement

Reflecting the lattice in its first axis and conjugating the frame multiplier reverses the angles in
the rotated frame, which turns the frame statement upside down.
-/
@[expose] public section
open Filter Complex Real AhlbergHoffman AhlbergHoffman.Planar AhlbergHoffman.A2
namespace AhlbergHoffman.A2.PartB.Late

/-- The reflection of the lattice in its first axis. -/
def refl (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

theorem cc_refl (z : ℤ × ℤ) : cc (refl z) = starRingEnd ℂ (cc z) := by
  apply Complex.ext <;> simp [cc, refl]

theorem refl_injective : Function.Injective refl := by
  intro a b h
  simp only [refl, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.1 h.2

theorem isRay_refl {g : ℕ → ℤ × ℤ} (h : Planar.IsRay squareLattice g) :
    Planar.IsRay squareLattice (fun k => refl (g k)) := by
  refine ⟨fun n => ?_, fun a b hab => h.injective (refl_injective hab)⟩
  have := h.adj n
  rw [squareLattice_adj_iff] at this ⊢
  simp only [refl]
  omega

theorem isLastVisit_refl {g : ℕ → ℤ × ℤ} {n k : ℕ} (h : IsLastVisit g n k) :
    IsLastVisit (fun k => refl (g k)) n k := by
  unfold IsLastVisit at h ⊢
  simp only [refl, abs_neg]
  exact h

theorem psi_refl {w : ℂ} {z : ℤ × ℤ} (h : psi w z ≠ π) :
    psi (starRingEnd ℂ w) (refl z) = -psi w z := by
  unfold psi at h ⊢
  rw [cc_refl, ← map_mul, Complex.arg_conj, ite_eq_right h]

theorem abs_psi_refl (w : ℂ) (z : ℤ × ℤ) :
    |psi (starRingEnd ℂ w) (refl z)| = |psi w z| := by
  unfold psi
  rw [cc_refl, ← map_mul, Complex.arg_conj]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

theorem false_of_frame_refl {w : ℂ} (hw : ‖w‖ = 1) {e₁ e₂ α g₁ g₂ : ℝ} (he1 : 0 < e₁)
    (h12 : e₁ < e₂) (hg1 : -π + e₂ ≤ g₁) (hgg : g₁ < g₂) (hg2 : g₂ ≤ α) (hg3 : g₂ - g₁ < 3)
    {U L W : ℕ → ℤ × ℤ} (hU : Planar.IsRay squareLattice U) (hL : Planar.IsRay squareLattice L)
    (hW : Planar.IsRay squareLattice W)
    (hWc : ∀ᶠ k in atTop, π - e₁ < |psi w (W k)|)
    (hUc : ∀ᶠ k in atTop, -(π - e₂) ≤ psi w (U k) ∧ psi w (U k) < -α)
    (hLc : ∀ᶠ k in atTop, |psi w (L k)| ≤ π - e₂)
    (hLq : ∃ᶠ k in atTop, -g₂ + (g₂ - g₁) / 4 < psi w (L k) ∧ psi w (L k) < -g₁ - (g₂ - g₁) / 4)
    (hdis : ∃ K : ℕ, ∀ k j, K ≤ k → K ≤ j → L k ≠ U j)
    (hord : ∀ᶠ n : ℕ in atTop, ∃ kU kL : ℕ, IsLastVisit U n kU ∧ IsLastVisit L n kL ∧
      psi w (L kL) < psi w (U kU) ∧ psi w (U kU) ≠ π) : False := by
  have hp := Real.pi_pos
  have hπα : -α < π := by linarith
  refine false_of_frame (w := starRingEnd ℂ w) (by simpa using hw) he1 h12 hg1 hgg hg2 hg3
    (isRay_refl hU) (isRay_refl hL) (isRay_refl hW) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hWc] with k hk
    rw [abs_psi_refl]; exact hk
  · filter_upwards [hUc] with k hk
    have hne : psi w (U k) ≠ π := by intro h; linarith [hk.2]
    rw [psi_refl hne]
    constructor <;> linarith [hk.1, hk.2]
  · filter_upwards [hLc] with k hk
    have hne : psi w (L k) ≠ π := by
      intro h; rw [h, abs_of_pos hp] at hk; linarith
    rw [psi_refl hne]
    have := abs_le.mp hk
    constructor <;> linarith [this.1, this.2]
  · refine hLq.mono fun k hk => ?_
    have hne : psi w (L k) ≠ π := by intro h; linarith [hk.2]
    rw [psi_refl hne]
    constructor <;> linarith [hk.1, hk.2]
  · obtain ⟨K, hK⟩ := hdis
    exact ⟨K, fun k j hk hj h => hK k j hk hj (refl_injective h)⟩
  · filter_upwards [hord] with n hn
    obtain ⟨kU, kL, h1, h2, h3, h4⟩ := hn
    have hne : psi w (L kL) ≠ π := by
      have := Complex.arg_le_pi (w * cc (U kU))
      change psi w (U kU) ≤ π at this
      intro h; linarith
    refine ⟨kU, kL, isLastVisit_refl h1, isLastVisit_refl h2, ?_⟩
    rw [psi_refl h4, psi_refl hne]
    linarith

end AhlbergHoffman.A2.PartB.Late
