/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux2

/-!
# Helpers for the expected edge–label multiplicity: re-indexing paths, perturbing finitely many weights, cones

Index shifts of rays and bigeodesics (and the Busemann function and label along them), the invariance of
`BusemannLinearTo` under a finite change of weights (from `abs_passageTime_sub_le_of_finite`, as an explicit
hypothesis), and the inclusion `Q⁺(y + w, H) ⊆ Q⁺(y, H + 1 + s)` for neighbours.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-! ### Index shifts -/

theorem isRay_tail {ω : Config} {g : ℕ → ℤ × ℤ} (hg : IsRay ω g) (c : ℕ) :
    IsRay ω (fun n => g (n + c)) := by
  rw [isRay_iff] at hg ⊢
  obtain ⟨hadj, h⟩ := hg
  refine ⟨fun k => by simpa [add_right_comm] using hadj (k + c), fun i n => ?_⟩
  have := h (i + c) n
  simpa [add_assoc, add_comm c, add_left_comm c] using this

theorem isBusemann_tail_iff {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (c : ℕ) :
    IsBusemann ω (fun n => g (n + c)) B ↔ IsBusemann ω g B := by
  unfold IsBusemann
  refine forall_congr' fun x => forall_congr' fun y => ?_
  exact tendsto_add_atTop_iff_nat (f := fun k => (passageTime ω x (g k) : ℝ) - passageTime ω y (g k)) c

theorem busemannLinearTo_tail_iff {ω : Config} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ} (c : ℕ) :
    BusemannLinearTo ω (fun n => g (n + c)) ρ ↔ BusemannLinearTo ω g ρ := by
  unfold BusemannLinearTo
  simp only [isBusemann_tail_iff]

theorem isBigeodesic_shift {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (c : ℤ) :
    IsBigeodesic ω (fun n => g (n + c)) := by
  intro i
  have := hg (i + c)
  simpa [add_assoc, add_comm c] using this

theorem injective_shift {g : ℤ → ℤ × ℤ} (hg : Function.Injective g) (c : ℤ) :
    Function.Injective (fun n => g (n + c)) := fun _ _ h => add_right_cancel (hg h)

/-- A re-indexing by `c ≥ 0` shifts the upper arm by a tail. -/
theorem upperArm_shift_nat (g : ℤ → ℤ × ℤ) (c : ℕ) :
    upperArm (fun n => g (n + c)) = fun n : ℕ => (upperArm g) (n + c) := by
  funext n; simp [upperArm]

theorem blt_upperArm_shift_iff {ω : Config} {g : ℤ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ} (c : ℤ) :
    BusemannLinearTo ω (upperArm fun n => g (n + c)) ρ ↔ BusemannLinearTo ω (upperArm g) ρ := by
  rcases le_total 0 c with hc | hc
  · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
    rw [upperArm_shift_nat, busemannLinearTo_tail_iff]
  · obtain ⟨c', hc'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hc)
    have e : upperArm g = fun n : ℕ => (upperArm fun n => g (n + c)) (n + c') := by
      funext n
      have : (n : ℤ) = (n : ℤ) + c' + c := by omega
      simp only [upperArm]
      congr 1
    conv_rhs => rw [e]
    rw [busemannLinearTo_tail_iff]

/-! ### Finite perturbation of weights -/

theorem blt_of_finite_diff
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    {ω ω' : Config} (F : Finset Edge) (hF : ∀ e ∉ F, ω' e = ω e) {g : ℕ → ℤ × ℤ}
    (hg' : IsRay ω' g) {ρ : Plane →L[ℝ] ℝ} (h : BusemannLinearTo ω g ρ) :
    BusemannLinearTo ω' g ρ := by
  obtain ⟨B, hB, hlin⟩ := h
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann ω' hg'
  refine ⟨B', hB', R418.asympLinearTo_of_bound fun ε hε => ?_⟩
  obtain ⟨K, -, hK⟩ := R418.exists_bound_of_tendsto hlin hε
  set K' : ℝ := ∑ e ∈ F, |(ω' e : ℝ) - ω e| with hK'
  have hdiff : ∀ y, |B' 0 y - B 0 y| ≤ 2 * K' := by
    intro y
    have lim : Tendsto (fun k => ((passageTime ω' 0 (g k) : ℝ) - passageTime ω' y (g k)) -
        ((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k))) atTop (𝓝 (B' 0 y - B 0 y)) :=
      (hB' 0 y).sub (hB 0 y)
    have : ∀ k, |((passageTime ω' 0 (g k) : ℝ) - passageTime ω' y (g k)) -
        ((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k))| ≤ 2 * K' := by
      intro k
      have a1 := h05 ω ω' F hF 0 (g k)
      have a2 := h05 ω ω' F hF y (g k)
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact le_of_tendsto (lim.abs) (Eventually.of_forall this)
  refine ⟨K + 2 * K', fun y => ?_⟩
  have h1 := hK y
  have h2 := hdiff y
  show |B' 0 y - ρ (toPlane y)| ≤ _
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Cones -/

theorem upperCone_adj_subset (J : Chart μ D₀) {y y' : ℤ × ℤ} (hadj : grid.Adj y y') (H : ℝ) :
    upperCone J y' H ⊆ upperCone J y (H + 1 + J.s) := by
  intro p hp
  rw [mem_upperCone] at hp ⊢
  have h := Planar.squareLattice_adj.1 (J.F.adj_grid hadj)
  have e1 : inner ℝ J.F.e₁ (toPlane y' - toPlane y) = (((J.F.R y').1 : ℤ) : ℝ) - ((J.F.R y).1 : ℤ) := by
    rw [inner_sub_right, J.F.fst_eq, J.F.fst_eq]
  have e2 : inner ℝ J.F.e₂ (toPlane y' - toPlane y) = (((J.F.R y').2 : ℤ) : ℝ) - ((J.F.R y).2 : ℤ) := by
    rw [inner_sub_right, J.F.snd_eq, J.F.snd_eq]
  have b1 : |inner ℝ J.F.e₁ (toPlane y' - toPlane y)| ≤ 1 := by
    rw [e1]
    have : |(J.F.R y).1 - (J.F.R y').1| ≤ 1 := by
      have := abs_nonneg ((J.F.R y).2 - (J.F.R y').2); omega
    rw [abs_sub_comm]; exact_mod_cast this
  have b2 : |inner ℝ J.F.e₂ (toPlane y' - toPlane y)| ≤ 1 := by
    rw [e2]
    have : |(J.F.R y).2 - (J.F.R y').2| ≤ 1 := by
      have := abs_nonneg ((J.F.R y).1 - (J.F.R y').1); omega
    rw [abs_sub_comm]; exact_mod_cast this
  have s1 : inner ℝ J.F.e₁ (p - toPlane y) =
      inner ℝ J.F.e₁ (p - toPlane y') + inner ℝ J.F.e₁ (toPlane y' - toPlane y) := by
    rw [← inner_add_right]; congr 1; abel
  have s2 : inner ℝ J.F.e₂ (p - toPlane y) =
      inner ℝ J.F.e₂ (p - toPlane y') + inner ℝ J.F.e₂ (toPlane y' - toPlane y) := by
    rw [← inner_add_right]; congr 1; abel
  rw [s1, s2]
  have t1 := abs_add_le (inner ℝ J.F.e₁ (p - toPlane y')) (inner ℝ J.F.e₁ (toPlane y' - toPlane y))
  have t2 := (abs_le.1 b2).1
  have hs := J.s_pos
  nlinarith [mul_le_mul_of_nonneg_left (t1.trans (add_le_add_right b1 _)) hs.le]

theorem lowerCone_adj_subset (J : Chart μ D₀) {y y' : ℤ × ℤ} (hadj : grid.Adj y y') (H : ℝ) :
    lowerCone J y' H ⊆ lowerCone J y (H + 1 + J.s) := by
  intro p hp
  rw [mem_lowerCone] at hp ⊢
  have h := Planar.squareLattice_adj.1 (J.F.adj_grid hadj)
  have e1 : inner ℝ J.F.e₁ (toPlane y' - toPlane y) = (((J.F.R y').1 : ℤ) : ℝ) - ((J.F.R y).1 : ℤ) := by
    rw [inner_sub_right, J.F.fst_eq, J.F.fst_eq]
  have e2 : inner ℝ J.F.e₂ (toPlane y' - toPlane y) = (((J.F.R y').2 : ℤ) : ℝ) - ((J.F.R y).2 : ℤ) := by
    rw [inner_sub_right, J.F.snd_eq, J.F.snd_eq]
  have b1 : |inner ℝ J.F.e₁ (toPlane y' - toPlane y)| ≤ 1 := by
    rw [e1]
    have : |(J.F.R y).1 - (J.F.R y').1| ≤ 1 := by
      have := abs_nonneg ((J.F.R y).2 - (J.F.R y').2); omega
    rw [abs_sub_comm]; exact_mod_cast this
  have b2 : |inner ℝ J.F.e₂ (toPlane y' - toPlane y)| ≤ 1 := by
    rw [e2]
    have : |(J.F.R y).2 - (J.F.R y').2| ≤ 1 := by
      have := abs_nonneg ((J.F.R y).1 - (J.F.R y').1); omega
    rw [abs_sub_comm]; exact_mod_cast this
  have s1 : inner ℝ J.F.e₁ (p - toPlane y) =
      inner ℝ J.F.e₁ (p - toPlane y') + inner ℝ J.F.e₁ (toPlane y' - toPlane y) := by
    rw [← inner_add_right]; congr 1; abel
  have s2 : inner ℝ J.F.e₂ (p - toPlane y) =
      inner ℝ J.F.e₂ (p - toPlane y') + inner ℝ J.F.e₂ (toPlane y' - toPlane y) := by
    rw [← inner_add_right]; congr 1; abel
  rw [s1, s2]
  have t1 := abs_add_le (inner ℝ J.F.e₁ (p - toPlane y')) (inner ℝ J.F.e₁ (toPlane y' - toPlane y))
  have t2 := (abs_le.1 b2).2
  have hs := J.s_pos
  nlinarith [mul_le_mul_of_nonneg_left (t1.trans (add_le_add_right b1 _)) hs.le]

theorem upperCone_mono' (J : Chart μ D₀) (z : ℤ × ℤ) {H H' : ℝ} (h : H ≤ H') :
    upperCone J z H ⊆ upperCone J z H' := upperCone_mono J z h

end AhlbergHoffman.Bigeo.Part2
