/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux3
public import AhlbergHoffman.Bigeo.Part2.SelectorAux5
public import AhlbergHoffman.Infra.RayGlue

/-!
# Selector helpers 6: heights of confined rays and the pathwise facts (topic `Selector`, P2-13)
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem x2_eq_inner (J : Chart μ D₀) (z : ℤ × ℤ) : (J.x2 z : ℝ) = inner ℝ J.F.e₂ (toPlane z) :=
  J.F.snd_eq z

theorem x1_eq_inner (J : Chart μ D₀) (z : ℤ × ℤ) : (J.x1 z : ℝ) = inner ℝ J.F.e₁ (toPlane z) :=
  J.F.fst_eq z

/-- An injective path in the upper cone has heights tending to `+∞`. -/
theorem tendsto_x2_of_cone (J : Chart μ D₀) {g : ℕ → ℤ × ℤ} (hg : Function.Injective g) {H : ℝ}
    (hcone : ∀ n, toPlane (g n) ∈ upperCone J 0 H) :
    Tendsto (fun n => J.x2 (g n)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hs := J.s_pos
  set T : Set (ℤ × ℤ) := {z | J.x2 z < B ∧ J.s * |(J.x1 z : ℝ)| - H ≤ (J.x2 z : ℝ)} with hT
  have hfin : T.Finite := by
    set N : ℤ := ⌈(|(B : ℝ)| + |H|) / J.s⌉ + |B| + ⌈|H|⌉ with hN
    have hbox : (Set.Icc (-N, -N) (N, N) : Set (ℤ × ℤ)).Finite := Set.finite_Icc _ _
    refine (hbox.preimage (J.F.R.injective.injOn)).subset ?_
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    have hb : (J.x2 z : ℝ) < B := by exact_mod_cast h1
    have hc1 : ((⌈(|(B : ℝ)| + |H|) / J.s⌉ : ℤ) : ℝ) ≥ (|(B : ℝ)| + |H|) / J.s := Int.le_ceil _
    have hc2 : ((⌈|H|⌉ : ℤ) : ℝ) ≥ |H| := Int.le_ceil _
    have hB : (|B| : ℤ) ≥ 0 := abs_nonneg _
    have hBr : ((|B| : ℤ) : ℝ) = |(B : ℝ)| := by push_cast; rfl
    have hceil0 : (0 : ℤ) ≤ ⌈|H|⌉ := Int.ceil_nonneg (abs_nonneg _)
    have hceil1 : (0 : ℤ) ≤ ⌈(|(B : ℝ)| + |H|) / J.s⌉ :=
      Int.ceil_nonneg (by positivity)
    have ha : |(J.x1 z : ℝ)| * J.s ≤ |(B : ℝ)| + |H| := by
      have := le_abs_self (B : ℝ)
      have := le_abs_self H
      nlinarith [abs_nonneg (J.x1 z : ℝ)]
    have ha' : |(J.x1 z : ℝ)| ≤ (|(B : ℝ)| + |H|) / J.s := by
      rw [le_div_iff₀ hs]; exact ha
    have hx1 : |J.x1 z| ≤ N := by
      have : |(J.x1 z : ℝ)| ≤ (N : ℝ) := by
        have : (N : ℝ) = ((⌈(|(B : ℝ)| + |H|) / J.s⌉ : ℤ) : ℝ) + ((|B| : ℤ) : ℝ) + ((⌈|H|⌉ : ℤ) : ℝ) := by
          rw [hN]; push_cast; ring
        rw [this, hBr]
        have : (0 : ℝ) ≤ |(B : ℝ)| := abs_nonneg _
        have : (0 : ℝ) ≤ ((⌈|H|⌉ : ℤ) : ℝ) := by exact_mod_cast hceil0
        linarith
      exact_mod_cast this
    have hx2 : |J.x2 z| ≤ N := by
      have h3 : -|H| ≤ (J.x2 z : ℝ) := by
        have := mul_nonneg hs.le (abs_nonneg (J.x1 z : ℝ))
        have := le_abs_self H
        linarith
      have : |(J.x2 z : ℝ)| ≤ (N : ℝ) := by
        have : (N : ℝ) = ((⌈(|(B : ℝ)| + |H|) / J.s⌉ : ℤ) : ℝ) + ((|B| : ℤ) : ℝ) + ((⌈|H|⌉ : ℤ) : ℝ) := by
          rw [hN]; push_cast; ring
        rw [this, hBr, abs_le]
        have : (0 : ℝ) ≤ ((⌈(|(B : ℝ)| + |H|) / J.s⌉ : ℤ) : ℝ) := by exact_mod_cast hceil1
        have := le_abs_self (B : ℝ)
        have : (0 : ℝ) ≤ |(B : ℝ)| := abs_nonneg _
        have : (0 : ℝ) ≤ ((⌈|H|⌉ : ℤ) : ℝ) := by exact_mod_cast hceil0
        constructor <;> linarith
      exact_mod_cast this
    simp only [mem_preimage, Set.mem_Icc, Prod.le_def]
    rw [abs_le] at hx1 hx2
    exact ⟨⟨hx1.1, hx2.1⟩, hx1.2, hx2.2⟩
  have hcof : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]; exact hg.tendsto_cofinite
  filter_upwards [hcof hfin.compl_mem_cofinite] with n hn
  by_contra hlt
  push Not at hlt
  apply hn
  refine ⟨hlt, ?_⟩
  have hc := hcone n
  rw [mem_upperCone] at hc
  simp only [Shape.toPlane_zero, sub_zero] at hc
  rw [x2_eq_inner, x1_eq_inner]
  exact hc

end AhlbergHoffman.Bigeo.Part2
