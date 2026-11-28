/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAuxAngles
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Neighborhoods
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.Infra.Convex.Circle
public import Mathlib.Order.OrderIsoNat

/-!
# Monotone subsequences of supporting functionals

A convergent sequence of supporting functionals, none equal to its limit `r`, has a subsequence
that is monotone in the circular order seen from `r`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- The argument of the normal of `s`, measured from the normal of `r`. -/
noncomputable def slopeTheta (r s : Plane →L[ℝ] ℝ) : ℝ :=
  (slopeNormal s * star (slopeNormal r)).arg

theorem slopeTheta_self (r : Plane →L[ℝ] ℝ) : slopeTheta r r = 0 := by
  unfold slopeTheta
  have : slopeNormal r * star (slopeNormal r) = ((Complex.normSq (slopeNormal r) : ℝ) : ℂ) := by
    simp [Complex.mul_conj]
  rw [this]
  exact Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _)

theorem eq_of_slopeTheta_eq {μ : PlaneNorm} {r s t : Plane →L[ℝ] ℝ} (hr : slopeNormal r ≠ 0)
    (hs : IsSupporting μ s) (ht : IsSupporting μ t) (h : slopeTheta r s = slopeTheta r t) :
    s = t := by
  have hd : star (slopeNormal r) ≠ 0 := by simpa using hr
  have hs0 := slopeNormal_ne_zero_of_supporting hs
  have ht0 := slopeNormal_ne_zero_of_supporting ht
  have he := (Complex.arg_eq_arg_iff (mul_ne_zero hs0 hd) (mul_ne_zero ht0 hd)).mp h
  set k : ℝ := ‖slopeNormal t * star (slopeNormal r)‖ / ‖slopeNormal s * star (slopeNormal r)‖
    with hkdef
  have hk : slopeNormal t = (k : ℂ) * slopeNormal s := by
    apply mul_right_cancel₀ hd
    rw [← he, hkdef]
    push_cast
    ring
  have hkpos : 0 < k := div_pos (norm_pos_iff.mpr (mul_ne_zero ht0 hd))
    (norm_pos_iff.mpr (mul_ne_zero hs0 hd))
  have hts : t = k • s := by
    apply slopeNormal_injective
    rw [slopeNormal_smul, hk]
  exact (supporting_eq_of_pos_smul hs ht hkpos hts).symm

theorem slopeCCW_of_slopeTheta_lt {r a b c : Plane →L[ℝ] ℝ} (hr : slopeNormal r ≠ 0)
    (ha : slopeNormal a ≠ 0) (hb : slopeNormal b ≠ 0) (hc : slopeNormal c ≠ 0)
    (hab : slopeTheta r a < slopeTheta r b) (hbc : slopeTheta r b < slopeTheta r c) :
    SlopeCCW a b c := by
  have hd : star (slopeNormal r) ≠ 0 := by simpa using hr
  exact (argCCW_mul_right_iff ha hb hc hd).mp
    ⟨mul_ne_zero ha hd, mul_ne_zero hb hd, mul_ne_zero hc hd, Or.inl ⟨hab, hbc⟩⟩

theorem tendsto_slopeTheta {r : Plane →L[ℝ] ℝ} (hr : slopeNormal r ≠ 0)
    {s : ℕ → Plane →L[ℝ] ℝ} (hlim : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun n => slopeTheta r (s n)) atTop (𝓝 0) := by
  have hc : Continuous fun x : Plane →L[ℝ] ℝ => slopeNormal x * star (slopeNormal r) :=
    continuous_slopeNormal.mul continuous_const
  have h1 : Tendsto (fun n => slopeNormal (s n) * star (slopeNormal r)) atTop
      (𝓝 (slopeNormal r * star (slopeNormal r))) := (hc.tendsto r).comp hlim
  have hmul : slopeNormal r * star (slopeNormal r) =
      ((Complex.normSq (slopeNormal r) : ℝ) : ℂ) := by simp [Complex.mul_conj]
  have hslit : slopeNormal r * star (slopeNormal r) ∈ Complex.slitPlane := by
    rw [hmul]
    exact Complex.ofReal_mem_slitPlane.mpr (Complex.normSq_pos.mpr hr)
  have h2 := (Complex.continuousAt_arg hslit).tendsto.comp h1
  have h0 : (slopeNormal r * star (slopeNormal r)).arg = 0 := slopeTheta_self r
  rw [h0] at h2
  exact h2

theorem exists_real_subseq (u : ℕ → ℝ) (h0 : ∀ n, u n ≠ 0) (hlim : Tendsto u atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (((∀ n, 0 < u (φ n)) ∧ ∀ n, u (φ (n + 1)) ≤ u (φ n)) ∨
        ((∀ n, u (φ n) < 0) ∧ ∀ n, u (φ n) ≤ u (φ (n + 1)))) := by
  have hfreq : (∃ᶠ n in atTop, 0 < u n) ∨ ∃ᶠ n in atTop, u n < 0 := by
    rw [← Filter.frequently_or_distrib]
    exact Filter.Frequently.of_forall fun n => (lt_or_gt_of_ne (h0 n)).symm
  rcases hfreq with hf | hf
  · obtain ⟨ψ, hψ, hpos⟩ := Filter.extraction_of_frequently_atTop hf
    obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) (u ∘ ψ)
    · exfalso
      have hl : Tendsto (fun k => u (ψ (g k))) atTop (𝓝 0) :=
        hlim.comp (hψ.tendsto_atTop.comp g.strictMono.tendsto_atTop)
      have : ∀ k, u (ψ (g 0)) ≤ u (ψ (g k)) := by
        intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact le_rfl
        · exact (hg 0 k hk).le
      have := ge_of_tendsto' hl this
      exact absurd (hpos (g 0)) (not_lt.mpr this)
    · refine ⟨ψ ∘ g, hψ.comp g.strictMono, Or.inl ⟨fun n => hpos _, fun n => ?_⟩⟩
      exact not_lt.mp (hg n (n + 1) (Nat.lt_succ_self n))
  · obtain ⟨ψ, hψ, hneg⟩ := Filter.extraction_of_frequently_atTop hf
    obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· > ·) (u ∘ ψ)
    · exfalso
      have hl : Tendsto (fun k => u (ψ (g k))) atTop (𝓝 0) :=
        hlim.comp (hψ.tendsto_atTop.comp g.strictMono.tendsto_atTop)
      have : ∀ k, u (ψ (g k)) ≤ u (ψ (g 0)) := by
        intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact le_rfl
        · exact (hg 0 k hk).le
      have := le_of_tendsto' hl this
      exact absurd (hneg (g 0)) (not_lt.mpr this)
    · refine ⟨ψ ∘ g, hψ.comp g.strictMono, Or.inr ⟨fun n => hneg _, fun n => ?_⟩⟩
      exact not_lt.mp (hg n (n + 1) (Nat.lt_succ_self n))

/-- A sequence of supporting functionals converging to a supporting `r`, never equal to `r`, has a
subsequence satisfying one of the two monotonicity alternatives. -/
theorem exists_monotone_subseq_of_supporting {μ : PlaneNorm} {s : ℕ → Plane →L[ℝ] ℝ}
    {r : Plane →L[ℝ] ℝ} (hs : ∀ n, IsSupporting μ (s n)) (hr : IsSupporting μ r)
    (hne : ∀ n, s n ≠ r) (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ n, s (φ (n + 1)) = s (φ n) ∨ s (φ (n + 1)) = r ∨
          SlopeCCW (s (φ n)) (s (φ (n + 1))) r) ∨
        ∀ n, s (φ (n + 1)) = s (φ n) ∨ s (φ (n + 1)) = r ∨
          SlopeCCW r (s (φ (n + 1))) (s (φ n))) := by
  have hr0 := slopeNormal_ne_zero_of_supporting hr
  have hu0 : ∀ n, slopeTheta r (s n) ≠ 0 := fun n h =>
    hne n (eq_of_slopeTheta_eq hr0 (hs n) hr (h.trans (slopeTheta_self r).symm))
  obtain ⟨φ, hφ, hcase⟩ := exists_real_subseq _ hu0 (tendsto_slopeTheta hr0 hlim)
  refine ⟨φ, hφ, ?_⟩
  have hn0 : ∀ n, slopeNormal (s n) ≠ 0 := fun n => slopeNormal_ne_zero_of_supporting (hs n)
  rcases hcase with ⟨hpos, hdec⟩ | ⟨hneg, hinc⟩
  · right
    intro n
    rcases (hdec n).eq_or_lt with h | h
    · exact Or.inl (eq_of_slopeTheta_eq hr0 (hs _) (hs _) h)
    · refine Or.inr (Or.inr (slopeCCW_of_slopeTheta_lt hr0 hr0 (hn0 _) (hn0 _) ?_ h))
      rw [slopeTheta_self]
      exact hpos (n + 1)
  · left
    intro n
    rcases (hinc n).eq_or_lt with h | h
    · exact Or.inl (eq_of_slopeTheta_eq hr0 (hs _) (hs _) h).symm
    · refine Or.inr (Or.inr (slopeCCW_of_slopeTheta_lt hr0 (hn0 _) (hn0 _) hr0 h ?_))
      rw [slopeTheta_self]
      exact hneg (n + 1)

end AhlbergHoffman.A2.PartA
