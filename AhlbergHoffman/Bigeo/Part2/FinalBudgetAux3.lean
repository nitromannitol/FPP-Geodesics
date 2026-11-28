/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalBudgetAux2
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux7

/-!
# Section 16: the gain bound for two consecutive thinned marks in one bin (deterministic part)
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem thin_pair_gain (S : PertSetup μ D₀) (P : Measure Config)
    {α β : Plane →L[ℝ] ℝ} (hα : α ∈ S.J.arc) (hβ : β ∈ S.J.arc) {R₀ R : ℕ} {M K : ℝ}
    {l : ℕ} {Smax : ℝ} (hSmax : Smax = max ((boxRadius S R : ℝ) + ((boxRadius S R : ℝ) + K) / S.J.s)
      ((S.H₀ + K) / S.J.s)) (hl : 1 ≤ l) (hM : 0 < M) (hR : 1 ≤ R)
    {ω : TripleConfig} {m m' : ℤ} (hmm' : m < m')
    (hsepm : Smax < ((m' - m) * l : ℤ))
    (hGain : GainStmt S.J α β (baseEnv ω) (S.env P (m * l) R ω))
    (hle : ∀ e, baseEnv ω e ≤ S.env P (m * l) R ω e)
    (h216 : S.path P (m * l) R ω ∈ confinedBigeodesics S.J S.DJ S.H₀ (S.env P (m * l) R ω)
        (S.J.site (m * l)) ∧
      BusemannLinearTo (S.env P (m * l) R ω) (upperArm (S.path P (m * l) R ω)) (S.label P (m * l) R ω) ∧
      (∀ n : ℕ, n < R → ∀ e : Edge,
        (e : Sym2 (ℤ × ℤ)) = s(upperArm (S.path P (m * l) R ω) n, upperArm (S.path P (m * l) R ω) (n + 1)) →
          S.height e ≤ n + 1 ∧ e ∈ S.region (m * l) R))
    (hmark : S.gainMark P R₀ R M (m * l) ω)
    (hbin : S.label P (m * l) R ω ∈ S.J.openBin α β)
    (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic (baseEnv ω) p)
    (hconf : Confined S.J (baseEnv ω) (S.J.site (m' * l)) K) :
    GainBound (baseEnv ω) α β (S.J.site (m' * l)) (S.J.site (m * l)) M := by
  obtain ⟨hconfp, hblt, hreg⟩ := h216
  have hs := S.J.s_pos
  have hD1 : (1 : ℝ) ≤ boxRadius S R := by
    have : (1 : ℝ) ≤ (R : ℝ) + 1 + (R + S.H₀) / S.J.s := by
      have : (0 : ℝ) ≤ (R + S.H₀) / S.J.s := by positivity
      linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    exact this.trans (Nat.le_ceil _)
  have hD : 1 ≤ boxRadius S R := by exact_mod_cast hD1
  obtain ⟨hinj, hbg, hp0, hup, hlow, -⟩ := hconfp
  refine hGain (S.J.site (m * l)) (S.J.site (m' * l)) (boxRadius S R) S.H₀ K M hD hM
    (by simp [Chart.x2_site]) (by
      rw [Chart.x1_site, Chart.x1_site]
      exact_mod_cast mul_lt_mul_of_pos_right hmm' (by exact_mod_cast hl)) hle ?_ ?_ ?_ ?_ ?_
  · -- far edges
    intro e ⟨w, hw, hlt⟩
    by_contra hne
    have hmem : e ∈ S.region (m * l) R := by
      by_contra hn
      exact hne (S.env_of_not_mem P hn)
    exact absurd (region_norm_le S hmem hw) (not_le.2 hlt)
  · refine ⟨S.path P (m * l) R ω, hinj, hbg, hp0, ⟨S.label P (m * l) R ω, hbin, hblt⟩, hup, hlow,
      R, 0, arm_norm_le S hbg hp0 hreg, ?_, ?_⟩
    · intro n hn
      have : n = 0 := by omega
      subst this
      simp [lowerArm, hp0]
    · rw [segEdges_zero, union_empty]
      have := hmark.2.2
      unfold PertSetup.gain at this
      exact this
  · intro g hg hl'
    obtain ⟨hg0, hr⟩ := hg
    have hgi := isRay_injective_of_unique hu hr
    exact hconf.1 g ⟨hg0, hr⟩ ⟨hgi, hr, α, hα, hl'⟩
  · intro g hg hl'
    obtain ⟨hg0, hr⟩ := hg
    have hgi := isRay_injective_of_unique hu hr
    exact hconf.2 g ⟨hg0, hr⟩ ⟨hgi, hr, β, hβ, hl'⟩
  · rw [Chart.x1_site, Chart.x1_site, ← hSmax]
    push_cast at hsepm ⊢
    linarith

end AhlbergHoffman.Bigeo.Part2
