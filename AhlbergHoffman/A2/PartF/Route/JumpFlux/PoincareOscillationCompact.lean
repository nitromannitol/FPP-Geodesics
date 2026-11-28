/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareOscillationLocal
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Compactness for the supremum of short canonical increments -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.JumpFluxAux

def shortPairValues (U : Set Slope) (f : Slope → ℝ) (a b : ℝ) (k : ℕ) : Set ℝ :=
  {e | ∃ q₁ ∈ U, ∃ q₂ ∈ U, a ≤ Chart.r q₁ ∧ Chart.r q₁ < Chart.r q₂ ∧
    Chart.r q₂ ≤ b ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧ e = |f q₂ - f q₁|}

theorem shortPairSup_nonneg (U : Set Slope) (f : Slope → ℝ) (a b : ℝ) (k : ℕ) :
    0 ≤ sSup (shortPairValues U f a b k) := by
  apply Real.sSup_nonneg
  rintro e ⟨q₁, _, q₂, _, _, _, _, _, rfl⟩
  exact abs_nonneg _

theorem shortPairSup_le {U : Set Slope} {f : Slope → ℝ} {a b B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ q₁ ∈ U, ∀ q₂ ∈ U, Chart.r q₁ < Chart.r q₂ → |f q₂ - f q₁| ≤ B)
    (k : ℕ) : sSup (shortPairValues U f a b k) ≤ B := by
  apply Real.sSup_le _ hB
  rintro e ⟨q₁, h₁, q₂, h₂, _, hlt, _, _, rfl⟩
  exact hf q₁ h₁ q₂ h₂ hlt

theorem inf_shortPairSup_le_of_compact {U K : Set Slope} {f : Slope → ℝ} {a b S : ℝ}
    (hK : IsCompact K) (hUK : U ⊆ K) (hinj : InjOn Chart.r K)
    (hS : 0 ≤ S)
    (hlocal : ∀ t ∈ K, a ≤ Chart.r t → Chart.r t ≤ b → ∀ ε > 0,
      ∃ l u : ℝ, l < Chart.r t ∧ Chart.r t < u ∧
        ∀ q₁ ∈ U, ∀ q₂ ∈ U, l < Chart.r q₁ → Chart.r q₁ < u →
          l < Chart.r q₂ → Chart.r q₂ < u → |f q₂ - f q₁| ≤ S + ε) :
    (⨅ k : ℕ, sSup (shortPairValues U f a b k)) ≤ S := by
  classical
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  obtain ⟨c, hcS, hci⟩ := exists_between hlt
  have hcl : ∀ k, c < sSup (shortPairValues U f a b k) := by
    intro k
    exact hci.trans_le (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact shortPairSup_nonneg ..⟩ k)
  have hex (k : ℕ) : ∃ q₁ ∈ U, ∃ q₂ ∈ U, a ≤ Chart.r q₁ ∧ Chart.r q₁ < Chart.r q₂ ∧
      Chart.r q₂ ≤ b ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧ c < |f q₂ - f q₁| := by
    have hnon : (shortPairValues U f a b k).Nonempty := by
      by_contra h
      have hh := hcl k
      rw [not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hh
      linarith
    obtain ⟨e, he, hce⟩ := exists_lt_of_lt_csSup hnon (hcl k)
    obtain ⟨q₁, h₁, q₂, h₂, ha, hlt, hb, hwidth, rfl⟩ := he
    exact ⟨q₁, h₁, q₂, h₂, ha, hlt, hb, hwidth, hce⟩
  choose q₁ h₁ q₂ h₂ hqa horder hqb hwidth hbig using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq
    (fun n => ⟨hUK (h₁ n), hUK (h₂ n)⟩ : ∀ n, (q₁ n, q₂ n) ∈ K ×ˢ K)
  have hr₁ := (OneSidedLimitsAux.continuous_r.tendsto p.1).comp ((continuous_fst.tendsto p).comp hlim)
  have hr₂ := (OneSidedLimitsAux.continuous_r.tendsto p.2).comp ((continuous_snd.tendsto p).comp hlim)
  have hle : Chart.r p.1 ≤ Chart.r p.2 := le_of_tendsto_of_tendsto hr₁ hr₂
    (Eventually.of_forall fun n => (horder (φ n)).le)
  have hzero : Chart.r p.2 - Chart.r p.1 ≤ 0 :=
    le_of_tendsto_of_tendsto (hr₂.sub hr₁)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => (hwidth (φ n)).le)
  have heq : p.1 = p.2 := hinj hp.1 hp.2 (by linarith)
  have hpa : a ≤ Chart.r p.1 := ge_of_tendsto hr₁ (Eventually.of_forall fun n => hqa (φ n))
  have hpb : Chart.r p.1 ≤ b := by
    rw [heq]
    exact le_of_tendsto hr₂ (Eventually.of_forall fun n => hqb (φ n))
  obtain ⟨l, u, hl, hu, hbound⟩ := hlocal p.1 hp.1 hpa hpb ((c - S) / 2) (by linarith)
  have hneigh₁ := hr₁.eventually (Ioo_mem_nhds hl hu)
  have hneigh₂ := hr₂.eventually (Ioo_mem_nhds (show l < Chart.r p.2 from heq ▸ hl)
    (show Chart.r p.2 < u from heq ▸ hu))
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hneigh₁, hneigh₂] with n hn₁ hn₂
    have hh := hbound (q₁ (φ n)) (h₁ _) (q₂ (φ n)) (h₂ _)
      hn₁.1 hn₁.2 hn₂.1 hn₂.2
    linarith [hbig (φ n)]
  obtain ⟨_, hn⟩ := Filter.Eventually.exists hfalse
  exact hn

end AhlbergHoffman.A2.PartF.JumpFluxAux
