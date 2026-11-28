/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux7

/-!
# Selector helpers 8: the characterization, completeness (topic `Selector`, P2-13, step S2)

A confined bigeodesic whose upper label lies in `J.arc` has its upper arm weakly between `a` and `b`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
variable {J : Chart μ D₀} {DJ : ChartPartition J} {ω : Config} {a b : ℕ → ℤ × ℤ}

theorem upperArm_mem_rays_of_zero {p : ℤ → ℤ × ℤ} (hbig : IsBigeodesic ω p)
    (hp0 : p 0 = 0) : upperArm p ∈ rays ω 0 := by
  have := upperArm_mem_rays hbig
  rwa [hp0] at this

theorem SelFacts.forward (hF : SelFacts J DJ ω a b) {p : ℤ → ℤ × ℤ}
    (hbig : IsBigeodesic ω p) (hp0 : p 0 = 0) {H₀ : ℕ}
    (hcone : ∀ n : ℕ, toPlane (p n) ∈ upperCone J 0 H₀)
    (h : ∃ ρ ∈ J.arc \ DJ.all, BusemannLinearTo ω (upperArm p) ρ) : WBtw J a (upperArm p) b := by
  obtain ⟨ρ, ⟨hρ, hρD⟩, hl⟩ := h
  have hg := upperArm_mem_rays_of_zero hbig hp0
  set g := upperArm p with hgdef
  have hρup : ρ ∈ upperDual μ J.F := hρ.1
  have hl1 : J.r J.ρl ≤ J.r ρ := hρ.2.1
  have hl2 : J.r ρ ≤ J.r J.ρr := hρ.2.2
  by_cases e1 : J.r J.ρl = J.r ρ
  · have : J.ρl = ρ := hF.injr J.ρl_upper hρup e1
    exact Or.inl (hF.ua g hg (this ▸ hl))
  by_cases e2 : J.r ρ = J.r J.ρr
  · have : ρ = J.ρr := hF.injr hρup J.ρr_upper e2
    exact Or.inr (Or.inl (hF.ub g hg (this ▸ hl)))
  have hlt1 : J.r J.ρl < J.r ρ := lt_of_le_of_ne hl1 e1
  have hlt2 : J.r ρ < J.r J.ρr := lt_of_le_of_ne hl2 e2
  right; right
  have o1 := (hF.order29 a hF.ha g hg J.ρl J.ρl_mem_arc ρ hρ hF.la hl hlt1).2
  have o2 := (hF.order29 g hg b hF.hb ρ hρ J.ρr J.ρr_mem_arc hl hF.lb hlt2).2
  have n1 : a ≠ g := SelFacts.ne_of_label hF.la hl (fun h => e1 (by rw [h]))
  have n2 : g ≠ b := SelFacts.ne_of_label hl hF.lb (fun h => e2 (by rw [h]))
  have hh := hF.heights
  exact chartBtw_of_arrivesLeft J (hF.planar hF.ha) (hF.planar hg) (hF.planar hF.hb)
    (by simp [hgdef, hp0, (hF.ha).1]) (by simp [(hF.hb).1, (hF.ha).1])
    (hF.treeLike hF.ha hg) (hF.treeLike hg hF.hb) (hF.treeLike hF.ha hF.hb) n1 n2 hF.ne_ab hh.1
    (tendsto_x2_of_cone J (hF.planar hg).injective hcone) hh.2 o1 o2

end AhlbergHoffman.Bigeo.Part2
